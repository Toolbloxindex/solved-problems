// Build the D_12 orbit-incidence LP, choosing a full-rank subset of columns
// by exact elimination mod 2. Binary output is auxiliary, not a certificate.
#define LTS_PARTITION_INCIDENCE_LIBRARY
#include "parity_rank.cpp"
#include <array>
#include <fstream>
#include <numeric>
#include <string>

constexpr int N = 12;
constexpr unsigned full = (1u << N) - 1;
using Value = uint8_t;

struct Entries {
    const ColumnOrbits columns{N};
    std::vector<Value> result = std::vector<Value>(columns.count);
    std::array<Value, full + 1> sums{};
    void fill(Mask left, Word key) {
        if (!left) { ++result[columns.index.at(key)]; return; }
        Mask first = left & -left, others = left ^ first;
        for (Mask part = others; part; part = (part - 1) & others) {
            Mask block = part | first;
            if (!sums[block]) fill(left ^ block, key | columns.block_keys[block]);
        }
    }
    void eval(const State& s) {
        std::ranges::fill(result, 0);
        for (unsigned mask = 1; mask <= full; ++mask)
            sums[mask] = (s[std::countr_zero(mask)] + sums[mask & (mask - 1)]) % 5;
        fill(full, 0);
    }
};

struct States {
    std::vector<State> values;
    // 0: good, 1: bad and no 1-edge contraction extends, 2: bad but can contract
    std::vector<Value> type;
    States() {
        std::vector<bool> seen(1u << (2 * N));
        const int inv[] = {0, 1, 3, 2, 4};
        for (unsigned tail = 0; tail < (1u << (2 * (N - 2))); ++tail) {
            State s(N, 1);
            int z = 1;
            for (int j = 1; j < N - 1; ++j) z += s[j] = 1 + ((tail >> (2*(j-1))) & 3);
            s.back() = (5 - z % 5) % 5;
            if (s.back() == 0 || seen[(tail << 2) | ((s.back()-1u) << (2*(N-1)))]) continue;
            for (int i = 0; i < N; ++i) for (int d : {-1, 1}) {
                unsigned word = 0;
                for (int j = 0; j < N; ++j)
                    word |= (s[(i + d*j + N) % N]*inv[s[i]]%5 - 1u) << (2*j);
                seen[word] = true;
            }
            std::array<int, 5> count{};
            int x = 0;
            for (int j = 0; j < N; ++j) { ++count[x]; x = (x + s[j]) % 5; }
            values.push_back(std::move(s));
            type.push_back(std::ranges::count(count, 0) ? 0 : std::ranges::count(count, 1) ? 2 : 1);
        }
    }
};

template<class T> void write(std::ofstream& out, const std::vector<T>& data) {
    out.write(reinterpret_cast<const char*>(data.data()), data.size()*sizeof(T));
}

template<class T> void read(std::ifstream& in, std::vector<T>& data) {
    if (!in.read(reinterpret_cast<char*>(data.data()), data.size()*sizeof(T)))
        throw std::runtime_error("short matrix read");
}

int main(int argc, char** argv) {
    if (argc != 2) throw std::invalid_argument("need output prefix");
    const std::string prefix = argv[1];
    const States states;
    Entries entries;
    const auto width = entries.columns.count;
    if (width != 25421 || states.values.size() != 35522 || std::ranges::count(states.type, 0) != 5697)
        throw std::runtime_error("matrix size");
    std::clog << "boundary types:";
    for (auto t : {0, 1, 2}) std::clog << ' ' << std::ranges::count(states.type, t);
    std::clog << std::endl;
    std::vector<unsigned> nnz(width);
    std::vector<Word> column_keys(width, ~Word(0));
    for (const auto& [key, col] : entries.columns.index) column_keys[col] = std::min(column_keys[col], key);
    {
        std::ofstream out(prefix + ".raw", std::ios::binary);
        out.exceptions(std::ios::badbit | std::ios::failbit);
        for (const auto& s : states.values) {
            entries.eval(s);
            for (unsigned j = 0; j < width; ++j) nnz[j] += entries.result[j] != 0;
            write(out, entries.result);
        }
    }
    std::vector<unsigned> order(width);
    std::iota(order.begin(), order.end(), 0);
    std::ranges::sort(order, [&](unsigned a, unsigned b){ return std::pair(nnz[a],a) < std::pair(nnz[b],b); });
    std::vector<Row> pivots(width);
    unsigned rank = 0;
    {
        std::ifstream in(prefix + ".raw", std::ios::binary);
        for (unsigned r = 0; r < states.values.size() && rank < 6226; ++r) {
            read(in, entries.result);
            Row row((width + 63)/64);
            for (unsigned j = 0; j < width; ++j) row[j/64] |= Word(entries.result[order[j]] & 1) << (j%64);
            for (unsigned k = 0; k < row.size(); ++k) {
                while (row[k]) {
                    unsigned j = 64*k + std::countr_zero(row[k]);
                    if (pivots[j].empty()) {
                        pivots[j] = std::move(row);
                        ++rank;
                        goto finished;
                    }
                    for (unsigned m = k; m < row.size(); ++m) row[m] ^= pivots[j][m];
                }
            }
            finished:;
        }
    }
    if (rank != 6226) throw std::runtime_error("did not attain characteristic-zero upper bound");
    std::ofstream keys(prefix + ".columns");
    std::vector<unsigned> selected;
    for (unsigned j = 0; j < width; ++j) if (!pivots[j].empty()) {
        selected.push_back(order[j]);
        keys << column_keys[order[j]] << ' ' << nnz[order[j]] << '\n';
    }
    std::clog << "rank=" << rank << " reduced nnz="
              << std::accumulate(selected.begin(), selected.end(), uint64_t(0),
                 [&](uint64_t s, unsigned j){ return s + nnz[j]; }) << std::endl;
    std::ofstream bounds(prefix + ".states");
    std::ifstream in(prefix + ".raw", std::ios::binary);
    std::ofstream out(prefix + ".csr", std::ios::binary);
    bounds.exceptions(std::ios::badbit | std::ios::failbit);
    out.exceptions(std::ios::badbit | std::ios::failbit);
    for (unsigned r = 0; r < states.values.size(); ++r) {
        for (auto a : states.values[r]) bounds << a;
        bounds << ' ' << int(states.type[r]) << '\n';
        read(in, entries.result);
        std::vector<uint16_t> indices;
        std::vector<Value> values;
        for (unsigned j = 0; j < selected.size(); ++j) if (auto value = entries.result[selected[j]]) {
            indices.push_back(j); values.push_back(value);
        }
        uint16_t length = indices.size();
        out.write(reinterpret_cast<const char*>(&length), sizeof(length));
        write(out, indices);
        write(out, values);
    }
}
