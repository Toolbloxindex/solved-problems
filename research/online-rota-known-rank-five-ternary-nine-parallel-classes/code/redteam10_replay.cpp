// Red-team verifier. The vectors, rather than the supplied bases, define rank.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iterator>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace {
constexpr unsigned full = 511;
using State = std::uint64_t;
using Columns = std::array<unsigned, 5>;
using Points = std::array<int, 9>;

void check(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

int matrix_rank(const Points& points, unsigned mask, int field) {
    std::array<std::array<int, 5>, 9> matrix{};
    int rows = 0;
    for (unsigned p = 0; p < points.size(); ++p) {
        if (!(mask & (1u << p))) continue;
        int v = points[p];
        for (auto& digit : matrix[rows]) {
            digit = v % field;
            v /= field;
        }
        ++rows;
    }
    int rank = 0;
    for (int coordinate = 0; coordinate < 5; ++coordinate) {
        int pivot = rank;
        while (pivot < rows && !matrix[pivot][coordinate]) ++pivot;
        if (pivot == rows) continue;
        std::swap(matrix[rank], matrix[pivot]);
        const int coefficient = matrix[rank][coordinate];  // Its own inverse in F2 and F3.
        for (int row = rank + 1; row < rows; ++row) {
            const int scale = field - (matrix[row][coordinate] * coefficient % field);
            for (int c = coordinate; c < 5; ++c)
                matrix[row][c] = (matrix[row][c] + scale * matrix[rank][c]) % field;
        }
        ++rank;
    }
    return rank;
}

State pack(Columns flats) {
    std::sort(flats.begin(), flats.end());
    State key = 0;
    for (auto flat : flats) key = (key << 9) | flat;
    return key;
}

Columns unpack(State key) {
    Columns flats{};
    for (int i = 4; i >= 0; --i) {
        flats[i] = key & full;
        key >>= 9;
    }
    return flats;
}

struct Host {
    std::array<int, full + 1> rank{};
    std::array<unsigned, full + 1> closure{};
    std::vector<unsigned> bases;
    std::vector<std::array<Columns, 120>> arrivals;
    bool binary = true;
    bool connected = true;

    explicit Host(const Points& points) {
        Points binary_points{};
        for (std::size_t p = 0; p < points.size(); ++p) {
            int v = points[p];
            for (int k = 0; k < 5; ++k, v /= 3)
                if (v % 3) binary_points[p] |= 1 << k;
        }
        for (unsigned s = 0; s <= full; ++s) {
            rank[s] = matrix_rank(points, s, 3);
            binary &= rank[s] == matrix_rank(binary_points, s, 2);
            if (std::popcount(s) <= 2)
                check(rank[s] == std::popcount(s), "nonsimple vector host");
            if (std::popcount(s) == 5 && rank[s] == 5) bases.push_back(s);
        }
        for (unsigned s = 1; s < full; ++s)
            connected &= rank[s] + rank[full ^ s] > 5;
        for (unsigned s = 0; s <= full; ++s)
            for (unsigned p = 1; p <= full; p <<= 1)
                if (rank[s | p] == rank[s]) closure[s] |= p;

        for (auto basis : bases) {
            Columns points_in_row{};
            unsigned remaining = basis;
            for (auto& point : points_in_row) {
                point = 1u << std::countr_zero(remaining);
                remaining ^= point;
            }
            auto& replies = arrivals.emplace_back();
            for (auto& reply : replies) {
                reply = points_in_row;
                std::next_permutation(points_in_row.begin(), points_in_row.end());
            }
        }
    }

    void verify_terminal(const Columns& flats) const {
        std::array<unsigned, 32> common{};
        common[0] = full;
        for (unsigned j = 1; j < common.size(); ++j) {
            common[j] = common[j & (j - 1)] & flats[std::countr_zero(j)];
            check(rank[common[j]] + std::popcount(j) <= 5, "terminal Hall deficit");
        }
    }
};

struct Record {
    std::size_t offset;
    bool reached = false;
};

void replay(int id, const Host& host, const std::string& stream) {
    const std::string header = "ROTA-TERNARY9-POLICY-v1\n" + std::to_string(id) + '\n';
    const auto stride = 8 + host.bases.size();
    check(stream.starts_with(header), "header or host mismatch");
    check((stream.size() - header.size()) % stride == 0, "partial record");

    std::array<std::unordered_map<State, Record>, 4> layers;
    for (std::size_t i = header.size(); i < stream.size(); i += stride) {
        const unsigned level = static_cast<unsigned char>(stream[i]);
        check(level < layers.size(), "invalid depth");
        State key = 0;
        for (unsigned j = 0; j < 6; ++j)
            key |= State(static_cast<unsigned char>(stream[i + 1 + j])) << (8 * j);
        const auto flats = unpack(key);
        check(pack(flats) == key, "noncanonical state");
        for (auto f : flats)
            check(host.rank[f] == int(level) && host.closure[f] == f, "incorrect flat or depth");
        check(static_cast<unsigned char>(stream[i + 7]) == 255, "policy contains a nonwinning tag");
        check(layers[level].emplace(key, Record{i + 8}).second, "duplicate state");
    }

    check(layers[0].size() == 1 && layers[0].contains(0), "invalid set of roots");
    layers[0].at(0).reached = true;
    std::unordered_set<State> terminal;
    std::uint64_t transitions = 0;
    for (std::size_t level = 0; level < layers.size(); ++level) {
        for (const auto& [key, record] : layers[level]) {
            check(record.reached, "unreachable record");
            const auto flats = unpack(key);
            for (std::size_t row = 0; row < host.bases.size(); ++row) {
                const unsigned code = static_cast<unsigned char>(stream[record.offset + row]);
                check(code < 120, "invalid response code");
                const auto& reply = host.arrivals[row][code];
                Columns next{};
                for (std::size_t c = 0; c < flats.size(); ++c) {
                    check(!(flats[c] & reply[c]), "dependent column");
                    next[c] = host.closure[flats[c] | reply[c]];
                }
                const auto target = pack(next);
                if (level + 1 < layers.size()) {
                    auto found = layers[level + 1].find(target);
                    check(found != layers[level + 1].end(), "missing required successor");
                    found->second.reached = true;
                } else if (terminal.insert(target).second) {
                    host.verify_terminal(next);
                }
                ++transitions;
            }
        }
    }
    std::cout << id << '\t' << host.bases.size();
    for (const auto& layer : layers) std::cout << '\t' << layer.size();
    std::cout << '\t' << terminal.size() << '\t' << transitions
              << '\t' << host.binary << '\t' << host.connected << '\n';
}
}  // namespace

int main(int argc, char** argv) try {
    check(argc == 3, "usage: redteam10_replay CENSUS HOST_ID < POLICY");
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::ifstream table(argv[1]);
    check(bool(table), "missing census table");
    const int id = std::stoi(argv[2]);
    for (std::string line; std::getline(table, line);) {
        std::istringstream input(line);
        int listed_id, size, number;
        check(bool(input >> listed_id >> size >> number), "bad census header");
        if (listed_id != id) continue;
        check(size == 9 && number >= 1 && number <= 126, "bad size or basis count");
        std::vector<unsigned> listed(number);
        for (auto& basis : listed) check(bool(input >> basis), "missing basis");
        Points points{};
        int unit = 1;
        for (std::size_t p = 0; p < points.size(); ++p) {
            check(bool(input >> points[p]) && points[p] > 0 && points[p] < 243, "bad point");
            if (p < 5) check(points[p] == unit, "expected standard frame");
            unit *= 3;
        }
        const Host host(points);
        check(host.bases == listed, "vector-derived bases differ from census");
        const std::string stream(std::istreambuf_iterator<char>(std::cin), {});
        check(!std::cin.bad(), "policy stream error");
        replay(id, host, stream);
        return 0;
    }
    throw std::runtime_error("host not in census");
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
