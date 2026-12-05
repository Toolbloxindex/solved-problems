#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using Bits = uint32_t;
using State = std::array<unsigned, 5>;

static State decode(unsigned code) {
    State state{};
    for (unsigned i = 5; i-- > 0;) {
        state[i] = code & 31;
        code >>= 5;
    }
    return state;
}

// Space IDs can reach 154, so the certificate uses a separate base-155 encoding.
static State decode_state(uint64_t code) {
    State state{};
    for (unsigned i = 5; i-- > 0;) {
        state[i] = code % 155;
        code /= 155;
    }
    if (code) throw std::runtime_error("state exceeds five entries");
    return state;
}

static uint64_t pack(const State& state) {
    uint64_t packed = 0;
    for (unsigned value : state) packed = (packed << 8) | value;
    return packed;
}

static State unpack(uint64_t packed) {
    State state{};
    for (unsigned i = 5; i-- > 0;) {
        state[i] = packed & 255;
        packed >>= 8;
    }
    return state;
}

static Bits point_set(const State& row, unsigned count) {
    std::array<unsigned, 32> sums{};
    Bits mask = 1;
    for (unsigned i = 1; i < (1u << count); ++i) {
        sums[i] = sums[i & (i - 1)] ^ row[std::countr_zero(i)];
        mask |= Bits{1} << sums[i];
    }
    return mask;
}

struct Table {
    std::array<std::array<unsigned, 6>, 161> choose{};
    std::array<std::vector<Bits>, 6> spaces;
    std::array<std::map<Bits, unsigned>, 6> indices;
    std::array<std::vector<std::array<int, 32>>, 5> next;
    std::array<std::vector<State>, 6> independent;
    std::array<std::array<std::vector<unsigned>, 2>, 6> generators;

    Table() {
        for (unsigned n = 0; n < choose.size(); ++n) {
            choose[n][0] = 1;
            for (unsigned k = 1; k <= 5 && k <= n; ++k)
                choose[n][k] = choose[n-1][k-1] + choose[n-1][k];
        }
        State row{};
        enumerate(row, 0, 1);
        for (unsigned k = 0; k <= 5; ++k) {
            auto& level = spaces[k];
            std::sort(level.begin(), level.end());
            level.erase(std::unique(level.begin(), level.end()), level.end());
            for (unsigned i = 0; i < level.size(); ++i) indices[k].emplace(level[i], i);
            for (Bits points : level) {
                Bits cycle = 0, transvection = 0;
                for (unsigned v = 0; v < 32; ++v) {
                    if (!(points & (Bits{1} << v))) continue;
                    cycle |= Bits{1} << (((v << 1) & 31) | (v >> 4));
                    transvection |= Bits{1} << (v ^ ((v >> 1) & 1));
                }
                generators[k][0].push_back(indices[k].at(cycle));
                generators[k][1].push_back(indices[k].at(transvection));
            }
        }
        for (unsigned k = 0; k < 5; ++k) {
            for (Bits points : spaces[k]) {
                std::array<int, 32> replies{};
                for (unsigned v = 0; v < 32; ++v) {
                    replies[v] = -1;
                    if (points & (Bits{1} << v)) continue;
                    Bits translated = 0;
                    for (unsigned w = 0; w < 32; ++w)
                        if (points & (Bits{1} << w)) translated |= Bits{1} << (v ^ w);
                    replies[v] = indices[k + 1].at(points | translated);
                }
                next[k].push_back(replies);
            }
        }
        if (independent[5].size() != 83328) throw std::runtime_error("bad input count");
    }

    void enumerate(State& row, unsigned k, unsigned first) {
        Bits points = point_set(row, k);
        if (unsigned(std::popcount(points)) != (1u << k)) return;
        spaces[k].push_back(points);
        independent[k].push_back(row);
        if (k == 5) return;
        for (unsigned v = first; v < 32; ++v) {
            row[k] = v;
            enumerate(row, k + 1, v + 1);
        }
    }

    unsigned index(State state) const {
        std::sort(state.begin(), state.end());
        unsigned index = 0;
        for (unsigned i = 0; i < 5; ++i) index += choose[state[i] + i][i+1];
        return index;
    }

    unsigned size(unsigned k) const { return choose[spaces[k].size() + 4][5]; }
};

struct Marks {
    std::vector<uint64_t> words;
    explicit Marks(unsigned size) : words((size + 63) / 64) {}
    bool contains(unsigned i) const { return (words[i / 64] >> (i % 64)) & 1; }
    bool insert(unsigned i) {
        uint64_t& word = words[i / 64];
        uint64_t bit = uint64_t{1} << (i % 64);
        if (word & bit) return false;
        word |= bit;
        return true;
    }
};

static size_t mark_orbit(const Table& table, unsigned k, State state, Marks& marked) {
    std::sort(state.begin(), state.end());
    if (!marked.insert(table.index(state))) throw std::runtime_error("overlapping orbits");
    std::vector<uint64_t> queue{pack(state)};
    for (size_t read = 0; read < queue.size(); ++read) {
        State current = unpack(queue[read]);
        for (const auto& g : table.generators[k]) {
            State image{};
            for (unsigned i = 0; i < 5; ++i) image[i] = g[current[i]];
            std::sort(image.begin(), image.end());
            if (marked.insert(table.index(image))) queue.push_back(pack(image));
        }
    }
    return queue.size();
}

static bool assign(const Table& table, const Marks& marked,
                   const std::array<std::array<int, 5>, 5>& moves,
                   State& out, unsigned column, unsigned used) {
    if (column == 5) return marked.contains(table.index(out));
    for (unsigned edge = 0; edge < 5; ++edge) {
        if ((used & (1u << edge)) || moves[column][edge] < 0) continue;
        out[column] = moves[column][edge];
        if (assign(table, marked, moves, out, column + 1, used | (1u << edge))) return true;
    }
    return false;
}

static bool reply(const Table& table, const Marks& marked, unsigned k,
                  const State& row, const State& state) {
    std::array<std::array<int, 5>, 5> moves{};
    for (unsigned c = 0; c < 5; ++c)
        for (unsigned i = 0; i < 5; ++i)
            moves[c][i] = table.next[k][state[c]][row[i]];
    State out{};
    return assign(table, marked, moves, out, 0, 0);
}

int main(int argc, char** argv) try {
    if (argc != 2) throw std::runtime_error("usage: binary5_replay CERT");
    Table table;
    std::ifstream cert(argv[1]);
    std::string header;
    std::getline(cert, header);
    if (header != "ROTA-BINARY5-v2") throw std::runtime_error("bad header");
    std::array<std::vector<std::pair<State, unsigned>>, 5> layers;
    unsigned k, tag;
    uint64_t code;
    while (cert >> k >> code >> tag) {
        if (k > 4) throw std::runtime_error("invalid level");
        auto state = decode_state(code);
        for (unsigned v : state)
            if (v >= table.spaces[k].size()) throw std::runtime_error("invalid space");
        layers[k].emplace_back(state, tag);
    }
    if (!cert.eof()) throw std::runtime_error("invalid record");
    Marks higher(1);
    higher.insert(0);
    for (int level = 4; level >= 0; --level) {
        Marks winning(table.size(level));
        size_t wins = 0;
        size_t losses = 0;
        uint64_t inputs_checked = 0;
        for (const auto& [state, label] : layers[level]) {
            if (label == 1) {
                for (const State& row : table.independent[5]) {
                    if (!reply(table, higher, level, row, state))
                        throw std::runtime_error("no reply to basis in winning state");
                    ++inputs_checked;
                }
                wins += mark_orbit(table, level, state, winning);
            } else if (level != 4) {
                State row = decode(label);
                if (label >> 25 || !std::is_sorted(row.begin(), row.end()) ||
                    point_set(row, 5) != ~Bits{0} || reply(table, higher, level, row, state))
                    throw std::runtime_error("invalid defeating row");
                ++losses;
            } else {
                Bits intersection = ~Bits{0};
                for (unsigned v : state) intersection &= table.spaces[4][v];
                if (label != 0 || intersection == 1)
                    throw std::runtime_error("invalid last-row losing position");
                ++losses;
            }
        }
        std::cout << "level " << level << " labelled winning states " << wins
                  << " losing representatives checked " << losses
                  << " winning state/input checks " << inputs_checked << std::endl;
        higher = std::move(winning);
    }
    if (!higher.contains(0)) throw std::runtime_error("empty state missing");
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
