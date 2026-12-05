#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = uint32_t;
using Tuple = std::array<int, 5>;
using Tail = std::array<int, 4>;
using PointMap = std::array<int, 32>;
constexpr uint64_t group_order = 31ull * 30 * 28 * 24 * 16;
constexpr int max_spaces = 155;

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

uint64_t choose(unsigned n, unsigned k) {
    if (k > n) return 0;
    uint64_t value = 1;
    for (unsigned j = 1; j <= k; ++j) value = value * (n - j + 1) / j;
    return value;
}

int rank(const Tuple& rows) {
    Tuple pivots{};
    int count = 0;
    for (int x : rows) {
        while (x) {
            unsigned j = std::bit_width(unsigned(x)) - 1;
            if (pivots[j]) {
                x ^= pivots[j];
            } else {
                pivots[j] = x;
                ++count;
                break;
            }
        }
    }
    return count;
}

template <class Callback>
void subsets(Tuple& values, int length, int filled, int first, Callback visit) {
    if (filled == length) {
        visit(values);
        return;
    }
    for (int x = first; x <= 31 - (length - filled - 1); ++x) {
        values[filled] = x;
        subsets(values, length, filled + 1, x + 1, visit);
    }
}

PointMap linear_map(const Tuple& columns) {
    PointMap map{};
    for (int x = 1; x < 32; ++x)
        for (int i = 0; i < 5; ++i)
            if ((x >> i) & 1) map[x] ^= columns[i];
    return map;
}

Mask image(Mask input, const PointMap& action) {
    Mask output = 0;
    for (; input; input &= input - 1)
        output |= Mask{1} << action[std::countr_zero(input)];
    return output;
}

struct Geometry {
    std::array<std::vector<Mask>, 6> spaces;
    std::array<std::vector<std::array<int, 32>>, 5> join;
    std::vector<Tuple> bases;
    std::vector<Tuple> permutations;

    Geometry() {
        std::array<Mask, 32> hyperplane{};
        for (unsigned normal = 0; normal < 32; ++normal)
            for (unsigned v = 0; v < 32; ++v)
                if (std::popcount(normal & v) % 2 == 0) hyperplane[normal] |= Mask{1} << v;

        for (int codim = 0; codim <= 5; ++codim) {
            Tuple equations{};
            auto& layer = spaces[5 - codim];
            subsets(equations, codim, 0, 1, [&](const Tuple& forms) {
                if (rank(forms) != codim) return;
                Mask kernel = ~Mask{0};
                for (int normal : forms) kernel &= hyperplane[normal];
                layer.push_back(kernel);
                if (codim == 5) bases.push_back(forms);
            });
            std::sort(layer.begin(), layer.end());
            layer.erase(std::unique(layer.begin(), layer.end()), layer.end());
        }
        constexpr std::array<size_t, 6> sizes{1, 31, 155, 155, 31, 1};
        require(bases.size() == group_order / 120, "row-basis count");
        for (int k = 0; k <= 5; ++k)
            require(spaces[k].size() == sizes[k], "subspace count");

        for (int k = 0; k < 5; ++k) {
            for (Mask subspace : spaces[k]) {
                std::array<int, 32> extensions;
                extensions.fill(-1);
                for (size_t j = 0; j < spaces[k+1].size(); ++j) {
                    const Mask super = spaces[k+1][j];
                    if ((super & subspace) != subspace) continue;
                    for (Mask added = super ^ subspace; added; added &= added - 1) {
                        auto v = std::countr_zero(added);
                        require(extensions[v] == -1, "non-unique extension");
                        extensions[v] = j;
                    }
                }
                for (int v = 0; v < 32; ++v)
                    require((extensions[v] == -1) == bool((subspace >> v) & 1), "missing extension");
                join[k].push_back(extensions);
            }
        }
        Tuple permutation{0, 1, 2, 3, 4};
        do permutations.push_back(permutation);
        while (std::next_permutation(permutation.begin(), permutation.end()));
    }
};

std::vector<Tuple> invertible_blocks(int dimension) {
    std::vector<Tuple> blocks;
    const unsigned limit = 1u << (dimension * dimension);
    const int mask = (1 << dimension) - 1;
    for (unsigned packed = 0; packed < limit; ++packed) {
        Tuple columns{};
        for (int i = 0; i < dimension; ++i)
            columns[i] = (packed >> (dimension*i)) & mask;
        if (rank(columns) == dimension) blocks.push_back(columns);
    }
    return blocks;
}

using SpaceMap = std::array<uint8_t, max_spaces>;

SpaceMap space_action(const std::vector<Mask>& spaces, const PointMap& points) {
    SpaceMap action{};
    for (size_t j = 0; j < spaces.size(); ++j) {
        Mask target = image(spaces[j], points);
        const auto it = std::lower_bound(spaces.begin(), spaces.end(), target);
        require(it != spaces.end() && *it == target, "image not a subspace");
        action[j] = it - spaces.begin();
    }
    return action;
}

std::vector<SpaceMap> coordinate_stabilizer(const std::vector<Mask>& spaces, int k) {
    if (k == 0) return {SpaceMap{}};
    require(spaces[0] == ((Mask{1} << (1 << k)) - 1), "ID zero is not coordinate subspace");
    auto left = invertible_blocks(k);
    auto right = invertible_blocks(5-k);
    std::vector<SpaceMap> maps;
    maps.reserve(group_order / spaces.size());
    const unsigned off_diagonal_count = 1u << (k * (5-k));
    for (const Tuple& a : left)
        for (const Tuple& b : right)
            for (unsigned off = 0; off < off_diagonal_count; ++off) {
                Tuple columns = a;
                for (int j = k; j < 5; ++j)
                    columns[j] = (b[j-k] << k) | ((off >> (k*(j-k))) & ((1u << k)-1));
                maps.push_back(space_action(spaces, linear_map(columns)));
            }
    require(maps.size() * spaces.size() == group_order, "stabilizer size");
    return maps;
}

SpaceMap normalize_anchor(const std::vector<Mask>& spaces, int anchor, int k) {
    Tuple columns{};
    for (int j = 0; j < 5; ++j) {
        for (int v = 1; v < 32; ++v) {
            if (j < k && !(spaces[anchor] & (Mask{1} << v))) continue;
            columns[j] = v;
            if (rank(columns) == j + 1) break;
            columns[j] = 0;
        }
        require(columns[j] != 0, "could not choose an adapted basis");
    }
    PointMap forward = linear_map(columns);
    PointMap inverse{};
    for (int v = 0; v < 32; ++v) inverse[forward[v]] = v;
    auto action = space_action(spaces, inverse);
    require(action[anchor] == 0, "anchor not transported");
    return action;
}

struct Record {
    Tuple state;
    uint64_t tag;
};

Tuple digits(uint64_t value, int base) {
    Tuple output{};
    for (int j = 4; j >= 0; --j) {
        output[j] = value % base;
        value /= base;
    }
    require(value == 0, "oversized encoded tuple");
    return output;
}

std::array<std::vector<Record>, 5> read_certificate(const char* path) {
    std::ifstream input(path);
    std::string header;
    require(bool(std::getline(input, header)) && header == "ROTA-BINARY5-v2", "certificate header");
    std::array<std::vector<Record>, 5> layers;
    int k, previous = 4;
    uint64_t key, last_key = 0, tag;
    while (input >> k) {
        require(bool(input >> key >> tag), "truncated record");
        require(k >= 0 && k <= previous, "level order");
        require(k != previous || layers[k].empty() || key > last_key, "record order");
        layers[k].push_back({digits(key, 155), tag});
        previous = k;
        last_key = key;
    }
    require(input.eof(), "bad record");
    return layers;
}

Tail sort_tail(Tail t) {
    auto compare = [&](int a, int b) {
        if (t[a] > t[b]) std::swap(t[a], t[b]);
    };
    compare(0, 1); compare(2, 3); compare(0, 2); compare(1, 3); compare(1, 2);
    return t;
}

struct AnchoredIndex {
    std::vector<SpaceMap> transport;
    std::array<std::array<unsigned, max_spaces>, 4> ranks{};
    std::vector<uint16_t> owner;
    std::vector<bool> wins{false};

    unsigned index(const Tail& t) const {
        return ranks[0][t[0]] + ranks[1][t[1]] + ranks[2][t[2]] + ranks[3][t[3]];
    }

    AnchoredIndex(const std::vector<Mask>& spaces, int k, const std::vector<Record>& records) {
        const int n = spaces.size();
        for (int j = 0; j < n; ++j) {
            transport.push_back(normalize_anchor(spaces, j, k));
            for (int i = 0; i < 4; ++i) ranks[i][j] = choose(j + i, i + 1);
        }
        owner.resize(choose(n + 3, 4));
        auto stabilizer = coordinate_stabilizer(spaces, k);
        uint64_t mass = 0, winning_mass = 0;
        size_t anchored = 0;
        for (const Record& record : records) {
            const Tuple& state = record.state;
            require(state.front() == 0 && state.back() < n && std::is_sorted(state.begin(), state.end()),
                    "invalid canonical state");
            const auto id = wins.size();
            wins.push_back(record.tag == 1);
            const Tail expected{state[1], state[2], state[3], state[4]};
            uint64_t automorphisms = 0;
            for (int i = 0; i < 5; ++i) {
                if (i && state[i] == state[i-1]) continue;
                Tail rest{};
                for (int j = 0, d = 0; j < 5; ++j)
                    if (j != i) rest[d++] = transport[state[i]][state[j]];
                for (const auto& map : stabilizer) {
                    const Tail target = sort_tail({map[rest[0]], map[rest[1]], map[rest[2]], map[rest[3]]});
                    require(target >= expected, "non-minimal representative");
                    automorphisms += (target == expected);
                    auto& slot = owner[index(target)];
                    require(slot == 0 || slot == id, "duplicate orbit");
                    anchored += (slot == 0);
                    slot = id;
                }
            }
            if (k == 0) automorphisms = group_order;
            require(automorphisms && group_order % automorphisms == 0, "invalid automorphism order");
            const uint64_t orbit_size = group_order / automorphisms;
            mass += orbit_size;
            if (record.tag == 1) winning_mass += orbit_size;
        }
        require(anchored == owner.size(), "incomplete anchored census");
        require(mass == choose(n + 4, 5), "incomplete orbit mass");
        std::cout << "level " << k << " orbits " << records.size()
                  << " anchored multisets " << anchored << " total multisets " << mass
                  << " winning multisets " << winning_mass << std::endl;
    }

    bool winning(const Tuple& state) const {
        const int i = std::min_element(state.begin(), state.end()) - state.begin();
        Tail tail{};
        for (int j = 0, d = 0; j < 5; ++j)
            if (j != i) tail[d++] = transport[state[i]][state[j]];
        return wins[owner[index(sort_tail(tail))]];
    }
};

bool reply(const Geometry& g, int k, const Tuple& state, const Tuple& row, const AnchoredIndex* next) {
    std::array<Tuple, 5> extensions{};
    for (int col = 0; col < 5; ++col)
        for (int j = 0; j < 5; ++j)
            extensions[col][j] = g.join[k][state[col]][row[j]];
    for (const Tuple& p : g.permutations) {
        const int a = extensions[0][p[0]];
        const int b = extensions[1][p[1]];
        const int c = extensions[2][p[2]];
        const int d = extensions[3][p[3]];
        const int e = extensions[4][p[4]];
        if ((a | b | c | d | e) >= 0 && (!next || next->winning({a, b, c, d, e}))) return true;
    }
    return false;
}

int main(int argc, char** argv) try {
    require(argc == 2, "usage: redteam7_check certificate");
    const Geometry g;
    const auto records = read_certificate(argv[1]);
    std::cout << "independent bases " << g.bases.size() << std::endl;
    require(records[0].size() == 1 && records[0][0].tag == 1, "empty state is not winning");
    std::vector<AnchoredIndex> registry;
    for (int k = 0; k <= 4; ++k) registry.emplace_back(g.spaces[k], k, records[k]);
    for (int k = 4; k >= 0; --k) {
        size_t wins = 0, losses = 0, last_intersections = 0;
        uint64_t winning_pairs = 0;
        const AnchoredIndex* next = (k < 4) ? &registry[k+1] : nullptr;
        for (const Record& record : records[k]) {
            if (record.tag == 1) {
                ++wins;
                for (const Tuple& row : g.bases) {
                    require(reply(g, k, record.state, row, next), "purported win defeated");
                    ++winning_pairs;
                }
            } else {
                ++losses;
                Tuple row;
                if (k == 4) {
                    require(record.tag == 0, "bad level-four tag");
                    Mask intersection = ~Mask{0};
                    for (int s : record.state) intersection &= g.spaces[k][s];
                    require(intersection > 1, "losing hyperplanes have trivial intersection");
                    const int common = std::countr_zero(intersection & ~Mask{1});
                    auto it = std::find_if(g.bases.begin(), g.bases.end(), [&](const Tuple& candidate) {
                        return std::find(candidate.begin(), candidate.end(), common) != candidate.end();
                    });
                    require(it != g.bases.end(), "could not extend a common point to a basis");
                    row = *it;
                    ++last_intersections;
                } else {
                    row = digits(record.tag, 32);
                    require(row.front() > 0 && std::is_sorted(row.begin(), row.end()) && rank(row) == 5,
                            "losing witness is not an increasing basis");
                }
                require(!reply(g, k, record.state, row, next), "purported loss has a reply to its witness");
            }
        }
        std::cout << "level " << k << " winning " << wins << " losing " << losses
                  << " winning pairs " << winning_pairs
                  << " explicit common-vector witnesses " << last_intersections << std::endl;
    }
    std::cout << "PASS exact classification and empty state\n";
} catch (const std::exception& e) {
    std::cerr << "FAIL " << e.what() << '\n';
    return 1;
}
