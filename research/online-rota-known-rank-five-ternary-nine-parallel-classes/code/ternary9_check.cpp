// Nine-point binary-format adaptation of the Stage 9 online_small5_check.cpp.
// Replay strategy/adversary DAGs against a separately audited census.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Key = std::uint64_t;
constexpr int mask_bits = 9;
constexpr int mask_limit = 1 << mask_bits;
using State = std::array<int, 5>;
using Perm = std::array<int, 5>;
void require(bool ok, const char *why) {
    if (!ok) throw std::runtime_error(why);
}

Key identifier(int level, const State &flats) {
    Key key = level;
    for (int mask : flats) key = mask_limit * key + mask;
    return key;
}

struct Record {
    bool winning;
    bool seen = false;
    int attack = -1;
    std::vector<int> replies;
};

struct Replay {
    int points;
    int limit;
    std::vector<int> bases;
    std::vector<Perm> perms;
    std::vector<std::array<int, mask_limit>> choices;
#ifndef ROTA_RECURSIVE_MATCH
    std::array<std::array<std::bitset<120>, 32>, 5> match_patterns;
#endif
    std::array<int, mask_limit> rank{}, closure{};
    std::unordered_map<Key, Record> records;
    std::unordered_map<Key, bool> endings;
    std::array<std::uint64_t, 4> visited{};
    std::uint64_t transitions = 0;
    std::uint64_t matches = 0;

    Replay(int n, const std::vector<int> &b) : points(n), limit(1 << n), bases(b) {
        std::array<bool, mask_limit> is_basis{};
        for (int basis : bases) is_basis[basis] = true;
        for (int a : bases) for (int b : bases) {
            for (int left = a & ~b; left != 0; left &= left - 1) {
                bool exchange = false;
                for (int right = b & ~a; right != 0; right &= right - 1)
                    exchange |= is_basis[(a ^ (left & -left)) | (right & -right)];
                require(exchange, "basis exchange");
            }
        }
        // Obtain independence by downward closure, then compute the ranks of all sets.
        for (int basis : bases)
            for (int subset = basis; subset != 0; subset = (subset - 1) & basis)
                rank[subset] = std::popcount(unsigned(subset));
        for (int s = 1; s < limit; ++s) {
            for (int x = s; x != 0; x &= x - 1) rank[s] = std::max(rank[s], rank[s ^ (x & -x)]);
            if (std::popcount(unsigned(s)) <= 2)
                require(rank[s] == std::popcount(unsigned(s)), "host is not simple");
        }
        for (int s = 0; s < limit; ++s) for (int x = 1; x < limit; x *= 2)
            if (rank[s | x] == rank[s]) closure[s] |= x;

        Perm p{0, 1, 2, 3, 4};
        do { perms.push_back(p); } while (std::next_permutation(p.begin(), p.end()));

#ifndef ROTA_RECURSIVE_MATCH
        // Each bit represents a full assignment. Intersect the five sets of
        // assignments allowed by individual columns to find perfect matchings.
        for (int col = 0; col < 5; ++col)
            for (int allowed = 0; allowed < 32; ++allowed)
                for (int j = 0; j < 120; ++j)
                    if (allowed & (1 << perms[j][col])) match_patterns[col][allowed].set(j);
#endif

        // For each incoming basis, index its points locally from 0 to 4.
        for (int basis : bases) {
            std::array<int, mask_limit> allowed{};
            for (int s = 0; s < limit; ++s) {
                int j = 0;
                for (int x = basis; x != 0; x &= x - 1, ++j)
                    if ((s & (x & -x)) == 0) allowed[s] |= 1 << j;
            }
            choices.push_back(allowed);
        }
    }

    bool advance(const State &flats, int row, int permutation, State &next) const {
        std::array<int, 5> elements{};
        int j = 0;
        for (int mask = bases[row]; mask != 0; mask &= mask - 1) elements[j++] = mask & -mask;
        for (int i = 0; i < 5; ++i) {
            const int element = elements[perms[permutation][i]];
            if (flats[i] & element) return false;
            next[i] = closure[flats[i] | element];
        }
        std::sort(next.begin(), next.end());
        return true;
    }

#ifdef ROTA_RECURSIVE_MATCH
    bool matching(const State &allowed, int i, int unused) const {
        if (i == 4) return (allowed[i] & unused) != 0;
        for (int x = allowed[i] & unused; x != 0; x &= x - 1)
            if (matching(allowed, i + 1, unused ^ (x & -x))) return true;
        return false;
    }
#endif

#ifdef ROTA_FAST_HALL
    bool terminal_hall(const State &flats) const {
        // The singleton inequalities hold because all five flats have rank four.
        for (int a = 0; a < 5; ++a) for (int b = 0; b < a; ++b) {
            const int pair = flats[a] & flats[b];
            if (rank[pair] > 3) return false;
            for (int c = 0; c < b; ++c) {
                const int triple = pair & flats[c];
                if (rank[triple] > 2) return false;
                for (int d = 0; d < c; ++d)
                    if (rank[triple & flats[d]] > 1) return false;
            }
        }
        return !(flats[0] & flats[1] & flats[2] & flats[3] & flats[4]);
    }
#endif

    bool final_round(const State &flats) {
        const auto key = identifier(4, flats);
        const auto [it, fresh] = endings.emplace(key, true);
        if (!fresh) return it->second;
#ifdef ROTA_FAST_HALL
        it->second = terminal_hall(flats);
#else
        for (const auto &row : choices) {
#ifdef ROTA_RECURSIVE_MATCH
            State allowed{};
            for (int i = 0; i < 5; ++i) allowed[i] = row[flats[i]];
            std::sort(allowed.begin(), allowed.end(), [](unsigned a, unsigned b) {
                return std::popcount(a) < std::popcount(b);
            });
            const bool matched = matching(allowed, 0, 31);
#else
            auto candidates = match_patterns[0][row[flats[0]]];
            for (int i = 1; i < 5; ++i) candidates &= match_patterns[i][row[flats[i]]];
            const bool matched = candidates.any();
#endif
            ++matches;
            if (!matched) {
                it->second = false;
                break;
            }
        }
#endif
        return it->second;
    }

    void validate(int level, const State &flats, bool expected) {
        ++transitions;
        if (level == 4) {
            require(final_round(flats) == expected, "last basis matching disagrees with certificate");
            return;
        }

        auto it = records.find(identifier(level, flats));
        require(it != records.end(), "missing required position");
        auto &record = it->second;
        require(record.winning == expected, "wrong polarity at successor");
        if (record.seen) return;
        record.seen = true;
        ++visited[level];
        State next{};
        if (expected) {
            for (int row = 0; row < int(bases.size()); ++row) {
                require(advance(flats, row, record.replies[row], next), "illegal policy move");
                validate(level + 1, next, true);
            }
        } else {
            for (int p = 0; p < 120; ++p)
                if (advance(flats, record.attack, p, next)) validate(level + 1, next, false);
        }
    }

    void read_records(std::istream &input) {
        while (input.peek() != std::char_traits<char>::eof()) {
            const int level = input.get();
            char bytes[6];
            require(level >= 0 && level < 4 && bool(input.read(bytes, 6)), "record header");
            Key raw = 0;
            for (int i = 0; i < 6; ++i) raw |= Key(static_cast<unsigned char>(bytes[i])) << (8 * i);
            require((raw >> (5 * mask_bits)) == 0, "nonzero state padding");
            State flats{};
            for (int i = 4; i >= 0; --i) {
                flats[i] = raw & (mask_limit - 1);
                raw >>= mask_bits;
                require(flats[i] < limit && rank[flats[i]] == level &&
                    closure[flats[i]] == flats[i], "invalid flat");
            }
            require(std::is_sorted(flats.begin(), flats.end()), "unsorted flats");
            const int tag = input.get();
            Record record{.winning = tag == 255, .replies = {}};
            if (record.winning) {
                for (size_t j = 0; j < bases.size(); ++j) {
                    const int permutation = input.get();
                    require(permutation >= 0 && permutation < 120, "invalid or missing permutation");
                    record.replies.push_back(permutation);
                }
            } else {
                require(tag >= 0 && tag < int(bases.size()), "invalid attack");
                record.attack = tag;
            }
            require(records.emplace(identifier(level, flats), std::move(record)).second, "duplicate position");
        }
        require(input.eof() && !input.bad(), "certificate input error");
    }
};

int main(int argc, char **argv) try {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    require(argc == 3, "usage: ternary9_check CENSUS HOST_ID < CERTIFICATE");
    const int target = std::stoi(argv[2]);
    std::ifstream hosts(argv[1]);
    require(bool(hosts), "cannot open census");
    std::string line;
    while (std::getline(hosts, line)) {
        std::istringstream input(line);
        int id, n, m;
        require(bool(input >> id >> n >> m) && n == 9 && m > 0 && m <= 126, "host header");
        if (id != target) continue;
        std::vector<int> bases(m);
        for (int i = 0; i < m; ++i)
            require(bool(input >> bases[i]) && bases[i] > 0 && bases[i] < (1 << n) &&
                std::popcount(unsigned(bases[i])) == 5 && (i == 0 || bases[i - 1] < bases[i]), "host basis");
        require(bool(std::getline(std::cin, line)) && line == "ROTA-TERNARY9-POLICY-v1", "file header");
        require(bool(std::getline(std::cin, line)) && line == std::to_string(id), "proof host ID");

        Replay replay(n, bases);
        replay.read_records(std::cin);
        const auto root = replay.records.find(0);
        require(root != replay.records.end(), "missing root");
        const bool win = root->second.winning;
        replay.validate(0, State{}, win);
        std::uint64_t visited = 0;
        for (auto v : replay.visited) visited += v;
        require(visited == replay.records.size(), "unused certificate record");

        std::cout << id << '\t' << n << '\t' << m << '\t' << (win ? 'W' : 'L');
        for (auto v : replay.visited) std::cout << '\t' << v;
        std::cout << '\t' << replay.endings.size() << '\t' << replay.transitions - 1
                  << '\t' << replay.matches << '\n';
        return 0;
    }
    throw std::runtime_error("host not found");
} catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
}
