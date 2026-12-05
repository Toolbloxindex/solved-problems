// Replay strategy/adversary DAGs against a supplied, separately audited census.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Key = std::uint64_t;
using State = std::array<int, 5>;
using Perm = std::array<int, 5>;
void require(bool ok, const char *why) {
    if (!ok) throw std::runtime_error(why);
}

unsigned number(const std::string &text, int radix) {
    unsigned result;
    const auto [end, error] = std::from_chars(text.data(), text.data() + text.size(), result, radix);
    require(error == std::errc{} && end == text.data() + text.size(), "invalid number");
    return result;
}

Key identifier(int level, const State &flats) {
    Key key = level;
    for (int mask : flats) key = 256 * key + mask;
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
    std::vector<std::array<int, 256>> choices;
#ifndef ROTA_RECURSIVE_MATCH
    std::array<std::array<std::bitset<120>, 32>, 5> match_patterns;
#endif
    std::array<int, 256> rank{}, closure{};
    std::unordered_map<Key, Record> records;
    std::unordered_map<Key, bool> endings;
    std::array<std::uint64_t, 4> visited{};
    std::uint64_t transitions = 0;
    std::uint64_t matches = 0;

    Replay(int n, const std::vector<int> &b) : points(n), limit(1 << n), bases(b) {
        std::array<bool, 256> is_basis{};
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
            std::array<int, 256> allowed{};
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

    bool final_round(const State &flats) {
        const auto key = identifier(4, flats);
        const auto [it, fresh] = endings.emplace(key, true);
        if (!fresh) return it->second;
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

    void add(const std::string &line) {
        std::istringstream input(line);
        std::string depth, key, label, payload, extra;
        require(bool(input >> depth >> key >> label >> payload) && !(input >> extra), "record shape");
        const auto level = number(depth, 10);
        require(level < 4 && key.size() == 10 && (label == "W" || label == "L"), "record header");
        State flats{};
        for (int i = 0; i < 5; ++i) {
            flats[i] = number(key.substr(2 * i, 2), 16);
            require(flats[i] < limit && rank[flats[i]] == int(level) &&
                closure[flats[i]] == flats[i], "invalid flat");
        }
        require(std::is_sorted(flats.begin(), flats.end()), "unsorted flats");
        Record record{.winning = label == "W", .replies = {}};
        if (record.winning) {
            require(payload.size() == 2 * bases.size(), "wrong number of replies");
            for (size_t j = 0; j < payload.size(); j += 2) {
                const auto p = number(payload.substr(j, 2), 16);
                require(p < 120, "invalid permutation");
                record.replies.push_back(p);
            }
        } else {
            const auto row = number(payload, 10);
            require(row < bases.size(), "invalid attack");
            record.attack = row;
        }
        require(records.emplace(identifier(level, flats), std::move(record)).second, "duplicate position");
    }
};

int main(int argc, char **argv) try {
    require(argc == 3, "usage: online_small5_check HOSTS CERTIFICATE");
    std::ifstream hosts(argv[1]), proof(argv[2]);
    std::string line;
    require(bool(hosts) && bool(std::getline(proof, line)) && line == "ROTA-ONLINE-SMALL5-v1", "file header");

    std::uint64_t wins = 0, losses = 0, nodes = 0, edges = 0, endings = 0, matches = 0;
    std::array<int, 9> sizes{};
    int id, n, m;
    while (hosts >> id) {
        require(bool(hosts >> n >> m) && n >= 5 && n <= 8 && m > 0 && m <= 56 &&
            id == int(wins + losses), "host header");
        std::vector<int> bases(m);
        for (int i = 0; i < m; ++i)
            require(bool(hosts >> bases[i]) && bases[i] > 0 && bases[i] < (1 << n) &&
                std::popcount(unsigned(bases[i])) == 5 && (i == 0 || bases[i - 1] < bases[i]), "host basis");

        require(bool(std::getline(proof, line)) && line == "HOST " + std::to_string(id), "proof host header");
        Replay check(n, bases);
        while (std::getline(proof, line) && line != "END") check.add(line);
        require(bool(proof), "unterminated host proof");
        const auto root = check.records.find(0);
        require(root != check.records.end(), "missing root");
        const bool win = root->second.winning;
        check.validate(0, State{}, win);
        std::uint64_t visited = 0;
        for (auto v : check.visited) visited += v;
        require(visited == check.records.size(), "unused certificate record");

        ++sizes[n];
        wins += win;
        losses += !win;
        nodes += visited;
        edges += check.transitions - 1;
        endings += check.endings.size();
        matches += check.matches;
        std::cout << id << '\t' << n << '\t' << m << '\t' << (win ? 'W' : 'L');
        for (auto v : check.visited) std::cout << '\t' << v;
        std::cout << '\t' << check.endings.size() << '\t' << check.matches << '\n' << std::flush;
    }
    require(hosts.eof() && sizes[5] == 1 && sizes[6] == 4 && sizes[7] == 22 && sizes[8] == 217, "census totals");
    require(!std::getline(proof, line) && proof.eof(), "extra certificate data");
    std::cout << "total\twins=" << wins << "\tlosses=" << losses << "\tnodes=" << nodes
        << "\tedges=" << edges << "\tendings=" << endings << "\tmatches=" << matches << '\n';
} catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
}
