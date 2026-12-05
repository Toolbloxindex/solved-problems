// Independent Stage 8 verifier: check each possible fifth row by direct matching.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Row = std::array<unsigned, 5>;
using Input = std::array<unsigned, 4>;  // Descending basis IDs (colex key).

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

unsigned packed(Input input) {
    unsigned code = 0;
    for (unsigned id : input) code = (code << 6) | id;
    return code;
}

Row points(unsigned mask) {
    Row row{};
    for (unsigned& point : row) {
        point = mask & -mask;
        mask ^= point;
    }
    return row;
}

bool matches(const Row& candidates, unsigned column, unsigned unused) {
    if (column == 5) return true;
    for (unsigned choices = candidates[column] & unused; choices; choices &= choices - 1) {
        if (matches(candidates, column + 1, unused ^ (choices & -choices))) return true;
    }
    return false;
}

struct Host {
    unsigned full;
    std::vector<unsigned> bases;
    std::vector<Row> rows;
    std::array<unsigned, 256> add{};
    std::vector<std::vector<unsigned>> actions;
    uint64_t canonical;

    Host(unsigned n, std::vector<unsigned> masks) : full((1u << n) - 1), bases(masks) {
        std::array<bool, 256> is_base{};
        std::array<unsigned, 256> rank{}, five_id{}, basis_id{};
        unsigned ambient_bases = 0;
        for (unsigned s = 0; s <= full; ++s) {
            if (std::popcount(s) == 5) five_id[s] = ambient_bases++;
        }
        uint64_t original = 0;
        for (unsigned i = 0; i < bases.size(); ++i) {
            const unsigned b = bases[i];
            require(b <= full && std::popcount(b) == 5, "basis mask");
            require(i == 0 || bases[i - 1] < b, "basis mask order");
            is_base[b] = true;
            basis_id[b] = i;
            original |= uint64_t{1} << five_id[b];
            rows.push_back(points(b));
        }
        for (unsigned s = 0; s <= full; ++s) {
            for (unsigned b : bases) rank[s] = std::max(rank[s], unsigned(std::popcount(s & b)));
            if (std::popcount(s) == 4) {
                for (unsigned x = 1; x <= full; x <<= 1) {
                    if (is_base[s | x]) add[s] |= x;
                }
            }
        }
        for (unsigned s = 0; s <= full; ++s) {
            if (std::popcount(s) <= 2) require(rank[s] == unsigned(std::popcount(s)), "not simple");
            for (unsigned t = 0; t < s; ++t) {
                require(rank[s] + rank[t] >= rank[s & t] + rank[s | t], "rank submodularity");
            }
        }
        std::vector<unsigned> permutation(n);
        std::iota(permutation.begin(), permutation.end(), 0);
        canonical = original;
        do {
            std::array<unsigned, 256> image{};
            for (unsigned s = 1; s <= full; ++s) {
                image[s] = image[s & (s - 1)] | (1u << permutation[std::countr_zero(s)]);
            }
            uint64_t transformed = 0;
            for (unsigned b : bases) transformed |= uint64_t{1} << five_id[image[b]];
            canonical = std::min(canonical, transformed);
            if (transformed == original) {
                std::vector<unsigned> action;
                for (unsigned b : bases) action.push_back(basis_id[image[b]]);
                actions.push_back(action);
            }
        } while (std::next_permutation(permutation.begin(), permutation.end()));
        std::sort(actions.begin(), actions.end());
        actions.erase(std::unique(actions.begin(), actions.end()), actions.end());
    }
};
}  // namespace

int main(int argc, char** argv) try {
    require(argc == 3, "usage: redteam8_match HOSTS CERTIFICATE");
    std::ifstream hosts(argv[1]);
    std::ifstream cert(argv[2], std::ios::binary);
    require(hosts.is_open() && cert.is_open(), "open inputs");
    std::string line;
    require(bool(std::getline(cert, line)) && line == "ROTA-CORANK3-v1", "certificate header");
    std::vector<Row> permutations;
    Row p{0, 1, 2, 3, 4};
    do { permutations.push_back(p); } while (std::next_permutation(p.begin(), p.end()));
    std::array<std::set<uint64_t>, 9> catalogue;
    unsigned next_id = 0;
    uint64_t all_orbits = 0, all_inputs = 0, all_fifths = 0, all_outside = 0;
    while (std::getline(hosts, line)) {
        std::istringstream input(line);
        unsigned id, n, m;
        require(bool(input >> id >> n >> m) && id == next_id++ && n >= 5 && n <= 8 && m > 0 && m <= 56,
                "host metadata");
        std::vector<unsigned> bases(m);
        for (unsigned& mask : bases) require(bool(input >> mask), "missing basis");
        std::string extra;
        require(!(input >> extra), "extra host fields");
        Host host(n, bases);
        require(catalogue[n].insert(host.canonical).second, "isomorphic host duplication");
        std::vector<bool> covered(packed({m - 1, m - 1, m - 1, m - 1}) + 1);
        uint64_t orbits = 0, labelled = 0, fifths = 0, outside = 0;
        for (unsigned d = 0; d < m; ++d) for (unsigned c = 0; c <= d; ++c)
        for (unsigned b = 0; b <= c; ++b) for (unsigned a = 0; a <= b; ++a) {
            if (covered[packed({d, c, b, a})]) continue;
            for (const auto& action : host.actions) {
                Input image{action[d], action[c], action[b], action[a]};
                std::sort(image.rbegin(), image.rend());
                const unsigned key = packed(image);
                if (!covered[key]) {
                    covered[key] = true;
                    ++labelled;
                }
            }
            std::array<int, 3> perm_ids{cert.get(), cert.get(), cert.get()};
            for (int k : perm_ids) require(k >= 0 && k < 120, "permutation byte");
            Row completions{};
            for (unsigned j = 0; j < 5; ++j) {
                const unsigned col = host.rows[a][j]
                    | host.rows[b][permutations[perm_ids[0]][j]]
                    | host.rows[c][permutations[perm_ids[1]][j]]
                    | host.rows[d][permutations[perm_ids[2]][j]];
                completions[j] = host.add[col];
                require(completions[j] != 0, "dependent column");
            }
            const unsigned support = bases[a] | bases[b] | bases[c] | bases[d];
            for (unsigned fifth : bases) {
                if (!matches(completions, 0, fifth)) {
                    std::ostringstream error;
                    error << "unmatchable fifth " << fifth << " in host " << id
                          << " at record " << orbits << " rows " << bases[a] << ','
                          << bases[b] << ',' << bases[c] << ',' << bases[d];
                    throw std::runtime_error(error.str());
                }
                ++fifths;
                outside += (fifth & ~support) != 0;
            }
            ++orbits;
        }
        const uint64_t expected = uint64_t{m} * (m + 1) * (m + 2) * (m + 3) / 24;
        require(labelled == expected && fifths == orbits * m, "coverage count");
        std::cout << id << '\t' << n << '\t' << m << '\t' << host.actions.size() << '\t'
                  << labelled << '\t' << orbits << '\t' << fifths << '\t' << outside << '\n';
        all_inputs += labelled;
        all_orbits += orbits;
        all_fifths += fifths;
        all_outside += outside;
    }
    require(hosts.eof(), "host read error");
    require(catalogue[5].size() == 1 && catalogue[6].size() == 4
            && catalogue[7].size() == 22 && catalogue[8].size() == 217, "catalogue counts");
    require(cert.get() == EOF && cert.eof(), "extra certificate data");
    std::cout << "total\t" << all_inputs << '\t' << all_orbits << '\t' << all_fifths << '\t' << all_outside << '\n';
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
