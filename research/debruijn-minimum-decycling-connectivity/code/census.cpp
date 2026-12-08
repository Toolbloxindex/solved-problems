#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <random>
#include <sstream>
#include <string>
#include <vector>

extern "C" {
#include "picosat.h"
}

using Clause = std::vector<int>;

int main(int argc, char** argv) {
    if (argc != 8) {
        std::cerr << "usage: census k limit seed output.txt cycles.txt short_cycle_limit excludes.tsv|-\n";
        return 2;
    }
    const int k = std::stoi(argv[1]);
    if (k < 2 || k > 8) return 2;
    const int limit = std::stoi(argv[2]);
    const unsigned seed = unsigned(std::stoul(argv[3]));
    std::ofstream out(argv[4]), cycles_out(argv[5]);
    assert(out.is_open() && cycles_out.is_open());
    const int max_short = std::stoi(argv[6]);
    const std::string exclusions = argv[7];
    const int m = 1 << k, n = m / 2;
    auto head = [n](int word) { return word & (n - 1); };
    auto rotate = [m, n](int word) { return ((2 * word) & (m - 1)) + (word / n); };
    auto* solver = picosat_init();
    picosat_set_seed(solver, seed);
    picosat_set_global_default_phase(solver, 3);

    // Literal e+1 states that word e is removed.
    auto add = [solver](const Clause& clause) {
        for (int lit : clause) picosat_add(solver, lit);
        picosat_add(solver, 0);
    };
    auto print_words = [](std::ostream& stream, const Clause& words) {
        for (size_t i = 0; i < words.size(); ++i)
            stream << (i ? " " : "") << words[i];
        stream << '\n';
    };
    std::vector<Clause> necklaces;
    std::vector<int> which(m, -1);
    for (int e = 0; e < m; ++e) {
        if (which[e] >= 0) continue;
        Clause necklace;
        int w = e;
        do {
            which[w] = int(necklaces.size());
            necklace.push_back(w + 1);
            w = rotate(w);
        } while (w != e);
        add(necklace);
        for (size_t i = 0; i < necklace.size(); ++i)
            for (size_t j = 0; j < i; ++j)
                add({-necklace[i], -necklace[j]});
        necklaces.push_back(necklace);
    }
    // A canonical representative has a residual DAG with unique source 0.
    add({n + 1});
    for (int u = 1; u < n; ++u) add({-u - 1, -(n + u + 1)});

    uint64_t short_clauses = 0, lazy_clauses = 0;
    auto add_cycle = [&](const Clause& words) {
        Clause lits;
        for (int e : words) lits.push_back(e + 1);
        add(lits);
        print_words(cycles_out, words);
    };
    Clause path;
    std::vector<bool> used(n);
    for (int first = 1; first < n; ++first) {
        std::function<void(int)> short_cycles = [&](int u) {
            used[u] = true;
            for (int e : {2 * u, 2 * u + 1}) {
                int v = head(e);
                if (e == m - 1 || v < first) continue;
                if (v == first) {
                    path.push_back(e);
                    if (path.size() != necklaces[which[e]].size()
                        || !std::all_of(path.begin(), path.end(), [&](int a) {
                               return which[a] == which[e];
                           })) {
                        add_cycle(path);
                        ++short_clauses;
                    }
                    path.pop_back();
                } else if (!used[v] && int(path.size()) + 1 < max_short) {
                    path.push_back(e);
                    short_cycles(v);
                    path.pop_back();
                }
            }
            used[u] = false;
        };
        if (max_short > 0) short_cycles(first);
    }

    uint64_t excluded = 0;
    if (exclusions != "-") {
        std::ifstream input(exclusions);
        assert(input.is_open());
        std::string line;
        while (std::getline(input, line)) {
            assert(line.size() >= 64);
            Clause block;
            for (int j = 0; j < 4; ++j) {
                uint64_t value = std::stoull(line.substr(16 * j, 16), nullptr, 16);
                for (int bit = 0; bit < 64; ++bit) {
                    if ((value >> bit) & 1) {
                        assert(64 * j + bit < m);
                        block.push_back(-(64 * j + bit + 1));
                    }
                }
            }
            assert(block.size() == necklaces.size());
            add(block);
            ++excluded;
        }
    }

    std::vector<std::array<int, 2>> outgoing(n);
    Clause selected;
    int found = 0;
    bool complete = false;
    while (found < limit) {
        int status = picosat_sat(solver, -1);
        if (status == PICOSAT_UNSATISFIABLE) {
            complete = true;
            break;
        }
        assert(status == PICOSAT_SATISFIABLE);
        selected.clear();
        for (int u = 0; u < n; ++u) {
            for (int a = 0; a < 2; ++a) {
                int e = 2 * u + a;
                bool removed = picosat_deref(solver, e + 1) > 0;
                outgoing[u][a] = removed ? -1 : e;
                if (removed) selected.push_back(e);
            }
        }
        // Among uncovered cycles find a shortest one by BFS from each vertex.
        Clause cycle;
        std::vector<int> dist(n), parent(n), queue(n);
        for (int first = 1; first < n; ++first) {
            std::fill(dist.begin(), dist.end(), -1);
            dist[first] = 0;
            queue[0] = first;
            int end = 1;
            for (int i = 0; i < end; ++i) {
                int u = queue[i];
                if (!cycle.empty() && dist[u] + 1 >= int(cycle.size())) break;
                for (int e : outgoing[u]) {
                    if (e < 0) continue;
                    int v = head(e);
                    if (v < first) continue;
                    if (v == first) {
                        cycle = {e};
                        for (int t = u; t != first; t = parent[t] / 2)
                            cycle.push_back(parent[t]);
                        std::reverse(cycle.begin(), cycle.end());
                        break;
                    }
                    if (dist[v] >= 0) continue;
                    dist[v] = dist[u] + 1;
                    parent[v] = e;
                    queue[end++] = v;
                }
            }
        }
        if (!cycle.empty()) {
            add_cycle(cycle);
            ++lazy_clauses;
        } else {
            assert(selected.size() == necklaces.size());
            print_words(out, selected);
            Clause block;
            for (int e : selected) block.push_back(-e - 1);
            add(block);
            ++found;
        }
        if ((found + lazy_clauses) % 5000 == 0) {
            std::cerr << "models=" << found << " lazy_cycles=" << lazy_clauses << '\n';
            out.flush();
            cycles_out.flush();
        }
    }
    std::cout << "k=" << k << " solver=" << picosat_version()
              << " seed=" << seed << " excludes=" << excluded
              << " valid_models=" << found << " short_cycles=" << short_clauses
              << " lazy_cycles=" << lazy_clauses << " exhausted=" << complete << '\n';
    picosat_reset(solver);
}
