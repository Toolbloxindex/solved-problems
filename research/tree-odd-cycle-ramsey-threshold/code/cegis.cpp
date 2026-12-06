// Red is positive. Each clause excludes an actual monochromatic embedding.
#include "cadical.hpp"

#include <algorithm>
#include <bit>
#include <chrono>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

#include "embedding.hpp"

struct Deadline : CaDiCaL::Terminator {
    Clock::time_point end;
    bool terminate() override { return Clock::now() >= end; }
};

int main(int argc, char** argv) {
    if (argc != 8) {
        std::cerr << "usage: cegis N m n tree_edges.txt prefix seconds relabelings\n";
        return 2;
    }
    const int N = std::stoi(argv[1]), m = std::stoi(argv[2]), n = std::stoi(argv[3]);
    const int labels = std::stoi(argv[7]);
    if (N < 1 || N > 30 || n < 2 || n > N || m < 3 || labels < 1) return 2;
    std::ifstream input(argv[4]);
    if (!input) return 2;
    Graph pattern(n);
    for (int i = 1; i < n; ++i) {
        int a, b;
        if (!(input >> a >> b) || a < 0 || a >= n || b < 0 || b >= n ||
            a == b || ((pattern[a] >> b) & 1)) return 2;
        pattern[a] |= 1u << b;
        pattern[b] |= 1u << a;
    }
    const std::string prefix = argv[5];
    const auto start = Clock::now();
    Deadline deadline;
    deadline.end = start + std::chrono::seconds(std::stoi(argv[6]));
    Tree tree(pattern);
    Matrix edge(N, std::vector<int>(N));
    int variables = 0;
    for (int b = 1; b < N; ++b)
        for (int a = 0; a < b; ++a) edge[a][b] = edge[b][a] = ++variables;
    const Mask whole = (1u << N) - 1;
    CaDiCaL::Solver solver;
    solver.declare_more_variables(variables);
    solver.connect_terminator(&deadline);
    std::set<std::vector<int>> clauses;
    std::mt19937 random(531);
    std::vector<int> relabel(N), image(n), tour(m);
    std::vector<std::pair<int, int>> witness;
    int rounds = 0, red_rounds = 0, blue_rounds = 0;
    std::string status = "deadline";
    while (!deadline.terminate()) {
        int result = solver.solve();
        if (result == 20) { status = "unsat"; break; }
        if (result != 10) break;
        ++rounds;
        Graph red(N), blue(N);
        for (int b = 1; b < N; ++b) {
            for (int a = 0; a < b; ++a) {
                Graph& color = solver.val(edge[a][b]) > 0 ? red : blue;
                color[a] |= 1u << b;
                color[b] |= 1u << a;
            }
        }
        bool found_cycle = false;
        witness.clear();
        // Alternate the preferred separator to retain information about both colors.
        auto find_blue = [&] {
            for (int v = 0; v <= N - m; ++v) {
                tour[0] = v;
                if (cycle(blue, tour, 1, whole & ~((1u << (v + 1)) - 1))) return true;
            }
            return false;
        };
        bool found_tree = false;
        if (rounds % 2 == 0) found_cycle = find_blue();
        if (!found_cycle) found_tree = tree.embed(red, image, 0, whole);
        if (!found_cycle && !found_tree && rounds % 2 != 0) found_cycle = find_blue();
        if (found_cycle) {
            ++blue_rounds;
            for (int i = 0; i < m; ++i) witness.emplace_back(tour[i], tour[(i + 1) % m]);
        } else if (found_tree) {
            ++red_rounds;
            for (int a = 0; a < n; ++a)
                for (int b = a + 1; b < n; ++b)
                    if ((pattern[a] >> b) & 1) witness.emplace_back(image[a], image[b]);
        } else {
            status = "sat";
            std::ofstream out(prefix + ".red");
            for (int b = 1; b < N; ++b)
                for (int a = 0; a < b; ++a)
                    if ((red[a] >> b) & 1) out << a << ' ' << b << '\n';
            if (!out) return 2;
            break;
        }
        std::iota(relabel.begin(), relabel.end(), 0);
        for (int i = 0; i < labels; ++i) {
            std::vector<int> clause;
            for (auto [a, b] : witness)
                clause.push_back((found_cycle ? 1 : -1) * edge[relabel[a]][relabel[b]]);
            std::sort(clause.begin(), clause.end());
            bool inserted = clauses.insert(clause).second;
            if (!i && !inserted) throw std::runtime_error("Model violates preceding clause");
            if (inserted) {
                for (int literal : clause) solver.add(literal);
                solver.add(0);
            }
            std::shuffle(relabel.begin(), relabel.end(), random);
        }
    }
    solver.disconnect_terminator();
    std::ofstream out(prefix + ".cnf");
    out << "p cnf " << variables << ' ' << clauses.size() << '\n';
    for (const auto& clause : clauses) {
        for (int lit : clause) out << lit << ' ';
        out << "0\n";
    }
    if (!out) return 2;
    auto seconds = std::chrono::duration<double>(Clock::now() - start).count();
    std::cout << status << ' ' << rounds << ' ' << red_rounds << ' ' << blue_rounds
              << ' ' << clauses.size() << ' ' << seconds << '\n';
}
