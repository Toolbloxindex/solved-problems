// Reuse the Stage 1 partition-incidence assembly and exact F_2 elimination.
#define LTS_PARTITION_INCIDENCE_LIBRARY
#include "parity_rank.cpp"

#include <array>
#include <map>

constexpr int N = 12;
using Pattern = std::array<int, 4>;

Pattern ordered(Pattern pair) {
    if (pair[0] > pair[1]) std::swap(pair[0], pair[1]);
    if (pair[2] > pair[3]) std::swap(pair[2], pair[3]);
    if (pair[0] > pair[2]) {
        std::swap(pair[0], pair[2]);
        std::swap(pair[1], pair[3]);
    }
    return pair;
}

bool extends_eight(const State& state, const Pattern& removed) {
    unsigned skip = 0;
    for (int i : removed) skip |= 1u << i;
    int current = 0;
    unsigned residues = 1;
    for (int i = 0; i < N; ++i) {
        if (!(skip & (1u << i))) {
            current = (current + state[i]) % 5;
            residues |= 1u << current;
        }
    }
    return current == 0 && residues != 31;
}

class Patterns {
public:
    std::vector<Pattern> representatives;
    std::vector<unsigned> sizes;
    std::vector<std::pair<Pattern, unsigned>> labelled;

    Patterns() {
        std::map<Pattern, unsigned> orbits;
        for (int a = 0; a < N; ++a) {
            for (int b = a + 1; b < N; ++b) {
                for (int c = b + 1; c < N; ++c) {
                    for (int d = c + 1; d < N; ++d) {
                        for (const Pattern& pattern : {Pattern{a,b,c,d}, Pattern{a,c,b,d},
                                                       Pattern{a,d,b,c}}) {
                            Pattern canonical = pattern;
                            for (int r = 0; r < N; ++r) {
                                for (int sign : {-1, 1}) {
                                    Pattern image = pattern;
                                    for (int& v : image) v = (r + sign*v + N) % N;
                                    canonical = std::min(canonical, ordered(image));
                                }
                            }
                            auto [position, fresh] = orbits.emplace(canonical, orbits.size());
                            if (fresh) {
                                representatives.push_back(canonical);
                                sizes.push_back(0);
                            }
                            labelled.emplace_back(pattern, position->second);
                            ++sizes[position->second];
                        }
                    }
                }
            }
        }
    }
};

int main() {
    auto start = Clock::now();
    Patterns patterns;
    std::vector<unsigned> bad_counts(patterns.sizes.size());
    std::vector<State> witnesses(patterns.sizes.size());
    std::vector<unsigned> pattern_indices;
    constexpr unsigned cycle_row_count = 5697;
    constexpr unsigned sketch_columns = 2048;
    ColumnOrbits columns(N);
    Basis cycle(columns.count);
    std::vector<Basis> extra;
    for (unsigned i = 0; i < patterns.sizes.size(); ++i) extra.emplace_back(sketch_columns);
    unsigned good = 0;
    unsigned total = 0;
    unsigned evaluated = 0;
    const int inverse[] = {0, 1, 3, 2, 4};
    std::vector<bool> used(1u << (2*N));
    std::vector<State> bad_states;
    for (unsigned tail = 0; tail < (1u << (2*(N-2))); ++tail) {
        State state(N, 1);
        int sum = 1;
        for (int i = 1; i < N-1; ++i) {
            state[i] = 1 + ((tail >> (2*(i-1))) & 3);
            sum += state[i];
        }
        int last = (5 - sum % 5) % 5;
        if (!last) continue;
        state.back() = last;
        unsigned word = (tail << 2) | ((last-1u) << (2*(N-1)));
        if (used[word]) continue;
        ++total;
        for (int r = 0; r < N; ++r) {
            for (int sign : {-1, 1}) {
                unsigned image = 0;
                for (int i = 0; i < N; ++i) {
                    int value = state[(r + sign*i + N) % N] * inverse[state[r]] % 5;
                    image |= (value-1u) << (2*i);
                }
                used[image] = true;
            }
        }
        if (extends(state)) {
            ++good;
            cycle.insert(columns.row(state));
        } else {
            bad_states.push_back(std::move(state));
        }
    }
    std::cout << "labelled=" << patterns.labelled.size() << " pattern_orbits=" << patterns.sizes.size()
              << " total_boundary_orbits=" << total << " good_boundary_orbits=" << good
              << " cycle_rank_mod2=" << cycle.rank << std::endl;
    if (good != cycle_row_count) throw std::logic_error("unexpected cycle row count");
    for (const State& state : bad_states) {
        pattern_indices.clear();
        std::vector<bool> supported(patterns.sizes.size());
        for (const auto& [p, id] : patterns.labelled) {
            if (supported[id] || state[p[0]] + state[p[1]] != 5
                || state[p[2]] + state[p[3]] != 5 || !extends_eight(state, p)) continue;
            supported[id] = true;
            ++bad_counts[id];
            if (witnesses[id].empty() && p == patterns.representatives[id]) witnesses[id] = state;
            if (cycle.rank + extra[id].rank <= good) pattern_indices.push_back(id);
        }
        if (pattern_indices.empty()) continue;
        ++evaluated;
        Row residual = cycle.remainder(columns.row(state));
        Row sketch(residual.end()-sketch_columns/64, residual.end());
        for (unsigned id : pattern_indices) extra[id].insert(sketch);
    }
    // The rank scan uses orbit representatives only. Find direct witnesses in
    // actual coordinates by moving each successful labelled pattern back.
    for (unsigned id = 0; id < patterns.sizes.size(); ++id) {
        const auto& p = patterns.representatives[id];
        if (witnesses[id].empty()) {
            for (const State& state : bad_states) {
                for (int r = 0; r < N && witnesses[id].empty(); ++r) {
                    for (int sign : {-1, 1}) {
                        State image(N);
                        for (int i = 0; i < N; ++i) image[i] = state[(r+sign*i+N)%N];
                        if (image[p[0]]+image[p[1]] == 5 && image[p[2]]+image[p[3]] == 5
                            && extends_eight(image, p)) {
                            witnesses[id] = std::move(image);
                            break;
                        }
                    }
                }
                if (!witnesses[id].empty()) break;
            }
        }
        if (witnesses[id].empty()) throw std::logic_error("pattern without a witness");
        std::cout << "pairs=" << p[0] << ',' << p[1] << '/' << p[2] << ',' << p[3]
                  << " orbit_size=" << patterns.sizes[id] << " bad_orbits=" << bad_counts[id]
                  << " union_rank_lower=" << cycle.rank + extra[id].rank << " witness=";
        for (int value : witnesses[id]) std::cout << value;
        std::cout << '\n';
    }
    std::cout << "evaluated_rows=" << evaluated << " wall_s="
              << std::chrono::duration<double>(Clock::now()-start).count() << '\n';
}
