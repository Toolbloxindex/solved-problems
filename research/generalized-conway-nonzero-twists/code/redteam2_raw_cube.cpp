// Independent, small-diagram check of Sano's e_2 over F_3.
// This evaluates full closed resolutions and uses no YUI or tangle reduction.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <ranges>
#include <stdexcept>
#include <utility>
#include <vector>

using Mask = unsigned;
using Term = std::pair<int, int>;
using Column = std::vector<Term>;
using Darts = std::vector<int>;
constexpr int max_crossings = 16;

struct Resolution {
    std::array<int, 4 * max_crossings> circle{};
    int count = 0;
};

struct Cube {
    int crossings, negative = 0;
    Darts edge;
    std::vector<Resolution> resolution;
    std::array<std::array<int, max_crossings>, max_crossings> pair{};

    explicit Cube(const std::vector<std::array<int, 4>>& pd)
        : crossings(pd.size()), edge(4 * crossings), resolution(1u << crossings) {
        std::vector<int> unmatched(2 * crossings, -1);
        for (int d = 0; d < 4 * crossings; ++d) {
            int& mate = unmatched.at(pd[d / 4][d % 4]);
            if (mate < 0) {
                mate = d;
            } else {
                edge[d] = mate;
                edge[mate] = d;
                mate = -1;
            }
        }
        std::vector<int> walk;
        int dart = 0;
        do {
            assert(walk.size() < 2 * pd.size());
            assert(dart % 4 != 2);
            negative += dart % 4 == 1;
            walk.push_back(dart / 4);
            dart = edge[dart ^ 2];
        } while (dart != 0);
        assert(walk.size() == 2 * pd.size());
        for (int s = 0; s < int(walk.size()); ++s) {
            for (int t = s + 1; t < int(walk.size()); ++t) {
                int a = walk[s], b = walk[t];
                // Coefficient of chi_a chi_b (a<b) after anticommuting.
                if (a != b) pair[std::min(a, b)][std::max(a, b)] +=
                    ((s + t) % 2 == 0 ? 1 : -1) * (a < b ? 1 : -1);
            }
        }
        for (Mask state = 0; state < resolution.size(); ++state) {
            auto& r = resolution[state];
            r.circle.fill(-1);
            for (int d = 0; d < 4 * crossings; ++d) {
                if (r.circle[d] >= 0) continue;
                int p = d;
                do {
                    const int q = p ^ (state & (1u << (p / 4)) ? 3 : 1);
                    r.circle[p] = r.circle[q] = r.count;
                    p = edge[q];
                } while (p != d);
                ++r.count;
            }
        }
    }

    template<class Emit>
    void saddle(Mask source, Mask target, Mask labels, int crossing, Emit emit) const {
        const auto& from = resolution[source];
        const auto& to = resolution[target];
        const int base = 4 * crossing;
        const int old_0 = from.circle[base];
        const int new_0 = to.circle[base];
        int old_1 = old_0, new_1 = new_0;
        for (int i = 1; i < 4; ++i) {
            if (from.circle[base + i] != old_0) old_1 = from.circle[base + i];
            if (to.circle[base + i] != new_0) new_1 = to.circle[base + i];
        }
        Mask other = labels & ~((1u << old_0) | (1u << old_1));
        Mask transformed = 0;
        for (int d = 0; other; ++d) {
            const Mask old = 1u << from.circle[d];
            if (other & old) {
                transformed |= 1u << to.circle[d];
                other ^= old;
            }
        }
        const bool x = labels & (1u << old_0);
        const bool y = labels & (1u << old_1);
        if (old_0 == old_1) {
            assert(new_0 != new_1);
            if (x) emit(transformed | (1u << new_0) | (1u << new_1));
            else {
                emit(transformed | (1u << new_0));
                emit(transformed | (1u << new_1));
            }
        } else {
            assert(new_0 == new_1);
            if (!(x && y)) emit(transformed | (Mask(x || y) << new_0));
        }
    }

    static int edge_sign(Mask state, int crossing) {
        return std::popcount(state & ((1u << crossing) - 1)) % 2 ? -1 : 1;
    }

    template<class Emit>
    void differential(Mask s, Mask labels, Emit emit) const {
        for (int c = 0; c < crossings; ++c) {
            if (s & (1u << c)) continue;
            Mask t = s | (1u << c);
            saddle(s, t, labels, c, [&](Mask l) { emit(t, l, edge_sign(s, c)); });
        }
    }

    template<class Emit>
    void e(Mask s, Mask labels, Emit emit) const {
        for (int a = 0; a < crossings; ++a) {
            if (!(s & (1u << a))) continue;
            for (int b = a + 1; b < crossings; ++b) {
                if (!(s & (1u << b)) || pair[a][b] == 0) continue;
                Mask middle = s ^ (1u << b), target = middle ^ (1u << a);
                const int coefficient = pair[a][b] * edge_sign(s, b) * edge_sign(middle, a);
                saddle(s, middle, labels, b, [&](Mask m) {
                    saddle(middle, target, m, a, [&](Mask l) { emit(target, l, coefficient); });
                });
            }
        }
    }
};

struct Grading {
    std::vector<int> start;
    std::vector<std::vector<Mask>> labels;
    std::vector<Mask> order;
    int size = 0;

    Grading(const Cube& cube, int degree, int quantum)
        : start(cube.resolution.size(), -1), labels(start.size()) {
        const int weight = degree + cube.negative;
        const int shift = 3 * cube.negative - cube.crossings - weight;
        for (Mask s = 0; s < start.size(); ++s) {
            if (std::popcount(s) != weight) continue;
            const int circles = cube.resolution[s].count;
            const int doubled_dots = quantum - shift + circles;
            if (doubled_dots % 2 || doubled_dots < 0 || doubled_dots > 2 * circles) continue;
            for (Mask l = 0; l < (1u << circles); ++l) {
                if (std::popcount(l) * 2 == doubled_dots) labels[s].push_back(l);
            }
        }
        for (Mask s = start.size(); s-- > 0;) {
            if (labels[s].empty()) continue;
            start[s] = size;
            order.push_back(s);
            size += labels[s].size();
        }
    }

    int index(Mask s, Mask l) const {
        auto it = std::lower_bound(labels[s].begin(), labels[s].end(), l);
        if (it == labels[s].end() || *it != l) throw std::logic_error("map has wrong bidegree");
        return start[s] + (it - labels[s].begin());
    }

    template<class Visit>
    void each(Visit visit) const {
        for (auto s : std::views::reverse(order)) {
            for (Mask l : labels[s]) visit(s, l);
        }
    }
};

struct Rank {
    std::vector<Column> pivot;
    Column work;
    int rank = 0;

    explicit Rank(int rows) : pivot(rows) {}

    void add(Column column) {
        std::sort(column.begin(), column.end());
        std::size_t kept = 0;
        for (std::size_t i = 0; i < column.size();) {
            const int row = column[i].first;
            int sum = 0;
            do { sum += column[i++].second; } while (i < column.size() && column[i].first == row);
            sum = (sum % 3 + 3) % 3;
            if (sum) column[kept++] = {row, sum};
        }
        column.resize(kept);
        while (!column.empty()) {
            const auto [row, coefficient] = column.front();
            Column& current = pivot[row];
            if (current.empty()) {
                if (coefficient == 2) for (auto& [r, value] : column) value = 3 - value;
                current = std::move(column);
                ++rank;
                return;
            }
            work.clear();
            const int scale = 3 - coefficient;
            auto a = column.begin() + 1;
            auto b = current.begin() + 1;
            while (a != column.end() && b != current.end()) {
                if (a->first < b->first) work.push_back(*a++);
                else if (b->first < a->first) {
                    work.emplace_back(b->first, (scale * b->second) % 3);
                    ++b;
                } else {
                    const int sum = (a->second + scale * b->second) % 3;
                    if (sum) work.emplace_back(a->first, sum);
                    ++a;
                    ++b;
                }
            }
            work.insert(work.end(), a, column.end());
            for (; b != current.end(); ++b) work.emplace_back(b->first, (scale * b->second) % 3);
            column.swap(work);
        }
    }
};

int add_differential(const Cube& cube, const Grading& source, const Grading& target,
                     Rank& rank, int offset = 0) {
    source.each([&](Mask s, Mask labels) {
        Column column;
        cube.differential(s, labels, [&](Mask t, Mask l, int v) {
            column.emplace_back(offset + target.index(t, l), v);
        });
        rank.add(std::move(column));
    });
    return rank.rank;
}

int main() {
    std::vector<std::array<int, 4>> pd;
    for (std::array<int, 4> crossing; std::cin >> crossing[0] >> crossing[1] >> crossing[2] >> crossing[3];) {
        pd.push_back(crossing);
    }
    if (pd.empty() || pd.size() > max_crossings) throw std::invalid_argument("expected at most 16 crossings");
    const Cube cube(pd);
    const Grading prev(cube, -1, 1), to(cube, 0, 1), next(cube, 1, 1);
    const Grading before(cube, 1, -3), from(cube, 2, -3), after(cube, 3, -3);
    Rank block(after.size + to.size);
    const int r_prev = add_differential(cube, prev, to, block, after.size);
    std::cerr << "D(-1,1) rank " << r_prev << '\n';
    const auto rank_d = [&](const Grading& source, const Grading& target) {
        Rank rank(target.size);
        const int result = add_differential(cube, source, target, rank);
        std::cerr << "Differential rank " << result << '\n';
        return result;
    };
    const int r_next = rank_d(to, next);
    const int r_before = rank_d(before, from);
    const int r_after = rank_d(from, after);
    std::cerr << "Computed differential ranks " << r_prev << ' ' << r_next << ' '
              << r_before << ' ' << r_after << '\n';
    from.each([&](Mask s, Mask labels) {
        Column column;
        cube.differential(s, labels, [&](Mask t, Mask l, int v) {
            column.emplace_back(after.index(t, l), v);
        });
        cube.e(s, labels, [&](Mask t, Mask l, int v) {
            column.emplace_back(after.size + to.index(t, l), v);
        });
        block.add(std::move(column));
    });
    // rank(e on homology) = rank of the block on ker(d_from), modulo im(d_prev).
    std::cout << "Negative crossings " << cube.negative << "; dimensions H(2,-3), H(0,1) = "
              << from.size - r_before - r_after << ", " << to.size - r_prev - r_next
              << "; rank(e_2) = " << block.rank - r_prev - r_after << '\n';
}
