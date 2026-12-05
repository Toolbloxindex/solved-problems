// Compute Sano's obstruction map on small diagrams over F_5.
// Uses closed resolutions, then reduces its image on cycles modulo boundaries.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>

using Mask = uint32_t;
using Entry = std::pair<int, int>;
using Vector = std::vector<Entry>;
constexpr int max_crossings = 18;
constexpr int prime = 5;

int residue(int x) { return (x % prime + prime) % prime; }
int sign(Mask state, int position) {
    return std::popcount(state & ((Mask{1} << position) - 1)) % 2 ? -1 : 1;
}

// The sparse pivot basis never changes a stored vector. Generators may be
// reduced again in the same order to retrieve the coefficients of a relation.
class Basis {
    std::vector<Vector> pivots;
    Vector work;

public:
    int rank = 0;
    explicit Basis(int size) : pivots(size) {}

    static void normalize(Vector& v) {
        std::sort(v.begin(), v.end());
        int out = 0;
        for (size_t i = 0; i < v.size();) {
            int row = v[i].first;
            int value = 0;
            do { value += v[i++].second; } while (i < v.size() && v[i].first == row);
            if (residue(value)) v[out++] = {row, residue(value)};
        }
        v.resize(out);
    }

    bool insert(Vector v, auto on_subtract, auto on_insert) {
        normalize(v);
        while (!v.empty()) {
            auto [row, value] = v.front();
            if (pivots[row].empty()) {
                constexpr int inverse[] = {0, 1, 3, 2, 4};
                for (auto& [index, coefficient] : v) coefficient = coefficient * inverse[value] % prime;
                on_insert(row, inverse[value]);
                pivots[row] = std::move(v);
                ++rank;
                return true;
            }
            on_subtract(row, prime - value);
            add(v, pivots[row], prime - value);
        }
        return false;
    }

    bool insert(Vector v) {
        return insert(std::move(v), [](int, int) {}, [](int, int) {});
    }

    void add(Vector& v, const Vector& w, int scale) {
        work.clear();
        auto a = v.begin();
        auto b = w.begin();
        while (a != v.end() && b != w.end()) {
            if (a->first < b->first) work.push_back(*a++);
            else if (b->first < a->first) {
                work.emplace_back(b->first, b->second * scale % prime);
                ++b;
            } else {
                int value = (a->second + b->second * scale) % prime;
                if (value) work.emplace_back(a->first, value);
                ++a;
                ++b;
            }
        }
        work.insert(work.end(), a, v.end());
        for (; b != w.end(); ++b) work.emplace_back(b->first, b->second * scale % prime);
        v.swap(work);
    }
};

struct Partition {
    std::array<uint8_t, 2*max_crossings> by_arc{};
    std::array<uint8_t, 2*max_crossings> representative{};
    int circles = 0;
};

using PD = std::vector<std::array<int, 4>>;

class Cube {
    PD pd;
    std::array<std::array<int, max_crossings>, max_crossings> pairs{};

    Partition partition(Mask bits) const {
        std::array<int, 2*max_crossings> roots{};
        for (int i = 0; i < 2*size; ++i) roots[i] = i;
        auto root = [&](int a) {
            while (a != roots[a]) a = roots[a];
            return a;
        };
        auto join = [&](int a, int b) {
            a = root(a);
            b = root(b);
            roots[std::max(a, b)] = std::min(a, b);
        };
        for (int i = 0; i < size; ++i) {
            const auto& p = pd[i];
            int neighbor = (bits >> i & 1) ? 3 : 1;
            join(p[0], p[neighbor]);
            join(p[2], p[neighbor ^ 2]);
        }
        Partition p;
        for (int arc = 0; arc < 2*size; ++arc) {
            int rep = root(arc);
            if (rep == arc) {
                p.by_arc[rep] = p.circles;
                p.representative[p.circles++] = rep;
            }
            p.by_arc[arc] = p.by_arc[rep];
        }
        return p;
    }

    void saddle(Mask start, Mask finish, int c, Mask dots, auto emit) const {
        const auto& from = states[start];
        const auto& to = states[finish];
        const auto& p = pd[c];
        const int from_pair = (start >> c & 1) ? 3 : 1;
        const int to_pair = from_pair ^ 2;
        const int a = from.by_arc[p[0]], b = from.by_arc[p[from_pair ^ 2]];
        const int u = to.by_arc[p[0]], v = to.by_arc[p[to_pair ^ 2]];
        Mask other = dots & ~((Mask{1} << a) | (Mask{1} << b));
        Mask image = 0;
        while (other) {
            int label = std::countr_zero(other);
            image |= Mask{1} << to.by_arc[from.representative[label]];
            other &= other - 1;
        }
        const bool x = dots >> a & 1, y = dots >> b & 1;
        if (a == b) {
            assert(u != v);
            if (x) emit(image | (Mask{1} << u) | (Mask{1} << v));
            else {
                emit(image | (Mask{1} << u));
                emit(image | (Mask{1} << v));
            }
        } else {
            assert(u == v);
            if (!(x && y)) emit(image | (Mask(x || y) << u));
        }
    }

public:
    const int size;
    int negative = 0;
    std::vector<Partition> states;

    explicit Cube(PD input) : pd(std::move(input)), size(pd.size()) {
        assert(size <= max_crossings);
        std::array<int, 2*max_crossings> incoming{};
        for (int i = 0; i < size; ++i) {
            incoming[pd[i][0]] = i;
            // figure2.py labels in traversal order. The over-in label is
            // the one whose successor is the other label on its strand.
            bool positive = (pd[i][3] + 1) % (2*size) == pd[i][1];
            assert(positive || (pd[i][1] + 1) % (2*size) == pd[i][3]);
            assert((pd[i][0] + 1) % (2*size) == pd[i][2]);
            negative += !positive;
            incoming[pd[i][positive ? 3 : 1]] = i;
        }
        for (int passage = 0; passage < 2*size; ++passage) {
            for (int earlier = 0; earlier < passage; ++earlier) {
                int a = incoming[earlier], b = incoming[passage];
                int coefficient = (earlier + passage) % 2 ? -1 : 1;
                // Reverse saddles anticommute between distinct crossings.
                if (a < b) pairs[a][b] += coefficient;
                if (b < a) pairs[b][a] -= coefficient;
            }
        }
        for (Mask state = 0; state < (Mask{1} << size); ++state)
            states.push_back(partition(state));
    }

    void differential(Mask s, Mask dots, auto emit) const {
        for (int c = 0; c < size; ++c) {
            if (s >> c & 1) continue;
            Mask t = s | (Mask{1} << c);
            saddle(s, t, c, dots, [&](Mask label) { emit(t, label, sign(s, c)); });
        }
    }

    void obstruction(Mask s, Mask dots, auto emit) const {
        for (int b = 0; b < size; ++b) {
            if (!(s >> b & 1)) continue;
            Mask middle = s ^ (Mask{1} << b);
            for (int a = 0; a < b; ++a) {
                if (!(s >> a & 1) || !pairs[a][b]) continue;
                Mask t = middle ^ (Mask{1} << a);
                int factor = pairs[a][b] * sign(s, b) * sign(middle, a);
                saddle(s, middle, b, dots, [&](Mask m) {
                    saddle(middle, t, a, m, [&](Mask label) { emit(t, label, factor); });
                });
            }
        }
    }
};

struct GradedSpace {
    std::vector<std::vector<Mask>> labels;
    std::vector<int> offset;
    int size = 0;

    GradedSpace(const Cube& cube, int degree, int quantum)
        : labels(cube.states.size()), offset(labels.size()) {
        int ones = degree + cube.negative;
        int shift = 3*cube.negative - cube.size - ones;
        for (Mask s = labels.size(); s-- > 0;) {
            if (std::popcount(s) != ones) continue;
            int circles = cube.states[s].circles;
            int dots = quantum - shift + circles;
            if (dots < 0 || dots > 2*circles || dots % 2) continue;
            offset[s] = size;
            for (Mask m = 0; m < (Mask{1} << circles); ++m)
                if (2*std::popcount(m) == dots) labels[s].push_back(m);
            size += labels[s].size();
        }
    }

    int index(Mask s, Mask dots) const {
        const auto& row = labels[s];
        auto found = std::lower_bound(row.begin(), row.end(), dots);
        assert(found != row.end() && *found == dots);
        return offset[s] + (found - row.begin());
    }

    void each(auto emit) const {
        for (Mask s = 0; s < labels.size(); ++s)
            for (Mask dots : labels[s]) emit(s, dots);
    }
};

Vector differential(const Cube& cube, const GradedSpace& target, Mask s, Mask dots) {
    Vector column;
    cube.differential(s, dots, [&](Mask t, Mask label, int value) {
        column.emplace_back(target.index(t, label), value);
    });
    return column;
}

int differential_rank(const Cube& cube, const GradedSpace& source, const GradedSpace& target) {
    Basis basis(target.size);
    source.each([&](Mask s, Mask dots) { basis.insert(differential(cube, target, s, dots)); });
    return basis.rank;
}

int main() {
    PD input;
    for (std::array<int, 4> p; std::cin >> p[0] >> p[1] >> p[2] >> p[3];) input.push_back(p);
    Cube cube(input);
    GradedSpace minus_one(cube, -1, 1), zero(cube, 0, 1), one(cube, 1, 1);
    GradedSpace before(cube, 1, -3), source(cube, 2, -3), after(cube, 3, -3);
    std::cout << "crossings=" << cube.size << " negatives=" << cube.negative
              << " source chain dimension=" << source.size
              << " target chain dimension=" << zero.size << std::endl;
    Basis target(zero.size);
    minus_one.each([&](Mask s, Mask dots) { target.insert(differential(cube, zero, s, dots)); });
    int boundaries = target.rank;
    int target_homology = zero.size - boundaries - differential_rank(cube, zero, one);
    std::cout << "target boundaries=" << boundaries << " target homology=" << target_homology << std::endl;

    Basis constraints(after.size);
    std::vector<Vector> images(after.size);
    Basis image_operations(0); // Reuses the sparse vector-add work buffer.
    source.each([&](Mask s, Mask dots) {
        Vector image;
        cube.obstruction(s, dots, [&](Mask t, Mask label, int value) {
            image.emplace_back(zero.index(t, label), value);
        });
        Basis::normalize(image);
        bool has_pivot = constraints.insert(differential(cube, after, s, dots),
            [&](int row, int scale) { image_operations.add(image, images[row], scale); },
            [&](int row, int scale) {
                for (auto& [index, coefficient] : image) coefficient = coefficient * scale % prime;
                images[row] = std::move(image);
            });
        if (!has_pivot) target.insert(std::move(image));
    });
    int induced_rank = target.rank - boundaries;
    std::cout << "cycles in source=" << source.size - constraints.rank
              << " rank on homology=" << induced_rank << std::endl;
    int source_homology = source.size - constraints.rank - differential_rank(cube, before, source);
    std::cout << "F5 homology dimensions (source,target) " << source_homology << ","
              << target_homology << "; rank " << induced_rank << std::endl;
    return induced_rank == target_homology ? 0 : 1;
}
