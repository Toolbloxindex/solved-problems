// Pre-filter patch sets on simple spherical quadrangulations from plantri.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Mask = std::uint64_t;
constexpr int capacity = 40;

struct Candidate {
    int crossing;
    Mask corners;
    Mask neighborhood;
};

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::string header(15, '\0');
    std::cin.read(header.data(), header.size());
    if (header != ">>planar_code<<") return 1;

    std::uint64_t maps = 0;
    std::array<std::uint64_t, 4> candidates{}, r3_counts{}, r4_counts{};
    int n = 0;
    while ((n = std::cin.get()) != EOF) {
        if (n < 4 || n > capacity) return 2;
        ++maps;
        int next[capacity][capacity];
        int face[capacity][capacity];
        std::array<std::vector<int>, capacity> neighbors;
        std::array<Mask, capacity> near{};
        for (int u = 0; u < n; ++u) {
            for (int x = std::cin.get(); x > 0; x = std::cin.get()) {
                const int v = x - 1;
                if (v >= n) return 3;
                neighbors[u].push_back(v);
                near[u] |= Mask{1} << v;
                face[u][v] = -1;
            }
            if (neighbors[u].empty() || !std::cin) return 4;
            int previous = neighbors[u].back();
            for (int v : neighbors[u]) {
                next[u][previous] = v;
                previous = v;
            }
        }

        // Each directed dual edge is a dart of exactly one quadrangular face.
        // Paired darts of the shadow are the two directions of one dual edge.
        std::vector<std::array<std::array<int, 2>, 4>> darts;
        std::vector<Candidate> usable;
        for (int a = 0; a < n; ++a) {
            for (int b : neighbors[a]) {
                if (face[a][b] != -1) continue;
                int u = a;
                int v = b;
                const int crossing = static_cast<int>(darts.size());
                std::array<std::array<int, 2>, 4> row{};
                Mask corners = 0;
                Mask seen = 0;
                Mask repeated = 0;
                for (int j = 0; j < 4; ++j) {
                    if (face[u][v] != -1) return 5;
                    face[u][v] = 4 * crossing + j;
                    row[j] = {u, v};
                    corners |= Mask{1} << u;
                    repeated |= seen & near[u];
                    seen |= near[u];
                    const int w = next[v][u];
                    u = v;
                    v = w;
                }
                if (u != a || v != b || std::popcount(corners) != 4) return 6;
                darts.push_back(row);
                // R2 forbids any outside face adjacent to two of these corners.
                if ((repeated & ~corners) == 0) usable.push_back({crossing, corners, seen});
            }
        }
        if (static_cast<int>(darts.size()) != n - 2) return 7;
        if (usable.empty()) continue;

        // Distinct selected faces are compatible iff their corner sets have
        // distance at least three in the dual. This enforces R1 and R2 together.
        auto compatible = [](const Candidate& x, const Candidate& y) {
            return ((x.corners & y.corners) | (x.neighborhood & y.neighborhood) |
                    (x.neighborhood & y.corners)) == 0;
        };
        std::vector<std::pair<Mask, Mask>> sets;
        for (std::size_t i = 0; i < usable.size(); ++i) {
            const auto& a = usable[i];
            ++candidates[1];
            sets.emplace_back(Mask{1} << a.crossing, a.corners);
            for (std::size_t j = i + 1; j < usable.size(); ++j) {
                const auto& b = usable[j];
                if (!compatible(a, b)) continue;
                const Mask pair = (Mask{1} << a.crossing) | (Mask{1} << b.crossing);
                ++candidates[2];
                sets.emplace_back(pair, a.corners | b.corners);
                for (std::size_t k = j + 1; k < usable.size(); ++k) {
                    const auto& c = usable[k];
                    if (!compatible(a, c) || !compatible(b, c)) continue;
                    ++candidates[3];
                    sets.emplace_back(pair | (Mask{1} << c.crossing),
                                      a.corners | b.corners | c.corners);
                }
            }
        }

        const int crossings = n - 2;
        std::array<int, 4 * capacity> mate{};
        std::array<Mask, capacity> incident{};
        for (int v = 0; v < crossings; ++v) {
            for (int j = 0; j < 4; ++j) {
                const auto [a, b] = darts[v][j];
                mate[4 * v + j] = face[b][a];
                incident[a] |= Mask{1} << v;
            }
        }
        std::vector<int> order{0};
        std::array<int, capacity> alternating{};
        alternating.fill(-1);
        alternating[0] = 0;
        for (std::size_t i = 0; i < order.size(); ++i) {
            const int v = order[i];
            for (int d = 4 * v; d < 4 * v + 4; ++d) {
                const int m = mate[d];
                const int w = m / 4;
                const int required = alternating[v] ^ ((d ^ m) & 1) ^ 1;
                if (alternating[w] == -1) {
                    alternating[w] = required;
                    order.push_back(w);
                } else if (alternating[w] != required) {
                    return 8;
                }
            }
        }
        if (static_cast<int>(order.size()) != crossings) return 9;

        bool written = false;
        for (const auto& [centers, marked_faces] : sets) {
            Mask boundary = centers;
            for (Mask left = centers; left; left &= left - 1) {
                const int v = std::countr_zero(left);
                for (int d = 4 * v; d < 4 * v + 4; ++d)
                    boundary |= Mask{1} << (mate[d] / 4);
            }
            std::vector<int> alternating_edges;
            bool r3 = true;
            for (int d = 0; d < 4 * crossings; ++d) {
                if (d > mate[d]) continue;
                const auto [a, b] = darts[d / 4][d % 4];
                if (marked_faces & ((Mask{1} << a) | (Mask{1} << b))) continue;
                const Mask x = incident[a] & boundary;
                const Mask y = incident[b] & boundary;
                if (x && y && std::popcount(x | y) > 1) {
                    r3 = false;
                    break;
                }
                alternating_edges.push_back(d);
            }
            if (!r3) continue;
            ++r3_counts[std::popcount(centers)];

            for (int mirror = 0; mirror < 2; ++mirror) {
                auto over = [&](int v) { return alternating[v] ^ ((centers >> v) & 1) ^ mirror; };
                Mask critical = centers;
                for (Mask left = centers; left; left &= left - 1) {
                    const int v = std::countr_zero(left);
                    const int d = 4 * v + (over(v) ^ 1);
                    critical |= (Mask{1} << (mate[d] / 4)) |
                                (Mask{1} << (mate[d + 2] / 4));
                }

                std::array<Mask, capacity> bar_sources{};
                Mask bars = 0;
                for (Mask left = critical & ~centers; left; left &= left - 1) {
                    const int v = std::countr_zero(left);
                    const int d = 4 * v + over(v);
                    for (int bar : {d, d + 2}) {
                        const int w = mate[bar] / 4;
                        if (!(critical & (Mask{1} << w))) {
                            bars |= Mask{1} << w;
                            bar_sources[w] |= Mask{1} << v;
                        }
                    }
                }
                bool r4 = true;
                for (int d : alternating_edges) {
                    const auto [a, b] = darts[d / 4][d % 4];
                    const Mask endpoints = (Mask{1} << (d / 4)) | (Mask{1} << (mate[d] / 4));
                    for (Mask x = incident[a] & bars; x && r4; x &= x - 1) {
                        const int u = std::countr_zero(x);
                        for (Mask y = (incident[b] & bars) & ~(Mask{1} << u); y; y &= y - 1) {
                            if (!(bar_sources[u] & bar_sources[std::countr_zero(y)] & endpoints)) {
                                r4 = false;
                                break;
                            }
                        }
                    }
                    if (!r4) break;
                }
                if (!r4) continue;
                ++r4_counts[std::popcount(centers)];
                if (!written) {
                    std::cout << maps;
                    for (int d = 0; d < 4 * crossings; ++d) std::cout << ' ' << mate[d];
                    std::cout << " |";
                    written = true;
                }
                std::cout << ' ' << centers << ':' << mirror;
            }
        }
        if (written) std::cout << '\n';
    }
    std::cerr << "maps=" << maps << " candidates=" << candidates[1] << ','
              << candidates[2] << ',' << candidates[3]
              << " R3=" << r3_counts[1] << ',' << r3_counts[2] << ',' << r3_counts[3]
              << " R4=" << r4_counts[1] << ',' << r4_counts[2] << ',' << r4_counts[3] << '\n';
}
