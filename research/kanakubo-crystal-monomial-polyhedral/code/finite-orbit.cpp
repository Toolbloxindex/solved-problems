#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <unordered_set>
#include <utility>
#include <vector>

// Type E8, occurrences start at zero and the node numbering is one-based
// in the arguments. These records use the full support through layer 16.
constexpr int rank = 8;
constexpr int width = 16 * rank;
constexpr int cutoff = 15 * rank;
using Form = std::array<std::int8_t, width>;
using Block = std::array<std::int8_t, rank>;
using Edge = std::pair<int, int>;
constexpr std::array<Edge, 7> edges{{{0, 2}, {2, 3}, {1, 3}, {3, 4},
                                     {4, 5}, {5, 6}, {6, 7}}};

struct Hash {
    std::size_t operator()(const Form& form) const noexcept {
        std::uint64_t hash = 0x4128bb680346fdddULL;
        for (int p = 0; p < width; p += 8) {
            std::uint64_t word;
            std::memcpy(&word, form.data() + p, sizeof(word));
            hash ^= word + 0x9e3779b97f4a7c15ULL + (hash << 6) + (hash >> 2);
        }
        hash ^= hash >> 30;
        hash *= 0xbf58476d1ce4e5b9ULL;
        hash ^= hash >> 27;
        hash *= 0x94d049bb133111ebULL;
        return hash ^ (hash >> 31);
    }
};
using Layer = std::unordered_set<Form, Hash>;

std::array<std::vector<Edge>, width> beta_table(int root) {
    std::array<int, rank> distance{};
    distance.fill(-1);
    distance[root] = 0;
    for (int step = 0; step < rank; ++step) {
        for (auto [i, j] : edges) {
            if (distance[i] < 0 && distance[j] >= 0) distance[i] = distance[j] + 1;
            if (distance[j] < 0 && distance[i] >= 0) distance[j] = distance[i] + 1;
        }
    }

    std::array<std::vector<Edge>, width> beta;
    for (int p = 0; p < width; ++p) {
        int color = p % rank;
        beta[p].emplace_back(p, 1);
        beta[p].emplace_back(p + rank, 1);
        for (auto [i, j] : edges) {
            if (j == color) std::swap(i, j);
            if (i == color) {
                int neighbor = p - color + j;
                if (distance[j] < distance[i]) neighbor += rank;
                beta[p].emplace_back(neighbor, -1);
            }
        }
    }
    return beta;
}

Form moved(Form result, const std::vector<Edge>& beta, int sign) {
    for (auto [p, c] : beta) {
        if (p >= width) throw std::runtime_error("support exceeded the allocated layers");
        int value = result[p] + sign * c;
        if (value < std::numeric_limits<std::int8_t>::min() ||
            value > std::numeric_limits<std::int8_t>::max()) {
            throw std::runtime_error("coefficient overflow");
        }
        result[p] = static_cast<std::int8_t>(value);
    }
    return result;
}

void print_form(const Form& form) {
    std::cout << '[';
    bool comma = false;
    for (int p = 0; p < width; ++p) {
        if (form[p]) {
            if (comma) std::cout << ',';
            std::cout << '[' << p << ',' << int(form[p]) << ']';
            comma = true;
        }
    }
    std::cout << ']';
}

#ifndef ORBIT_LIBRARY
int main(int argc, char** argv) {
    if (argc != 2) throw std::runtime_error("usage: finite-orbit ROOT");
    int root = std::stoi(argv[1]) - 1;
    if (root < 0 || root >= rank) throw std::runtime_error("root outside 1..8");
    auto beta = beta_table(root);
    std::array<Block, rank> tail_needed{};
    for (int c = 0; c < rank; ++c) {
        for (auto [p, value] : beta[cutoff - rank + c]) {
            if (p < cutoff) tail_needed[c][p % rank] = value;
        }
    }
    std::array<bool, rank> has_coord{};
    std::array<bool, rank> has_tail{};

    Form seed{};
    seed[root] = 1;
    Layer previous;
    Layer current{seed};
    Layer next;
    std::uint64_t total = 0;
    std::uint64_t negative = 0;

    // Beta is triangular in the single indices of the adapted word. Thus
    // path length is determined by the form and only two adjacent earlier
    // frontiers are relevant, even when generation has many repeated paths.
    for (int height = 0; !current.empty(); ++height) {
        next.reserve(current.size() * 5 / 4);
        for (const Form& form : current) {
            int first = width;
            int positives = 0;
            int negatives = 0;
            int positive_p = -1;
            int negative_p = -1;
            for (int p = 0; p < width; ++p) {
                if (!form[p]) continue;
                first = std::min(first, p);
                if (form[p] > 0) {
                    ++positives;
                    positive_p = p;
                    next.insert(moved(form, beta[p], -1));
                } else {
                    ++negatives;
                    negative_p = p;
                    ++negative;
                    if (p < rank || !previous.contains(moved(form, beta[p - rank], 1))) {
                        std::cout << "{\"escape_position\":" << p << ",\"height\":" << height
                                  << ",\"form\":";
                        print_form(form);
                        std::cout << '}' << std::endl;
                        throw std::runtime_error("negative action escaped the preceding frontier");
                    }
                }
            }

            if (positives == 1 && positive_p < rank && form[positive_p] == 1 &&
                ((negatives == 1 && negative_p >= rank && form[negative_p] == -1) ||
                 (negatives == 0 && positive_p == root)) && !has_coord[positive_p]) {
                has_coord[positive_p] = true;
                std::cout << "{\"coord\":" << positive_p << ",\"form\":";
                print_form(form);
                std::cout << '}' << std::endl;
            }

            if (first < cutoff) {
                Block block{};
                std::copy_n(form.begin() + first / rank * rank, rank, block.begin());
                for (int c = 0; c < rank; ++c) {
                    if (!has_tail[c] && block == tail_needed[c]) {
                        has_tail[c] = true;
                        std::cout << "{\"tail\":" << c << ",\"shift\":"
                                  << (14 - first / rank) << ",\"form\":";
                        print_form(form);
                        std::cout << '}' << std::endl;
                    }
                }
            }
        }
        total += current.size();
        std::cout << "{\"height\":" << height << ",\"size\":" << current.size() << "}"
                  << std::endl;
        previous.clear();
        previous.swap(current);
        current.swap(next);
    }
    std::cout << "{\"root\":" << root + 1 << ",\"total\":" << total
              << ",\"negative_edges\":" << negative << ",\"coordinates\":"
              << std::count(has_coord.begin(), has_coord.end(), true)
              << ",\"tail_forms\":" << std::count(has_tail.begin(), has_tail.end(), true)
              << '}' << std::endl;
}
#endif
