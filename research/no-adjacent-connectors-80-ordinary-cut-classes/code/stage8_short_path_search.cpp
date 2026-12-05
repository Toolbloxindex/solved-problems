// Adapted from the Tomás Correia project Stage 7 mixed-cut search for the Stage 8 short-path reduction.
// Stage 7 paired and tripled closures for a two-edge cut with one suppression edge.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
#if defined(__BMI2__)
#include <immintrin.h>
#endif

namespace {
constexpr int cycle_size = 12;
using Boundary = std::array<int, 8>;
using Indices = std::vector<int>;
using Word = std::array<int, cycle_size>;
using Mask = std::vector<std::uint64_t>;

struct Basis {
    std::vector<std::uint64_t> pivots;
    int width;
    int rank = 0;
    explicit Basis(int w) : pivots(64 * w * w), width(w) {}
    void add(const Mask& input) {
        std::array<std::uint64_t, 54> row{};
        std::copy(input.begin(), input.end(), row.begin());
        for (int w = 0; w < width; ++w) {
            while (row[w]) {
                int pos = 64 * w + std::countr_zero(row[w]);
                auto pivot = pivots.begin() + pos * width;
                if (!pivot[w]) {
                    std::copy_n(row.begin(), width, pivot);
                    ++rank;
                    return;
                }
                for (int i = w; i < width; ++i) row[i] ^= pivot[i];
            }
        }
    }

    Mask reduce(const Mask& input) const {
        Mask row = input;
        for (int w = 0; w < width; ++w) {
            for (std::uint64_t pending = row[w]; pending;) {
                int bit = std::countr_zero(pending);
                int pos = 64 * w + bit;
                auto pivot = pivots.begin() + pos * width;
                if (pivot[w])
                    for (int j = w; j < width; ++j) row[j] ^= pivot[j];
                if (bit == 63) break;
                pending = row[w] & (~std::uint64_t{0} << (bit + 1));
            }
        }
        return row;
    }

    std::uint64_t free_mask(int w, int columns) const {
        std::uint64_t mask = 0;
        for (int pos = 64*w; pos < std::min(columns, 64*(w+1)); ++pos)
            if (!pivots[pos*width + w]) mask |= std::uint64_t{1} << (pos%64);
        return mask;
    }

    void reset() {
        std::ranges::fill(pivots, 0);
        rank = 0;
    }
};

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

struct Network {
    std::vector<Boundary> boundaries;
    std::vector<Indices> closures;
    std::vector<std::vector<unsigned>> closure_blocks;
    std::vector<std::vector<unsigned>> closure_splits;
    std::vector<Indices> memberships;
    int spokes;
    int rank;
    int width;
    std::vector<Mask> rows;

    void make_rows() {
        int n = spokes;
        rank = ((1 << (2*n)) + 10*(1 << n) + 20 + (n % 2 ? -44 : 44)) / 120;
        std::vector<std::vector<unsigned>> columns;
        std::vector<unsigned> blocks;
        auto partition = [&](auto&& recurse, unsigned unused) -> void {
            if (!unused) { columns.push_back(blocks); return; }
            unsigned first = unused & -unused, rest = unused ^ first;
            for (unsigned b = rest; b; b = (b - 1) & rest) {
                blocks.push_back(first | b);
                recurse(recurse, rest ^ b);
                blocks.pop_back();
            }
        };
        partition(partition, (1u << n) - 1);
        width = (columns.size() + 63) / 64;
        if (width > 54) throw std::runtime_error("row too wide");
        Basis whole(width);
        for (const auto& boundary : boundaries) {
            std::vector<bool> balanced(1u << n);
            std::vector<int> sums(1u << n);
            for (unsigned b = 1; b < (1u << n); ++b) {
                sums[b] = sums[b & (b-1)] + boundary[std::countr_zero(b)];
                balanced[b] = sums[b] % 5 == 0;
            }
            Mask row(width);
            for (std::size_t j = 0; j < columns.size(); ++j)
                if (std::ranges::all_of(columns[j], [&](unsigned b) { return balanced[b]; }))
                    row[j/64] |= std::uint64_t{1} << (j%64);
            whole.add(row);
            rows.push_back(std::move(row));
        }
        if (whole.rank != rank) throw std::runtime_error("bad rank bound");
        std::vector<int> selected;
        for (int p = 0; p < 64*width; ++p)
            if (whole.pivots[p * width + p / 64]) selected.push_back(p);
        int compact_width = (rank+63)/64;
        for (auto& row : rows) {
            Mask compact(compact_width);
            for (int j = 0; j < rank; ++j) {
                int p = selected[j];
                if ((row[p/64] >> (p%64)) & 1)
                    compact[j/64] |= std::uint64_t{1} << (j%64);
            }
            row = std::move(compact);
        }
        width = compact_width;
    }

    using TreeSplits = std::vector<std::vector<unsigned>>;

    static TreeSplits rooted_splits(unsigned leaves) {
        if (std::has_single_bit(leaves)) return {{}};
        TreeSplits result;
        unsigned rest = leaves & (leaves - 1);
        for (unsigned right = rest; right; right = (right - 1) & rest) {
            unsigned left = leaves ^ right;
            for (auto l : rooted_splits(left)) {
                if (!std::has_single_bit(left)) l.push_back(left);
                for (auto r : rooted_splits(right)) {
                    if (!std::has_single_bit(right)) r.push_back(right);
                    auto splits = l;
                    splits.insert(splits.end(), r.begin(), r.end());
                    result.push_back(std::move(splits));
                }
            }
        }
        return result;
    }

    Network(int spoke_count, int max_leaves) : spokes(spoke_count) {
        Boundary boundary{};
        boundary[0] = 1;
        auto enumerate = [&](auto&& recurse, int i, int sum) -> void {
            if (i == spokes - 1) {
                boundary[spokes - 1] = (5 - sum % 5) % 5;
                if (boundary[spokes - 1]) boundaries.push_back(boundary);
                return;
            }
            for (int value = 1; value <= 4; ++value) {
                boundary[i] = value;
                recurse(recurse, i + 1, sum + value);
            }
        };
        enumerate(enumerate, 1, 1);

        std::vector<std::array<unsigned char, 512>> sums(boundaries.size());
        for (std::size_t i = 0; i < boundaries.size(); ++i)
            for (unsigned b = 1; b < (1u << spokes); ++b)
                sums[i][b] = (sums[i][b & (b-1)] + boundaries[i][std::countr_zero(b)]) % 5;

        std::vector<unsigned> blocks, splits;
        auto partition = [&](auto&& recurse, unsigned unused) -> void {
            if (unused == 0) {
                Indices support;
                for (std::size_t i = 0; i < boundaries.size(); ++i)
                    if (std::ranges::all_of(blocks, [&](unsigned b) { return !sums[i][b]; })
                        && std::ranges::all_of(splits, [&](unsigned b) { return sums[i][b] != 0; }))
                        support.push_back(int(i));
                require(!support.empty(), "empty closure");
                closures.push_back(std::move(support));
                closure_blocks.push_back(blocks);
                closure_splits.push_back(splits);
                return;
            }
            unsigned first = unused & -unused, rest = unused ^ first;
            for (unsigned b = rest; b; b = (b - 1) & rest) {
                if (std::popcount(b) + 1 > max_leaves) continue;
                blocks.push_back(first | b);
                for (const auto& shape : rooted_splits(b)) {
                    auto before = splits.size();
                    splits.insert(splits.end(), shape.begin(), shape.end());
                    recurse(recurse, rest ^ b);
                    splits.resize(before);
                }
                blocks.pop_back();
            }
        };
        partition(partition, (1u << spokes) - 1);
        memberships.resize(boundaries.size());
        for (std::size_t c = 0; c < closures.size(); ++c)
            for (int i : closures[c]) memberships[i].push_back(int(c));
        make_rows();
    }
};

std::string key(const Word& word) {
    std::string best(cycle_size, '9');
    for (int direction : {-1, 1})
        for (int start = 0; start < cycle_size; ++start) {
            std::string transformed;
            for (int j = 0; j < cycle_size; ++j)
                transformed.push_back(char('0' + word[(cycle_size + start + direction * j) % cycle_size]));
            best = std::min(best, transformed);
        }
    if (std::ranges::count(word, 0) == cycle_size/2) {
        Word exchanged;
        std::ranges::transform(word, exchanged.begin(), [](int bit) { return 1 - bit; });
        for (int direction : {-1, 1})
            for (int start = 0; start < cycle_size; ++start) {
                std::string transformed;
                for (int j = 0; j < cycle_size; ++j)
                    transformed.push_back(char('0' + exchanged[(cycle_size + start + direction * j) % cycle_size]));
                best = std::min(best, transformed);
            }
    }
    return best;
}

std::map<std::string, int> orders(int spokes, int& labelled) {
    Word word{};
    std::fill(word.begin() + spokes, word.end(), 1);
    std::map<std::string, int> result;
    do {
        ++labelled;
        bool admissible = true;
        // A proper cyclic interval is the only type of part with two cycle crossings.
        // Zero crossings already cost at least four spokes; four or more suffice alone.
        for (int start = 0; start < cycle_size; ++start) {
            int cost = spokes;
            for (int len = 1; len < cycle_size; ++len) {
                int label = word[(start + len - 1) % cycle_size];
                cost += (label == 1) - (label == 0);
                if (cost < 2) admissible = false;
            }
        }
        if (admissible) ++result[key(word)];
    } while (std::next_permutation(word.begin(), word.end()));
    return result;
}

std::vector<Word> prefixes(const std::string& word, const Network& end, char label) {
    std::vector<Word> result;
    result.reserve(end.boundaries.size());
    for (const auto& boundary : end.boundaries) {
        int position = 0;
        int value = 0;
        Word prefix;
        for (int i = 0; i < cycle_size; ++i) {
            if (word[i] == label) value += boundary[position++];
            prefix[i] = value % 5;
        }
        require(position == end.spokes && value % 5 == 0,
                "invalid end prefix");
        result.push_back(prefix);
    }
    return result;
}

bool present(const Mask& mask, int index) {
    return (mask[index / 64] >> (index % 64)) & 1;
}

std::uint64_t extract_bits(std::uint64_t row, std::uint64_t mask) {
#if defined(__BMI2__)
    return _pext_u64(row, mask);
#else
    std::uint64_t result = 0;
    for (int i = 0; mask; ++i, mask &= mask - 1)
        result |= ((row >> std::countr_zero(mask)) & 1) << i;
    return result;
#endif
}

struct Quotient {
    const Basis& zero;
    const Network& end;
    const int dimension;
    const int width;
    Mask masks;
    std::vector<Mask> cache;

    Quotient(const Basis& zeros, const Network& network)
        : zero(zeros), end(network), dimension(end.rank - zero.rank),
          width((dimension + 63) / 64), masks(end.width), cache(end.rows.size()) {
        for (int w = 0; w < end.width; ++w) masks[w] = zero.free_mask(w, end.rank);
    }

    const Mask& row(int index) {
        if (zero.rank == 0) return end.rows[index];
        auto& compact = cache[index];
        if (!compact.empty()) return compact;
        const auto residual = zero.reduce(end.rows[index]);
        compact.resize(width);
        int start = 0;
        for (int w = 0; w < end.width; ++w) {
            if (!masks[w]) continue;
            const auto part = extract_bits(residual[w], masks[w]);
            int length = std::popcount(masks[w]);
            int offset = start % 64;
            compact[start/64] |= part << offset;
            if (offset + length > 64) compact[start/64 + 1] |= part >> (64-offset);
            start += length;
        }
        return compact;
    }
};

struct Search {
    const std::array<const Network*, 2> ends;
    std::array<std::vector<Mask>, 2> neighbors;
    std::uint64_t nodes = 0;
    std::uint64_t limit;
    std::array<Indices, 2> witness;
    std::string proof;
    bool use_rank;
    bool empty_compatibility;

    Search(const std::string& word, const Network& a, const Network& b, std::uint64_t node_limit,
           bool rank_enabled, bool empty, int required)
        : ends{&a, &b}, limit(node_limit), use_rank(rank_enabled), empty_compatibility(empty) {
        for (int s : {0, 1})
            neighbors[s].assign(ends[s]->boundaries.size(),
                                Mask((ends[1 - s]->boundaries.size() + 63) / 64));
        if (empty_compatibility) return;
        const auto left = prefixes(word, a, '0');
        const auto right = prefixes(word, b, '1');
        for (std::size_t i = 0; i < left.size(); ++i)
            for (std::size_t j = 0; j < right.size(); ++j) {
                int good_scales = 0;
                for (int t = 1; t <= 4 && good_scales < required; ++t) {
                    unsigned seen = 1;
                    for (int k = 0; k < cycle_size - 1 && seen != 31; ++k)
                        seen |= 1u << ((left[i][k] + t * right[j][k]) % 5);
                    good_scales += seen != 31;
                }
                if (good_scales < required) continue;
                neighbors[0][i][j / 64] |= std::uint64_t{1} << (j % 64);
                neighbors[1][j][i / 64] |= std::uint64_t{1} << (i % 64);
            }
    }

    struct Knowledge {
        std::array<Mask, 2> alive;
        std::array<Basis, 2> zeros;
        std::array<Indices, 2> closure_sizes;
        std::array<int, 2> empty{-1, -1};

        explicit Knowledge(const std::array<const Network*, 2>& ends)
            : zeros{Basis(ends[0]->width), Basis(ends[1]->width)} {
            for (int s : {0, 1}) {
                alive[s].assign((ends[s]->boundaries.size() + 63) / 64, ~std::uint64_t{0});
                for (const auto& rows : ends[s]->closures) closure_sizes[s].push_back(rows.size());
            }
        }
    };

    void remove(Knowledge& known, int side, int index) const {
        if (!present(known.alive[side], index)) return;
        known.alive[side][index / 64] &= ~(std::uint64_t{1} << (index % 64));
        for (int c : ends[side]->memberships[index])
            if (--known.closure_sizes[side][c] == 0) known.empty[side] = c;
        if (use_rank && known.zeros[side].rank < ends[side]->rank)
            known.zeros[side].add(ends[side]->rows[index]);
    }

    bool terminal(const Knowledge& known) {
        for (int s : {0, 1}) {
            if (known.empty[s] >= 0) {
                closure_node(s, known.empty[s]);
                return true;
            }
            if (known.zeros[s].rank == ends[s]->rank) {
                proof += "R " + std::to_string(s) + '\n';
                return true;
            }
        }
        return false;
    }

    bool propagate(Knowledge& known) {
        if (terminal(known)) return false;
        if (!use_rank) return true;
        bool changed;
        do {
            changed = false;
            for (int s : {1, 0}) {
                int t = 1 - s;
                Quotient quotient(known.zeros[t], *ends[t]);
                Basis test(quotient.width);
                for (std::size_t i = 0; i < ends[s]->boundaries.size(); ++i) {
                    if (!present(known.alive[s], i)) continue;
                    int possible = 0;
                    for (std::size_t j = 0; j < known.alive[t].size(); ++j)
                        possible += std::popcount(known.alive[t][j] & neighbors[s][i][j]);
                    if (possible < quotient.dimension) continue;
                    test.reset();
                    for (std::size_t j = 0; j < known.alive[t].size() && test.rank < quotient.dimension; ++j)
                        for (auto join = known.alive[t][j] & neighbors[s][i][j]; join; join &= join-1) {
                            test.add(quotient.row(int(64*j + std::countr_zero(join))));
                            if (test.rank == quotient.dimension) break;
                        }
                    if (test.rank == quotient.dimension) {
                        proof += "F " + std::to_string(s) + ' ' + std::to_string(i) + '\n';
                        remove(known, s, int(i));
                        if (terminal(known)) return false;
                        changed = true;
                    }
                }
            }
        } while (changed);
        return true;
    }

    void closure_node(int side, int closure) {
        const auto& blocks = ends[side]->closure_blocks[closure];
        const auto& splits = ends[side]->closure_splits[closure];
        proof += std::string(splits.empty() ? "C " : "T ") + std::to_string(side)
                 + ' ' + std::to_string(blocks.size());
        for (auto block : blocks) proof += ' ' + std::to_string(block);
        if (!splits.empty()) {
            proof += ' ' + std::to_string(splits.size());
            for (auto branch : splits) proof += ' ' + std::to_string(branch);
        }
        proof += '\n';
    }

    // status: 0 infeasible, 1 feasible, 2 budget exhausted.
    int solve(Knowledge known, std::array<Indices, 2>& chosen,
              const std::array<Indices, 2>& remaining) {
        if (++nodes > limit) return 2;
        if (!propagate(known)) return 0;
        if (remaining[0].empty() && remaining[1].empty()) {
            witness = chosen;
            return 1;
        }
        int side = -1;
        int selected = -1;
        int size = 1 << 30;
        for (int s : {0, 1})
            for (int closure : remaining[s])
                if (known.closure_sizes[s][closure] < size) {
                    side = s;
                    selected = closure;
                    size = known.closure_sizes[s][closure];
                }
        closure_node(side, selected);
        for (int i : ends[side]->closures[selected]) {
            if (!present(known.alive[side], i)) continue;
            auto next = known;
            int other = 1 - side;
            for (std::size_t j = 0; j < next.alive[other].size() && next.empty[other] == -1; ++j)
                for (auto join = next.alive[other][j] & neighbors[side][i][j]; join; join &= join - 1) {
                    remove(next, other, int(64 * j + std::countr_zero(join)));
                    if (next.empty[other] != -1) break;
                }
            auto pending = remaining;
            std::erase_if(pending[side], [&](int closure) {
                const auto& rows = ends[side]->closures[closure];
                return std::binary_search(rows.begin(), rows.end(), i);
            });
            chosen[side].push_back(i);
            int status = solve(next, chosen, pending);
            if (status != 0) return status;
            chosen[side].pop_back();
        }
        return 0;
    }

    int run() {
        std::array<Indices, 2> pending;
        for (int s : {0, 1}) {
            pending[s].resize(ends[s]->closures.size());
            std::iota(pending[s].begin(), pending[s].end(), 0);
        }
        std::array<Indices, 2> chosen;
        int status = solve(Knowledge(ends), chosen, pending);
        if (status == 1) {
            for (int s : {0, 1})
                for (const auto& rows : ends[s]->closures)
                    require(std::ranges::any_of(witness[s], [&](int i) {
                        return std::binary_search(rows.begin(), rows.end(), i);
                    }), "witness does not meet a closure");
            for (int i : witness[0])
                for (int j : witness[1])
                    require(!present(neighbors[0][i], j), "witness has a compatible pair");
        }
        return status;
    }
};
}

int main(int argc, char** argv) try {
    require(argc == 4 || argc == 5, "usage: stage8_short_path_search <4|5|6> <2|3|4> <node limit> [order]");
    const int spokes = std::stoi(argv[1]);
    const int required = std::stoi(argv[2]);
    require(spokes >= 4 && spokes <= 6 && required >= 2 && required <= 4, "invalid split or threshold");
    auto limit = std::stoull(argv[3]);
    const int max_leaves = std::getenv("STAGE8_ALL_TREES") ? 8
                         : std::getenv("STAGE8_QUARTET") ? 4 : 3;
    Network left(spokes, max_leaves), right(12 - spokes, max_leaves);
    std::ofstream certificate;
    if (const char* path = std::getenv("STAGE8_CERT")) {
        certificate.open(path);
        require(bool(certificate), "cannot open certificate");
        certificate << "stage8-short-path-v1 " << spokes << ' ' << required << '\n';
    }
    const bool rank_enabled = !std::getenv("STAGE8_NO_RANK");
    const bool empty = std::getenv("STAGE8_EMPTY");
    int labelled = 0;
    auto classes = orders(spokes, labelled);
    std::cout << "orders=" << labelled << " classes=" << classes.size()
              << " boundaries=" << left.boundaries.size() << ',' << right.boundaries.size()
              << " closures=" << left.closures.size() << ',' << right.closures.size() << std::endl;
    std::array<int, 3> status_counts{}, labels{};
    for (const auto& [word, weight] : classes) {
        if (argc == 5 && word != argv[4]) continue;
        Search search(word, left, right, limit, rank_enabled, empty, required);
        int status = search.run();
        if (status == 0 && certificate.is_open()) {
            certificate << "case " << word << ' ' << weight << '\n' << search.proof;
            certificate.flush();
            require(bool(certificate), "certificate write failed");
        }
        ++status_counts[status];
        labels[status] += weight;
        std::cout << word << " labelled=" << weight << " status=" << status
                  << " nodes=" << search.nodes;
        if (status == 1 && argc == 5)
            for (const auto& rows : search.witness) {
                std::cout << " witness";
                for (int i : rows) std::cout << ' ' << i;
                std::cout << " /";
            }
        std::cout << std::endl;
    }
    if (certificate.is_open()) {
        certificate << "end\n";
        certificate.close();
        require(bool(certificate), "certificate close failed");
    }
    for (int status : {0, 1, 2})
        std::cout << "status=" << status << " classes=" << status_counts[status]
                  << " labelled=" << labels[status] << '\n';
} catch (const std::exception& e) {
    std::cerr << "REJECT: " << e.what() << '\n';
    return 1;
}
