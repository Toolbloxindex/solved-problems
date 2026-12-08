#define ORBIT_LIBRARY
#include "finite-orbit.cpp"

#include <atomic>
#include <bit>
#include <cstdlib>
#include <memory>
#include <string>

constexpr std::uint64_t first_bit = 0x1111111111111111ULL;
constexpr std::uint64_t reserved = ~std::uint64_t{0};

struct Key {
    std::array<std::uint64_t, width / 16> words;
    bool operator==(const Key&) const = default;
};

struct Entry {
    Key key;
    std::uint64_t hash;
};

std::array<std::array<std::uint64_t, 16>, width> salt;

std::uint64_t mix(std::uint64_t x) {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

int read_code(const Key& key, int position) {
    return (key.words[position / 16] >> (4 * (position % 16))) & 15;
}

int signed_code(int code) {
    return code >= 8 ? code - 16 : code;
}

void set_code(Entry& entry, int p, int old_code, int new_code) {
    std::uint64_t delta = old_code ^ new_code;
    entry.key.words[p / 16] ^= delta << (4 * (p % 16));
    entry.hash ^= salt[p][old_code] ^ salt[p][new_code];
}

template <typename Visitor>
void for_support(const Key& key, Visitor visitor) {
    for (int block = 0; block < width / 16; ++block) {
        const auto word = key.words[block];
        auto support = (word | (word >> 1) | (word >> 2) | (word >> 3)) & first_bit;
        while (support) {
            const int bit = std::countr_zero(support);
            support &= support - 1;
            visitor(16 * block + bit / 4, signed_code((word >> bit) & 15));
        }
    }
}

Form unpack(const Key& key) {
    Form result{};
    for_support(key, [&](int p, int c) { result[p] = c; });
    return result;
}

#ifdef CANONICAL_NEGATIVE
std::array<int, rank> raising_positions(const Key& key) {
    std::array<int, rank> prefix{}, peak{};
    std::array<int, rank> positions;
    positions.fill(-1);
    for_support(key, [&](int p, int c) {
        const int color = p % rank;
        if (c < 0 && prefix[color] == peak[color]) positions[color] = p;
        prefix[color] += c;
        if (prefix[color] > peak[color]) peak[color] = prefix[color];
    });
    for (int color = 0; color < rank; ++color) {
        if (peak[color] == prefix[color]) positions[color] = -1;
    }
    return positions;
}
#endif

bool change(Entry& entry, const std::vector<Edge>& beta, int sign) {
    for (auto [p, c] : beta) {
        if (p >= width) return false;
        int old = read_code(entry.key, p);
        int next = signed_code(old) + sign * c;
        if (next < -8 || next > 7) return false;
        set_code(entry, p, old, (next + 16) % 16);
    }
    return true;
}

class FlatLayer {
public:
    struct Writer {};
    using Range = std::pair<std::uint32_t, std::uint32_t>;

    explicit FlatLayer(std::uint32_t expected)
        : capacity(expected),
          slots(std::bit_ceil(std::size_t(expected) * 4 / 3 + 1)),
          buckets(static_cast<std::uint64_t*>(std::calloc(slots, sizeof(std::uint64_t))), &std::free),
          records(new Entry[expected]) {
        if (!buckets) throw std::bad_alloc();
    }

    bool insert(const Entry& entry, Writer&) {
        std::size_t position = entry.hash & (slots - 1);
        const auto tag = entry.hash & 0xffffffff00000000ULL;
        for (;;) {
            std::atomic_ref<std::uint64_t> bucket(buckets.get()[position]);
            auto state = bucket.load(std::memory_order_acquire);
            if (state == 0 &&
                bucket.compare_exchange_strong(state, reserved, std::memory_order_acq_rel)) {
                auto i = count.fetch_add(1, std::memory_order_relaxed);
                if (i >= capacity) {
                    bucket.store(0, std::memory_order_release);
                    return false;
                }
                records[i] = entry;
                bucket.store(tag | std::uint64_t(i + 1), std::memory_order_release);
                return true;
            }
            if (state == reserved || state == 0) continue;
            if ((state & 0xffffffff00000000ULL) == tag &&
                records[std::uint32_t(state) - 1].key == entry.key) return true;
            position = (position + 1) & (slots - 1);
        }
    }

    bool contains(const Entry& entry) const {
        std::size_t position = entry.hash & (slots - 1);
        const auto tag = entry.hash & 0xffffffff00000000ULL;
        while (auto state = buckets.get()[position]) {
            if ((state & 0xffffffff00000000ULL) == tag &&
                records[std::uint32_t(state) - 1].key == entry.key) return true;
            position = (position + 1) & (slots - 1);
        }
        return false;
    }

    std::uint32_t size() const { return count.load(std::memory_order_relaxed); }
    std::vector<Range> ranges() const {
        std::vector<Range> result;
        const auto end = size();
        for (std::uint32_t p = 0; p < end; p += 2048) {
            result.emplace_back(p, std::min(p + 2048, end));
        }
        return result;
    }

    template <typename Visit>
    void visit_range(Range range, Visit visit) const {
        for (auto i = range.first; i < range.second; ++i) visit(records[i]);
    }

private:
    std::uint32_t capacity;
    std::size_t slots;
    std::unique_ptr<std::uint64_t, decltype(&std::free)> buckets;
    std::unique_ptr<Entry[]> records;
    std::atomic<std::uint32_t> count{0};
};

#ifdef COMPACT_FRONTIER
#include "compact-frontier.hpp"
using OrbitLayer = CompactLayer;
#else
using OrbitLayer = FlatLayer;
#endif

std::array<int, rank> reversal(int root) {
    std::array<int, rank> layer;
    layer.fill(-1);
    layer[root] = 15;
    for (int step = 0; step < rank; ++step) {
        for (auto [i, j] : edges) {
            if (layer[i] < 0 && layer[j] >= 0) layer[i] = layer[j] - 1;
            if (layer[j] < 0 && layer[i] >= 0) layer[j] = layer[i] - 1;
        }
    }
    return layer;
}

bool reflect(const Entry& entry, Entry& mirror, const std::array<int, rank>& rev) {
    bool valid = true;
    for_support(entry.key, [&](int p, int c) {
        int layer = rev[p % rank] - p / rank;
        if (layer < 0 || (layer == 0 && c > 0) || c == -8) {
            valid = false;
        } else {
            set_code(mirror, rank * layer + p % rank, 0, (16 - c) % 16);
        }
    });
    return valid;
}

struct Witnesses {
    std::array<bool, rank> coordinates{};
    std::array<bool, rank> tail_forms{};
    std::array<Block, rank> tail_needed{};

    explicit Witnesses(const std::array<std::vector<Edge>, width>& beta) {
        for (int i = 0; i < rank; ++i) {
            for (auto [p, c] : beta[cutoff - rank + i]) {
                if (p < cutoff) tail_needed[i][p % rank] = c;
            }
        }
    }

    bool interesting(const Entry& entry, int positives, int positive_p, int first,
                     const std::array<bool, rank>& coord_found,
                     const std::array<bool, rank>& tail_found) const {
        if (positives == 1 && positive_p < rank && !coord_found[positive_p]) return true;
        if (first >= cutoff) return false;
        Block block{};
        for (int c = 0; c < rank; ++c) {
            block[c] = signed_code(read_code(entry.key, first / rank * rank + c));
        }
        for (int c = 0; c < rank; ++c) {
            if (!tail_found[c] && block == tail_needed[c]) return true;
        }
        return false;
    }

    void collect(const Entry& entry, int root, int positives, int negatives,
                 int positive_p, int negative_p, int first) {
        if (positives == 1 && positive_p < rank && read_code(entry.key, positive_p) == 1 &&
            ((negatives == 1 && negative_p >= rank && read_code(entry.key, negative_p) == 15) ||
             (negatives == 0 && positive_p == root)) && !coordinates[positive_p]) {
            coordinates[positive_p] = true;
            std::cout << "{\"coord\":" << positive_p << ",\"form\":";
            print_form(unpack(entry.key));
            std::cout << '}' << std::endl;
        }
        if (first < cutoff) {
            Block block{};
            for (int c = 0; c < rank; ++c) {
                block[c] = signed_code(read_code(entry.key, first / rank * rank + c));
            }
            for (int c = 0; c < rank; ++c) {
                if (!tail_forms[c] && block == tail_needed[c]) {
                    tail_forms[c] = true;
                    std::cout << "{\"tail\":" << c << ",\"shift\":" << (14 - first / rank)
                              << ",\"form\":";
                    print_form(unpack(entry.key));
                    std::cout << '}' << std::endl;
                }
            }
        }
    }

    bool complete() const {
        return std::all_of(coordinates.begin(), coordinates.end(), [](bool x) { return x; }) &&
               std::all_of(tail_forms.begin(), tail_forms.end(), [](bool x) { return x; });
    }
};

#ifndef PACKED_ORBIT_LIBRARY
int main(int argc, char** argv) {
    if (argc != 2) throw std::runtime_error("usage: finite-orbit-packed ROOT < height-counts");
    int root = std::stoi(argv[1]) - 1;
    if (root < 0 || root >= rank) throw std::runtime_error("root outside 1..8");
    auto beta = beta_table(root);
    auto rev = reversal(root);
    auto witness = Witnesses(beta);
    for (int p = 0; p < width; ++p) {
        for (int c = 1; c < 16; ++c) {
            salt[p][c] = mix(std::uint64_t(16 * p + c) + 0x9e3779b97f4a7c15ULL);
        }
    }

    std::vector<std::uint32_t> counts;
    std::uint32_t expected;
    while (std::cin >> expected) counts.push_back(expected);
    if (counts.size() % 2 != 1 || counts.front() != 1 ||
        !std::equal(counts.begin(), counts.end(), counts.rbegin())) {
        throw std::runtime_error("expected a symmetric height distribution with one middle layer");
    }
    const int middle = counts.size() / 2;
    auto current = std::make_unique<OrbitLayer>(1);
    std::unique_ptr<OrbitLayer> previous;
    Entry highest{};
    OrbitLayer::Writer seed_writer;
    set_code(highest, root, 0, 1);
    if (!current->insert(highest, seed_writer)) throw std::runtime_error("cannot insert highest form");

    std::atomic_bool bad{false};
    std::uint64_t lower_total = 0;
    std::uint64_t negative_edges = 0;
    std::uint64_t canonical_edges = 0;

    for (int height = 0; height <= middle; ++height) {
        const bool need_witnesses = !witness.complete();
        const auto coord_found = witness.coordinates;
        const auto tail_found = witness.tail_forms;
        const auto size = current->size();
        const auto ranges = current->ranges();
        if (size != counts[height]) throw std::runtime_error("unexpected frontier size");

        #pragma omp parallel for reduction(+:negative_edges,canonical_edges) schedule(static)
        for (std::size_t i = 0; i < ranges.size(); ++i) {
            current->visit_range(ranges[i], [&](const Entry& entry) {
#ifdef CANONICAL_NEGATIVE
            // P_h contains M_h via the canonical lowering operators, and
            // the verified character count gives P_h=M_h. A canonical e
            // edge therefore lands in M_(h-1)=P_(h-1).
            const auto raising = raising_positions(entry.key);
#endif
            int positives = 0, negatives = 0, positive_p = -1, negative_p = -1, first = width;
            for_support(entry.key, [&](int p, int c) {
                if (need_witnesses) first = std::min(first, p);
                if (c < 0) {
                    if (need_witnesses) {
                        ++negatives;
                        negative_p = p;
                    }
#ifdef CANONICAL_NEGATIVE
                    if (p >= rank && p == raising[p % rank]) {
                        ++canonical_edges;
                    } else
#endif
                    {
                        ++negative_edges;
                        auto target = entry;
                        if (p < rank || !previous || !change(target, beta[p - rank], 1) ||
                            !previous->contains(target)) bad = true;
                    }
                } else if (need_witnesses) {
                    ++positives;
                    positive_p = p;
                }
                const int mirror_layer = rev[p % rank] - p / rank;
                if (mirror_layer < 0 || (mirror_layer == 0 && c > 0) || c == -8) bad = true;
            });
            if (height == middle) {
                Entry mirror{};
                if (!reflect(entry, mirror, rev) || !current->contains(mirror)) bad = true;
            }
            if (need_witnesses &&
                witness.interesting(entry, positives, positive_p, first, coord_found, tail_found)) {
                #pragma omp critical
                {
                    if (!witness.complete()) {
                        witness.collect(entry, root, positives, negatives, positive_p, negative_p, first);
                    }
                }
            }
            if (need_witnesses) {
                Entry mirror{};
                if (!reflect(entry, mirror, rev)) {
                    bad = true;
                } else {
                    int first_mirror = width;
                    int positive_mirror = -1;
                    int negative_mirror = -1;
                    for_support(mirror.key, [&](int p, int c) {
                        first_mirror = std::min(first_mirror, p);
                        if (c > 0) positive_mirror = p;
                        if (c < 0) negative_mirror = p;
                    });
                    if (witness.interesting(mirror, negatives, positive_mirror, first_mirror,
                                            coord_found, tail_found)) {
                        #pragma omp critical
                        {
                            if (!witness.complete()) {
                                witness.collect(mirror, root, negatives, positives,
                                                positive_mirror, negative_mirror, first_mirror);
                            }
                        }
                    }
                }
            }
            });
        }
        if (bad) throw std::runtime_error("failed a negative action or reflection check");
        previous.reset();
        std::cout << "{\"height\":" << height << ",\"size\":" << size << "}" << std::endl;
        lower_total += size;
        if (height == middle) break;

        auto next = std::make_unique<OrbitLayer>(counts[height + 1]);
        #pragma omp parallel
        {
            OrbitLayer::Writer writer;
            #pragma omp for schedule(static)
            for (std::size_t i = 0; i < ranges.size(); ++i) {
                current->visit_range(ranges[i], [&](const Entry& entry) {
                    for_support(entry.key, [&](int p, int c) {
                        if (c > 0) {
                            auto child = entry;
                            if (!change(child, beta[p], -1) || !next->insert(child, writer)) bad = true;
                        }
                    });
                });
            }
        }
        if (bad) throw std::runtime_error("failed positive action, storage bound or packing check");
        previous = std::move(current);
        current = std::move(next);
    }
    std::cout << "{\"root\":" << root + 1 << ",\"lower_total\":" << lower_total
              << ",\"total\":" << 2 * lower_total - current->size()
              << ",\"negative_edges_lower_half\":" << negative_edges
              << ",\"canonical_negative_edges_by_character_count\":" << canonical_edges
              << ",\"coordinates\":"
              << std::count(witness.coordinates.begin(), witness.coordinates.end(), true)
              << ",\"tail_forms\":" << std::count(witness.tail_forms.begin(), witness.tail_forms.end(), true)
              << ",\"middle_reflection\":true}" << std::endl;
}
#endif
