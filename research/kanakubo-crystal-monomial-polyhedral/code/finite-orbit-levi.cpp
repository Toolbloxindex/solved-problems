// Replay using canonical monomial generation and commuting Levi operators.
#define PACKED_ORBIT_LIBRARY
#define COMPACT_FRONTIER
#include "finite-orbit-packed.cpp"

using Colors = std::array<int, rank>;

struct CrystalActions {
    Colors lowering;
    Colors raising;
    unsigned raises = 0;

    explicit CrystalActions(const Key& key) {
        Colors prefix{}, peak{};
        lowering.fill(-1);
        raising.fill(-1);
        for_support(key, [&](int p, int c) {
            const int i = p % rank;
            if (c < 0 && prefix[i] == peak[i]) raising[i] = p;
            prefix[i] += c;
            if (prefix[i] > peak[i]) {
                peak[i] = prefix[i];
                lowering[i] = p;
            }
        });
        for (int i = 0; i < rank; ++i) {
            if (peak[i] > prefix[i]) {
                if (raising[i] < 0) throw std::logic_error("missing canonical raising position");
                raises |= 1U << i;
            } else {
                raising[i] = -1;
            }
        }
    }
};

std::array<unsigned, rank> commuting_colors() {
    std::array<unsigned, rank> result;
    for (int i = 0; i < rank; ++i) result[i] = ((1U << rank) - 1) ^ (1U << i);
    for (auto [i, j] : edges) {
        result[i] &= ~(1U << j);
        result[j] &= ~(1U << i);
    }
    return result;
}

bool any_raise(const Key& key, unsigned colors) {
    for (; colors; colors &= colors - 1) {
        const int color = std::countr_zero(colors);
        int suffix = 0;
        for (int p = width - rank + color; p >= 0; p -= rank) {
            suffix += signed_code(read_code(key, p));
            if (suffix < 0) return true;
        }
    }
    return false;
}

int main(int argc, char** argv) {
    if (argc != 2) throw std::runtime_error("usage: finite-orbit-levi ROOT < height-counts");
    const int root = std::stoi(argv[1]) - 1;
    if (root < 0 || root >= rank) throw std::runtime_error("root outside 1..8");
    const auto beta = beta_table(root);
    const auto reverse = reversal(root);
    const auto commutes = commuting_colors();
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
    auto current = std::make_unique<CompactLayer>(1);
    std::unique_ptr<CompactLayer> previous;
    Entry highest{};
    CompactLayer::Writer seed_writer;
    set_code(highest, root, 0, 1);
    if (!current->insert(highest, seed_writer)) throw std::runtime_error("cannot insert highest form");

    std::atomic_bool bad{false};
    std::uint64_t checked_negative = 0, checked_positive = 0, lower_total = 0;
    for (int height = 0; height <= middle; ++height) {
        const auto size = current->size();
        if (size != counts[height]) throw std::runtime_error("unexpected canonical frontier size");
        const auto ranges = current->ranges();
        #pragma omp parallel for reduction(+:checked_negative) schedule(static)
        for (std::size_t r = 0; r < ranges.size(); ++r) {
            current->visit_range(ranges[r], [&](const Entry& entry) {
                const CrystalActions actions(entry.key);
                for_support(entry.key, [&](int p, int c) {
                    const int color = p % rank;
                    const int image_layer = reverse[color] - p / rank;
                    if (image_layer < 0 || (image_layer == 0 && c > 0) || c == -8) bad = true;
                    if (c >= 0) return;
                    if (p < rank) {
                        bad = true;
                        return;
                    }
                    if (p == actions.raising[color] || (actions.raises & commutes[color])) return;
                    ++checked_negative;
                    auto target = entry;
                    if (!previous || !change(target, beta[p - rank], 1) ||
                        !previous->contains(target)) bad = true;
                });
                if (height == middle) {
                    Entry mirror{};
                    if (!reflect(entry, mirror, reverse) || !current->contains(mirror)) bad = true;
                }
            });
        }
        if (bad) throw std::runtime_error("negative action or reflection failed");
        previous.reset();
        lower_total += size;
        if (height < middle) {
            auto next = std::make_unique<CompactLayer>(counts[height + 1]);
            std::vector<std::vector<Entry>> positive_targets(ranges.size());
            #pragma omp parallel reduction(+:checked_positive)
            {
                CompactLayer::Writer writer;
                #pragma omp for schedule(static)
                for (std::size_t r = 0; r < ranges.size(); ++r) {
                    auto& targets = positive_targets[r];
                    current->visit_range(ranges[r], [&](const Entry& entry) {
                        const CrystalActions actions(entry.key);
                        for (int p : actions.lowering) {
                            if (p < 0) continue;
                            const int color = p % rank;
                            const auto earlier = actions.raises & ((1U << color) - 1);
                            if (earlier & commutes[color]) continue;
                            auto child = entry;
                            if (!change(child, beta[p], -1)) {
                                bad = true;
                            } else if (!any_raise(child.key, earlier) && !next->insert(child, writer)) {
                                bad = true;
                            }
                        }
                        for_support(entry.key, [&](int p, int c) {
                            const int color = p % rank;
                            if (c <= 0 || p == actions.lowering[color] ||
                                (actions.raises & commutes[color])) return;
                            ++checked_positive;
                            auto target = entry;
                            if (!change(target, beta[p], -1)) bad = true;
                            targets.push_back(target);
                        });
                    });
                }
            }
            if (bad) throw std::runtime_error("canonical generation failed");
            #pragma omp parallel for schedule(static)
            for (std::size_t r = 0; r < ranges.size(); ++r) {
                for (const auto& target : positive_targets[r]) {
                    if (!next->contains(target)) bad = true;
                }
            }
            if (bad) throw std::runtime_error("positive action failed");
            previous = std::move(current);
            current = std::move(next);
        }
        std::cout << "{\"height\":" << height << ",\"size\":" << size << "}" << std::endl;
    }
    std::cout << "{\"root\":" << root + 1 << ",\"lower_total\":" << lower_total
              << ",\"total\":" << 2 * lower_total - current->size()
              << ",\"levi_negative_lookups\":" << checked_negative
              << ",\"levi_positive_lookups\":" << checked_positive
              << ",\"middle_reflection\":true}" << std::endl;
}
