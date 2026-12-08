#pragma once

#ifdef __BMI2__
#include <immintrin.h>
#endif

std::uint64_t extract_bits(std::uint64_t value, std::uint64_t mask) {
#ifdef __BMI2__
    return _pext_u64(value, mask);
#else
    std::uint64_t compressed = 0;
    for (unsigned bit = 0; mask; ++bit, mask &= mask - 1) {
        compressed |= ((value >> std::countr_zero(mask)) & 1) << bit;
    }
    return compressed;
#endif
}

std::uint64_t deposit_bits(std::uint64_t value, std::uint64_t mask) {
#ifdef __BMI2__
    return _pdep_u64(value, mask);
#else
    std::uint64_t expanded = 0;
    for (; mask; value >>= 1, mask &= mask - 1) {
        expanded |= (value & 1) << std::countr_zero(mask);
    }
    return expanded;
#endif
}

template <std::size_t N>
void append_bits(std::array<std::uint64_t, N>& dst, int offset,
                 std::uint64_t value, int bits) {
    if (!bits) return;
    dst[offset / 64] |= value << (offset % 64);
    if (offset % 64 && offset % 64 + bits > 64) {
        dst[offset / 64 + 1] |= value >> (64 - offset % 64);
    }
}

template <std::size_t N>
std::uint64_t read_bits(const std::array<std::uint64_t, N>& src, int offset, int bits) {
    if (!bits) return 0;
    std::uint64_t value = src[offset / 64] >> (offset % 64);
    if (offset % 64 && offset % 64 + bits > 64) {
        value |= src[offset / 64 + 1] << (64 - offset % 64);
    }
    return bits == 64 ? value : value & ((std::uint64_t{1} << bits) - 1);
}

int byte_count(int bits) {
    return (bits + 7) / 8;
}

int rounded(int bytes) {
    return (bytes + 3) & ~3;
}

struct Encoded {
    std::array<std::uint8_t, 16 + 32 + 64> bytes{};
    int prefix;
    int length;

    explicit Encoded(const Key& key) {
        std::array<std::uint16_t, 8> mask{};
        std::array<std::uint64_t, 2> signs{}, wider{};
        std::array<std::uint64_t, 8> values{};
        int used = 0, wide_used = 0;
        for (int i = 0; i < 8; ++i) {
            const auto word = key.words[i];
            const auto b0 = word & first_bit;
            const auto b1 = (word >> 1) & first_bit;
            const auto b2 = (word >> 2) & first_bit;
            const auto b3 = (word >> 3) & first_bit;
            const auto active = b0 | b1 | b2 | b3;
            const auto unit = b0 & ~(b1 ^ b3) & ~(b2 ^ b3);
            const auto wide = active & ~unit;
            const int count = std::popcount(active);
            const int wide_count = std::popcount(wide);
            mask[i] = extract_bits(active, first_bit);
            append_bits(signs, used, extract_bits(b3, active), count);
            append_bits(wider, used, extract_bits(wide, active), count);
            append_bits(values, 4 * wide_used, extract_bits(word, 15 * wide), 4 * wide_count);
            used += count;
            wide_used += wide_count;
        }
        const int flags = byte_count(used);
        prefix = 16 + 2 * flags;
        length = prefix + byte_count(4 * wide_used);
        std::memcpy(bytes.data(), mask.data(), 16);
        std::memcpy(bytes.data() + 16, signs.data(), flags);
        std::memcpy(bytes.data() + 16 + flags, wider.data(), flags);
        std::memcpy(bytes.data() + prefix, values.data(), length - prefix);
    }

    bool same_as(const std::uint8_t* stored) const {
        return !std::memcmp(bytes.data(), stored, 16) &&
               !std::memcmp(bytes.data() + 16, stored + 16, prefix - 16) &&
               !std::memcmp(bytes.data() + prefix, stored + prefix, length - prefix);
    }
};

int decode(const std::uint8_t* source, Entry& entry) {
    std::array<std::uint16_t, 8> mask{};
    std::array<std::uint64_t, 2> signs{}, wider{};
    std::array<std::uint64_t, 8> values{};
    std::memcpy(mask.data(), source, 16);
    int count = 0;
    for (auto block : mask) count += std::popcount(block);
    const int flags = byte_count(count);
    std::memcpy(signs.data(), source + 16, flags);
    std::memcpy(wider.data(), source + 16 + flags, flags);
    const int wide_count = std::popcount(wider[0]) + std::popcount(wider[1]);
    const int bytes = byte_count(4 * wide_count);
    std::memcpy(values.data(), source + 16 + 2 * flags, bytes);
    int used = 0, wide_used = 0;
    for (int i = 0; i < 8; ++i) {
        const int n = std::popcount(mask[i]);
        const auto active = deposit_bits(mask[i], first_bit);
        const auto neg = deposit_bits(read_bits(signs, used, n), active);
        const auto wide = deposit_bits(read_bits(wider, used, n), active);
        const int m = std::popcount(wide);
        const auto unit = active | (14 * neg);
        entry.key.words[i] = (unit & ~(15 * wide)) |
            deposit_bits(read_bits(values, 4 * wide_used, 4 * m), 15 * wide);
        used += n;
        wide_used += m;
    }
    entry.hash = 0;
    for_support(entry.key, [&](int p, int c) { entry.hash ^= salt[p][(c + 16) % 16]; });
    return rounded(16 + 2 * flags + bytes);
}

class CompactLayer {
    static constexpr int shards_count = 64;
    static constexpr int slab_bytes = 65536;
    static constexpr int slab_count = 1024;
    static constexpr std::uint32_t slot_mask = 0x00ffffffU;
    static constexpr std::uint32_t busy = 0xffffffffU;

    struct Slab {
        std::unique_ptr<std::uint8_t[]> bytes;
        int filled = 0;
        std::uint32_t entries = 0;
    };

    struct Shard {
        std::size_t slots;
        std::unique_ptr<std::uint32_t, decltype(&std::free)> table;
        std::array<Slab, slab_count> slabs;
        std::atomic<int> allocated{0};

        explicit Shard(std::size_t expected)
            : slots(std::bit_ceil(expected * 4 / 3 + 32)),
              table(static_cast<std::uint32_t*>(std::calloc(slots, sizeof(std::uint32_t))),
                    &std::free) {
            if (!table) throw std::bad_alloc();
        }

        const std::uint8_t* record(std::uint32_t state) const {
            std::uint32_t address = ((state & slot_mask) - 1) * 4;
            return slabs[address / slab_bytes].bytes.get() + address % slab_bytes;
        }
    };

public:
    struct Writer {
        std::array<int, shards_count> slab_ids;
        Writer() { slab_ids.fill(-1); }
    };

    struct Range {
        const std::uint8_t* bytes;
        int used;
    };

    explicit CompactLayer(std::uint32_t expected) {
        const std::size_t per_shard = expected / shards_count;
        for (auto& shard : shards) {
            shard = std::make_unique<Shard>(per_shard + per_shard / 100 + 16);
        }
    }

    bool insert(const Entry& entry, Writer& writer) {
        const auto which = entry.hash >> 58;
        auto& shard = *shards[which];
        auto index = entry.hash & (shard.slots - 1);
        const auto tag = std::uint32_t(entry.hash >> 26) & ~slot_mask;
        Encoded encoded(entry.key);
        for (;;) {
            std::atomic_ref<std::uint32_t> bucket(shard.table.get()[index]);
            auto state = bucket.load(std::memory_order_acquire);
            if (state == 0 &&
                bucket.compare_exchange_strong(state, busy, std::memory_order_acq_rel)) {
                int& slab_id = writer.slab_ids[which];
                const int needed = rounded(encoded.length);
                if (slab_id < 0 || shard.slabs[slab_id].filled + needed > slab_bytes) {
                    slab_id = shard.allocated.fetch_add(1, std::memory_order_relaxed);
                    if (slab_id >= slab_count) {
                        slab_id = -1;
                        bucket.store(0, std::memory_order_release);
                        return false;
                    }
                    shard.slabs[slab_id].bytes.reset(new std::uint8_t[slab_bytes]);
                }
                auto& slab = shard.slabs[slab_id];
                const auto handle = std::uint32_t((slab_id * slab_bytes + slab.filled) / 4 + 1);
                if (handle > slot_mask) {
                    bucket.store(0, std::memory_order_release);
                    return false;
                }
                std::memcpy(slab.bytes.get() + slab.filled, encoded.bytes.data(), encoded.length);
                slab.filled += needed;
                ++slab.entries;
                bucket.store(tag | handle, std::memory_order_release);
                return true;
            }
            if (state == busy || state == 0) continue;
            if ((state & ~slot_mask) == tag && encoded.same_as(shard.record(state))) return true;
            index = (index + 1) & (shard.slots - 1);
        }
    }

    bool contains(const Entry& entry) const {
        const auto& shard = *shards[entry.hash >> 58];
        auto index = entry.hash & (shard.slots - 1);
        const auto tag = std::uint32_t(entry.hash >> 26) & ~slot_mask;
        Encoded encoded(entry.key);
        while (auto state = shard.table.get()[index]) {
            if ((state & ~slot_mask) == tag && encoded.same_as(shard.record(state))) return true;
            index = (index + 1) & (shard.slots - 1);
        }
        return false;
    }

    std::uint32_t size() const {
        std::uint32_t total = 0;
        for (const auto& shard : shards) {
            for (int i = 0; i < shard->allocated.load(std::memory_order_relaxed); ++i) {
                total += shard->slabs[i].entries;
            }
        }
        return total;
    }

    std::vector<Range> ranges() const {
        std::vector<Range> result;
        for (const auto& shard : shards) {
            for (int i = 0; i < shard->allocated.load(std::memory_order_relaxed); ++i) {
                const auto& slab = shard->slabs[i];
                result.push_back({slab.bytes.get(), slab.filled});
            }
        }
        return result;
    }

    template <typename Visit>
    void visit_range(Range range, Visit visit) const {
        for (int pos = 0; pos < range.used;) {
            Entry entry;
            pos += decode(range.bytes + pos, entry);
            visit(entry);
        }
    }

private:
    std::array<std::unique_ptr<Shard>, shards_count> shards;
};
