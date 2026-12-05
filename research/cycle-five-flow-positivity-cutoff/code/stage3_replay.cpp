// Standalone exact replay of the strict C12 positivity witness.
// gzip -dc data/stage3-certificate.hex.gz | ./stage3_replay
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

namespace {
constexpr unsigned n = 12, universe = (1u << n) - 1;
using Boundary = std::array<unsigned, n>;
using Word = std::uint64_t;
constexpr unsigned limb_bits = 24, limbs = 576, shift = 13718;
constexpr std::int64_t base = 1 << limb_bits;
using Digits = std::array<std::int32_t, limbs>;
using Accumulator = std::array<std::int64_t, limbs>;

void require(bool ok, const char* msg) { if (!ok) throw std::runtime_error(msg); }

struct Coefficient {
    Digits digits{};
    std::int64_t lower{};
    explicit Coefficient(std::string hex) {
        require(!hex.empty(), "empty weight");
        const int sign = hex.front() == '-' ? -1 : 1;
        if (sign < 0) hex.erase(0, 1);
        require(!hex.empty() && hex.size() <= 3440 && hex.front() != '0'
                && hex.find_first_not_of("0123456789abcdef") == std::string::npos,
                "bad weight hex");
        for (unsigned k = 0; !hex.empty(); ++k) {
            auto m = std::min<std::size_t>(limb_bits/4, hex.size());
            digits[k] = sign * std::stoi(hex.substr(hex.size()-m), nullptr, 16);
            hex.resize(hex.size()-m);
        }
        // Floor(weight / 2^shift); lower is at most 42 bits in magnitude.
        std::uint64_t q = 0;
        bool remainder = false;
        for (int k = limbs - 1; k >= int(shift/limb_bits); --k)
            q = q * base + sign * digits[k];
        constexpr unsigned t = shift % limb_bits;
        remainder = (q & ((1u << t) - 1)) != 0;
        q >>= t;
        for (unsigned k = 0; k < shift/limb_bits; ++k) remainder |= digits[k] != 0;
        lower = sign * std::int64_t(q) - (sign < 0 && remainder);
    }
};

struct Check {
    std::array<Word, universe+1> mask_key{};
    std::vector<Coefficient> weights;
    std::unordered_map<Word, unsigned> orbit;
    std::array<unsigned, universe+1> sums{};
    Accumulator sum{};
    std::int64_t lower = 0;

    Check() {
        // Use a cycle of successor pointers on the elements of each block,
        // rather than the representative-label key used in the certificate.
        for (unsigned mask = 1; mask <= universe; ++mask) {
            unsigned prev = std::bit_width(mask) - 1;
            for (unsigned left = mask; left; left &= left - 1) {
                const unsigned j = std::countr_zero(left);
                mask_key[mask] |= Word(j) << (4*prev);
                prev = j;
            }
        }
        std::string key_text, weight_text;
        while (std::cin >> key_text) {
            require(bool(std::cin >> weight_text), "missing weight");
            require(key_text.size() <= n && key_text.find_first_not_of("0123456789abcdef")
                    == std::string::npos, "bad partition hex");
            const Word key = std::stoull(key_text, nullptr, 16);
            std::array<unsigned,n> blocks{};
            for (unsigned i = 0; i < n; ++i) {
                const unsigned label = (key >> (4*i)) & 15;
                require(label <= i, "partition root out of range");
                blocks[label] |= 1u << i;
            }
            for (unsigned i = 0; i < n; ++i)
                if (blocks[i]) require((blocks[i] & (1u << i)) && !std::has_single_bit(blocks[i]),
                                       "bad partition root or singleton");
            for (int dir : {1, -1}) for (int r = 0; r < int(n); ++r) {
                Word image = 0;
                for (unsigned block : blocks) if (block) {
                    unsigned moved = 0;
                    for (unsigned x = block; x; x &= x - 1) {
                        const int i = std::countr_zero(x);
                        moved |= 1u << ((r + dir*i + int(n)) % int(n));
                    }
                    image |= mask_key[moved];
                }
                auto [it, fresh] = orbit.emplace(image, weights.size());
                require(fresh || it->second == weights.size(), "duplicate partition orbit");
            }
            weights.emplace_back(weight_text);
        }
        require(weights.size() == 6226, "coefficient coverage");
    }

    template<bool good> void add_partitions(unsigned left, Word key) {
        if (!left) {
            auto it = orbit.find(key);
            if (it == orbit.end()) return;
            const Coefficient& w = weights[it->second];
            if constexpr (good)
                for (unsigned j = 0; j < limbs; ++j) sum[j] += w.digits[j];
            else
                lower += w.lower;
            return;
        }
        const unsigned last = std::bit_floor(left), other = left ^ last;
        for (unsigned rest = other; rest; rest = (rest - 1) & other) {
            const unsigned block = last | rest;
            if (sums[block] == 0) add_partitions<good>(left ^ block, key | mask_key[block]);
        }
    }

    void check(const Boundary& s, unsigned typ) {
        sum.fill(0);
        lower = 0;
        for (unsigned j = 0; j < n; ++j)
            for (unsigned mask = 0; mask < (1u << j); ++mask)
                sums[mask | (1u << j)] = (sums[mask] + s[j]) % 5;
        // Iteration counts each labelled partition at most once. Even the
        // unrestricted Bell number B_12=4213597 is below 2^23, so neither
        // sum of 24-bit digits nor sum of signed 42-bit floors can overflow.
        if (typ == 0) {
            add_partitions<true>(universe, 0);
            std::int64_t carry = 0;
            for (auto d : sum) {
                const auto v = d + carry;
                require(v % base == 0, "nonzero good row");
                carry = v / base;
            }
            require(carry == 0, "nonzero leading limb");
        } else {
            add_partitions<false>(universe, 0);
            require(lower > 0, "bad row not certified positive");
        }
    }
};

unsigned packed(const Boundary& s) {
    unsigned code = 0;
    for (unsigned x : s) code = (code << 2) | (x - 1);
    return code;
}

bool extends(const Boundary& s, int seam = -1) {
    for (unsigned start = 1; start <= 4; ++start) {
        unsigned x = start;
        bool ok = true;
        for (int j = 0; j < int(n); ++j) {
            if (x == 0 && j != seam) { ok = false; break; }
            x = (x + s[j]) % 5;
        }
        if (ok && x == start) return true;
    }
    // The removed edge may itself be the initial edge with value zero.
    if (seam == 0) {
        unsigned x = s[0];
        for (unsigned j = 1; j < n; ++j) {
            if (x == 0) return false;
            x = (x + s[j]) % 5;
        }
        return x == 0;
    }
    return false;
}
}

int main() {
    Check c;
    std::vector<bool> visited(1u << (2*n));
    constexpr std::array<unsigned,5> inv{0, 1, 3, 2, 4};
    std::array<unsigned,3> totals{};
    unsigned good_normalized = 0;
    std::int64_t floor = INT64_MAX;
    // Normalize the last coordinate rather than the first, and classify
    // the rows by direct flow evaluation, not by prefix multiplicities.
    for (unsigned code = 0; code < (1u << (2*(n-2))); ++code) {
        Boundary s{};
        s.back() = 1;
        unsigned sum = 1;
        for (unsigned j = 1; j + 1 < n; ++j)
            sum += s[j] = 1 + ((code >> (2*(n-2-j))) & 3);
        s.front() = (5 - sum % 5) % 5;
        if (!s.front()) continue;
        const bool good = extends(s);
        good_normalized += good;
        if (visited[packed(s)]) continue;
        for (int dir : {-1,1}) for (int r = 0; r < int(n); ++r) {
            Boundary image{};
            for (int i = 0; i < int(n); ++i) image[i] = s[(r + dir*i + int(n)) % int(n)];
            const unsigned m = inv[image.back()];
            for (unsigned& x : image) x = x*m % 5;
            visited[packed(image)] = true;
        }
        unsigned typ = good ? 0 : 1;
        if (!good) for (int seam = 0; seam < int(n); ++seam)
            if (extends(s, seam)) { typ = 2; break; }
        c.check(s, typ);
        ++totals[typ];
        if (typ) floor = std::min(floor, c.lower);
    }
    require(totals == std::array<unsigned,3>{5697,7455,22370} && good_normalized == 130813,
            "boundary coverage");
    std::cout << "Standalone exact replay: " << totals[0] << " zero good orbits; "
              << totals[1] + totals[2] << " strictly positive bad orbits ("
              << totals[2] << " contraction-supported); min floor sum " << floor << '\n';
}
