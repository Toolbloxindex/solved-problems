#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

using Bits = uint32_t;
using Points = std::array<unsigned, 32>;

static unsigned rotate(unsigned x) { return ((x << 1) & 31) | (x >> 4); }
static unsigned shear(unsigned x) { return x ^ ((x >> 1) & 1); }

static Bits conjugate_cycle(Bits matrix) {
    Bits out = 0;
    for (unsigned j = 0; j < 5; ++j)
        out |= rotate((matrix >> (5 * j)) & 31) << (5 * ((j + 1) % 5));
    return out;
}

static Bits conjugate_shear(Bits matrix) {
    Bits out = 0;
    matrix ^= (matrix & 31) << 5;
    for (unsigned j = 0; j < 5; ++j)
        out |= shear((matrix >> (5 * j)) & 31) << (5 * j);
    return out;
}

static Points point_action(Bits matrix) {
    Points points{};
    for (unsigned v = 1; v < 32; ++v) {
        unsigned j = std::countr_zero(v);
        points[v] = points[v ^ (1u << j)] ^ ((matrix >> (5 * j)) & 31);
    }
    return points;
}

static Bits image_mask(Bits mask, const Points& points) {
    Bits result = 0;
    while (mask) {
        result |= Bits{1} << points[std::countr_zero(mask)];
        mask &= mask - 1;
    }
    return result;
}

static uint64_t fixed_multisets(const std::vector<Bits>& universe, const Points& points) {
    std::map<Bits, bool> seen;
    std::array<uint64_t, 6> dp{1, 0, 0, 0, 0, 0};
    for (Bits mask : universe) {
        if (seen[mask]) continue;
        unsigned length = 0;
        Bits current = mask;
        do {
            seen[current] = true;
            current = image_mask(current, points);
            ++length;
        } while (current != mask);
        for (unsigned j = length; j <= 5; ++j) dp[j] += dp[j - length];
    }
    return dp.back();
}

int main() {
    // By duality, 1- and 2-space orbit totals also count 4- and 3-spaces.
    std::vector<Bits> lines, planes;
    for (unsigned a = 1; a < 32; ++a) {
        lines.push_back(1 | (Bits{1} << a));
        for (unsigned b = a + 1; b < 32; ++b) {
            unsigned c = a ^ b;
            if (b < c) planes.push_back(1 | (Bits{1} << a) | (Bits{1} << b) | (Bits{1} << c));
        }
    }
    std::vector<bool> visited(Bits{1} << 25);
    std::vector<Bits> queue;
    uint64_t group_size = 0, line_sum = 0, plane_sum = 0;
    unsigned classes = 0;
    for (Bits matrix = 0; matrix < visited.size(); ++matrix) {
        if (visited[matrix]) continue;
        // A nonzero kernel vector is a complete singularity test.
        auto points = point_action(matrix);
        if (std::find(points.begin() + 1, points.end(), 0) != points.end()) continue;
        queue.clear();
        queue.push_back(matrix);
        visited[matrix] = true;
        for (size_t read = 0; read < queue.size(); ++read) {
            Bits current = queue[read];
            for (Bits image : {conjugate_cycle(current), conjugate_shear(current)}) {
                if (visited[image]) continue;
                visited[image] = true;
                queue.push_back(image);
            }
        }
        ++classes;
        group_size += queue.size();
        line_sum += queue.size() * fixed_multisets(lines, points);
        plane_sum += queue.size() * fixed_multisets(planes, points);
    }
    if (group_size != 9999360 || line_sum % group_size || plane_sum % group_size)
        throw std::runtime_error("invalid Burnside totals");
    std::cout << "GL order " << group_size << ", conjugacy classes " << classes << '\n'
              << "line action: " << lines.size() << " spaces, " << line_sum / group_size << " orbits\n"
              << "plane action: " << planes.size() << " spaces, " << plane_sum / group_size << " orbits\n";
}
