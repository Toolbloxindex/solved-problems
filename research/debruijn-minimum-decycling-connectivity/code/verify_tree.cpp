#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <string>
#include <vector>

using Set = std::array<int, 256>;

struct Verifier {
    int m, n;

    bool is_mds(const Set& x) const {
        std::array<bool, 256> seen{};
        for (int first = 0; first < m; ++first) {
            if (seen[first]) continue;
            int word = first, hits = 0;
            do {
                seen[word] = true;
                hits += x[word];
                word = ((word * 2) % m) + word / n;
            } while (word != first);
            if (hits != 1) return false;
        }
        // Three-color DFS on words of length k, independently of the
        // generator's topological pass on vertices of length k-1.
        std::array<int, 256> color{};
        auto visit = [&](auto self, int word) -> bool {
            if (color[word] == 1) return false;
            if (color[word] == 2) return true;
            color[word] = 1;
            for (int next : {2 * word % m, 2 * word % m + 1})
                if (!x[next] && !self(self, next)) return false;
            color[word] = 2;
            return true;
        };
        for (int word = 0; word < m; ++word)
            if (!x[word] && !visit(visit, word)) return false;
        return true;
    }

    bool normalized(const Set& x) const {
        if (!x[0] || !x[n]) return false;
        for (int v = 1; v < n; ++v)
            if (x[v] && x[n + v]) return false;
        return true;
    }

    bool same_component(const Set& x, const Set& y) const {
        // The edges labeled 1,...,n-1 are the rooted directed tree with
        // parent v/2 at vertex v. They uniquely determine the retiming.
        std::array<int, 128> p{};
        for (int v = 1; v < n; ++v) p[v] = p[v / 2] + x[v] - y[v];
        for (int e = 0; e < m; ++e)
            if (y[e] != x[e] + p[e / 2] - p[e % n]) return false;
        return true;
    }

    bool available(const Set& x, int label) const {
        int f = label / 2, a = label % 2;
        assert(0 < f && f < n - 1);
        int e = f + a * n, g = 2 * f + 1 - a;
        int budget = 1 - x[e] - x[g];
        if (budget < 0) return true;
        int start = g % n, end = e / 2;
        // A constrained cycle through e,g is equivalent to a return walk
        // spending at most the remaining budget. Any closed walk of total
        // weight 1 is simple since every directed cycle has positive weight.
        std::array<bool, 256> seen{};
        std::array<int, 256> queue{};
        queue[0] = start;
        seen[start] = true;
        int size = 1;
        for (int i = 0; i < size; ++i) {
            int state = queue[i], u = state % n, used = state / n;
            if (u == end) return false;
            for (int word : {2 * u, 2 * u + 1}) {
                int next_used = used + x[word];
                if (next_used > budget) continue;
                int next = word % n + n * next_used;
                if (!seen[next]) {
                    seen[next] = true;
                    queue[size++] = next;
                }
            }
        }
        return true;
    }
};

int main(int argc, char** argv) {
    if (argc != 5) {
        std::cerr << "usage: verify_tree k seed.txt tree.tsv sample.txt|-\n";
        return 2;
    }
    int k = std::stoi(argv[1]);
    if (k < 2 || k > 8) return 2;
    Verifier check{1 << k, 1 << (k - 1)};
    std::ifstream seed_file(argv[2]), records(argv[3]);
    assert(seed_file.is_open() && records.is_open());
    Set seed{};
    int word;
    while (seed_file >> word) {
        assert(word >= 0 && word < check.m && !seed[word]);
        seed[word] = 1;
    }
    assert(seed_file.eof() && check.is_mds(seed));
    using Mask = std::array<uint64_t, 4>;
    std::vector<Mask> sets;
    std::vector<int> depths;
    std::set<Mask> unique;
    int max_depth = 0;
    auto decode = [](const Mask& mask) {
        Set x{};
        for (int e = 0; e < 256; ++e) x[e] = int((mask[e / 64] >> (e % 64)) & 1);
        return x;
    };
    std::string hex_mask;
    int p, label, depth, hamming, earlier;
    while (records >> hex_mask >> p >> label >> depth >> hamming >> earlier) {
        assert(hex_mask.size() == 64);
        Mask mask{};
        for (int i = 0; i < 4; ++i)
            mask[i] = std::stoull(hex_mask.substr(16 * i, 16), nullptr, 16);
        auto x = decode(mask);
        assert(std::none_of(x.begin() + check.m, x.end(), [](int bit) { return bit; }));
        assert(check.is_mds(x) && check.normalized(x));
        assert(unique.insert(mask).second);
        if (sets.empty()) {
            assert(p == -1 && label == -1 && depth == 0);
            assert(check.same_component(seed, x));
        } else {
            assert(p >= 0 && size_t(p) < sets.size() && depth == depths[p] + 1);
            auto ancestor = decode(sets[p]);
            assert(check.available(ancestor, label));
            int f = label / 2, a = label % 2;
            --ancestor[f + a * check.n];
            ++ancestor[2 * f + a];
            assert(check.same_component(ancestor, x));
        }
        sets.push_back(mask);
        depths.push_back(depth);
        max_depth = std::max(max_depth, depth);
    }
    assert(records.eof() && !sets.empty());
    std::cout << "k=" << k << " distinct_valid_canonical_sets=" << sets.size()
              << " verified_tree_edges=" << sets.size() - 1
              << " tree_depth_bound=" << max_depth << '\n';
    if (std::string(argv[4]) == "-") return 0;
    std::ifstream samples(argv[4]);
    assert(samples.is_open());
    std::string line;
    int count = 0, min_degree = 2 * check.n, max_degree = 0;
    int max_sample_depth = 0;
    uint64_t sum_degree = 0;
    std::set<Mask> sample_masks;
    while (std::getline(samples, line)) {
        auto words = std::istringstream(line);
        Mask mask{};
        while (words >> word) {
            assert(0 <= word && word < check.m);
            uint64_t bit = uint64_t(1) << (word % 64);
            assert(!(mask[word / 64] & bit));
            mask[word / 64] |= bit;
        }
        assert(words.eof() && sample_masks.insert(mask).second);
        auto item = std::find(sets.begin(), sets.end(), mask);
        assert(item != sets.end());
        auto x = decode(mask);
        assert(check.is_mds(x) && check.normalized(x));
        int degree = 0;
        for (int f = 1; f < check.n - 1; ++f)
            for (int a : {0, 1}) degree += check.available(x, 2 * f + a);
        min_degree = std::min(min_degree, degree);
        max_degree = std::max(max_degree, degree);
        sum_degree += degree;
        max_sample_depth = std::max(max_sample_depth, depths[item - sets.begin()]);
        ++count;
    }
    assert(count > 0);
    std::cout << "verified_samples=" << count
              << " min_labeled_degree=" << min_degree
              << " max_labeled_degree=" << max_degree
              << " total_labeled_degree=" << sum_degree
              << " max_sample_depth=" << max_sample_depth << '\n';
}
