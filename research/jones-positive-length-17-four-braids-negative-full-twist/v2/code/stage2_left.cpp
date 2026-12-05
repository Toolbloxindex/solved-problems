// Stage 2 left Garside cover, with the Stage 1 planar bracket evaluator.
#define main stage1_tl_main
#include "tl_scan.cpp"
#undef main
#include <string>

struct Simple {
    string word;
    int start;
    int finish;
};

vector<Simple> simples;
vector<int> followers[24];
int permutation_product[24][24];
string spelling;
uint64_t total = 0, knot_total = 0, hit_total = 0;
constexpr int tail_limit = 5;

struct Completion {
    Vec functional;
    int perm;
    string word;
};
vector<Completion> completions[24][tail_limit + 1];

int permutation_id(const Perm& p) {
    return int(find(perms.begin(), perms.end(), p) - perms.begin());
}

void build_simples() {
    for (const auto& p : perms) {
        Perm q = p;
        string word;
        while (!is_sorted(q.begin(), q.end())) {
            for (int i = 0; i < 3; ++i) {
                if (q[i] > q[i + 1]) {
                    swap(q[i], q[i + 1]);
                    word += char('1' + i);
                    break;
                }
            }
        }
        reverse(word.begin(), word.end());
        int start = 0, finish = 0;
        for (int i = 0; i < 3; ++i) {
            if (find(p.begin(), p.end(), i) > find(p.begin(), p.end(), i + 1))
                start |= 1 << i;
            if (p[i] > p[i + 1]) finish |= 1 << i;
        }
        simples.push_back({word, start, finish});
    }

    for (int i = 0; i < 24; ++i) {
        for (int j = 0; j < 24; ++j) {
            Perm product{};
            for (int k = 0; k < 4; ++k) product[k] = perms[i][perms[j][k]];
            permutation_product[i][j] = permutation_id(product);
            if (j != 0 && (simples[j].start & ~simples[i].finish) == 0)
                followers[i].push_back(j);
        }
    }
}

// Pull the closure trace back through a positive word.
Vec pull(Vec functional, const string& word) {
    for (auto it = word.rbegin(); it != word.rend(); ++it) {
        const int g = *it - '1';
        Vec next{};
        for (int i = 0; i < D; ++i) {
            next[i] = add(mul(A, functional[i]),
                mul(loop[g][i] ? mul(ai, delta) : ai, functional[nextd[g][i]]));
        }
        functional = next;
    }
    return functional;
}

void build_completions(int root, int current, int perm, const string& word) {
    Vec closure{};
    copy(begin(trace), end(trace), closure.begin());
    completions[root][word.size()].push_back({pull(closure, word), perm, word});
    for (int factor : followers[current]) {
        const auto& w = simples[factor].word;
        if (word.size() + w.size() <= tail_limit)
            build_completions(root, factor, permutation_product[perm][factor], word + w);
    }
}

Vec advance(Vec v, const string& word) {
    for (char c : word) v = append(v, c - '1', true);
    return v;
}

void scan(const Vec& v, int current, int perm, int left, int target) {
    if (left <= tail_limit) {
        const auto& tails = completions[current][left];
        total += tails.size();
        for (const auto& end : tails) {
            if (!knot[permutation_product[perm][end.perm]]) continue;
            ++knot_total;
            int value = 0;
            for (int i = 0; i < D; ++i)
                value = add(value, mul(v[i], end.functional[i]));
            if (value == target) {
                ++hit_total;
                cout << "hit " << spelling << end.word << '\n';
            }
        }
        return;
    }
    for (int factor : followers[current]) {
        const auto& w = simples[factor].word;
        const int length = int(w.size());
        if (length > left) continue;
        spelling += w;
        scan(advance(v, w), factor, permutation_product[perm][factor], left - length, target);
        spelling.resize(spelling.size() - length);
    }
}

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    const int n = stoi(argv[1]), twists = stoi(argv[2]), first = stoi(argv[3]);
    if (n < 1 || twists < 0 || first < 1 || first >= 24) return 2;
    init();
    build_simples();
    const auto& w = simples[first].word;
    if (int(w.size()) > n) return 2;
    // The full twist is pure, so only the positive factors enter the permutation.
    auto v = untwist(identity(), twists);
    Vec control = advance(identity(), "123");
    assert(close(control) == pw(P - 8, 3));
    assert(advance(untwist(identity(), 1), "123121123121") == identity());
    for (int i = 1; i < 24; ++i) build_completions(i, i, 0, "");
    const int writhe = n - 12 * twists;
    const int target = pw(writhe >= 0 ? P - 8 : P - pw(8, P - 2), abs(writhe));
    spelling = w;
    scan(advance(v, w), first, first, n - int(w.size()), target);
    cout << "left n=" << n << " k=" << twists << " first=" << first
         << " A=" << A << " modulus=" << P << " target=" << target
         << " forms=" << total << " knots=" << knot_total << " hits=" << hit_total << '\n';
    return 0;
}
