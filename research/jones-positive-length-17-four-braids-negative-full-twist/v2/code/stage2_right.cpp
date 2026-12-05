// Independent right Garside cover and 3+2 dimensional bracket trace.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using namespace std;

constexpr int MOD = 2147483647;
constexpr int A = 3;
constexpr int cutoff = 5;

int plus_mod(int x, int y) {
    unsigned result = unsigned(x) + unsigned(y);
    return int(result >= unsigned(MOD) ? result - MOD : result);
}
int times(int x, int y) { return int(int64_t(x) * y % MOD); }
int power(int x, int exponent) {
    int answer = 1;
    for (; exponent; exponent /= 2, x = times(x, x))
        if (exponent % 2) answer = times(answer, x);
    return answer;
}
int neg(int x) { return x ? MOD - x : 0; }

const int inv_a = power(A, MOD - 2);
const int delta = neg(plus_mod(times(A, A), times(inv_a, inv_a)));
const int weight_two = plus_mod(times(delta, delta), MOD - 1);
const int weight_four = plus_mod(plus_mod(
    power(delta, 4), neg(times(3, times(delta, delta)))), 1);
const int inv_delta = power(delta, MOD - 2);
const int curl = neg(power(A, 3));

using Matrix = array<int, 13>; // two row-major blocks, 3x3 and 2x2.
Matrix identity_blocks() {
    Matrix result{};
    for (int i : {0, 4, 8, 9, 12}) result[i] = 1;
    return result;
}

Matrix prepend_generator(const Matrix& x, int g, bool inverse) {
    const int diagonal = inverse ? inv_a : A;
    const int cup = inverse ? A : inv_a;
    const int adjusted = plus_mod(diagonal, times(delta, cup));
    Matrix y{};
    // On the one-cup states, E_g maps state g to delta*g, maps
    // adjacent cup states to g, and kills the disjoint state.
    for (int row = 0; row < 3; ++row) {
        for (int col = 0; col < 3; ++col) {
            const int pos = 3 * row + col;
            y[pos] = times(row == g ? adjusted : diagonal, x[pos]);
            if (row == g) {
                int adjacent = 0;
                if (g > 0) adjacent = x[pos - 3];
                if (g < 2) adjacent = plus_mod(adjacent, x[pos + 3]);
                y[pos] = plus_mod(y[pos], times(cup, adjacent));
            }
        }
    }
    // On the two-cup states X=(12)(34), Y=(14)(23), the image
    // is along X for E_1,E_3 and Y for E_2.
    const int row = g == 1;
    for (int col = 0; col < 2; ++col) {
        const int chosen = 9 + 2 * row + col;
        const int other = 9 + 2 * (1 - row) + col;
        y[chosen] = plus_mod(times(adjusted, x[chosen]), times(cup, x[other]));
        y[other] = times(diagonal, x[other]);
    }
    return y;
}

Matrix prepend_word(Matrix x, const string& word) {
    for (auto it = word.rbegin(); it != word.rend(); ++it) {
        const bool inverse = *it >= 'a';
        x = prepend_generator(x, *it - (inverse ? 'a' : '1'), inverse);
    }
    return x;
}

int block_trace(const Matrix& x) {
    const int tr_two = plus_mod(plus_mod(x[0], x[4]), x[8]);
    return plus_mod(times(weight_two, tr_two), plus_mod(x[9], x[12]));
}

int signed_power(int x, int n) {
    return n >= 0 ? power(x, n) : power(power(x, MOD - 2), -n);
}

int trivial_block_trace(int writhe) { return times(weight_four, signed_power(A, writhe)); }

using Perm = array<int, 4>;
constexpr Perm id{0, 1, 2, 3};

int encode(const Perm& p) { return 64 * p[0] + 16 * p[1] + 4 * p[2] + p[3]; }
Perm product(const Perm& p, const Perm& q) {
    Perm result{};
    for (int i = 0; i < 4; ++i) result[i] = p[q[i]];
    return result;
}

struct Simple {
    string word;
    Perm perm{};
    unsigned starts = 0, finishes = 0;
};

array<string, 256> reduced_words;
vector<Simple> simples;
int simple_index[256];
int product_index[24][24];
bool knot[24];
vector<int> preceding[24];

void generate_simples(Perm p, const string& word) {
    auto& label = reduced_words[encode(p)];
    if (!label.empty()) return;
    label = word;
    for (int g = 0; g < 3; ++g) {
        if (p[g] > p[g + 1]) continue;
        auto next = p;
        swap(next[g], next[g + 1]);
        generate_simples(next, word + char('1' + g));
    }
}

void init_simples() {
    generate_simples(id, "");
    Perm p = id;
    do {
        Simple simple;
        simple.word = reduced_words[encode(p)];
        simple.perm = p;
        for (int g = 0; g < 3; ++g) {
            if (p[g] > p[g + 1]) simple.finishes |= 1U << g;
            if (find(p.begin(), p.end(), g + 1) < find(p.begin(), p.end(), g))
                simple.starts |= 1U << g;
        }
        simple_index[encode(p)] = int(simples.size());
        simples.push_back(simple);
    } while (next_permutation(p.begin(), p.end()));
    assert(simples.size() == 24);
    for (int x = 0; x < 24; ++x) {
        p = simples[x].perm;
        assert(x == 0 || !simples[x].word.empty());
        knot[x] = p[p[p[p[0]]]] == 0 && p[p[0]] != 0;
        for (int y = 0; y < 24; ++y) {
            product_index[x][y] = simple_index[encode(product(p, simples[y].perm))];
            if (y != 0 && (simples[y].finishes & ~simples[x].starts) == 0)
                preceding[x].push_back(y);
        }
    }
}

struct Tail {
    Matrix test;
    int permutation;
    string word;
};
vector<Tail> prefixes[24][cutoff + 1];

Matrix weighted_transpose(const Matrix& x) {
    Matrix test{};
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j) test[i * 3 + j] = times(weight_two, x[j * 3 + i]);
    for (int i = 0; i < 2; ++i)
        for (int j = 0; j < 2; ++j) test[9 + i * 2 + j] = x[9 + j * 2 + i];
    return test;
}

void generate_prefixes(int end, int current, int perm, const string& word, const Matrix& matrix) {
    prefixes[end][word.size()].push_back({weighted_transpose(matrix), perm, word});
    for (int first : preceding[current]) {
        const auto& w = simples[first].word;
        if (w.size() + word.size() <= cutoff)
            generate_prefixes(end, first, product_index[first][perm], w + word,
                              prepend_word(matrix, w));
    }
}

struct Counts { uint64_t forms = 0, knots = 0, hits = 0; };

void visit(Counts& counts, const Matrix& matrix, int current, int perm, int left,
           int target, const string& suffix) {
    if (left <= cutoff) {
        const auto& options = prefixes[current][left];
        counts.forms += options.size();
        for (const auto& option : options) {
            if (!knot[product_index[option.permutation][perm]]) continue;
            ++counts.knots;
            int value = 0;
            for (int i = 0; i < 13; ++i)
                value = plus_mod(value, times(option.test[i], matrix[i]));
            if (value == target) {
                ++counts.hits;
                cout << "hit " << option.word << suffix << '\n';
            }
        }
        return;
    }
    for (int first : preceding[current]) {
        const auto& w = simples[first].word;
        const int length = int(w.size());
        if (length <= left)
            visit(counts, prepend_word(matrix, w), first, product_index[first][perm],
                  left - length, target, w + suffix);
    }
}

int main(int argc, char** argv) {
    assert(delta != 0);
    if (argc == 2 && string(argv[1]) == "eval") {
        string word;
        while (getline(cin, word)) {
            int writhe = 0;
            for (char c : word) {
                if (c >= '1' && c <= '3') ++writhe;
                else if (c >= 'a' && c <= 'c') --writhe;
                else return 2;
            }
            const int trace = plus_mod(trivial_block_trace(writhe),
                block_trace(prepend_word(identity_blocks(), word)));
            cout << times(times(trace, inv_delta), signed_power(curl, -writhe)) << '\n';
        }
        return 0;
    }
    if (argc != 4) return 2;
    const int n = stoi(argv[1]), twists = stoi(argv[2]), last = stoi(argv[3]);
    if (n < 1 || twists < 0 || last < 1 || last >= 24) return 2;
    init_simples();
    const auto& word = simples[last].word;
    if (int(word.size()) > n) return 2;
    for (int i = 1; i < 24; ++i) generate_prefixes(i, i, 0, "", identity_blocks());
    string correction;
    for (int i = 0; i < 2 * twists; ++i) correction += "abacba";
    const auto start = prepend_word(identity_blocks(), correction);
    assert(prepend_word(prepend_word(identity_blocks(), "abacba"), "123121")
           == identity_blocks());
    assert(plus_mod(trivial_block_trace(3), block_trace(prepend_word(identity_blocks(), "123")))
           == times(delta, power(curl, 3)));
    const int writhe = n - 12 * twists;
    const int target = plus_mod(times(delta, signed_power(curl, writhe)),
                                neg(trivial_block_trace(writhe)));
    Counts counts;
    visit(counts, prepend_word(start, word), last, last, n - int(word.size()), target, word);
    cout << "right n=" << n << " k=" << twists << " last=" << last
         << " A=" << A << " modulus=" << MOD << " target=" << target
         << " forms=" << counts.forms << " knots=" << counts.knots
         << " hits=" << counts.hits << '\n';
    return 0;
}
