// Second check of the integer certificates. No normalization of any grid row.
// Input is the integer data in verify_upper_bound.py, exported by audit.py.
// Uses signed 128-bit integer arithmetic (__int128) for all cost accumulations.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using I = int64_t;
using Big = __int128;
using W = array<I,7>;
using R = array<int,3>;

string to_string_i128(Big x) {
    if (x == 0) return "0";
    bool neg = x < 0;
    unsigned __int128 u = neg ? -static_cast<unsigned __int128>(x)
                              : static_cast<unsigned __int128>(x);
    string s;
    while (u > 0) {
        s.push_back(char('0' + int(u % 10)));
        u /= 10;
    }
    if (neg) s.push_back('-');
    reverse(s.begin(), s.end());
    return s;
}

R order(R r) { sort(r.begin(), r.end()); return r; }
int sum(const R& r) { return r[0] + r[1] + r[2]; }
I U(const R& r) {
    I u = 0, n = sum(r);
    for (int x : r) { I d = 3*I(x) - n; u += d*d*d; }
    assert(u % 3 == 0);
    return u / 3;
}
I S(const R& r) {
    I s = 0;
    for (int i = 0; i < 3; i++) { I d = r[i] - r[(i+1)%3]; s += d*d; }
    return s;
}
I f[46][46];
I value(R r) { r = order(r); return f[r[2]][r[1]]; }
struct Row { R r; Big cost; I u; };
struct Result { Big gap; I count; };

Result scan(R t, W w, bool inner) {
    int q = sum(t) == 285 ? 729 : 243, m = q == 729 ? 45 : 20;
    auto legal = [&](R r) {
        int n = sum(r);
        if (n < t[2]) return false;
        if (q == 729) {
            if (n != 112) return n < 112;
            r = order(r);
            return r == R{22,45,45} || r == R{36,36,40};
        }
        if (n == 44) return *min_element(r.begin(), r.end()) >= 8;
        if (n != 45) return n < 45;
        r = order(r);
        return r == R{9,18,18} || r == R{15,15,15};
    };
    vector<Row> rows[3];
    Big total = -Big(t[0])*t[1]*t[2]*w[6];
    for (int i = 0; i < 3; i++) {
        I n = t[i];
        total += Big(w[2*i])*n*(q - n) + Big(w[2*i+1])*n*(q - n*n);
        for (int x = 0; x <= m; x++) for (int y = 0; y <= m; y++) {
            R r{x, y, int(n) - x - y};
            if (r[2] < 0 || r[2] > m || !legal(r)) continue;
            Big row_cost = Big(w[2*i])*S(r) + Big(w[2*i+1])*U(r)
                         + ((!inner && n == 111) ? Big(value(r)) : Big(0));
            rows[i].push_back({r, row_cost, U(r)});
        }
    }
    bool has_best = false;
    Big best = 0;
    I count = 0;
    for (const auto& X : rows[0]) for (const auto& Y : rows[1]) {
        bool ok[3][46] = {};
        for (int k = 0; k < 3; k++) for (int v = 0; v <= m; v++) {
            ok[k][v] = true;
            for (int i = 0; i < 3; i++)
                if (!legal({X.r[i], Y.r[(6-i-k)%3], v})) ok[k][v] = false;
        }
        for (const auto& Z : rows[2]) {
            if (!ok[0][Z.r[0]] || !ok[1][Z.r[1]] || !ok[2][Z.r[2]]) continue;
            count++;
            I cubic = -3*(X.u + Y.u + Z.u);
            Big cost = X.cost + Y.cost + Z.cost;
            for (int j = 0; j < 3; j++) {
                R r;
                for (int i = 0; i < 3; i++) r[i] = X.r[i] + Y.r[(i+j)%3] + Z.r[(i+3-j)%3];
                cubic += U(r);
                if (inner) cost -= Big(value(r));
            }
            assert(cubic % 18 == 0);
            Big cur = cost + Big(w[6])*(cubic / 18);
            if (!has_best || cur < best) { best = cur; has_best = true; }
        }
    }
    assert(count > 0 && has_best);
    return {best*((q - 1)/2) - total, count};
}

int main() {
    int a, b, c, n, tests = 0;
    while (cin >> a >> b >> c >> n) {
        W w; for (I& x : w) cin >> x;
        for (auto& row : f) fill(begin(row), end(row), 0);
        Big extra = 0;
        if (n) {
            W z; for (I& x : z) cin >> x;
            for (int i = 0; i < n; i++) {
                int u, v; I g; cin >> u >> v >> g; f[u][v] = g;
            }
            int mult = (a == 111) + (b == 111) + (c == 111);
            extra = Big(mult) * (Big(f[45][45]) - scan({45,45,21}, z, true).gap);
        }
        auto r = scan({a,b,c}, w, false);
        assert(r.gap > extra);
        cout << a << " " << b << " " << c << " " << r.count << " "
             << to_string_i128(r.gap - extra) << endl;
        ++tests;
    }
    assert(tests == 24);
}
