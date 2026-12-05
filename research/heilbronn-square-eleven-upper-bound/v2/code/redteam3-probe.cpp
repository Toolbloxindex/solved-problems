// Expose candidate boxes and branch decisions to a separate rational oracle.
#define main submitted_cover_main
#include "stage3/cover11.cpp"
#undef main

bool has(const Bits &bits, int id) {
    return (bits.w[id / 64] >> (id % 64)) & 1;
}

void print_point(P p) {
    cout << ' ' << p.x.l << ' ' << p.x.h << ' ' << p.y.l << ' ' << p.y.h;
}

int main(int argc, char **) {
    if (argc > 1) {
        rn = 1;
        rd = 12;
        while (cin >> F) {
            Box box = root();
            auto bounds = vars(box);
            for (int j = 0; j < dims(); ++j) cin >> bounds[j]->l >> bounds[j]->h;
            assert(cin);
            bool kept = propagate(box);
            cout << kept;
            if (kept) {
                for (P point : box) print_point(point);
            }
            cout << '\n';
        }
        return 0;
    }

    localcap = 9;
    cliquecap = 20;
    partial = passes = 2;
    color = true;
    for (int id = 0; id < SZ; ++id) {
        const int x = (id / M) * (Q / M), y = (id % M) * (Q / M);
        cells[id] = {{x, x + Q / M}, {y, y + Q / M}};
    }
    while (cin >> F >> rn >> rd) {
        if (rho_q2 != I(rn) * Q * Q / rd) {
            fill(ready.begin(), ready.end(), 0);
            fill(tri.begin(), tri.end(), Bits{});
        }
        rho_q2 = I(rn) * Q * Q / rd;
        rho_4q2 = 4 * I(rn) * Q * Q / rd;
        Box original = root();
        auto bounds = vars(original);
        for (int j = 0; j < dims(); ++j) cin >> bounds[j]->l >> bounds[j]->h;
        vector<int> labels(NPT - F);
        for (int &label : labels) cin >> label;
        assert(cin && is_sorted(labels.begin(), labels.end()));

        // Reset candidate slots so stale rectangles cannot pass the oracle.
        clipped.fill(P{{1, 0}, {1, 0}});
        fill(edge.begin(), edge.end(), Bits{});
        Box support = original;
        t = {};
        bool closed = one(support);
        cout << closed;
        for (int i = 0; i < F; ++i) print_point(support[i]);
        for (int id : labels) print_point(clipped[id]);
        for (size_t j = 0; j < labels.size(); ++j) {
            for (size_t k = j + 1; k < labels.size(); ++k) {
                cout << ' ' << has(edge[labels[j]], labels[k]);
                for (size_t l = k + 1; l < labels.size(); ++l) {
                    cout << ' ' << has(trmask(labels[j], labels[k]), labels[l]);
                }
            }
        }
        for (size_t j = 0; j < labels.size(); ++j) {
            chosen[j] = labels[j];
            Box prefix = constrain(support, j + 1);
            cout << ' ' << tighten(prefix, F + j + 1, 1);
            for (int k = 0; k < F + static_cast<int>(j) + 1; ++k)
                print_point(prefix[k]);
        }
        Bits witness_cells;
        for (int id : labels) witness_cells.set(id);
        int limit = 1;
        cout << ' ' << search(witness_cells, 0, support, limit) << ' ' << reason;
        t = {};
        cout << ' ' << outer(original, 1) << ' ' << t.unknown << endl;
    }
}
