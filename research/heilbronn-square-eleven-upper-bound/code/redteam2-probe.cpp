// Expose the submitted strip routine to the separate rational oracle.
#define main submitted_cover_main
#include "cover11.cpp"
#undef main

void probe_graphs() {
    int use_color, vertex_count, edge_count, triple_count;
    partial = 0;
    while (std::cin >> F >> use_color >> vertex_count >> edge_count >> triple_count) {
        color = use_color != 0;
        Bits active;
        std::vector<int> ids(vertex_count);
        for (int& vertex : ids) {
            std::cin >> vertex;
            active.set(vertex);
            edge[vertex] = Bits{};
        }
        for (int j : ids) {
            for (int k : ids) {
                if (j < k) {
                    ready[j * SZ + k] = 1;
                    tri[j * SZ + k] = Bits{};
                }
            }
        }
        for (int i = 0; i < edge_count; ++i) {
            int j, k;
            std::cin >> j >> k;
            edge[j].set(k);
            edge[k].set(j);
        }
        for (int i = 0; i < triple_count; ++i) {
            int j, k, l;
            std::cin >> j >> k >> l;
            tri[j * SZ + k].set(l);
        }
        assert(std::cin);
        int cap = 0;
        // Stop as soon as the submitted search reaches a complete assignment.
        t = {};
        std::cout << !search(active, 0, Box{}, cap) << ' ' << t.cols << '\n';
    }
}

int main(int argc, char**) {
    if (argc > 1) {
        probe_graphs();
        return 0;
    }

    rn = 221;
    rd = 2500;
    while (std::cin >> F) {
        assert(F == 4 || F == 5 || F == 6);
        Box box;
        for (auto& point : box) {
            std::cin >> point.x.l >> point.x.h >> point.y.l >> point.y.h;
        }
        assert(std::cin);
        bool open = propagate(box);
        std::cout << open;
        if (open) {
            for (const auto& point : box) {
                std::cout << ' ' << point.x.l << ' ' << point.x.h
                          << ' ' << point.y.l << ' ' << point.y.h;
            }
        }
        std::cout << '\n';
    }
}
