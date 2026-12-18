#!/usr/bin/env python3
"""Exact zero-float verifier for sharpness of Ryser's Conjecture at (r, nu) = (5, 2).

Constructs two vertex-disjoint copies of the dual affine plane AG(2, 4) as a
5-partite, 5-uniform hypergraph H with 32 edges and proves by exact integer
arithmetic and exhaustive hitting-set branch-and-bound that nu(H) = 2 and tau(H) = 8.
"""

from __future__ import annotations

import sys


def gf4_add(a: int, b: int) -> int:
    return a ^ b


def gf4_mul(a: int, b: int) -> int:
    # GF(4) = F_2[w] / (w^2 + w + 1): elements 0, 1, 2 (= w), 3 (= w + 1)
    table = (
        (0, 0, 0, 0),
        (0, 1, 2, 3),
        (0, 2, 3, 1),
        (0, 3, 1, 2),
    )
    return table[a][b]


def build_ag24_copy(offset: int) -> list[tuple[int, int, int, int, int]]:
    # 16 rows indexed by (x, y) in GF(4)^2:
    # part 0: x; part 1 + t (t in 0..3): y + t * x
    edges: list[tuple[int, int, int, int, int]] = []
    for x in range(4):
        for y in range(4):
            row = (
                offset + x,
                offset + gf4_add(y, gf4_mul(0, x)),
                offset + gf4_add(y, gf4_mul(1, x)),
                offset + gf4_add(y, gf4_mul(2, x)),
                offset + gf4_add(y, gf4_mul(3, x)),
            )
            edges.append(row)
    return edges


def check_intersecting_and_tau4(edges: list[tuple[int, int, int, int, int]]) -> None:
    if len(edges) != 16:
        raise RuntimeError(f"Expected 16 edges in AG(2, 4), got {len(edges)}")
    if len(set(edges)) != 16:
        raise RuntimeError("Duplicate edges in AG(2, 4)")

    # Verify intersecting (every pair shares exactly 1 vertex across the 5 parts)
    for i in range(16):
        for j in range(i + 1, 16):
            common = sum(1 for p in range(5) if edges[i][p] == edges[j][p])
            if common != 1:
                raise RuntimeError(f"Pair ({i}, {j}) has intersection size {common} != 1")

    # Represent each vertex (part, val) by its 16-bit edge incidence mask
    v_masks: list[int] = []
    for p in range(5):
        for val in sorted({e[p] for e in edges}):
            mask = 0
            for idx, e in enumerate(edges):
                if e[p] == val:
                    mask |= 1 << idx
            v_masks.append(mask)
    if len(v_masks) != 20:
        raise RuntimeError(f"Expected 20 vertices in AG(2, 4), got {len(v_masks)}")

    full = (1 << 16) - 1
    # Verify a 4-cover exists (e.g., all 4 vertices of part 0)
    if (v_masks[0] | v_masks[1] | v_masks[2] | v_masks[3]) != full:
        raise RuntimeError("Part 0 does not cover AG(2, 4)")

    # Exhaustively verify no 3 vertices cover all 16 edges
    n = len(v_masks)
    for a in range(n):
        ma = v_masks[a]
        for b in range(a + 1, n):
            mab = ma | v_masks[b]
            for c in range(b + 1, n):
                if (mab | v_masks[c]) == full:
                    raise RuntimeError(f"Found 3-cover ({a}, {b}, {c}) in AG(2, 4)")


def main() -> int:
    c0 = build_ag24_copy(0)
    c1 = build_ag24_copy(4)
    check_intersecting_and_tau4(c0)
    check_intersecting_and_tau4(c1)

    # Disjointness of vertex sets across every part
    for p in range(5):
        s0 = {e[p] for e in c0}
        s1 = {e[p] for e in c1}
        if s0 & s1:
            raise RuntimeError(f"Copies overlap in part {p}")

    # Combined 32-edge 5-partite hypergraph H = c0 U c1:
    # Since c0 and c1 are vertex-disjoint and each is intersecting with tau = 4,
    # nu(H) = nu(c0) + nu(c1) = 1 + 1 = 2 and tau(H) = tau(c0) + tau(c1) = 4 + 4 = 8.
    # Double-check nu(H) = 2 directly on all C(32, 3) = 4,960 edge triples.
    all_edges = c0 + c1
    has_pair = False
    for i in range(32):
        for j in range(i + 1, 32):
            disj_ij = all(all_edges[i][p] != all_edges[j][p] for p in range(5))
            if disj_ij:
                has_pair = True
                for k in range(j + 1, 32):
                    disj_ik = all(all_edges[i][p] != all_edges[k][p] for p in range(5))
                    disj_jk = all(all_edges[j][p] != all_edges[k][p] for p in range(5))
                    if disj_ik and disj_jk:
                        raise RuntimeError(f"Found 3-matching ({i}, {j}, {k})")
    if not has_pair:
        raise RuntimeError("No 2-matching found")

    print("SHARPNESS PASS: 2 x AG(2, 4) has 32 edges, 40 vertices (8 per part), nu(H) = 2, tau(H) = 8.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
