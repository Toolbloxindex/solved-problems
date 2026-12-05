"""Reconstruct the pair-separation cover, its SAT proof, and the model diagnostics."""
from collections import Counter
import itertools
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = (0, 255, 3855, 4080)
E = tuple(x for x in range(4096) if x.bit_count() % 2 == 0)
SUPPORT = [frozenset(i for i in range(12) if x & 1 << i) for x in range(4096)]


def dist(a, b):
    return len(SUPPORT[a] ^ SUPPORT[b])


def unblocked(edges, points):
    return [(u, v) for u, v in edges
            if all(dist(p, u) <= 8 and dist(p, v) <= 8 for p in points)]


def orbit_certificate():
    data = json.loads((HERE / "pattern.json").read_text())
    assert data["edge"] == [0, 255]
    a, b = data["edge"]
    domain = [x for x in E if dist(x, a) <= 8 and dist(x, b) <= 8]
    variables = {x: j for j, x in enumerate(domain, 1)}
    outer = [x for x in domain if dist(x, a) == dist(x, b) == 8]
    wings = [(u, v) for u, v in itertools.combinations(outer, 2) if dist(u, v) == 8]
    assert len(outer) == 70 and len(wings) == 35
    for u, v in wings:
        assert SUPPORT[u] & SUPPORT[b] == SUPPORT[b] - SUPPORT[v]
        assert dist(u, v) == 8

    centers = data["centers"]
    assert len(centers) == len(set(centers)) == 13 and all(c.bit_count() % 2 for c in centers)
    initial = set(data["pattern"])
    large = set(data["large_pattern"])
    base_pair = {6, 7}
    together = {i for i, (u, _) in enumerate(wings) if len(SUPPORT[u] & base_pair) != 1}
    assert large == together and initial < large and len(large) == 15

    base_trim = [x for x in domain
                 if all(dist(x, u) <= 8 and dist(x, v) <= 8
                        for i, (u, v) in enumerate(wings) if i not in large)]
    colors = {x: next(j for j, c in enumerate(centers) if dist(x, c) <= 3) for x in base_trim}
    for group in range(13):
        assert all(dist(x, y) != 8 for x, y in itertools.combinations(
            [x for x, color in colors.items() if color == group], 2))
    (HERE / "colors.json").write_text(json.dumps(sorted(colors.items())) + "\n")

    clauses = [[variables[a]], [variables[b]]]
    for v, w in itertools.combinations(domain, 2):
        if dist(v, w) > 8:
            clauses.append([-variables[v], -variables[w]])
    selectors = []
    pair_trims = {}
    for pair in itertools.combinations(range(8), 2):
        separating = [(u, v) for u, v in wings if len(SUPPORT[u] & set(pair)) == 1]
        assert len(separating) == 20
        trim = {x for x in domain if len(unblocked(separating, (x,))) == 20}
        assert len(trim) == len(base_trim)
        perm = dict(zip((*pair, *(i for i in range(8) if i not in pair)), (6, 7, *range(6))))
        permutation = [sum(1 << perm.get(i, i) for i in SUPPORT[x]) for x in domain]
        iso = dict(zip(domain, permutation))
        assert set(iso.values()) == set(domain)
        assert {iso[x] for x in trim} == set(colors)
        outside = [variables[x] for x in domain if x not in trim]
        selector = len(domain) + len(selectors) + 1
        selectors.append(selector)
        clauses.extend([-selector, -j] for j in outside)
        clauses.append([-selector, *outside])  # The verified 13-coloring rules out full containment.
        pair_trims[pair] = trim
    clauses.append(selectors)
    with (HERE / "coverage.cnf").open("w") as out:
        print(f"p cnf {len(domain) + len(selectors)} {len(clauses)}", file=out)
        for clause in clauses:
            print(*clause, 0, file=out)
    with (HERE / "coverage.rup").open("w") as out:
        for selector in selectors:
            print(-selector, 0, file=out)
        print(0, file=out)
    print("orbit certificate:", len(domain), "edge-domain points,", len(base_trim),
          "points per cover,", len(selectors), "pair placements,", len(clauses),
          "clauses,", len(selectors) + 1, "RUP additions")
    return set(base_trim), initial, wings


def projection_certificate(wings):
    domain = [x for x in E if dist(x, 0) <= 8 and dist(x, 255) <= 8]
    variables = {x: j for j, x in enumerate(domain, 1)}
    weak = {x for x in domain if sum(dist(x, u) > 8 or dist(x, v) > 8 for u, v in wings) <= 1}
    assert len(weak) == 1340
    outside = frozenset(range(8, 12))
    rows = {r["center"]: r["colors"]
            for line in (HERE / "projection.jsonl").open() if (r := json.loads(line))}
    templates = {}
    for c, saved in rows.items():
        centered = SUPPORT[c << 8]
        trim = {x for x in weak if len((SUPPORT[x] & outside) ^ centered) <= 2}
        colors = dict(saved)
        assert len(colors) == len(saved) and set(colors) == trim
        assert set(colors.values()) <= set(range(13))
        for group in range(13):
            assert all(dist(x, y) != 8 for x, y in itertools.combinations(
                [x for x, k in colors.items() if k == group], 2))
        templates[c.bit_count()] = (centered, trim)
    assert set(templates) == {0, 1, 2}
    clauses = [[variables[0]], [variables[255]]]
    for v, w in itertools.combinations(domain, 2):
        if dist(v, w) > 8:
            clauses.append([-variables[v], -variables[w]])
    selectors = []
    for c in range(16):
        centered = SUPPORT[c << 8]
        if len(centered) > 2:
            continue
        target_center, target = templates[len(centered)]
        p = dict(zip((*sorted(centered), *sorted(outside - centered)),
                     (*sorted(target_center), *sorted(outside - target_center)), strict=True))
        trim = {x for x in weak if len((SUPPORT[x] & outside) ^ centered) <= 2}
        assert {sum(1 << p.get(i, i) for i in SUPPORT[x]) for x in trim} == target
        selector = len(domain) + len(selectors) + 1
        selectors.append(selector)
        missing = [variables[x] for x in domain if x not in trim]
        clauses.extend([-selector, -j] for j in missing)
        clauses.append([-selector, *missing])
    clauses.append(selectors)
    with (HERE / "projection.cnf").open("w") as out:
        print(f"p cnf {len(domain) + len(selectors)} {len(clauses)}", file=out)
        for clause in clauses:
            print(*clause, 0, file=out)
    with (HERE / "projection.rup").open("w") as out:
        for s in selectors:
            print(-s, 0, file=out)
        print(0, file=out)
    print("projection certificate: weak trim", len(weak), "cover sizes",
          [len(templates[j][1]) for j in range(3)], "center placements", len(selectors),
          "CNF vars", len(domain) + len(selectors), "clauses", len(clauses),
          "RUP additions", len(selectors) + 1)


def root_gate(points):
    best_separating = 0
    proj = False
    for a, b in itertools.combinations(ROOT, 2):
        D = a ^ b
        off = 4095 ^ D
        outer = {x for x in points if (x ^ a).bit_count() == (x ^ b).bit_count() == 8}
        present = [u ^ a for u in outer if u < (u ^ D) and (u ^ D) in outer]
        for i, j in itertools.combinations(sorted(SUPPORT[D]), 2):
            pair = (1 << i) | (1 << j)
            best_separating = max(best_separating, sum((u & pair).bit_count() == 1 for u in present))
        if not proj:
            full = [a ^ off ^ sum(1 << i for i in subset)
                    for subset in itertools.combinations(sorted(SUPPORT[D]), 4)]
            W = [(x, x ^ D) for x in full if x < (x ^ D)]
            weak = all(sum((x ^ u).bit_count() > 8 or (x ^ v).bit_count() > 8
                           for u, v in W) <= 1 for x in points)
            if weak:
                projection = {(x ^ a) & off for x in points}
                proj = any(all((x ^ c).bit_count() <= 2 for x in projection)
                           for c in range(4096) if c & off == c and c.bit_count() <= 2)
    return best_separating, proj


def census(points):
    """Use maximality and the actual distance graph to count wings at all selected edges."""
    p = set(points)
    assert len(p) == len(points) and set(ROOT) <= p and p <= set(E)
    assert all((u ^ v).bit_count() <= 8 for u, v in itertools.combinations(p, 2))
    assert all(any((u ^ v).bit_count() > 8 for v in p) for u in E if u not in p)
    adj = {u: {v for v in p if (u ^ v).bit_count() == 8} for u in p}
    counts = {}
    for a in p:
        for b in adj[a]:
            if a < b:
                counts[a, b] = sum(v < (v ^ a ^ b) and (v ^ a ^ b) in p
                                    for v in adj[a] & adj[b])
    return p, counts


def verify_runs(base_trim, initial, wings):
    domain = {x for x in E if all(dist(x, r) <= 8 for r in ROOT)}
    baseline = json.loads((HERE.parent / "stage-5/pinned-caps.json").read_text())[:8]
    for pal in baseline:
        assert set(pal["holes"]) == {x for x in domain if min(dist(x, z) for z in pal["centers"]) > 3}
    block_perms = list(itertools.permutations(range(3)))
    bit_perms = list(itertools.permutations(range(4)))

    def read_warm(row):
        block_perm = block_perms[row["blocks"]]
        perm = [4 * block_perm[i // 4] + bit_perms[row["permutations"][i // 4]][i % 4]
                for i in range(12)]
        holes = {row["shift"] ^ sum(1 << perm[i] for i in SUPPORT[x])
                 for x in baseline[row["warm"]]["holes"]}
        assert holes <= domain
        return sum(1 << x for x in holes)

    warm_reference = None
    for run in ("baseline", "all", "pair", "pair19", "projected", "combined"):
        source = HERE / (run + ".jsonl")
        if not source.exists():
            continue
        rows = [json.loads(line) for line in source.open()]
        warm = [read_warm(row) for row in rows if "warm" in row]
        assert len(warm) == len(set(warm)) == 1024
        if warm_reference is None:
            warm_reference = warm.copy()
        else:
            assert warm == warm_reference
        counts_at_root, counts_global = Counter(), Counter()
        known_covered = 0
        matches_initial = 0
        saved = []
        separated = 0
        gate_separating = Counter()
        gate_projection = 0
        for row in rows:
            if "wings" in row:
                p, counts = census(row["selected"])
                a, b = row["edge"]
                assert len(counts) and counts[a, b] >= 25 and len(row["wings"]) == 25
                assert len({tuple(sorted(w)) for w in row["wings"]}) == 25
                saved.append((a, b, row["wings"]))
                for u, v in row["wings"]:
                    assert {u, v} <= p and all(dist(x, y) == 8 for x, y in itertools.combinations([a,b,u,v], 2))
                separated += 1
                continue
            if "cover" not in row:
                continue
            p, counts = census(row["maximal"])
            assert p == set(row["selected"]) <= domain
            mask = sum(1 << x for x in p)
            assert all(mask & cut for cut in warm)
            for a, b, pairs in saved:
                assert a not in p or b not in p or len(unblocked(pairs, p)) < len(pairs)
            colors = dict(row["cover"])
            assert len(colors) == len(row["cover"]) and p <= set(colors) <= domain
            assert set(colors.values()) <= set(range(13))
            for group in range(13):
                assert all((x ^ y).bit_count() != 8 for x, y in itertools.combinations(
                    [x for x, color in colors.items() if color == group], 2))
            warm.append(sum(1 << x for x in domain - colors.keys()))
            rr = [counts[a, b] for a, b in itertools.combinations(ROOT, 2)]
            assert rr == row["root_wings"]
            ng = max(counts.values())
            counts_at_root[max(rr)] += 1
            counts_global[ng] += 1
            known_covered += ng >= 25
            sep, proj = root_gate(p)
            gate_separating[sep] += 1
            gate_projection += proj
            if run == "pair":
                assert sep < 20
            if run in ("pair19", "combined"):
                assert sep < 19
            if run in ("projected", "combined"):
                assert not proj
            if run == "all":
                missed = {i for i, (u, v) in enumerate(wings)
                          if any((x ^ u).bit_count() > 8 or (x ^ v).bit_count() > 8 for x in p)}
                matches_initial += missed == initial
                assert ng == 24 and p <= base_trim and missed == initial
        print(run, "adaptive covers", sum(counts_at_root.values()), "root maxima",
              sorted(counts_at_root.items()), "global maxima", sorted(counts_global.items()),
              "covered by stage 6", known_covered, "initial pattern", matches_initial,
              "global separating cuts", separated, "separating maxima",
              sorted(gate_separating.items()), "projection gate", gate_projection)

    for line in (HERE.parent / "stage-5/k4-cap-sample.jsonl").open():
        row = json.loads(line)
        p, counts = census(row["points"])
        assert max(counts.values()) <= 5
        assert root_gate(p)[0] <= 5
    print("ten earlier low-wing maximal models pass the six count cuts and all 168 new root pair cuts")


if __name__ == "__main__":
    certificate = orbit_certificate()
    projection_certificate(certificate[2])
    verify_runs(*certificate)
