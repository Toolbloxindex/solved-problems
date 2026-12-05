"""Independently check the short-triangle coverage, palettes, and example."""
import argparse
from collections import Counter
from itertools import combinations, permutations, product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ANCHORS = (0, 15, 51)
SUPPORTS = tuple(frozenset(i for i in range(12) if (x >> i) & 1) for x in range(4096))
DIST = tuple(tuple((a ^ b).bit_count() for b in range(64)) for a in range(64))


def distance(x, y):
    return DIST[x & 63][y & 63] + DIST[x >> 6][y >> 6]


def domains():
    base, singles = [], []
    for x, support in enumerate(SUPPORTS):
        if len(support) % 2:
            continue
        d = tuple(len(support ^ SUPPORTS[a]) for a in ANCHORS)
        if max(d) <= 8:
            (singles if d.count(8) == 1 else base).append(x)
    assert (len(base),len(singles)) == (1279,585)
    return base,singles


def low_actions():
    actions = set()
    for a,b,c in permutations(ANCHORS):
        X,Y = SUPPORTS[b] ^ SUPPORTS[a], SUPPORTS[c] ^ SUPPORTS[a]
        blocks = (X & Y, X - Y, Y - X)
        assert tuple(map(len,blocks)) == (2,2,2)
        for choice in product(*(permutations(sorted(g)) for g in blocks)):
            sources = (*choice[0],*choice[1],*choice[2])
            actions.add(tuple(sum(2**j for j,i in enumerate(sources)
                                  if i in SUPPORTS[x] ^ SUPPORTS[a]) for x in range(64)))
    assert len(actions) == 48
    assert all({p[a] for a in ANCHORS} == set(ANCHORS) for p in actions)
    return actions


def high_actions():
    actions = [tuple(sum(2**j for j,i in enumerate(p) if i in SUPPORTS[x])
                     for x in range(64)) for p in permutations(range(6))]
    assert len(set(actions)) == 720
    return actions


def one_orbit(pin,low,high):
    return {f[pin & 63] + 64*g[pin >> 6] for f in low for g in high}


def pair_orbit(pins,low,high):
    a,b = pins
    low_pairs = {(p[a & 63],p[b & 63]) for p in low}
    high_pairs = {(p[a >> 6] << 6,p[b >> 6] << 6) for p in high}
    result = set()
    for i,j in low_pairs:
        for u,v in high_pairs:
            x,y = i+u,j+v
            result.add((x,y) if x < y else (y,x))
    return result


def clashes(domain, colors):
    assert len(domain) == len(colors)
    assert all(type(c) is int and 0 <= c < 13 for c in colors)
    by_color = [[] for _ in range(13)]
    for x,c in zip(domain,colors):
        by_color[c].append(x)
    return sorted((x,y) for part in by_color for x,y in combinations(part,2) if distance(x,y) == 8)


def trim(base, pins):
    return sorted([x for x in base if all(distance(x,a) <= 8 for a in pins)] + list(pins))


def check_trace(root, pins, steps, proof_dir):
    clauses = []
    index = {x:i+1 for i,x in enumerate(root)}
    clauses.extend((index[p],) for p in pins)
    clauses.extend((-index[x],-index[y]) for x,y in combinations(root,2) if distance(x,y) > 8)
    domain = root[:]
    mandatory = set(pins)
    for i,node in enumerate(steps):
        actual = clashes(domain,node["colors"])
        outside = sorted(index[x] for x in set(root)-set(domain))
        if i+1 == len(steps):
            assert not actual and "edge" not in node
            clauses.append(tuple(outside))
        else:
            assert actual == [tuple(node["edge"])]
            a,b = actual[0]
            clauses.extend((index[x],*outside) for x in (a,b))
            mandatory.update((a,b))
            domain = [x for x in domain if distance(x,a) <= 8 and distance(x,b) <= 8]
            assert mandatory <= set(domain)
    # Check that adding the empty clause is a reverse unit propagation step.
    chosen = set()
    while True:
        units = set()
        for clause in clauses:
            if chosen.intersection(clause):
                continue
            live = [i for i in clause if -i not in chosen]
            if not live:
                if proof_dir:
                    stem = "-".join(map(str,pins))
                    with (proof_dir / (stem+".cnf")).open("w") as out:
                        print("p cnf",len(root),len(clauses),file=out)
                        for row in clauses:
                            print(*row,0,file=out)
                    (proof_dir / (stem+".rup")).write_text("0\n")
                return len(steps)-1
            if len(live) == 1:
                units.add(live[0])
        assert units - chosen, "missing unit conflict"
        chosen.update(units)


def check_boundary(file, limit):
    record = json.loads((HERE / file).read_text())
    points,colors = record["points"],record["colors"]
    assert points == sorted(set(points)) and set(ANCHORS) <= set(points)
    assert all(len(SUPPORTS[x]) % 2 == 0 for x in points)
    assert all(distance(x,a) <= 8 for x in points for a in ANCHORS)
    pins = [x for x in points if sum(distance(x,a) == 8 for a in ANCHORS) == 1]
    assert pins == record["pins"] and len(pins) <= limit
    assert all(distance(a,b) <= 6 for a,b in combinations(pins,2))
    assert not clashes(points,colors)
    assert all(distance(x,y) <= 8 for x,y in combinations(points,2))
    clique = record["four_clique"]
    assert len(set(clique)) == 4 and set(clique) <= set(points)
    assert all(distance(x,y) == 8 for x,y in combinations(clique,2))
    edges = [(x,y) for x,y in combinations(points,2) if distance(x,y) == 8]
    max_wings = max_separating = projection_hits = 0
    wings = [sum(2**i for i in c) for c in combinations(range(8),4) if 0 in c]
    wing_vertices = [(3840 | w, 3840 | (255 ^ w)) for w in wings]
    pair_masks = [2**i + 2**j for i,j in combinations(range(8),2)]
    normalized = {}
    for a,b in edges:
        delta = a ^ b
        if delta not in normalized:
            order = sorted(range(12),key=lambda i:(i not in SUPPORTS[delta],i))
            normalized[delta] = tuple(sum(2**j for j,i in enumerate(order) if i in SUPPORTS[x])
                                      for x in range(4096))
        images = normalized[delta]
        moved = [images[x ^ a] for x in points]
        compatible = set(wings)
        projection_types = set()
        heavy_types = set()
        for x in moved:
            proj = x >> 8
            projection_types.add(proj)
            blocked = [w for w,(u,v) in zip(wings,wing_vertices)
                       if (x ^ u).bit_count() > 8 or (x ^ v).bit_count() > 8]
            compatible.difference_update(blocked)
            if len(blocked) > 1:
                heavy_types.add(proj)
        max_wings = max(max_wings,len(compatible))
        max_separating = max(max_separating,max(sum((w & p).bit_count() == 1 for w in compatible)
                                               for p in pair_masks))
        for center in range(16):
            if center.bit_count() > 2:
                continue
            outside = {x for x in projection_types if (x ^ center).bit_count()>2}
            if len(outside) <= 1 and not (heavy_types - (outside | {center})):
                projection_hits += 1
    assert max_wings < 25 and max_separating < 19 and projection_hits == 0
    print("boundary",len(points),"vertices",len(edges),"edges","clique",clique,
          "maximum compatible wings",max_wings,"maximum separating",max_separating,
          "projection hits",projection_hits,"colors",len(set(colors)),flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proof-dir",type=Path)
    parser.add_argument("--single-only",action="store_true")
    parser.add_argument("--audit-adjacent",action="store_true")
    args = parser.parse_args()
    if args.proof_dir:
        args.proof_dir.mkdir(exist_ok=True)
    base,singles = domains()
    p,q = low_actions(),high_actions()
    full = json.loads((HERE / "double13-tabu.json").read_text())
    assert full["q"] == 13 and not clashes(base,full["colors"])
    covered_one = set()
    for row in json.loads((HERE / "single-pin.json").read_text()):
        pin = row["pin"]
        assert pin in singles and not clashes(trim(base,(pin,)),row["colors"])
        orb = one_orbit(pin,p,q)
        assert not covered_one & orb
        covered_one.update(orb)
    assert covered_one == set(singles)
    print("base",len(base),"singletons",len(singles),"verified singleton orbits",
          len(json.loads((HERE / "single-pin.json").read_text())),flush=True)
    if args.single_only:
        check_boundary("boundary-single.json",1)
        return
    limit = 8 if args.audit_adjacent else 6
    expected = {(a,b) for a,b in combinations(singles,2) if distance(a,b) <= limit}
    seen = set()
    counts = Counter()
    sources = ["pair-pin.jsonl","pair-fallback.jsonl","pair-warm.jsonl"]
    for file in sources:
        for line in (HERE / file).read_text().splitlines():
            row = json.loads(line)
            pins = tuple(row["pins"])
            if distance(*pins) > limit:
                continue
            assert pins in expected
            domain = trim(base,pins)
            if "edge" in row:
                steps = [{"colors":row["colors"],"edge":row["edge"]},{"colors":row["child_colors"]}]
                counts["split_nodes"] += check_trace(domain,pins,steps,args.proof_dir)
            else:
                assert not clashes(domain,row["colors"])
            orb = pair_orbit(pins,p,q)
            assert not seen & orb and orb <= expected
            seen.update(orb)
            counts[file] += 1
    print("base",len(base),"singletons",len(singles),"compatible pairs",len(expected),"covered",len(seen),
          "orbits and split nodes",dict(counts),flush=True)
    if args.audit_adjacent:
        residual = expected-seen
        representatives = [(204,816),(452,3592)]
        one,two = [pair_orbit(pins,p,q) for pins in representatives]
        assert not one & two and residual == one | two
        print("uncovered pair orbits",representatives,"labeled pairs",len(residual),flush=True)
    else:
        assert seen == expected
        check_boundary("boundary.json",2)


if __name__ == "__main__":
    main()
