"""Portable replay of the finite checks. No optional solver imports."""
import json
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random

import auxiliary
from benchmarks import certificates, fixtures
from charging import classify, out_reach
from hunt import gen
from local import inspect
from reserve import contract_mixed, cores, rows, verify
from revised import counts, run_local, truth_tables
from samples import sample


def legacy():
    cache = json.loads(Path("certs.json").read_text())
    saved = json.loads(Path("scan.json").read_text())
    checked = {}
    rng = Random(1970)
    kinds = Counter()
    for (z, G), old in zip(sample(), saved, strict=True):
        t = z["t"]
        assert (t, z["seed"]) == (old["t"], old["seed"])
        k = t//4+1
        run_local(G, t, rng)
        kinds[old['kind']] += 1

        def check(H, sets=None):
            n, E = H[:2]
            R = rows(H, k, sets)
            name = repr((n, E, R))
            if name not in checked:
                checked[name] = str(verify(n, E, R, cache[name]))
            return checked[name]

        assert check(G) == old['results'][0]
        if z["kind"] == 3:
            assert check(contract_mixed(G)) == old['results'][1]
        else:
            for (K, sets, M), item in zip(cores(G), old['results'][1:], strict=True):
                assert check(K, sets) == item["opt"]
    assert sum(kinds.values()) == 95 and len(checked) == len(cache) == 160
    print("Step 1 unresolved sample", dict(kinds), "saved certificates", len(checked))


def hostile():
    rng = Random(373)
    saved = json.loads(Path('hunt.json').read_text())
    assert not saved['failures']
    for t in (8, 12):
        kinds = Counter()
        for i in range(1800):
            G = gen(t, i)
            if not G or not inspect(G, t):
                continue
            J = contract_mixed(G)
            D, tags = inspect(J, t)
            kinds[classify(J, D, t)[0]] += 1
            run_local(G, t, rng, 2)
        assert sum(kinds.values()) == saved['tests'][str(t)]['counts']['accepted']
        print("Saved hunt inputs", t, sum(kinds.values()), sorted(kinds.items()))
    for t in (8, 12, 16, 20):
        for label, G in fixtures(t):
            if label.startswith("outside"):
                assert out_reach(G) == (label == 'outside1')
            for x, y in (G[3:], G[3:][::-1]):
                run_local((*G[:3], x, y), t, rng, 8)
    # Terminal coincidences and arbitrary directions, including cycles,
    # antiparallel arcs, contraction to one vertex and the case k = 2.
    for t in (4, 8):
        arcs = [(a, b) for a in range(3) for b in range(3) if a != b]
        for m in product(range(3), repeat=len(arcs)):
            E = [e for e, d in zip(arcs, m) for _ in range(d)]
            for h, x, y in ((0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2)):
                G = (3, E, h, x, y)
                if inspect(G, t):
                    run_local(G, t, rng)
                    counts["three vertex"] += 1
        G = (2, [(0, 1), (1, 0)], 0, 1, 1)
        run_local(G, t, rng)
    assert counts['terminal occurrences'] and counts['private'] and counts['cubic payments']


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    truth_tables()
    auxiliary.run()
    auxiliary.uncross_and_lift()
    certificates()
    hostile()
    legacy()
    for key, value in sorted(counts.items()):
        print(key, value)
    print("PASS")


if __name__ == '__main__':
    main()
