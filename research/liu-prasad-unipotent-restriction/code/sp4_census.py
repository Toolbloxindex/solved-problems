"""Finite GSp4 census via Cohen Table 1 and Whittaker multiplicity one."""

from itertools import combinations, product
import json
from pathlib import Path
import sys

# Keep isolated Python mode, with the single campaign-local import made explicit.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from sp4_inventory import bracket, group_three, lies_in, rref_bases


def rank_type(p, a, b, c):
    if (a, b, c) == (0, 0, 0):
        return 0
    discriminant = (b*b-4*a*c) % p
    if not discriminant:
        return 1
    return 2 if pow(discriminant, (p-1)//2, p) == 1 else 3


def label(p, element):
    x, y, z, w = element
    if x == 0:
        return rank_type(p, w, 2*z, y)
    return 4 if y else 2


def row_data(p):
    # name, degree, then Siegel multiplicities for zero, rank 1, split, nonsplit.
    return [
        ("X1", (p+1)**2*(p*p+1), (4*(p+1), p+3, p+3, p+1)),
        ("X2", p**4-1, (2*(p-1), p-1, p+1, p-1)),
        ("X3", p**4-1, (0, p+1, p-1, p+1)),
        ("X4", (p*p-1)**2, (0, p-1, p-1, p+1)),
        ("X5", (p-1)**2*(p*p+1), (0, p-1, p-1, p-3)),
        ("chi2", p*(p+1)*(p*p+1), (2*(p+1), p+2, p+1, p+1)),
        ("chi4", p*(p+1)*(p*p+1), (3*p+1, p+1, p+2, p)),
        ("chi6", p*(p-1)*(p*p+1), (p-1, p-1, p, p-2)),
        ("chi8", p*(p-1)*(p*p+1), (0, p, p-1, p-1)),
        ("tau3", p*p*(p*p+1), (2*p, p, p+1, p-1)),
        ("tau5", p*p*(p*p-1), (0, p, p-1, p+1)),
        ("theta5", p**4, (p, p, p, p)),
    ]


def prime_fourier(bins):
    assert len(set(bins[1:])) == 1, bins
    return bins[0] - bins[1]


def recover_traces(p, elements):
    traces = {}
    nonsquare = next(i for i in range(2, p) if pow(i, (p-1)//2, p) == p-1)
    siegel_reps = [(0, 0, 0), (1, 0, 0), (1, 0, -1), (1, 0, -nonsquare)]
    dual = [(a, b, c, rank_type(p, a, b, c))
            for a, b, c in product(range(p), repeat=3)]
    for name, degree, multiplicities in row_data(p):
        values = []
        for w, z, y in siegel_reps:
            bins = [0]*p
            for a, b, c, kind in dual:
                bins[(a*w+b*z+c*y) % p] += multiplicities[kind]
            values.append(prime_fourier(bins))
        assert values[0] == degree, (p, name, values)
        # Re-evaluate the known Fourier data on every Siegel character.
        for a, b, c, kind in dual:
            bins = [0]*p
            for w, z, y in product(range(p), repeat=3):
                bins[(-a*w-b*z-c*y) % p] += values[label(p, (0, y, z, w))]
            assert prime_fourier(bins) == multiplicities[kind]*p**3
        known = [0]*p
        regular = [0]*p
        for x, y, z, w in elements:
            phase = (-x-y) % p
            kind = label(p, (x, y, z, w))
            if kind == 4:
                regular[phase] += 1
            else:
                known[phase] += values[kind]
        coefficient = prime_fourier(regular)
        assert coefficient == p*p
        value, remainder = divmod(p**4-prime_fourier(known), coefficient)
        assert remainder == 0
        traces[name] = values + [value]
    return traces


def exponentiate(p, vector):
    x, y, z, w = vector
    return (x, y, (z+x*y*pow(2, -1, p)) % p,
            (w-x*x*y*pow(6, -1, p)) % p)


def lie_subgroups(p):
    for pivots, basis in rref_bases(p):
        brackets = [bracket(a, b, p) for a, b in combinations(basis, 2)]
        if not all(lies_in(v, pivots, basis, p) for v in brackets):
            continue
        coords = list(product(range(p), repeat=len(basis)))
        elements = [
            exponentiate(p, tuple(sum(a*b for a, b in zip(vector, col)) % p
                                  for col in zip(*basis)))
            if basis else (0, 0, 0, 0)
            for vector in coords
        ]
        dual = [
            slope for slope in coords
            if all(sum(slope[i]*v[j] for i, j in enumerate(pivots)) % p == 0
                   for v in brackets)
        ]
        phases = ([sum(a*b for a, b in zip(v, slope)) % p for v in coords] for slope in dual)
        yield elements, phases


def reduce_cyclotomic(p, bins):
    power = len(bins)//p
    reduced = [value-bins[-power+i % power] for i, value in enumerate(bins[:-power])]
    assert all(v == 0 for v in reduced[1:]), bins
    return reduced[0]


def run(p):
    universe = list(product(range(p), repeat=4))
    traces = recover_traces(p, universe)
    names = list(traces)
    radicals = [set(u for u in universe if u[i] == 0) for i in range(2)] + [set(universe)]
    modulus = 9 if p == 3 else p
    groups = group_three(with_characters=True)[1] if p == 3 else lie_subgroups(p)
    ordinary = {}
    for radical in radicals:
        ordinary[frozenset(radical)] = []
        for values in traces.values():
            dim, remainder = divmod(sum(values[label(p, u)] for u in radical), len(radical))
            assert remainder == 0 and dim >= 0
            ordinary[frozenset(radical)].append(dim)
    exceptions = []
    radical_exceptions = 0
    pairs = 0
    subgroups = 0
    digest = []
    for elements, characters in groups:
        subgroups += 1
        kinds = [label(p, u) for u in elements]
        element_indices = {u: i for i, u in enumerate(elements)}
        contained = [r for r in ordinary if r <= set(elements)]
        records = []
        for phases in characters:
            pairs += 1
            counts = [[0]*5 for _ in range(modulus)]
            for phase, kind in zip(phases, kinds):
                counts[-phase % modulus][kind] += 1
            trivial_on = [r for r in contained if all(phases[element_indices[u]] == 0 for u in r)]
            dims = []
            for i, (name, values) in enumerate(traces.items()):
                bins = [sum(a*b for a, b in zip(row, values)) for row in counts]
                dim, remainder = divmod(reduce_cyclotomic(p, bins), len(elements))
                assert remainder == 0 and dim >= 0, (name, p, elements, phases, bins)
                dims.append(dim)
                if not dim:
                    if any(ordinary[r][i] == 0 for r in trivial_on):
                        radical_exceptions += 1
                    else:
                        exceptions.append({"profile": name, "subgroup_index": subgroups-1,
                                           "character_index": len(records), "order": len(elements)})
            records.append([phases, dims])
        digest.append({"elements": elements, "characters": records})
    assert len({frozenset(item["elements"]) for item in digest}) == subgroups
    return {"prime": p, "traces": traces, "profiles": names, "subgroup_count": subgroups,
            "subgroup_character_pairs": pairs, "checks": pairs*len(names),
            "explained_zeros": radical_exceptions, "other_zeros": exceptions, "subgroups": digest}


if __name__ == "__main__":
    output = Path(sys.argv[1])
    for prime in (3, 5, 7):
        result = run(prime)
        (output / f"gsp4-{prime}.json").write_text(json.dumps(result, separators=(",", ":")) + "\n")
        print(json.dumps({key: value for key, value in result.items() if key != "subgroups"}))
