"""Generate the local matching obstruction CNFs and optionally find refutations."""
import argparse
from itertools import combinations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from verify import matchings

VERTICES = tuple(range(8))
VARIABLES = {frozenset(pair): i for i, pair in enumerate(combinations(VERTICES, 2), 1)}


def degree_bound(bound):
    return [tuple(-v for v in group) for u in VERTICES
            for group in combinations([v for e, v in VARIABLES.items() if u in e], bound + 1)]


def every_matching_blocked():
    return [tuple(sorted(VARIABLES[e] for e in m)) for m in matchings(list(VERTICES))]


def all_links_blocked(links):
    out = []
    for a, b in links:
        u, v = 2*a, 2*a + 1
        s, t = 2*b, 2*b + 1
        for edges in (((u, s), (v, t)), ((u, t), (v, s))):
            out.append(tuple(VARIABLES[frozenset(e)] for e in edges))
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('directory', type=Path)
    p.add_argument('--generate', action='store_true')
    args = p.parse_args()
    if args.generate:
        sys.path.insert(0, str(ROOT.parent / 'stage-2/work/deps'))
        from pysat.solvers import Cadical195
    formulas = {
        'one-live-row': degree_bound(3) + every_matching_blocked(),
        'two-live-rows-star': degree_bound(2) + all_links_blocked(((0, 1), (0, 2), (0, 3))),
        'two-live-rows-triangle': degree_bound(2) + all_links_blocked(((0, 1), (0, 2), (1, 2))),
    }
    args.directory.mkdir(exist_ok=True)
    for name, clauses in formulas.items():
        formula = args.directory / f'{name}.cnf'
        dimacs = f'p cnf {len(VARIABLES)} {len(clauses)}\n'
        dimacs += ''.join(' '.join(map(str, clause)) + ' 0\n' for clause in clauses)
        if args.generate:
            with Cadical195(bootstrap_with=clauses, with_proof=True) as sat:
                assert sat.solve() is False
                (args.directory / f'{name}.rup').write_text('\n'.join(sat.get_proof() or []) + '\n')
            formula.write_text(dimacs)
        else:
            assert formula.read_text() == dimacs
        print(f'{name}: {len(VARIABLES)} variables, {len(clauses)} clauses')


if __name__ == '__main__':
    main()
