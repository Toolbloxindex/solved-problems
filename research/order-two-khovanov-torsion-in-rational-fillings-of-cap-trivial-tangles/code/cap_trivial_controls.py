"""Replay the figure-eight quotient fillings from the published Morse input."""
import argparse
import json
from collections import Counter

from diagrams import Drawing
from kh import cube, homology, jones_determinant, rank_mod_two, totals


# Kotelskiy–Watson–Zibrowius, Thin links and Conway spheres, Table 1 data.
# https://cbz20.raspberryip.com/code/khtpp/examples/ThinLinksAndConwaySpheres/T_4_1.html
FIGURE_EIGHT = 'r1.y0.y2.l4.y3.y3.y2.y2.y2.u1.y1.y1.u0'


def close_figure_eight(twists):
    drawing = Drawing()
    drawing.count = 2
    top = [0, 1]
    tips = top.copy()
    drawing.basepoint = top[0]
    for item in FIGURE_EIGHT.split('.'):
        kind, i = item[0], int(item[1:])
        if kind in 'lr':
            a = drawing.count
            drawing.count += 2
            drawing.join(a, a + 1)
            tips[i:i] = [a, a + 1]
        elif kind == 'u':
            drawing.join(*tips[i:i + 2])
            del tips[i:i + 2]
        else:
            a, b, c, d = drawing.ports()  # NW, NE, SE, SW
            drawing.join(tips[i], a)
            drawing.join(tips[i + 1], b)
            drawing.crossings.append((b, a, d, c) if kind == 'x' else (a, d, c, b))
            tips[i:i + 2] = [d, c]
    assert len(tips) == 2
    if twists is None:
        for a, b in zip(top, tips, strict=True):
            drawing.join(a, b)
    else:
        outside = drawing.horizontal(twists)
        gluing = [top[1], top[0], tips[0], tips[1]]
        for a, b in zip(outside, gluing, strict=True):
            drawing.join(a, b)
    return drawing.finish()


def control(twists, exact=True):
    diagram, components, _ = close_figure_eight(twists)
    reduced, count = homology(diagram, reduced=True, check=True)
    profiles = Counter()
    for i, j, _, _, mod_two in reduced:
        if mod_two:
            profiles[j - 2 * i] += mod_two
    chain, matrices = cube(diagram, reduced=True)
    ranks = {degree: rank_mod_two(matrix) for degree, matrix in matrices.items()}
    binary = [(i, j, dimension - ranks.get((i - 1, j), 0) - ranks.get((i, j), 0))
              for (i, j), dimension in sorted(chain.items())]
    binary = [row for row in binary if row[2]]
    assert binary == [(i, j, value) for i, j, _, _, value in reduced if value]
    unreduced = homology(diagram, check=True)[0] if exact else None
    if unreduced is not None:
        un = totals(unreduced)
        assert un['mod2'] == 2 * totals(reduced)['mod2']
        assert un['mod2'] - un['rational'] == 2 * un['two_primary_factors']
    return {
        'horizontal_half_twists': twists,
        'components': components,
        'pd': diagram.pd,
        'crossing_signs': diagram.signs,
        'circles_without_crossings': diagram.circles,
        'reduced_generators': count,
        'determinant': jones_determinant(reduced),
        'reduced': totals(reduced),
        'reduced_mod2_twice_delta_profile': sorted(profiles.items()),
        'reduced_mod2_groups': binary,
        'unreduced': unreduced,
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('twists', help='signed number of extra twists or infinity')
    parser.add_argument('--reduced-only', action='store_true')
    args = parser.parse_args()
    twists = None if args.twists == 'infinity' else int(args.twists)
    print(json.dumps(control(twists, not args.reduced_only), indent=2))
