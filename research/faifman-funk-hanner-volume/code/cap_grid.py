"""Enumerate a finite rational grid of 3D bodies conv(±12 e_i, ±v)."""
from fractions import Fraction as Q
import hashlib
from itertools import combinations_with_replacement
import json
from pathlib import Path
import sys
import time

from geometry import cones, cross, pairing_moments, polar_vertices, symmetric


def main():
    scale, maximum = 12, 16
    base = [tuple(scale*x for x in point) for point in cross(3)]
    digest = hashlib.sha256()
    tested, positive, zero, negative = 0, 0, 0, 0
    minimum = None
    start = time.process_time()
    with Path(sys.argv[1]).open("w") as out:
        print("a,b,c,volume_product,normalized_second_excess", file=out)
        for v in combinations_with_replacement(range(maximum+1), 3):
            if sum(v) <= scale:
                continue
            points = symmetric(base + [v])
            polar = polar_vertices(points)
            vertices = polar_vertices(polar)
            if len(vertices) != 8:
                continue
            m0, m2 = pairing_moments(cones(vertices, polar), cones(polar, vertices), 2)
            excess = m2/m0-Q(1, 10)
            tested += 1
            positive += excess > 0
            zero += excess == 0
            negative += excess < 0
            candidate = (excess, v)
            minimum = candidate if minimum is None else min(minimum, candidate)
            line = ",".join(map(str, (*v, m0, excess))) + "\n"
            digest.update(line.encode())
            out.write(line)
    print(json.dumps(dict(scale=scale, max_coordinate=maximum, count=tested, positive=positive,
                          zero=zero, negative=negative, minimum=str(minimum[0]),
                          minimizer=minimum[1], rows_sha256=digest.hexdigest(),
                          cpu_seconds=time.process_time()-start), indent=2))


if __name__ == "__main__":
    main()
