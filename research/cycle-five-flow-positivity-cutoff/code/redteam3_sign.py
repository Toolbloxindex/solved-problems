"""Check the full integer signs of the independently generated incidence stream."""

from array import array
import gzip
from pathlib import Path
import sys


def check(certificate_path, incidences_path):
    with gzip.open(certificate_path, "rt", encoding="ascii") as certificate:
        weights = [int(line.split()[1], 16) for line in certificate]
    if len(weights) != 6226 or not all(0 < abs(w).bit_length() <= 13760 for w in weights):
        raise ValueError("unexpected certificate size or weight range")

    counts = [0, 0, 0]
    minimum = None
    minimum_bound = None
    floors = [weight >> 13718 for weight in weights]
    with Path(incidences_path).open("rb") as stream:
        for header in stream:
            kind, length = map(int, header.split())
            indices = array("H")
            indices.fromfile(stream, length)
            if sys.byteorder == "big":
                indices.byteswap()
            exact = sum(weights[index] for index in indices)
            if kind == 0:
                if exact:
                    raise ValueError(f"nonzero good row at index {sum(counts)}")
            elif exact <= 0:
                raise ValueError(f"nonpositive bad row at index {sum(counts)}")
            else:
                floor_bound = sum(floors[index] for index in indices)
                if minimum is None or exact < minimum:
                    minimum = exact
                if minimum_bound is None or floor_bound < minimum_bound:
                    minimum_bound = floor_bound
            counts[kind] += 1
    if counts != [5697, 7455, 22370] or minimum_bound != 309004697674:
        raise ValueError(f"unexpected counts or floor minimum: {counts}, {minimum_bound}")
    print(f"C12 full integer sums: counts {counts}, floor minimum {minimum_bound}")
    print(f"Exact minimum bad sum has {minimum.bit_length()} bits; top 64 bits "
          f"{minimum >> (minimum.bit_length() - 64):016x}")


if __name__ == "__main__":
    check(*sys.argv[1:])
