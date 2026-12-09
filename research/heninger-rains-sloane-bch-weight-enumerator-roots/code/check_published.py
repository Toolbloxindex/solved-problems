"""Fill remaining length-128 checks from Desaki's published distributions."""
import json
from math import comb
from pathlib import Path
import sys

def macwilliams(histogram):
    """Use the three-term recurrence independently of the replay's binomials."""
    n = len(histogram) - 1
    scale = sum(histogram)
    out = [scale] + [0] * n
    for w, frequency in enumerate(histogram):
        if not frequency:
            continue
        prev, cur = 0, 1
        for j in range(n):
            num = (n - 2*w)*cur - (n - j + 1)*prev
            new, remainder = divmod(num, j + 1)
            if remainder:
                raise ValueError("invalid Krawtchouk recurrence")
            prev, cur = cur, new
            out[j + 1] += frequency*cur
    if any(x < 0 or x % scale for x in out):
        raise ValueError("invalid MacWilliams coefficients")
    return [x // scale for x in out]


def main():
    published = {}
    seen = set()
    for line in Path(sys.argv[2]).read_text().splitlines():
        if line.startswith("#"):
            continue
        dimension, weight, count = map(int, line.split())
        if not (0 < weight <= 64 and weight % 2 == 0 and count > 0):
            raise ValueError(f"invalid source row: {line}")
        if (dimension, weight) in seen:
            raise ValueError(f"repeated source row: {line}")
        seen.add((dimension, weight))
        histogram = published.setdefault(dimension, [1] + [0]*127 + [1])
        histogram[weight] = histogram[128-weight] = count
    for dimension, histogram in published.items():
        if sum(histogram) != 1 << dimension:
            raise ValueError(f"transcription cardinality mismatch at dimension {dimension}")
    # Tables 4.2–4.3 explicitly identify these dual weight distributions.
    for d in (29, 36, 43):
        published[128-d] = macwilliams(published[d])
    if published[64] != macwilliams(published[64]):
        raise ValueError("the transcribed dimension-64 distribution is not formally self-dual")
    checks = 0
    compared = []
    filled = []
    for line in Path(sys.argv[1]).read_text().splitlines():
        row = json.loads(line)
        if row["m"] != 7:
            continue
        d = row["primal_dimension"]
        external = published.get(d)
        if external is not None and "weights" in row:
            if external != row["weights"]:
                raise ValueError(f"local and source enumerators disagree at t={row['t']}")
            compared.append(row["t"])
        if "weights" not in row:
            filled.append(row["t"])
        histogram = row.get("weights", external)
        if histogram is None:
            raise ValueError(f"missing enumerator at t={row['t']}")
        d_prime = row["d_prime"]
        exponent = 128 // d_prime
        if sum(histogram) != 1 << d or any(histogram[1:2*row["t"]]):
            raise ValueError(f"invalid enumerator at t={row['t']}")
        for w, count in enumerate(histogram):
            baseline = 0 if w % d_prime else comb(exponent, w // d_prime)
            if (count - baseline) % (2 * exponent):
                raise ValueError(f"congruence failed at t={row['t']}, weight={w}")
        checks += 1
    if checks != 64:
        raise ValueError("incomplete length-128 domain")
    print(f"Length 128: {checks} exact congruence checks")
    print("Independently enumerated and matched to Desaki at t =", compared)
    print("Published-data-only checks at t =", filled)


if __name__ == "__main__":
    main()
