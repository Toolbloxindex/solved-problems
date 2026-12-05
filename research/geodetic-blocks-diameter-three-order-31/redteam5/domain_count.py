"""Count order-31 height-three trees by root degree via a formal derivative."""

from collections import Counter
import gzip
from pathlib import Path
import tarfile


def multiset_counts(total, cap, types):
    # The coefficient of x^n y^k in y*dF/dy is k*F[n,k].
    # On the product side y*dF/dy = F * sum_s types[s] sum_j (x^s y)^j.
    count = [[0] * (total + 1) for _ in range(cap + 1)]
    count[0][0] = 1
    for degree in range(1, cap + 1):
        for size in range(degree, total + 1):
            numerator = sum(types[branch] * count[degree - copies][size - copies * branch]
                            for copies in range(1, degree + 1)
                            for branch in range(1, size // copies + 1))
            count[degree][size], remainder = divmod(numerator, degree)
            assert remainder == 0
    return count


def histogram(n):
    partitions = [1] + [0] * (n - 2)
    for part in range(1, n - 1):
        for size in range(part, len(partitions)):
            partitions[size] += partitions[size - part]
    cap = (n - 2) // 2
    broad = multiset_counts(n - 1, cap, [0] + partitions)
    shallow = multiset_counts(n - 1, cap, [0] + [1] * (n - 1))
    return {degree: broad[degree][n - 1] - shallow[degree][n - 1]
            for degree in range(3, cap + 1)}


def archive_histogram(path):
    counts = Counter()
    with gzip.open(path, 'rb') as raw, tarfile.open(fileobj=raw, mode='r|') as archive:
        for member in archive:
            if not member.name.endswith('.tsv'):
                continue
            with archive.extractfile(member) as shard:
                for row in shard:
                    if row.startswith(b'tree\t'):
                        counts[row.split(b'\t', 3)[2].count(b'1')] += 1
    return counts


if __name__ == '__main__':
    expected = histogram(31)
    print(f'Formal-derivative coefficients: {expected} total={sum(expected.values())}', flush=True)
    for method in ('primary', 'independent'):
        counts = archive_histogram(Path('stage5') / f'{method}31.tar.gz')
        assert counts == expected, (method, counts)
        print(f'{method}: degree histogram matched all {sum(counts.values())} archived tree rows')
