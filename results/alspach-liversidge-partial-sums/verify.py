"""Verify the size-ten sequencing certificate with Python's standard library."""

from array import array
from base64 import b64decode
import gzip
from io import BufferedReader, RawIOBase
from itertools import accumulate, combinations
import json
from pathlib import Path
import sys


LABELS = tuple(range(10))
FULL = (1 << len(LABELS)) - 1
PARTS = tuple(f'certificate-{i:02d}.txt' for i in range(12))
BITS = tuple(1 << mask for mask in range(FULL + 1))


class InvalidCertificate(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise InvalidCertificate(message)


class CertificateBytes(RawIOBase):
    """Read the single gzip stream carried by the flat text parts."""

    def __init__(self, folder):
        super().__init__()
        self.parts = iter(folder / name for name in PARTS)
        self.remaining = memoryview(b'')

    def readable(self):
        return True

    def readinto(self, buffer):
        if not self.remaining:
            path = next(self.parts, None)
            if path is None:
                return 0
            text = path.read_bytes().replace(b'\n', b'')
            decoded = b64decode(text, altchars=b'-_', validate=True)
            require(decoded, f'empty certificate part {path.name}')
            self.remaining = memoryview(decoded)
        length = min(len(self.remaining), len(buffer))
        buffer[:length] = self.remaining[:length]
        self.remaining = self.remaining[length:]
        return length


def interval_masks(order):
    prefixes = tuple(accumulate((0, *(1 << label for label in order)), int.__or__))
    return {left ^ right for left, right in combinations(prefixes, 2)}


def read_records(source):
    require(source.readline() == b'[10,[\n', 'expected a size-ten certificate')
    for line in source:
        if line.endswith(b',\n'):
            yield json.loads(line[:-2])
        elif line.endswith(b']]\n'):
            yield json.loads(line[:-3])
            require(not source.read(1), 'data after the end of the certificate')
            return
        else:
            raise InvalidCertificate('malformed record stream')
    raise InvalidCertificate('unterminated certificate')


def verify(records):
    known = interval_masks(LABELS[:-1]) | {1 << LABELS[-1], FULL}
    targets = [tuple((mask >> i) & 1 for i in LABELS) for mask in sorted(known)]
    targets.extend(tuple((i == a) - (i == b) for i in LABELS)
                   for a, b in combinations(LABELS, 2))

    # Store each set of premise masks as a slice of a compact shared array.
    pool = array('H')
    ends = array('I', [0])
    identities = orders = branches = 0
    for index, record in enumerate(records):
        require(type(record) is list and len(record) == 3, f'record {index}: expected three fields')
        kind, data, details = record
        require(type(kind) is int and type(details) is list, f'record {index}: invalid fields')
        used = 0
        if kind == 0:
            require(type(data) is int and 0 <= data < len(targets), f'record {index}: invalid target')
            row = [0] * len(LABELS)
            for term in details:
                require(type(term) is list and len(term) == 2, f'record {index}: invalid term')
                mask, coefficient = term
                require(type(mask) is int and 0 < mask <= FULL and not used & BITS[mask],
                        f'record {index}: invalid premise mask')
                require(type(coefficient) is int and coefficient, f'record {index}: invalid coefficient')
                used |= BITS[mask]
                bits = mask
                while bits:
                    low = bits & -bits
                    row[low.bit_length() - 1] += coefficient
                    bits ^= low
            require(tuple(row) == targets[data], f'record {index}: false integer identity')
            identities += 1
        elif kind == 1:
            require(type(data) is list and all(type(label) is int for label in data)
                    and tuple(sorted(data)) == LABELS, f'record {index}: expected a permutation')
            cases = sorted(interval_masks(data) - known)
            require(len(details) == len(cases), f'record {index}: missing or extra interval case')
            for mask, child in zip(cases, details):
                require(type(child) is int and 0 <= child < index, f'record {index}: invalid child')
                for offset in range(ends[child], ends[child + 1]):
                    premise = pool[offset]
                    if premise != mask:
                        used |= BITS[premise]
            orders += 1
            branches += len(cases)
        else:
            raise InvalidCertificate(f'record {index}: unknown rule')
        while used:
            low = used & -used
            pool.append(low.bit_length() - 1)
            used ^= low
        ends.append(len(pool))

    require(len(ends) > 1 and ends[-1] == ends[-2], 'expected a final record with no premises')
    return len(ends) - 1, identities, orders, branches


def main():
    try:
        folder = Path(__file__).resolve().parent
        with BufferedReader(CertificateBytes(folder)) as encoded:
            with gzip.GzipFile(fileobj=encoded) as source:
                records, identities, orders, branches = verify(read_records(source))
    except (OSError, ValueError, EOFError, OverflowError) as error:
        print(f'FAIL: {error}', file=sys.stderr)
        return 1
    print(f'Size ten: {records} records, {identities} integer identities, '
          f'{orders} orders, {branches} interval cases, empty final premises.')
    print('PASS')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
