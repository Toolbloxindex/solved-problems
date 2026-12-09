"""Sparse KLR action for bihooks via shuffles of the arm and leg chains."""

from collections import Counter
from functools import lru_cache


def swap(word, i):
    return word[:i] + (word[i + 1], word[i]) + word[i + 2:]


def expression(permutation):
    """Reduced word by inserting the largest label, numerically zero-based."""
    word = []
    remaining = list(permutation)
    while remaining:
        largest = len(remaining) - 1
        position = remaining.index(largest)
        word.extend(range(position, largest))
        remaining.pop(position)
    return tuple(word)


def matching_paths(shape, residues, weight):
    """Return a count and a path generator for one fixed weight."""
    offsets = (0, shape[0], sum(shape[:2]), sum(shape[:3]))

    def successors(counts):
        target = weight[sum(counts)]
        for color, used in enumerate(counts):
            if used == shape[color] or (color % 2 and not counts[color - 1]):
                continue
            label = offsets[color] + used
            if residues[label] == target:
                yield counts[:color] + (used + 1,) + counts[color + 1:], label

    @lru_cache(None)
    def count(counts):
        if counts == shape:
            return 1
        return sum(count(other) for other, _ in successors(counts))

    def paths(counts, path):
        if counts == shape:
            yield path
            return
        for other, label in successors(counts):
            if count(other):
                yield from paths(other, path + (label,))

    root = (0, 0, 0, 0)
    return count(root), paths(root, ())


def insert_reduced(word, start, n, move):
    """Normalize one simple reflection prepended to an already normal suffix."""
    i = word[start]
    p = n - 1
    for s in reversed(word[start + 1:]):
        if p == s:
            p += 1
        elif p == s + 1:
            p -= 1
    if i == p - 1:
        return
    if i < p - 1:
        for offset in range(n - 1 - p):
            move(start + offset, 2)
    elif i > p:
        for offset in range(i - p - 1):
            move(start + offset, 2)
        move(start + i - p - 1, 3)
        for offset in range(i - p + 1, n - 1 - p):
            move(start + offset, 2)
    else:
        raise ValueError("Coxeter word is not reduced")
    insert_reduced(word, start + n - 1 - p, n - 1, move)


def add(result, vector, scalar=1):
    for key, coefficient in vector.items():
        result[key] += scalar * coefficient
        if not result[key]:
            del result[key]


class Bihook:
    def __init__(self, e, shape, charge=(0, 0)):
        if e < 3 or len(shape) != 4 or min(shape[0], shape[2]) < 1 or min(shape) < 0:
            raise ValueError("expected e >= 3 and two nonempty hooks (a,b,c,d)")
        a, b, c, d = shape
        self.e, self.shape, self.charge = e, shape, charge
        self.offset = (0, a, a + b, a + b + c)
        self.n = sum(shape)
        self.seed = tuple(range(self.n))
        self.colors = tuple(color for color, length in enumerate(shape) for _ in range(length))
        self.residues = tuple((charge[color // 2] + (-1) ** color * (j + color % 2)) % e
                              for color, length in enumerate(shape) for j in range(length))
        self.internal = tuple(i for i in range(self.n - 1) if self.colors[i] == self.colors[i + 1])
        self.garnir = tuple(tuple(range(self.offset[k], self.offset[k + 1]))
                            for k in (0, 2) if shape[k + 1])
        # Per module caches. Later runs must not retain prior modules or their action tables.
        self.cross = lru_cache(None)(self._cross)
        self.dot = lru_cache(None)(self._dot)

    def arrow(self, x, y):
        if (y - x) % self.e == 1:
            return 1
        if (x - y) % self.e == 1:
            return -1
        return 0

    def weight(self, tableau):
        return tuple(self.residues[label] for label in tableau)

    def degree(self, tableau):
        """Degree relative to the cyclic vector, the sum of crossing degrees."""
        return sum(-2 if self.residues[x] == self.residues[y] else
                   abs(self.arrow(self.residues[x], self.residues[y]))
                   for i, x in enumerate(tableau) for y in tableau[i + 1:] if x > y)

    def tableaux(self, weight=None):
        """Enumerate standard shuffle paths, with an optional fixed residue word."""
        def visit(counts, path):
            if len(path) == self.n:
                yield path
                return
            for color, size in enumerate(self.shape):
                used = counts[color]
                if used == size or (color % 2 and not counts[color - 1]):
                    continue
                label = self.offset[color] + used
                if weight is None or weight[len(path)] == self.residues[label]:
                    counts[color] += 1
                    yield from visit(counts, path + (label,))
                    counts[color] -= 1

        yield from visit([0, 0, 0, 0], ())

    def forbidden_word(self, tableau):
        """A reduced word ending in a hook Garnir word, for a nonstandard shuffle."""
        positions = [0] * self.n
        for i, label in enumerate(tableau):
            positions[label] = i
        for color in (0, 2):
            corner, first_leg = self.offset[color:color + 2]
            if self.shape[color + 1] and positions[first_leg] < positions[corner]:
                relabel = list(self.seed)
                relabel[corner:first_leg] = range(corner + 1, first_leg + 1)
                relabel[first_leg] = corner
                return expression(tuple(relabel[x] for x in tableau)) + tuple(range(corner, first_leg))
        return None

    def _dot(self, i, tableau):
        word = expression(tableau)
        if not word:
            return {}
        j = word[0]
        inner = swap(tableau, j)
        before = self.dot(2 * j + 1 - i if i in (j, j + 1) else i, inner)
        result = self.apply_cross(j, before)
        if i in (j, j + 1) and self.residues[inner[j]] == self.residues[inner[j + 1]]:
            add(result, {inner: 1}, 1 if i == j + 1 else -1)
        return dict(result)

    def apply_cross(self, i, vector):
        result = Counter()
        for tableau, coefficient in vector.items():
            add(result, self.cross(i, tableau), coefficient)
        return result

    def apply_word(self, word, vector):
        for i in reversed(word):
            vector = self.apply_cross(i, vector)
            if not vector:
                break
        return vector

    def corrections(self, original, canonical_suffix=False):
        """Value of a reduced word minus the value of its Coxeter normal word."""
        word = list(original)
        result = Counter()

        def move(start, length):
            i, j = word[start:start + 2]
            if length == 2:
                assert abs(i - j) > 1
                word[start:start + 2] = j, i
                return
            assert abs(i - j) == 1 and word[start + 2] == i
            suffix = word[start + 3:]
            labels = self.seed
            for r in reversed(suffix):
                labels = swap(labels, r)
            a = min(i, j)
            x, y, z = (self.residues[label] for label in labels[a:a + 3])
            if x == z:
                coefficient = self.arrow(x, y) * (1 if i < j else -1)
                if coefficient:
                    shorter = word[:start] + suffix
                    add(result, self.apply_word(shorter, {self.seed: 1}), coefficient)
            word[start:start + 3] = j, i, j

        starts = (0,) if canonical_suffix else range(len(word) - 1, -1, -1)
        for start in starts:
            insert_reduced(word, start, self.n, move)
        return result, tuple(word)

    def difference(self, left, right, left_canonical=False, right_canonical=False,
                   left_suffix=False, right_suffix=False):
        if left == right:
            return Counter()
        lhs, normal = (Counter(), left) if left_canonical else self.corrections(left, left_suffix)
        rhs, other_normal = (Counter(), right) if right_canonical else self.corrections(right, right_suffix)
        if normal != other_normal:
            raise ValueError(f"different Coxeter normal words: {normal}, {other_normal}")
        add(lhs, rhs, -1)
        return lhs

    def _cross(self, i, tableau):
        left, right = tableau[i:i + 2]
        word = expression(tableau)
        swapped = swap(tableau, i)
        if left < right:
            if self.colors[left] == self.colors[right]:
                assert right == left + 1
                return dict(self.difference((i,) + word, word + (left,), left_suffix=True))
            forbidden = self.forbidden_word(swapped)
            if forbidden is not None:
                return dict(self.difference((i,) + word, forbidden, left_suffix=True))
            result = self.difference((i,) + word, expression(swapped),
                                     left_suffix=True, right_canonical=True)
            add(result, {swapped: 1})
            return dict(result)

        result = self.apply_cross(i, self.difference(word, (i,) + expression(swapped),
                                                     left_canonical=True, right_suffix=True))
        x, y = self.residues[right], self.residues[left]
        if x != y:
            direction = self.arrow(x, y)
            if direction:
                add(result, self.dot(i + 1, swapped), direction)
                add(result, self.dot(i, swapped), -direction)
            else:
                add(result, {swapped: 1})
        return dict(result)
