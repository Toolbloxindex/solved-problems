"""Exact word equalities and finite quotient witnesses for a group presentation."""

from fractions import Fraction
from itertools import product
from math import lcm


def inverse(word):
    return word[::-1].swapcase()


def free_reduce(word):
    stack = []
    for letter in word:
        if stack and stack[-1] == letter.swapcase():
            stack.pop()
        else:
            stack.append(letter)
    return "".join(stack)


def shortlex(word):
    return len(word), word


def validate_presentation(generators, relators):
    if (not generators or len(set(generators)) != len(generators)
            or any(len(g) != 1 or not "a" <= g <= "z" for g in generators)):
        raise ValueError("invalid generators")
    alphabet = set(generators) | {g.upper() for g in generators}
    if any(not set(word) <= alphabet for word in relators):
        raise ValueError("invalid relator")
    return alphabet


class Rewriter:
    """Bounded critical-pair completion. Failure to reduce is inconclusive."""

    def __init__(self, relators, extra=0, max_length=14):
        self.rules = {}
        self.by_initial = {}
        for relator in relators:
            for word in (relator, inverse(relator)):
                for offset in range(len(word)):
                    rotated = word[offset:] + word[:offset]
                    for cut in range(1, len(word) + 1):
                        self.add(rotated[:cut], inverse(rotated[cut:]))
        self.initial_rules = len(self.rules)
        if extra:
            self.complete(extra, max_length)

    def add(self, left, right):
        left, right = free_reduce(left), free_reduce(right)
        if left == right:
            return False
        if shortlex(left) < shortlex(right):
            left, right = right, left
        if left in self.rules and shortlex(self.rules[left]) <= shortlex(right):
            return False
        self.rules[left] = right
        self.by_initial.setdefault(left[0], set()).add(len(left))
        return True

    def reduce(self, word):
        word = free_reduce(word)
        while True:
            replacement = self.find(word)
            if replacement is None:
                return word
            start, end, right = replacement
            word = free_reduce(word[:start] + right + word[end:])

    def find(self, word):
        for start, letter in enumerate(word):
            for length in sorted(self.by_initial.get(letter, ()), reverse=True):
                end = start + length
                if end <= len(word):
                    right = self.rules.get(word[start:end])
                    if right is not None:
                        return start, end, right
        return None

    def complete(self, extra, max_length):
        # Every inference rewrites a common word in two ways. Bounds affect
        # only which inferences are attempted, and require no confluence.
        updates = 0
        for _ in range(4):
            words = sorted(self.rules, key=shortlex)
            previous = updates
            for first, second in product(words, repeat=2):
                for offset in range(len(first)):
                    shared = min(len(first) - offset, len(second))
                    if first[offset:offset+shared] != second[:shared]:
                        continue
                    common = first + second[shared:]
                    if len(common) > max_length:
                        continue
                    left = self.reduce(self.rules[first] + common[len(first):])
                    right = self.reduce(common[:offset] + self.rules[second]
                                        + common[offset+len(second):])
                    if left == right:
                        continue
                    for a, b in ((left, right), (inverse(left), inverse(right))):
                        updates += self.add(a, b)
                    if updates >= extra:
                        return
            if previous == updates:
                return


def exponent_sums(word, generators):
    return [word.count(g) - word.count(g.upper()) for g in generators]


def abelian_witness(relators, generators):
    """For a square nonsingular exponent matrix, compute H1 coordinates."""
    n = len(generators)
    if len(relators) != n:
        return None
    matrix = [[*map(Fraction, exponent_sums(r, generators)),
               *[Fraction(i == j) for j in range(n)]]
              for i, r in enumerate(relators)]
    for col in range(n):
        pivot = next((row for row in range(col, n) if matrix[row][col]), None)
        if pivot is None:
            return None
        matrix[col], matrix[pivot] = matrix[pivot], matrix[col]
        divisor = matrix[col][col]
        matrix[col] = [entry / divisor for entry in matrix[col]]
        for row in range(n):
            if row != col:
                factor = matrix[row][col]
                matrix[row] = [x - factor * y for x, y in zip(matrix[row], matrix[col])]
    modulus = lcm(*(x.denominator for row in matrix for x in row[n:]))
    images = [[int(x * modulus) % modulus for x in row[n:]] for row in matrix]
    return {"modulus": modulus, "images": images}


def checked_nonidentity(generators, relators, abelian, permutations):
    """Validate all finite maps and return a predicate detecting moved words."""
    if abelian is None:
        modulus, images = 1, [[0] for _ in generators]
    else:
        modulus, images = abelian["modulus"], abelian["images"]
    if (type(modulus) is not int or modulus < 1 or len(images) != len(generators)
            or any(len(row) != len(images[0]) for row in images)
            or any(type(x) is not int for row in images for x in row)):
        raise ValueError("invalid abelian witness")
    abelian_images = dict(zip(generators, images))
    abelian_images.update({g.upper(): [-x for x in row]
                           for g, row in zip(generators, images)})

    def abelian_moves(word):
        return any(sum(coord) % modulus for coord in
                   zip(*(abelian_images[letter] for letter in word)))

    maps = []
    for representation in permutations:
        if len(representation) != len(generators):
            raise ValueError("wrong number of permutation images")
        degree = len(representation[0])
        identity = list(range(degree))
        if degree < 1 or any(sorted(p) != identity for p in representation):
            raise ValueError("invalid permutation")
        action = dict(zip(generators, representation))
        action.update({g.upper(): sorted(identity, key=p.__getitem__)
                       for g, p in zip(generators, representation)})
        maps.append((action, identity))

    def perm_moves(word, action, identity):
        for point in identity:
            image = point
            for letter in word:
                image = action[letter][image]
            if image != point:
                return True
        return False

    for relator in relators:
        if abelian_moves(relator) or any(perm_moves(relator, *rep) for rep in maps):
            raise ValueError("finite map does not respect the relators")
    return lambda word: abelian_moves(word) or any(perm_moves(word, *rep) for rep in maps)
