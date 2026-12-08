"""Independent finite checks for the mixed-exponent lemma and class-four control."""

from collections import Counter
from itertools import combinations, product
from math import gcd
from random import Random


class Pairings:
    def __init__(self, orders):
        self.orders = orders
        self.modulus = max(orders)
        self.pairs = tuple(combinations(range(len(orders)), 2))
        self.steps = tuple(
            self.modulus // gcd(orders[i], orders[j]) for i, j in self.pairs
        )

    def forms(self):
        return product(*(range(0, self.modulus, step) for step in self.steps))

    def image_order(self, form):
        # A pairing character is identified by its values on the cyclic generators.
        matrix = [[0] * len(self.orders) for _ in self.orders]
        for (i, j), entry in zip(self.pairs, form):
            matrix[i][j], matrix[j][i] = entry, -entry
        image = {(0,) * len(self.orders)}
        for order, row in zip(self.orders, matrix):
            image = {
                tuple((entry + k * basis) % self.modulus
                      for entry, basis in zip(value, row))
                for k in range(order)
                for value in image
            }
        return len(image)

    def at(self, base, direction, t):
        return tuple((d + t * b) % self.modulus for d, b in zip(base, direction))


def exponent_of_square_index(index, p):
    exponent = 0
    while index > 1:
        assert index % (p * p) == 0, (index, p)
        index //= p * p
        exponent += 1
    return exponent


def exhaustive(p, orders):
    pairings = Pairings(orders)
    sizes = {form: pairings.image_order(form) for form in pairings.forms()}
    checked = Counter()
    sharp = Counter()
    for b, size in sizes.items():
        e = exponent_of_square_index(size, p)
        if e >= p:
            continue
        for d in sizes:
            lost = sum(sizes[pairings.at(d, b, t)] < size for t in range(p))
            assert lost <= e, (orders, b, d, size, lost)
            checked[e] += 1
            sharp[e] += lost == e
    print(f"exhaustive {orders}: pencils_by_e={dict(sorted(checked.items()))}, "
          f"e_losses={dict(sorted(sharp.items()))}")


def mixed_prime_five():
    p = 5
    pairings = Pairings((25, 25, 5, 5))
    # Two nondegenerate blocks: their orders are 25 and 5, so e=3 but r=2.
    b = (1, 0, 0, 0, 0, 5)
    size = pairings.image_order(b)
    assert size == p ** 6
    d = (0, 0, 0, 0, 0, 20)
    sizes = [pairings.image_order(pairings.at(d, b, t)) for t in range(p)]
    assert sizes == [25, 625, 15625, 15625, 15625], sizes

    random = Random(1877)
    loss_counts = Counter()
    for _ in range(72):
        d = tuple(step * random.randrange(pairings.modulus // step)
                  for step in pairings.steps)
        lost = sum(pairings.image_order(pairings.at(d, b, t)) < size for t in range(p))
        assert lost <= 2, (d, lost)
        loss_counts[lost] += 1
    print(f"mixed (25,25,5,5): target image orders={sizes}, "
          f"sample losses={dict(sorted(loss_counts.items()))}")


def jordan_dual_action(vector, power):
    # Right multiplication of a row vector by I+J**power on the first four
    # coordinates, and by a transvection on the last two for the first generator.
    moved = list(vector)
    for i in range(power, 4):
        moved[i] = (vector[i] + vector[i - power]) % 5
    if power == 1:
        moved[5] = (vector[5] + vector[4]) % 5
    return tuple(moved)


def class_four_control():
    # On the first block, replace exp(J) by I+J by multiplying it by
    # (I+J**2)**(-1/2) and (I+J**3)**(1/3) in characteristic 5.
    unseen = set(product(range(5), repeat=6))
    counts = Counter()
    while unseen:
        start = unseen.pop()
        orbit = {start}
        queue = [start]
        for vector in queue:
            for power in (1, 2, 3):
                moved = jordan_dual_action(vector, power)
                if moved not in orbit:
                    assert moved in unseen, moved
                    unseen.remove(moved)
                    orbit.add(moved)
                    queue.append(moved)
        counts[len(orbit)] += 1
        if len(orbit) == 125:
            assert all((vector[0], vector[4]) == (start[0], start[4]) for vector in orbit)
            counts["kill_first"] += start[0] == 0
            counts["kill_second"] += start[4] == 0
            counts["kill_both"] += start[0] == start[4] == 0
            counts["detect_both"] += start[0] != 0 and start[4] != 0
    assert (counts[125], counts["kill_first"], counts["kill_second"],
            counts["kill_both"], counts["detect_both"]) == (100, 0, 20, 0, 80), counts
    print(f"class-four dual orbit partition: {dict(counts)}")


if __name__ == "__main__":
    exhaustive(2, (4, 4, 2))
    exhaustive(3, (9, 9, 3))
    exhaustive(3, (9, 3, 3, 3))
    mixed_prime_five()
    class_four_control()
