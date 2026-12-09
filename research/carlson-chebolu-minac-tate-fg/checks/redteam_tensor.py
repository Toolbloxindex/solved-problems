"""Independent F2 cup-product check using a tensor resolution of C2 x C2."""


def rank(vectors):
    pivots = {}
    for vector in vectors:
        while vector:
            i = vector.bit_length() - 1
            if i not in pivots:
                pivots[i] = vector
                break
            vector ^= pivots[i]
    return len(pivots)


def nullspace(columns):
    pivots = {}
    for i, vector in enumerate(columns):
        relation = 1 << i
        while vector:
            j = vector.bit_length() - 1
            if j not in pivots:
                pivots[j] = vector, relation
                break
            pivot, source = pivots[j]
            vector ^= pivot
            relation ^= source
        if not vector:
            yield relation


def apply(columns, vector):
    output = 0
    while vector:
        bit = vector & -vector
        output ^= columns[bit.bit_length() - 1]
        vector ^= bit
    return output


def transpose(columns):
    return tuple(sum(((v >> i) & 1) << j for j, v in enumerate(columns))
                 for i in range(len(columns)))


def differential(actions, degree):
    """Use summands e_(a,degree-a) in increasing a."""
    x, y = actions
    dim = len(x)
    return [((x[i] << dim) ^ y[i]) << (a * dim)
            for a in range(degree + 1) for i in range(dim)]


def cochains(actions, degree):
    delta = differential(actions, degree)
    boundaries = differential(actions, degree - 1)
    assert all(apply(delta, boundary) == 0 for boundary in boundaries)
    cycles = list(nullspace(delta))
    return cycles, len(cycles) - rank(boundaries)


def cup(left, right, d, n, dual):
    # Each cyclic diagonal is e_i -> sum e_a tensor g^a e_(i-a).
    # Thus degree-(a,d-a) in the left input twists the dual by g^a h^(d-a).
    x, y = dual
    dim = len(x)
    mask = (1 << dim) - 1
    output = 0
    for a in range(d + 1):
        l_value = (left >> (a * dim)) & mask
        for b in range(n + 1):
            r_value = (right >> (b * dim)) & mask
            if a % 2:
                r_value ^= apply(x, r_value)
            if (d-a) % 2:
                r_value ^= apply(y, r_value)
            output ^= ((l_value & r_value).bit_count() % 2) << (a+b)
    # The scalar differential is zero, so these are already cohomology coordinates.
    return output


def check(name, module, dual, expected):
    for d in range(1, 5):
        left, left_dimension = cochains(module, d)
        rows = []
        for n in range(1, 7):
            right, right_dimension = cochains(dual, n)
            width = d+n+1
            joint = [sum(cup(l, r, d, n, dual) << (width*i)
                         for i, l in enumerate(left)) for r in right]
            joint_rank = rank(joint)
            assert (left_dimension, right_dimension, joint_rank) == expected(d, n)
            rows.append((right_dimension, joint_rank))
        print(f"{name} d={d} left={left_dimension}: {rows}")


def main():
    # In F2[x,y]/(x^2,y^2), ker[x y] has basis
    # (x,0), (xy,0), (y,x), (0,y), (0,xy).
    syzygy = ((0, 0, 2, 16, 0), (2, 0, 16, 0, 0))
    cosyzygy = tuple(map(transpose, syzygy))
    check("Omega^-2 F2", cosyzygy, syzygy,
          lambda d, n: (d + 3, max(1, n - 1), 0 if n == 1 else n - 1))

    # On a two-coset module g acts trivially and h interchanges the cosets.
    # Use the cosets themselves as basis, so evaluation identifies the dual.
    induced = ((0, 0), (3, 3))
    check("F2[G/<g>]", induced, induced, lambda d, n: (1, 1, 0))


if __name__ == "__main__":
    main()
