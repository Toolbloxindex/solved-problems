"""Exact integer checks for PROOF.md. Requires only the Python standard library."""

from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb, factorial


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def times(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return tuple(out)


def delta(row):
    return tuple(b * b - a * c for a, b, c in zip(row, row[1:], row[2:]))


def reconstruct(rows):
    # rows[g] is the sum of Y over rank g proper flats.
    r = len(rows)
    w = [0] * (r + 1)
    for g, row in enumerate(rows):
        check(row == row[::-1] and len(row) == g + 1, "flat row")
        for j, x in enumerate(row):
            w[r - g + j] += (-1) ** (r - g - 1) * x
    qpoly = tuple(w[r - j] - w[j] for j in range((r + 1) // 2))
    ypoly = tuple(w[max(r - j, j)] for j in range(r + 1))
    return qpoly, ypoly


@lru_cache(None)
def gaussian(q, a, i):
    if i < 0 or i > a:
        return 0
    if i == 0:
        return 1
    return gaussian(q, a - 1, i - 1) + q**i * gaussian(q, a - 1, i)


def u(q, a):
    return q ** comb(a, 2)


@lru_cache(None)
def geometry(q, a):
    return tuple(gaussian(q, a, i) * u(q, i) * u(q, a - i)
                 for i in range(a + 1))


def pg_rows(q, a):
    return tuple(tuple(gaussian(q, a, i) * x for x in geometry(q, i))
                 for i in range(a + 1))


def free_rows(m, top):
    return tuple(tuple(comb(m, i) * comb(i, j) for j in range(i + 1))
                 for i in range(min(m, top) + 1))


def join(rows, other, top):
    out = [[0] * (k + 1) for k in range(min(top + 1, len(rows) + len(other) - 1))]
    for i, a in enumerate(rows):
        for j, b in enumerate(other):
            if i + j > top:
                break
            for k, x in enumerate(times(a, b)):
                out[i + j][k] += x
    return tuple(map(tuple, out))


def merged(q, d):
    count = q ** (d * d)
    old = join(pg_rows(q, 2 * d), free_rows(q**d, d), d)
    block = join(pg_rows(q, d), free_rows(1, 1), d + 1)
    inside = reconstruct(block[:d])[1]
    new = tuple(a + count * (y - z)
                for a, y, z in zip(old[d], inside, block[d]))
    ans, ypoly = reconstruct(old[:d] + (new,))
    before = reconstruct(old)[0]
    shortcut = tuple(x - count * (block[-1][j] - (block[-1][j - 1] if j else 0))
                     for j, x in enumerate(before))
    check(shortcut == ans, "coalescence difference")
    check(all(a > b for a, b in zip(ans, ans[1:])) and ans[-1] > 0, "decrease")
    signs = delta(ans)
    check(signs[0] < 0 and all(x > 0 for x in signs[1:]), "isolated first sign")
    check(min(delta(ypoly)) > 0, "strict Y log-concavity")
    qt = reconstruct(old[:d])[0]
    for j in range(1, (d + 1) // 2 + 1):
        check(ypoly[j] - ypoly[j - 1] ==
              (ans[j] if j < len(ans) else 0) + qt[j - 1], "truncation increment")
    return ans, ypoly


# Independent incidence calculation. A bit at rank k prescribes a member
# of a strict flag. A dictionary key consists of a flag mask and t degree.
# Products on consecutive intervals concatenate flags at the splitting rank.

def add_to(tab, key, value):
    z = tab.get(key, 0) + value
    if z:
        tab[key] = z
    else:
        tab.pop(key, None)


def compose(out, left, right, cut, rank, factor=1):
    bit = (1 << cut) if 0 < cut < rank else 0
    for (low, i), a in left.items():
        for (high, j), b in right.items():
            add_to(out, (low | bit | (high << cut), i + j), factor * a * b)


def bar(tab, rank):
    return {(mask, rank - j): v for (mask, j), v in tab.items()}


def flag_tables(top):
    one = {(0, 0): 1}
    mu, chi, p, qhat, yhat = ([one] for _ in range(5))
    for rank in range(1, top + 1):
        # Möbius recursion and characteristic polynomial.
        m = {}
        for cut in range(rank):
            compose(m, mu[cut], one, cut, rank, -1)
        mu.append(m)
        c = {}
        for cut in range(rank + 1):
            compose(c, mu[cut], {(0, rank - cut): 1}, cut, rank)
        chi.append(c)
        # Compare high coefficients in bar(P) = chi P.
        rhs = {}
        for cut in range(1, rank + 1):
            compose(rhs, chi[cut], p[rank - cut], cut, rank)
        pp = {(mask, rank - j): v for (mask, j), v in rhs.items()
              if 2 * j > rank}
        compose(rhs, one, pp, 0, rank)
        check(bar(pp, rank) == rhs, "full characteristic identity")
        p.append(pp)
        # Signed incidence inverse from the bottom. Check from the top too.
        qq = {}
        for cut in range(1, rank + 1):
            compose(qq, p[cut], qhat[rank - cut], cut, rank, -1)
        qhat.append(qq)
        inv = {}
        yy = {}
        for cut in range(rank + 1):
            compose(inv, qhat[cut], p[rank - cut], cut, rank)
            compose(yy, qhat[cut], bar(mu[rank - cut], rank - cut), cut, rank)
        check(not inv, "other inverse product")
        check(bar(yy, rank) == yy, "formal palindrome")
        check(all(2 * j < rank for mask, j in qq), "inverse degree")
        yhat.append(yy)
    return p, qhat, yhat


def evaluate(tables, rank, flags):
    out = []
    for index, family in enumerate(tables):
        row = [0] * (rank + 1 if index == 2 else (rank + 1) // 2)
        for (mask, j), v in family[rank].items():
            row[j] += v * flags(mask)
        sign = (-1)**rank if index else 1
        out.append(tuple(x * sign for x in row))
    return tuple(out)


def witness_flags(q, d, free=None, blocks=None):
    free = q**d if free is None else free
    blocks = q**(d*d) if blocks is None else blocks
    # Choose the largest member of the flag first. Count subspaces
    # here by the ordered basis product, independently of gaussian().
    @lru_cache(None)
    def subspaces(a, j):
        num, den = 1, 1
        for k in range(j):
            num *= q**a - q**k
            den *= q**j - q**k
        val, rem = divmod(num, den)
        check(rem == 0, "subspace division")
        return val

    @lru_cache(None)
    def product_flags(a, m, mask):
        if not mask:
            return 1
        g = mask.bit_length() - 1
        part = mask ^ (1 << g)
        return sum(subspaces(a, j) * comb(m, g - j) *
                   product_flags(j, g - j, part)
                   for j in range(max(0, g - m), min(g, a) + 1))

    @lru_cache(None)
    def flags(mask):
        count = product_flags(2 * d, free, mask)
        if mask & (1 << d):
            part = mask ^ (1 << d)
            change = (product_flags(d, 1, part) - product_flags(d, 0, part)
                      - subspaces(d, d - 1) *
                      product_flags(d - 1, 1, part))
            count += blocks * change
        check(count >= 0, "nonnegative flag count")
        return count
    return flags


def product_flags_for(parts):
    @lru_cache(None)
    def flags(ranks, mask):
        if not mask:
            return 1
        g = mask.bit_length() - 1
        rest = mask ^ (1 << g)

        def extend(i, left, dims):
            if i == len(ranks):
                return flags(dims, rest) if not left else 0
            return sum(gaussian(parts[i][0], ranks[i], v) *
                       extend(i + 1, left - v, dims + (v,))
                       for v in range(min(ranks[i], left) + 1))

        return extend(0, g, ())
    return lambda mask: flags(tuple(a for q, a in parts), mask)


def check_array(rows):
    # Divide from the highest power of z, before folding the row.
    prev = ()
    result = []
    for g, row in enumerate(rows[:-1]):
        prev = tuple(x - (prev[i] if i < g else 0) for i, x in enumerate(row))
        check(min(prev) > 0 and all(z >= 0 for z in delta(prev)), "full row")
        qp, yp = reconstruct(rows[:g + 1])
        check(min(qp) >= 0 and all(z >= 0 for z in delta(yp)), "truncated shape")
        check(yp[:(g + 1) // 2 + 1] == prev[:(g + 1) // 2 + 1], "row identity")
        result.append(prev)
    for g in range(len(result) - 2):
        for i in range(g + 1):
            a, b, c = result[g + 2][i:i + 3]
            e, f = result[g + 1][i:i + 2]
            k = result[g][i]
            check(b*b >= a*c and e*e >= a*k and f*f >= c*k, "quadratic minors")
            check(a*c*k + 2*b*e*f >= a*f*f + c*e*e + k*b*b, "cubic determinant")
    return len(result)


def division_checks():
    # Compare one summand before and after division by y+z.
    # Row counts are scaled by u_n in both arrays. For v > 0
    # the ratio in Section 6 becomes a quotient with numerator q**l - 1
    # and denominator q**(l+v) - 1, so cross multiply without rounding.
    for q in (2, 3, 5, 7, 17):
        for n in range(1, 16):
            rows = pg_rows(q, n)
            prev = ()
            for g in range(n):
                v = n - g
                for k, x in enumerate(rows[g]):
                    ell = g - k
                    coeff = prev[k] if k < g else 0
                    check(coeff * (q**(ell + v) - 1) == x * (q**ell - 1),
                          "single factor ratio")
                prev = tuple(x - (prev[k] if k < g else 0)
                             for k, x in enumerate(rows[g]))
    print("single summand division ratios checked")


def mixed_checks(tables):
    kinds = ((2, 1), (2, 2), (3, 2), (5, 3), (2, 4), (7, 5))
    total = 0
    for size in range(1, 5):
        for parts in combinations_with_replacement(kinds, size):
            n = sum(a for q, a in parts)
            rows = ((1,),)
            for q, a in parts:
                rows = join(rows, pg_rows(q, a), n)
            total += check_array(rows)
            if parts in (((2, 1), (2, 2), (3, 2)), ((2, 2), (5, 3), (2, 4)),
                         ((2, 1), (2, 2), (7, 5)), ((2, 4), (2, 4))):
                flags = product_flags_for(parts)
                for rank in range(1, n + 1):
                    p, qp, yp = evaluate(tables, rank, flags)
                    check(p[0] == 1 and (qp, yp) == reconstruct(rows[:rank]),
                          "mixed flag comparison")
    print("truncations of geometry sums checked", total)


def newton(values):
    column = []
    while values:
        column.append(values[0])
        values = [b - a for a, b in zip(values, values[1:])]
    return column


def leading(values, degree, numer, denom):
    coeff = newton(values)
    check(degree < len(coeff) and not any(coeff[degree + 1:]), "degree bound")
    check(coeff[degree] * denom == factorial(degree) * numer, "leading term")


def polynomial_checks():
    # The formulas extend polynomially to integer inputs that are not
    # prime powers. Only prime powers are used as field orders.
    diff = newton([-delta(merged(q, 4)[0])[0] for q in range(16, 61)])
    check(len(diff) == 45 and min(diff[:-1]) > 0 and diff[-1] == 0,
          "rank five Newton certificate")
    check(2 * diff[43] == factorial(43), "rank five leading degree")
    print("rank five Newton coefficients positive at orders 0 to 43, zero at 44")
    for d in range(4, 12):
        degree = d*d + comb(d, 2)
        samples = []
        dets = []
        for q in range(17, 18 + 2 * degree):
            qp = merged(q, d)[0]
            samples.append(qp)
            dets.append(delta(qp))
        for j, values in enumerate(zip(*samples)):
            if j == 0:
                leading(values, degree, 1, 1)
            elif j == 1:
                leading(values, degree - 1, 3, 1)
            else:
                leading(values, degree + 1 - j, 1, 2)
        for j, values in enumerate(zip(*dets), 1):
            if j == 1:
                leading(values, 2 * degree - 1, -1, 2)
            elif j == 2:
                leading(values, 2 * degree - 2, 1, 4)
            else:
                left, right = j - 2, d - 2*j - 1
                e = min(left, right)
                num = 4 * (e == left) + 9 * (e == right)
                leading(values, 2 * degree - 2*j + 2 - e, num, 12)
        gaussian.cache_clear()
        geometry.cache_clear()
    print("leading terms of all Q coefficients and determinants in ranks 5 to 12 checked")


def bound_checks():
    # Clear denominators at p = 1/13 in the bounds of Section 3a.
    q = 13
    check(16 * (q - 1)**2 * q**5 < 20 * (q - 2)**2 * (q**5 - 1),
          "lower ranks error bound")
    # Z = q**5 / z. The numerator for V uses denominator
    # 2*z*q**5*(q-1) and includes the lower ranks error.
    z = (q*q - 1) * (q**3 - q*q - 1)
    den = 2*z*q**5*(q - 1)
    num = (2*q**10 + 2*q**6*(q**5-z) + q**9*(2*q-1)
           + q**5*(q**3+2) + 40*z*(q-1))
    v = q*q*num - 3*q*den
    check(v*4488945552 == 34612555331*den and 4*v < 31*den,
          "linear coefficient bound")
    a = 2*q**3 + 5*q*q + 9*q + 12
    b = q*q + 7*q + 16
    c = 12*q + 31
    check((4*a*b - q*q*c*c) * 5940688 == 16511 * 16 * q**5,
          "field threshold gap")
    for d in range(5, 15):
        for q in (13, 16, 17, 29, 101):
            qp, yp = merged(q, d)
            base = q ** (d*d + comb(d, 2))
            check(2*q**3 * qp[0] >= base * (2*q**3 + 5*q*q + 9*q + 12), "constant lower")
            check(4*q*q * qp[1] <= base * (12*q + 31), "linear upper")
            check(2*q**3 * qp[2] >= base * (q*q + 7*q + 16), "quadratic lower")
    print("uniform first-index bounds checked")


def small_matrix_identity():
    # Clear the two denominators of the capacity (2,2) determinant.
    # Both sides have degree at most eight in each variable.
    for p in range(9):
        for h in range(9):
            z = p*p + h*h + p*h + p*p*h + p*h*h + p*p*h*h
            x, y = p*(1+h+h*h), h*(1+p+p*p)
            a = (1+h)*(1+p) + p*h*h
            b = (1+p)*(1+h) + h*p*p
            c = p*h
            w = (1+p)*(1+h)
            det = z*(a*b-w*c*c) - x*x*b*(1+p) - y*y*a*(1+h) + 2*x*y*c*w
            check(det == p*h*(1+p+h)**2*(1+p*h), "small determinant identity")
    print("capacity pair determinant identity checked")


def deletion_pair(tables):
    block = join(pg_rows(16, 4), free_rows(1, 1), 5)
    inside = reconstruct(block[:4])[1]
    count = 45220 * 16**12
    pair = []
    for m in (45220, 45221):
        rows = join(pg_rows(16, 8), free_rows(m, 4), 4)
        new = tuple(a + count * (y - z)
                    for a, y, z in zip(rows[4], inside, block[4]))
        qp, yp = reconstruct(rows[:4] + (new,))
        p, iq, iy = evaluate(tables, 5, witness_flags(16, 4, m, count))
        check((iq, iy) == (qp, yp) and p[-1] == qp[-1], "deletion pair flags")
        if m == 45220:
            qt = reconstruct(rows[:4])[0]
            check(qt == (5276548622581763861700, 568186684581109005704), "contraction")
        pair.append(qp)
    lo, hi = pair
    check(tuple(y - x for x, y in zip(lo, hi)) == times((1, 1), qt),
          "deletion change")
    check(delta(lo)[0] == -5173016987985675259278704471269620363519460905,
          "after deletion")
    check(delta(hi)[0] == 325827288477471706514833895130037074305828357951,
          "before deletion")
    print("before deletion Q", hi, "Delta_1", delta(hi)[0])
    print("after deletion Q", lo, "Delta_1", delta(lo)[0])



def main():
    tables = flag_tables(10)
    for q, d in ((16, 4), (17, 4), (13, 5), (17, 6), (17, 7), (17, 8), (17, 9)):
        qp, yp = merged(q, d)
        p, iq, iy = evaluate(tables, d + 1, witness_flags(q, d))
        check((iq, iy) == (qp, yp), "two independent recursions")
        check(p[0] == 1 and min(p) >= 0, "KL coefficients")
        if d % 2 == 0:
            check(p[-1] == qp[-1], "odd rank top coefficient")
        print("rank", d + 1, "q", q, "degree", len(qp) - 1, "only negative index = 1")
        if d == 4:
            print("points", gaussian(q, 8, 1) + q**4)
            print("P", p)
            print("Q", qp)
            print("Y", yp)
            print("Delta_1", delta(qp)[0])
            if q == 16:
                check(p == (1, 661068493771170969444608, qp[2]), "rank five P")
                check(yp[:3] == (qp[0], 430757913907213770275553280,
                                 443260744244894255414804480), "rank five Y")
                check(gaussian(q, 8, 1) + q**4 == 286396689, "point count")
                check(qp == (363869917448596651101896704, 66882621610302491136573440,
                             12502157405545909062696960), "rank five witness")
                check(delta(qp)[0] == -75873909618449421454030956263262446523125061386240,
                      "rank five determinant")
    for d in range(4, 10):
        bound = 1 + 8*(4*d*(d+1)*2**(3*d))**2
        q = 1 << (bound - 1).bit_length()
        check(q >= bound, "field size")
        merged(q, d)
    print("explicit field bound checked at powers of two in ranks 5 to 10")
    for d in range(4, 25):
        merged(17, d)
    print("rank 5 through 25 at q = 17 checked by composition")
    deletion_pair(tables)
    polynomial_checks()
    bound_checks()
    small_matrix_identity()
    division_checks()
    mixed_checks(tables)
    check(reconstruct(free_rows(5, 3))[0] == (4, 5), "circuit")
    a = reconstruct(free_rows(4, 2))[0]
    b = reconstruct(free_rows(3, 1))[1]
    check(times(a, a) == (9, 12, 4), "nonincrease example")
    check(b == (2, 3, 2) and b[1] ** 2 - 4 * b[0] * b[2] == -7, "nonreal example")
    print("Q direct sum", times(a, a), "Y rank two", b)
    print("PASS")


if __name__ == "__main__":
    main()
