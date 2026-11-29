"""Replay the weighted two-index telescoping and the final moment identities."""

from fractions import Fraction
from functools import cache
import json
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
algebra = run_path(str(HERE / "winding_algebra.py"))
Formal, Index, Width, evaluate, n, x = (
    algebra[name] for name in ("Formal", "Index", "Width", "evaluate", "n", "x")
)
MIN_WIDTH = 4

W = Formal.variable("W")
W4 = Formal.variable("W4")
ZETA = Formal.variable("zeta")
G = Formal.variable("g")
H = 2*n


def rising(first, length):
    return prod(first+i for i in range(length))


def reciprocal_rising(first, length):
    return prod(1/(first+i) for i in range(length))


B = H*(H+1)/(H-x)/(H+1-x)
L = rising(5*n+1,5)/4*(1/(n+1))**3*(1/(2*n+1))**2
r = (x-H+1)/(x+1)
r2 = r*r.shift(1)
rt = (x-H+1)/(x+H+1)


def p(width, index):
    return 1-2*width/(3*width-index)


def q(width, index):
    return 1-2*width/(width+1+index)


def kernel(width, difference):
    return difference**2/(difference-2*width)/(difference+2*width)


def diagonal(width, index):
    return 1-4*width/(3*width-index)-4*width/(3*width+index+1)


@cache
def I(k, a):
    """Moment of 1/(x-a); unused orbit representatives stay formal."""
    slope, intercept = a.affine()
    lower = slope <= 0 and slope*MIN_WIDTH+intercept < 0
    upper = slope >= 1 and (slope-1)*MIN_WIDTH+intercept >= 0
    assert lower or upper, ("pole on the summation range", k, slope, intercept)
    w = W if k == 2 else W4
    representatives = {0:-1, k:k*n, -1:-n-1}
    representatives.update({3:3*n, -3:-3*n-1, -2:-2*n-1, 1:n}
                           if k == 2 else {5:5*n})
    representative = Width.coerce(representatives[slope])
    ds, delta = (a-representative).affine()
    assert ds == 0 and delta.denominator == 1
    if delta > 0:
        return (a-k*n)/a*I(k,a-1)+(k-1)*n*w/a/(n-a)
    if delta < 0:
        b = a+1
        return (I(k,b)-(k-1)*n*w/b/(n-b))*b/(b-k*n)
    if slope == 0:
        return (1+(k-1)*w)/(k*n)
    if slope == k:
        return -w/(k*n)
    d = (4*n-1)/(4*n-2)
    if k == 2 and slope == 3:
        return W*(G-d)/(4*n)
    if k == 2 and slope == -1:
        return ZETA/(2*n)-W*(G-d)/(4*n)
    return Formal.variable(f"I({k},{slope})")


@cache
def M(function,k=2):
    polynomial, residues = Index.coerce(function).partial_fractions()
    assert len(polynomial) <= MIN_WIDTH
    w = W if k == 2 else W4
    result = Formal.coerce(0)
    for j in range(len(polynomial)):
        coefficient = sum((-1)**(j-i)*comb(j,i)*evaluate(polynomial,i)
                          for i in range(j+1))/factorial(j)
        result += coefficient*(k-1)*n*rising(n-j,j)/(k*n-1-j)*w
    for a, residue in residues.items():
        result += residue*I(k,a)
    return result


def primitives():
    """Transfer the shifted diagonal, then telescope tangentially along it."""
    for width in (n,n+1):
        h = 2*width
        assert p(width,x+h)*p(width,x)+q(width,x+h)*q(width,x)-1 == diagonal(width,x)
    phi = L*(n+1)*B*B.shift(H+2)*diagonal(n+1,x)
    rho = -n*diagonal(n,x) + phi*r2.shift(H)
    Z = n*(x+2*n)/(4*n-1)
    data = json.loads((HERE/"width-certificate.json").read_text(encoding="utf-8"))
    assert set(data) == {"primitive_residues"}
    allowed = {(3,1),(3,2),(3,3),(-3,-3),(-3,-2),(-3,-1),(2,0),(2,1),(-2,-1)}
    seen = set()
    for entry in data["primitive_residues"]:
        assert set(entry) == {"root","numerator","denominator_roots"}
        slope, offset = root = tuple(entry["root"])
        assert all(type(i) is int for i in root) and root in allowed - seen
        seen.add(root)
        numerator = tuple(decode_fraction(pair) for pair in entry["numerator"])
        denominators = tuple(decode_fraction(pair) for pair in entry["denominator_roots"])
        assert numerator and numerator[-1]
        Z += Width(numerator,denominators)/(x-slope*n-offset)
    assert seen == allowed
    assert rt*Z.shift(1)-Z == rho
    for function, right_edge in ((phi,n-1),(Z,n)):
        for pole in function.poles:
            slope, intercept = pole.affine()
            edge_slope, edge_intercept = right_edge.affine()
            distance = (slope-edge_slope)*MIN_WIDTH+intercept-edge_intercept
            assert (slope <= 0 and slope*MIN_WIDTH+intercept < 0
                    or slope >= edge_slope and distance > 0)
    return phi,Z


def decode_fraction(pair):
    a, b = pair
    assert type(a) is int and type(b) is int and b > 0
    value = Fraction(a,b)
    assert (value.numerator,value.denominator) == (a,b)
    return value


def square_step(phi,Z):
    total = Formal.coerce(0)
    for j, coefficient, Bj in ((0,-1,1),(1,L,B)):
        width = n+j
        for multiplier, sign in ((p,1),(q,1),(lambda _w,_i: 1,-1)):
            a = Index.coerce(Bj*multiplier(width,x))
            total += coefficient*sign*M(a)**2/2
            for pole, residue in a.partial_fractions()[1].items():
                total -= coefficient*sign*width*residue*I(2,pole)*M(a/(x+2*width-pole))

    for pole, residue in r2.partial_fractions()[1].items():
        total -= residue*I(2,pole)*M(phi/(x+H-pole))
    for pole, residue in r.partial_fractions()[1].items():
        total += residue*I(2,pole)*M(r*Z.shift(1)/(x+H-pole))
    return total


def strips_and_exception(phi,Z):
    def U(first,second):
        return phi/(first-second-H-2)

    def Vedge(first):
        return Z/(first-x-H)+Z.at(first)/(x-first-H)

    total = (W*M(U(n,x))-W*(n-1)/(n+1)*M(U(n+1,x))
             +M(U(0,x))-(2*n-1)*M(U(1,x)))
    top, bottom = Vedge(n), Vedge(0)
    total += (-W*M(top)+W*top.at(0)+W**2/2*top.at(n)-M(bottom)+bottom.at(0)/2)

    new_edge = -2*(2*n+1)/(n+1)*W
    edge_factor = p(n+1,n)*p(n+1,x)+q(n+1,n)*q(n+1,x)
    total += L*new_edge*M(B*edge_factor*kernel(n+1,n-x))
    total -= W*M(kernel(n,n-1-x))

    zeta_ratio = (n+1)*(2*n+1)*(2*n+2)*reciprocal_rising(3*n+1,3)
    total += ZETA*(L*zeta_ratio*M(B*(x+n+2)/(x+3*n+4))-M((x+n+1)/(x+3*n+1))+W/2)
    return total


def single_step():
    L4 = rising(5*n+1,5)/(n+1)*reciprocal_rising(4*n+1,4)
    B4 = rising(4*n,4)*reciprocal_rising(4*n-x,4)

    def single(width,index):
        return 1-4*width/(5*width-index)-4*width/(width+1+index)

    edge4 = -rising(4*n,4)/n*reciprocal_rising(3*n+1,3)
    result = (M(L4*B4*single(n+1,x)-single(n,x),4)
              +L4*edge4*W4*(single(n+1,n)+2)-2*W4)
    assert set(result.terms) <= {("W4",)}
    return result.terms.get(("W4",),0)*W*ZETA/2


def target(source,mixed):
    P = source["polynomial"](source["U"],n)
    N = source["polynomial"](mixed["N"],n)
    inv_den = 1/Width.coerce(3)*(1/(n+1))**2/(2*n-1)/(2*n+1)/(3*n+1)/(3*n+2)/(4*n-1)/(4*n+1)/(4*n+3)
    u = P*inv_den
    u_times_R = N*inv_den/54*(1/(n+1))**2/(2*n-1)/(2*n+1)
    J = (7*n+1)/2*(1/(n+1))**2/(2*n-1)/(2*n+1)
    inv_t3 = (n+1)**3*reciprocal_rising(3*n+1,3)
    t5 = rising(5*n+1,5)*(1/(n+1))**5
    d = (4*n-1)/(4*n-2)
    k = Fraction(1,8)*(1/(2*n-1))**2
    return W**2/2*(-(d+t5*d.shift(1)*inv_t3+u/2)*G
                   +t5*d.shift(1)*J*inv_t3-t5*k.shift(1)+k-Fraction(27,4)*u_times_R)


def verify_inner_identity(source,mixed):
    """Multiply the source inner-factor identity by the denominator in the proof."""
    poly = source["polynomial"]
    P, P1 = (poly(source["U"],n+j) for j in (0,1))
    N, N1 = (poly(mixed["N"],n+j) for j in (0,1))
    V = poly(source["V"],n)
    left = (3*n+1)*(3*n+2)*(4*n+3)*V
    right = -(7*n+1)*(n+2)**2*(2*n+3)*P*P1/27
    right -= (3*n+1)*(3*n+2)*N1*(2*n-1)*P/18
    right -= N*(n+2)**2*(2*n+3)*P1/54
    assert left == right
    assert mixed["correction"](1) == -Fraction(1,81)


def verify():
    assert __debug__, "run without optimization"
    source = run_path(str(HERE/"check_source_factorization.py"))
    mixed = run_path(str(HERE/"check_mixed_height.py"))
    winding = run_path(str(HERE/"check_winding_formula.py"))
    table = json.loads((HERE/"operator.json").read_text(encoding="utf-8"))
    assert len(table) == 4 and all(len(row) == 25 for row in table)
    assert all(type(coefficient) is int for row in table for coefficient in row)
    source["exact_factorization"](
        lambda value: tuple(source["polynomial"](row,value) for row in table)
    )
    verify_inner_identity(source,mixed)
    print("The source operator factorization and cleared inner-sum identity checked.")

    phi,Z = primitives()
    variation = square_step(phi,Z) + strips_and_exception(phi,Z) + single_step()
    assert variation == target(source,mixed)
    assert max(Width.denominator_roots) < MIN_WIDTH, sorted(Width.denominator_roots)
    print(f"The width identity checked symbolically on n >= {MIN_WIDTH}.")

    for width in range(1,MIN_WIDTH):
        count3, count5, next5 = (
            winding["row_words"](w,k) for w,k in ((width,3),(width,5),(width+1,5))
        )
        expected = -source["u"](width)*mixed["multinomial"](width,5)*(
            count3/mixed["multinomial"](width,3)/2 + Fraction(27,4)*mixed["correction"](width)
        )
        assert next5-count5 == expected
    assert [winding["row_words"](width,5) for width in range(1,4)] == [1,1,16]
    assert source["literal_width_three"]() == 16
    print(f"Initial mixed steps for 1 <= n < {MIN_WIDTH} and initial counts 1, 1, 16 checked.")
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without optimization")
    verify()
