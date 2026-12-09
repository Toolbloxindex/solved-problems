"""Generate and independently replay integer certificates for the Stage 1 probe."""

from itertools import combinations, product
from math import lcm
import argparse
import json
from pathlib import Path
from time import perf_counter

import numpy as np


Q = 10**8
PHASE_DIMS = [(2, 2), (2, 3), (3, 3), (2, 4), (3, 4)]
BASIS_DIMS = [(2, 2), (2, 3), (2, 4), (3, 3)]


def rounded(z, scale):
    return tuple(np.rint(scale * part).astype(np.int64).astype(object)
                 for part in (z.real, z.imag))


def adj(z):
    x, y = z
    return x.T, -y.T


def mul(z, w):
    x, y = z
    a, b = w
    return x @ a - y @ b, x @ b + y @ a


def norm_squared(z):
    return sum(int(a)**2 for part in z for a in part.flat)


def ketbra(z):
    return np.outer(z, z.conj())


def partial_transpose(m, a, b):
    return m.reshape(a, b, a, b).transpose(0, 3, 2, 1).reshape(a*b, a*b)


def phase_indices(r):
    # Coefficient of the (x, y) product matrix element after the Z_3^r average.
    phases = list(product(range(3), repeat=r))
    for i, j, k, l in product(range(r), repeat=4):
        exponents = [0]*r
        for n in (i, l):
            exponents[n] += 1
        for n in (j, k):
            exponents[n] -= 1
        # Doubling the phase tuple exchanges residues 1 and 2, so the
        # zero-residue count determines the other two counts as well.
        count = sum(sum(a*b for a, b in zip(exponents, t)) % 3 == 0 for t in phases)
        survives = (i == j and k == l) or (i == k and j == l)
        assert count == len(phases) if survives else count*3 == len(phases)
    return len(phases), r**4


def phase_replay():
    rows = []
    for a, b in PHASE_DIMS:
        r = min(a, b)
        phases, entries = phase_indices(r)
        # Rational Schmidt values: (4/5,3/5) or (6/7,3/7,2/7).
        s, denom = ([4, 3], 5) if r == 2 else ([6, 3, 2], 7)
        assert sum(x*x for x in s) == denom**2
        remainder = [denom**2]*(a*b)
        for i, j in permutations_of_pairs(r):
            remainder[i*b+j] -= 2*s[i]*s[j]
        assert min(remainder) == denom**2 - 2*s[0]*s[1] > 0
        rows.append(dict(dims=[a, b], phases=phases, entries=entries,
                         min_remainder=f"{min(remainder)}/{denom**2}"))
    # I + P + Q with Bell supports (00,11) and (02,13).
    remainder_twice = [2]*8
    for i, j in [(0, 1), (2, 3)]:
        remainder_twice[j] -= 1
        remainder_twice[4+i] -= 1
    assert min(remainder_twice) == 1
    return rows, "1/2"


def permutations_of_pairs(r):
    return ((i, j) for i in range(r) for j in range(r) if i != j)


def graphs():
    checks = []
    for a, b in product(range(2, 8), repeat=2):
        def reach(step):
            found = {(0, 0)}
            frontier = [(0, 0)]
            while frontier:
                x, y = frontier.pop()
                for u, v in product(range(a), range(b)):
                    if step(x, y, u, v) and (u, v) not in found:
                        found.add((u, v))
                        frontier.append((u, v))
            return len(found)
        size = reach(lambda x, y, u, v: x != u and y != v)
        assert size == (2 if a == b == 2 else a*b)
        rectangles = list(product(combinations(range(a), 2), combinations(range(b), 2)))
        def neighbors(rect):
            rows, cols = rect
            return [other for other in rectangles
                    if set(rows).intersection(other[0]) and set(cols).intersection(other[1])]
        found = {rectangles[0]}
        frontier = [rectangles[0]]
        while frontier:
            for other in neighbors(frontier.pop()):
                if other not in found:
                    found.add(other)
                    frontier.append(other)
        assert len(found) == len(rectangles)
        checks.append([a, b, size, len(found)])
    quaternion = [np.eye(2, dtype=int), np.array([[0, 1j], [1j, 0]]),
                  np.array([[0, 1], [-1, 0]]), np.diag([1j, -1j])]
    for u, v in combinations(quaternion, 2):
        assert np.array_equal((u+v) @ (u+v).conj().T, 2*np.eye(2))
    basis = np.stack([u.ravel() for u in quaternion])
    assert np.array_equal(basis @ basis.conj().T, 2*np.eye(4))
    return checks


def encoded_channel(kraus):
    return [[weight, k.real.astype(int).tolist(), k.imag.astype(int).tolist()]
            for weight, k in kraus]


def reset_kraus(v):
    eye = np.eye(v.size, dtype=int)
    return [np.outer(v, ei) for ei in eye]


def amplitude(b):
    k0 = np.kron(np.diag([25, 24]), np.eye(b, dtype=int))
    k1 = np.kron(np.array([[0, 7], [0, 0]]), np.eye(b, dtype=int))
    return 625, [(1, k0), (1, k1)]


def bell_pump():
    d = 4
    v = np.array([1, 0, 0, 1])
    return 20, [(18, np.eye(d, dtype=int))] + [(1, k) for k in reset_kraus(v)]


def rotation():
    u = np.eye(4, dtype=int)[:, [0, 1, 3, 2]]
    return 625, [(1, 24*np.eye(4, dtype=int) + 7j*u)]


def random_channel(rng, d):
    v = rng.integers(-2, 3, d) + 1j*rng.integers(-2, 3, d)
    size = int(np.vdot(v, v).real)
    assert size > 0
    kicks = [np.eye(d, dtype=int)[:, rng.permutation(d)] *
             np.array([1, -1, 1j, -1j])[rng.integers(0, 4, d)] for _ in range(3)]
    weights = rng.integers(1, 4, 3)
    return 100*size, (
        [(int(95-sum(weights))*size, np.eye(d, dtype=int))] +
        [(int(w)*size, k) for w, k in zip(weights, kicks)] +
        [(5, k) for k in reset_kraus(v)]
    )


def numeric_channel(denom, kraus, m):
    return sum(w*k @ m @ k.conj().T for w, k in kraus)/denom


def coordinate_pairs(a, b):
    for (i, k), (j, l) in product(combinations(range(a), 2), combinations(range(b), 2)):
        for phase in (1, -1, 1j, -1j):
            ket, test = np.zeros(a*b, complex), np.zeros(a*b, complex)
            ket[i*b+j], ket[k*b+l] = 1, phase
            test[i*b+l], test[k*b+j] = phase.conjugate(), -1
            yield ket, test
            ket, test = np.zeros(a*b, complex), np.zeros(a*b, complex)
            ket[i*b+l], ket[k*b+j] = 1, phase
            test[i*b+j], test[k*b+l] = phase.conjugate(), -1
            yield ket, test


def ensemble_certificate(omega, a, b, p):
    d = a*b
    eig, dirs = np.linalg.eigh(omega)
    assert eig.min() > -1e-10
    # Fourier-mix the spectral ensemble to handle mixtures of Bell states.
    transform = np.exp(2j*np.pi*np.outer(np.arange(d), np.arange(d))/d)/np.sqrt(d)
    for mixing in (np.eye(d), transform, np.diag(np.exp(1j*np.arange(d))) @ transform):
        generator = (dirs*np.sqrt(eig.clip(0))) @ mixing
        factors, diagonal, margin = [], [], (1-p)/d
        for v in generator.T:
            if np.vdot(v, v).real < 1e-15:
                continue
            left, coeff, right = np.linalg.svd(v.reshape(a, b), full_matrices=True)
            active = int(np.sum(coeff > 1e-12))
            phases = np.exp(2j*np.pi*np.array(list(product(range(3), repeat=active)))/3)
            for phase in phases:
                x = left[:, :active] @ (np.sqrt(coeff[:active])*phase)
                y = right[:active, :].T @ (np.sqrt(coeff[:active])*phase.conj())
                factors.append((x*np.sqrt(p/len(phases)), y))
            # Remove the negative diagonal terms using the white-noise budget.
            delta = p*coeff[0]*coeff[1]
            margin -= delta
            for i, j in product(range(a), range(b)):
                entry = delta
                if i < active and j < active and i != j:
                    entry -= p*coeff[i]*coeff[j]
                if entry > 1e-14:
                    diagonal.append((np.sqrt(entry)*left[:, i], right[j, :]))
        if margin > 5e-7:
            return margin, factors+diagonal
    return None


def matrices(lists):
    return tuple(np.array(m, dtype=object) for m in lists)


def check_certificate(case):
    a, b = case["dims"]
    d = a*b
    identity = np.eye(d, dtype=object)
    denom = case["channel_denominator"]
    kraus = [(weight, matrices((real, imag))) for weight, real, imag in case["kraus"]]
    channel_tp = [np.zeros((d, d), dtype=object) for _ in range(2)]
    out = [np.zeros((d, d), dtype=object) for _ in range(2)]
    image_identity = [np.zeros((d, d), dtype=object) for _ in range(2)]
    rho = matrices(case["input"])
    rho_denom = case["input_denominator"]
    assert np.array_equal(rho[0], rho[0].T) and np.array_equal(rho[1], -rho[1].T)
    assert np.trace(rho[0]) == rho_denom
    for weight, k in kraus:
        assert weight > 0 and k[0].shape == (d, d) and k[1].shape == (d, d)
        for accum, term in [(channel_tp, mul(adj(k), k)),
                            (out, mul(mul(k, rho), adj(k))),
                            (image_identity, mul(k, adj(k)))]:
            for dst, src in zip(accum, term):
                dst += weight*src
    assert np.array_equal(channel_tp[0], denom*identity) and not norm_squared(channel_tp[1:])
    assert case["unital"] == (np.array_equal(image_identity[0], denom*identity)
                               and not norm_squared(image_identity[1:]))

    # Positive definiteness from a projector plus a strictly positive residual.
    p_num, p_denom = case["p"]
    v = matrices(case["ket"])
    projection = mul(v, adj(v))
    # v has squared norm two.  Compare rho - p vv*/2 to (1-p)I/d.
    assert 0 < p_num < p_denom and norm_squared(v) == 2
    pos_scale = lcm(rho_denom, 2*p_denom, d*p_denom)
    center = (p_denom-p_num)*(pos_scale//(d*p_denom))
    positivity_error = [x*(pos_scale//rho_denom)-y*p_num*(pos_scale//(2*p_denom))
                        for x, y in zip(rho, projection)]
    positivity_error[0] -= center*identity
    assert norm_squared(positivity_error) < center**2

    # A negative partial-transpose quadratic form is an exact entanglement test.
    test = matrices(case["test"])
    x, y = mul(mul(adj(test), tuple(partial_transpose(z, a, b) for z in rho)), test)
    assert y.item() == 0 and x.item() < 0

    # The rounded factors give exact product projectors. Gurvits--Barnum,
    # Theorem 1, certifies the strict residual ball in the separable cone.
    scale = case["factor_scale"]
    ball_num = case["ball_numerator"]
    projectors = [np.zeros((d, d), dtype=object) for _ in range(2)]
    for left, right in case["factors"]:
        ar, ai = matrices(left)
        br, bi = matrices(right)
        z = (np.kron(ar, br)-np.kron(ai, bi), np.kron(ar, bi)+np.kron(ai, br))
        assert z[0].shape == (d, 1)
        for dst, src in zip(projectors, mul(z, adj(z))):
            dst += src
    common = lcm(scale**4, denom*rho_denom, scale)
    residual = [x*(common//(denom*rho_denom))-y*(common//scale**4)
                for x, y in zip(out, projectors)]
    ball = ball_num*(common//scale)
    residual[0] -= ball*identity
    assert ball > 0 and norm_squared(residual) < ball**2
    return dict(npt=float(x.item()/(2*rho_denom)), ball_center=float(ball/common),
                relative_ball_residual=float(np.sqrt(norm_squared(residual)/ball**2)),
                product_factors=len(case["factors"]))


def encode_vec(v, scale=1):
    return [a.tolist() for a in rounded(v[:, None], scale)]


def make_case(name, a, b, channel):
    d = a*b
    denom, kraus = channel
    eye = np.eye(d, dtype=complex)
    superop = sum(w*np.kron(k, k.conj()) for w, k in kraus)/denom
    sigma = np.linalg.solve(superop, (eye/d).ravel()).reshape(d, d)
    sigma = (sigma+sigma.conj().T)/2
    assert np.linalg.norm(sigma-eye/d) < 1/d
    sigma_pt = partial_transpose(sigma, a, b)
    for ket, test in coordinate_pairs(a, b):
        projector = ketbra(ket)/2
        q = float(np.vdot(test, sigma_pt @ test).real/2)
        p_min = q/(q+0.5)
        omega = numeric_channel(denom, kraus, projector)
        for epsilon in (2e-6, 2e-5, 2e-4):
            pn = round((p_min+epsilon)*Q)
            p = pn/Q
            result = ensemble_certificate(omega, a, b, p)
            if result is None:
                continue
            margin, factors = result
            real, imag = rounded(p*projector+(1-p)*sigma, Q)
            real[-1, -1] += Q-np.trace(real)
            return dict(name=name, dims=[a, b], channel_denominator=denom,
                        kraus=encoded_channel(kraus), p=[pn, Q],
                        input=[real.tolist(), imag.tolist()], input_denominator=Q,
                        ket=encode_vec(ket), test=encode_vec(test),
                        unital=bool(np.linalg.norm(numeric_channel(denom, kraus, eye)-eye) < 1e-14),
                        factor_scale=Q, ball_numerator=round(Q*margin),
                        factors=[[encode_vec(x, Q), encode_vec(y, Q)] for x, y in factors],
                        inverse_condition=float(np.linalg.cond(superop)),
                        preimage_residual=float(np.linalg.norm(numeric_channel(denom, kraus, sigma)-eye/d)))
    raise RuntimeError(f"No certificate found for {name}")


def lindblad(rng):
    rows = []
    for d in (2, 3, 4):
        D = d*d
        eye = np.eye(D)
        jumps = (rng.normal(size=(3, D, D)) + 1j*rng.normal(size=(3, D, D)))/D
        h = jumps[0]+jumps[0].conj().T
        lhs, rhs = 0.0, 0.0
        witnesses, states = [], []
        for j, k in product(range(d), repeat=2):
            psi = np.zeros(D, complex)
            psi[np.arange(d)*d+(np.arange(d)+j)%d] = np.exp(2j*np.pi*k*np.arange(d)/d)/np.sqrt(d)
            P = ketbra(psi)
            w = ((d-1)/d)*(eye-d*P)
            rho = (eye+d*P)/(d*(d+1))
            witnesses.append(w)
            states.append(rho)
            action = -1j*(h@rho-rho@h)
            for a in jumps:
                a_star_a = a.conj().T @ a
                action += a@rho@a.conj().T - (a_star_a@rho+rho@a_star_a)/2
                rhs += np.linalg.norm(w@a-a@w)**2/(2*(D-1))
            lhs += np.trace(w@action).real
        bias = np.linalg.norm(sum(a@a.conj().T-a.conj().T@a for a in jumps))
        assert bias > 0.01 and rhs > 0.01 and abs(lhs-rhs) < 1e-14
        assert np.max(np.abs(np.array([np.trace(w@r) for w, r in zip(witnesses, states)]))) < 1e-14
        rows.append(dict(local_dim=d, nonunital_norm=float(bias), lhs=float(lhs),
                         rhs=float(rhs), error=float(abs(lhs-rhs))))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true")
    parser.add_argument("--case-file", default="data/channel-certificates.json")
    args = parser.parse_args()
    cases_path = Path(args.case_file)
    report = {}
    started = perf_counter()
    report["phase"], report["rank_two_subspace_remainder"] = phase_replay()
    report["graph"] = graphs()
    report["phase_and_graph_seconds"] = perf_counter()-started
    if args.generate:
        rng = np.random.default_rng(20261209)
        specs = [("amplitude damping", 2, 2, amplitude(2)),
                 ("Bell pumping", 2, 2, bell_pump()),
                 ("nonlocal unitary", 2, 2, rotation())]
        for j, (a, b) in enumerate(BASIS_DIMS * 5):
            specs.append((f"random nonunital {j+1}", a, b, random_channel(rng, a*b)))
        started = perf_counter()
        cases = [make_case(*spec) for spec in specs]
        report["generation_seconds"] = perf_counter()-started
        cases_path.write_text(json.dumps(cases, separators=(",", ":"), allow_nan=False)+"\n")
    else:
        cases = json.loads(cases_path.read_text())
    started = perf_counter()
    report["channels"] = [
        {"name": case["name"], "dims": case["dims"], **check_certificate(case)}
        for case in cases
    ]
    report["integer_replay_seconds"] = perf_counter()-started
    report["lindblad"] = lindblad(np.random.default_rng(1313))
    print(json.dumps(report, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
