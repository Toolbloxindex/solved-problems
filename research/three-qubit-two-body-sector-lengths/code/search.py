"""Single-process multi-start projected ascent for the Eq. (9a) objective."""

import argparse
import json
import platform
from time import perf_counter

import numpy as np

from exact_probe import SECTORS, action

OPS = np.zeros((27, 8, 8), dtype=np.complex128)
for k, word in enumerate(w for block in SECTORS for w in block):
    for j in range(8):
        i, power = action(word, j)
        OPS[k, i, j] = 1j ** power

SIGNS = np.array([1., 1., -1.])
SWAP_AB = [0, 1, 4, 5, 2, 3, 6, 7]
PARITY = np.array([j.bit_count() % 2 for j in range(8)])


def normalise(factor):
    return factor / np.linalg.norm(factor, axis=(-2, -1), keepdims=True)


def evaluate(factors, gradient=False):
    density = factors @ factors.conj().swapaxes(-2, -1)
    tensor = (density.reshape(-1, 64) @ OPS.conj().reshape(27, 64).T).real
    blocks = tensor.reshape(-1, 3, 9)
    norms = np.linalg.norm(blocks, axis=-1)
    scores = norms @ SIGNS
    if not gradient:
        return scores
    directions = blocks * (SIGNS / np.maximum(norms, 1.e-14))[:, :, None]
    hamiltonians = (directions.reshape(-1, 27) @ OPS.reshape(27, 64)).reshape(-1, 8, 8)
    tangent = 2 * (hamiltonians @ factors - scores[:, None, None] * factors)
    return scores, tangent


def xi(p):
    root = np.sqrt(2 - 3*p*p)
    v = np.zeros((len(p), 8))
    v[:, 1], v[:, 2], v[:, 4] = p, (root+p)/2, (root-p)/2
    return v


def kappa(p, q):
    return np.stack((xi(p)*np.sqrt(q)[:, None],
                     xi(1-p)*np.sqrt(1-q)[:, None]), axis=-1)


def reproduce():
    p = np.linspace(0, 1/np.sqrt(2), 129)
    pure_error = np.max(np.abs(evaluate(xi(p)[:, SWAP_AB, None])-np.sqrt(3)))
    p, q = map(np.ravel, np.meshgrid(np.linspace(1-1/np.sqrt(2), 1/np.sqrt(2), 33),
                                     np.linspace(0, 1, 33)))
    mixed_error = np.max(np.abs(evaluate(kappa(p, q)[:, SWAP_AB])-np.sqrt(3)))
    rng = np.random.default_rng(20261209)
    wishart_max = {}
    for rank in range(3, 9):
        x = random_factor(rng, 350, rank)
        wishart_max[rank] = float(evaluate(normalise(x)).max())
    rng = np.random.default_rng(91)
    x = normalise(random_factor(rng, 4, 3))
    g = rng.normal(size=x.shape) + 1j*rng.normal(size=x.shape)
    h = 1.e-6
    numerical = (evaluate(normalise(x+h*g)) - evaluate(normalise(x-h*g)))/(2*h)
    analytic = np.sum((evaluate(x, gradient=True)[1].conj()*g).real, axis=(1, 2))
    gradient_error = float(np.max(np.abs(numerical-analytic)))
    assert pure_error < 2.e-14 and mixed_error < 2.e-14 and gradient_error < 2.e-8
    return {"xi_error": float(pure_error), "kappa_error": float(mixed_error),
            "wishart_count": 2100, "wishart_seed": 20261209, "wishart_max": wishart_max,
            "gradient_check_max_error": gradient_error}


def random_factor(rng, count, rank):
    size = (count, 8, rank)
    return rng.normal(size=size) + 1j*rng.normal(size=size)


def starting_factors(rng, count, rank, mode):
    x = random_factor(rng, count, rank)
    if mode == "boundary":
        p = rng.uniform(1-1/np.sqrt(2), 1/np.sqrt(2), count)
        q = rng.uniform(0, 1, count)
        scale = np.geomspace(1.e-5, .15, count)
        x = normalise(x)*scale[:, None, None]
        x[:, :, :2] += kappa(p, q)[:, SWAP_AB]
    if mode == "parity":
        mask = PARITY[:, None] == (np.arange(rank) % 2)
        x *= mask
        return normalise(x), mask
    return normalise(x), 1


def ascend(factors, mask, iterations):
    step = np.full((len(factors), 1, 1), 0.1)
    above = 0
    for _ in range(iterations):
        score, tangent = evaluate(factors, gradient=True)
        proposal = normalise(factors + step * tangent * mask)
        improvement = evaluate(proposal) > score
        factors[improvement] = proposal[improvement]
        step[improvement] = np.minimum(step[improvement] * 1.24, .45)
        step[~improvement] *= .5
        above = max(above, int(np.sum(score > np.sqrt(3) + 5.e-12)))
    return factors, above


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--starts", type=int, default=128, help="starts per rank and mode")
    parser.add_argument("--iterations", type=int, default=320)
    parser.add_argument("--seed", type=int, default=853791)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    rng = np.random.default_rng(args.seed)
    rows = []
    top = -np.inf
    top_case = None
    with open(args.output, "w", encoding="utf-8") as out:
        def record(entry):
            print(json.dumps(entry), file=out, flush=True)

        record({"kind": "configuration", "python": platform.python_version(),
                "numpy": np.__version__, "starts_per_batch": args.starts,
                "iterations": args.iterations, "seed": args.seed})
        record({"kind": "reproduction", **reproduce()})
        for rank, mode in ((r, m) for r in range(2, 9)
                           for m in ("wishart", "boundary", "parity")):
            start = perf_counter()
            factors, mask = starting_factors(rng, args.starts, rank, mode)
            initial = evaluate(factors)
            factors, above = ascend(factors, mask, args.iterations)
            final = evaluate(factors)
            best = int(final.argmax())
            # Compare the terminal trace evaluation with direct factor contractions.
            direct = np.einsum("ic,kij,jc->k", factors[best].conj(), OPS, factors[best]).real
            direct_value = np.linalg.norm(direct.reshape(3, 9), axis=1) @ SIGNS
            assert abs(float(direct_value)-final[best]) < 2.e-14
            best_eigenvalues = np.linalg.svd(factors[best], compute_uv=False)**2
            row = {"kind": "batch", "rank_cap": rank, "mode": mode,
                   "initial_max": float(initial.max()), "best": float(final[best]),
                   "median": float(np.median(final)), "terminal_above_threshold":
                   int(np.sum(final > np.sqrt(3) + 5.e-12)), "peak_above_threshold": above,
                   "best_density_eigenvalues_in_factor": best_eigenvalues.tolist(),
                   "seconds": perf_counter()-start}
            rows.append(row)
            record(row)
            if final[best] > top:
                top = float(final[best])
                top_case = (rank, mode, factors[best].copy())
        rank, mode, factor = top_case
        record({"kind": "summary", "max": top, "rank_cap": rank, "mode": mode,
                "total_starts": 21*args.starts, "batch_seconds": sum(r["seconds"] for r in rows),
                "factor_real": factor.real.tolist(), "factor_imag": factor.imag.tolist()})


if __name__ == "__main__":
    main()
