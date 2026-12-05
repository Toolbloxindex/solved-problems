"""Numerical (not a certificate) screen for Li's 12-cycle criterion.

Run after stage3_matrix. In dual mode seek a universal relation y, with
A^T y = 0 and y >= lower on the indicated bad rows, other bad y >= 0.
In primal mode seek a nonnegative predicted exterior count supported off
C12, normalized to have positive total on the contraction-supported rows.
"""
import argparse
import pathlib
import struct

import numpy as np


def load(prefix):
    states = pathlib.Path(prefix + '.states').read_text().splitlines()
    typ = np.array([int(s[-1]) for s in states], dtype=np.int8)
    raw = pathlib.Path(prefix + '.csr').read_bytes()
    assert len(raw) % 3 == (2 * len(states)) % 3
    size = (len(raw) - 2 * len(states)) // 3
    indices, values = np.empty(size, dtype=np.int32), np.empty(size, dtype=np.float64)
    starts = np.empty(len(states) + 1, dtype=np.int32)
    off = pos = 0
    for i in range(len(states)):
        (num,) = struct.unpack_from('<H', raw, off)
        starts[i] = pos
        p = off + 2
        indices[pos:pos + num] = np.frombuffer(raw, '<u2', num, p)
        values[pos:pos + num] = np.frombuffer(raw, '<u1', num, p + 2 * num)
        off += 2 + 3 * num
        pos += num
    starts[-1] = pos
    assert off == len(raw) and pos == size
    return typ, starts, indices, values


def run(args):
    import highspy
    typ, starts, indices, values = load(args.prefix)
    m, n = len(typ), 6226
    assert sum(typ == 0) == 5697 and max(indices) + 1 == n
    h = highspy.Highs()
    options = {'solver': args.solver, 'time_limit': args.time,
               'threads': args.threads, 'run_crossover': 'off',
               'presolve': 'off'}
    for key, val in options.items():
        assert h.setOptionValue(key, val) == highspy.HighsStatus.kOk
    inf = highspy.kHighsInf
    lp = highspy.HighsLp()
    if args.mode in ('full', 'contract'):
        lp.num_row_, lp.num_col_ = n, m
        lp.col_cost_ = np.zeros(m)
        lp.col_lower_ = np.where(typ == 0, -inf,
                                 np.where((typ == 2) | (args.mode == 'full'), 1.0, 0.0))
        lp.col_upper_ = np.full(m, inf)
        lp.row_lower_ = lp.row_upper_ = np.zeros(n)
        lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    else:
        # By nonnegativity one can use sum_{contraction} f >= 1 as normalization.
        r = np.where(typ == 2)[0]
        total = np.zeros(n)
        for i in r:
            lo, hi = starts[i:i+2]
            total[indices[lo:hi]] += values[lo:hi]
        starts = np.append(starts, [len(indices) + n]).astype(np.int32)
        indices = np.append(indices, np.arange(n)).astype(np.int32)
        values = np.append(values, total / len(r))
        lp.num_row_, lp.num_col_ = m+1, n
        lp.col_cost_ = np.zeros(n)
        lp.col_lower_ = np.full(n, -inf)
        lp.col_upper_ = np.full(n, inf)
        lp.row_lower_ = np.append(np.zeros(m), 1.0)
        lp.row_upper_ = np.append(np.where(typ == 0, 0.0, inf), inf)
        lp.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
    lp.a_matrix_.start_ = starts
    lp.a_matrix_.index_ = indices
    lp.a_matrix_.value_ = values
    print('initialized', args.mode, getattr(lp, 'num_row_'), len(values), flush=True)
    assert h.passModel(lp) == highspy.HighsStatus.kOk
    del lp, starts, indices, values
    h.run()
    print(h.modelStatusToString(h.getModelStatus()), flush=True)
    sol = h.getSolution()
    if sol.value_valid:
        np.save(args.prefix + '.' + args.mode + '.col.npy', np.asarray(sol.col_value))
        np.save(args.prefix + '.' + args.mode + '.row.npy', np.asarray(sol.row_value))


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('prefix')
    p.add_argument('mode', choices=['full', 'contract', 'primal'])
    p.add_argument('--solver', choices=['ipm', 'hipo', 'simplex'], default='hipo')
    p.add_argument('--time', type=float, default=150)
    p.add_argument('--threads', type=int, default=1)
    run(p.parse_args())
