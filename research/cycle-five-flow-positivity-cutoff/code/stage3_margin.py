"""Fast numerical search for a strict positive primal margin in the quotient."""
import sys
import time
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

prefix = sys.argv[1]
start = time.monotonic()
typ = np.array([int(s[-1]) for s in Path(prefix + '.states').read_text().splitlines()])
B = np.load(prefix+'.quot.npy')
norm = np.linalg.norm(B,axis=1)
B /= norm[:,None]
if len(sys.argv)>2 and sys.argv[2] == 'contract':
    margin = np.where(typ[typ != 0] == 2, 1., 0.)
else:
    margin = np.ones(len(B))

def f(x):
    r = np.maximum(margin - B @ x, 0)
    return 0.5 * (r @ r), -(r @ B)

cnt = 0
def callback(x):
    global cnt
    cnt += 1
    if cnt % 40 == 0:
        v = B @ x - margin
        print(cnt, v.min(), (v < -1e-6).sum(), time.monotonic()-start, flush=True)
        np.save(prefix+'.margin-live.npy', x)
res = minimize(f, np.zeros(B.shape[1]), jac=True, method='L-BFGS-B', callback=callback,
               options={'maxiter':500, 'gtol':1e-10, 'ftol':1e-15, 'maxcor':20})
y = B @ res.x
print(res.message, res.fun, res.nit, y.min(), np.percentile(y, [0,1,5,25,50,100]))
np.savez(prefix+'.margin.npz', x=res.x, ratios=y, margin=margin, norm=norm)
