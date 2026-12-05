"""Independent sequential cardinality/SAT spot audit of the 33-row overlap lemma.
No imports from the campaign generators. Default uses direct maximality clauses,
not avoiding tops. Optional --stairs adds the on-paper necessary constraints.
"""
from itertools import combinations, product
from pathlib import Path
from argparse import ArgumentParser

class Formula:
    def __init__(self, masks):
        self.next=masks
        self.rows=[]
        self.true=self.aux(); self.false=-self.true
        self.emit(self.true)
    def aux(self):
        self.next+=1
        return self.next
    def emit(self,*xs):
        self.rows.append(xs)
    def at_least(self, inputs, k):
        prev=[self.true]+[self.false]*k
        for i,x in enumerate(inputs,1):
            curr=[self.true]
            for j in range(1,min(k,i)+1):
                g=self.aux()
                # g <=> prev[j] or (x and prev[j-1])
                p,q=prev[j],prev[j-1]
                self.emit(-p,g); self.emit(-x,-q,g)
                self.emit(-g,p,x); self.emit(-g,p,q)
                curr.append(g)
            prev=curr+[self.false]*(k+1-len(curr))
        return prev
    def equal_num(self, inputs, k):
        outs=self.at_least(inputs,k+1)
        self.emit(outs[k]); self.emit(-outs[k+1])
    def write(self,p):
        with p.open('w') as w:
            print(f'p cnf {self.next} {len(self.rows)}',file=w)
            for row in self.rows: print(*row,0,file=w)

def generate(d,b,j,stairs=False,coupled=True,pin=None):
    masks=range(1<<d); V=lambda z:z+1
    labs=range(d)
    has=lambda m,i:bool(m & (1<<i))
    f=Formula(len(masks))
    f.emit(V(0)); f.emit(V(max(masks)))
    for s,t in combinations(masks,2):
        if (s|t) not in (s,t): f.emit(-V(s),-V(t),V(s|t))
    for i,k in combinations(labs,2):
        f.emit(*(V(m) for m in masks if has(m,i)!=has(m,k)))
    for i,k in product((0,1),labs):
        if i!=k: f.emit(*(V(m) for m in masks if has(m,i) and not has(m,k)))
    for tagbits,sz in enumerate([16-b,17-j,b,j]):
        f.equal_num([V(m) for m in masks if m%4==tagbits],sz)
    outs=[f.at_least([V(m) for m in masks if has(m,i)],18) for i in labs]
    for o in outs: f.emit(-o[18])
    for i in range(2,d):
        loc=f.at_least([V(m) for m in masks if has(m,i) and not has(m,0)],b+1)
        f.emit(-loc[b+1])
        if i+1<d:
            for n in range(1,18): f.emit(-outs[i][n],outs[i+1][n])
    if coupled:
        for i,k in combinations(labs,2):
            both=f.at_least([V(m) for m in masks if has(m,i) and has(m,k)],10)
            f.emit(-outs[i][17],-outs[k][17],both[10])
    if stairs:
        for i in labs:
            wanted={k for k in (0,1) if k!=i} | (set(range(i+1,d)) if i>=2 else set())
            tops=[a for a in masks if not has(a,i) and all(has(a,k) for k in wanted)]
            for m in masks:
                if not has(m,i): f.emit(-V(m),*(V(a) for a in tops if m|a==a))
    if pin is not None:
        for m in masks: f.emit(V(m) if m in pin else -V(m))
    return f

if __name__=='__main__':
    p=ArgumentParser(); p.add_argument('out',type=Path); p.add_argument('--stairs',action='store_true')
    a=p.parse_args(); a.out.mkdir(exist_ok=False)
    cases=[]
    # Iterate only integer layer sizes; case restrictions do not use the author loops.
    for d,b,j in product((6,7),range(8,17),range(17)):
        if j>=d-1 and j+b<=16:
            cases.append((d,b,j))
            generate(d,b,j,a.stairs).write(a.out/f'r{d}-b{b}-j{j}.cnf')
    assert len(cases)==16
    control={m for m in range(64) if m&4==0}|{63}
    for with_overlap in (False,True):
        generate(6,8,9,a.stairs,with_overlap,control).write(a.out/f'plant-{int(with_overlap)}.cnf')
