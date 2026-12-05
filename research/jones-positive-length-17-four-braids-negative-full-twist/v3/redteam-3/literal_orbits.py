"""Attack the conjugacy seam without using the submitted normal-form generator.
Literal positive-Artin components, then cycles and Delta conjugations, up to length 11.
"""
from collections import Counter, defaultdict
from itertools import product

alphabet = '123'
flip = str.maketrans('123','321')

def perm_and_simple(w):
    p=list(range(4)); used=set()
    for c in w:
        i=int(c)-1
        pair=tuple(sorted(p[i:i+2]))
        if pair in used:
            return None
        used.add(pair)
        p[i],p[i+1]=p[i+1],p[i]
    return tuple(p)

SP = defaultdict(list)
for n in range(7):
    for w in map(''.join,product(alphabet,repeat=n)):
        if (p:=perm_and_simple(w)) is not None:
            SP[p].append(w)
words={w:p for p,ws in SP.items() for w in ws}
ID=words['']; D=words['123121']; assert len(SP)==24
TAU={p:words[ws[0].translate(flip)] for p,ws in SP.items()}

def ranks(sign):
    return {p:(len(ws[0]),tuple(sign*a for a in p)) for p,ws in SP.items()}

def neighbor(sign):
    rank=ranks(sign); bm={}; greedy={}
    for x,xx in SP.items():
        finishes={a[-1] for a in xx if a}
        end={a[i:] for a in xx for i in range(len(a)+1)}
        for y,yy in SP.items():
            starts={b[0] for b in yy if b}
            left={b[:i] for b in yy for i in range(len(b)+1)}
            greedy[x,y]=starts<=finishes
            bm[x,y]=max(max(rank[p],rank[TAU[p]]) for a,b in product(end,left) if (p:=words.get(a+b)) is not None)
    return rank,bm,greedy

class Component:
    def __init__(self,n): self.p=list(range(n))
    def root(self,a):
        while a!=self.p[a]:
            self.p[a]=self.p[self.p[a]]; a=self.p[a]
        return a
    def merge(self,a,b): self.p[self.root(a)]=self.root(b)

NORM=[{'':()}]
for n in range(1,12):
    ws=list(map(''.join,product(alphabet,repeat=n)))
    ix={w:i for i,w in enumerate(ws)}
    artin=Component(len(ws))
    for i,w in enumerate(ws):
        for j in range(n-1):
            if w[j:j+2]=='13':artin.merge(i,ix[w[:j]+'31'+w[j+2:]])
            r={'121':'212','232':'323'}.get(w[j:j+3])
            if r:artin.merge(i,ix[w[:j]+r+w[j+3:]])
    roots=[artin.root(i) for i in range(len(ws))]
    leading={}
    for w,i in zip(ws,roots):
        for l in range(min(n,6),0,-1):
            if w[:l] in words:
                if len(leading.get(i,''))<l:leading[i]=w[:l]
                break
    forms={}
    for w,i in zip(ws,roots):
        l=len(leading[i]);p=words.get(w[:l]);
        if p is None:continue
        g=(p,)+NORM[n-l][w[l:]]
        if i in forms: assert forms[i]==g
        forms[i]=g
    NORM.append({w:forms[i] for w,i in zip(ws,roots)})
    if n not in (7,9,11):continue
    orbit=Component(len(ws))
    for w,i in zip(ws,roots):
        orbit.merge(i,roots[ix[w[1:]+w[0]]]); orbit.merge(i,roots[ix[w.translate(flip)]])
    orbits=defaultdict(set)
    for i,g in forms.items():orbits[orbit.root(i)].add(g)
    for sign in (1,-1):
        rank,bm,greedy=neighbor(sign)
        changes, bad_greedy = Counter(),Counter()
        one_factor = 0
        examples={}
        for seqs in orbits.values():
            def residual(g):
                m=0
                for p in g:
                    if p!=D:break
                    m+=1
                return m,g[m:]
            rows=[residual(g) for g in seqs]
            max_m=max(m for m,g in rows)
            if max_m>=2:continue
            top=max(rank[g[0]] for m,g in rows if m==max_m)
            survived=False
            for m,g in rows:
                if m!=max_m or rank[g[0]]!=top:continue
                s=g[0]
                assert all(greedy[a,b] for a,b in zip(g,g[1:]))
                assert all(bm[a,b]<=top for a,b in zip(g,g[1:]))
                if len(g)==1:
                    one_factor+=1
                    survived=True  # no distinct neighboring pair at the seam
                    continue
                end=TAU[s] if m else s
                assert bm[g[-1],end]<=top
                survived=True
                if m and not greedy[g[-1],end]:
                    bad_greedy[m]+=1
                    examples.setdefault('seam_not_greedy',tuple(SP[p][0] for p in g))
                if m and bm[g[-1],s]>top:
                    changes[m]+=1
                    examples.setdefault('untwisted_seam_rejects_maximum',tuple(SP[p][0] for p in g))
            assert survived
        print(n,sign,'Artin classes',len(forms),'literal conjugate orbits',len(orbits),'singleton maxima (not in claimed lengths)',one_factor,'non-greedy seams',dict(bad_greedy),'lost maxima if untwisted',dict(changes),examples)

# Independently audit the unpruned count by inclusion-exclusion on initial atoms.
def perm(w,p=ID):
    a=list(p)
    for c in w:
        g=int(c)-1;a[g],a[g+1]=a[g+1],a[g]
    return tuple(a)

def is_knot(p):
    a=p[0]; n=1
    while a:
        n+=1;a=p[a]
    return n==4

tot=[{ID:1}]
for n in range(1,42):
    new=Counter()
    for w,sign in [('1',1),('2',1),('3',1),('13',-1),('121',-1),('232',-1),('123121',1)]:
        if n>=len(w):
            for p,value in tot[n-len(w)].items():new[perm(w,p)]+=sign*value
    assert all(v>=0 for v in new.values())
    tot.append(new)
print('Unrestricted at 41:',sum(tot[-1].values()),sum(v for p,v in tot[-1].items() if is_knot(p)))
