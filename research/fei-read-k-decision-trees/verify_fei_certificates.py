#!/usr/bin/env python3
"""Self-contained FEI certificates. Run with python3 -B verify_fei_moonshot.py.

The supplied C code accelerates exact integer loops only. No packages, data
files or network are needed. --pure uses the slower Python versions of those
loops. The optional C build and all temporary files stay in the working folder.
"""
import resource
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
soft, hard = resource.getrlimit(resource.RLIMIT_AS)
limit = 220 * 1024**2
if soft == resource.RLIM_INFINITY or soft > limit:
    resource.setrlimit(resource.RLIMIT_AS, (limit, hard))

import ctypes
import os
import shutil
import subprocess
import tempfile
from array import array
from fractions import Fraction as R
from itertools import product
from random import Random
from math import log2, log, sqrt

E = 1/log(2)

def eta_float(x):
    return -x*log2(x) if x>0 else 0.

def h_float(x):
    return eta_float(x)+eta_float(1-x)

def stress():
    # Exploratory numerical cross-checks. None supplies a premise to a proof.
    rng=Random(17031)
    for i in range(1,10001):
        x=i/10000
        assert h_float(x)+1e-14>=4*x*(1-x)
        assert 2*eta_float(x)<=2*E*(1-x)+1e-13
        assert 4*log2(x)+8.25+6*E<17
        assert (2*log2(1/x)-20)*x<0.05
        if x<=1/1024:
            assert x*(4.5+2*log2(1/x))<=.1
    # Relative entropy for every sign, including nearly cancelling pairs.
    def rem(x):
        if abs(x)<1.e-5:
            return x*x*(.5-x/6+x*x/12)
        return (1+x)*log(1+x)-x if x>-1 else 1.
    grid=[2.**(-j) for j in range(1,46)]+[j/258 for j in range(1,130)]
    worst=-1e30
    for p in grid:
        t=4*p*(1-p)
        for z in grid+[1-j/128 for j in range(64)]+[1-p,p]:
            for sg in (-1,1):
                dl=(1-2*p)*z+sg*sqrt(t*z*(1-z))
                assert abs(dl)<=sqrt(z)+2e-15
                kl=(p*rem(dl/p)+(1-p)*rem(-dl/(1-p)))*E
                assert kl<=z*(4*E+3+log2(1+z/t))+1e-11*z
                v=kl/z+h_float(z)/z-log2(1/t)-log2(1+t/z)
                worst=max(v,worst)
                assert v<=5*E+3+1e-10
    for _ in range(50000):
        a,b=[rng.choice([-1,1])*(1-2.**(-rng.randrange(0,51))) for _ in range(2)]
        if a==b:continue
        p=rng.choice(grid)
        m=p*a*a+(1-p)*b*b
        t=4*p*(1-p)
        B=t*(a-b)**2/4
        cap=min(abs(a)*(1-abs(a)),abs(b)*(1-abs(b)))
        extra=2*log2(1/(1-min(abs(a),abs(b)))) if a*b>0 else 0
        assert log2(1+t*m/B)<=log2(17)+log2(1+8*t*cap/B)+extra+1e-12
        if a*b>0:
            # Remove affine and constant terms of the potential about the
            # nearer endpoint. Test its Jensen gap at non-tiny distances.
            def phi(x):
                return .5*eta_float((1-abs(x))**2)/2+.75*E*(1-abs(x))**2
            g=p*phi(a)+(1-p)*phi(b)-phi(p*a+(1-p)*b)
            assert 4*g>=extra*B-1e-14,(g,extra*B,p,a,b)
    print("Scalar stress checks passed. Largest rotation remainder",round(worst,6))

def bent_tests():
    # Exact Walsh numerators, with denominator M for both child functions.
    for j in range(1,9):
        A=1<<j
        M=A*A
        r=[1-2*(((x&(x>>j))&(A-1)).bit_count()%2) for x in range(M)]
        w=1
        while w<M:
            for a in range(0,M,2*w):
                for i in range(a,a+w):
                    r[i],r[i+w]=r[i]+r[i+w],r[i]-r[i+w]
            w*=2
        assert all(abs(v)==A for v in r)
        assert sum((v-2)**2 for v in r)==M*M
        assert sum(v*(v-2) for v in r)==M*(M-2)
        assert all((v*v+(v-2)**2)*2>=M for v in r)
        assert 2*M<=2**M
    print("Exact balanced pairs through M = 65536 passed")

# Raw biased coefficients b[S] = E[f prod (X_i-E X_i)/var(X_i)].
# Normalized coefficient squares equal b[S]^2 times the variance product.
def product_tests():
    rng=Random(77)
    def analyze(n,probs,labels):
        B=[4*p*(1-p) for p in probs]
        ts=[R(1)]
        for t in B:
            ts += [x*t for x in ts]
        counts=[0]*n
        def rec(depth,idx):
            if depth==n:
                return {0:R(labels[idx])},R(0),0.,R(0),R(0)
            r=depth
            counts[r]+=1
            p=probs[r]
            X,jx,hx,cx,dx=rec(r+1,idx*2+1)
            Y,jy,hy,cy,dy=rec(r+1,idx*2)
            v={}
            inc=0.
            split=R(0)
            for s in X.keys()|Y.keys():
                x=X.get(s,0)
                y=Y.get(s,0)
                v[s]=p*x+(1-p)*y
                v[s|(1<<r)]=(x-y)/2
                if s:
                    m=(p*x*x+(1-p)*y*y)*ts[s]
                    b=(x-y)**2*ts[s]*B[r]/4
                    if m:
                        z=b/m
                        l=p*x*x*ts[s]/m
                        kl=-h_float(l)-float(l)*log2(p)-float(1-l)*log2(1-p)
                        inc+=float(m)*(kl+h_float(z))-float(b)*log2(1/B[r])
                        split+=b
            w={s:x*x*ts[s] for s,x in v.items()}
            assert sum(w.values())==1
            J=sum(x*s.bit_count() for s,x in w.items())
            V=1-w[0]
            I=[sum(x for s,x in w.items() if s>>i&1) for i in range(n)]
            A=[I[i]-w.get(1<<i,0) for i in range(n)]
            assert J==p*jx+(1-p)*jy+I[r]
            assert I[r]==w[1<<r]+split
            assert sum(A)<=2*(J-V)
            H=sum(eta_float(x)-float(x)*log2(1/ts[s]) for s,x in w.items() if s)
            inc+=eta_float(w[1<<r])-float(w[1<<r])*log2(1/B[r])
            assert abs(H-(float(p)*hx+float(1-p)*hy+inc))<1e-11
            cost=p*cx+(1-p)*cy
            for i in range(r+1,n):
                def der(g):
                    return sum(x*x*ts[s] for s,x in g.items() if s>>i&1 and s!=1<<i)
                a,b=der(X),der(Y)
                assert A[i]==p*a+(1-p)*b+w[(1<<i)|(1<<r)]
                cost+=B[r]*min(a,b)
            bound=sum((i-r)*A[i] for i in range(r,n))
            assert cost<=bound
            assert H<=(26+log2(1+24*(n-r-1)))*float(J-V)+1e-12
            return v,J,H,cost,bound
        v,J,hp,c,b=rec(0,0)
        # Compare with an independent expectation on the truth table.
        for s in range(1<<n):
            z=0
            for x,f in enumerate(labels):
                u=R(f)
                for i,p in enumerate(probs):
                    pos=x>>(n-1-i)&1
                    u*= (R(1 if pos else -1,2) if s>>i&1 else p if pos else 1-p)
                z+=u
            assert z==v[s]
    for ps in ((R(1,2),)*3,(R(1,37),R(1,4),R(53,54))):
        for labels in product((-1,1),repeat=8):
            analyze(3,ps,labels)
    for _ in range(32):
        analyze(4,[R(rng.randrange(1,127),127) for _ in range(4)],
                [rng.choice([1,-1]) for _ in range(16)])
    print("Exact product spectra, derivative flows and numerical entropy tests passed")

def extras():
    # The derivative potential, the small-bias strip and the extremal AND.
    def psi(z):
        d=1-abs(z)
        return E*(abs(z)-.75+.75*d*d)+.25*eta_float(d*d)
    for i in range(1,10001):
        x=i/10000
        assert abs(psi(-x)-psi(x))<1e-14
        for b in (x,1,(1+x)/2):
            assert b*psi(1)-psi(x)<=.75*E*(b-x*x)+1e-14
        assert eta_float(x)<=(1-x)*E+1e-14
        assert 2*eta_float(x)<=2*E*(1-x)+1e-14
        if x<1:
            w=4*x*(1-x)
            assert abs((log2(1/x)+h_float(x))/(1-x)+log2(w)-
                       (2+2*eta_float(x)/(1-x)))<1e-10
    for j in range(1,43):
        p=1-R(1,1<<j)
        t=4*p*(1-p)
        weights=((2*p*p-1)**2,t*p*p,t*p*p,t*t/4)
        assert sum(weights)==1
        assert sum(weights[1:])+weights[3]-(1-weights[0])==t*t/4
        ratio=2+4*float(p/(1-p))*(-log(float(p)))*E
        assert ratio<2+4*E
    assert 13*E+3+log2(17)<26
    # A balanced read-once replacement, direct exact transform.
    vec=[]
    for r,a,b,c,d in product((-1,1), repeat=5):
        vec.append((1 if a==b==1 else -1) if r==1 else
                   (-1 if c==d==1 else 1))
    w=1
    while w<32:
        for i in range(32):
            if i&w==0:vec[i],vec[i+w]=vec[i]+vec[i+w],vec[i]-vec[i+w]
        w*=2
    assert vec[0]==0 and sum(x*x for x in vec)==1024
    assert sum(x*x*i.bit_count() for i,x in enumerate(vec))==1664
    assert sorted(abs(x) for x in vec if x)==[8]*12+[16]
    assert sum(x*x*(10-2*(abs(x).bit_length()-1)) for x in vec if x)==3584
    # Small grid chains, all nonzero policies. Compare the variance
    # recursions with direct finite linear systems via exact Gauss elimination.
    def inverse4(matrix):
        v=[list(row)+[R(i==j) for j in range(4)] for i,row in enumerate(matrix)]
        for i in range(4):
            q=v[i][i]
            assert q
            v[i]=[x/q for x in v[i]]
            for j in range(4):
                if i!=j:
                    v[j]=[x-v[j][i]*y for x,y in zip(v[j],v[i])]
        return [r[4:] for r in v]
    for policy in product(*[range(1,5-i) for i in range(4)]):
        P=[[R(int(j==i+d)+int(j==abs(i-d)),2) for j in range(4)]
           for i,d in enumerate(policy)]
        A=inverse4([[R(i==j)-p for j,p in enumerate(row)] for i,row in enumerate(P)])
        for i,row in enumerate(A):
            assert min(row)>=0 and sum(row)<=16
            assert sum(x*d*d for x,d in zip(row,policy))==16-i*i
            for j in range(4):
                assert row[j]-sum(P[i][k]*A[k][j] for k in range(4))==int(i==j)
    print("AND limit, replacement and all mesh 1/4 absorbing policies passed")

def structural_tests():
    # Tight list bound, martingale coupling and dyadic action clipping.
    for n in (4,8,16,32,64):
        for i in range(-n,n+1):
            t=n-abs(i)
            j=i
            cost=R(0)
            power=1
            while abs(j)<n:
                cost+=R(n-abs(j),power)
                j=2*j-(n if j>=0 else -n)
                power*=2
            if t:
                k=0
                while (t<<k)<n:k+=1
                assert cost<=(k+2)*t
            for other in range(-n,n+1):
                for d in range(t+1):
                    dp=min(d,n-abs(other))
                    assert 0<=d-dp<=abs(i-other)
                    assert abs(i-other+d-dp)+abs(i-other-d+dp)==2*abs(i-other)
    for m in range(21,101):
        L=400*m*(m+1)*(m+9)
        assert 13*L+10*(m+1)<=6000*(m+9)**3
    assert 999>2*20*(R(1000,693)+20)
    # Check entropy/influence by deepest query, independent of (1).
    rng=Random(169)
    for _ in range(300):
        rows=[]
        def build(l):
            if l==7 or (l>1 and rng.randrange(4)==0):
                return R(rng.choice([-1,1])),R(0),0.
            x,i,h=build(l+1)
            y,j,g=build(l+1)
            s=(x+y)/2
            d=(x-y)/2
            rows.append((l,d*d,1-s*s))
            return s,(i+j+1-x*y)/2,(h+g)/2+eta_float(d*d)+float(2-x*x-y*y)
        s,inf,ent=build(0)
        assert sum(d2/(1<<l) for l,d2,v in rows)==1-s*s
        assert sum(v/(1<<l) for l,d2,v in rows)==2*inf-1+s*s
        assert sum(d2*(2+l)/(2<<l) for l,d2,v in rows)==inf
        assert abs(sum((eta_float(d2)+2*l*float(d2))/(1<<l)
                       for l,d2,v in rows)-ent)<1e-11
    # Match the diagonal interpolation identity for arbitrary weights.
    for a,b,c in product(range(-2,3),repeat=3):
        for i in range(9):
            for j in range(9-i):
                interpolated=8*b+max(i-j,0)*(a-b)+max(j-i,0)*(c-b)
                assert i*a+j*c+(8-i-j)*b-interpolated==min(i,j)*(a+c-2*b)
    print("Clipping, list cost, deepest-query sums and triangle identity passed")

def composition_tests():
    # Direct transform from the truth table, without decision tree recursion.
    def spectrum(tab,ps):
        n=len(ps)
        ts=[R(1)]
        for p in ps:ts+=[v*4*p*(1-p) for v in ts]
        coeff=[]
        for s in range(1<<n):
            v=0
            for x,y in enumerate(tab):
                w=R(y)
                for i,p in enumerate(ps):
                    pos=(x>>i)&1
                    w*=R(1 if pos else -1,2) if s>>i&1 else p if pos else 1-p
                v+=w
            coeff.append(v)
        w=[c*c*t for c,t in zip(coeff,ts)]
        assert sum(w)==1
        H=sum(float(x)*log2(t/x) for x,t in zip(w[1:],ts[1:]) if x)
        J=[sum(x for s,x in enumerate(w) if (s>>i)&1) for i in range(n)]
        return coeff[0],1-w[0],sum(J)-1+w[0],H,J,w
    rng=Random(44)
    tabs=list(product((-1,1),repeat=4))
    for k in range(64):
        ps=[R(rng.randrange(1,63),63) for i in range(4)]
        blocks=[rng.choice(tabs[1:-1]) for _ in range(2)]
        base=[spectrum(b,ps[2*i:2*i+2]) for i,b in enumerate(blocks)]
        F=tabs[k%16]
        outer=spectrum(F,[(s[0]+1)/2 for s in base])
        tab=[F[int(blocks[0][i%4]>0)+2*int(blocks[1][i//4]>0)] for i in range(16)]
        f=spectrum(tab,ps)
        for mask,weight in enumerate(f[5]):
            idx=0
            mul=R(1)
            for i,g in enumerate(base):
                u=(mask>>(2*i))&3
                if u:
                    mul*=g[5][u]/g[1]
                    idx|=1<<i
            assert weight==mul*outer[5][idx]
        assert f[2]==outer[2]+sum(x*g[2]/g[1] for x,g in zip(outer[4],base))
        assert abs(f[3]-outer[3]-sum(float(x/g[1])*g[3] for x,g in zip(outer[4],base)))<1e-11
    print("Disjoint composition by direct product transforms passed")

# Q units per bit, H units per squared mesh interval. The floating point
# diagnostics above do not feed the certificate below.
N = 1 << 21
Q = 1 << 58
H = Q // N // N
D = 10**13
CL = 42491015205754
CU = 42491015205999
START = 2026369

def table():
    """Each entry is within 2 integer units of Q eta((i/N)^2)."""
    T = 1 << 88
    # Outward error bounds used in the report.
    assert 2*T*9 < 53*8*3**53
    assert 2*T*4096**2 < 5*7*(4096**2-1)*4096**7
    assert 2*Q*160 < T

    def scaled_ln(a,b):
        v=0
        m,n=a-b,a+b
        x,y=m,n
        for j in range(26):
            v+=(2*x*T)//((2*j+1)*y)
            x*=m*m
            y*=n*n
        return v

    ln2=scaled_ln(2,1)
    assert 693*T<1000*ln2 and 1000*(ln2+27)<694*T
    base=[scaled_ln(i,2048) for i in range(2048,4096)]

    def eta(i):
        if i==0 or i==N:
            return 0
        shift=21-i.bit_length()
        x=i<<shift
        m=x>>9
        a,b=x-m*512,x+m*512
        a2,b2=a*a,b*b
        lo=(base[m-2048]+(2*a*T)//b+(2*a*a2*T)//(3*b*b2)
            +(2*a*a2*a2*T)//(5*b*b2*b2))
        return 2*i*i*H*((1+shift)*ln2-lo)//ln2
    t=array('q',map(eta,range(N+1)))
    assert min(t)>=0 and max(t)<Q
    for m in range(22):
        assert t[1<<m]==2*(21-m)*H*(1<<(2*m))
    # Rational checks for the scalar constants in the proofs.
    assert 2*(4*D+CU)*693+12000*D<34*693*D
    assert 13*1000*10+72*693<260*693 and 17**10<2**42
    return t

def generate(t):
    f,e,fl,el=[array('q',[0])*(N+1) for _ in range(4)]
    for i,ti in enumerate(t):
        x=i*i*H
        f[i]=(CU+4*D)*x//(2*D)-ti-2
        fl[i]=(CL+4*D)*x//(2*D)-ti+3
        e[i]=(CU-4*D)*(Q-x)//(2*D)
        el[i]=(CL-4*D)*(Q-x)//(2*D)+1
    assert -2*Q<min(f)<=max(f)<5*Q and 0<=min(e)<=max(e)<Q
    assert -2*Q<min(fl)<=max(fl)<5*Q and 0<=min(el)<=max(el)<Q
    return f,e,fl,el

def pad(i):
    return 5*H+3*H*N//(4*max(N-i,128))+H//16

def sweep(n,u,p,e,f,upper):
    step=N//n
    for _ in range(2000):
        mx=0
        for i in range(n-1,-1,-1):
            d=p[i]
            assert 1<=d<=n-i
            a=e[i*step]+f[d*step]+((u[i+d]+u[abs(i-d)]+upper)>>1)
            a+=H//128 if upper else -pad(i*step)
            assert 0<=a<4*Q
            mx=max(mx,abs(a-u[i]))
            u[i]=a
        if mx<=H//512:
            return
    raise AssertionError("policy evaluation")

def propose(u,p,e,f):
    """The search is heuristic. The independent all-split test is mandatory."""
    n=64
    while n<=N:
        step=N//n
        old=p[:n//2+1]
        if n==64:
            for i in range(n):
                p[i]=min(n-i,n//4)
        else:
            for i in range(n,-1,-1):
                p[i]=min(n-i,2*old[i//2])
                u[i]=(u[i//2]+u[(i+1)//2])//2
        for _ in range(24):
            sweep(n,u,p,e,f,0)
            changes=0
            for i in range(n):
                m=1<<63
                centers=[p[i]]
                if n>256:
                    centers.extend(2*old[k] for k in range(max(0,i//2-2),min(i//2+2,n//2-1)+1))
                radius=n if n<=256 else 6
                for center in centers:
                    for d in range(max(1,center-radius),min(n-i,center+radius)+1):
                        z=f[d*step]+((u[i+d]+u[abs(i-d)])>>1)
                        if z<m:
                            m,best=z,d
                if f[(n-i)*step]+(u[abs(2*i-n)]>>1)<m:
                    best=n-i
                if best!=p[i]:
                    changes+=1
                    p[i]=best
            if not changes:
                break
        if changes:
            sweep(n,u,p,e,f,0)
        n*=2

def check(u,f,e,k,p):
    """Check all integer actions via one-dimensional curvature bounds."""
    fails=visits=0
    for i in range(N):
        def val(d):
            return f[d]+((u[i+d]+u[abs(i-d)])>>1)

        def interval(a,b,x,y):
            nonlocal fails,visits
            if b-a<=1 or min(x,y)*8>=(17+k[i+b])*H*(b-a)**2:
                return
            d=(a+b)//2
            t=val(d)-need
            visits+=1
            if t<0:
                fails+=1
                if val(d)<val(p[i]):
                    p[i]=d
            interval(a,d,x,t)
            interval(d,b,t,y)

        for a,b,extra in ((0,min(N//2,N-i),pad(i)-H//16+1),
                          (N//2+1,N-i,20000*H)):
            if a>b:
                continue
            need=u[i]-e[i]+extra
            x,y=val(a)-need,val(b)-need
            if min(x,y)<0:
                fails+=1
                if x<0 and a>0:p[i]=a
                if y<0:p[i]=b
            interval(a,b,x,y)
    print("Bisections",visits,"deficits",fails,flush=True)
    return fails

# Optional direct translation of the three integer loops above.
KERNEL = r'''
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <assert.h>
typedef int64_t Z;
enum {N=1<<21};
#define Q (INT64_C(1)<<58)
#define H (Q/N/N)
static Z pad(int i) {
 return 5*H + (3*H*N)/(4*(N-i<128?128:N-i)) + H/16;
}
static inline Z val(const Z *u,const Z *f,int i,int d) {
 return f[d]+((u[i+d]+u[abs(i-d)])>>1);
}
int sweep(int n,Z *u, const int *p,const Z *e,const Z *f, int upper){
 int step=N/n;
 for(int k=0;k<2000;k++){
  Z mx=0;
  for(int i=n-1;i>=0;i--){
   int d=p[i]; assert(1<=d && d<=n-i);
   Z a=e[i*step]+f[d*step]+((u[i+d]+u[abs(i-d)]+upper)>>1);
   a+=upper?H/128:-pad(i*step);
   assert(a>=0 && a<4*Q);
   Z delta=llabs(u[i]-a);
   u[i]=a;
   if(delta>mx)mx=delta;
  }
  if(mx<=H/512)return k+1;
 }
 abort();
}
void propose(Z *u,int *p,const Z *e,const Z *f){
 int *old=calloc(N/2+1,sizeof(int)); assert(old);
 for(int n=64;n<=N;n*=2){
  int step=N/n;
  if(n==64){
   for(int i=0;i<n;i++)p[i]=n-i<n/4?n-i:n/4;
  } else {
   for(int i=0;i<=n/2;i++)old[i]=p[i];
   for(int i=n;i>=0;i--){
    p[i]=2*old[i/2];if(p[i]>n-i)p[i]=n-i;
    u[i]=(u[i/2]+u[(i+1)/2])/2;
   }
  }
  int iter=0,steps=0,changes=0;
  for(;iter<24;iter++){
   steps+=sweep(n,u,p,e,f,0);
   changes=0;
   for(int i=0;i<n;i++){
     Z m=INT64_MAX; int best=0;
     int a=i/2>1?i/2-2:0,b=i/2+2<n/2?i/2+2:n/2-1;
     for(int k=a-1;k<=b;k++){
       int center=k<a?p[i]:2*old[k],r=n<=256?n:6;
       int start=center-r<1?1:center-r,stop=center+r<n-i?center+r:n-i;
       for(int d=start;d<=stop;d++){
         Z x=f[d*step]+((u[i+d]+u[abs(i-d)])>>1);
         if(x<m){m=x;best=d;}
       }
       if(n<=256)break;
     }
     if(f[(n-i)*step]+(u[abs(2*i-n)]>>1)<m)best=n-i;
     if(best!=p[i]){p[i]=best;changes++;}
   }
   if(!changes)break;
  }
  if(changes)steps+=sweep(n,u,p,e,f,0);
  if(n==N) printf("Grid %d policy steps %d sweeps %d changes %d\n",n,iter,steps,changes);
  fflush(stdout);
 }
 free(old);
}
static uint64_t visits;
static int fails;
static void check_range(int i,int a,int b,Z x,Z y,const Z *u, const Z *f, const int *k,int *p,Z need) {
 // endpoint lower slacks x,y. All interior integer points remain to be checked.
 if(b-a<=1)return;
 int w=b-a;
 Z c=17+k[i+b];
 if((__int128)(x<y?x:y)*8>=(__int128)c*H*w*w)return;
 int d=(a+b)/2;
 Z t=val(u,f,i,d)-need;
 visits++;
 if(t<0){
  if(fails<100000000)fails++;
  if(val(u,f,i,d)<val(u,f,i,p[i]))p[i]=d;
 }
 check_range(i,a,d,x,t,u,f,k,p,need);
 check_range(i,d,b,t,y,u,f,k,p,need);
}
int check(const Z *u,const Z *f,const Z *e,const int *k,int *p){
 visits=fails=0;
 for(int i=0;i<N;i++){
   for(int j=0;j<2;j++){
    int a=j?N/2+1:0,b=j||N-i<N/2?N-i:N/2;
    if(a>b)continue;
    Z need=u[i]-e[i]+(j?20000*H:pad(i)-H/16+1);
    Z x=val(u,f,i,a)-need,y=val(u,f,i,b)-need;
    if(x<0||y<0){
     if(fails<100000000)fails++;
     if(x<0&&a>0)p[i]=a;
     if(y<0)p[i]=b;
    }
    check_range(i,a,b,x,y,u,f,k,p,need);
   }
 }
 printf("Range check %llu bisections, %d deficits\n",(unsigned long long)visits,fails);fflush(stdout);
 return fails;
}
'''
def routines():
    cc=shutil.which("cc")
    if "--pure" in sys.argv or cc is None:
        print("Using pure Python loops. This mode is slower.",flush=True)
        return propose,sweep,check
    with tempfile.TemporaryDirectory(dir=os.getcwd()) as tmp:
        path=os.path.join(tmp,"integer.so")
        env=dict(os.environ,TMPDIR=tmp,TEMP=tmp,TMP=tmp)
        subprocess.run([cc,"-std=gnu11","-O3","-shared","-fPIC","-x","c","-",
                        "-o",path],env=env,input=KERNEL,text=True,check=True)
        lib=ctypes.CDLL(path)
    assert array("i").itemsize==4 and array("q").itemsize==8
    I,V=ctypes.c_int,ctypes.c_void_p
    def wrap(fun,types,out):
        fun.argtypes=types
        fun.restype=out
        def call(*args):
            return fun(*(a.buffer_info()[0] if isinstance(a,array) else a for a in args))
        return call
    return (wrap(lib.propose,[V]*4,None),wrap(lib.sweep,[I,V,V,V,V,I],I),
            wrap(lib.check,[V]*5,I))

def curvature(u):
    k=array('i',[0])*(N+1)
    for i in range(N):
        cur=(u[abs(i-1)]+u[i+1]-2*u[i]+H-1)//H
        k[i]=max(k[i-1],cur)
        assert k[i]<=11+3*N//max(128,N-i+1)
    k[N]=k[N-1]
    assert k[N//2+1]<=14 and k[N]<=50000
    return k

def certify():
    proposal,iterate,all_splits=routines()
    t=table()
    f,e,fl,el=generate(t)
    u=array('q',[0])*(N+1)
    u[:64]=array('q',[Q]*64)
    p=array('i',[0])*(N+1)
    print("Generating a dyadic policy and a linear interpolant",flush=True)
    proposal(u,p,e,f)
    for trial in range(10):
        assert u[N]==0 and 0<=min(u)<=max(u)<4*Q
        assert all(min(N-i,N//8)<=d<=N-i for i,d in enumerate(p))
        k=curvature(u)
        print("Checking candidate",trial+1,flush=True)
        if all_splits(u,f,e,k,p)==0:
            if "--cross-check" in sys.argv and all_splits is not check:
                print("Repeating coverage with Python integers",flush=True)
                assert check(u,f,e,k,p)==0
            break
        assert all(1<=p[i]<=N-i for i in range(N))
        iterate(N,u,p,e,f,0)
    else:
        raise AssertionError("no certified policy")
    # Last diagonal has only one endpoint with positive slack.
    assert 2*(pad(N-1)-H//16)>=(18+k[N-1])*H
    assert 2*(e[N-1]+f[1]+u[N-2]//2-u[N-1])>=(18+k[N-1])*H
    margin,index=min((u[i]-t[i]-2,i) for i in range(N))
    assert 2*margin>=3*H
    assert u[N-1]-t[N-1]-2>=5*H
    print("Upper certificate passed. Floor margin in integer units",margin,
          "at",index,"curvature caps",k[N//2+1],k[N],flush=True)

    # Reuse the buffer as a supersolution for the particular policy only.
    iterate(N,u,p,el,fl,1)
    assert u[N]==0 and min(u)>=0
    slack=min(u[i]-el[i]-fl[p[i]]-((u[i+p[i]]+u[abs(i-p[i])]+1)//2)
              for i in range(N))
    assert slack>=0
    margin=t[START]-2-u[START]
    assert margin*(1<<60)>110*Q
    assert 2**256*255**256<256**256*2**255
    assert CL//1000==CU//1000==42491015205
    assert (CL+500)//1000==(CU+500)//1000==42491015206
    print("Lower certificate passed. Policy slack",slack,"root margin",margin)
    i=START
    for _ in range(4):
        print("State",i,"step",p[i],"denominator",N)
        i=abs(i-p[i])
    print("Certified open interval with numerators",CL,CU,"denominator",D)

if __name__=="__main__":
    stress()
    bent_tests()
    product_tests()
    extras()
    structural_tests()
    composition_tests()
    certify()
    print("All checks passed. Peak RSS (Linux KiB)",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
