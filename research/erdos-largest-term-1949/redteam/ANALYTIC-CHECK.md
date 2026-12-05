# Independent power-sum check

Write L=log 2 and F_m(n)=sum_{1<=j<m}(1-j/m)^n. It decreases strictly in n. The test below derives a coarser version of the primary source's large-m estimate directly (readable proof, not a Lean certificate), and tests small m independently of the source. The power-sum expansion resembles §5 of arXiv:2610.39315v2 but neither of its quoted theorems is an assumption in the independent test.

## Small m, integer exponents

The first inequality implies n>L(m-2) because log(1+1/(m-2))<1/(m-2). Starting at floor(L_low(m-2))+1, increment n until the first inequality holds, using strict atanh endpoints and direct integer exponentiation in the ambiguous case. For each 3<=m<100000, show F_m(n)<=1 at this least n, which excludes every larger n as well. For m<10 compare integer powers exactly. Otherwise n/m>(4/5)L>11/20, and e^(11/20)>5/3 (already from its quadratic Taylor polynomial). Thus the terms after J are bounded by the geometric tail (3/5)^(J+1)/(1-3/5), or zero if J=m-1. Sum the first J powers on a binary fixed-point scale, rounding strictly upward or exactly at every positive multiply and when converting each base; monotonicity ensures a rigorous upper bound. The code must abort if the bound does not suffice.

## Large m, real exponents

Let m>=100000, d=m((m-3/2)L-n) with |d|<=1, lambda=n/m, a=L-lambda=A/m+d/m^2, A=3L/2. In this range 0<a<1.06/m and 0<lambda<0.7. Also e^(-lambda)=(1/2)e^a<0.501 via e^a<=1/(1-a). Write Q_r(v)=sum_{j>=1} j^r e^(-vj). For lambda<=v<=L, bound Q_r(v) above by V_r=sum j^r (501/1000)^j. The moments at a rational z are obtained by translating j->j+1: V_0=z/(1-z), V_r=V_0(1+sum_{k<r} binom(r,k)V_k) for r>=1. At z=1/2 the first moments Q_0(L),...,Q_5(L) are 1,2,6,26,150,1082.

Set x=lambda*j^2/(2m), y=lambda*j^3/(3m^2), and P_j=1-x-y+x^2/2. For all 1<=j<m, the log series and quadratic upper Taylor bound for exp(-s), s>=0, give (1-j/m)^n <= e^(-lambda*j)(P_j+xy+y^2/2). The full polynomial P_j+xy+y^2/2=1-(x+y)+(x+y)^2/2 is positive, so its upper sum extends to all positive j. For j<=m/2 the remaining exponent beyond lambda*j+x+y is between 0 and z=lambda*j^4/(2m^3), and x+y+z<2x. The cubic lower Taylor bound for exp(-s) gives (1-j/m)^n >= e^(-lambda*j)(P_j-z-(2x)^3/6). To extend the lower approximation with P_j to infinite j, pay a tail <1/m^3: |P_j|<=2j^4, j^4<=(5/4)^j for j>=200 (base and ratio), and (501/1000)(5/4)<3/4. The sum is therefore at most 8(3/4)^floor(m/2); multiplied by m^3 this is <1 at both starting parities m=100000,100001 and decreases along each parity. The code bounds both starting parities with 8(100002)^3(3/4)^50000 and the two-step ratio.

Thus for Phi=Q_0(lambda)-(lambda/(2m))Q_2(lambda)+psi(lambda)/m^2, psi(v)=v^2 Q_4(v)/8 - v Q_3(v)/3, the upper error coefficient for m^3(F_m(n)-Phi) is at most 0.7^2 V_5/6 + 0.7^2 V_6/(18*100000) and the negative one's magnitude is at most 0.7 V_4/2 + 0.7^3 V_6/6 + 1.

Use Taylor expansions Q_0(lambda)=1+2a+3a^2+r0, Q_2(lambda)=6+26a+r2 with 0<=r0<=V_3 a^3/6 and 0<=r2<=V_4 a^2/2. Write psi(lambda)=psi(L)+r3, with |r3|<=P*a where P=7(0.7)V_4/12+0.7^2 V_5/8+V_3/3, from differentiating. Substitute: Phi-1 = 2a+3a^2-3L/m-(13L-3)a/m+13a^2/m+psi(L)/m^2+r0-lambda*r2/(2m)+r3/m^2. The first order vanishes and the second order is D/m^2, D=2(d-L(25/12-3L)); the remaining terms are d(3-4L)/m^3+3d^2/m^4+13a^2/m+r0-lambda*r2/(2m)+r3/m^2. The resulting positive and negative error coefficients are bounded by the code's `t_upper`, `t_lower`, using |3-4L|<1 and a<1.06/m. Combining the two bounds gives the strict interval

    m*D - 1000 < m^3(F_m(n)-1) < m*D + 300.

The constants are checked by integer/rational arithmetic; no decimal or floating-point calculations classify cases. With d=0 the upper endpoint is negative at m>=100000: 2L(25/12-3L)*100000>300. Thus F_m((m-3/2)L)<1, forcing n<(m-3/2)L for any qualifying pair. On the finite list left by the first-inequality filter the code certifies 0<d<1 and determines the sign using the displayed interval. No boundary sign is inferred from equality to a rounded approximation.
