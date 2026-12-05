# Independent centralizer/commuting-pair counts, not conjugacy-orbit enumeration.
from itertools import product
from math import isqrt, gcd


def k(moduli, d, action):
    entries=list(product(*(range(n) for n in moduli),range(d)))
    def mul(x,y):
        z=action(x[-1],y[:-1]); return (*((a+b)%m for a,b,m in zip(x,z,moduli)),(x[-1]+y[-1])%d)
    c=sum(mul(x,y)==mul(y,x) for x in entries for y in entries)
    assert c%len(entries)==0
    return c//len(entries)


def scalar(moduli, u):
    return lambda h,x: [pow(a,h,n)*b for n,a,b in zip(moduli,u,x)]


def prime(n):
    return n>1 and all(n%i for i in range(2,isqrt(n)+1))

for moduli,d,u,want in [((7,),3,(2,),5),((19,),3,(7,),9),((19,3),3,(7,1),27),
                       ((13,3),3,(3,1),21),((7,19),9,(2,4),29)]:
    assert all(pow(a,d,n)==1 for n,a in zip(moduli,u))
    got=k(moduli,d,scalar(moduli,u)); print(moduli,d,u,got)
    assert got==want
assert k((3,3),3,lambda h,x: (x[0]+h*x[1],x[1]))==11
assert 100000001==17*5882353
n,u=75551929,45230524
assert n==31*2437159 and prime(31) and prime(2437159)
assert prime(25183979) and prime(1049) and prime(26416893571)
assert pow(u,3,n)==1 and all(gcd(pow(u,i,n)-1,n)==1 for i in (1,2))
assert not any(prime(1+i*(21-i)) for i in range(3,21,2) if prime(i))
print('modular, inclusive endpoint, frontier, and 21 controls passed')
