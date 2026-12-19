"""Finite parameter certificate for the simultaneous star construction."""
from math import isqrt
from collections import Counter
assert __debug__

def moment_bound(w,z):
    return (w+isqrt(w*w+4*w*z))//2

def certify(d,j,s):
    m=d-1
    t=p=m//2
    b=j+1-s
    L=(s*m+p-4)//(p-3)
    assert L>=s and s*m<=L*(p-3)
    rows,cap=(d-2,d) if b==d else (j,b)
    discard=0
    degrees=[]
    for a in range(1,rows+1):
        U=moment_bound(d-a,rows*cap//2)
        assert U*(U-(d-a)) <= (d-a)*(rows*cap//2) < (U+1)*(U+1-(d-a))
        discard=max(discard,a*t+U)
        number=rows*t-rows*cap//a
        degrees.extend([rows*t-cap-discard]*max(0,number-len(degrees)))
        if len(degrees)>=2*L and degrees[2*L-2]+degrees[2*L-1]>=2*L:
            return 'low rows'
    assert b<d
    private=j*(t-b)-(L-1)
    high=(d-j)*t-(j+2)*b-(L-1)
    assert private>0 and high>0
    if high>m*((d-private+1)//2):
        return 'private and high'
    assert (j,s,b,L)==(1,2,0,7) and d in (17,18,20)
    if d in (17,20):
        size=d-private
        assert size in (15,17) and size%2
        assert high>m*(size//2)+(d*m//size+1)//2
        return 'balanced odd groups'
    # At d=18 any cover with at most six members must be six low entries.
    assert 136-6>17*7+(18*17//15+1)//2
    assert 16*8<136==17*8
    # Multiply fractional loads by 3*17 (all row/X cases including high rows of exceptional centers).
    assert max(10*17,15*17,7*17+8*15,7*17+6*17,9*15+6*17)<=5*51
    return 'six low entries'

def check():
    count=Counter()
    for d in range(17,34):
        m=d-1
        t=p=m//2
        K=2*d*d-3*d
        assert 4*m*p<K and 2*(d-p)>=d+1
        assert 2*(2*p+(m-1)*(p+5))<K
        assert (m-p)*t-2*(m-1)>t+m
        for j in range(1,d+1):
            for s in range(1,j+2):
                count[certify(d,j,s)]+=1
    print('Star packing',dict(count))
    for d in range(4,8):
        assert (d*((d-1)//2)<2*(d+1))==(d<=6)
if __name__=='__main__':
    check()
