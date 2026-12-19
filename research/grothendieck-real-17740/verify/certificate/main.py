"""Replay the dimension-free Gaussian certificate using integer arithmetic."""
import multiprocessing
from math import comb
from fibres import makepanels,fibre,unpack,U,plans
from game import verify,positive
from exact import num,F,PI,S


def check(i):
    return i,fibre(i,panels)


def inputs(keys):
    count = slopes = 0
    size = {}
    for i in keys:
        a = list(plans(i))
        count += len(a)
        slopes += sum(1 for row in a if row[6] is None)
        size[i] = sum(len(row[0])**2 for row in a)
        for block in unpack(i)[1]:
            if any(any(row) for row in block):
                positive([[num(x,U) for x in row] for row in block])
    print("Forms",len(keys),"fibre intervals",count,"of which use slopes",slopes,flush=True)
    return sorted(keys,key=size.get,reverse=True)


def conclude(caps):
    b = F(563539,10**6)
    q = verify(caps,num(b))
    lower = 1/b
    kawane = F(10**15,563933885555270)
    previous = F(62500,35231)
    assert kawane<F(15625,8811)<previous<lower<F(17796664745,10**10)
    assert F(17745,10000)<lower
    phase = PI*sum(q[j]*comb(2*j,j)**2/(16**j*(j+1)) for j in range(13))/4
    assert phase.l*10**11>71313546549*S
    assert F(10**11,71313546549)<F(10**24,712080647398869902808637)
    print("Complex phase test exceeds 71313546549/100000000000")
    print("Gain over Step 2",lower-previous)
    print("Gain over Kawane comparison",lower-kawane)
    print("Sign payoff <=",b)
    print("PASS  K_G(real) >=",lower,"> 1."+str(lower.numerator*10**15//lower.denominator-10**15))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    with open('cover.txt') as f:
        next(f)
        keys = next(f).split()
    assert keys and keys==sorted(set(keys))
    assert all(i.isascii() and i.isalnum() for i in keys)
    order = inputs(keys)
    panels = makepanels(keys)
    print("Gaussian panels checked",len(panels),flush=True)
    with multiprocessing.get_context("fork").Pool(7) as pool:
        values = dict(pool.imap_unordered(check,order))
    caps = {k:values[k] for k in keys}
    for k in keys:
        print("Fibre",k,"cap times 10^12",caps[k],flush=True)
    conclude(caps)
