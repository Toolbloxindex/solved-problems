"""Replay the dimension-free Gaussian certificate using integer arithmetic."""
import multiprocessing
from fibres import makepanels,fibre,unpack,U,plans
from game import verify,positive
from exact import num,F


def check(i):
    return i,fibre(i,panels)


def inputs(keys):
    count = 0
    size = {}
    for i in keys:
        a = [row for _,rows in plans(i) for row in rows]
        count += sum(len(rows)-1 for _,rows in plans(i))
        size[i] = sum(len(row[0])**2 for row in a)
        for block in unpack(i)[1]:
            if any(any(row) for row in block):
                positive([[num(x,U) for x in row] for row in block])
    print("Forms",len(keys),"fibre intervals",count,flush=True)
    return sorted(keys,key=size.get,reverse=True)


def conclude(caps):
    b = F(563515105477,10**12)
    verify(caps,num(b))
    lower = 1/b
    kawane = F(10**15,563933885555270)
    previous = F(10**6,563539)
    assert kawane<F(15625,8811)<F(62500,35231)<previous<lower<F(17796664745,10**10)
    fraction = (lower-F(1773258,10**6))/F(6408,10**6)
    print("Gap fraction",fraction)
    print("Gain over Step 3",lower-previous)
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
    with multiprocessing.get_context("fork").Pool(10) as pool:
        values = dict(pool.imap_unordered(check,order))
    caps = {k:values[k] for k in keys}
    for k in keys:
        print("Fibre",k,"cap times 10^12",caps[k],flush=True)
    conclude(caps)
