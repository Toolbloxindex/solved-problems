"""Standalone verification of the lower bound."""
import multiprocessing
from fibres import check_levels,makepanels,fibre,unpack,U,plans
from rows import ROWS
from game import verify,positive
from exact import num,F


def check(i):
    return i,fibre(i,panels)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_levels()
    panels = makepanels()
    assert len(panels)==575
    print("Gaussian panels checked",len(panels),flush=True)
    order = sorted(ROWS,key=lambda i:sum(len(t)**2 for *_,t,r in plans(i)),reverse=True)
    with multiprocessing.get_context("fork").Pool(3) as pool:
        caps = dict(pool.imap_unordered(check,order))
    count = paired = 0
    for i in ROWS:
        data = list(plans(i))
        count += len(data)
        paired += sum(1 for *_,r in data if r and r[-1])
        print("Fibre",i,"penalties",len(data),"cap times 10^12",caps[i],flush=True)
        for block in unpack(i)[3]:
            positive([[num(x,U) for x in row] for row in block])
    assert (count,paired)==(880,84)
    b = F(35231,62500)
    verify(caps,num(b))
    lower = 1/b
    kawane = F(10**15,563933885555270)
    previous = F(15625,8811)
    assert F(1773,1000)<F(10**15,563936180230925)<F(10**12,563933885556)
    assert F(10**12,563933885556)<kawane<previous<lower<F(17796664745,10**10)
    assert lower-previous>F(654,10**6) and lower-kawane>F(748,10**6)
    assert F(10**11,71313546549)<F(10**24,712080647398869902808637)
    assert lower>F(1774005847123272,10**15)
    print("Sign payoff <=",b)
    print("PASS  K_G(real) >=",lower,"> 1."+str(lower.numerator*10**15//lower.denominator-10**15))
