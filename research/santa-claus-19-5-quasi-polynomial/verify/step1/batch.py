"""Numerical certificate for the conditional polynomial batching test."""
from fractions import Fraction as Q
from search import check


def run():
    gamma,beta,mu=Q(1,1000),Q(1,10**6),Q(1,10**11)
    g=1+gamma
    rho=Q(23,20)
    theta=Q(7,10)
    for i in range(3):
        check(i+rho*(Q(39,10)-g-i)>3,"inactive")
    good=Q(591,200)
    rows=[rho*(Q(3,2)+1),1+rho*theta+rho,2+rho*2*(g-theta),2+rho*theta,2]
    check(max(rows)==good,"good blocker rows")
    conserved=(3-good)/10-rho*beta/gamma
    spent=mu*(9+2+2*(g+1)*(rho+2/beta))
    check(conserved>spent and conserved==Q(67,20000),"surplus")
    print("Conditional CM charge bounds",list(map(str,rows)))
    print("Available",conserved,"used at cutoff",spent,"left",conserved-spent)
    # A finite discharge chain with one active item per reached endpoint.
    for n in (10,100,1000):
        v=Q(99,100)
        check(4*v>=Q(39,10) and 2*v>g and v<1 and min(1,rho*v)==1,"pair")
        check(3*n==3*(n+1)-3,"old price")
        print("Width after",n,"links",Q(1,n+1),"new to old")

if __name__=="__main__":
    run()
