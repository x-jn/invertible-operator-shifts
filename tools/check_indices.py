"""Small exact-index regression tests. These do not prove the infinite statements."""
from itertools import product
from fractions import Fraction as F
from random import Random

def check_lags():
    r=Random(214)
    vals=range(-8,9)
    f={i:complex(r.randint(-10,10),r.randint(-10,10)) for i in vals}
    u={i:complex(r.randint(-10,10),r.randint(-10,10)) for i in vals}
    # Use dyadic weights so that this finite computation is exact.
    wx={i:2**r.randint(-5,5) for i in vals}
    wy={i:2**r.randint(-5,5) for i in vals}
    a={i:f[i]/wx[i] for i in vals}
    b={i:u[-i].conjugate()*wy[-i] for i in vals}
    for k in range(-17,18):
        lhs=sum(f[k+m]*u[m].conjugate()*wy[m]/wx[k+m] for m in vals if k+m in f)
        assert lhs==sum(a.get(k-i,0)*b[i] for i in vals)
    return 35

def check_gap():
    count=0
    for L,M in [(1,16),(2,32)]:
        for sx,sy in product(product([-1,1],repeat=L), repeat=2):
            for c,tail in [(F(1),F(1)),(F(1,3),F(1,5))]:
                for tx,ty in [(-1,-1),(1,-1),(1,1)]:
                    def arr(s,u,v):
                        w={0:0}
                        for n in range(1,M+6):
                            sign=s[n-1] if n<=L else u if n<=M else v
                            a=F(1) if n<=L else c if n<=M else tail
                            for d in [-1,1]:
                                w[d*n]=w[d*(n-1)]+a*(sign-d)+c*d
                        return w
                    x,y=arr(sx,1,tx),arr(sy,-1,ty)
                    for i,l in product(x,y):
                        k=i+l
                        if c==1: loss=4*L
                        else: loss=8*L if max(abs(i),abs(l))<=M else 14*L
                        bound=c*abs(k)-loss if max(abs(i),abs(l))<=M else 2*c*M-loss-c*abs(k)
                        assert x[i]-y[-l]>=bound
                        count+=1
    return count
print('lag identities checked:', check_lags())
print('retained/omitted inequalities checked:',check_gap())
