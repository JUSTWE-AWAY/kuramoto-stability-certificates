"""Exact rational comparison with O'Keeffe's algebraic lower-bound limit."""
from fractions import Fraction as F
from decimal import Decimal, localcontext

COEFF = (9,72,288,448,470,88,-208,-128,-15)


def polynomial(q):
    v = F(0)
    for a in COEFF:
        v = v*q+a
    return v


def mu_of(q):
    return (4+2*q)/(7+q)


def compare_mu(r):
    """-1, 0, +1 relative to the unique positive root mapped by mu_of.

    Descartes rule and endpoint signs establish the root unique in (0,1).
    On [4/7,3/4], mu_of is strictly increasing and invertible.
    """
    r = F(r)
    if r <= F(4,7):
        return -1
    if r >= F(3,4):
        return 1
    q = (7*r-4)/(2-r)
    v = polynomial(q)
    return (v > 0) - (v < 0)


def bracket(iterations=160):
    l, u = F(0), F(1)
    assert polynomial(l) < 0 < polynomial(u)
    for _ in range(iterations):
        m = (l+u)/2
        s = polynomial(m)
        if s == 0:
            return m, m
        if s < 0:
            l = m
        else:
            u = m
    return l, u


def ceil_frac(v):
    return -((-v.numerator)//v.denominator)


def finite_mu(n, aug):
    # Regular class sizes with internal cliques and integral degrees.
    return (n*F(aug)-1)/(n-1)


def dec(q):
    with localcontext() as ctx:
        ctx.prec = 55
        return str(Decimal(q.numerator)/Decimal(q.denominator))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the exact verification without Python optimization (-O).")
    # Coefficients have exactly one sign change, + to -. Thus Descartes
    # rule proves at most one positive real root; endpoints prove existence.
    signs = [a > 0 for a in COEFF]
    assert sum(a != b for a,b in zip(signs,signs[1:])) == 1
    lo, hi = bracket()
    ml, mh = mu_of(lo), mu_of(hi)
    assert polynomial(lo) < 0 < polynomial(hi)
    target = F(693,1000)
    assert mh < target
    print("q bracket:", dec(lo), dec(hi))
    print("mu bracket:", dec(ml), dec(mh))
    print("q rational lower:", lo)
    print("q rational upper:", hi)
    print("mu rational lower:", ml)
    print("mu rational upper:", mh)
    print("target gap interval:", dec(target-mh), dec(target-ml))
    print("target vs mu0 exact sign:", compare_mu(target))
    print("11/16 vs mu0 exact sign:", compare_mu(F(11,16)))
    for aug in (F(693001,1000000), F(69305,100000), F(694,1000), F(7,10)):
        Nmin = ceil_frac((1-target)/(aug-target))
        assert finite_mu(Nmin,aug) >= target
        if Nmin > 2:
            assert finite_mu(Nmin-1,aug) < target
        print(f"augmented macro degree {aug}: necessary N >= {Nmin} for 0.693 "
              "(before integer edge divisibility)")
