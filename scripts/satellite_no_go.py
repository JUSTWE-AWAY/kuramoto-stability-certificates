"""Exact algebra and finite-grid sanity checks for the dipole obstruction.

The theorem itself is the written proof in docs/SATELLITE_OBSTRUCTION.md. The grid
is illustrative and is not used for the universal inequality.
Run with Python and SymPy available, -B.
"""

from fractions import Fraction as Q
from itertools import product
from exact_macro import root_bracket, dec


def rational_constants():
    qlo,qhi,_,_ = root_bracket()
    ql,qu = Q(13,20),Q(651,1000)
    assert ql < qlo < qhi < qu
    wl,wu = Q(139,100),Q(7,5)
    w2 = lambda q: 2 - ((1-q)/(1+q))**2
    assert wl*wl < w2(ql) and w2(qu) < wu*wu
    lower_num = 4*(ql*ql*(1+wl)-1)
    upper_num = 4*(qu*qu*(1+wu)-1)
    lower_den = 2*(1+ql)**2*wl
    assert lower_num > 0 and upper_num/lower_den < Q(1,100)
    gamma_lo = -Q(1,100)
    assert 2*ql*ql+gamma_lo*4 > 0
    assert 4*ql+2*gamma_lo*2 > 0
    assert 2 < Q(99,100)*4*ql
    print('Rigorous simple bounds: q* in (0.65,0.651), w* in (1.39,1.4).')
    print('gamma = -f_w/e_w in (-0.01,0), upper |gamma| bound =', dec(upper_num/lower_den,12))
    print('Weighted trace inequality: 2 < 0.99 * 4 * 0.65 =', dec(Q(99,100)*4*ql))


def symbolic_check():
    import sympy as sp
    q,w = sp.symbols('q w', positive=True)
    alpha = (w-1)-q*(1+w)
    beta = (1-w)-q*(1+w)
    rho = 1+q
    E = 4*(2+w*w)
    f = -2*q*q*w*w-4*q*q*w-3*q*q-2*q+4*w+1
    e = -q*q*w*w+q*q-2*q*w*w+6*q-w*w+1
    assert sp.expand(E-2*(alpha+rho)**2-4*beta**2-2*(f+e)) == 0
    assert sp.expand(E-2*(alpha-rho)**2-2*(f-e)) == 0
    R = (q*q+6*q+1)/(q+1)**2
    P = 2*q*q*R+(3*q-1)*(q+1)
    num = sp.factor(sp.together(P*P-16*(1-q*q)**2*R).as_numer_denom()[0])
    octic = 9*q**8+72*q**7+288*q**6+448*q**5+470*q**4+88*q**3-208*q**2-128*q-15
    print('Elimination numerator:', num)
    assert sp.rem(num,octic,q) == 0
    quotient=sp.cancel(num/octic)
    print('octic quotient:', quotient)
    assert quotient.is_nonzero or quotient == 1
    print('Exact symbolic dipole identities: PASS.')


def grid():
    # Each normalized r_i is a multiple of 1/20 and degree >= 53/20.
    # Use K=13/5=2.6, valid for D>=2.65. All operations are integers.
    count=0
    tie=0
    for r0,r1,r2,r3 in product(range(21),repeat=4):
        if r0+r1+r2+r3 < 53:
            continue
        p,q = r0+r2,r1+r3
        u,v = (r0-r2)**2,(r1-r3)**2
        left = (p*p-u)*u+(q*q-v)*v
        margin=5*left-13*u*v
        assert margin>=0, (r0,r1,r2,r3,margin)
        count+=1
        tie+=margin==0
    print('Exact normalized degree-grid sanity check: cases =',count,'ties =',tie)


if __name__ == '__main__':
    rational_constants()
    symbolic_check()
    grid()
    print('PASS: exact checks for the analytic obstruction; not a new connectivity lower bound.')
