"""Exact arithmetic/symbolic sanity checks of the analytic two-square proof.

Not a proof assistant and not a substitute for the proof in Markdown.
"""
from fractions import Fraction as F
from sympy import Symbol, expand, simplify, sqrt

t = Symbol('t', real=True, positive=True)
z = Symbol('z', real=True, nonnegative=True)
u, A, B = [Symbol(a, real=True) for a in ('u','A','B')]
c = 1/sqrt(1+t*t)
s = t*c

assert F(7,9)**4*(2+F(7,9)**2) == F(506611,531441) < 1
assert expand((2+5*t)**2-9*(2+t*t)-(2*t-1)*(8*t+14)) == 0
assert expand(65*t*(1+t)-56*(1+t*t)-(9*t*t+65*t-56)) == 0
assert 9*F(7,9)**2+65*F(7,9)-56 == 0
assert 2*F(65,56)**2 < F(5,3)**2
print('Step 2 exact constants and polynomial factorizations: verified.')

A_cap, B_cap = 2-u, 2-t*u
R = sqrt(A_cap**2+t*t*B_cap**2)
objective = A_cap+B_cap+F(7,10)*c*(u*(1+t*t)-R)
assert simplify(objective.diff(u)-(-(1+t)+F(7,10)*c*(1+t*t+(A_cap+t**3*B_cap)/R))) == 0
assert expand((3+10*t)**2-49*(1+t*t)-(51*t*t+60*t-40)) == 0
assert 51*F(1,2)**2+60*F(1,2)-40 > 0
print('Step 3 exact cap derivative and squared comparison: verified.')

assert simplify((z/(1+z)**F(3,2)).diff(z)-(1-z/2)/(1+z)**F(5,2)) == 0
assert expand(2*(1+t**4)-(1+t*t)**2-(1-t*t)**2) == 0
assert 2 < F(10,7)**2
assert F(5,2)+F(3,10)*F(3,7) == F(92,35)
assert 3-F(7,10)*(3-F(92,35)) == F(137,50)
assert F(137,200) < F(11,16)
print('Steps 4–5 exact slack and degree constants: verified.')

K = c+t*s
assert simplify(K**2-c**2-(2-t)**2*s**2-2*t*t*(2*t-1)/(1+t*t)) == 0
print('Exact graph family odd Fourier squared margin: verified.')
print('PASS — arithmetic identities only; analytical quantifiers and inequalities require the written proofs.')
