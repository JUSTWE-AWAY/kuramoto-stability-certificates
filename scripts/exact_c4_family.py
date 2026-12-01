"""Explicit unweighted finite graphs in a finite-angle C4 two-orbit family.

This independently certifies strict examples approaching the OLD 11/16
record. It does not claim an improvement over mu_0.
"""
from fractions import Fraction as F
from decimal import Decimal, localcontext
from pathlib import Path
import json
import argparse
from baseline_normalization import compare_mu, bracket, mu_of

BASE = Path(__file__).resolve().parent.parent


def rot(z):
    return (-z[1], z[0])


def four(z):
    ans = [z]
    for _ in range(3):
        ans.append(rot(ans[-1]))
    return ans


def ldlt_pivots(matrix):
    """Rational symmetric elimination: all positive pivots iff PD."""
    A = [list(row) for row in matrix]
    n = len(A)
    pivots = []
    for k in range(n):
        p = A[k][k]
        pivots.append(p)
        if p <= 0:
            return pivots
        for i in range(k+1, n):
            for j in range(i, n):
                A[i][j] -= A[i][k] * A[j][k] / p
                A[j][i] = A[i][j]
    return pivots


def decimal(q, prec=28):
    with localcontext() as ctx:
        ctx.prec = prec
        return str(Decimal(q.numerator)/Decimal(q.denominator))


def exact_data(u, v, multiplier=1):
    assert 0 < u < v
    r = F(u,v)
    c, s = (1-r*r)/(1+r*r), 2*r/(1+r*r)
    t = s/c
    assert c*c+s*s == 1
    assert F(1,2) < t < 1
    g = t.denominator*multiplier
    h = g*(1-t)
    assert h.denominator == 1 and 0 < h < g
    h = int(h)
    n = 8*g
    delta = 5*g+h-1
    mu = F(delta,n-1)
    augmented = F(6,8)-t/8
    assert mu == (n*augmented-1)/(n-1)
    Z = four((F(1),F(0))) + four((c,s))
    assert len(set(Z)) == 8
    P = [[F(0) for _ in range(8)] for _ in range(8)]
    for j in range(8):
        P[j][j] = F(1)
    for group in (0, 4):
        for k in range(4):
            for r1 in (1,3):
                P[group+k][group+(k+r1)%4] = F(1)
    cross = (F(1), 1-t, F(0), F(1))
    for k in range(4):
        for rr in range(4):
            j = 4+(k+rr)%4
            P[k][j] = P[j][k] = cross[rr]
    C = [[a[0]*b[0]+a[1]*b[1] for b in Z] for a in Z]
    S = [[a[1]*b[0]-a[0]*b[1] for b in Z] for a in Z]
    x = F(1,8)
    balance = [sum((x*P[i][j]*S[i][j] for j in range(8)), F(0)) for i in range(8)]
    degrees = [sum((x*P[i][j] for j in range(8)), F(0)) for i in range(8)]
    micro = [sum((x*P[i][j]*C[i][j] for j in range(8)), F(0)) for i in range(8)]
    assert all(q == 0 for q in balance)
    assert all(q == augmented for q in degrees)
    assert all(q > 0 for q in micro)
    L = [[F(0) for _ in range(8)] for _ in range(8)]
    for i in range(8):
        for j in range(i+1,8):
            w = x*x*P[i][j]*C[i][j]
            L[i][i] += w
            L[j][j] += w
            L[i][j] -= w
            L[j][i] -= w
    pivots = ldlt_pivots([row[:7] for row in L[:7]])
    assert len(pivots) == 7 and all(q > 0 for q in pivots)
    K = c+t*s
    H2 = c-t*s
    odd_margin_sq = K*K - (c*c + (2-t)**2*s*s)
    assert K == 1/c and K > abs(H2)
    assert odd_margin_sq == 2*t*t*(2*t-1)/(1+t*t)
    assert odd_margin_sq > 0
    transverse = g*(1+K)-s*h
    assert transverse > 0
    # Graph rule is specified in exact_c4_family.md. The integer shift
    # range 0,...,h-1 is regular on both sides of each partial class pair.
    lo,hi = bracket()
    assert compare_mu(mu) < 0
    return {
        "r": str(F(u,v)), "cos_alpha": str(c), "sin_alpha": str(s),
        "tan_alpha": str(t), "class_size":g, "partial_shift_count":h,
        "N":n, "delta":delta, "mu":str(mu), "mu_decimal":decimal(mu),
        "augmented_mu":str(augmented),
        "gap_to_11_over_16": str(F(11,16)-mu),
        "gap_below_mu0_interval": [decimal(mu_of(lo)-mu),decimal(mu_of(hi)-mu)],
        "points": [[str(a),str(b)] for a,b in Z],
        "mass_each": "1/8", "P": [[str(q) for q in row] for row in P],
        "balance": [str(q) for q in balance],
        "microscopic_coefficients": [str(q) for q in micro],
        "grounded_macro_LDL_pivots": [str(q) for q in pivots],
        "K":str(K), "H2":str(H2), "odd_squared_margin":str(odd_margin_sq),
        "transverse_Hessian_lower_bound":str(transverse),
        "classification": "exact explicit simple graph; below public mu0",
    }


def main():
    if not __debug__:
        raise RuntimeError("Run the exact verification without Python optimization (-O).")
    p = argparse.ArgumentParser()
    p.add_argument("--out", type=Path, help="optional fresh output file; never overwrites")
    p.add_argument("--check", type=Path, default=BASE / "data" / "exact_c4_certificates.json")
    p.add_argument("--no-check", action="store_true", help="skip comparison for a different multiplier")
    p.add_argument("--multiplier", type=int, default=1)
    args = p.parse_args()
    rows = [exact_data(u,v,args.multiplier) for u,v in
            ((1,4),(17,72),(305,1292),(5473,23184))]
    if not args.no_check:
        assert json.loads(args.check.read_text(encoding="utf-8")) == rows
        print("Supplied two-square certificate data: reproduced.")
    if args.out is not None:
        with args.out.open("x", encoding="utf-8") as f:
            json.dump(rows,f,indent=2)
            f.write("\n")
    for row in rows:
        print(f"r={row['r']} N={row['N']} delta={row['delta']} "
              f"mu={row['mu']} = {row['mu_decimal']} "
              f"gap11/16={row['gap_to_11_over_16']} "
              f"odd_sq={row['odd_squared_margin']}")
    print("Exact balance, rational LDL positivity, analytic full-graph "
          "mode bound and integer degrees checked. All are below mu0.")


if __name__ == "__main__":
    main()
