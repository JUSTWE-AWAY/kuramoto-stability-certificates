"""Exact rational near-square macrostate checks and deterministic blow-up.

All certificate operations use fractions.Fraction.  Angles are represented
by rational unit-circle coordinate pairs, rather than rounded trigonometry.
Run from any working directory (no external dependencies).
"""

from fractions import Fraction as Q
import argparse
from decimal import Decimal, localcontext
from math import lcm
import json
from pathlib import Path


def dec(x, digits=25):
    x = Q(x)
    with localcontext() as ctx:
        ctx.prec = digits
        return str(Decimal(x.numerator) / Decimal(x.denominator))


def qstr(x):
    return str(Q(x))


def quarter(z, j):
    c, s = z
    return ((c, s), (-s, c), (-c, -s), (s, -c))[j % 4]


def circle(t, j=0):
    """Phase j*pi/2 + 2*atan(t), with t rational."""
    t = Q(t)
    return quarter(((1-t*t)/(1+t*t), 2*t/(1+t*t)), j)


def sin_diff(z, y):
    return z[1]*y[0] - z[0]*y[1]


def cos_diff(z, y):
    return z[0]*y[0] + z[1]*y[1]


def weight_force(x, z, p):
    return [sum((x[i]*x[j]*p[i][j]*sin_diff(z[i], z[j])
                 for j in range(len(x))), Q(0)) for i in range(len(x))]


def path_balance(x, z, p, path):
    """Change only consecutive path densities to balance exactly."""
    assert sorted(path) == list(range(len(x)))
    r = weight_force(x, z, p)
    assert sum(r) == 0
    before = r[:]
    prefix = Q(0)
    corrections = []
    for i, j in zip(path, path[1:]):
        prefix += r[i]
        sensitivity = x[i]*x[j]*sin_diff(z[i], z[j])
        assert sensitivity != 0
        dp = -prefix/sensitivity
        p[i][j] += dp
        p[j][i] += dp
        corrections.append((i, j, dp))
    assert weight_force(x, z, p) == [0]*len(x)
    return before, corrections


def macro_laplacian(x, z, p):
    m = len(x)
    l = [[Q(0) for _ in range(m)] for _ in range(m)]
    for i in range(m):
        for j in range(i+1, m):
            w = x[i]*x[j]*p[i][j]*cos_diff(z[i], z[j])
            l[i][i] += w
            l[j][j] += w
            l[i][j] -= w
            l[j][i] -= w
    return l


def ldl_pivots(a):
    """Exact unpivoted LDL^T pivots; positive iff a symmetric PD matrix."""
    b = [[Q(v) for v in row] for row in a]
    piv = []
    for j in range(len(b)):
        d = b[j][j]
        piv.append(d)
        if d == 0:
            break
        for i in range(j+1, len(b)):
            for k in range(j+1, len(b)):
                b[i][k] -= b[i][j]*b[j][k]/d
    return piv


def verify(x, z, p, groups, macro_target=None):
    """Check equilibrium, macro PD, and a deterministic transverse bound.

    Assumes all links within a quadrant group are complete.  Every
    intercluster block will be made biregular in the unweighted blow-up.
    On deviations with zero mean in every cluster, all vertices of each
    quadrant have zero sum; the complete-quadrant bound beats all negative
    intergroup weights.  See docs/DETERMINISTIC_BLOWUP.md for the proof.
    """
    m = len(x)
    assert len(z) == m and len(p) == m and len(groups) == m
    assert sum(x) == 1 and all(v > 0 for v in x)
    assert all(c*c+s*s == 1 for c, s in z)
    assert len(set(z)) > 1
    assert all(0 <= p[i][j] <= 1 and p[i][j] == p[j][i]
               for i in range(m) for j in range(m))
    assert all(p[i][j] == 1 for i in range(m) for j in range(m) if groups[i] == groups[j])
    force = weight_force(x, z, p)
    assert all(v == 0 for v in force)
    d = [sum((x[j]*p[i][j] for j in range(m)), Q(0)) for i in range(m)]
    c = [sum((x[j]*p[i][j]*cos_diff(z[i], z[j]) for j in range(m)), Q(0))
         for i in range(m)]
    lap = macro_laplacian(x, z, p)
    assert all(sum(row) == 0 for row in lap)
    piv = ldl_pivots([row[:-1] for row in lap[:-1]])  # pin last cluster
    assert len(piv) == m-1 and min(piv) > 0, [dec(v) for v in piv]
    assert min(c) > 0
    transverse = []
    for i, g in enumerate(groups):
        ix = [j for j in range(m) if groups[j] == g]
        cmin = min(cos_diff(z[j], z[k]) for j in ix for k in ix)
        assert cmin > 0
        neg = sum((x[j]*p[i][j]*max(Q(0), -cos_diff(z[i], z[j]))
                   for j in range(m) if groups[j] != g), Q(0))
        transverse.append(cmin*sum(x[j] for j in ix) - 2*neg)
    assert min(transverse) > 0
    dd = min(d)
    if macro_target is not None:
        assert dd > macro_target
    # Ring construction: every cluster a has X_a rings of length g;
    # intercluster links use the first P_ab*g residues of Z_g.
    D = lcm(*[v.denominator for v in x], *[v.denominator for r in p for v in r])
    g = D
    if macro_target is not None:
        # (N*dd-1)/(N-1) >= target.  Make g a multiple of D.
        ratio = (1-macro_target)/(dd-macro_target)/(D*D)
        ell = max(1, -(-ratio.numerator // ratio.denominator))
        g = D*ell
    N = D*g
    X = [int(v*D) for v in x]
    assert all(v*D == u for v, u in zip(x, X))
    delta = int(N*dd - 1)
    assert Q(delta) == N*dd - 1
    mu_graph = Q(delta, N-1)
    if macro_target is not None:
        assert mu_graph >= macro_target
    return dict(x=[qstr(v) for v in x], phases=[[qstr(v) for v in pair] for pair in z],
                P=[[qstr(v) for v in row] for row in p], groups=groups,
                force=[qstr(v) for v in force], degree=[qstr(v) for v in d],
                macro_degree=qstr(dd), microscopic_c=[qstr(v) for v in c],
                pinned_ldl_pivots=[qstr(v) for v in piv],
                transverse_bounds=[qstr(v) for v in transverse],
                D=str(D), ring_g=str(g), X=[str(v) for v in X], N=str(N),
                delta=str(delta), actual_connectivity=qstr(mu_graph))


def save(data, filename):
    f = Path(filename)
    with f.open("x", encoding="utf-8") as stream:
        stream.write(json.dumps(data, indent=2))


def baseline(q, w, s):
    """S7 pattern and first-order corrections of arXiv:2610.21271v2 A.1."""
    q, w, s = Q(q), Q(w), Q(s)
    a = 1/(7+q)
    x = [a]*6+[1-6*a]
    groups = [0,0,1,1,2,2,3]
    offsets = [-1,1,-w,w,-1,1,0]
    z = [circle(s*o/2, j) for j, o in zip(groups, offsets)]
    m = len(x)
    p = [[Q(1 if (groups[j]-groups[i]) % 4 != 2 else 0)
          for j in range(m)] for i in range(m)]
    for i, j in ((0,3),(1,2),(2,5),(3,4)):
        p[i][j] = p[j][i] = q
    u = (2*q*q*w*w+2*q*q*w-q*q-6*q+4*w*w-2*w+3)/2
    kappa = Q(19,10)
    A1 = w*(w+1)-u/2
    A2 = u/2-w*(w-1)
    change = {(0,2):A1-kappa, (3,5):A1-kappa,
              (1,2):A2-kappa, (3,4):A2-kappa,
              (1,3):-kappa, (2,4):-kappa, (0,3):-kappa, (2,5):-kappa,
              (0,6):a/x[6]*(A1+2-2*kappa), (5,6):a/x[6]*(A1+2-2*kappa),
              (1,6):a/x[6]*(A2-2-2*kappa), (4,6):a/x[6]*(A2-2-2*kappa)}
    for (i,j), value in change.items():
        p[i][j] += s*value
        p[j][i] += s*value
    _, correction = path_balance(x, z, p, [0,2,4,6,5,3,1])
    data = verify(x,z,p,groups)
    data.update(family="published S7 pattern, independent rational circle construction",
                q=qstr(q), w=qstr(w), s_scale=qstr(s), u=qstr(u),
                balance_corrections=[[i,j,qstr(v)] for i,j,v in correction],
                limit_degree=qstr((4+2*q)/(7+q)))
    return data


def root_bracket():
    coeff = [9,72,288,448,470,88,-208,-128,-15]
    def poly(x):
        y = Q(0)
        for a in coeff:
            y = y*x+a
        return y
    lo = Q('0.65056916694479880260')
    hi = Q('0.65056916694479880263')
    assert poly(lo) < 0 < poly(hi)
    mu = lambda x: (4+2*x)/(7+x)
    return lo, hi, mu(lo), mu(hi)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run the exact verification without Python optimization (-O).')
    parser = argparse.ArgumentParser(description=__doc__)
    default_data = Path(__file__).resolve().parent.parent / 'data' / 'baseline_S7_rational.json'
    parser.add_argument('--check', type=Path, default=default_data)
    parser.add_argument('--out', type=Path, help='optional fresh output file; never overwrites')
    args = parser.parse_args()
    lo,hi,mlo,mhi = root_bracket()
    print('octic sign bracket q*:', dec(lo,30), dec(hi,30))
    print('mu* bracket:', dec(mlo,35), dec(mhi,35))
    data = baseline('0.6505591669447988','1.3982781340204612','0.000001')
    print('limit homogeneous degree:', dec(Q(data['limit_degree']),30))
    print('exact rational macro degree:', dec(Q(data['macro_degree']),35))
    print('exact graph connectivity:', dec(Q(data['actual_connectivity']),35))
    print('PD pivots:', [dec(Q(v),14) for v in data['pinned_ldl_pivots']])
    print('minimum microscopic c:', dec(min(Q(v) for v in data['microscopic_c']),16))
    print('minimum deterministic transverse coefficient:', dec(min(Q(v) for v in data['transverse_bounds']),16))
    print('N decimal digits:', len(data['N']))
    assert Q(data['actual_connectivity']) < mlo
    assert json.loads(args.check.read_text(encoding='utf-8')) == data
    if args.out is not None:
        save(data, args.out)
    print('Supplied exact rational baseline data: reproduced.')
    print('PASS (baseline only; below published mu0).')
