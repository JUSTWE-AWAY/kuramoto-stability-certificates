"""Construct and check an exact algebraic LP dual for the S7 first variation.

The coefficient field is Q(q*) modulo the published octic. All stationarity
checks are exact field identities. Every inequality multiplier and the final
bound are signed by rational interval evaluation of their polynomial reps.
The numeric LP is used only to select a support; it is not an input.
"""
from fractions import Fraction as Q
import argparse
from pathlib import Path
import json
import sympy as sp
from sympy.polys.domains import QQ

from exact_macro import root_bracket,dec

q_symbol=sp.symbols('q')
poly=9*q_symbol**8+72*q_symbol**7+288*q_symbol**6+448*q_symbol**5+470*q_symbol**4+88*q_symbol**3-208*q_symbol**2-128*q_symbol-15
P=sp.Poly(poly,q_symbol)
assert P.is_irreducible
assert P.count_roots(-sp.oo,0)==1 and P.count_roots(0,sp.oo)==1
K=QQ.algebraic_field(sp.CRootOf(poly,1))
zero,one,q=K.zero,K.one,K.unit
R2=(q*q+6*q+1)/(q+1)**2
w=(2*q*q*R2+(3*q-1)*(q+1))/(4*(1-q*q))
assert w*w==R2
assert -2*q*q*w*w+4*(1-q*q)*w-3*q*q-2*q+1==zero
assert -(q+1)**2*w*w+q*q+6*q+1==zero

GROUPS=[0,0,1,1,2,2,3]
H=[(1,1,-1,-1),(1,-1,-1,1)]


def build():
    a=one/(7+q);rho=1+q
    x=[a]*6+[a*rho]
    sig=[-one,one,-w,w,-one,one,zero]
    g=GROUPS
    adjacent=[(gg,i,j) for gg in range(4) for i in range(7) if g[i]==gg
              for j in range(7) if g[j]==(gg+1)%4]
    edges=[(i,j) for gg,i,j in adjacent]+[(0,1),(2,3),(4,5)]
    crossed={(0,3),(1,2),(2,5),(3,4)}
    density=[q if (i,j) in crossed else one for i,j in edges]
    W=[x[i]*x[j]*p for (i,j),p in zip(edges,density)]
    aa=(w-1)-q*(1+w);bb=(1-w)-q*(1+w)
    R=[[aa,zero,zero,-rho],[bb,bb,zero,zero],[zero,aa,-rho,zero]]
    z0=[]
    for h in H:
        zz=[sum((R[i][j]*h[j] for j in range(4)),zero) for i in range(3)]
        z0.append([t for v in zz for t in (-v/2,v/2)]+[zero])
    n=7;ne=len(edges);ie=n;it=n+ne;im=n+ne+n;size=im+1
    def row():return [zero]*size
    E={};U={};b={}
    r=row();r[:n]=[one]*n;E['masssum']=r;b['masssum']=zero
    Lin=[zero]*n
    for kk,(i,j) in enumerate(edges):
        if g[i]==g[j]:
            Lin[i]+=W[kk]*(sig[i]-sig[j]);Lin[j]-=W[kk]*(sig[i]-sig[j])
    for i in range(n):
        r=row()
        for kk,(gg,j,l) in enumerate(adjacent):
            if i==j:r[ie+kk]=one
            if i==l:r[ie+kk]=-one
        E[f'force{i}']=r;b[f'force{i}']=Lin[i]
    # No interface equations needed for the selected dual.
    for kk,((i,j),p) in enumerate(zip(edges,density)):
        if p==one:
            r=row();r[ie+kk]=one;r[i]=-x[j];r[j]=-x[i]
            U[f'cap{i}{j}']=r
    mu=(4+2*q)/(7+q)
    for i in range(6):
        r=row();r[im]=x[i];r[i]=mu-2*x[i]
        for kk,(j,l) in enumerate(edges):
            if i in (j,l):r[ie+kk]=-one
        U[f'degree{i}']=r
    for kk in range(2):
        r=row();v=z0[kk];d=H[kk]
        for k,(i,j) in enumerate(edges):
            ds=sig[i]-sig[j];dv=v[i]-v[j]
            if g[i]==g[j]:
                r[ie+k]+=ds*ds+dv*dv
                r[it+i]+=2*W[k]*ds;r[it+j]-=2*W[k]*ds
            else:
                b0=2*d[g[i]]*dv
                r[ie+k]+=b0*ds
                r[it+i]+=b0*W[k];r[it+j]-=b0*W[k]
        U[f'dipole{kk}']=[-v for v in r]
    c=row();c[im]=-one
    return E,U,b,c


EQ_SUPPORT=['masssum','force0','force1','force4','force5','force6']
UB_SUPPORT=['cap02','cap13','cap24','cap35','cap56','cap60','cap01','cap23','cap45',
            'degree0','degree1','degree2','degree3','degree5','dipole0','dipole1']


def solve_exact(rows,c):
    # Solve transpose(rows)*multipliers=c by exact field elimination.
    N=len(rows);M=len(c)
    aug=[[rows[j][i] for j in range(N)]+[c[i]] for i in range(M)]
    piv=[];k=0
    for col in range(N):
        pivot=next((i for i in range(k,M) if aug[i][col]!=zero),None)
        if pivot is None: continue
        aug[k],aug[pivot]=aug[pivot],aug[k]
        v=aug[k][col];aug[k]=[z/v for z in aug[k]]
        for i in range(M):
            if i==k:continue
            v=aug[i][col]
            if v!=zero:
                aug[i]=[a-v*b for a,b in zip(aug[i],aug[k])]
        piv.append(col);k+=1
    print('exact stationarity system rank',k,'of',N,'selected multipliers')
    assert all(any(v!=zero for v in row[:-1]) or row[-1]==zero for row in aug)
    y=[zero]*N
    for i,col in enumerate(piv):y[col]=aug[i][-1]
    assert all(sum((rows[j][i]*y[j] for j in range(N)),zero)==c[i] for i in range(M))
    return y


def rational(v):
    return Q(int(v.numerator),int(v.denominator))


def coeffs(v):
    return [rational(z) for z in v.to_list()]


def root_interval():
    lo,hi,_,_=root_bracket()
    co=[9,72,288,448,470,88,-208,-128,-15]
    def P(v):
        y=Q(0)
        for z in co:y=y*v+z
        return y
    assert P(lo)<0<P(hi)
    for _ in range(200):
        mid=(lo+hi)/2
        p=P(mid)
        if p<0:lo=mid
        elif p>0:hi=mid
        else:raise AssertionError('unexpected rational root')
    return lo,hi


def eval_interval(pol,lo,hi):
    a=b=Q(0)
    for coeff in pol:
        products=[a*lo,a*hi,b*lo,b*hi]
        a=min(products)+coeff;b=max(products)+coeff
    return a,b


def main():
    if not __debug__:
        raise RuntimeError('Run the exact verification without Python optimization (-O).')
    parser = argparse.ArgumentParser(description=__doc__)
    default_data = Path(__file__).resolve().parent.parent / 'data' / 's7_tangent_dual_certificate.json'
    parser.add_argument('--check', type=Path, default=default_data)
    parser.add_argument('--out', type=Path, help='optional fresh output file; never overwrites')
    args = parser.parse_args()
    E,U,b,c=build()
    rows=[E[n] for n in EQ_SUPPORT]+[U[n] for n in UB_SUPPORT]
    y=solve_exact(rows,c)
    ye=dict(zip(EQ_SUPPORT,y[:len(EQ_SUPPORT)]))
    yu=dict(zip(UB_SUPPORT,y[len(EQ_SUPPORT):]))
    lo,hi=root_interval()
    wi=eval_interval(coeffs(w),lo,hi)
    assert Q(139,100)<wi[0]<wi[1]<Q(7,5)
    print('positive octic root and positive w branch certified.')
    dat={}
    for name,val in list(ye.items())+list(yu.items()):
        pol=coeffs(val)
        a,bound=eval_interval(pol,lo,hi)
        if name in yu: assert bound<0 or val==zero,(name,dec(a),dec(bound))
        print(name, 'in',dec(a,15),dec(bound,15))
        dat[name]={'coeff_descending':[str(z) for z in pol],
                   'interval':[str(a),str(bound)]}
    lb=sum((b[name]*v for name,v in ye.items()),zero)
    slope=-lb
    ls,us=eval_interval(coeffs(slope),lo,hi)
    assert us< -Q(9,100), (dec(ls),dec(us))
    assert -Q(91,1000)<ls
    gamma=-4*(1-q*q*(w+1))/( -2*(q+1)**2*w )
    assert (yu['dipole0']-yu['dipole1'])/(yu['dipole0']+yu['dipole1'])==gamma
    print('exact upper bound on min-degree derivative in',dec(ls,25),dec(us,25))
    print('in particular derivative < -9/100.')
    print('PASS: exact field stationarity and exact rational signs; no numeric LP required.')
    data={'octic_coeff_descending':[9,72,288,448,470,88,-208,-128,-15],
          'q_interval':[str(lo),str(hi)],'multipliers':dat,
          'a_coeff_descending':[str(z) for z in coeffs(one/(7+q))],
          'w_coeff_descending':[str(z) for z in coeffs(w)],
          'eq_support':EQ_SUPPORT,'ub_support':UB_SUPPORT,
          'slope_coeff_descending':[str(v) for v in coeffs(slope)],
          'slope_interval':[str(ls),str(us)]}
    assert json.loads(args.check.read_text(encoding='utf-8')) == data
    if args.out is not None:
        with args.out.open('x', encoding='utf-8') as stream:
            json.dump(data, stream, indent=2)
    print('Supplied exact dual certificate data: reproduced.')


if __name__=='__main__':main()
