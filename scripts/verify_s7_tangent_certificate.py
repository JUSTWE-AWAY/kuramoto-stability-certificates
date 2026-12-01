"""Independent standard-library verifier for the exact first-variation dual.

No SymPy, SciPy, LP, or floating-point arithmetic. Polynomial congruences
modulo the octic imply identities at its positive root. This verifier checks
the stationarity coefficient for each primal-variable type directly rather
than duplicating Gaussian elimination.
"""
import json
import argparse
from fractions import Fraction as F
from pathlib import Path

CO=[9,72,288,448,470,88,-208,-128,-15]
MONIC=list(reversed([F(z,CO[0]) for z in CO]))


class R:
    """Degree <8 polynomial representative modulo the published octic."""
    def __init__(self,v=0):
        if isinstance(v,R):
            self.c=v.c
        else:
            if not isinstance(v,(tuple,list)):v=[v]
            a=[F(z) for z in v]
            a+=[F(0)]*max(0,8-len(a))
            for i in range(len(a)-1,7,-1):
                term=a[i]
                if term:
                    for j in range(8):
                        a[i-8+j]-=term*MONIC[j]
            self.c=tuple(a[:8])
    def __add__(self,b):
        b=R(b);return R([u+v for u,v in zip(self.c,b.c)])
    __radd__=__add__
    def __neg__(self):return R([-u for u in self.c])
    def __sub__(self,b):return self+-R(b)
    def __rsub__(self,b):return R(b)+-self
    def __mul__(self,b):
        b=R(b);c=[F(0)]*15
        for i,u in enumerate(self.c):
            for j,v in enumerate(b.c):
                c[i+j]+=u*v
        return R(c)
    __rmul__=__mul__
    def __truediv__(self,n):return self*F(1,n)
    def __pow__(self,n):
        assert n>=0 and type(n) is int
        z=R(1)
        for _ in range(n):z=z*self
        return z
    def __eq__(self,b):return self.c==R(b).c
    @classmethod
    def desc(cls,co):return cls(list(reversed(co)))


def interval(v,lo,hi):
    L=U=F(0)
    for c in reversed(v.c):
        pts=(L*lo,L*hi,U*lo,U*hi)
        L,U=min(pts)+c,max(pts)+c
    return L,U


def horner(co,x):
    out=F(0)
    for c in co:out=out*x+c
    return out


def main():
    if not __debug__:
        raise RuntimeError('Run the exact verification without Python optimization (-O).')
    parser = argparse.ArgumentParser(description=__doc__)
    default_data = Path(__file__).resolve().parent.parent / 'data' / 's7_tangent_dual_certificate.json'
    parser.add_argument('--certificate', type=Path, default=default_data)
    args = parser.parse_args()
    data=json.loads(args.certificate.read_text(encoding='utf-8'))
    assert data['octic_coeff_descending']==CO
    lo,hi=map(F,data['q_interval'])
    assert F(13,20)<lo<hi<F(651,1000) and horner(CO,lo)<0<horner(CO,hi)
    # For positive q, octic(q)/q^2 is strictly increasing: all positive-power
    # terms have positive coefficients, and -128/q and -15/q^2 increase.
    # Thus this bracket contains the unique positive root, independently of
    # any choice of a complex algebraic number representation.
    q=R([0,1]);a=R.desc(data['a_coeff_descending']);w=R.desc(data['w_coeff_descending'])
    assert a*(7+q)==1
    assert w*w*(q+1)**2==q*q+6*q+1
    assert w*4*(1-q*q)*(q+1)**2==2*q*q*(q*q+6*q+1)+(3*q-1)*(q+1)**3
    assert F(139,100)<interval(w,lo,hi)[0]<interval(w,lo,hi)[1]<F(7,5)
    assert -2*q*q*w*w+4*(1-q*q)*w-3*q*q-2*q+1==0
    assert -(q+1)**2*w*w+q*q+6*q+1==0
    mu=a*(4+2*q);rho=1+q
    x=[a]*6+[a*rho];sig=[R(-1),R(1),-w,w,R(-1),R(1),R(0)]
    g=[0,0,1,1,2,2,3]
    cross={(0,3),(1,2),(2,5),(3,4)}
    adjacent=[(i,j) for gg in range(4) for i in range(7) if g[i]==gg
              for j in range(7) if g[j]==(gg+1)%4]
    within=[(0,1),(2,3),(4,5)]
    edges=adjacent+within
    W={(i,j):x[i]*x[j]*(q if (i,j) in cross else 1) for i,j in edges}
    h=[(1,1,-1,-1),(1,-1,-1,1)]
    alpha=(w-1)-q*(1+w);beta=(1-w)-q*(1+w)
    z=[]
    for d in h:
        zz=[alpha*d[0]-rho*d[3],beta*(d[0]+d[1]),alpha*d[1]-rho*d[2]]
        z.append([t for u in zz for t in (-u/2,u/2)]+[R(0)])

    permitted_eq={'masssum'}|{f'force{i}' for i in range(7)}
    permitted_ub={f'cap{i}{j}' for i,j in edges if (i,j) not in cross}|{
        f'degree{i}' for i in range(6)}|{'dipole0','dipole1'}
    assert set(data['eq_support'])<=permitted_eq and set(data['ub_support'])<=permitted_ub
    assert len(set(data['eq_support']))==len(data['eq_support'])
    assert len(set(data['ub_support']))==len(data['ub_support'])
    multipliers=data['multipliers']
    assert set(multipliers)==set(data['eq_support'])|set(data['ub_support'])
    y={name:R.desc(v['coeff_descending']) for name,v in multipliers.items()}
    for name in data['ub_support']:
        assert interval(y[name],lo,hi)[1]<0 or y[name]==0
    def mult(name):return y.get(name,R(0))
    force=[mult(f'force{i}') for i in range(7)]
    deg=[mult(f'degree{i}') for i in range(6)]+[R(0)]
    cap={(i,j):mult(f'cap{i}{j}') for i,j in edges}
    dip=[mult(f'dipole{k}') for k in range(2)]
    fw=4*(1-q*q*(1+w));ew=-2*(q+1)**2*w
    assert (dip[0]-dip[1])*ew+(dip[0]+dip[1])*fw==0
    # Thus the two multipliers are a negative common multiple of the
    # supporting dipole weights (1+gamma,1-gamma), gamma=-fw/ew.

    # Stationarity of the 7 mass-derivative coefficients.
    for i in range(7):
        value=mult('masssum')+(mu-2*x[i])*deg[i]
        for j,l in edges:
            if i==j:value-=x[l]*cap[j,l]
            elif i==l:value-=x[j]*cap[j,l]
        assert value==0,('mass',i)
    # Stationarity of each first edge-mass derivative and each phase offset
    # from the raw dipole formula, not from an exported LP matrix.
    phase=[R(0)]*7
    for i,j in edges:
        ds=sig[i]-sig[j]
        in_group=(i,j) in within
        value=cap[i,j]-deg[i]-deg[j]
        if not in_group:value+=force[i]-force[j]
        for k,d in enumerate(h):
            dz=z[k][i]-z[k][j]
            edge_c,phase_c=(ds*ds+dz*dz,2*W[i,j]*ds) if in_group else (
                              2*d[g[i]]*dz*ds,2*d[g[i]]*dz*W[i,j])
            value-=dip[k]*edge_c
            phase[i]-=dip[k]*phase_c;phase[j]+=dip[k]*phase_c
        assert value==0,('edge',i,j)
    assert all(v==0 for v in phase)
    assert sum(x[i]*deg[i] for i in range(6))==-1

    Lin=[R(0)]*7
    for i,j in within:
        tmp=W[i,j]*(sig[i]-sig[j])
        Lin[i]+=tmp;Lin[j]-=tmp
    upper=-sum(force[i]*Lin[i] for i in range(7))
    assert upper==R.desc(data['slope_coeff_descending'])
    L,U=interval(upper,lo,hi)
    assert -F(91,1000)<L<=U<-F(9,100)
    print('Unique positive root bracket and defining relations: PASS (rational).')
    print('All 30 stationarity coefficients: PASS (polynomials mod octic).')
    print('Supporting dipole multiplier ratio: PASS (exact identity).')
    print('All inequality multipliers nonpositive and exact upper slope < -9/100: PASS.')
    print('Independent standard-library certificate verification completed.')


if __name__=='__main__':main()
