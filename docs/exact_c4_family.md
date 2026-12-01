# Exact finite-angle graph family (old 11/16 regime)

This is an explicit analytic graph realization, not a new lower-bound record. It is an independent check on the density optimizer and the distinction between macro and actual degree. The two interleaved squares belong to the Canale-type regime described in [O'Keeffe, arXiv:2610.21271v2](https://arxiv.org/html/2610.21271v2), §II, so no priority over that construction is claimed.

## Rational data and graph

Take rational \(r=u/v\in(0,1)\), put \(c=(1-r^2)/(1+r^2)\), \(s=2r/(1+r^2)\), and \(\tau=s/c\in(1/2,1)\). These are rational, \(c^2+s^2=1\). Define \(\alpha\in(0,\pi/4)\) by the unit point \(c+is\). Let \(g\) be an integer multiple of the denominator of \(\tau\) and \(h=g(1-\tau)\in\mathbb Z\).

The simple graph has vertex set \(\{A,B\}\times\mathbb Z_4\times\mathbb Z_g\), so \(N=8g\). A whole class \(A_k\) has unit phase \(i^k\), and \(B_k\) has unit phase \(i^k(c+is)\). Within every class take a clique. Between classes of a single type, adjacent cyclic indices are completely joined and opposite indices are not joined. Cross-type edges are:

* \(A_k\)--\(B_k\) and \(A_k\)--\(B_{k-1}\): complete bipartite;
* \(A_k\)--\(B_{k+2}\): none;
* \((A,k,v_1)\)--\((B,k+1,v_2)\) iff \(v_2-v_1\bmod g\in\{0,\ldots,h-1\}\).

The last rule is \(h\)-regular on both sides. Every vertex has degree \(\delta=5g+h-1=(6-\tau)g-1\). The exact ratio is
\[
\mu(G)=\frac{(6-\tau)g-1}{8g-1}.
\]

## Exact equilibrium

Within a class sine differences vanish; the two adjacent same-type classes have opposite sine pulls, which cancel. The cross pull on an \(A_k\) vertex is \(g[s-c+(1-\tau)c]=0\). The cross pull on a \(B_k\) vertex is its negative. Thus equilibrium holds at every individual vertex, not just on average. The eight phases are distinct.

## Full strict Hessian certificate

Let \(H\) be the Hessian of the stated potential. The orthogonal direct sum of the class-constant space and the space of vectors with sum zero within each class is invariant under \(H\): every class adjacency block has constant row and column sums. We check both summands.

For class-constant displacements \(a_k,b_k\), the only nonzero terms are the cross-type blocks. Divide the quadratic form by \(g^2\) and write
\[
L(a,b)=\sum_{k,r_0} h_{r_0}(a_k-b_{k+r_0})^2,\qquad
(h_0,h_1,h_2,h_3)=(c,-(1-\tau)s,0,s).
\]
Use the unitary Fourier basis on \(\mathbb Z_4\). For each mode \(j\) the Hermitian matrix has diagonal \(K=c+\tau s=1/c\) and off-diagonal \(-H_j\), where \(H_j=\sum_{r_0=0}^3 h_{r_0}i^{j r_0}\) (the conjugate on the other side). The eigenvalues are \(K\pm|H_j|\).

* \(H_0=K>0\): one null vector (global rotation), one positive direction.
* \(H_2=c-\tau s\), so \(K>|H_2|\) because \(c,\tau s>0\).
* \(H_1=c-i(2-\tau)s\), \(H_3=\overline{H_1}\), and exact algebra gives
\[
K^2-|H_1|^2=\frac{2\tau^2(2\tau-1)}{1+\tau^2}>0.
\]

All non-rotation class-constant directions are strictly positive.

For the zero-sum-within-class subspace, all full bipartite off-diagonal blocks annihilate the corresponding zero-sum vectors. The own-class clique contributes \(g\) times the identity on that subspace. The signed cross-degree is \(gK\). Only the partial cross blocks can produce off-diagonal action; these form disjoint matches of entire classes \(A_k,B_{k+1}\), with Hessian cross block \(+sR\), where \(R\) is a \(0\)-\(1\), \(h\)-regular bipartite square adjacency. Its operator norm is at most \(h\), from \(\|R\|_2^2\le\|R\|_1\|R\|_\infty=h^2\). Each such matched block is bounded below by
\[
[g(1+K)-s h](\|u\|^2+\|v\|^2)>0
\]
because \(h\le g\), \(s<1\), and \(K>0\). This proves strict positive definiteness on the entire transverse subspace. The whole graph's Hessian is strictly positive modulo precisely the one rotation, independently of a random lift or approximate phases.

## Explicit parameters and limiting degree

A convenient infinite set of rational tangents is generated from \((u,v)=(1,4)\) by twice iterating \((u,v)\mapsto(v,4v+u)\). The expression \(v^2-4uv-u^2\) changes sign at each iteration and equals \(-1\) initially. Thus each chosen pair satisfies \(4uv=(v^2-u^2)+1\), yielding \(\tau=1/2+1/(2g)\) for \(g=v^2-u^2\), and this \(g\) is the reduced denominator of \(\tau\). The examples \((1,4),(17,72),(305,1292),(5473,23184)\) have unbounded class size. For this selection,
\[
\delta=(11g-3)/2,\qquad
\mu(G)=11/16-13/[16(8g-1)]<11/16.
\]

The independent [script](../scripts/exact_c4_family.py) records the rational phase points, adjacency densities, exact equilibrium residuals, all seven grounded macro LDL pivots, Fourier margin, full transverse bound, integer graph parameters and exact comparison with \(\mu_0\); the [four exact instances](../data/exact_c4_certificates.json) are supplied. Run `python -B scripts/exact_c4_family.py` from the repository root for a standard-library replay. The largest selected finite graph is additionally checked end to end in [KuramotoMacroCalibration.lean](../KuramotoMacroCalibration.lean). We report the best actually specified finite graph in that output rather than replacing it by its limiting value. This construction reaches neither \(\mu_0\) nor 0.693.
