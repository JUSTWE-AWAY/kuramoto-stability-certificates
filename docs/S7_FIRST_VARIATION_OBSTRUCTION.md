# Exact first-variation obstruction at the seven-cluster threshold

Research note, 2026-12-01. The theorem gives a strict negative finite-size slope for a smooth family approaching the published seven-cluster limiting edge pattern. The coefficient is certified by exact algebraic computation and by a separate standard-library rational verifier. Neither a global upper bound nor a new lower bound is claimed; other limiting patterns and nonsmooth rates remain outside the theorem.

## 1. Setup and theorem

Use the notation and macro energy of [O'Keeffe, arXiv:2610.21271v2](https://arxiv.org/html/2610.21271v2) and the [supporting dipole note](SATELLITE_OBSTRUCTION.md). Let $q=q_*$ be the positive root of

$$
P(q)=9q^8+72q^7+288q^6+448q^5+470q^4+88q^3-208q^2-128q-15,
$$

let $w=w_*>0$ with $w^2=(q^2+6q+1)/(q+1)^2$ as in the publication, $a=1/(7+q)$, $\rho=1+q$, and $\mu_0=(4+2q)a$. Use cluster indices $0,1$ in A, $2,3$ in B, $4,5$ in C, $6$ in W. The limiting masses are $x^0=(a,a,a,a,a,a,\rho a)$, the first phase offsets are $\sigma=(-1,1,-w,w,-1,1,0)$, and phases are

$$
\theta_i=g_i\pi/2+t_i(s),\qquad
t_i(s)=s\sigma_i+s^2\tau_i+o(s^2),\qquad s\downarrow0.
$$

The family may have arbitrary expansions $x_i=x_i^0+s\xi_i+o(s)$, $\sum_i x_i=1$, and $W_{ij}=W_{ij}^0+s\omega_{ij}+o(s)$ on adjacent and within-group edges. All edge masses at every $s$ satisfy $0\le W_{ij}\le x_i x_j$. The limiting adjacent edge densities are one except the four crossed edges $03,12,25,34$, which have density $q$; equivalently AB and BC have matrix $\left(\begin{smallmatrix}1&q\\q&1\end{smallmatrix}\right)$ in increasing cluster order. CW and WA are complete. Within-group edges $01,23,45$ have limiting density one. Edges joining opposite main groups may be arbitrary at positive $s$. There are exactly these seven phase clusters.

The degree of cluster $i$ is at most $x_i+\sum_{j\ne i} W_{ij}/x_i$, permitting even a thinned own-cluster block. Let $d_{\min}(s)$ be the minimum actual macro degree.

**Theorem.** If all sufficiently small positive $s$ give exact equilibrium and positive semidefinite macro Hessian, then

$$
\limsup_{s\downarrow0}\frac{d_{\min}(s)-\mu_0}{s}
\le η_*=-0.09056943231928118123530179\ldots<-\frac9{100}.
$$

In particular such a smooth asymptotic family cannot improve even slightly on the published threshold for all sufficiently small $s$. The result allows arbitrary first derivatives of masses and permitted edge masses and arbitrary second offsets of the phases; no fixed mirror symmetry, first-order density template, exact degree equality at $s>0$, or fixed $q(s)$ is assumed. The limiting graph pattern and regularity are essential. The assertion for an unweighted equitable blow-up is at least as strong for its actual degree ratio, which is no greater than its macro degree when own edges are complete.

## 2. Equilibrium identity and the forced scale of opposite edges

Orient each adjacent edge from group $g$ to $g+1$ cyclically. On any edge put $b=t_i-t_j$. Test the exact equilibrium $\sum_j W_{ij}\sin(\theta_j-\theta_i)=0$ against $t_i$ and sum. For cyclic adjacent, within-group and opposite edges the terms are respectively $W_{ij}b\cos b$, $-W_{ij}b\sin b$, and $W_{ij}b\sin b$. Thus the total adjacent cosine mass is exactly

$$
\begin{aligned}
C_{\rm ad}:=\sum_{\rm adj}W_{ij}\cos(\theta_j-\theta_i)
={}&\sum_{\rm in}W_{ij}b\sin b-\sum_{\rm opp}W_{ij}b\sin b\\
&+\sum_{\rm adj}W_{ij}(\sin b-b\cos b).
\end{aligned}\tag{3}
$$

In particular $C_{\rm ad}=O(s^2)$, regardless of the initially unspecified opposite-edge masses. On each pure group dipole $U=(1,0,-1,0)$ and $V=(0,-1,0,1)$ every adjacent difference has square one. For sufficiently small $s$, opposite edges have cosine at most $-1/2$. Their leading negative quadratic energy on $U$ measures all AC edges and on $V$ all BW edges. PSD therefore implies their total mass is $O(s^2)$ (use (3) and the nonnegative left trial energies). Their direct energy on the trials may be safely discarded for an upper bound; their contribution to the second term on the right of (3) is $O(s^4)$.

The limiting S7 pattern is invariant under swapping the signs in every split group. In this involution $\sigma$ changes sign, so $\sum_{\rm adj}W^0_{ij}(\sigma_i-\sigma_j)^3=0$. Write $\Delta v=v_i-v_j$ on an oriented edge. Expanding (3) yields

$$
C_{\rm ad}=s^2 V_0+s^3V_1+o(s^3),\quad
V_0=\sum_{\rm in}W^0(\Delta\sigma)^2,\quad
V_1=\sum_{\rm in}[\omega(\Delta\sigma)^2+2W^0\Delta\sigma\Delta\tau].
\tag{4}
$$

This step avoids all unknown second derivatives of edge masses, which would otherwise appear in the $s^3$ coefficient.

## 3. Critical dipoles give a first-variation linear system

Let the two group-difference vectors be $h_0=(1,1,-1,-1)$ and $h_1=(1,-1,-1,1)$, belonging to the dipoles in §2. Put

$$
\alpha=(w-1)-q(1+w),\quad \beta=(1-w)-q(1+w),
$$

and for each $h=h_k$ define

$$
(\zeta_A,\zeta_B,\zeta_C)=
(\alpha h_0-\rho h_3,\beta(h_0+h_1),\alpha h_1-\rho h_2)
$$

where the subscripts on $h$ in this formula denote coordinates. Let $z^k=(-\zeta_A/2,\zeta_A/2,-\zeta_B/2,\zeta_B/2,-\zeta_C/2,\zeta_C/2,0)$. These are exactly the optimal breathing coordinates in the leading S7 dipole calculation in the [supporting note, §2](SATELLITE_OBSTRUCTION.md#2-invariant-trace-of-the-main-block).

Take fixed trial displacements $y_i=\eta_{g_i}+s z_i^k$. Drop all opposite-edge direct energy, which is nonpositive. The coefficient at order $s^2$ is zero for each trial because $f(q,w)=e(q,w)=0$. Its order-$s^3$ coefficient, using (4), is the linear form

$$
\begin{aligned}
E_k={}&\sum_{\rm in}\left[\omega\left((\Delta\sigma)^2+(\Delta z^k)^2\right)
+2W^0\Delta\sigma\Delta\tau\right]\\
&+2\sum_{i\to j\ \rm adj}h_{k,g_i}\Delta z^k(\omega\Delta\sigma+W^0\Delta\tau).
\end{aligned}\tag{5}
$$

Indeed, the remaining adjacently weighted internal square term at order $s^3$ is $\sum_{\rm adj}W^0\Delta\sigma(\Delta z^k)^2=0$ by the same simultaneous sign-swap symmetry. Intragroup cosine corrections are of order $s^4$ in this trial. Thus PSD implies $E_0\ge0$ and $E_1\ge0$ individually. We do not need to assume the individual second-order adjacent cosine masses or the off-diagonal null-plane corrections; omitting them only relaxes the necessary system.

The first-order force constraint follows immediately by expanding the exact force (opposite mass $O(s^2)$):

$$
\sum_{j\ {\rm out}}\omega_{ij}-\sum_{j\ {\rm in}}\omega_{ji}
=(L^0_{\rm in}\sigma)_i.\tag{6}
$$

All saturated edges ($W^0_{ij}=x_i^0 x_j^0$) have

$$
\omega_{ij}-x_j^0\xi_i-x_i^0\xi_j\le0.\tag{7}
$$

The four crossed unsaturated edges have no first-order capacity restriction. Also $\sum_i\xi_i=0$. Let $m$ be the minimum of the first upper-degree slopes over the six non-anchor clusters (their limiting degree is $\mu_0$). From differentiating $x_i+\sum_{j\ne i}W_{ij}/x_i$ and using the opposite scale,

$$
x_i^0 m+(\mu_0-2x_i^0)\xi_i-\sum_{e\ni i}\omega_e\le0\qquad(0\le i\le5).\tag{8}
$$

An upper bound on $m$ also bounds the stated limsup, even if a family thins the own-cluster block. The finite-dimensional necessary system is precisely (5)–(8) with the mass equality; all variables here are free real, and the inequalities are linear.

## 4. Exact dual certificate

For readability arrange the primal variables as seven $\xi_i$, fifteen $\omega_{ij}$ (twelve adjacent, three within), seven $\tau_i$, and $m$. Label the mass equality `masssum`, the seven equalities (6) `force0` through `force6`, the saturated inequalities (7) `capij` (orient WA as 60,61), the inequalities (8) `degreei`, and the inequalities $-E_k\le0$ as `dipolek`. Write $A X=b$ for equalities, $B X\le0$ for inequalities, and $c^T X=-m$. It suffices to exhibit vectors $y_A,y_B$ such that

$$
A^Ty_A+B^Ty_B=c,\qquad y_B\le0.
$$

Then $-m\ge b^T y_A$, hence $m\le-b^T y_A$. The following specifies a dual supported on 22 rows; unlisted entries are exactly zero. Decimal values are shown only for interpretation; the exact entries are in [s7_tangent_dual_certificate.json](../data/s7_tangent_dual_certificate.json) as rational-coefficient polynomials in the positive octic root.

| Equality row | Multiplier (approx.) | Inequality row | Multiplier (approx.) |
|---|---:|---|---:|
| masssum | -0.6929077064 | cap02, cap13, cap24, cap35 (each) | -1.9622171280 |
| force0 | -1.9831566712 | cap56 | -2.2430104323 |
| force1 | -0.4540927204 | cap60 | -3.0581279016 |
| force4 | 0.1408602808 | cap01 | -4.3729448198 |
| force5 | 1.2623654969 | cap23 | -8.5955262986 |
| force6 | -0.3132324396 | cap45 | -3.3389212059 |
| | | degree0 | -1.8422963904 |
| | | degree1 | -0.3132324396 |
| | | degree2, degree3 (each) | -2.1867675604 |
| | | degree5 | -1.1215052162 |
| | | dipole0 | -0.1357148736 |
| | | dipole1 | -0.1378763204 |

To regenerate the exact certificate (not just the displayed decimals), use [s7_tangent_exact.py](../scripts/s7_tangent_exact.py): form the indicated row vectors from (5)–(8), solve their transpose times the 22 unknown multipliers against $c$ in $\mathbb Q[q]/(P)$, and check all 30 stationarity identities exactly. The selected system has rank 22. The branch $q>0$ is uniquely determined: $P(q)/q^2$ is strictly increasing for $q>0$ (all positive-power coefficients are positive, and $-128/q$ and $-15/q^2$ increase), and the exact bracket endpoint signs differ. The algebraic formula

$$
w=\frac{2q^2(q^2+6q+1)/(q+1)^2+(3q-1)(q+1)}{4(1-q^2)}
$$

is positive in the bracket and satisfies $f=e=0$; its identity was checked modulo $P$. Evaluate each multiplier polynomial and $-b^T y_A$ by rational interval Horner evaluation using the refined positive-root bracket contained in $(0.65056916694479880260,0.65056916694479880263)$. All inequality multiplier upper endpoints are strictly negative. The slope bound lies strictly between $-91/1000$ and $-9/100$, with the displayed approximation $-0.09056943231928118\ldots$. This proves the theorem.

In addition there is an **independent verifier**, [verify_s7_tangent_certificate.py](../scripts/verify_s7_tangent_certificate.py). It uses only the Python standard library, reduces rational-coefficient polynomials modulo $P$ by elementary polynomial arithmetic, and checks the 30 primal-variable stationarity equations directly (seven mass, fifteen edge, seven phase, one objective coefficient). It does not invoke SymPy, an LP solver, or floating-point arithmetic and does not regenerate the dual by elimination. It also checks the root, the defining relations, and every sign by exact rational intervals. This verifies the certificate separately from the generator. The algebraic certificate is therefore reproducible without relying on numerical optimization; the full analytical theorem has not been checked in Lean.

## 5. Records, limitations, and next directions

- The initial HiGHS LP selected the above support; this exploratory calculation and its logs are not included and are not proof inputs. It also imposed additional interface equations, all with zero dual multiplier.
- [Exact certificate](../data/s7_tangent_dual_certificate.json) and [generator](../scripts/s7_tangent_exact.py): exact generation was checked. The generator is optional and requires SymPy.
- [Independent exact readback](../scripts/verify_s7_tangent_certificate.py): run `python -B scripts/verify_s7_tangent_certificate.py` from the repository root; no third-party Python dependency is required.
- Optional independent regeneration: `python -B scripts/s7_tangent_exact.py` after installing SymPy. It checks the supplied data without overwriting them.
- The finite-s degree itself is not bounded globally by this theorem. A family may leave the limiting S7 pattern, use nonvanishing or vanishing satellites not covered here, or fail the derivative hypotheses (for example half-mass shifts of order $s^{1/2}$, or phases with additional intermediate scales). Finite isolated admissible configurations need a direct exact evaluation.
- This theorem is a local mathematical obstruction, not a proof of the public conjecture $\mu_c=\mu_0$. Its scholarly novelty has not been independently established.
