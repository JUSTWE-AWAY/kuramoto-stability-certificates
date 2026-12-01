# A dipole obstruction to quadratic-mass satellites at the S7 limit

Supporting mathematical note, 2026-12-01 (the leading dipole calculation is used by [the first-variation note](S7_FIRST_VARIATION_OBSTRUCTION.md)). The statement is **local to a specified asymptotic family**. It does not establish the critical connectivity or a new lower bound. The weighted trace and satellite inequality are independently derived here; academic priority is not claimed.

## 1. Assumptions and statement

Use the Kuramoto graph macrostate conventions in [O'Keeffe, arXiv:2610.21271v2](https://arxiv.org/html/2610.21271v2): masses $x_i>0$ sum to one, symmetric edge densities $0\le P_{ij}\le1$, weighted edge masses $W_{ij}=x_ix_jP_{ij}$, equilibrium $\sum_j W_{ij}\sin(\theta_j-\theta_i)=0$, and quadratic form

$$
H(y)=\sum_{i<j} W_{ij}\cos(\theta_i-\theta_j)(y_i-y_j)^2.
$$

The degree of a cluster is $\sum_j x_jP_{ij}$, including its own cluster. Positive semidefiniteness of $H$ is necessary for strictly stable blow-ups. Let $s\downarrow0$. The seven main clusters have the following limiting data:

| Quadrant | Limiting masses | First-order phase offsets |
| --- | --- | --- |
| A (0) | $a,a$ | $-1,1$ |
| B ($\pi/2$) | $a,a$ | $-w,w$ |
| C ($\pi$) | $a,a$ | $-1,1$ |
| W ($3\pi/2$) | $a(1+q)$ | $0$ |

Here $a=1/(7+q)$, $0<q<1$, and $w\ge0$. Main intragroup links tend to density one. The AB and BC adjacent interfaces have limiting density matrices $\left(\begin{smallmatrix}1&q\\ q&1\end{smallmatrix}\right)$, CW and WA have density one, and opposite main-group edge masses are $O(s^2)$. Main masses and adjacent/intragroup edge masses may have arbitrary regular first-order expansions, not necessarily those in the paper. Main phases are $g\pi/2+s\sigma_i+s^2\tau_i+o(s^2)$ with the displayed $\sigma$. Add a fixed finite number of satellites with respective masses $\kappa_k s^2+o(s^2)$, $\kappa_k>0$, limiting phases and limiting edge densities to the main clusters. There are no other clusters. Satellite–satellite edge densities can be arbitrary.

The public parameters are specified by

$$
\begin{aligned}
 q_*&=0.6505691669447988026\ldots,\
 w_*^2&=(q_*^2+6q_*+1)/(q_*+1)^2,\
 \mu_0&=(4+2q_*)/(7+q_*).
\end{aligned}
$$

The root $q_*$ is the one of the octic in the cited paper; exact rational brackets are checked in [KuramotoBaseline.lean](../KuramotoBaseline.lean) and [exact_macro.py](../scripts/exact_macro.py). In the theorem assume $q\ge q_*$ and every satellite's limiting degree is at least $\mu_0$.

**Theorem.** If the macrostate is exactly balanced for all sufficiently small $s$ and the form $H$ is positive semidefinite, then $q=q_*$ and $w=w_*$. At those values the leading dipole quadratic form, after elimination of the internal deviations and satellite coordinates, cannot be positive definite. In particular no fixed $q>q_*$ in this class gives an asymptotic family with the desired stability. The theorem allows arbitrary first-order changes of the main edge masses and arbitrary satellite attachment profiles satisfying their degree condition.

If $q<q_*$ then the main clusters instead already have limiting minimum degree $\mu(q)<\mu_0$. At $q=q_*$ higher-order effects and finite positive $s$ are not excluded, nor are other limiting main patterns or satellites of other mass scales.

## 2. Invariant trace of the main block

Orient adjacent main edges cyclically A to B to C to W to A. Write $W_{ij}=W^0_{ij}+sW^1_{ij}+o(s)$ and $\theta_i=g(i)\pi/2+s\sigma_i+s^2\tau_i+o(s^2)$. On each oriented adjacent edge

$$
\cos(\theta_j-\theta_i)=s(\sigma_i-\sigma_j)+s^2(\tau_i-\tau_j)+o(s^2),\qquad
\sin(\theta_j-\theta_i)=1+O(s^2).
$$

The leading adjacent flows balance at each main vertex, since intragroup forces vanish at leading order. Each whole adjacent interface has zero aggregate order-$s$ cosine by the symmetry of its limiting edge masses and phase offsets. Let $C_g$ denote its aggregate coefficient at order $s^2$. First-order equilibrium at each main cluster says

$$
\sum_{j\text{ out}}W^1_{ij}-\sum_{j\text{ in}}W^1_{ji}
 =(L_{\rm in}^0\sigma)_i,
$$

where $L_{\rm in}^0$ is the Laplacian of the within-group leading edge masses. Opposite links and the satellites do not contribute to this order. Multiplying by $\sigma_i$ and summing proves

$$
\sum_{\mathrm{adj}}W^1_{ij}(\sigma_i-\sigma_j)
=\sigma^TL_{\rm in}^0\sigma.
$$

Leading equilibrium also gives $\sum_{\mathrm{adj}}W^0_{ij}(\tau_i-\tau_j)=0$. It follows that the sum of the four $C_g$ is the invariant

$$
\sum_{g=0}^3 C_g=\sigma^TL_{\rm in}^0\sigma=4a^2(2+w^2)=:a^2 E.
$$

Take fixed group displacements $\eta=(\eta_A,\eta_B,\eta_C,\eta_W)$ and main trial displacements $y_i=\eta_{g(i)}+s z_i$. For each pair of split halves let $z=(-\zeta_g/2,\zeta_g/2)$; let $z_W=0$. Define $d_g=\eta_g-\eta_{g+1}$ cyclically, and

$$
\alpha=(w-1)-q(1+w),\quad
\beta=(1-w)-q(1+w),\quad
\rho=1+q.
$$

Divide the main part of $H$ by $s^2$ and take the limit. Ignoring opposite-link contributions, which are nonpositive on this scale, the result is

$$
\begin{split}
\sum_g C_g d_g^2+a^2(\zeta_A^2+\zeta_B^2+\zeta_C^2)
-2a^2[&(\alpha d_0-\rho d_3)\zeta_A\\
 &+\beta(d_0+d_1)\zeta_B+(\alpha d_1-\rho d_2)\zeta_C].
\end{split}
$$

For example, on the AB interface the leading cosine coefficient matrix divided by $a^2$ has row sums $(\alpha,-\alpha)$ and column sums $(-\beta,\beta)$; BC has row sums $(\beta,-\beta)$ and column sums $(-\alpha,\alpha)$. CW and WA give $\rho\zeta_C$ and $\rho\zeta_A$, respectively. This proves the cross term directly; the within-group term is one edge of mass $a^2$ per split group. Opposite links have limiting cosine $-1$, so dropping them gives an upper bound on the trial energies even if the coefficients of $s^2$ have no limits.

Now use the two dipoles $U=(1,0,-1,0)$ and $V=(0,1,0,-1)$. Both satisfy $d_g^2=1$ for all $g$, so the direct term is always $a^2E$. Minimizing over the respective $\zeta$ gives the separate upper bounds $a^2[E-2(\alpha+\rho)^2-4\beta^2]$ and $a^2[E-2(\alpha-\rho)^2]$. With

$$
f(q,w)=-2q^2w^2+4(1-q^2)w-3q^2-2q+1,\qquad
e(q,w)=-(q+1)^2w^2+q^2+6q+1,
$$

these are $2a^2(f+e)$ and $2a^2(f-e)$. The algebra agrees with the paper's A.2 dipole conditions, but here it did not require the paper's particular first-order edge perturbation. At $(q_*,w_*)$ both $f$ and $e$ vanish, as follows also by the exact symbolic elimination in the companion script.

## 3. Satellite Schur term

Consider one satellite with limiting neighbors of total mass $r_g$ in group $g$. Write

$$
A=r_0-r_2,\quad B=r_1-r_3,\quad C=\sqrt{A^2+B^2},\quad
p=r_0+r_2,\quad t=r_1+r_3.
$$

Every $0\le r_g\le M:=2a$, since the anchor group has limiting mass $(1+q)a\le2a$. Its limiting degree is $d_s=p+t\ge\mu_0$.

Leading normalized satellite equilibrium forces its phase to align or antialign with the vector $(A,B)$ when $C>0$. Antialignment makes its own diagonal energy negative at order $s^2$ and is impossible under PSD. For alignment, the four signed weights are

$$
v_g=r_g\cos(\theta_{\rm sat}-g\pi/2)
 = (r_0 A/C,r_1B/C,-r_2 A/C,-r_3B/C),
\quad \sum_g v_g=C.
$$

The contribution to the scaled limit is $\kappa\sum_g v_g(\eta_g-y_{\rm sat})^2$. Its minimum over the satellite displacement is $\kappa[\sum_gv_g\eta_g^2-(\sum_gv_g\eta_g)^2/C]$. On the two dipoles its diagonal entries, divided by $\kappa$, are therefore

$$
S_U=A^2(C^2-p^2)/C^3,\qquad S_V=B^2(C^2-t^2)/C^3.
$$

If $C=0$, the leading diagonal for the satellite is zero. The cross term with $U$ is proportional to $p\cos\theta_{\rm sat}$ and with $V$ to $t\sin\theta_{\rm sat}$. Both $p,t>0$ because $p+t\ge\mu_0>2M$ for $q\ge q_*$. At least one cross term is nonzero. Choosing its satellite displacement arbitrarily large but fixed then produces a negative scaled trial energy while all other satellite displacements are fixed; this contradicts PSD for small $s$. Thus $C=0$ cannot occur. The interactions between different satellites are $O(s^4)$, so the individual eliminations are independent at the relevant order.

## 4. Degree-constrained satellite inequality (all attachment profiles)

For four $0\le r_g\le M$, put $D=(p+t)/M$. If $D\ge2$, then

$$
(p^2-A^2)A^2+(t^2-B^2)B^2\ \ge\ 4(D-2)A^2B^2.\tag{1}
$$

Proof. By homogeneity set $M=1$. Write $u=A^2$, $v=B^2$, and $\alpha_0=\min(p,2-p)$, $\beta_0=\min(t,2-t)$. Then $0\le u\le\alpha_0^2$, $0\le v\le\beta_0^2$. The difference of the two sides of (1) is separately concave in $u$ and $v$, hence its minimum over this closed rectangle is attained at a corner. The three axis corners are nonnegative. At the fourth corner, if $p,t\ge1$, then $\alpha_0=2-p$, $\beta_0=2-t$, and $\alpha_0+\beta_0=4-D$. Without loss $\alpha_0\ge\beta_0$. The left side is

$$
4[(1-\alpha_0)\alpha_0^2+(1-\beta_0)\beta_0^2]
 \ge4\beta_0^2(2-\alpha_0-\beta_0)
 \ge4(D-2)\alpha_0^2\beta_0^2.
$$

If $p\le1\le t$, then $\alpha_0=p$, $\beta_0=2-t\le3-D$. The left side is $4(1-\beta_0)\beta_0^2\ge4(D-2)\beta_0^2\ge4(D-2)\alpha_0^2\beta_0^2$. The reflected case is identical; $p,t<1$ cannot occur. This completes the proof.

## 5. One weighted trace excludes the fixed-q improvement

Define

$$
\gamma=-f_w(q_*,w_*)/e_w(q_*,w_*),\qquad c_+=1+\gamma,\quad c_-=1-\gamma.
$$

We have $-.01<\gamma<0$, rigorously using $0.650<q_*<0.651$ and $1.39<w_*<1.40$; a rational bound on its absolute value is below $0.009050$. In particular $c_+,c_->0$. Every satellite has

$$
D\ge\mu_0/M\ge\mu_0/[2/(7+q_*)]=2+q_*.
$$

Since $c_++c_-=2<0.99\cdot4q_*$, (1) implies that its weighted trace on the two dipoles is nonpositive:

$$
C^3(c_+ S_U+c_- S_V)
=(c_++c_-)A^2B^2-c_+(p^2-A^2)A^2-c_-(t^2-B^2)B^2\le0.
$$

The weighted sum of the two limit energies, evaluated with their separately optimized internal and satellite displacements, is therefore bounded above by

$$
4a^2(f+\gamma e).
$$

At $q=q_*$ the latter polynomial in $w$ is strictly concave (quadratic coefficient $-[2q_*^2+\gamma(q_*+1)^2]<0$), is zero at $w_*$, and has derivative zero there by the definition of $\gamma$. Its maximum is zero. For each $w\ge0$ and $q_*\le q<1$,

$$
\partial_q(f+\gamma e)=-(4q+2\gamma(q+1))w^2-8qw-6q-2+\gamma(2q+6)<0.
$$

Thus the weighted sum is negative if $q>q_*$ or if $q=q_*$ and $w\ne w_*$. Because both weights are positive, at least one fixed trial vector then has negative scaled limit/upper limit, hence $H$ is negative on a vector for small enough $s$. At equality $(q_*,w_*)$ the weighted trace is at most zero, which does not permit two strictly positive leading dipole energies; it permits neutrality and is not a statement about the next scale.

### Reproducibility and scope

- [satellite_no_go.py](../scripts/satellite_no_go.py) checks the exact algebra, rational bounds on $\gamma$, and an illustrative 30,625-point rational attachment grid. The grid is not used in the proof of (1). Optional command from the repository root: `python -B scripts/satellite_no_go.py` (with SymPy available).
- The balance-based argument is necessary for a macrostate; negative macro energy also makes any corresponding equitable unweighted blow-up unstable.
- The obstruction cannot rule out an $O(s)$ satellite, a non-vanishing satellite, irregular scaling outside the hypotheses, a different main limiting graph, or an improvement that exists only at finite positive $s$ with $q(s)\to q_*$. It supplies no certified lower bound above $\mu_0$ and has not been formalized in Lean.
