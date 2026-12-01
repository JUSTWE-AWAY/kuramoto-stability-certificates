# An exact sharp upper bound for the orbit-uniform two-square family

## Theorem (scope and status)

Suppose a strictly stable, nonsynchronous equilibrium of the attractive homogeneous Kuramoto model has phase support consisting of two distinct rotated squares, with equal mass at the four points **within each square**. The total masses of the two squares may be unequal, and the original graph's link densities need not have quarter-turn symmetry. Then its augmented macro-degree is strictly less than \(11/16\) after completion and quarter-turn averaging, and consequently its finite simple-graph connectivity satisfies \(\delta/(N-1)<11/16\).

Conversely, the analytic unweighted graph family in [the companion construction](exact_c4_family.md) gives strictly stable examples of this type with \(\delta/(N-1)\) tending to \(11/16\). Thus the supremum in this explicitly restricted family is exactly \(11/16\); neither finite-angle two-square perturbations nor unequal orbit totals can reach the current public \(\mu_0\) bound.

The proof below is a paper-and-pencil strengthening of the earlier finite rational certificates. It depends on neither the numerical survey nor those certificates. Canale's [2022 paper, §V Lemma 1 and Theorem 2](https://arxiv.org/html/2209.06362v3) exhibits the older 11/16 construction and states optimality in his specific four-edge-weight spinning family. The result here has the explicit broader scope above, but does not prove a global bound, does not cover arbitrary unequal masses at individual corners, and does not assert literature priority.

## 1. Symmetry reduction and stability inequality

We restate the full symmetry reduction here. Let the per-point masses of the squares be \(a,b>0\), \(4(a+b)=1\), and choose their angles as \(k\pi/2\), \(\alpha+k\pi/2\) for \(k\in\mathbb Z_4\), \(0<\alpha\le\pi/4\). Let \(c=\cos\alpha,\ s=\sin\alpha,\ t=s/c\in(0,1]\). Quarter-turn averaging of the aggregate densities preserves balance and strict positive definiteness on the cluster-rotation quotient; it cannot decrease their minimum degree because the masses are invariant under the same permutation. Intra-class densities may be set to 1, and the two same-orbit adjacent links to 1 as well (their cosines are zero, and their opposite sine pulls cancel). These completions do not affect the cluster rotation form.

Write \(X,Y\) for the respective same-orbit opposite densities and \(p_j\in[0,1]\) for the cross density from \(A_k\) to \(B_{k+j}\). Let
\[
u=p_0-p_2,\qquad A=p_0+p_2,\qquad B=p_3+p_1.
\]
Equilibrium at A gives \(p_3-p_1=tu\). The signed cross-row sum is
\[
K=c(p_0-p_2)+s(p_3-p_1)=c(1+t^2)u.
\]
The relative rotation (constant on each square, nonconstant across squares) requires \(K>0\), so \(0<u\le1\). In the odd \(j=1\) Fourier block on the square rotation, divide the matrix by \(ab\); its diagonal terms are \(K-2(a/b)X,\ K-2(b/a)Y\), and its off-diagonal magnitude is
\[
R=c\sqrt{A^2+t^2B^2}.
\]
This follows directly from the four signed cross weights \(cp_0,-sp_1,-cp_2,sp_3\) and the factors \(1,i,-1,-i\); the antipodal same-orbit term gives \(-2(a/b)X\) or \(-2(b/a)Y\). Strict positivity of this block, including its positive diagonal entries, and AM-GM give
\[
\frac abX+\frac baY < K-R=:q,\qquad q>0 .
\tag{1}
\]
The positivity conditions here are necessary without any microscopic criterion. The constraints on the original densities imply
\[
u\le A\le2-u,\quad tu\le B\le2-tu,\quad
A^2+t^2B^2\le u^2(1+t^2)^2.
\tag{2}
\]
In the rest of the proof we may allow \(q=0\) and weak (2).

## 2. Cross sum bound \(A+B\le5/2\)

Set \(B_0=u\sqrt{2+t^2}\). The last constraint in (2), together with \(A\ge u\), implies \(B\le B_0\) and
\[
t^2(B_0-B)(B_0+B)\ge(A-u)(A+u).
\]
For \(0<t\le7/9\) we have \(t^4(2+t^2)\le506611/531441<1\), so \(t^2B_0\le u\). Since \(B_0+B\le2B_0\), \(A+u\ge2u\), and \(A-u,B_0-B\ge0\), the last inequality yields \(B_0-B\ge A-u\). Hence \(A+B\le u(1+\sqrt{2+t^2})\) in this range.

- If \(t\le1/2\), this is at most \(5/2\) as \(u\le1\).
- If \(t\ge1/2\) and \(u\ge3/[2(1+t)]\), the two cap constraints in (2) give \(A+B\le4-(1+t)u\le5/2\).
- For \(1/2\le t\le7/9\) and \(u\le3/[2(1+t)]\), use
\[
3(1+\sqrt{2+t^2})\le5(1+t).
\]
It follows by squaring the equivalent positive inequality \(3\sqrt{2+t^2}\le2+5t\), since the difference of the squared sides is \((2t-1)(8t+14)\ge0\). Thus \(u(1+\sqrt{2+t^2})\le5/2\).
- Finally for \(7/9\le t\le1\) and \(u\le3/[2(1+t)]\), Cauchy–Schwarz and (2) give
\[
A+B\le u\frac{(1+t^2)^{3/2}}{t}
\le\frac32\frac{1+t^2}{t(1+t)}\sqrt{1+t^2}
\le\frac32\frac{65}{56}\sqrt2<\frac52 .
\]
The ratio bound is \(9t^2+65t-56\ge0\), with equality at \(7/9\); the final comparison follows by squaring \(65\sqrt2/56<5/3\).

These cases cover (2), proving the cross sum bound.

## 3. Stronger bound including the slack

Let \(\beta=7/10\). We claim the pointwise stronger inequality
\[
A+B+\beta q\le5/2,\qquad
q=c[u(1+t^2)-\sqrt{A^2+t^2B^2}]\ge0.
\tag{3}
\]
Moreover the inequality is strict if \(q>0\). In this step hold \(t\) fixed. For fixed \(u\), the expression on the left is strictly increasing separately in \(A\) and \(B\). Indeed, putting \(R'=\sqrt{A^2+t^2 B^2}\), its derivatives are \(1-\beta c A/R'>0\) and \(1-\beta c t^2B/R'>0\); use \(A/R'\le1,\ t^2B/R'\le t\le1,\ c\le1\) and \(u>0\). If \(q>0\), increase these coordinates until either \(q=0\) or both upper caps \(A=2-u,\ B=2-tu\) are reached. This is possible while preserving (2): increase one coordinate until its cap or until the ellipse boundary, then the other, with strict increase of the objective whenever a coordinate is increased.

For \(t\le1/2\), both upper caps cannot have \(q>0\). Indeed \(B\le B_0\) from step 2 gives \(2\le u(t+\sqrt{2+t^2})\le2\) at these caps. Equality requires \(t=1/2,u=1,A=1,B=3/2\), where \(q=0\).

For \(1/2\le t\le1\), at both caps consider decreasing \(u\) while maintaining these caps. Write the objective as \(F(u)\). Its derivative is
\[
F'(u)=-(1+t)+\beta c\left[(1+t^2)+\frac{A+t^3B}{\sqrt{A^2+t^2B^2}}\right].
\]
The fraction is at most \(\sqrt{1+t^4}\) by Cauchy–Schwarz. Thus
\[
F'(u)\le -(1+t)+\beta\bigl(\sqrt{1+t^2}+1\bigr)<0 .
\]
The last strict inequality follows by squaring \(7\sqrt{1+t^2}<3+10t\), whose difference of squares is \(51t^2+60t-40>0\) for \(t\ge1/2\). The intermediate bound uses \(c\sqrt{1+t^4}\le1\) since \(t^4\le t^2\). As \(u\) decreases toward zero at the two caps, \(q\) is continuous and is negative at \(u=0\). Hence, starting at positive \(q\), one reaches \(q=0\) at some smaller positive \(u\), with strictly increased \(F\). The lower caps remain valid as \(u\) decreases, and the first root is reached before violating the ellipse constraint.

Consequently from every feasible point with \(q>0\) we can reach a feasible point with \(q=0\) and strictly larger objective. Step 2 bounds the latter objective by \(5/2\). This proves (3) with the stated strictness.

## 4. Uniform slack bound

Using \(A\ge u,\ B\ge tu,\ u\le1\) in the definition of \(q\) gives
\[
\begin{aligned}
q &\le cu[(1+t^2)-\sqrt{1+t^4}]\\
&=\frac{2ut^2}{\sqrt{1+t^2}(1+t^2+\sqrt{1+t^4})}\\
&\le\frac{2t^2}{(1+t^2)^{3/2}(1+1/\sqrt2)}
\le\sqrt2-1<3/7.
\end{aligned}
\]
The penultimate inequality uses \( (1+t^2)/\sqrt2\le\sqrt{1+t^4}\), obtained by squaring. The function \(z/(1+z)^{3/2}\) is increasing on \([0,1]\) (derivative \((1-z/2)/(1+z)^{5/2}\)), so substituting \(z=1\) gives \(\sqrt2-1\). The last comparison is \(\sqrt2<10/7\).

## 5. Convert to the actual upper degree

Let \(x=4a,\ y=4b=1-x\), and \(S=A+B\). The upper augmented degree of an averaged completed macrostate satisfies
\[
4\bar\mu\le \min\{x(3+X)+yS,\ y(3+Y)+xS\}.
\tag{4}
\]
Equation (1) gives \(xX+yY=y(a/b)X+x(b/a)Y\le\max(x,y)q\).

If \(\max(x,y)\le7/10\), average the two bounds in (4) and use (3):
\[
8\bar\mu\le3+S+xX+yY\le3+S+(7/10)q<11/2,
\]
where the last strict inequality holds for a strictly stable state (\(q>0\)).

If one square has mass \(x\ge7/10\) (relabel if necessary), the smaller square's degree in (4) obeys
\[
4\bar\mu\le3(1-x)+x(S+q).
\]
Combining (3) and step 4,
\[
S+q=(S+(7/10)q)+(3/10)q <5/2+9/70=92/35.
\]
Therefore \(4\bar\mu<3-(7/10)(3-92/35)=137/50\), i.e. \(\bar\mu<137/200=0.685<11/16\).

These exhaust the possible orbit totals. Since the actual graph gives an augmented aggregate with minimum degree fraction at least \((\delta+1)/N\ge\delta/(N-1)\), and averaging/completion cannot reduce that fraction, the same strict upper bound holds for the true finite minimum-degree ratio. With the explicit C4 two-orbit construction approaching \(11/16\), sharpness within this family follows.

## Verification boundary

This proof is analytic; earlier independently verified rational interval certificates are corroborating but are not logically needed and are not reproduced here. The only numerical search used was for discovery. Optional exact algebra and derivative checks are in [check_sharp_arithmetic.py](../scripts/check_sharp_arithmetic.py) (SymPy); the finite sharpness instances are replayed by [exact_c4_family.py](../scripts/exact_c4_family.py) with the [supplied data](../data/exact_c4_certificates.json). These checks do not formalize the analytic theorem in Lean. A separate human mathematical review and a priority check against older work are still required. The higher record \(\mu_0\) is obtained using an essentially different near-square support, and is not contradicted by this restricted upper bound.
