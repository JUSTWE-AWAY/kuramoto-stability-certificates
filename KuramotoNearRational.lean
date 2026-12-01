module

public import KuramotoNear
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A fully finite rational certificate for an equilibrium near rational Cartesian
unit-circle data. No exact equilibrium at the supplied center is required. The
factorization has a strictly positive rational shift to certify an explicit margin. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace KuramotoCertificate

variable {V W : Type*}

theorem norm_sq_le_sum_sq [Fintype V] (z : V → ℝ) : ‖z‖ ^ 2 ≤ ∑ i : V, z i ^ 2 := by
  let S := ∑ i : V, z i ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg (z i)
  have hn : ‖z‖ ≤ Real.sqrt S := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg S)).mpr
    intro i
    rw [Real.norm_eq_abs]
    apply (Real.le_sqrt (abs_nonneg _) hS).2
    rw [sq_abs]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j)) (Finset.mem_univ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (Real.sq_sqrt hS)

theorem matrixQuad_scaledIdentity [Fintype V] [DecidableEq V] (c : ℝ) (z : V → ℝ) :
    matrixQuad (fun i j ↦ c * diagonalIndicator ℝ i j) z = c * ∑ i : V, z i ^ 2 := by
  unfold matrixQuad
  calc
    _ = ∑ i : V, c * z i * z i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [diagonalIndicator, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring

/-- Unlike ordinary factorization, a positive rational identity shift certifies a
quantitative Hessian margin. Nonnegative diagonal factors suffice for the remainder. -/
theorem coercivity_of_shifted_factor [Fintype V] [Fintype W] [DecidableEq V]
    (E : Finset (V × V)) (P : CircleCoords V) (ref : V) (A : W → V → ℝ) (d : W → ℝ)
    (c : ℝ) (hc : 0 ≤ c)
    (hfactor : ∀ i j, augLaplacian E P ref i j =
      c * diagonalIndicator ℝ i j + ∑ a : W, d a * A a i * A a j)
    (hd : ∀ a, 0 ≤ d a) :
    ∀ z : V → ℝ, z ref = 0 → c * ‖z‖ ^ 2 ≤ angleQ E P.angles z := by
  intro z hz
  have hm : augLaplacian E P ref = fun i j ↦
      c * diagonalIndicator ℝ i j + ∑ a : W, d a * A a i * A a j := by
    funext i j
    exact hfactor i j
  have hq : matrixQuad (augLaplacian E P ref) z =
      c * (∑ i : V, z i ^ 2) + ∑ a : W, d a * (rowDot A z a) ^ 2 := by
    rw [hm, matrixQuad_add, matrixQuad_scaledIdentity, weightedRows_quad]
  rw [augLaplacian_quad, hz, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hq
  rw [P.angleQ_eq, hq]
  exact (mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq z) hc).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hd a) (sq_nonneg _)))

/-- Any real scalar 1-Lipschitz coordinate retains a separation larger than twice
the perturbation radius. Used below with the sine and cosine of the angles. -/
theorem coordinate_separation_near [Fintype V] (f : ℝ → ℝ)
    (hf : ∀ x y, |f x - f y| ≤ |x - y|) (θ u : V → ℝ) (R : ℝ)
    (hu : ‖u‖ < R) (i j : V) (hsep : 2 * R < |f (θ i) - f (θ j)|) :
    f ((θ + u) i) ≠ f ((θ + u) j) := by
  have hi : |f (θ i) - f ((θ + u) i)| ≤ ‖u‖ := by
    calc
      _ ≤ |θ i - (θ + u) i| := hf _ _
      _ = |u i| := by
        change |θ i - (θ i + u i)| = |u i|
        rw [show θ i - (θ i + u i) = -(u i) by ring, abs_neg]
      _ ≤ _ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i
  have hj : |f ((θ + u) j) - f (θ j)| ≤ ‖u‖ := by
    calc
      _ ≤ |(θ + u) j - θ j| := hf _ _
      _ = |u j| := by
        change |θ j + u j - θ j| = |u j|
        rw [show θ j + u j - θ j = u j by ring]
      _ ≤ _ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u j
  intro heq
  have hle : |f (θ i) - f (θ j)| ≤ 2 * ‖u‖ := by
    calc
      _ = |(f (θ i) - f ((θ + u) i)) + (f ((θ + u) j) - f (θ j))| := by
        rw [heq]
        congr 1
        ring
      _ ≤ |f (θ i) - f ((θ + u) i)| + |f ((θ + u) j) - f (θ j)| := abs_add_le _ _
      _ ≤ _ := by linarith
  linarith

theorem nonsync_of_near [Fintype V] (θ u : V → ℝ) (R : ℝ) (hu : ‖u‖ < R)
    (hsep : ∃ i j, 2 * R < |Real.cos (θ i) - Real.cos (θ j)| ∨
      2 * R < |Real.sin (θ i) - Real.sin (θ j)|) : CircleCoords.AngleNonSync (θ + u) := by
  obtain ⟨i, j, h⟩ := hsep
  refine ⟨i, j, h.elim (fun hc ↦ Or.inl ?_) (fun hs ↦ Or.inr ?_)⟩
  · exact coordinate_separation_near Real.cos Real.abs_cos_sub_cos_le θ u R hu i j hc
  · exact coordinate_separation_near Real.sin Real.abs_sin_sub_sin_le θ u R hu i j hs

/-- Finite exact rational inputs, with a certificate around the supplied center,
not a claim that that center is an exact nonsynchronous equilibrium. -/
structure RationalNearCandidate (n m : ℕ) where
  G : CanonicalGraph n
  phases : RationalPhases (Fin n)
  ref : Fin n
  A : Fin m → Fin n → ℚ
  d : Fin m → ℚ
  margin : ℚ
  residual : ℚ
  radius : ℚ

namespace RationalNearCandidate

variable {n m : ℕ} (C : RationalNearCandidate n m)

def Valid (k : ℕ) : Prop :=
  C.phases.UnitCheck ∧
  (∀ i j, C.phases.augLaplacian C.G.edges C.ref i j = C.margin * diagonalIndicator ℚ i j +
    ∑ a : Fin m, C.d a * C.A a i * C.A a j) ∧
  (∀ a, 0 ≤ C.d a) ∧
  0 < C.margin ∧ 0 < C.radius ∧ C.radius < 1/2 ∧
  (∑ i : Fin n, |C.phases.balance C.G.edges i|) ≤ C.residual ∧
  C.residual + 8 * (C.G.edges.card : ℚ) * C.radius ^ 2 < C.margin * C.radius / 2 ∧
  (∃ i j, 2 * C.radius < |C.phases.c i - C.phases.c j| ∨
    2 * C.radius < |C.phases.s i - C.phases.s j|) ∧
  (∀ i, k ≤ C.G.degree i)

instance (k : ℕ) : Decidable (C.Valid k) := by
  unfold Valid
  infer_instance

def check (k : ℕ) : Bool := decide (C.Valid k)

theorem witness_of_valid {k num den : ℕ} (h : C.Valid k) (hn : 2 ≤ n)
    (hden : 0 < den) (hcross : num * (n - 1) ≤ den * k) :
    ∃ θ : Fin n → ℝ,
      (∀ i, C.G.dynamics θ i = 0) ∧ CircleCoords.AngleNonSync θ ∧
      GaugeStrictPD C.G.edges θ C.ref ∧ StrictMinModuloRotation C.G.edges θ ∧
      (num : ℝ) / den ≤ (C.G.graph.minDegree : ℝ) / ((n - 1 : ℕ) : ℝ) := by
  obtain ⟨hu, hf, hd, hc, hR, hhalf, hres, hsmall, hsep, hdeg⟩ := h
  let P := C.phases.toCircle hu
  let A : Fin m → Fin n → ℝ := fun a i ↦ C.A a i
  let d : Fin m → ℝ := fun a ↦ C.d a
  have hfactor (i j : Fin n) : augLaplacian C.G.edges P C.ref i j =
      (C.margin : ℝ) * diagonalIndicator ℝ i j + ∑ a : Fin m, d a * A a i * A a j := by
    have hh := congrArg (fun r : ℚ ↦ (r : ℝ)) (hf i j)
    simpa only [C.phases.cast_augLaplacian hu, Rat.cast_add, Rat.cast_mul, Rat.cast_sum,
      cast_diagonalIndicator, P, A, d] using hh
  have hd' (a : Fin m) : 0 ≤ d a := by
    change 0 ≤ (C.d a : ℝ)
    exact_mod_cast hd a
  have hc' : 0 < (C.margin : ℝ) := by exact_mod_cast hc
  have hR' : 0 < (C.radius : ℝ) := by exact_mod_cast hR
  have hhalf' : (C.radius : ℝ) < 1/2 := by
    have hh : (C.radius : ℝ) < ((1/2 : ℚ) : ℝ) := (Rat.cast_lt (K := ℝ)).mpr hhalf
    norm_num at hh ⊢
    exact hh
  have hres' : (∑ i : Fin n, |angleBalance C.G.edges P.angles i|) ≤ (C.residual : ℝ) := by
    have hh : ((∑ i : Fin n, |C.phases.balance C.G.edges i| : ℚ) : ℝ) ≤ C.residual := by
      exact_mod_cast hres
    simpa only [Rat.cast_sum, Rat.cast_abs, C.phases.cast_balance hu, P.angleBalance_eq, P] using hh
  have hsmall' : (C.residual : ℝ) + 8 * (C.G.edges.card : ℝ) * (C.radius : ℝ) ^ 2 <
      (C.margin : ℝ) * (C.radius : ℝ) / 2 := by exact_mod_cast hsmall
  have hsep' : ∃ i j, 2 * (C.radius : ℝ) < |Real.cos (P.angles i) - Real.cos (P.angles j)| ∨
      2 * (C.radius : ℝ) < |Real.sin (P.angles i) - Real.sin (P.angles j)| := by
    obtain ⟨i, j, h⟩ := hsep
    refine ⟨i, j, ?_⟩
    rw [P.cos_angles, P.cos_angles, P.sin_angles, P.sin_angles]
    change 2 * (C.radius : ℝ) < |(C.phases.c i : ℝ) - C.phases.c j| ∨
      2 * (C.radius : ℝ) < |(C.phases.s i : ℝ) - C.phases.s j|
    exact_mod_cast h
  have hmargin := coercivity_of_shifted_factor C.G.edges P C.ref A d C.margin hc'.le hfactor hd'
  obtain ⟨u, _, hur, hbal, hpd, hmin⟩ := nearby_equilibrium C.G.edges P.angles C.ref
    C.margin C.residual C.radius hc' hR' hhalf' hres' hmargin hsmall'
  refine ⟨P.angles + u, ?_, nonsync_of_near P.angles u C.radius hur hsep', hpd, hmin,
    C.G.density_lower C.ref hn k num den hdeg hden hcross⟩
  intro i
  rw [C.G.dynamics_eq_neg_balance, hbal i, neg_zero]

theorem witness_of_check {k num den : ℕ} (h : C.check k = true) (hn : 2 ≤ n)
    (hden : 0 < den) (hcross : num * (n - 1) ≤ den * k) :
    ∃ θ : Fin n → ℝ,
      (∀ i, C.G.dynamics θ i = 0) ∧ CircleCoords.AngleNonSync θ ∧
      GaugeStrictPD C.G.edges θ C.ref ∧ StrictMinModuloRotation C.G.edges θ ∧
      (num : ℝ) / den ≤ (C.G.graph.minDegree : ℝ) / ((n - 1 : ℕ) : ℝ) :=
  C.witness_of_valid (of_decide_eq_true h) hn hden hcross

end RationalNearCandidate

end KuramotoCertificate

#print axioms KuramotoCertificate.norm_sq_le_sum_sq
#print axioms KuramotoCertificate.coercivity_of_shifted_factor
#print axioms KuramotoCertificate.nonsync_of_near
#print axioms KuramotoCertificate.RationalNearCandidate.witness_of_valid
#print axioms KuramotoCertificate.RationalNearCandidate.witness_of_check
