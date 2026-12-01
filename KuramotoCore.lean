module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Kuramoto energy: strict stability certificate in a fixed angle chart

Each edge is represented once. The analytic proof works for an arbitrary finite collection
of pairs; a canonical ordered edge list representing a simple undirected graph is a special case.
The chart fixes one reference angle, so only perturbations vanishing at that reference are tested.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace KuramotoCertificate

variable {V : Type*}

/-- Counting-measure energy: each listed edge contributes exactly once. -/
noncomputable def angleEnergy (E : Finset (V × V)) (θ : V → ℝ) : ℝ :=
  ∑ e ∈ E, (1 - Real.cos (θ e.1 - θ e.2))

/-- Signed incidence of one oriented representative of an unordered edge. -/
noncomputable def incidence [DecidableEq V] (e : V × V) (i : V) : ℝ :=
  (if e.1 = i then 1 else 0) - (if e.2 = i then 1 else 0)

/-- The signed sum of sine differences at one vertex (the energy gradient). -/
noncomputable def angleBalance [DecidableEq V] (E : Finset (V × V))
    (θ : V → ℝ) (i : V) : ℝ :=
  ∑ e ∈ E, Real.sin (θ e.1 - θ e.2) * incidence e i

/-- The first-order term of the energy at the given angles. -/
noncomputable def linearPart (E : Finset (V × V)) (θ z : V → ℝ) : ℝ :=
  ∑ e ∈ E, Real.sin (θ e.1 - θ e.2) * (z e.1 - z e.2)

/-- Hessian quadratic form, with one summand per unordered edge. -/
noncomputable def angleQ (E : Finset (V × V)) (θ z : V → ℝ) : ℝ :=
  ∑ e ∈ E, Real.cos (θ e.1 - θ e.2) * (z e.1 - z e.2) ^ 2

/-- Positivity on all nonzero perturbations in the fixed-reference slice. -/
def GaugeStrictPD (E : Finset (V × V)) (θ : V → ℝ) (ref : V) : Prop :=
  ∀ z : V → ℝ, z ref = 0 → z ≠ 0 → 0 < angleQ E θ z

/-- Strict local energy minimum in the fixed-reference angle chart.
The finite-product norm is the supremum norm. -/
def GaugeStrictLocalMin [Fintype V] (E : Finset (V × V)) (θ : V → ℝ)
    (ref : V) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ z : V → ℝ, z ref = 0 → z ≠ 0 → ‖z‖ < ε →
    angleEnergy E θ < angleEnergy E (θ + z)

section Balance

variable [Fintype V] [DecidableEq V]

theorem sum_incidence_mul (e : V × V) (z : V → ℝ) :
    (∑ i : V, incidence e i * z i) = z e.1 - z e.2 := by
  simp only [incidence, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Exact cancellation of the linear variation by the vertexwise equilibrium equations. -/
theorem sum_balance_mul (E : Finset (V × V)) (θ z : V → ℝ) :
    (∑ i : V, angleBalance E θ i * z i) = linearPart E θ z := by
  simp only [angleBalance, Finset.sum_mul, linearPart]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  calc
    _ = Real.sin (θ e.1 - θ e.2) * ∑ i : V, incidence e i * z i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    _ = _ := by rw [sum_incidence_mul]

theorem linearPart_zero (E : Finset (V × V)) (θ z : V → ℝ)
    (h : ∀ i, angleBalance E θ i = 0) : linearPart E θ z = 0 := by
  rw [← sum_balance_mul]
  simp [h]

end Balance

section Analytic

variable [Fintype V]

omit [Fintype V] in
theorem angleQ_smul (E : Finset (V × V)) (θ z : V → ℝ) (a : ℝ) :
    angleQ E θ (a • z) = a ^ 2 * angleQ E θ z := by
  unfold angleQ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  change Real.cos (θ e.1 - θ e.2) * (a * z e.1 - a * z e.2) ^ 2 =
    a ^ 2 * (Real.cos (θ e.1 - θ e.2) * (z e.1 - z e.2) ^ 2)
  ring

omit [Fintype V] in
theorem continuous_angleQ (E : Finset (V × V)) (θ : V → ℝ) :
    Continuous (angleQ E θ) := by
  unfold angleQ
  fun_prop

/-- Finite-dimensional strict positive definiteness gives a uniform quadratic margin.
This is proved by compactness, not supplied as a hypothesis on the energy. -/
theorem strictPD_coercive (E : Finset (V × V)) (θ : V → ℝ) (ref : V)
    (h : GaugeStrictPD E θ ref) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : V → ℝ, z ref = 0 →
      c * ‖z‖ ^ 2 ≤ angleQ E θ z := by
  let S : Set (V → ℝ) := Metric.sphere 0 1 ∩ {z | z ref = 0}
  have hclosed : IsClosed ({z : V → ℝ | z ref = 0} : Set (V → ℝ)) :=
    isClosed_eq (continuous_apply ref) continuous_const
  have hc : IsCompact S := (isCompact_sphere 0 1).inter_right hclosed
  have hnormalized (z : V → ℝ) (hz : z ref = 0) (hz0 : z ≠ 0) :
      (‖z‖⁻¹ : ℝ) • z ∈ S := by
    constructor
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
    · change ((‖z‖⁻¹ : ℝ) • z) ref = 0
      change ‖z‖⁻¹ * z ref = 0
      rw [hz, mul_zero]
  by_cases hs : S.Nonempty
  · obtain ⟨v, hv, hmin⟩ := hc.exists_isMinOn hs (continuous_angleQ E θ).continuousOn
    have hvnorm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv.1
    have hv0 : v ≠ 0 := by
      intro he
      simp [he] at hvnorm
    refine ⟨angleQ E θ v, h v hv.2 hv0, ?_⟩
    intro z hz
    by_cases hz0 : z = 0
    · simp [hz0, angleQ]
    · have hlo : angleQ E θ v ≤ angleQ E θ ((‖z‖⁻¹ : ℝ) • z) :=
        hmin (hnormalized z hz hz0)
      rw [angleQ_smul] at hlo
      have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
      calc
        _ = ‖z‖ ^ 2 * angleQ E θ v := by ring
        _ ≤ ‖z‖ ^ 2 * ((‖z‖⁻¹) ^ 2 * angleQ E θ z) :=
          mul_le_mul_of_nonneg_left hlo (sq_nonneg _)
        _ = _ := by field_simp
  · refine ⟨1, zero_lt_one, ?_⟩
    intro z hz
    by_cases hz0 : z = 0
    · simp [hz0, angleQ]
    · exact (hs ⟨_, hnormalized z hz hz0⟩).elim

end Analytic

/-! Explicit trigonometric remainders avoid treating a positive Hessian as a
definition of local minimality. -/

theorem abs_cos_quadratic_rem (u : ℝ) :
    |1 - Real.cos u - u ^ 2 / 2| ≤ |u| ^ 4 / 24 := by
  have hh := Real.sin_sq_eq_half_sub (u / 2)
  rw [show 2 * (u / 2) = u by ring] at hh
  have he : 1 - Real.cos u - u ^ 2 / 2 =
      2 * ((Real.sin (u / 2) - u / 2) * (Real.sin (u / 2) + u / 2)) := by
    nlinarith [hh]
  have ha : |Real.sin (u / 2) - u / 2| ≤ |u / 2| ^ 3 / 6 := by
    rw [abs_sub_comm]
    exact Real.abs_sub_sin_le _
  have hb : |Real.sin (u / 2) + u / 2| ≤ 2 * |u / 2| := by
    calc
      _ ≤ |Real.sin (u / 2)| + |u / 2| := abs_add_le _ _
      _ ≤ |u / 2| + |u / 2| := add_le_add Real.abs_sin_le_abs le_rfl
      _ = _ := by ring
  calc
    _ = 2 * (|Real.sin (u / 2) - u / 2| * |Real.sin (u / 2) + u / 2|) := by
      rw [he, abs_mul, abs_mul]
      norm_num
    _ ≤ 2 * ((|u / 2| ^ 3 / 6) * (2 * |u / 2|)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul ha hb (abs_nonneg _) (by positivity)) (by norm_num)
    _ = _ := by rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- Error after subtracting the linear and quadratic terms of one edge energy. -/
noncomputable def edgeRem (d u : ℝ) : ℝ :=
  1 - Real.cos (d + u) - (1 - Real.cos d) - Real.sin d * u -
    Real.cos d * u ^ 2 / 2

theorem abs_edgeRem_le (d u : ℝ) (hu : |u| ≤ 1) : |edgeRem d u| ≤ |u| ^ 3 := by
  have he : edgeRem d u = Real.cos d * (1 - Real.cos u - u ^ 2 / 2) +
      Real.sin d * (Real.sin u - u) := by
    unfold edgeRem
    rw [Real.cos_add]
    ring
  have hs : |Real.sin u - u| ≤ |u| ^ 3 / 6 := by
    rw [abs_sub_comm]
    exact Real.abs_sub_sin_le _
  rw [he]
  calc
    _ ≤ |Real.cos d * (1 - Real.cos u - u ^ 2 / 2)| +
        |Real.sin d * (Real.sin u - u)| := abs_add_le _ _
    _ = |Real.cos d| * |1 - Real.cos u - u ^ 2 / 2| +
        |Real.sin d| * |Real.sin u - u| := by simp only [abs_mul]
    _ ≤ 1 * |1 - Real.cos u - u ^ 2 / 2| + 1 * |Real.sin u - u| := by
      exact add_le_add (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one d) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one d) (abs_nonneg _))
    _ ≤ |u| ^ 4 / 24 + |u| ^ 3 / 6 := by
      have h := add_le_add (abs_cos_quadratic_rem u) hs
      simpa only [one_mul] using h
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hu (pow_nonneg (abs_nonneg u) 3)
      nlinarith [h, pow_nonneg (abs_nonneg u) 3]

section LocalMinimum

variable [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem energy_expansion (E : Finset (V × V)) (θ z : V → ℝ) :
    angleEnergy E (θ + z) - angleEnergy E θ = linearPart E θ z +
      (1 / 2 : ℝ) * angleQ E θ z +
      ∑ e ∈ E, edgeRem (θ e.1 - θ e.2) (z e.1 - z e.2) := by
  calc
    _ = ∑ e ∈ E, (Real.sin (θ e.1 - θ e.2) * (z e.1 - z e.2) +
        (1 / 2 : ℝ) * (Real.cos (θ e.1 - θ e.2) * (z e.1 - z e.2) ^ 2) +
        edgeRem (θ e.1 - θ e.2) (z e.1 - z e.2)) := by
      unfold angleEnergy
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      change 1 - Real.cos (θ e.1 + z e.1 - (θ e.2 + z e.2)) -
        (1 - Real.cos (θ e.1 - θ e.2)) = _
      rw [show θ e.1 + z e.1 - (θ e.2 + z e.2) =
        (θ e.1 - θ e.2) + (z e.1 - z e.2) by ring]
      unfold edgeRem
      ring
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, linearPart, angleQ]

omit [DecidableEq V] in
theorem abs_diff_le_two_norm (z : V → ℝ) (i j : V) :
    |z i - z j| ≤ 2 * ‖z‖ := by
  have hi : |z i| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z i
  have hj : |z j| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z j
  calc
    _ ≤ |z i| + |z j| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (z i) (-z j)
    _ ≤ ‖z‖ + ‖z‖ := add_le_add hi hj
    _ = _ := by ring

omit [DecidableEq V] in
theorem remainder_sum_lower (E : Finset (V × V)) (θ z : V → ℝ) (hz : ‖z‖ < 1 / 2) :
    -(8 * (E.card : ℝ) * ‖z‖ ^ 3) ≤
      ∑ e ∈ E, edgeRem (θ e.1 - θ e.2) (z e.1 - z e.2) := by
  have hterm (e : V × V) : |edgeRem (θ e.1 - θ e.2) (z e.1 - z e.2)| ≤ 8 * ‖z‖ ^ 3 := by
    have hdiff := abs_diff_le_two_norm z e.1 e.2
    have hu : |z e.1 - z e.2| ≤ 1 := by linarith
    calc
      _ ≤ |z e.1 - z e.2| ^ 3 := abs_edgeRem_le _ _ hu
      _ ≤ (2 * ‖z‖) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hdiff 3
      _ = _ := by ring
  calc
    _ = ∑ _e ∈ E, -(8 * ‖z‖ ^ 3) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := Finset.sum_le_sum fun e _ ↦ (abs_le.mp (hterm e)).1

/-- An explicit analytic bridge: a positive quadratic margin on the fixed slice,
together with exact vertexwise balance, yields a genuine strict local energy minimum. -/
theorem strictLocalMin_of_coercive (E : Finset (V × V)) (θ : V → ℝ) (ref : V)
    (heq : ∀ i, angleBalance E θ i = 0) (c : ℝ) (hc : 0 < c)
    (hmargin : ∀ z : V → ℝ, z ref = 0 → c * ‖z‖ ^ 2 ≤ angleQ E θ z) :
    GaugeStrictLocalMin E θ ref := by
  let ε : ℝ := min (1 / 2) (c / (16 * ((E.card : ℝ) + 1)))
  have hden : 0 < 16 * ((E.card : ℝ) + 1) := by positivity
  refine ⟨ε, lt_min (by norm_num) (div_pos hc hden), ?_⟩
  intro z hz hz0 hsmall
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h1 : ‖z‖ < 1 / 2 := hsmall.trans_le (min_le_left _ _)
  have h2 : ‖z‖ < c / (16 * ((E.card : ℝ) + 1)) :=
    hsmall.trans_le (min_le_right _ _)
  have hcoef : 0 < c / 2 - 8 * (E.card : ℝ) * ‖z‖ := by
    have hd := (lt_div_iff₀ hden).mp h2
    nlinarith
  have hp : 0 < (c / 2 - 8 * (E.card : ℝ) * ‖z‖) * ‖z‖ ^ 2 :=
    mul_pos hcoef (pow_pos hr 2)
  apply sub_pos.mp
  rw [energy_expansion, linearPart_zero E θ z heq, zero_add]
  calc
    0 < (c / 2 - 8 * (E.card : ℝ) * ‖z‖) * ‖z‖ ^ 2 := hp
    _ = (1 / 2 : ℝ) * (c * ‖z‖ ^ 2) - 8 * (E.card : ℝ) * ‖z‖ ^ 3 := by ring
    _ ≤ _ := by
      rw [sub_eq_add_neg]
      exact add_le_add (mul_le_mul_of_nonneg_left (hmargin z hz) (by norm_num))
        (remainder_sum_lower E θ z h1)

/-- Main angle-chart certificate: exact balance and honest strict positive definiteness
on the reference slice imply a strict local minimum of the actual Kuramoto energy. -/
theorem strictLocalMin_of_balance_pd (E : Finset (V × V)) (θ : V → ℝ) (ref : V)
    (heq : ∀ i, angleBalance E θ i = 0) (hpd : GaugeStrictPD E θ ref) :
    GaugeStrictLocalMin E θ ref := by
  obtain ⟨c, hc, hmargin⟩ := strictPD_coercive E θ ref hpd
  exact strictLocalMin_of_coercive E θ ref heq c hc hmargin

end LocalMinimum

end KuramotoCertificate

#print axioms KuramotoCertificate.sum_balance_mul
#print axioms KuramotoCertificate.strictPD_coercive
#print axioms KuramotoCertificate.abs_edgeRem_le
#print axioms KuramotoCertificate.strictLocalMin_of_coercive
#print axioms KuramotoCertificate.strictLocalMin_of_balance_pd
