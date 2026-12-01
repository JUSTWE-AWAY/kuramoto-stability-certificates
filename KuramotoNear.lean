module

public import KuramotoRational
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative local existence around a non-exact initial angle array. A certified
small residual and explicit positive quadratic margin force an interior minimizer of
the actual energy in a nearby compact gauge ball. The minimizer has exact zero
Kuramoto balance and strictly positive Hessian. No approximate root is assumed to be exact. -/

@[expose] public section

open Finset Filter
open scoped BigOperators Topology

namespace KuramotoCertificate

variable {V W : Type*}

theorem energy_line_deriv (E : Finset (V × V)) (θ z : V → ℝ) :
    HasDerivAt (fun t : ℝ ↦ angleEnergy E (θ + t • z)) (linearPart E θ z) 0 := by
  unfold angleEnergy linearPart
  apply HasDerivAt.fun_sum
  intro e _
  have h1 : HasDerivAt (fun t : ℝ ↦ θ e.1 + t * z e.1) (z e.1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (z e.1)).const_add (θ e.1)
  have h2 : HasDerivAt (fun t : ℝ ↦ θ e.2 + t * z e.2) (z e.2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (z e.2)).const_add (θ e.2)
  have hh := ((h1.sub h2).cos).const_sub (1 : ℝ)
  simpa [neg_mul] using hh

section Bounds

variable [Fintype V]

theorem sum_balance_zero [DecidableEq V] (E : Finset (V × V)) (θ : V → ℝ) :
    ∑ i : V, angleBalance E θ i = 0 := by
  have h := sum_balance_mul E θ (fun _ ↦ (1 : ℝ))
  simpa [linearPart] using h

/-- A finite L1 bound for vertexwise residuals controls the whole linear term. -/
theorem linearPart_lower_of_residual [DecidableEq V] (E : Finset (V × V)) (θ z : V → ℝ)
    (ρ : ℝ) (hres : (∑ i : V, |angleBalance E θ i|) ≤ ρ) :
    -(ρ * ‖z‖) ≤ linearPart E θ z := by
  rw [← sum_balance_mul]
  have hterm (i : V) : -( |angleBalance E θ i| * ‖z‖) ≤ angleBalance E θ i * z i := by
    have hz : |z i| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z i
    have h : |angleBalance E θ i * z i| ≤ |angleBalance E θ i| * ‖z‖ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
    exact (abs_le.mp h).1
  calc
    _ ≤ -((∑ i : V, |angleBalance E θ i|) * ‖z‖) :=
      neg_le_neg (mul_le_mul_of_nonneg_right hres (norm_nonneg _))
    _ = ∑ i : V, -(|angleBalance E θ i| * ‖z‖) := by
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hterm i

/-- Uniform Hessian variation bound in the sup norm, with an explicit constant.
This works for every real angle center, with no differentiability assumption on a certificate. -/
theorem angleQ_perturbation (E : Finset (V × V)) (θ u z : V → ℝ) :
    angleQ E θ z - (8 * (E.card : ℝ) * ‖u‖ * ‖z‖ ^ 2) ≤ angleQ E (θ + u) z := by
  have hterm (e : V × V) :
      |(Real.cos ((θ + u) e.1 - (θ + u) e.2) - Real.cos (θ e.1 - θ e.2)) *
        (z e.1 - z e.2) ^ 2| ≤ 8 * ‖u‖ * ‖z‖ ^ 2 := by
    have hcos : |Real.cos ((θ + u) e.1 - (θ + u) e.2) - Real.cos (θ e.1 - θ e.2)| ≤
        2 * ‖u‖ := by
      calc
        _ ≤ |((θ + u) e.1 - (θ + u) e.2) - (θ e.1 - θ e.2)| := Real.abs_cos_sub_cos_le _ _
        _ = |u e.1 - u e.2| := by
          congr 1
          change θ e.1 + u e.1 - (θ e.2 + u e.2) -
            (θ e.1 - θ e.2) = u e.1 - u e.2
          ring
        _ ≤ _ := abs_diff_le_two_norm u e.1 e.2
    have hz : (z e.1 - z e.2) ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
      rw [← sq_abs (z e.1 - z e.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_diff_le_two_norm z e.1 e.2) 2
    rw [abs_mul, abs_of_nonneg (sq_nonneg (z e.1 - z e.2))]
    calc
      _ ≤ (2 * ‖u‖) * (2 * ‖z‖) ^ 2 :=
        mul_le_mul hcos hz (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hsum : -(8 * (E.card : ℝ) * ‖u‖ * ‖z‖ ^ 2) ≤
      ∑ e ∈ E, (Real.cos ((θ + u) e.1 - (θ + u) e.2) - Real.cos (θ e.1 - θ e.2)) *
        (z e.1 - z e.2) ^ 2 := by
    calc
      _ = ∑ _e ∈ E, -(8 * ‖u‖ * ‖z‖ ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun e _ ↦ (abs_le.mp (hterm e)).1
  simp only [sub_mul, Finset.sum_sub_distrib] at hsum
  change -(8 * (E.card : ℝ) * ‖u‖ * ‖z‖ ^ 2) ≤ angleQ E (θ + u) z - angleQ E θ z at hsum
  linarith

/-- A derivative-zero proof at an interior minimum of the gauge ball. -/
theorem balance_of_gauge_ball_min [DecidableEq V] (E : Finset (V × V)) (θ u : V → ℝ)
    (ref : V) (R : ℝ) (huref : u ref = 0) (hu : ‖u‖ < R)
    (hmin : ∀ y : V → ℝ, y ref = 0 → ‖y‖ ≤ R →
      angleEnergy E (θ + u) ≤ angleEnergy E (θ + y)) :
    ∀ i, angleBalance E (θ + u) i = 0 := by
  have hlinear (z : V → ℝ) (hz : z ref = 0) : linearPart E (θ + u) z = 0 := by
    have hcont : Continuous (fun t : ℝ ↦ u + t • z) := by fun_prop
    have hb : u ∈ Metric.ball (0 : V → ℝ) R := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hu
    have hpre : ∀ᶠ t : ℝ in 𝓝 0, u + t • z ∈ Metric.ball (0 : V → ℝ) R := by
      have hmem : Metric.ball (0 : V → ℝ) R ∈ 𝓝 (u + (0 : ℝ) • z) := by
        apply Metric.isOpen_ball.mem_nhds
        simpa using hb
      exact hcont.continuousAt.tendsto hmem
    have hloc : IsLocalMin (fun t : ℝ ↦ angleEnergy E ((θ + u) + t • z)) 0 := by
      change ∀ᶠ t : ℝ in 𝓝 0, angleEnergy E ((θ + u) + (0 : ℝ) • z) ≤
        angleEnergy E ((θ + u) + t • z)
      filter_upwards [hpre] with t ht
      have htref : (u + t • z) ref = 0 := by simp [huref, hz]
      have htnorm : ‖u + t • z‖ ≤ R := by
        rw [Metric.mem_ball, dist_zero_right] at ht
        exact ht.le
      simpa [add_assoc] using hmin (u + t • z) htref htnorm
    exact hloc.hasDerivAt_eq_zero (energy_line_deriv E (θ + u) z)
  have hother (i : V) (hi : i ≠ ref) : angleBalance E (θ + u) i = 0 := by
    let z : V → ℝ := fun j ↦ if i = j then 1 else 0
    have hz : z ref = 0 := by simp [z, hi]
    have h := hlinear z hz
    rw [← sum_balance_mul] at h
    simpa only [z, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h
  have href : angleBalance E (θ + u) ref = 0 := by
    have htot := sum_balance_zero E (θ + u)
    have hs : (∑ i : V, angleBalance E (θ + u) i) = angleBalance E (θ + u) ref := by
      apply Finset.sum_eq_single ref
      · intro i _ hi
        exact hother i hi
      · intro h
        exact (h (Finset.mem_univ _)).elim
    rwa [hs] at htot
  intro i
  by_cases hi : i = ref
  · rwa [hi]
  · exact hother i hi

/-- A radius, an explicit positive common Hessian margin at the center, and a
small exact residual are sufficient for the existence of a genuine nearby strictly
stable equilibrium. The strict scalar inequality excludes the entire boundary. -/
theorem nearby_equilibrium [DecidableEq V] (E : Finset (V × V)) (θ : V → ℝ) (ref : V)
    (c ρ R : ℝ) (hc : 0 < c) (hR : 0 < R) (hhalf : R < 1 / 2)
    (hres : (∑ i : V, |angleBalance E θ i|) ≤ ρ)
    (hmargin : ∀ z : V → ℝ, z ref = 0 → c * ‖z‖ ^ 2 ≤ angleQ E θ z)
    (hsmall : ρ + 8 * (E.card : ℝ) * R ^ 2 < c * R / 2) :
    ∃ u : V → ℝ, u ref = 0 ∧ ‖u‖ < R ∧
      (∀ i, angleBalance E (θ + u) i = 0) ∧ GaugeStrictPD E (θ + u) ref ∧
      StrictMinModuloRotation E (θ + u) := by
  let S : Set (V → ℝ) := Metric.closedBall 0 R ∩ {z | z ref = 0}
  have hclosed : IsClosed ({z : V → ℝ | z ref = 0} : Set (V → ℝ)) :=
    isClosed_eq (continuous_apply ref) continuous_const
  have hcomp : IsCompact S := (isCompact_closedBall 0 R).inter_right hclosed
  have hzero : (0 : V → ℝ) ∈ S := by
    constructor
    · rw [Metric.mem_closedBall, dist_zero_right, norm_zero]
      exact hR.le
    · rfl
  have hcont : Continuous (fun u : V → ℝ ↦ angleEnergy E (θ + u)) := by
    unfold angleEnergy
    fun_prop
  obtain ⟨u, hu, hmin⟩ := hcomp.exists_isMinOn ⟨0, hzero⟩ hcont.continuousOn
  have hu0 : u ref = 0 := hu.2
  have huR : ‖u‖ ≤ R := by
    have h := hu.1
    rwa [Metric.mem_closedBall, dist_zero_right] at h
  have hule : angleEnergy E (θ + u) ≤ angleEnergy E θ := by
    have h := hmin hzero
    simpa using h
  have huInside : ‖u‖ < R := by
    apply lt_of_le_of_ne huR
    intro hboundary
    have hl := linearPart_lower_of_residual E θ u ρ hres
    have hq := hmargin u hu0
    have hrem := remainder_sum_lower E θ u (huR.trans_lt hhalf)
    have hboundaryPos : 0 < -(ρ * R) + (1/2 : ℝ) * (c * R ^ 2) -
        8 * (E.card : ℝ) * R ^ 3 := by
      have hh := mul_pos (sub_pos.mpr hsmall) hR
      nlinarith [hh]
    rw [← hboundary] at hboundaryPos
    have hinc : 0 < angleEnergy E (θ + u) - angleEnergy E θ := by
      rw [energy_expansion]
      linarith
    exact (not_lt_of_ge hule) (sub_pos.mp hinc)
  have hbal : ∀ i, angleBalance E (θ + u) i = 0 := by
    apply balance_of_gauge_ball_min E θ u ref R hu0 huInside
    intro y hyref hyR
    apply hmin
    exact ⟨by rwa [Metric.mem_closedBall, dist_zero_right], hyref⟩
  have hρ : 0 ≤ ρ := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans hres
  have hrad : 8 * (E.card : ℝ) * R < c / 2 := by
    have hh : 8 * (E.card : ℝ) * R ^ 2 < c * R / 2 := by linarith
    have hmul : (8 * (E.card : ℝ) * R) * R < (c / 2) * R := by nlinarith [hh]
    exact lt_of_mul_lt_mul_right hmul hR.le
  have hpd : GaugeStrictPD E (θ + u) ref := by
    intro z hz hz0
    have hcoef : 0 < c - 8 * (E.card : ℝ) * ‖u‖ := by
      have hh := mul_le_mul_of_nonneg_left huR (by positivity : 0 ≤ 8 * (E.card : ℝ))
      linarith
    have hp : 0 < (c - 8 * (E.card : ℝ) * ‖u‖) * ‖z‖ ^ 2 :=
      mul_pos hcoef (pow_pos (norm_pos_iff.mpr hz0) 2)
    have hq := hmargin z hz
    have hp' := angleQ_perturbation E θ u z
    calc
      0 < (c - 8 * (E.card : ℝ) * ‖u‖) * ‖z‖ ^ 2 := hp
      _ ≤ angleQ E θ z - 8 * (E.card : ℝ) * ‖u‖ * ‖z‖ ^ 2 := by linarith
      _ ≤ _ := hp'
  exact ⟨u, hu0, huInside, hbal, hpd,
    gauge_to_modulo_rotation E (θ + u) ref (strictLocalMin_of_balance_pd E (θ + u) ref hbal hpd)⟩

end Bounds

end KuramotoCertificate

#print axioms KuramotoCertificate.energy_line_deriv
#print axioms KuramotoCertificate.angleQ_perturbation
#print axioms KuramotoCertificate.balance_of_gauge_ball_min
#print axioms KuramotoCertificate.nearby_equilibrium
