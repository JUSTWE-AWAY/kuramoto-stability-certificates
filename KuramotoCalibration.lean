module

public import KuramotoRational
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! CALIBRATION ONLY. The nonsynchronous six-cycle has exact Cartesian phases,
degree 2/5, and a positive factored Hessian. It is not a new density result.
The independent synchronized two-point case also tests the rational checker's rejection. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace KuramotoCertificate.Calibration

def cycle6 : CanonicalGraph 6 where
  edges := {(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5)}
  ordered := by decide

noncomputable def phase6 : CircleCoords (Fin 6) where
  c := ![1, 1/2, -1/2, -1, -1/2, 1/2]
  s := ![0, Real.sqrt 3/2, Real.sqrt 3/2, 0, -Real.sqrt 3/2, -Real.sqrt 3/2]
  unit i := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    fin_cases i <;> norm_num <;> nlinarith [hs]

theorem phase6_cos_edges (e : Fin 6 × Fin 6) (he : e ∈ cycle6.edges) :
    phase6.cosDiff e.1 e.2 = 1/2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  change e ∈ ({(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5)} : Finset (Fin 6 × Fin 6)) at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [CircleCoords.cosDiff, phase6] <;> nlinarith [hs]

theorem phase6_balance (i : Fin 6) : phase6.balance cycle6.edges i = 0 := by
  fin_cases i <;>
    norm_num [CircleCoords.balance, CircleCoords.sinDiff, phase6, cycle6, incidence, Finset.sum_insert] <;> ring

theorem phase6_nonsync : phase6.NonSync := by
  refine ⟨0, 3, Or.inl ?_⟩
  norm_num [phase6]

/-- First row fixes the gauge; remaining rows are the incidence rows of all six edges. -/
noncomputable def A6 : Fin 7 → Fin 6 → ℝ := ![
  ![1, 0, 0, 0, 0, 0],
  ![1, -1, 0, 0, 0, 0],
  ![0, 1, -1, 0, 0, 0],
  ![0, 0, 1, -1, 0, 0],
  ![0, 0, 0, 1, -1, 0],
  ![0, 0, 0, 0, 1, -1],
  ![1, 0, 0, 0, 0, -1]]

/-- Recover the vertex coordinates from the anchor and a spanning path. -/
noncomputable def B6 : Fin 6 → Fin 7 → ℝ := ![
  ![1, 0, 0, 0, 0, 0, 0],
  ![1, -1, 0, 0, 0, 0, 0],
  ![1, -1, -1, 0, 0, 0, 0],
  ![1, -1, -1, -1, 0, 0, 0],
  ![1, -1, -1, -1, -1, 0, 0],
  ![1, -1, -1, -1, -1, -1, 0]]

noncomputable def d6 : Fin 7 → ℝ := ![1, 1/2, 1/2, 1/2, 1/2, 1/2, 1/2]

set_option maxHeartbeats 1000000 in
theorem factor6 (i j : Fin 6) : augLaplacian cycle6.edges phase6 0 i j =
    ∑ a : Fin 7, d6 a * A6 a i * A6 a j := by
  have hh :
      (∑ e ∈ cycle6.edges, phase6.cosDiff e.1 e.2 * incidence e i * incidence e j) =
      ∑ e ∈ cycle6.edges, (1/2 : ℝ) * incidence e i * incidence e j := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [phase6_cos_edges e he]
  unfold augLaplacian
  rw [hh]
  fin_cases i <;> fin_cases j <;>
    norm_num [cycle6, incidence, anchor, diagonalIndicator, A6, d6, Fin.sum_univ_succ,
      Finset.sum_insert]

theorem d6_positive (a : Fin 7) : 0 < d6 a := by
  fin_cases a <;> norm_num [d6]

set_option maxHeartbeats 1000000 in
theorem left6 (i j : Fin 6) : (∑ a : Fin 7, B6 i a * A6 a j) = diagonalIndicator ℝ i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [B6, A6, diagonalIndicator, Fin.sum_univ_succ]

theorem degree6 (i : Fin 6) : cycle6.degree i = 2 := by decide +revert +kernel

theorem minDegree6 : cycle6.graph.minDegree = 2 := by
  apply le_antisymm
  · have h := cycle6.graph.minDegree_le_degree (0 : Fin 6)
    rwa [← cycle6.degree_eq_graph, degree6] at h
  · apply cycle6.minDegree_lower 0
    intro i
    rw [degree6]

/-- Concrete nonsynchronous exact calibration: the cycle's strict Hessian and strict
minimum modulo overall rotation are proved by the reusable finite-factor theorem. -/
theorem six_cycle_calibration :
    (∀ i, cycle6.dynamics phase6.angles i = 0) ∧ CircleCoords.AngleNonSync phase6.angles ∧
    GaugeStrictPD cycle6.edges phase6.angles 0 ∧ StrictMinModuloRotation cycle6.edges phase6.angles ∧
    (cycle6.graph.minDegree : ℝ) / ((6 - 1 : ℕ) : ℝ) = (2/5 : ℝ) := by
  have hpd := strictPD_of_factor cycle6.edges phase6 0 A6 B6 d6 factor6 d6_positive left6
  have hpd' : GaugeStrictPD cycle6.edges phase6.angles 0 := by
    intro z hz hz0
    rw [phase6.angleQ_eq]
    exact hpd z hz hz0
  obtain ⟨hbal, hns, hmin⟩ := stable_candidate_of_factor cycle6 phase6 0 A6 B6 d6 factor6
    d6_positive left6 phase6_balance phase6_nonsync
  exact ⟨hbal, hns, hpd', hmin, by rw [minDegree6]; norm_num⟩

/-- Rational two-point arithmetic data, intentionally synchronized. -/
def rationalSync2 : RationalCandidate 2 2 where
  G := ⟨{(0, 1)}, by decide⟩
  phases := ⟨![1, 1], ![0, 0]⟩
  ref := 0
  A := ![![1, 0], ![1, -1]]
  B := ![![1, 0], ![1, -1]]
  d := ![1, 1]

theorem rationalSync2_other_checks :
    rationalSync2.phases.UnitCheck ∧
    (∀ i, rationalSync2.phases.balance rationalSync2.G.edges i = 0) ∧
    (∀ i j, rationalSync2.phases.augLaplacian rationalSync2.G.edges rationalSync2.ref i j =
      ∑ a : Fin 2, rationalSync2.d a * rationalSync2.A a i * rationalSync2.A a j) ∧
    (∀ a, 0 < rationalSync2.d a) ∧
    (∀ i j, (∑ a : Fin 2, rationalSync2.B i a * rationalSync2.A a j) = diagonalIndicator ℚ i j) ∧
    (∀ i, 1 ≤ rationalSync2.G.degree i) := by decide +kernel

/-- The full rational checker must reject synchronization, despite all other checks passing. -/
theorem rationalSync2_rejected : rationalSync2.check 1 = false := by decide +kernel

end KuramotoCertificate.Calibration

#print axioms KuramotoCertificate.Calibration.factor6
#print axioms KuramotoCertificate.Calibration.left6
#print axioms KuramotoCertificate.Calibration.six_cycle_calibration
#print axioms KuramotoCertificate.Calibration.rationalSync2_other_checks
#print axioms KuramotoCertificate.Calibration.rationalSync2_rejected
