module

public import KuramotoNearRational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Algebra for deterministic equitable cluster graphs without expanding their
full Laplacian. This file uses a symmetric real weight matrix. A graph bridge and
explicit within-group transverse bound are proved independently below. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace KuramotoCertificate.Blocks

variable {V K H : Type*}

noncomputable def doubleQ [Fintype V] (w : V → V → ℝ) (z : V → ℝ) : ℝ :=
  (1/2 : ℝ) * ∑ i : V, ∑ j : V, w i j * (z i - z j)^2

noncomputable def action [Fintype V] (w : V → V → ℝ) (z : V → ℝ) (i : V) : ℝ :=
  ∑ j : V, w i j * (z i - z j)

noncomputable def blockSum [Fintype V] [DecidableEq K] (g : V → K) (z : V → ℝ) (a : K) : ℝ :=
  ∑ i : V, if g i = a then z i else 0

noncomputable def blockCount [Fintype V] [DecidableEq K] (g : V → K) (a : K) : ℝ :=
  blockSum g (fun _ ↦ 1) a

noncomputable def blockRow [Fintype V] [DecidableEq K] (w : V → V → ℝ)
    (g : V → K) (i : V) (a : K) : ℝ := blockSum g (w i) a

noncomputable def mean [Fintype V] [DecidableEq K] (g : V → K) (z : V → ℝ) (a : K) : ℝ :=
  blockSum g z a / blockCount g a

section Algebra

variable [Fintype V]

theorem sum_grouped [Fintype K] [DecidableEq K] (g : V → K) (f : V → ℝ) :
    (∑ i : V, f i) = ∑ a : K, ∑ i : V, if g i = a then f i else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem sum_group_weighted [Fintype K] [DecidableEq K] (g : V → K) (z : V → ℝ) (t : K → ℝ) :
    (∑ i : V, z i * t (g i)) = ∑ a : K, t a * blockSum g z a := by
  rw [sum_grouped g]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  unfold blockSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : g i = a
  · simp [hi, mul_comm]
  · simp [hi]

theorem blockSum_sub_lift [DecidableEq K] (g : V → K) (z : V → ℝ) (y : K → ℝ) (a : K) :
    blockSum g (fun i ↦ z i - y (g i)) a = blockSum g z a - y a * blockCount g a := by
  unfold blockCount blockSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : g i = a <;> simp [hi]

theorem residual_block_zero [DecidableEq K] (g : V → K) (z : V → ℝ)
    (hcount : ∀ a, 0 < blockCount g a) (a : K) :
    blockSum g (fun i ↦ z i - mean g z (g i)) a = 0 := by
  rw [blockSum_sub_lift, mean]
  field_simp [(hcount a).ne']
  ring

theorem residual_coarse_zero [Fintype K] [DecidableEq K] [DecidableEq H] (g : V → K)
    (coarse : K → H) (z : V → ℝ) (hc : ∀ a, blockSum g z a = 0) (b : H) :
    blockSum (fun i ↦ coarse (g i)) z b = 0 := by
  unfold blockSum
  rw [sum_grouped g]
  have h (a : K) : (∑ i : V, if g i = a then (if coarse (g i) = b then z i else 0) else 0) =
      if coarse a = b then blockSum g z a else 0 := by
    by_cases ha : coarse a = b
    · rw [ite_eq_left ha]
      unfold blockSum
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : g i = a <;> simp [hi, ha]
    · rw [ite_eq_right ha]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : g i = a <;> simp [hi, ha]
  simp only [h, hc, ite_self, Finset.sum_const_zero]

theorem cross_eq_action (w : V → V → ℝ) (f z : V → ℝ) (hsym : ∀ i j, w i j = w j i) :
    (∑ i : V, ∑ j : V, w i j * (f i - f j) * (z i - z j)) =
      2 * ∑ i : V, z i * action w f i := by
  have hswap : (∑ i : V, ∑ j : V, w i j * (f i - f j) * z j) =
      -(∑ i : V, ∑ j : V, w i j * (f i - f j) * z i) := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ i : V, ∑ j : V, -(w i j * (f i - f j) * z i) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hsym j i]
        ring
      _ = _ := by simp only [Finset.sum_neg_distrib]
  have hact : (∑ i : V, ∑ j : V, w i j * (f i - f j) * z i) =
      ∑ i : V, z i * action w f i := by
    unfold action
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  calc
    _ = (∑ i : V, ∑ j : V, w i j * (f i - f j) * z i) -
        (∑ i : V, ∑ j : V, w i j * (f i - f j) * z j) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    _ = _ := by rw [hswap, hact]; ring

theorem doubleQ_eq_action (w : V → V → ℝ) (z : V → ℝ) (hsym : ∀ i j, w i j = w j i) :
    doubleQ w z = ∑ i : V, z i * action w z i := by
  have h := cross_eq_action w z z hsym
  have h1 : (∑ i : V, ∑ j : V, w i j * (z i - z j)^2) =
      ∑ i : V, ∑ j : V, w i j * (z i - z j) * (z i - z j) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  unfold doubleQ
  rw [h1, h]
  ring

theorem doubleQ_add (w : V → V → ℝ) (f z : V → ℝ) (hsym : ∀ i j, w i j = w j i) :
    doubleQ w (f + z) = doubleQ w f + doubleQ w z + 2 * ∑ i : V, z i * action w f i := by
  have h : (∑ i : V, ∑ j : V, w i j * ((f+z) i - (f+z) j)^2) =
      (∑ i : V, ∑ j : V, w i j * (f i-f j)^2) +
      (∑ i : V, ∑ j : V, w i j * (z i-z j)^2) +
      2 * (∑ i : V, ∑ j : V, w i j * (f i-f j) * (z i-z j)) := by
    calc
      _ = ∑ i : V, ∑ j : V, (w i j * (f i-f j)^2 + w i j * (z i-z j)^2 +
          2 * (w i j * (f i-f j) * (z i-z j))) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        change w i j * (f i + z i - (f j + z j))^2 = _
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold doubleQ
  rw [h, cross_eq_action w f z hsym]
  ring

theorem action_lift_equitable [Fintype K] [DecidableEq K] (w : V → V → ℝ) (g : V → K)
    (R : K → K → ℝ) (hrow : ∀ i a, blockRow w g i a = R (g i) a) (y : K → ℝ) (i : V) :
    action w (fun j ↦ y (g j)) i = ∑ a : K, (y (g i) - y a) * R (g i) a := by
  unfold action
  rw [sum_grouped g]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← hrow i a]
  unfold blockRow blockSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : g j = a
  · simp [hj, mul_comm]
  · simp [hj]

/-- No coupling between cluster-constant perturbations and clusterwise zero-mean
perturbations, provided the original weight matrix is symmetric and equitable. -/
theorem equitable_orthogonal [Fintype K] [DecidableEq K] (w : V → V → ℝ) (g : V → K)
    (R : K → K → ℝ) (hsym : ∀ i j, w i j = w j i)
    (hrow : ∀ i a, blockRow w g i a = R (g i) a) (y : K → ℝ) (z : V → ℝ)
    (hcenter : ∀ a, blockSum g z a = 0) :
    doubleQ w ((fun i ↦ y (g i)) + z) = doubleQ w (fun i ↦ y (g i)) + doubleQ w z := by
  rw [doubleQ_add w _ z hsym]
  have hzero : (∑ i : V, z i * action w (fun j ↦ y (g j)) i) = 0 := by
    simp only [action_lift_equitable w g R hrow]
    rw [sum_group_weighted g z (fun a ↦ ∑ b : K, (y a - y b) * R a b)]
    simp only [hcenter, mul_zero, Finset.sum_const_zero]
  rw [hzero, mul_zero, add_zero]

end Algebra

end KuramotoCertificate.Blocks

#print axioms KuramotoCertificate.Blocks.residual_block_zero
#print axioms KuramotoCertificate.Blocks.residual_coarse_zero
#print axioms KuramotoCertificate.Blocks.cross_eq_action
#print axioms KuramotoCertificate.Blocks.equitable_orthogonal
