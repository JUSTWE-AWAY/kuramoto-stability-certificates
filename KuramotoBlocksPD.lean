module

public import KuramotoBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A deterministic transverse stability criterion for equitable cluster matrices.
The fine clusters carry constant phases; coarser groups may contain several clusters.
The transverse estimate uses a complete positive within-group weight and the exact
negative cross-group row sum, not an assumed full-graph positivity statement. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace KuramotoCertificate.Blocks

variable {V K H : Type*}

noncomputable def quotientQ [Fintype V] [Fintype K] [DecidableEq K]
    (g : V → K) (R : K → K → ℝ) (y : K → ℝ) : ℝ :=
  ∑ a : K, blockCount g a * (y a * ∑ b : K, (y a - y b) * R a b)

noncomputable def within [DecidableEq H] (h : V → H) (c : H → ℝ) (i j : V) : ℝ :=
  if h i = h j then c (h i) else 0

noncomputable def crossNegative [DecidableEq H] (w : V → V → ℝ) (h : V → H) (i j : V) : ℝ :=
  if h i = h j then 0 else max 0 (-w i j)

section Bounds

variable [Fintype V]

theorem quotientQ_eq [Fintype K] [DecidableEq K] (w : V → V → ℝ) (g : V → K)
    (R : K → K → ℝ) (hsym : ∀ i j, w i j = w j i)
    (hrow : ∀ i a, blockRow w g i a = R (g i) a) (y : K → ℝ) :
    doubleQ w (fun i ↦ y (g i)) = quotientQ g R y := by
  rw [doubleQ_eq_action w _ hsym]
  simp only [action_lift_equitable w g R hrow]
  have hh := sum_group_weighted g (fun _ ↦ (1 : ℝ))
    (fun a ↦ y a * ∑ b : K, (y a - y b) * R a b)
  simp only [one_mul] at hh
  rw [hh]
  unfold quotientQ blockCount
  exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

omit [Fintype V] in
theorem within_symm [DecidableEq H] (h : V → H) (c : H → ℝ) (i j : V) :
    within h c i j = within h c j i := by
  by_cases hij : h i = h j
  · simp [within, hij]
  · have hji := Ne.symm hij
    simp [within, hij, hji]

omit [Fintype V] in
theorem crossNegative_symm [DecidableEq H] (w : V → V → ℝ) (h : V → H)
    (hsym : ∀ i j, w i j = w j i) (i j : V) : crossNegative w h i j = crossNegative w h j i := by
  by_cases hij : h i = h j
  · simp [crossNegative, hij]
  · have hji := Ne.symm hij
    simp [crossNegative, hij, hji, hsym i j]

omit [Fintype V] in
theorem crossNegative_nonneg [DecidableEq H] (w : V → V → ℝ) (h : V → H) (i j : V) :
    0 ≤ crossNegative w h i j := by
  unfold crossNegative
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

theorem within_row [DecidableEq H] (h : V → H) (c : H → ℝ) (i : V) :
    ∑ j : V, within h c i j = c (h i) * blockCount h (h i) := by
  unfold blockCount blockSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : h j = h i
  · simp [within, hj]
  · have hji := Ne.symm hj
    simp [within, hj, hji]

theorem within_dot [DecidableEq H] (h : V → H) (c : H → ℝ) (z : V → ℝ) (i : V) :
    ∑ j : V, within h c i j * z j = c (h i) * blockSum h z (h i) := by
  unfold blockSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : h j = h i
  · simp [within, hj]
  · have hji := Ne.symm hj
    simp [within, hj, hji]

theorem within_centered_energy [DecidableEq H] (h : V → H) (c : H → ℝ) (z : V → ℝ)
    (hcenter : ∀ a, blockSum h z a = 0) :
    doubleQ (within h c) z = ∑ i : V, c (h i) * blockCount h (h i) * z i ^ 2 := by
  rw [doubleQ_eq_action (within h c) z (within_symm h c)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold action
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [within_row, within_dot, hcenter, mul_zero]
  ring

theorem doubleQ_mono (w v : V → V → ℝ) (z : V → ℝ) (hle : ∀ i j, w i j ≤ v i j) :
    doubleQ w z ≤ doubleQ v z := by
  unfold doubleQ
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (hle i j) (sq_nonneg _)) (by norm_num)

theorem doubleQ_sub (w v : V → V → ℝ) (z : V → ℝ) :
    doubleQ (fun i j ↦ w i j - v i j) z = doubleQ w z - doubleQ v z := by
  unfold doubleQ
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

theorem doubleQ_upper_nonnegative (w : V → V → ℝ) (z : V → ℝ)
    (hsym : ∀ i j, w i j = w j i) (hn : ∀ i j, 0 ≤ w i j) :
    doubleQ w z ≤ 2 * ∑ i : V, (∑ j : V, w i j) * z i ^ 2 := by
  have hswap : (∑ i : V, ∑ j : V, w i j * z j^2) = ∑ i : V, ∑ j : V, w i j * z i^2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsym j i]
  have hrow : (∑ i : V, ∑ j : V, w i j * z i^2) = ∑ i : V, (∑ j : V, w i j) * z i^2 := by
    simp only [Finset.sum_mul]
  have hpair (i j : V) : (z i - z j)^2 ≤ 2*(z i^2 + z j^2) := by
    nlinarith [sq_nonneg (z i + z j)]
  unfold doubleQ
  calc
    _ ≤ (1/2 : ℝ) * ∑ i : V, ∑ j : V, w i j * (2*(z i^2 + z j^2)) := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hpair i j) (hn i j)) (by norm_num)
    _ = (1/2 : ℝ) * (2*(∑ i : V, ∑ j : V, w i j * z i^2) +
        2*(∑ i : V, ∑ j : V, w i j * z j^2)) := by
      congr 1
      calc
        _ = ∑ i : V, ∑ j : V, (2 * (w i j * z i^2) + 2*(w i j * z j^2)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = _ := by rw [hswap, hrow]; ring

/-- Quantitative transverse positivity. If each coarse group has a full within-group
weight lower bound and every vertex's negative cross-weight is small enough, each
nonzero coarse-group centered perturbation has strictly positive quadratic energy. -/
theorem transverse_positive [DecidableEq H] (w : V → V → ℝ) (h : V → H)
    (c : H → ℝ) (hsym : ∀ i j, w i j = w j i)
    (hsame : ∀ i j, h i = h j → c (h i) ≤ w i j)
    (hmargin : ∀ i, 0 < c (h i) * blockCount h (h i) -
      2 * ∑ j : V, crossNegative w h i j)
    (z : V → ℝ) (hcenter : ∀ a, blockSum h z a = 0) (hz0 : z ≠ 0) :
    0 < doubleQ w z := by
  have hdom (i j : V) : within h c i j - crossNegative w h i j ≤ w i j := by
    by_cases hij : h i = h j
    · simpa [within, crossNegative, hij] using hsame i j hij
    · simp only [within, crossNegative, hij, ite_false, zero_sub]
      linarith [le_max_right (0 : ℝ) (-w i j)]
  have hlow := doubleQ_mono _ w z hdom
  rw [doubleQ_sub, within_centered_energy h c z hcenter] at hlow
  have hn := doubleQ_upper_nonnegative (crossNegative w h) z
    (crossNegative_symm w h hsym) (crossNegative_nonneg w h)
  have hnonzero : ∃ i : V, z i ≠ 0 := by
    by_contra hh
    apply hz0
    funext i
    by_contra hi
    exact hh ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hnonzero
  have hpos : 0 < ∑ a : V, (c (h a) * blockCount h (h a) -
      2 * ∑ j : V, crossNegative w h a j) * z a^2 := by
    apply Finset.sum_pos' (fun a _ ↦ mul_nonneg (hmargin a).le (sq_nonneg _))
    exact ⟨i, mem_univ i, mul_pos (hmargin i) (sq_pos_of_ne_zero hi)⟩
  have heq : (∑ a : V, c (h a) * blockCount h (h a) * z a^2) -
      2 * (∑ a : V, (∑ j : V, crossNegative w h a j) * z a^2) =
      ∑ a : V, (c (h a) * blockCount h (h a) -
        2 * ∑ j : V, crossNegative w h a j) * z a^2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  linarith

end Bounds

section Full

variable [Fintype V] [Fintype K] [DecidableEq K] [DecidableEq H]

theorem doubleQ_lift_nonneg (w : V → V → ℝ) (g : V → K) (R : K → K → ℝ)
    (hsym : ∀ i j, w i j = w j i) (hrow : ∀ i a, blockRow w g i a = R (g i) a)
    (hmacro : ∀ y : K → ℝ, (¬ ∃ a, ∀ i, y i = a) → 0 < quotientQ g R y)
    (y : K → ℝ) : 0 ≤ doubleQ w (fun i ↦ y (g i)) := by
  by_cases hy : ∃ a, ∀ i, y i = a
  · obtain ⟨a, ha⟩ := hy
    simp [doubleQ, ha]
  · rw [quotientQ_eq w g R hsym hrow]
    exact (hmacro y hy).le

/-- Fine-cluster quotient strict positivity plus the explicit coarse-group
transverse bound certifies all perturbations modulo common rotation. -/
theorem strictPD_of_equitable (w : V → V → ℝ) (g : V → K) (coarse : K → H)
    (R : K → K → ℝ) (c : H → ℝ) (hsym : ∀ i j, w i j = w j i)
    (hrow : ∀ i a, blockRow w g i a = R (g i) a)
    (hcount : ∀ a, 0 < blockCount g a)
    (hmacro : ∀ y : K → ℝ, (¬ ∃ a, ∀ i, y i = a) → 0 < quotientQ g R y)
    (hsame : ∀ i j, coarse (g i) = coarse (g j) → c (coarse (g i)) ≤ w i j)
    (hmargin : ∀ i, 0 < c (coarse (g i)) * blockCount (fun j ↦ coarse (g j)) (coarse (g i)) -
      2 * ∑ j : V, crossNegative w (fun j ↦ coarse (g j)) i j)
    (z : V → ℝ) (hz : ¬ ∃ a, ∀ i, z i = a) : 0 < doubleQ w z := by
  let y : K → ℝ := mean g z
  let r : V → ℝ := fun i ↦ z i - y (g i)
  have hzdec : z = (fun i ↦ y (g i)) + r := by
    funext i
    change z i = y (g i) + (z i - y (g i))
    ring
  have hcent (a : K) : blockSum g r a = 0 := residual_block_zero g z hcount a
  have hcoarse (b : H) : blockSum (fun i ↦ coarse (g i)) r b = 0 :=
    residual_coarse_zero g coarse r hcent b
  have hdec : doubleQ w z = doubleQ w (fun i ↦ y (g i)) + doubleQ w r := by
    rw [hzdec, equitable_orthogonal w g R hsym hrow y r hcent]
  have hmacro_nonneg := doubleQ_lift_nonneg w g R hsym hrow hmacro y
  by_cases hr : r = 0
  · have hyr : ¬ ∃ a, ∀ i, y i = a := by
      rintro ⟨a, ha⟩
      apply hz
      refine ⟨a, fun i ↦ ?_⟩
      have hi := congrFun hzdec i
      rw [hr] at hi
      simpa [ha] using hi
    have hm : 0 < doubleQ w (fun i ↦ y (g i)) := by
      rw [quotientQ_eq w g R hsym hrow]
      exact hmacro y hyr
    rw [hdec, hr]
    simpa [doubleQ] using hm
  · have hp := transverse_positive w (fun i ↦ coarse (g i)) c hsym hsame hmargin r hcoarse hr
    rw [hdec]
    linarith

end Full

end KuramotoCertificate.Blocks

#print axioms KuramotoCertificate.Blocks.quotientQ_eq
#print axioms KuramotoCertificate.Blocks.within_centered_energy
#print axioms KuramotoCertificate.Blocks.transverse_positive
#print axioms KuramotoCertificate.Blocks.strictPD_of_equitable
