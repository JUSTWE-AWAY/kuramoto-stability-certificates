module

public import KuramotoBlowup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Small matrix certificate for the weighted cluster quotient in a deterministic
blowup. The real factor theorem avoids expanding all actual vertices. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace KuramotoCertificate.Blocks

variable {K W : Type*} [Fintype K]

noncomputable def macroWeight (m : K → ℕ) (D : K → K → ℕ) (P : CircleCoords K) (i j : K) : ℝ :=
  (m i : ℝ) * (D i j : ℝ) * P.cosDiff i j

omit [Fintype K] in
theorem macroWeight_symm (m : K → ℕ) (D : K → K → ℕ) (P : CircleCoords K)
    (hs : ∀ i j, m i * D i j = m j * D j i) (i j : K) :
    macroWeight m D P i j = macroWeight m D P j i := by
  have hh : (m i : ℝ) * (D i j : ℝ) = (m j : ℝ) * (D j i : ℝ) := by exact_mod_cast hs i j
  unfold macroWeight
  rw [hh]
  unfold CircleCoords.cosDiff
  ring

theorem quotientDataQ_eq_double (m : K → ℕ) (D : K → K → ℕ) (P : CircleCoords K)
    (hs : ∀ i j, m i * D i j = m j * D j i) (z : K → ℝ) :
    quotientDataQ m D P z = doubleQ (macroWeight m D P) z := by
  rw [doubleQ_eq_action _ z (macroWeight_symm m D P hs)]
  unfold quotientDataQ action macroWeight
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

noncomputable def signedAnchorMatrix [DecidableEq K] (w : K → K → ℝ) (ref i j : K) : ℝ :=
  (if i = j then ∑ a : K, w i a else 0) - w i j + anchor ref i * anchor ref j

theorem matrixQuad_subtraction (M N : K → K → ℝ) (z : K → ℝ) :
    matrixQuad (fun i j ↦ M i j - N i j) z = matrixQuad M z - matrixQuad N z := by
  unfold matrixQuad
  simp only [sub_mul, Finset.sum_sub_distrib]

theorem matrixQuad_diagonal [DecidableEq K] (f z : K → ℝ) :
    matrixQuad (fun i j ↦ if i=j then f i else 0) z = ∑ i : K, f i * z i^2 := by
  unfold matrixQuad
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

theorem signedAnchor_quad [DecidableEq K] (w : K → K → ℝ) (ref : K)
    (hs : ∀ i j, w i j = w j i) (z : K → ℝ) :
    matrixQuad (signedAnchorMatrix w ref) z = doubleQ w z + z ref ^ 2 := by
  unfold signedAnchorMatrix
  rw [matrixQuad_add, matrixQuad_subtraction, matrixQuad_diagonal]
  have ha := rankOne_quad (1 : ℝ) (anchor ref) z
  simp only [one_mul, anchor_dot] at ha
  rw [ha]
  congr 1
  rw [doubleQ_eq_action w z hs]
  unfold matrixQuad action
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem doubleQ_recenter (w : K → K → ℝ) (z : K → ℝ) (a : ℝ) :
    doubleQ w (fun i ↦ z i - a) = doubleQ w z := by
  unfold doubleQ
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show z i - a - (z j - a) = z i - z j by ring]

/-- Exact positive diagonal factorization plus a left inverse of the small matrix
factor is sufficient for strict macro positivity in every nonconstant direction. -/
theorem macroPD_of_factor [Fintype W] [DecidableEq K] (w : K → K → ℝ) (ref : K)
    (hs : ∀ i j, w i j = w j i) (A : W → K → ℝ) (B : K → W → ℝ) (d : W → ℝ)
    (hf : ∀ i j, signedAnchorMatrix w ref i j = ∑ a : W, d a * A a i * A a j)
    (hd : ∀ a, 0 < d a)
    (hl : ∀ i j, (∑ a : W, B i a * A a j) = diagonalIndicator ℝ i j)
    (y : K → ℝ) (hy : ¬ ∃ a, ∀ i, y i = a) : 0 < doubleQ w y := by
  let z : K → ℝ := fun i ↦ y i - y ref
  have hzref : z ref = 0 := sub_self _
  have hz0 : z ≠ 0 := by
    intro hh
    apply hy
    refine ⟨y ref, fun i ↦ ?_⟩
    have hi := congrFun hh i
    change y i-y ref=0 at hi
    exact sub_eq_zero.mp hi
  have hnonzero : ∃ a : W, rowDot A z a ≠ 0 := by
    by_contra h
    have hall (a : W) : rowDot A z a = 0 := by
      by_contra ha
      exact h ⟨a,ha⟩
    apply hz0
    funext i
    have hi := rowDot_leftInverse B A hl z i
    have hr : (fun a ↦ rowDot A z a) = (0 : W→ℝ) := funext hall
    rw [hr] at hi
    simpa [rowDot] using hi.symm
  obtain ⟨a,ha⟩ := hnonzero
  have hpos : 0 < ∑ b : W, d b * (rowDot A z b)^2 := by
    refine Finset.sum_pos' (fun b _ ↦ mul_nonneg (hd b).le (sq_nonneg _)) ?_
    exact ⟨a,mem_univ a,mul_pos (hd a) (sq_pos_of_ne_zero ha)⟩
  have hq : matrixQuad (signedAnchorMatrix w ref) z = ∑ b : W, d b * (rowDot A z b)^2 := by
    have hh : signedAnchorMatrix w ref = fun i j ↦ ∑ b : W, d b * A b i * A b j := by
      funext i j
      exact hf i j
    rw [hh, weightedRows_quad]
  rw [signedAnchor_quad w ref hs, hzref, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] at hq
  have hh : doubleQ w z = doubleQ w y := doubleQ_recenter w y (y ref)
  rw [hh] at hq
  exact hq ▸ hpos

theorem quotientPD_of_factor [Fintype W] [DecidableEq K] (m : K → ℕ) (D : K → K → ℕ)
    (P : CircleCoords K) (ref : K) (hs : ∀ i j, m i * D i j = m j * D j i)
    (A : W → K → ℝ) (B : K → W → ℝ) (d : W → ℝ)
    (hf : ∀ i j, signedAnchorMatrix (macroWeight m D P) ref i j = ∑ a : W, d a * A a i * A a j)
    (hd : ∀ a, 0 < d a)
    (hl : ∀ i j, (∑ a : W, B i a * A a j) = diagonalIndicator ℝ i j) :
    ∀ y : K → ℝ, (¬ ∃ a, ∀ i, y i = a) → 0 < quotientDataQ m D P y := by
  intro y hy
  rw [quotientDataQ_eq_double m D P hs]
  exact macroPD_of_factor (macroWeight m D P) ref (macroWeight_symm m D P hs) A B d hf hd hl y hy

end KuramotoCertificate.Blocks

#print axioms KuramotoCertificate.Blocks.quotientDataQ_eq_double
#print axioms KuramotoCertificate.Blocks.signedAnchor_quad
#print axioms KuramotoCertificate.Blocks.macroPD_of_factor
#print axioms KuramotoCertificate.Blocks.quotientPD_of_factor
