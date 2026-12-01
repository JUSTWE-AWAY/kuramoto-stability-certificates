module

public import KuramotoInput
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Entrywise certificate for the full (gauge-augmented) signed Laplacian.
The arithmetic data are a positive diagonal factor, a rectangular factor, and its left inverse.
Neither positive definiteness nor local minimality is assumed by the certificate theorem. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace KuramotoCertificate

variable {V W : Type*}

/-- Kronecker indicator, also used for exact input over rational numbers. -/
def diagonalIndicator (K : Type*) [Zero K] [One K] [DecidableEq V] (i j : V) : K :=
  if i = j then 1 else 0

noncomputable def rowDot [Fintype V] (A : W → V → ℝ) (z : V → ℝ) (a : W) : ℝ :=
  ∑ i : V, A a i * z i

noncomputable def matrixQuad [Fintype V] (M : V → V → ℝ) (z : V → ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, M i j * z i * z j

noncomputable def anchor [DecidableEq V] (ref i : V) : ℝ := diagonalIndicator ℝ ref i

noncomputable def augLaplacian [DecidableEq V] (E : Finset (V × V))
    (P : CircleCoords V) (ref i j : V) : ℝ :=
  (∑ e ∈ E, P.cosDiff e.1 e.2 * incidence e i * incidence e j) + anchor ref i * anchor ref j

section Arithmetic

variable [Fintype V]

theorem matrixQuad_add (M N : V → V → ℝ) (z : V → ℝ) :
    matrixQuad (fun i j ↦ M i j + N i j) z = matrixQuad M z + matrixQuad N z := by
  unfold matrixQuad
  simp only [add_mul, Finset.sum_add_distrib]

theorem rankOne_quad (w : ℝ) (f z : V → ℝ) :
    matrixQuad (fun i j ↦ w * f i * f j) z = w * (∑ i : V, f i * z i) ^ 2 := by
  unfold matrixQuad
  calc
    _ = ∑ i : V, ∑ j : V, (w * (f i * z i)) * (f j * z j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    _ = ∑ i : V, (w * (f i * z i)) * (∑ j : V, f j * z j) := by
      simp only [Finset.mul_sum]
    _ = (∑ i : V, w * (f i * z i)) * (∑ j : V, f j * z j) := by
      rw [Finset.sum_mul]
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem weightedRows_quad (S : Finset W) (d : W → ℝ) (A : W → V → ℝ) (z : V → ℝ) :
    matrixQuad (fun i j ↦ ∑ a ∈ S, d a * A a i * A a j) z =
      ∑ a ∈ S, d a * (rowDot A z a) ^ 2 := by
  calc
    _ = ∑ i : V, ∑ a ∈ S, ∑ j : V, (d a * A a i * A a j) * z i * z j := by
      unfold matrixQuad
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
    _ = ∑ a ∈ S, ∑ i : V, ∑ j : V, (d a * A a i * A a j) * z i * z j :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact rankOne_quad (d a) (A a) z

theorem anchor_dot [DecidableEq V] (ref : V) (z : V → ℝ) :
    (∑ i : V, anchor ref i * z i) = z ref := by
  simp only [anchor, diagonalIndicator, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- The matrix built from the unordered edges has exactly the intended quadratic form,
plus one squared reference coordinate. -/
theorem augLaplacian_quad [DecidableEq V] (E : Finset (V × V)) (P : CircleCoords V)
    (ref : V) (z : V → ℝ) : matrixQuad (augLaplacian E P ref) z = P.Q E z + z ref ^ 2 := by
  unfold augLaplacian
  rw [matrixQuad_add, weightedRows_quad]
  have hAnchor := rankOne_quad (1 : ℝ) (anchor ref) z
  simp only [one_mul, anchor_dot] at hAnchor
  rw [hAnchor]
  unfold CircleCoords.Q
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [rowDot, sum_incidence_mul]

theorem rowDot_composition [Fintype W] (B : V → W → ℝ) (A : W → V → ℝ)
    (z : V → ℝ) (i : V) :
    rowDot B (fun a ↦ rowDot A z a) i = ∑ j : V, (∑ a : W, B i a * A a j) * z j := by
  unfold rowDot
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  ring

theorem rowDot_leftInverse [Fintype W] [DecidableEq V] (B : V → W → ℝ)
    (A : W → V → ℝ)
    (hleft : ∀ i j, (∑ a : W, B i a * A a j) = diagonalIndicator ℝ i j)
    (z : V → ℝ) (i : V) : rowDot B (fun a ↦ rowDot A z a) i = z i := by
  rw [rowDot_composition]
  simp only [hleft, diagonalIndicator, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

end Arithmetic

/-- Finite factorization certificate: `L + e_ref e_refᵀ = Aᵀ diag(d) A`, `B A = I`,
and each diagonal entry is strictly positive. Thus the only zero of the factored
sum of nonnegative squares is zero, even if some original cosine weights are negative. -/
theorem strictPD_of_factor [Fintype V] [Fintype W] [DecidableEq V]
    (E : Finset (V × V)) (P : CircleCoords V) (ref : V)
    (A : W → V → ℝ) (B : V → W → ℝ) (d : W → ℝ)
    (hfactor : ∀ i j, augLaplacian E P ref i j = ∑ a : W, d a * A a i * A a j)
    (hweights : ∀ a, 0 < d a)
    (hleft : ∀ i j, (∑ a : W, B i a * A a j) = diagonalIndicator ℝ i j) :
    ∀ z : V → ℝ, z ref = 0 → z ≠ 0 → 0 < P.Q E z := by
  intro z hz hz0
  have hnonzero : ∃ a : W, rowDot A z a ≠ 0 := by
    by_contra h
    have hall (a : W) : rowDot A z a = 0 := by
      by_contra ha
      exact h ⟨a, ha⟩
    apply hz0
    funext i
    have hi := rowDot_leftInverse B A hleft z i
    have hrow : (fun a ↦ rowDot A z a) = (0 : W → ℝ) := funext hall
    rw [hrow] at hi
    simpa [rowDot] using hi.symm
  obtain ⟨a, ha⟩ := hnonzero
  have hpos : 0 < ∑ b : W, d b * (rowDot A z b) ^ 2 := by
    refine Finset.sum_pos' (fun b _ ↦ mul_nonneg (hweights b).le (sq_nonneg _)) ?_
    exact ⟨a, Finset.mem_univ _, mul_pos (hweights a) (sq_pos_of_ne_zero ha)⟩
  have hq : matrixQuad (augLaplacian E P ref) z = ∑ b : W, d b * (rowDot A z b) ^ 2 := by
    have hf : augLaplacian E P ref = fun i j ↦ ∑ b : W, d b * A b i * A b j := by
      funext i j
      exact hfactor i j
    rw [hf, weightedRows_quad]
  rw [augLaplacian_quad, hz, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hq
  exact hq ▸ hpos

/-- Main reusable arithmetic certificate for a nonsynchronous strictly stable equilibrium. -/
theorem stable_candidate_of_factor {n : ℕ} [Fintype W] (G : CanonicalGraph n)
    (P : CircleCoords (Fin n)) (ref : Fin n)
    (A : W → Fin n → ℝ) (B : Fin n → W → ℝ) (d : W → ℝ)
    (hfactor : ∀ i j, augLaplacian G.edges P ref i j = ∑ a : W, d a * A a i * A a j)
    (hweights : ∀ a, 0 < d a)
    (hleft : ∀ i j, (∑ a : W, B i a * A a j) = diagonalIndicator ℝ i j)
    (heq : ∀ i, P.balance G.edges i = 0) (hns : P.NonSync) :
    (∀ i, G.dynamics P.angles i = 0) ∧ CircleCoords.AngleNonSync P.angles ∧
      StrictMinModuloRotation G.edges P.angles := by
  exact stable_candidate_modulo G P ref heq
    (strictPD_of_factor G.edges P ref A B d hfactor hweights hleft) hns

end KuramotoCertificate

#print axioms KuramotoCertificate.augLaplacian_quad
#print axioms KuramotoCertificate.rowDot_leftInverse
#print axioms KuramotoCertificate.strictPD_of_factor
#print axioms KuramotoCertificate.stable_candidate_of_factor
