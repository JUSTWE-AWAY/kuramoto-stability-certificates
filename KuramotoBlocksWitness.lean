module

public import KuramotoBlocksGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compressed sufficient certificate for actual simple graphs with equitable
cluster counts and complete coarse groups. Counts and the reduced Hessian can be
proved symbolically, rather than enumerating all vertices or a huge matrix. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace KuramotoCertificate.Blocks

variable {n : ℕ} {K H : Type*} [Fintype K] [DecidableEq K] [DecidableEq H]

theorem coarse_count_eq (g : Fin n → K) (coarse : K → H) (b : H) :
    blockCount (fun i ↦ coarse (g i)) b =
      ∑ a : K, if coarse a = b then blockCount g a else 0 := by
  unfold blockCount blockSum
  rw [sum_grouped g]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : coarse a = b
  · rw [ite_eq_left ha]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : g i = a <;> simp [hi, ha]
  · rw [ite_eq_right ha]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : g i = a <;> simp [hi, ha]

omit [Fintype K] [DecidableEq H] in
theorem surjective_of_positive_counts (g : Fin n → K) (hcount : ∀ a, 0 < blockCount g a) :
    Function.Surjective g := by
  intro a
  by_contra h
  have hn (i : Fin n) : g i ≠ a := fun hi ↦ h ⟨i, hi⟩
  have hz : blockCount g a = 0 := by
    simp [blockCount, blockSum, hn]
  linarith [hcount a]

omit [Fintype K] [DecidableEq K] [DecidableEq H] in
theorem lift_nonsync (g : Fin n → K) (P : CircleCoords K) (hg : Function.Surjective g)
    (hns : P.NonSync) : (liftCoords P g).NonSync := by
  obtain ⟨a, b, hh⟩ := hns
  obtain ⟨i, hi⟩ := hg a
  obtain ⟨j, hj⟩ := hg b
  exact ⟨i, j, by simpa [liftCoords, hi, hj] using hh⟩

omit [DecidableEq K] [DecidableEq H] in
noncomputable def quotientDataQ (m : K → ℕ) (D : K → K → ℕ) (P : CircleCoords K) (y : K → ℝ) : ℝ :=
  ∑ a : K, (m a : ℝ) * (y a * ∑ b : K, (y a-y b) * ((D a b : ℝ) * P.cosDiff a b))

omit [DecidableEq H] in
theorem quotientDataQ_eq (g : Fin n → K) (m : K → ℕ) (D : K → K → ℕ) (P : CircleCoords K)
    (hcount : ∀ a, blockCount g a = (m a : ℝ)) (y : K → ℝ) :
    quotientQ g (fun a b ↦ (D a b : ℝ) * P.cosDiff a b) y = quotientDataQ m D P y := by
  simp only [quotientQ, quotientDataQ, hcount]

omit [DecidableEq K] in
noncomputable def coarseMass (m : K → ℕ) (coarse : K → H) (b : H) : ℝ :=
  ∑ a : K, if coarse a = b then (m a : ℝ) else 0

omit [DecidableEq K] in
noncomputable def negativeDataRow (D : K → K → ℕ) (P : CircleCoords K) (coarse : K → H)
    (a : K) : ℝ :=
  ∑ b : K, if coarse a = coarse b then 0 else (D a b : ℝ) * max 0 (-P.cosDiff a b)

/-- Main compressed certificate. Inputs concern a bona fide simple graph via
symbolically verified cluster sizes and augmented counts. The only large-space
positivity claim is a conclusion; strictness is checked on the small quotient,
plus explicit per-cluster scalar transverse margins. -/
theorem equitable_actual_witness (G : CanonicalGraph n) (P : CircleCoords K)
    (g : Fin n → K) (coarse : K → H) (m : K → ℕ) (D : K → K → ℕ) (c : H → ℝ)
    (ref : Fin n) (k num den : ℕ) (hn : 2 ≤ n) (hden : 0 < den)
    (hcross : num * (n-1) ≤ den*k)
    (hmpos : ∀ a, 0 < m a)
    (hm : ∀ a, blockCount g a = (m a : ℝ))
    (hD : ∀ i a, augCount G g i a = D (g i) a)
    (hclique : ∀ i j, coarse (g i) = coarse (g j) → augAdj G i j)
    (hcos : ∀ a b, coarse a = coarse b → c (coarse a) ≤ P.cosDiff a b)
    (htrans : ∀ a, 0 < c (coarse a) * coarseMass m coarse (coarse a) -
      2 * negativeDataRow D P coarse a)
    (heq : ∀ a, (∑ b : K, (D a b : ℝ) * P.sinDiff a b) = 0)
    (hmacro : ∀ y : K → ℝ, (¬ ∃ a, ∀ i, y i = a) → 0 < quotientDataQ m D P y)
    (hns : P.NonSync) (hdegree : ∀ a, k+1 ≤ ∑ b : K, D a b) :
    (∀ i, G.dynamics (liftCoords P g).angles i = 0) ∧
      CircleCoords.AngleNonSync (liftCoords P g).angles ∧
      GaugeStrictPD G.edges (liftCoords P g).angles ref ∧
      StrictMinModuloRotation G.edges (liftCoords P g).angles ∧
      (num : ℝ) / den ≤ (G.graph.minDegree : ℝ) / ((n-1 : ℕ) : ℝ) := by
  let PP := liftCoords P g
  let W := augWeight G PP
  let R : K → K → ℝ := fun a b ↦ (D a b : ℝ) * P.cosDiff a b
  have hcpos (a : K) : 0 < blockCount g a := by rw [hm]; exact_mod_cast hmpos a
  have hrows (i : Fin n) (a : K) : blockRow W g i a = R (g i) a := by
    rw [show blockRow W g i a = (augCount G g i a : ℝ) * P.cosDiff (g i) a from
      blockRow_augWeight G P g i a, hD i a]
  have hsame (i j : Fin n) (hij : coarse (g i) = coarse (g j)) : c (coarse (g i)) ≤ W i j := by
    have hh := hclique i j hij
    exact (show c (coarse (g i)) ≤ augWeight G PP i j by
      rw [augWeight, ite_eq_left hh]
      exact hcos (g i) (g j) hij)
  have hmass (b : H) : blockCount (fun i ↦ coarse (g i)) b = coarseMass m coarse b := by
    simp only [coarse_count_eq g coarse, coarseMass, hm]
  have hneg (i : Fin n) : (∑ j : Fin n, crossNegative W (fun j ↦ coarse (g j)) i j) =
      negativeDataRow D P coarse (g i) := by
    change (∑ j : Fin n, crossNegative (augWeight G (liftCoords P g)) (fun j ↦ coarse (g j)) i j) = _
    rw [negativeRow_by_cluster G P g coarse]
    simp only [negativeDataRow, hD]
  have hmar (i : Fin n) : 0 < c (coarse (g i)) * blockCount (fun j ↦ coarse (g j)) (coarse (g i)) -
      2 * ∑ j : Fin n, crossNegative W (fun j ↦ coarse (g j)) i j := by
    rw [hmass, hneg]
    exact htrans (g i)
  have hmacro' (y : K → ℝ) (hy : ¬ ∃ a, ∀ i, y i = a) : 0 < quotientQ g R y := by
    rw [show quotientQ g R y = quotientDataQ m D P y from quotientDataQ_eq g m D P hm y]
    exact hmacro y hy
  have hpd : GaugeStrictPD G.edges PP.angles ref := by
    intro z hz hz0
    have hnon : ¬ ∃ a : ℝ, ∀ i, z i = a := by
      rintro ⟨a, ha⟩
      apply hz0
      have ha0 : a = 0 := (ha ref).symm.trans hz
      funext i
      exact (ha i).trans ha0
    rw [PP.angleQ_eq, circleQ_eq_doubleQ]
    exact strictPD_of_equitable W g coarse R c (augWeight_symm G PP) hrows hcpos hmacro'
      hsame hmar z hnon
  have hbal (i : Fin n) : angleBalance G.edges PP.angles i = 0 := by
    change angleBalance G.edges (liftCoords P g).angles i = 0
    rw [angleBalance_by_cluster G P g i]
    simp only [hD, heq]
  have hde (i : Fin n) : k ≤ G.degree i := by
    have hh := augCount_sum_degree G g i
    simp only [hD] at hh
    have hle := hdegree (g i)
    omega
  have hsn := PP.angleNonSync (lift_nonsync g P (surjective_of_positive_counts g hcpos) hns)
  have hmin := gauge_to_modulo_rotation G.edges PP.angles ref
    (strictLocalMin_of_balance_pd G.edges PP.angles ref hbal hpd)
  refine ⟨?_, hsn, hpd, hmin, G.density_lower ref hn k num den hde hden hcross⟩
  intro i
  rw [G.dynamics_eq_neg_balance, hbal i, neg_zero]

end KuramotoCertificate.Blocks

#print axioms KuramotoCertificate.Blocks.coarse_count_eq
#print axioms KuramotoCertificate.Blocks.quotientDataQ_eq
#print axioms KuramotoCertificate.Blocks.equitable_actual_witness
