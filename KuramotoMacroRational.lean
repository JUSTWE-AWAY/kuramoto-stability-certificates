module

public import KuramotoMacroMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fully rational compressed certificate, for an exact macro equilibrium and
deterministic finite undirected unweighted blowup. The checker depends only on
the number of clusters, not on the order of the resulting graph. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace KuramotoCertificate.Blocks

structure RationalMacroCandidate (k h rows : ℕ) where
  copies : Fin k → ℕ
  cycleSize : ℕ
  coarse : Fin k → Fin h
  width : Fin k → Fin k → ℕ
  phases : RationalPhases (Fin k)
  cosLower : Fin h → ℚ
  ref : Fin k
  A : Fin rows → Fin k → ℚ
  B : Fin k → Fin rows → ℚ
  d : Fin rows → ℚ

namespace RationalMacroCandidate

variable {k h rows : ℕ} (C : RationalMacroCandidate k h rows)

def sizes (a : Fin k) : ℕ := C.copies a * C.cycleSize

def vertexCount : ℕ := ∑ a : Fin k, C.sizes a

def D (a b : Fin k) : ℕ := Blowup.counts C.copies C.cycleSize C.coarse C.width a b

theorem vertexCount_eq_N : C.vertexCount = Blowup.N C.copies C.cycleSize := by
  rw [Blowup.N_eq]
  rfl

theorem symm_counts (hs : ∀ a b, C.width a b = C.width b a) (a b : Fin k) :
    C.sizes a * C.D a b = C.sizes b * C.D b a := by
  unfold sizes D Blowup.counts
  by_cases hc : C.coarse a = C.coarse b
  · simp only [hc, ite_true]
    ring
  · have hc' := Ne.symm hc
    simp only [hc, hc', ite_false]
    rw [hs a b]
    ring

def ratWeight (a b : Fin k) : ℚ := (C.sizes a : ℚ) * (C.D a b : ℚ) * C.phases.cosDiff a b

def ratMatrix (i j : Fin k) : ℚ :=
  (if i=j then ∑ b : Fin k, C.ratWeight i b else 0) - C.ratWeight i j +
    diagonalIndicator ℚ C.ref i * diagonalIndicator ℚ C.ref j

def ratCoarseMass (b : Fin h) : ℚ := ∑ a : Fin k, if C.coarse a=b then (C.sizes a : ℚ) else 0

def ratNegativeRow (a : Fin k) : ℚ :=
  ∑ b : Fin k, if C.coarse a=C.coarse b then 0 else
    (C.D a b : ℚ) * max 0 (-C.phases.cosDiff a b)

theorem cast_weight (hu : C.phases.UnitCheck) (a b : Fin k) :
    (C.ratWeight a b : ℝ) = macroWeight C.sizes C.D (C.phases.toCircle hu) a b := by
  simp only [ratWeight, macroWeight, Rat.cast_mul, Rat.cast_natCast, C.phases.cast_cosDiff hu]

theorem cast_matrix (hu : C.phases.UnitCheck) (i j : Fin k) :
    (C.ratMatrix i j : ℝ) = signedAnchorMatrix (macroWeight C.sizes C.D (C.phases.toCircle hu)) C.ref i j := by
  unfold ratMatrix signedAnchorMatrix
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, C.cast_weight hu, cast_diagonalIndicator, anchor]
  by_cases hij : i=j <;> simp [hij, Rat.cast_sum, C.cast_weight hu]

theorem cast_coarseMass (b : Fin h) : (C.ratCoarseMass b : ℝ) = coarseMass C.sizes C.coarse b := by
  unfold ratCoarseMass coarseMass
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> simp

theorem cast_negativeRow (hu : C.phases.UnitCheck) (a : Fin k) :
    (C.ratNegativeRow a : ℝ) = negativeDataRow C.D (C.phases.toCircle hu) C.coarse a := by
  unfold ratNegativeRow negativeDataRow
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> simp [Rat.cast_max, C.phases.cast_cosDiff hu]

def Valid (degree : ℕ) : Prop :=
  2 ≤ C.vertexCount ∧ 0 < C.cycleSize ∧ (∀ a, 0 < C.copies a) ∧
  (∀ a b, C.width a b ≤ C.cycleSize) ∧ (∀ a b, C.width a b = C.width b a) ∧
  C.phases.UnitCheck ∧ C.phases.NonSyncCheck ∧
  (∀ a b, C.coarse a=C.coarse b → C.cosLower (C.coarse a) ≤ C.phases.cosDiff a b) ∧
  (∀ a, 0 < C.cosLower (C.coarse a) * C.ratCoarseMass (C.coarse a) - 2 * C.ratNegativeRow a) ∧
  (∀ a, (∑ b : Fin k, (C.D a b : ℚ)*C.phases.sinDiff a b) = 0) ∧
  (∀ i j, C.ratMatrix i j = ∑ a : Fin rows, C.d a*C.A a i*C.A a j) ∧
  (∀ a, 0 < C.d a) ∧
  (∀ i j, (∑ a : Fin rows, C.B i a*C.A a j) = diagonalIndicator ℚ i j) ∧
  (∀ a, degree+1 ≤ ∑ b : Fin k, C.D a b)

instance (degree : ℕ) : Decidable (C.Valid degree) := by
  unfold Valid
  infer_instance

def check (degree : ℕ) : Bool := decide (C.Valid degree)

/-- The specifically defined deterministic graph, not an unspecified probabilistic
realization of the data. -/
noncomputable def realized (hg : 0 < C.cycleSize) : CanonicalGraph (Blowup.N C.copies C.cycleSize) :=
  letI : NeZero C.cycleSize := ⟨hg.ne'⟩
  Blowup.graph C.copies C.cycleSize C.coarse C.width

/-- End-to-end compressed certificate: the graph can have huge order, yet the
accepted rational input and factorization only use cluster-sized matrices. -/
theorem realized_witness_of_valid {degree num den : ℕ} (hg0 : 0 < C.cycleSize)
    (hv : C.Valid degree) (hden : 0 < den)
    (hcross : num*(C.vertexCount-1) ≤ den*degree) :
    ∃ ref : Fin (Blowup.N C.copies C.cycleSize),
      ∃ θ : Fin (Blowup.N C.copies C.cycleSize) → ℝ,
        (∀ i, (C.realized hg0).dynamics θ i = 0) ∧ CircleCoords.AngleNonSync θ ∧
        GaugeStrictPD (C.realized hg0).edges θ ref ∧ StrictMinModuloRotation (C.realized hg0).edges θ ∧
        (num : ℝ)/den ≤ ((C.realized hg0).graph.minDegree : ℝ)/((Blowup.N C.copies C.cycleSize-1 : ℕ) : ℝ) := by
  obtain ⟨hn, hg, hm, hw, hs, hu, hns, hcos, ht, heq, hf, hd, hl, hdegree⟩ := hv
  let _ : NeZero C.cycleSize := ⟨hg.ne'⟩
  let P := C.phases.toCircle hu
  let A : Fin rows → Fin k → ℝ := fun a i ↦ C.A a i
  let B : Fin k → Fin rows → ℝ := fun i a ↦ C.B i a
  let d : Fin rows → ℝ := fun a ↦ C.d a
  let c : Fin h → ℝ := fun a ↦ C.cosLower a
  let G := Blowup.graph C.copies C.cycleSize C.coarse C.width
  let tag := Blowup.tag C.copies C.cycleSize
  have hN : 2 ≤ Blowup.N C.copies C.cycleSize := by rwa [← C.vertexCount_eq_N]
  let ref : Fin (Blowup.N C.copies C.cycleSize) := ⟨0, by omega⟩
  have hmp (a : Fin k) : 0 < C.sizes a := Nat.mul_pos (hm a) hg
  have hsize (a : Fin k) : blockCount tag a = (C.sizes a : ℝ) := Blowup.blockCount_tag _ _ a
  have hcnt (i : Fin (Blowup.N C.copies C.cycleSize)) (a : Fin k) :
      augCount G tag i a = C.D (tag i) a := Blowup.augCount_graph _ _ _ _ hw hs i a
  have hclique (i j : Fin (Blowup.N C.copies C.cycleSize)) (hh : C.coarse (tag i)=C.coarse (tag j)) :
      augAdj G i j := Blowup.graph_clique _ _ _ _ i j hh
  have hcos' (a b : Fin k) (hh : C.coarse a=C.coarse b) : c (C.coarse a) ≤ P.cosDiff a b := by
    have hx := (Rat.cast_le (K := ℝ)).mpr (hcos a b hh)
    simpa only [c, C.phases.cast_cosDiff hu, P] using hx
  have ht' (a : Fin k) : 0 < c (C.coarse a)*coarseMass C.sizes C.coarse (C.coarse a) -
      2*negativeDataRow C.D P C.coarse a := by
    have hh := Rat.cast_pos_of_pos (K := ℝ) (ht a)
    simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, C.cast_coarseMass,
      C.cast_negativeRow hu, c, P] using hh
  have heq' (a : Fin k) : (∑ b : Fin k, (C.D a b : ℝ)*P.sinDiff a b) = 0 := by
    have hh := congrArg (fun q : ℚ ↦ (q : ℝ)) (heq a)
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, C.phases.cast_sinDiff hu,
      Rat.cast_zero, P] using hh
  have hf' (i j : Fin k) : signedAnchorMatrix (macroWeight C.sizes C.D P) C.ref i j =
      ∑ a : Fin rows, d a*A a i*A a j := by
    have hh := congrArg (fun q : ℚ ↦ (q : ℝ)) (hf i j)
    simpa only [C.cast_matrix hu, Rat.cast_sum, Rat.cast_mul, d, A, P] using hh
  have hd' (a : Fin rows) : 0 < d a := Rat.cast_pos_of_pos (hd a)
  have hl' (i j : Fin k) : (∑ a : Fin rows, B i a*A a j) = diagonalIndicator ℝ i j := by
    have hh := congrArg (fun q : ℚ ↦ (q : ℝ)) (hl i j)
    simpa only [Rat.cast_sum, Rat.cast_mul, cast_diagonalIndicator, A, B] using hh
  have hmacro := quotientPD_of_factor C.sizes C.D P C.ref (C.symm_counts hs) A B d hf' hd' hl'
  have hcross' : num*(Blowup.N C.copies C.cycleSize-1) ≤ den*degree := by rwa [← C.vertexCount_eq_N]
  exact ⟨ref, (liftCoords P tag).angles,
    equitable_actual_witness G P tag C.coarse C.sizes C.D c ref degree num den hN hden hcross'
      hmp hsize hcnt hclique hcos' ht' heq' hmacro (C.phases.nonSync_toCircle hu hns) hdegree⟩

theorem witness_of_valid {degree num den : ℕ} (hv : C.Valid degree) (hden : 0 < den)
    (hcross : num*(C.vertexCount-1) ≤ den*degree) :
    ∃ G : CanonicalGraph (Blowup.N C.copies C.cycleSize),
      ∃ ref : Fin (Blowup.N C.copies C.cycleSize),
      ∃ θ : Fin (Blowup.N C.copies C.cycleSize) → ℝ,
        (∀ i, G.dynamics θ i = 0) ∧ CircleCoords.AngleNonSync θ ∧ GaugeStrictPD G.edges θ ref ∧
        StrictMinModuloRotation G.edges θ ∧
        (num : ℝ)/den ≤ (G.graph.minDegree : ℝ)/((Blowup.N C.copies C.cycleSize-1 : ℕ) : ℝ) := by
  have hg := hv.2.1
  obtain ⟨ref,θ,hh⟩ := C.realized_witness_of_valid hg hv hden hcross
  exact ⟨C.realized hg, ref, θ, hh⟩

theorem witness_of_check {degree num den : ℕ} (hv : C.check degree = true) (hden : 0 < den)
    (hcross : num*(C.vertexCount-1) ≤ den*degree) :
    ∃ G : CanonicalGraph (Blowup.N C.copies C.cycleSize),
      ∃ ref : Fin (Blowup.N C.copies C.cycleSize),
      ∃ θ : Fin (Blowup.N C.copies C.cycleSize) → ℝ,
        (∀ i, G.dynamics θ i = 0) ∧ CircleCoords.AngleNonSync θ ∧ GaugeStrictPD G.edges θ ref ∧
        StrictMinModuloRotation G.edges θ ∧
        (num : ℝ)/den ≤ (G.graph.minDegree : ℝ)/((Blowup.N C.copies C.cycleSize-1 : ℕ) : ℝ) :=
  C.witness_of_valid (of_decide_eq_true hv) hden hcross

end RationalMacroCandidate

end KuramotoCertificate.Blocks

#print axioms KuramotoCertificate.Blocks.RationalMacroCandidate.cast_matrix
#print axioms KuramotoCertificate.Blocks.RationalMacroCandidate.symm_counts
#print axioms KuramotoCertificate.Blocks.RationalMacroCandidate.realized_witness_of_valid
#print axioms KuramotoCertificate.Blocks.RationalMacroCandidate.witness_of_valid
#print axioms KuramotoCertificate.Blocks.RationalMacroCandidate.witness_of_check
