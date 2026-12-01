module

public import KuramotoBlocksWitness
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.NormNum

/-! Deterministic finite simple graph realization of equitable macro data. No
random graph, spectral approximation or exponentially large vertex enumeration is
needed for correctness. Only the small integer count/density inputs are used. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace KuramotoCertificate.Blocks.Blowup

variable {k g : ℕ} {H : Type*}

/-- There are `copies a` layers of a cyclic fiber of size `g` in cluster `a`. -/
abbrev Vertex (copies : Fin k → ℕ) (g : ℕ) := Σ a : Fin k, Fin (copies a) × Fin g

def N (copies : Fin k → ℕ) (g : ℕ) : ℕ := Fintype.card (Vertex copies g)

theorem N_eq (copies : Fin k → ℕ) (g : ℕ) : N copies g = ∑ a : Fin k, copies a * g := by
  simp [N, Fintype.card_sigma, Fintype.card_prod]

noncomputable def index (copies : Fin k → ℕ) (g : ℕ) : Fin (N copies g) ≃ Vertex copies g :=
  (Fintype.equivFin (Vertex copies g)).symm

noncomputable def tag (copies : Fin k → ℕ) (g : ℕ) (i : Fin (N copies g)) : Fin k :=
  (index copies g i).1

/-- Rule with complete within-coarse-group links, plus cyclic regular bipartite
links between different coarse groups. The augmented relation includes self. -/
def relation [DecidableEq H] (copies : Fin k → ℕ) (g : ℕ) [NeZero g]
    (coarse : Fin k → H) (width : Fin k → Fin k → ℕ) (v w : Vertex copies g) : Prop :=
  if coarse v.1 = coarse w.1 then True
  else if v.1 < w.1 then ((w.2.2 - v.2.2 : Fin g).val < width v.1 w.1)
  else ((v.2.2 - w.2.2 : Fin g).val < width w.1 v.1)

instance [DecidableEq H] (copies : Fin k → ℕ) (g : ℕ) [NeZero g]
    (coarse : Fin k → H) (width : Fin k → Fin k → ℕ) : DecidableRel (relation copies g coarse width) := by
  intro v w
  unfold relation
  infer_instance

theorem relation_symm [DecidableEq H] (copies : Fin k → ℕ) (g : ℕ) [NeZero g]
    (coarse : Fin k → H) (width : Fin k → Fin k → ℕ) (v w : Vertex copies g) :
    relation copies g coarse width v w ↔ relation copies g coarse width w v := by
  by_cases h : coarse v.1 = coarse w.1
  · simp [relation, h]
  · have h' := Ne.symm h
    have hvw : v.1 ≠ w.1 := fun he ↦ h (congrArg coarse he)
    rcases lt_or_gt_of_ne hvw with hl | hr
    · have hn : ¬ w.1 < v.1 := not_lt_of_ge hl.le
      simp [relation, h, h', hl, hn]
    · have hn : ¬ v.1 < w.1 := not_lt_of_ge hr.le
      simp [relation, h, h', hr, hn]

theorem relation_refl [DecidableEq H] (copies : Fin k → ℕ) (g : ℕ) [NeZero g]
    (coarse : Fin k → H) (width : Fin k → Fin k → ℕ) (v : Vertex copies g) :
    relation copies g coarse width v v := by simp [relation]

def canonicalFromRel {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] : CanonicalGraph n where
  edges := Finset.univ.filter fun e ↦ e.1 < e.2 ∧ r e.1 e.2
  ordered := by intro e he; exact (Finset.mem_filter.mp he).2.1

theorem augAdj_fromRel {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (hs : ∀ i j, r i j ↔ r j i) (hr : ∀ i, r i i) (i j : Fin n) :
    augAdj (canonicalFromRel r) i j ↔ r i j := by
  unfold augAdj CanonicalGraph.Adj canonicalFromRel
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ((h | h) | h)
    · exact h.2
    · exact (hs j i).mp h.2
    · subst j
      exact hr i
  · intro hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨hlt, hij⟩)
    · exact Or.inr heq
    · exact Or.inl (Or.inr ⟨hgt, (hs i j).mp hij⟩)

noncomputable def graph [DecidableEq H] (copies : Fin k → ℕ) (g : ℕ) [NeZero g]
    (coarse : Fin k → H) (width : Fin k → Fin k → ℕ) : CanonicalGraph (N copies g) :=
  canonicalFromRel (fun i j ↦ relation copies g coarse width (index copies g i) (index copies g j))

theorem graph_augAdj [DecidableEq H] (copies : Fin k → ℕ) (g : ℕ) [NeZero g]
    (coarse : Fin k → H) (width : Fin k → Fin k → ℕ) (i j : Fin (N copies g)) :
    augAdj (graph copies g coarse width) i j ↔
      relation copies g coarse width (index copies g i) (index copies g j) := by
  unfold graph
  exact augAdj_fromRel _ (fun a b ↦ relation_symm copies g coarse width _ _)
    (fun a ↦ relation_refl copies g coarse width _) i j

/-- A cyclic fiber has exactly `w` residues in the initial interval of length `w`. -/
theorem fin_interval_count (g w : ℕ) (hw : w ≤ g) :
    (∑ x : Fin g, if x.val < w then (1 : ℕ) else 0) = w := by
  by_cases h : w = g
  · subst w
    simp [Fin.is_lt]
  · have hl : w < g := lt_of_le_of_ne hw h
    rw [← Finset.sum_filter]
    have hset : Finset.univ.filter (fun x : Fin g ↦ x.val < w) = Finset.Iio (⟨w,hl⟩ : Fin g) := by
      ext x
      simp
      rfl
    rw [hset, Finset.sum_const, nsmul_eq_mul, Nat.mul_one, Fin.card_Iio]
    rfl

theorem cyclic_forward_count {g : ℕ} [NeZero g] (v : Fin g) (w : ℕ) (hw : w ≤ g) :
    (∑ x : Fin g, if (x-v).val < w then (1 : ℕ) else 0) = w := by
  let e : Fin g ≃ Fin g := ⟨fun x ↦ x-v, fun x ↦ x+v, by intro x; simp, by intro x; simp⟩
  have he := e.sum_comp (fun x : Fin g ↦ if x.val < w then (1:ℕ) else 0)
  exact he.trans (fin_interval_count g w hw)

theorem cyclic_reverse_count {g : ℕ} [NeZero g] (v : Fin g) (w : ℕ) (hw : w ≤ g) :
    (∑ x : Fin g, if (v-x).val < w then (1 : ℕ) else 0) = w := by
  let e : Fin g ≃ Fin g := ⟨fun x ↦ v-x, fun x ↦ v-x, by intro x; simp, by intro x; simp⟩
  have he := e.sum_comp (fun x : Fin g ↦ if x.val < w then (1:ℕ) else 0)
  exact he.trans (fin_interval_count g w hw)

/-- Exact cluster size without enumerating the entire large vertex set. -/
theorem blockCount_tag (copies : Fin k → ℕ) (g : ℕ) (a : Fin k) :
    blockCount (tag copies g) a = (copies a * g : ℕ) := by
  unfold blockCount blockSum tag
  calc
    _ = ∑ v : Vertex copies g, if v.1 = a then (1 : ℝ) else 0 :=
      (index copies g).sum_comp (fun v ↦ if v.1 = a then (1 : ℝ) else 0)
    _ = ∑ b : Fin k, ∑ x : Fin (copies b) × Fin g, if b = a then (1 : ℝ) else 0 := by
      rw [Fintype.sum_sigma]
    _ = _ := by
      rw [Finset.sum_eq_single a]
      · simp [Fintype.card_prod, Nat.cast_mul]
      · intro b _ hb
        simp [hb]
      · intro h
        exact (h (Finset.mem_univ _)).elim

def counts [DecidableEq H] (copies : Fin k → ℕ) (g : ℕ) (coarse : Fin k → H)
    (width : Fin k → Fin k → ℕ) (a b : Fin k) : ℕ :=
  copies b * if coarse a = coarse b then g else width a b

theorem fiber_neighbor_count [DecidableEq H] (copies : Fin k → ℕ) (g : ℕ) [NeZero g]
    (coarse : Fin k → H) (width : Fin k → Fin k → ℕ)
    (hwidth : ∀ a b, width a b ≤ g) (hsym : ∀ a b, width a b = width b a)
    (v : Vertex copies g) (b : Fin k) :
    (∑ x : Fin (copies b) × Fin g, if relation copies g coarse width v ⟨b,x⟩ then (1:ℕ) else 0) =
      counts copies g coarse width v.1 b := by
  by_cases hc : coarse v.1 = coarse b
  · simp [relation, counts, hc, Fintype.card_prod]
  · by_cases hl : v.1 < b
    · simp only [relation, counts, hc, hl, ite_false, ite_true]
      rw [Fintype.sum_prod_type]
      simp [cyclic_forward_count v.2.2 (width v.1 b) (hwidth _ _)]
    · simp only [relation, counts, hc, hl, ite_false]
      rw [Fintype.sum_prod_type]
      simp only [cyclic_reverse_count v.2.2 (width b v.1) (hwidth _ _)]
      simp [hsym b v.1]

/-- All augmented neighbor counts of the actual undirected unweighted graph are
the explicit integer counts, with no probabilistic approximation. -/
theorem augCount_graph [DecidableEq H] (copies : Fin k → ℕ) (g : ℕ) [NeZero g]
    (coarse : Fin k → H) (width : Fin k → Fin k → ℕ)
    (hwidth : ∀ a b, width a b ≤ g) (hsym : ∀ a b, width a b = width b a)
    (i : Fin (N copies g)) (b : Fin k) :
    augCount (graph copies g coarse width) (tag copies g) i b =
      counts copies g coarse width (tag copies g i) b := by
  unfold augCount tag
  simp only [graph_augAdj]
  calc
    _ = ∑ w : Vertex copies g, if w.1=b ∧ relation copies g coarse width (index copies g i) w
        then (1:ℕ) else 0 := (index copies g).sum_comp _
    _ = ∑ a : Fin k, ∑ x : Fin (copies a) × Fin g,
        if a=b ∧ relation copies g coarse width (index copies g i) ⟨a,x⟩ then (1:ℕ) else 0 := by
      rw [Fintype.sum_sigma]
    _ = _ := by
      rw [Finset.sum_eq_single b]
      · simpa only [true_and] using fiber_neighbor_count copies g coarse width hwidth hsym (index copies g i) b
      · intro a _ ha
        simp [ha]
      · intro h
        exact (h (Finset.mem_univ _)).elim

theorem graph_clique [DecidableEq H] (copies : Fin k → ℕ) (g : ℕ) [NeZero g]
    (coarse : Fin k → H) (width : Fin k → Fin k → ℕ) (i j : Fin (N copies g))
    (h : coarse (tag copies g i) = coarse (tag copies g j)) :
    augAdj (graph copies g coarse width) i j := by
  rw [graph_augAdj]
  unfold tag at h
  simp [relation, h]

end KuramotoCertificate.Blocks.Blowup

#print axioms KuramotoCertificate.Blocks.Blowup.N_eq
#print axioms KuramotoCertificate.Blocks.Blowup.relation_symm
#print axioms KuramotoCertificate.Blocks.Blowup.cyclic_forward_count
#print axioms KuramotoCertificate.Blocks.Blowup.cyclic_reverse_count
#print axioms KuramotoCertificate.Blocks.Blowup.blockCount_tag
#print axioms KuramotoCertificate.Blocks.Blowup.augCount_graph
#print axioms KuramotoCertificate.Blocks.Blowup.graph_clique
