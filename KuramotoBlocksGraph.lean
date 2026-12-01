module

public import KuramotoBlocksPD
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Bridges the compressed block criterion to a bona fide canonical simple graph.
We use an augmented indicator that also counts the vertex itself; it never creates
edges or modifies the energy/vector field, and the exact degree correction is proved. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace KuramotoCertificate.Blocks

variable {n : ℕ} {K H : Type*}

def augAdj (G : CanonicalGraph n) (i j : Fin n) : Prop := G.Adj i j ∨ i = j

instance (G : CanonicalGraph n) : DecidableRel (augAdj G) := fun i j ↦
  inferInstanceAs (Decidable (G.Adj i j ∨ i = j))

theorem augAdj_symm (G : CanonicalGraph n) (i j : Fin n) : augAdj G i j ↔ augAdj G j i := by
  constructor <;> (intro h; exact h.elim (fun ha ↦ Or.inl (ha.elim Or.inr Or.inl)) (fun he ↦ Or.inr he.symm))

theorem no_reverse_edges (G : CanonicalGraph n) (i j : Fin n) (h : (i,j) ∈ G.edges) :
    (j,i) ∉ G.edges := fun hj ↦ lt_asymm (G.ordered _ h) (G.ordered _ hj)

theorem edge_sum_eq_half_augmented (G : CanonicalGraph n) (F : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, F i j = F j i) (hdiag : ∀ i, F i i = 0) :
    (∑ e ∈ G.edges, F e.1 e.2) = (1/2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      if augAdj G i j then F i j else 0 := by
  have hpoint (i j : Fin n) : (if augAdj G i j then F i j else 0) =
      (if (i,j) ∈ G.edges then F i j else 0) + (if (j,i) ∈ G.edges then F i j else 0) := by
    by_cases ha : (i,j) ∈ G.edges
    · have hb := no_reverse_edges G i j ha
      simp [augAdj, CanonicalGraph.Adj, ha, hb]
    · by_cases hb : (j,i) ∈ G.edges
      · simp [augAdj, CanonicalGraph.Adj, ha, hb]
      · by_cases he : i=j
        · subst j
          simp [hdiag]
        · simp [augAdj, CanonicalGraph.Adj, ha, hb, he]
  have hf : (∑ i : Fin n, ∑ j : Fin n, if (i,j) ∈ G.edges then F i j else 0) =
      ∑ e ∈ G.edges, F e.1 e.2 := by
    calc
      _ = ∑ e : Fin n × Fin n, if e ∈ G.edges then F e.1 e.2 else 0 := by
        rw [← Finset.univ_product_univ, Finset.sum_product]
      _ = _ := by
        rw [← Finset.sum_filter]
        have h : Finset.univ.filter (fun e : Fin n × Fin n ↦ e ∈ G.edges) = G.edges := by
          ext e
          simp
        rw [h]
  have hr : (∑ i : Fin n, ∑ j : Fin n, if (j,i) ∈ G.edges then F i j else 0) =
      ∑ e ∈ G.edges, F e.1 e.2 := by
    rw [Finset.sum_comm, ← hf]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsym j i]
  simp only [hpoint, Finset.sum_add_distrib, hf, hr]
  ring

noncomputable def liftCoords (P : CircleCoords K) (g : Fin n → K) : CircleCoords (Fin n) where
  c i := P.c (g i)
  s i := P.s (g i)
  unit i := P.unit (g i)

noncomputable def augWeight (G : CanonicalGraph n) (P : CircleCoords (Fin n))
    (i j : Fin n) : ℝ := if augAdj G i j then P.cosDiff i j else 0

theorem augWeight_symm (G : CanonicalGraph n) (P : CircleCoords (Fin n)) (i j : Fin n) :
    augWeight G P i j = augWeight G P j i := by
  by_cases h : augAdj G i j
  · have h' := (augAdj_symm G i j).mp h
    simp [augWeight, h, h', CircleCoords.cosDiff, mul_comm]
  · have h' : ¬ augAdj G j i := fun hh ↦ h ((augAdj_symm G i j).mpr hh)
    simp [augWeight, h, h']

theorem circleQ_eq_doubleQ (G : CanonicalGraph n) (P : CircleCoords (Fin n)) (z : Fin n → ℝ) :
    P.Q G.edges z = doubleQ (augWeight G P) z := by
  have hs (i j : Fin n) : P.cosDiff i j * (z i-z j)^2 = P.cosDiff j i * (z j-z i)^2 := by
    unfold CircleCoords.cosDiff
    ring
  have hd (i : Fin n) : P.cosDiff i i * (z i-z i)^2 = 0 := by simp
  have h := edge_sum_eq_half_augmented G (fun i j ↦ P.cosDiff i j * (z i-z j)^2) hs hd
  simpa only [CircleCoords.Q, doubleQ, augWeight, ite_mul, zero_mul] using h

/-- Number of vertices in cluster `a` adjacent to `i`, counting `i` itself if it
belongs to `a`. This auxiliary count has a proved exact self-correction below. -/
def augCount [DecidableEq K] (G : CanonicalGraph n) (g : Fin n → K) (i : Fin n) (a : K) : ℕ :=
  ∑ j : Fin n, if g j = a ∧ augAdj G i j then 1 else 0

theorem augCount_sum_degree [Fintype K] [DecidableEq K]
    (G : CanonicalGraph n) (g : Fin n → K) (i : Fin n) :
    ∑ a : K, augCount G g i a = G.degree i + 1 := by
  unfold augCount
  rw [Finset.sum_comm]
  have hh (j : Fin n) : (∑ a : K, if g j = a ∧ augAdj G i j then (1 : ℕ) else 0) =
      if augAdj G i j then 1 else 0 := by
    by_cases hj : augAdj G i j
    · simp [hj]
    · simp [hj]
  simp only [hh]
  rw [← Finset.sum_filter]
  have hset : Finset.univ.filter (augAdj G i) = insert i (G.neighbors i) := by
    ext j
    simp [augAdj, CanonicalGraph.neighbors, or_comm, eq_comm]
  have hnot : i ∉ G.neighbors i := by
    intro h
    have ha : G.Adj i i := (Finset.mem_filter.mp h).2
    exact (lt_irrefl i) (G.ordered (i,i) (ha.elim id id))
  rw [hset, Finset.sum_const, nsmul_eq_mul, Nat.mul_one, Finset.card_insert_of_notMem hnot]
  rfl

/-- Group any scalar function of the neighbor's cluster, by exact augmented counts. -/
theorem sum_aug_by_cluster [Fintype K] [DecidableEq K]
    (G : CanonicalGraph n) (g : Fin n → K) (i : Fin n) (F : K → ℝ) :
    (∑ j : Fin n, if augAdj G i j then F (g j) else 0) =
      ∑ a : K, (augCount G g i a : ℝ) * F a := by
  rw [sum_grouped g]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  unfold augCount
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hg : g j = a <;> by_cases hj : augAdj G i j <;> simp [hg, hj]

theorem blockRow_augWeight [DecidableEq K] (G : CanonicalGraph n) (P : CircleCoords K)
    (g : Fin n → K) (i : Fin n) (a : K) :
    blockRow (augWeight G (liftCoords P g)) g i a = (augCount G g i a : ℝ) * P.cosDiff (g i) a := by
  unfold blockRow blockSum augWeight augCount
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hg : g j = a <;> by_cases hj : augAdj G i j <;>
    simp [hg, hj, liftCoords, CircleCoords.cosDiff]

theorem angleBalance_by_cluster [Fintype K] [DecidableEq K] (G : CanonicalGraph n)
    (P : CircleCoords K) (g : Fin n → K) (i : Fin n) :
    angleBalance G.edges (liftCoords P g).angles i =
      ∑ a : K, (augCount G g i a : ℝ) * P.sinDiff (g i) a := by
  rw [G.balance_eq_neighbors]
  have hsin (j : Fin n) : Real.sin ((liftCoords P g).angles i - (liftCoords P g).angles j) =
      P.sinDiff (g i) (g j) := by
    rw [CircleCoords.sin_angle_diff]
    rfl
  simp only [hsin]
  rw [CanonicalGraph.neighbors, Finset.sum_filter]
  have h : (∑ j : Fin n, if G.Adj i j then P.sinDiff (g i) (g j) else 0) =
      ∑ j : Fin n, if augAdj G i j then P.sinDiff (g i) (g j) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : G.Adj i j
    · simp [augAdj, hj]
    · by_cases he : i = j
      · subst j
        simp [CircleCoords.sinDiff, mul_comm]
      · simp [augAdj, hj, he]
  rw [h, sum_aug_by_cluster]

theorem negativeRow_by_cluster [Fintype K] [DecidableEq K] [DecidableEq H]
    (G : CanonicalGraph n) (P : CircleCoords K) (g : Fin n → K) (coarse : K → H) (i : Fin n) :
    (∑ j : Fin n, crossNegative (augWeight G (liftCoords P g)) (fun j ↦ coarse (g j)) i j) =
      ∑ a : K, if coarse (g i) = coarse a then 0 else
        (augCount G g i a : ℝ) * max 0 (-P.cosDiff (g i) a) := by
  have h (j : Fin n) : crossNegative (augWeight G (liftCoords P g)) (fun j ↦ coarse (g j)) i j =
      if augAdj G i j then (if coarse (g i) = coarse (g j) then 0 else max 0 (-P.cosDiff (g i) (g j))) else 0 := by
    by_cases hg : coarse (g i) = coarse (g j) <;> by_cases hj : augAdj G i j <;>
      simp [crossNegative, augWeight, hg, hj, liftCoords, CircleCoords.cosDiff]
  simp only [h]
  rw [sum_aug_by_cluster G g i (fun a ↦ if coarse (g i) = coarse a then 0 else max 0 (-P.cosDiff (g i) a))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> simp

end KuramotoCertificate.Blocks

#print axioms KuramotoCertificate.Blocks.edge_sum_eq_half_augmented
#print axioms KuramotoCertificate.Blocks.circleQ_eq_doubleQ
#print axioms KuramotoCertificate.Blocks.augCount_sum_degree
#print axioms KuramotoCertificate.Blocks.angleBalance_by_cluster
#print axioms KuramotoCertificate.Blocks.negativeRow_by_cluster
