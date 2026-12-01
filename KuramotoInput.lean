module

public import KuramotoCore
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A simple undirected graph and exact unit-circle coordinates, with Lean bridges
to the angle-chart energy and the usual per-vertex neighbor equilibrium. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace KuramotoCertificate

/-- On `Fin n`, store only the smaller-to-larger representative of each edge.
The finset forbids repetitions; the ordering forbids loops and reverse duplicates. -/
structure CanonicalGraph (n : ℕ) where
  edges : Finset (Fin n × Fin n)
  ordered : ∀ e ∈ edges, e.1 < e.2

namespace CanonicalGraph

variable {n : ℕ} (G : CanonicalGraph n)

def Adj (i j : Fin n) : Prop := (i, j) ∈ G.edges ∨ (j, i) ∈ G.edges

instance : DecidableRel G.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i, j) ∈ G.edges ∨ (j, i) ∈ G.edges))

/-- The canonical edge list really denotes a mathlib simple undirected graph. -/
def graph : SimpleGraph (Fin n) where
  Adj := G.Adj
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun i h ↦ by
    have he : (i, i) ∈ G.edges := h.elim id id
    exact (lt_irrefl i) (G.ordered _ he)⟩

instance : DecidableRel G.graph.Adj := fun i j ↦
  inferInstanceAs (Decidable (G.Adj i j))

def neighbors (i : Fin n) : Finset (Fin n) := Finset.univ.filter (G.Adj i)

/-- This degree is computable on the explicit edge list. -/
def degree (i : Fin n) : ℕ := (G.neighbors i).card

theorem neighbors_eq_graph (i : Fin n) : G.neighbors i = G.graph.neighborFinset i := by
  ext j
  simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.mem_neighborFinset]
  rfl

theorem degree_eq_graph (i : Fin n) : G.degree i = G.graph.degree i := by
  rw [degree, SimpleGraph.degree, G.neighbors_eq_graph]

/-- Exact minimum-degree verification can be done vertex by vertex in natural numbers. -/
theorem minDegree_lower (ref : Fin n) (k : ℕ) (h : ∀ i, k ≤ G.degree i) :
    k ≤ G.graph.minDegree := by
  let _ : Nonempty (Fin n) := ⟨ref⟩
  apply G.graph.le_minDegree_of_forall_le_degree k
  intro i
  rw [← G.degree_eq_graph]
  exact h i

/-- Integer cross-multiplication certifies the real normalized minimum degree.
The denominator is `n - 1`, not `n`; `num/den` is the requested rational threshold. -/
theorem density_lower (ref : Fin n) (hn : 2 ≤ n) (k num den : ℕ)
    (hk : ∀ i, k ≤ G.degree i) (hden : 0 < den) (hcross : num * (n - 1) ≤ den * k) :
    (num : ℝ) / den ≤ (G.graph.minDegree : ℝ) / ((n - 1 : ℕ) : ℝ) := by
  have hn' : 0 < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hd' : (0 : ℝ) < den := by exact_mod_cast hden
  have hc : (num : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ (den : ℝ) * (k : ℝ) := by
    exact_mod_cast hcross
  have hm : (k : ℝ) ≤ (G.graph.minDegree : ℝ) := by exact_mod_cast G.minDegree_lower ref k hk
  apply (div_le_div_iff₀ hd' hn').2
  calc
    _ ≤ (den : ℝ) * (k : ℝ) := hc
    _ ≤ (den : ℝ) * (G.graph.minDegree : ℝ) := mul_le_mul_of_nonneg_left hm hd'.le
    _ = _ := by ring

def outgoing (i : Fin n) : Finset (Fin n) :=
  (G.edges.filter fun e ↦ e.1 = i).image Prod.snd

def incoming (i : Fin n) : Finset (Fin n) :=
  (G.edges.filter fun e ↦ e.2 = i).image Prod.fst

theorem mem_outgoing (i j : Fin n) : j ∈ G.outgoing i ↔ (i, j) ∈ G.edges := by
  rw [outgoing, Finset.mem_image]
  constructor
  · rintro ⟨e, he, hej⟩
    obtain ⟨hm, hi⟩ := Finset.mem_filter.mp he
    have hp : e = (i, j) := Prod.ext hi hej
    simpa only [hp] using hm
  · intro h
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

theorem mem_incoming (i j : Fin n) : j ∈ G.incoming i ↔ (j, i) ∈ G.edges := by
  rw [incoming, Finset.mem_image]
  constructor
  · rintro ⟨e, he, hej⟩
    obtain ⟨hm, hi⟩ := Finset.mem_filter.mp he
    have hp : e = (j, i) := Prod.ext hej hi
    simpa only [hp] using hm
  · intro h
    exact ⟨(j, i), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

theorem neighbors_union (i : Fin n) : G.neighbors i = G.outgoing i ∪ G.incoming i := by
  ext j
  simp [neighbors, Adj, mem_outgoing, mem_incoming]

theorem outgoing_disjoint_incoming (i : Fin n) : Disjoint (G.outgoing i) (G.incoming i) := by
  apply Finset.disjoint_left.mpr
  intro j h1 h2
  exact (lt_asymm (G.ordered (i, j) ((G.mem_outgoing i j).mp h1)))
    (G.ordered (j, i) ((G.mem_incoming i j).mp h2))

/-- Crucial semantics: the signed list sum is exactly the conventional sum of
`sin(θᵢ-θⱼ)` over undirected neighbors, each appearing once. -/
theorem balance_eq_neighbors (θ : Fin n → ℝ) (i : Fin n) :
    angleBalance G.edges θ i = ∑ j ∈ G.neighbors i, Real.sin (θ i - θ j) := by
  have hinjOut : Set.InjOn Prod.snd (↑(G.edges.filter fun e ↦ e.1 = i) : Set (Fin n × Fin n)) := by
    intro a ha b hb hab
    exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab
  have hinjIn : Set.InjOn Prod.fst (↑(G.edges.filter fun e ↦ e.2 = i) : Set (Fin n × Fin n)) := by
    intro a ha b hb hab
    exact Prod.ext hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have hout : (∑ e ∈ G.edges, if e.1 = i then Real.sin (θ e.1 - θ e.2) else 0) =
      ∑ j ∈ G.outgoing i, Real.sin (θ i - θ j) := by
    rw [← Finset.sum_filter, outgoing, Finset.sum_image hinjOut]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [(Finset.mem_filter.mp he).2]
  have hin : (∑ e ∈ G.edges, if e.2 = i then Real.sin (θ e.1 - θ e.2) else 0) =
      -(∑ j ∈ G.incoming i, Real.sin (θ i - θ j)) := by
    rw [← Finset.sum_filter, incoming, Finset.sum_image hinjIn, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hr : θ e.1 - θ e.2 = -(θ i - θ e.1) := by
      rw [(Finset.mem_filter.mp he).2]
      ring
    rw [hr, Real.sin_neg]
  unfold angleBalance
  simp only [incidence, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
  rw [hout, hin, sub_neg_eq_add, G.neighbors_union, Finset.sum_union (G.outgoing_disjoint_incoming i)]

/-- Sign convention for the standard identical-frequency Kuramoto equation. -/
noncomputable def dynamics (θ : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ G.neighbors i, Real.sin (θ j - θ i)

theorem dynamics_eq_neg_balance (θ : Fin n → ℝ) (i : Fin n) :
    G.dynamics θ i = -angleBalance G.edges θ i := by
  rw [G.balance_eq_neighbors, ← Finset.sum_neg_distrib]
  unfold dynamics
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Real.sin_neg]
  congr 1
  ring

end CanonicalGraph

variable {V : Type*}

/-- Exact Cartesian unit-circle input, which does not require evaluating trigonometric
functions numerically. Coefficients can be rational or any exactly specified reals. -/
structure CircleCoords (V : Type*) where
  c : V → ℝ
  s : V → ℝ
  unit : ∀ i, c i ^ 2 + s i ^ 2 = 1

namespace CircleCoords

variable (P : CircleCoords V)

noncomputable def angles (i : V) : ℝ := Complex.arg (Complex.mk (P.c i) (P.s i))

theorem norm_complex (i : V) : ‖Complex.mk (P.c i) (P.s i)‖ = 1 := by
  have h : ‖Complex.mk (P.c i) (P.s i)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change P.c i * P.c i + P.s i * P.s i = 1
    nlinarith [P.unit i]
  exact (sq_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg (Complex.mk (P.c i) (P.s i))])

theorem cos_angles (i : V) : Real.cos (P.angles i) = P.c i := by
  have hn : Complex.mk (P.c i) (P.s i) ≠ 0 := by
    intro hz
    have h := P.norm_complex i
    simp [hz] at h
  unfold angles
  rw [Complex.cos_arg hn, P.norm_complex, div_one]

theorem sin_angles (i : V) : Real.sin (P.angles i) = P.s i := by
  unfold angles
  rw [Complex.sin_arg, P.norm_complex, div_one]

def cosDiff (i j : V) : ℝ := P.c i * P.c j + P.s i * P.s j

def sinDiff (i j : V) : ℝ := P.s i * P.c j - P.c i * P.s j

theorem cos_angle_diff (i j : V) : Real.cos (P.angles i - P.angles j) = P.cosDiff i j := by
  rw [Real.cos_sub, P.cos_angles, P.sin_angles, P.cos_angles, P.sin_angles]
  rfl

theorem sin_angle_diff (i j : V) : Real.sin (P.angles i - P.angles j) = P.sinDiff i j := by
  rw [Real.sin_sub, P.sin_angles, P.cos_angles, P.sin_angles, P.cos_angles]
  rfl

/-- Exact per-edge signed sine balance in Cartesian coordinates. -/
noncomputable def balance [DecidableEq V] (E : Finset (V × V)) (i : V) : ℝ :=
  ∑ e ∈ E, P.sinDiff e.1 e.2 * incidence e i

/-- Exact real quadratic form with Cartesian dot-products as edge weights. -/
noncomputable def Q (E : Finset (V × V)) (z : V → ℝ) : ℝ :=
  ∑ e ∈ E, P.cosDiff e.1 e.2 * (z e.1 - z e.2) ^ 2

theorem angleBalance_eq [DecidableEq V] (E : Finset (V × V)) (i : V) :
    angleBalance E P.angles i = P.balance E i := by
  unfold angleBalance balance
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [P.sin_angle_diff]

theorem angleQ_eq (E : Finset (V × V)) (z : V → ℝ) : angleQ E P.angles z = P.Q E z := by
  unfold angleQ Q
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [P.cos_angle_diff]

def NonSync : Prop := ∃ i j, P.c i ≠ P.c j ∨ P.s i ≠ P.s j

def AngleNonSync (θ : V → ℝ) : Prop :=
  ∃ i j, Real.cos (θ i) ≠ Real.cos (θ j) ∨ Real.sin (θ i) ≠ Real.sin (θ j)

theorem angleNonSync (h : P.NonSync) : AngleNonSync P.angles := by
  obtain ⟨i, j, h⟩ := h
  exact ⟨i, j, by simpa only [P.cos_angles, P.sin_angles] using h⟩

/-- A Cartesian certificate entails an actual strict local minimum in angles. -/
theorem strictLocalMin_of_balance_pd [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (ref : V) (heq : ∀ i, P.balance E i = 0)
    (hpd : ∀ z : V → ℝ, z ref = 0 → z ≠ 0 → 0 < P.Q E z) :
    GaugeStrictLocalMin E P.angles ref := by
  apply KuramotoCertificate.strictLocalMin_of_balance_pd E P.angles ref
  · intro i
    rw [P.angleBalance_eq]
    exact heq i
  · intro z hz hz0
    rw [P.angleQ_eq]
    exact hpd z hz hz0

end CircleCoords

/-- Rotation-invariance of the actual energy, not an assumption on candidate data. -/
theorem angleEnergy_rotate (E : Finset (V × V)) (θ : V → ℝ) (a : ℝ) :
    angleEnergy E (fun i ↦ θ i + a) = angleEnergy E θ := by
  unfold angleEnergy
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [show θ e.1 + a - (θ e.2 + a) = θ e.1 - θ e.2 by ring]

/-- Strict local minimum modulo a common angular translation: all nearby
perturbations not themselves a common rotation increase the energy. -/
def StrictMinModuloRotation [Fintype V] (E : Finset (V × V)) (θ : V → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ z : V → ℝ, ‖z‖ < ε → (¬ ∃ a : ℝ, ∀ i, z i = a) →
    angleEnergy E θ < angleEnergy E (θ + z)

theorem gauge_to_modulo_rotation [Fintype V] (E : Finset (V × V)) (θ : V → ℝ)
    (ref : V) (h : GaugeStrictLocalMin E θ ref) : StrictMinModuloRotation E θ := by
  obtain ⟨ε, hε, hg⟩ := h
  refine ⟨ε / 2, by positivity, ?_⟩
  intro z hz hnon
  let y : V → ℝ := fun i ↦ z i - z ref
  have hyref : y ref = 0 := sub_self _
  have hy0 : y ≠ 0 := by
    intro hy
    apply hnon
    refine ⟨z ref, fun i ↦ ?_⟩
    have hi := congrFun hy i
    change z i - z ref = 0 at hi
    exact sub_eq_zero.mp hi
  have hyN : ‖y‖ ≤ 2 * ‖z‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact abs_diff_le_two_norm z i ref
  have hySmall : ‖y‖ < ε := by linarith
  have hE : angleEnergy E (θ + z) = angleEnergy E (θ + y) := by
    calc
      _ = angleEnergy E (fun i ↦ (θ + y) i + z ref) := by
        congr 1
        funext i
        change θ i + z i = θ i + (z i - z ref) + z ref
        ring
      _ = _ := angleEnergy_rotate E (θ + y) (z ref)
  rw [hE]
  exact hg y hyref hy0 hySmall

/-- Canonical fixed-reference minimum plus rotation invariance is the stated
minimum modulo the overall rotation within the reference chart. -/
theorem stable_candidate {n : ℕ} (G : CanonicalGraph n) (P : CircleCoords (Fin n))
    (ref : Fin n) (heq : ∀ i, P.balance G.edges i = 0)
    (hpd : ∀ z : Fin n → ℝ, z ref = 0 → z ≠ 0 → 0 < P.Q G.edges z)
    (hns : P.NonSync) :
    (∀ i, G.dynamics P.angles i = 0) ∧ CircleCoords.AngleNonSync P.angles ∧
      GaugeStrictLocalMin G.edges P.angles ref := by
  refine ⟨?_, P.angleNonSync hns, P.strictLocalMin_of_balance_pd G.edges ref heq hpd⟩
  intro i
  rw [G.dynamics_eq_neg_balance, P.angleBalance_eq, heq i, neg_zero]

theorem stable_candidate_modulo {n : ℕ} (G : CanonicalGraph n) (P : CircleCoords (Fin n))
    (ref : Fin n) (heq : ∀ i, P.balance G.edges i = 0)
    (hpd : ∀ z : Fin n → ℝ, z ref = 0 → z ≠ 0 → 0 < P.Q G.edges z)
    (hns : P.NonSync) :
    (∀ i, G.dynamics P.angles i = 0) ∧ CircleCoords.AngleNonSync P.angles ∧
      StrictMinModuloRotation G.edges P.angles := by
  obtain ⟨h1, h2, h3⟩ := stable_candidate G P ref heq hpd hns
  exact ⟨h1, h2, gauge_to_modulo_rotation G.edges P.angles ref h3⟩

end KuramotoCertificate

#print axioms KuramotoCertificate.CanonicalGraph.balance_eq_neighbors
#print axioms KuramotoCertificate.CanonicalGraph.density_lower
#print axioms KuramotoCertificate.CircleCoords.cos_angles
#print axioms KuramotoCertificate.CircleCoords.sin_angles
#print axioms KuramotoCertificate.CircleCoords.strictLocalMin_of_balance_pd
#print axioms KuramotoCertificate.stable_candidate
#print axioms KuramotoCertificate.gauge_to_modulo_rotation
#print axioms KuramotoCertificate.stable_candidate_modulo
