module

public import KuramotoMatrix
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Cast.Order

/-! Fully rational finite checks: unit circle, balance, distinct phases, minimum degree,
positive diagonal factorization of the anchored Hessian, and an exact factor left inverse.
The real analytic conclusion is derived from these checks. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace KuramotoCertificate

variable {V : Type*}

def ratIncidence [DecidableEq V] (e : V × V) (i : V) : ℚ :=
  diagonalIndicator ℚ e.1 i - diagonalIndicator ℚ e.2 i

theorem cast_diagonalIndicator [DecidableEq V] (i j : V) :
    ((diagonalIndicator ℚ i j : ℚ) : ℝ) = diagonalIndicator ℝ i j := by
  unfold diagonalIndicator
  split_ifs <;> simp

theorem cast_ratIncidence [DecidableEq V] (e : V × V) (i : V) :
    (ratIncidence e i : ℝ) = incidence e i := by
  rw [ratIncidence, Rat.cast_sub, cast_diagonalIndicator, cast_diagonalIndicator]
  rfl

/-- Phase coordinates as rational inputs (the unit condition is checked rather than assumed
by the data type). -/
structure RationalPhases (V : Type*) where
  c : V → ℚ
  s : V → ℚ

namespace RationalPhases

variable (P : RationalPhases V)

def UnitCheck : Prop := ∀ i, P.c i ^ 2 + P.s i ^ 2 = 1

instance [Fintype V] : Decidable P.UnitCheck := by
  unfold UnitCheck
  infer_instance

noncomputable def toCircle (h : P.UnitCheck) : CircleCoords V where
  c i := P.c i
  s i := P.s i
  unit i := by exact_mod_cast h i

def cosDiff (i j : V) : ℚ := P.c i * P.c j + P.s i * P.s j

def sinDiff (i j : V) : ℚ := P.s i * P.c j - P.c i * P.s j

def balance [DecidableEq V] (E : Finset (V × V)) (i : V) : ℚ :=
  ∑ e ∈ E, P.sinDiff e.1 e.2 * ratIncidence e i

def augLaplacian [DecidableEq V] (E : Finset (V × V)) (ref i j : V) : ℚ :=
  (∑ e ∈ E, P.cosDiff e.1 e.2 * ratIncidence e i * ratIncidence e j) +
    diagonalIndicator ℚ ref i * diagonalIndicator ℚ ref j

def NonSyncCheck : Prop := ∃ i j, P.c i ≠ P.c j ∨ P.s i ≠ P.s j

instance [Fintype V] : Decidable P.NonSyncCheck := by
  unfold NonSyncCheck
  infer_instance

theorem cast_cosDiff (h : P.UnitCheck) (i j : V) :
    (P.cosDiff i j : ℝ) = (P.toCircle h).cosDiff i j := by
  simp only [cosDiff, Rat.cast_add, Rat.cast_mul, CircleCoords.cosDiff, toCircle]

theorem cast_sinDiff (h : P.UnitCheck) (i j : V) :
    (P.sinDiff i j : ℝ) = (P.toCircle h).sinDiff i j := by
  simp only [sinDiff, Rat.cast_sub, Rat.cast_mul, CircleCoords.sinDiff, toCircle]

theorem cast_balance [DecidableEq V] (h : P.UnitCheck) (E : Finset (V × V)) (i : V) :
    (P.balance E i : ℝ) = (P.toCircle h).balance E i := by
  simp only [balance, CircleCoords.balance, Rat.cast_sum, Rat.cast_mul,
    P.cast_sinDiff h, cast_ratIncidence]

theorem cast_augLaplacian [DecidableEq V] (h : P.UnitCheck) (E : Finset (V × V))
    (ref i j : V) : (P.augLaplacian E ref i j : ℝ) =
      KuramotoCertificate.augLaplacian E (P.toCircle h) ref i j := by
  simp only [augLaplacian, KuramotoCertificate.augLaplacian, Rat.cast_add, Rat.cast_sum,
    Rat.cast_mul, P.cast_cosDiff h, cast_ratIncidence, cast_diagonalIndicator, anchor]

theorem nonSync_toCircle (hu : P.UnitCheck) (h : P.NonSyncCheck) : (P.toCircle hu).NonSync := by
  obtain ⟨i, j, h⟩ := h
  refine ⟨i, j, ?_⟩
  exact h.elim (fun hc ↦ Or.inl (fun hh ↦ hc (Rat.cast_injective hh)))
    (fun hs ↦ Or.inr (fun hh ↦ hs (Rat.cast_injective hh)))

end RationalPhases

/-- A candidate with `n` vertices and a possibly rectangular `m`-row rational factor.
The graph's ordering proof prevents loops and double edges independently of checks below. -/
structure RationalCandidate (n m : ℕ) where
  G : CanonicalGraph n
  phases : RationalPhases (Fin n)
  ref : Fin n
  A : Fin m → Fin n → ℚ
  B : Fin n → Fin m → ℚ
  d : Fin m → ℚ

namespace RationalCandidate

variable {n m : ℕ} (C : RationalCandidate n m)

/-- Every conjunct is a finite rational or natural-number comparison. -/
def Valid (k : ℕ) : Prop :=
  C.phases.UnitCheck ∧
  (∀ i, C.phases.balance C.G.edges i = 0) ∧
  C.phases.NonSyncCheck ∧
  (∀ i j, C.phases.augLaplacian C.G.edges C.ref i j = ∑ a : Fin m, C.d a * C.A a i * C.A a j) ∧
  (∀ a, 0 < C.d a) ∧
  (∀ i j, (∑ a : Fin m, C.B i a * C.A a j) = diagonalIndicator ℚ i j) ∧
  (∀ i, k ≤ C.G.degree i)

instance (k : ℕ) : Decidable (C.Valid k) := by
  unfold Valid
  infer_instance

/-- Executable decision on a finite certificate. A proof of `check = true` is sufficient. -/
def check (k : ℕ) : Bool := decide (C.Valid k)

theorem valid_of_check {k : ℕ} (h : C.check k = true) : C.Valid k := of_decide_eq_true h

/-- The end-to-end exact certificate: a bona fide simple undirected graph meets the
normalized degree threshold and possesses a nonsynchronous equilibrium with a positive
Hessian on the reference slice and a strict energy minimum modulo overall rotation. -/
theorem witness_of_valid {k num den : ℕ} (h : C.Valid k) (hn : 2 ≤ n)
    (hden : 0 < den) (hcross : num * (n - 1) ≤ den * k) :
    ∃ θ : Fin n → ℝ,
      (∀ i, C.G.dynamics θ i = 0) ∧ CircleCoords.AngleNonSync θ ∧
      GaugeStrictPD C.G.edges θ C.ref ∧ StrictMinModuloRotation C.G.edges θ ∧
      (num : ℝ) / den ≤ (C.G.graph.minDegree : ℝ) / ((n - 1 : ℕ) : ℝ) := by
  obtain ⟨hu, heq, hns, hf, hd, hleft, hdeg⟩ := h
  let P := C.phases.toCircle hu
  let A : Fin m → Fin n → ℝ := fun a i ↦ C.A a i
  let B : Fin n → Fin m → ℝ := fun i a ↦ C.B i a
  let d : Fin m → ℝ := fun a ↦ C.d a
  have hfactor (i j : Fin n) : augLaplacian C.G.edges P C.ref i j =
      ∑ a : Fin m, d a * A a i * A a j := by
    have hh := congrArg (fun r : ℚ ↦ (r : ℝ)) (hf i j)
    simpa only [C.phases.cast_augLaplacian hu, Rat.cast_sum, Rat.cast_mul, P, A, d] using hh
  have hweights (a : Fin m) : 0 < d a := by
    exact Rat.cast_pos_of_pos (hd a)
  have hleft' (i j : Fin n) : (∑ a : Fin m, B i a * A a j) = diagonalIndicator ℝ i j := by
    have hh := congrArg (fun r : ℚ ↦ (r : ℝ)) (hleft i j)
    simpa only [Rat.cast_sum, Rat.cast_mul, cast_diagonalIndicator, A, B] using hh
  have heq' (i : Fin n) : P.balance C.G.edges i = 0 := by
    have hh := congrArg (fun r : ℚ ↦ (r : ℝ)) (heq i)
    simpa only [C.phases.cast_balance hu, Rat.cast_zero, P] using hh
  have hpd := strictPD_of_factor C.G.edges P C.ref A B d hfactor hweights hleft'
  have hpd' : GaugeStrictPD C.G.edges P.angles C.ref := by
    intro z hz hz0
    rw [P.angleQ_eq]
    exact hpd z hz hz0
  obtain ⟨he, hns', hmin⟩ := stable_candidate_modulo C.G P C.ref heq' hpd
    (C.phases.nonSync_toCircle hu hns)
  exact ⟨P.angles, he, hns', hpd', hmin, C.G.density_lower C.ref hn k num den hdeg hden hcross⟩

theorem witness_of_check {k num den : ℕ} (h : C.check k = true) (hn : 2 ≤ n)
    (hden : 0 < den) (hcross : num * (n - 1) ≤ den * k) :
    ∃ θ : Fin n → ℝ,
      (∀ i, C.G.dynamics θ i = 0) ∧ CircleCoords.AngleNonSync θ ∧
      GaugeStrictPD C.G.edges θ C.ref ∧ StrictMinModuloRotation C.G.edges θ ∧
      (num : ℝ) / den ≤ (C.G.graph.minDegree : ℝ) / ((n - 1 : ℕ) : ℝ) :=
  C.witness_of_valid (C.valid_of_check h) hn hden hcross

end RationalCandidate

end KuramotoCertificate

#print axioms KuramotoCertificate.RationalPhases.cast_balance
#print axioms KuramotoCertificate.RationalPhases.cast_augLaplacian
#print axioms KuramotoCertificate.RationalCandidate.valid_of_check
#print axioms KuramotoCertificate.RationalCandidate.witness_of_valid
#print axioms KuramotoCertificate.RationalCandidate.witness_of_check
