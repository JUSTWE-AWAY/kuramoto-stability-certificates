module

public import KuramotoNearRational
public import KuramotoCalibration
import Mathlib.Data.Fin.VecNotation

/-! CALIBRATION ONLY. A fully rational unit-circle center is NOT an equilibrium.
Kernel-checked rational residual and shifted-Hessian certificates nevertheless imply
an exact nonsynchronous stable equilibrium near it on the six-cycle. The density is
still 2/5, not a new lower bound. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace KuramotoCertificate.Calibration

def nearC : ℚ := 236052993/472105985
def nearS : ℚ := 408855776/472105985

/-- This rational point comes from the stereographic parameter `10864/18817`,
whose Pell residual `18817² − 3·10864²` equals exactly one. -/
def nearPhase6 : RationalPhases (Fin 6) :=
  ⟨![1, nearC, -nearC, -1, -nearC, nearC],
    ![0, nearS, nearS, 0, -nearS, -nearS]⟩

/-- Six rows factor the reference-augmented cycle matrix with weight `2/5` after
subtracting `I/100`; the other six rows add the exact excess edge weights. -/
def nearA6 : Fin 12 → Fin 6 → ℚ := ![
  ![1, -40/179, 0, 0, 0, -40/179],
  ![0, 1, -7160/12541, 0, 0, -1600/12541],
  ![0, 0, 1, -501640/704339, 0, -64000/704339],
  ![0, 0, 0, 1, -28173560/35577181, -2560000/35577181],
  ![0, 0, 0, 0, 1, -1525487240/1683654899],
  ![0, 0, 0, 0, 0, 1],
  ![1, -1, 0, 0, 0, 0],
  ![0, 1, -1, 0, 0, 0],
  ![0, 0, 1, -1, 0, 0],
  ![0, 0, 0, 1, -1, 0],
  ![0, 0, 0, 0, 1, -1],
  ![1, 0, 0, 0, 0, -1]]

def nearD6 : Fin 12 → ℚ := ![
  179/100, 12541/17900, 704339/1254100, 35577181/70433900,
  1683654899/3557718100, 49407997821/168365489900,
  nearC-2/5, 1-2*nearC^2-2/5, nearC-2/5,
  nearC-2/5, 1-2*nearC^2-2/5, nearC-2/5]

def rationalNear6 : RationalNearCandidate 6 12 where
  G := cycle6
  phases := nearPhase6
  ref := 0
  A := nearA6
  d := nearD6
  margin := 1/100
  residual := 1/100000000
  radius := 1/20000

/-- Nontrivial test: the supplied center really is NOT stationary. -/
theorem nearC6_center_nonzero : nearPhase6.balance cycle6.edges (1 : Fin 6) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- Every check is evaluated as an exact rational or natural-number comparison by
the Lean kernel, with no compiled-code extra axiom. -/
theorem nearC6_checks_pass : rationalNear6.check 2 = true := by
  decide +kernel

theorem nearC6_exact_witness :
    ∃ θ : Fin 6 → ℝ,
      (∀ i, cycle6.dynamics θ i = 0) ∧ CircleCoords.AngleNonSync θ ∧
      GaugeStrictPD cycle6.edges θ 0 ∧ StrictMinModuloRotation cycle6.edges θ ∧
      (2 : ℝ) / 5 ≤ (cycle6.graph.minDegree : ℝ) / ((6 - 1 : ℕ) : ℝ) := by
  exact rationalNear6.witness_of_check nearC6_checks_pass (by decide) (by decide) (by decide)

end KuramotoCertificate.Calibration

#print axioms KuramotoCertificate.Calibration.nearC6_center_nonzero
#print axioms KuramotoCertificate.Calibration.nearC6_checks_pass
#print axioms KuramotoCertificate.Calibration.nearC6_exact_witness
