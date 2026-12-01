module

public import KuramotoCore
public import KuramotoInput
public import KuramotoMatrix
public import KuramotoRational
public import KuramotoCalibration
public import KuramotoNear
public import KuramotoNearRational
public import KuramotoNearCalibration
public import KuramotoBaseline
public import KuramotoBlocks
public import KuramotoBlocksPD
public import KuramotoBlocksGraph
public import KuramotoBlocksWitness
public import KuramotoBlowup
public import KuramotoMacroMatrix
public import KuramotoMacroRational
public import KuramotoMacroCalibration
public import KuramotoS7Replay
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Default Lake entry point. The build also checks the axiom set of all
declarations exposed under the project's namespace in this environment. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc name _ =>
    if Name.isPrefixOf `KuramotoCertificate name then acc.push name else acc
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  if names.isEmpty then
    throwError "Kuramoto namespace axiom audit found no declarations"
  for name in names do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
  logInfo m!"KuramotoCertificate axiom audit: {names.size} declarations; only propext, Classical.choice, Quot.sound allowed."

#print axioms KuramotoCertificate.strictLocalMin_of_balance_pd
#print axioms KuramotoCertificate.RationalCandidate.witness_of_check
#print axioms KuramotoCertificate.RationalNearCandidate.witness_of_check
#print axioms KuramotoCertificate.Blocks.RationalMacroCandidate.witness_of_check
#print axioms KuramotoCertificate.Calibration.six_cycle_calibration
#print axioms KuramotoCertificate.Calibration.nearC6_exact_witness
#print axioms KuramotoCertificate.Blocks.MacroCalibration.realized_witness_exact
#print axioms KuramotoCertificate.PublishedBaseline.mu_lt_693
#print axioms KuramotoCertificate.Blocks.S7Replay.witness_exact
#print axioms KuramotoCertificate.Blocks.S7Replay.below_mu0
