module

public import KuramotoMacroRational
public import KuramotoBaseline
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! CALIBRATION ONLY, not a new lower bound. The deterministic two-square candidate
is the explicit finite Canale-type example documented in
`docs/exact_c4_family.md` (parameters u=5473, v=23184).
Its order is over four billion; only an 8-cluster rational factor is kernel checked. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace KuramotoCertificate.Blocks.MacroCalibration

def gc : ℕ := 507544127

def hc : ℕ := 253772063

def c : ℚ := 507544127/567451585
def s : ℚ := 253772064/567451585

def width : Fin 8 → Fin 8 → ℕ := ![
  ![507544127, 507544127, 0, 507544127, 507544127, 253772063, 0, 507544127],
  ![507544127, 507544127, 507544127, 0, 507544127, 507544127, 253772063, 0],
  ![0, 507544127, 507544127, 507544127, 0, 507544127, 507544127, 253772063],
  ![507544127, 0, 507544127, 507544127, 253772063, 0, 507544127, 507544127],
  ![507544127, 507544127, 0, 253772063, 507544127, 507544127, 0, 507544127],
  ![253772063, 507544127, 507544127, 0, 507544127, 507544127, 507544127, 0],
  ![0, 253772063, 507544127, 507544127, 0, 507544127, 507544127, 507544127],
  ![507544127, 0, 253772063, 507544127, 507544127, 0, 507544127, 507544127]]

def A : Fin 8 → Fin 8 → ℚ := ![
  ![1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, -128800520679868128/322001301319012225, -257601040852192129/322001301319012225, 64400260213048032/322001301319012225, 0],
  ![0, 0, 1, 0, 0, -128800520679868128/322001301319012225, -257601040852192129/322001301319012225, 64400260213048032/322001301319012225],
  ![0, 0, 0, 1, 64400260213048032/322001301319012225, 0, -128800520679868128/322001301319012225, -257601040852192129/322001301319012225],
  ![-163429869370822008239952575/163429869435222268706772671, 0, 0, 0, 1, -65371947825609115500884256/163429869435222268706772671, 32685973912804557623556096/163429869435222268706772671, 32685973848404297410508064/163429869435222268706772671],
  ![-31574778321459189921082781476626489151008575/18944867094071915914093578778136747068013568, 0, 0, 0, 0, 1, -25259822703618159434765856495019291154850047/18944867094071915914093578778136747068013568, 18944866965502716720877529596754516618922527/9472433547035957957046789389068373534006784],
  ![41473935024339078190444109200429825/82947870571653739114561663849118017, 0, 0, 0, 0, 0, 1, -124421805595992817305005773049547842/82947870571653739114561663849118017],
  ![-1, 0, 0, 0, 0, 0, 0, 1]]

def B : Fin 8 → Fin 8 → ℚ := ![
  ![1, 0, 0, 0, 0, 0, 0, 0],
  ![1, 1, 0, 0, 128800520679868128/322001301319012225, 50519645390646744611382680298547600689899327/52624630632537832027742136882940393344902975, 6100271827692449633040396017593367273817929307005296638284159/6100271857606890515909902808073924336034489418081202657868800, -41473935024339078190444109200429825/82947870571653739114561663849118017],
  ![1, 0, 1, 0, 0, 128800520679868128/322001301319012225, 32051186685176439233846366671132116399811101212838817/24038390047562093028135290762634630800159663823679200, 82947870375537895766534837518789250/82947870571653739114561663849118017],
  ![1, 0, 0, 1, -64400260213048032/322001301319012225, -4209970450603026528879677575030645000584192/52624630632537832027742136882940393344902975, 31574778470765356544753435067819770080338241/94724335171747245702093082880212657292962175, 124421805726736712698622963199124225/82947870571653739114561663849118017],
  ![1, 0, 0, 0, 1, 65371947825609115500884256/163429869435222268706772671, 24884361060363810585393627289170241/74653083540637144024227894438911712, -41473935155082973584061299350006208/82947870571653739114561663849118017],
  ![1, 0, 0, 0, 0, 1, 25259822703618159434765856495019291154850047/18944867094071915914093578778136747068013568, 196115843348026826330328767/82947870571653739114561663849118017],
  ![1, 0, 0, 0, 0, 0, 1, 124421805595992817305005773049547842/82947870571653739114561663849118017],
  ![1, 0, 0, 0, 0, 0, 0, 1]]

def d : Fin 8 → ℚ := ![1, 288006719323591295, 288006719323591295, 288006719323591295, 42099704472851117426218187850612519218506559/182720148805536077710626625, 619231432838438506035233451066995524290679726611908394244855280173056/29861930062473145356606039545511485664088644834965375, 10844927713143594186456724050241340688452389138925160722992511/53751474131279221793037157697913037517953195548797375, 37655120532284148387284400398953228025794560/82947870571653739114561663849118017]

def data : RationalMacroCandidate 8 8 8 where
  copies := fun _ ↦ 1
  cycleSize := gc
  coarse := fun a ↦ a
  width := width
  phases := ⟨![1, 0, -1, 0, c, -s, -c, s],
    ![0, 1, 0, -1, s, c, -s, -c]⟩
  cosLower := fun _ ↦ 1
  ref := 0
  A := A
  B := B
  d := d

theorem vertexCount : data.vertexCount = 4060353016 := by decide +kernel

theorem actualOrder : Blowup.N data.copies data.cycleSize = 4060353016 := by
  rw [← data.vertexCount_eq_N]
  exact vertexCount

theorem positive_cycle : 0 < data.cycleSize := by decide +kernel

noncomputable def realized : CanonicalGraph (Blowup.N data.copies data.cycleSize) :=
  data.realized positive_cycle

theorem regular_augmented_counts (a : Fin 8) : (∑ b : Fin 8, data.D a b) = 2791492698 := by
  decide +revert +kernel

theorem realized_degree (i : Fin (Blowup.N data.copies data.cycleSize)) : realized.degree i = 2791492697 := by
  let _ : NeZero data.cycleSize := ⟨positive_cycle.ne'⟩
  let tag := Blowup.tag data.copies data.cycleSize
  have hw : ∀ a b, data.width a b ≤ data.cycleSize := by decide +kernel
  have hs : ∀ a b, data.width a b = data.width b a := by decide +kernel
  have hh (a : Fin 8) : augCount realized tag i a = data.D (tag i) a :=
    Blowup.augCount_graph _ _ _ _ hw hs i a
  have h := augCount_sum_degree realized tag i
  simp only [hh, regular_augmented_counts] at h
  omega

theorem realized_minDegree : realized.graph.minDegree = 2791492697 := by
  let ref : Fin (Blowup.N data.copies data.cycleSize) := ⟨0, by rw [actualOrder]; decide⟩
  apply le_antisymm
  · have hh := realized.graph.minDegree_le_degree ref
    simpa only [← realized.degree_eq_graph, realized_degree] using hh
  · apply realized.minDegree_lower ref
    intro i
    rw [realized_degree]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Kernel-only exact computation on 8 clusters (not on billions of vertices). -/
theorem checks_pass : data.check 2791492697 = true := by
  decide +kernel

/-- A genuine finite simple graph of order 4,060,353,016, with exact non-sync
strictly stable equilibrium and normalized degree at least the stated rational. -/
theorem witness :
    ∃ G : CanonicalGraph (Blowup.N data.copies data.cycleSize),
      ∃ ref : Fin (Blowup.N data.copies data.cycleSize),
      ∃ θ : Fin (Blowup.N data.copies data.cycleSize) → ℝ,
        (∀ i, G.dynamics θ i = 0) ∧ CircleCoords.AngleNonSync θ ∧ GaugeStrictPD G.edges θ ref ∧
        StrictMinModuloRotation G.edges θ ∧
        (2791492697 : ℝ)/4060353015 ≤
          (G.graph.minDegree : ℝ)/((Blowup.N data.copies data.cycleSize-1 : ℕ) : ℝ) := by
  exact data.witness_of_check (degree := 2791492697) (num := 2791492697) (den := 4060353015)
    checks_pass (by decide) (by rw [vertexCount])

/-- This is the named deterministic graph, with its exact finite degree ratio
(not merely an existential graph with an unspecified higher density). -/
theorem realized_witness_exact :
    ∃ ref : Fin (Blowup.N data.copies data.cycleSize),
      ∃ θ : Fin (Blowup.N data.copies data.cycleSize) → ℝ,
        (∀ i, realized.dynamics θ i = 0) ∧ CircleCoords.AngleNonSync θ ∧
        GaugeStrictPD realized.edges θ ref ∧ StrictMinModuloRotation realized.edges θ ∧
        (realized.graph.minDegree : ℝ)/((Blowup.N data.copies data.cycleSize-1 : ℕ) : ℝ) =
          (2791492697 : ℝ)/4060353015 := by
  obtain ⟨ref, θ, he, hs, hpd, hm, _⟩ := data.realized_witness_of_valid
    (degree := 2791492697) (num := 2791492697) (den := 4060353015) positive_cycle
      (of_decide_eq_true checks_pass) (by decide) (by rw [vertexCount])
  refine ⟨ref, θ, he, hs, hpd, hm, ?_⟩
  rw [realized_minDegree, actualOrder]
  norm_num

theorem reported_ratio_below_mu0 (q : ℝ) (hq : 0 < q) (hz : PublishedBaseline.p q = 0) :
    (2791492697 : ℝ)/4060353015 < PublishedBaseline.mu q := by
  exact (show (2791492697 : ℝ)/4060353015 <
    (692907706369586363651332 : ℝ)/1000000000000000000000000 by norm_num).trans
      (PublishedBaseline.mu_bracket_24 q hq hz).1

end KuramotoCertificate.Blocks.MacroCalibration

#print axioms KuramotoCertificate.Blocks.MacroCalibration.vertexCount
#print axioms KuramotoCertificate.Blocks.MacroCalibration.regular_augmented_counts
#print axioms KuramotoCertificate.Blocks.MacroCalibration.realized_minDegree
#print axioms KuramotoCertificate.Blocks.MacroCalibration.checks_pass
#print axioms KuramotoCertificate.Blocks.MacroCalibration.witness
#print axioms KuramotoCertificate.Blocks.MacroCalibration.realized_witness_exact
#print axioms KuramotoCertificate.Blocks.MacroCalibration.reported_ratio_below_mu0
