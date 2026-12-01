module

public import KuramotoNearRational
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Arithmetic calibration of the *published* lower bound, not a new result about
the critical Kuramoto threshold. Source: O'Keeffe, arXiv:2610.21271v2, (3)–(4). -/

@[expose] public section

namespace KuramotoCertificate.PublishedBaseline

noncomputable def p (q : ℝ) : ℝ :=
  9*q^8 + 72*q^7 + 288*q^6 + 448*q^5 + 470*q^4 + 88*q^3 - 208*q^2 - 128*q - 15

noncomputable def f (q : ℝ) : ℝ :=
  9*q^6 + 72*q^5 + 288*q^4 + 448*q^3 + 470*q^2 + 88*q - 208 - 128*(1/q) - 15*(1/q^2)

noncomputable def mu (q : ℝ) : ℝ := (4 + 2*q)/(7 + q)

theorem f_eq_div (q : ℝ) (hq : q ≠ 0) : f q = p q / q^2 := by
  unfold f p
  field_simp

theorem f_strictMonoOn : StrictMonoOn f (Set.Ioi 0) := by
  intro a ha b hb hab
  change 0 < a at ha
  change 0 < b at hb
  have h2 := pow_le_pow_left₀ ha.le hab.le 2
  have h3 := pow_le_pow_left₀ ha.le hab.le 3
  have h4 := pow_le_pow_left₀ ha.le hab.le 4
  have h5 := pow_le_pow_left₀ ha.le hab.le 5
  have h6 := pow_le_pow_left₀ ha.le hab.le 6
  have h7 := one_div_le_one_div_of_le ha hab.le
  have h8 := one_div_le_one_div_of_le (pow_pos ha 2) h2
  unfold f
  linarith

/-- The polynomial's unique positive root exists between 0 and 1. -/
theorem unique_positive_root_exists : ∃! q : ℝ, 0 < q ∧ p q = 0 := by
  have hcont : Continuous p := by unfold p; fun_prop
  have hzero : 0 ∈ Set.Icc (p 0) (p 1) := by
    constructor <;> norm_num [p]
  obtain ⟨q, hq, hz⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hcont.continuousOn hzero
  have hqpos : 0 < q := by
    have hq0 := hq.1
    apply lt_of_le_of_ne hq0
    intro hh
    rw [← hh] at hz
    norm_num [p] at hz
  refine ⟨q, ⟨hqpos, hz⟩, ?_⟩
  intro x hx
  have hfq : f q = 0 := by rw [f_eq_div q hqpos.ne', hz, zero_div]
  have hfx : f x = 0 := by rw [f_eq_div x hx.1.ne', hx.2, zero_div]
  exact f_strictMonoOn.injOn hqpos hx.1 (hfq.trans hfx.symm) |>.symm

theorem root_between (q l r : ℝ) (hq : 0 < q) (hzero : p q = 0)
    (hl : 0 < l) (hr : 0 < r) (hneg : f l < 0) (hpos : 0 < f r) : l < q ∧ q < r := by
  have hz : f q = 0 := by rw [f_eq_div q hq.ne', hzero, zero_div]
  constructor
  · by_contra! h
    have hle := f_strictMonoOn.monotoneOn (show q ∈ Set.Ioi (0:ℝ) from hq)
      (show l ∈ Set.Ioi (0:ℝ) from hl) h
    linarith
  · by_contra! h
    have hle := f_strictMonoOn.monotoneOn (show r ∈ Set.Ioi (0:ℝ) from hr)
      (show q ∈ Set.Ioi (0:ℝ) from hq) h
    linarith

theorem root_bracket_24 (q : ℝ) (hq : 0 < q) (hz : p q = 0) :
    (650569166944798802611664 : ℝ)/1000000000000000000000000 < q ∧
      q < (650569166944798802611665 : ℝ)/1000000000000000000000000 := by
  apply root_between q _ _ hq hz <;> norm_num [f]

theorem mu_strictMonoOn : StrictMonoOn mu (Set.Ioi 0) := by
  intro a ha b hb hab
  change 0 < a at ha
  change 0 < b at hb
  unfold mu
  apply (div_lt_div_iff₀ (by linarith : 0 < 7+a) (by linarith : 0 < 7+b)).2
  nlinarith

/-- Exact 24-place enclosing interval, checked with rational arithmetic in Lean. -/
theorem mu_bracket_24 (q : ℝ) (hq : 0 < q) (hz : p q = 0) :
    (692907706369586363651332 : ℝ)/1000000000000000000000000 < mu q ∧
      mu q < (692907706369586363651333 : ℝ)/1000000000000000000000000 := by
  obtain ⟨hl, hr⟩ := root_bracket_24 q hq hz
  constructor
  · calc
      _ < mu ((650569166944798802611664 : ℝ)/1000000000000000000000000) := by norm_num [mu]
      _ < _ := mu_strictMonoOn (by norm_num) hq hl
  · calc
      _ < mu ((650569166944798802611665 : ℝ)/1000000000000000000000000) :=
        mu_strictMonoOn hq (by norm_num) hr
      _ < _ := by norm_num [mu]

theorem mu_lt_693 (q : ℝ) (hq : 0 < q) (hz : p q = 0) : mu q < (693 : ℝ)/1000 := by
  exact (mu_bracket_24 q hq hz).2.trans (by norm_num)

/-- If a candidate passes the rational near-equilibrium checks and the exact
integer density target of 693/1000, it exceeds the published algebraic number. -/
theorem near_certificate_beats_baseline {n m k : ℕ} (C : RationalNearCandidate n m)
    (hcheck : C.check k = true) (hn : 2 ≤ n) (hcross : 693 * (n - 1) ≤ 1000 * k)
    (q : ℝ) (hq : 0 < q) (hz : p q = 0) :
    ∃ θ : Fin n → ℝ,
      (∀ i, C.G.dynamics θ i = 0) ∧ CircleCoords.AngleNonSync θ ∧
      GaugeStrictPD C.G.edges θ C.ref ∧ StrictMinModuloRotation C.G.edges θ ∧
      mu q < (C.G.graph.minDegree : ℝ) / ((n - 1 : ℕ) : ℝ) := by
  obtain ⟨θ, he, hs, hpd, hm, hdeg⟩ :=
    C.witness_of_check (k := k) (num := 693) (den := 1000) hcheck hn (by decide) hcross
  exact ⟨θ, he, hs, hpd, hm, (mu_lt_693 q hq hz).trans_le hdeg⟩

end KuramotoCertificate.PublishedBaseline

#print axioms KuramotoCertificate.PublishedBaseline.unique_positive_root_exists
#print axioms KuramotoCertificate.PublishedBaseline.root_bracket_24
#print axioms KuramotoCertificate.PublishedBaseline.mu_bracket_24
#print axioms KuramotoCertificate.PublishedBaseline.mu_lt_693
#print axioms KuramotoCertificate.PublishedBaseline.near_certificate_beats_baseline
