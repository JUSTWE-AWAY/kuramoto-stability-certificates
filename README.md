# Kuramoto stability certificates

Lean 4 and exact rational certificates for strictly stable, nonsynchronous equilibria of the homogeneous Kuramoto model on finite, undirected, unweighted simple graphs. This repository also records two restricted-family mathematical obstructions and their supporting arithmetic checks.

**Research status: no improvement over the published critical-connectivity lower bound is claimed.** The public lower-bound value from [O'Keeffe, *Beyond 11/16* (arXiv:2610.21271v2)](https://arxiv.org/html/2610.21271v2) is

\[
0.692907706369586363651332<\mu_0<0.692907706369586363651333<0.693.
\]

The related [upper bound of 0.717 (arXiv:2611.40684v1)](https://arxiv.org/html/2611.40684v1) is not reproved here. The global critical threshold remains open.

## Build and reproduce

Requirements: [elan](https://github.com/leanprover/elan), which reads the pinned `lean-toolchain`, and Python 3.10 or newer for the standard-library arithmetic scripts. The lockfile pins Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (Lean `v4.37.0-rc1`). From a clone's root:

```sh
lake exe cache get  # optional Mathlib cache; may save dependency build time
lake build
python3 -B scripts/verify_release.py
```

On Windows `python` may be used in place of `python3`. The default Lake target covers all 18 research modules and the public entry module, which audits the exposed `KuramotoCertificate` declarations for axioms outside `propext`, `Classical.choice`, and `Quot.sound`. The [successful Ubuntu CI run](https://github.com/JUSTWE-AWAY/kuramoto-stability-certificates/actions/runs/46679428838) completed `lake build --wfail` for all 19 project modules, audited 530 declarations, and passed the standard-library exact certificate checks. [Verification scope and recipes](docs/REPRODUCIBILITY.md) give individual commands and data provenance; the [release verification status](docs/VERIFICATION_STATUS.md) distinguishes the earlier local direct Lean checks from this completed Ubuntu Lake build.

## Formal certificate scope

The finite angle potential is \(E(\theta)=\sum_{\{i,j\}\in G}(1-\cos(\theta_i-\theta_j))\), with its negative-gradient Kuramoto flow. The normalized minimum degree is \(\delta(G)/(N-1)\). Each simple-graph edge is stored once. Strict positive definiteness on the reference slice and strict local minimality modulo a common rotation are separate conclusions.

| Entry point | Input and proved result |
|---|---|
| `KuramotoCertificate.strictLocalMin_of_balance_pd` | Exact balance and strict gauge Hessian imply a strict local energy minimum. |
| `RationalCandidate.witness_of_check` | Exact rational circle points, edge list, and a factored anchored Hessian. |
| `RationalNearCandidate.witness_of_check` | Inexact rational circle center, certified residual/radius/shifted factor; a genuine nearby exact equilibrium exists. |
| `Blocks.RationalMacroCandidate.witness_of_check` | Rational equitable cluster data and a small matrix factor certify a deterministic actual simple graph without enumerating its vertices. |

All names above are within `KuramotoCertificate`. The full interface is [KuramotoStabilityCertificates.lean](KuramotoStabilityCertificates.lean). See [certificate details](docs/REPRODUCIBILITY.md#certificate-interfaces) for the hypotheses, exact integer blowup and current limitations. The certificate tools validate candidate inputs; they do not search for an improving graph.

### Checked examples (not new lower bounds)

| Example | Verified actual minimum-degree ratio |
|---|---:|
| Six-cycle, exact and nearby-rational versions | \(2/5\) |
| Deterministic two-square graph (4,060,353,016 vertices) | \(2791492697/4060353015\) |
| Seven-cluster S7 rational baseline | \(0.69290502464936\ldots\), strictly below \(\mu_0\) |

The S7 baseline has a 534-digit finite graph order but only seven clusters in its arithmetic certificate. [KuramotoS7Replay.lean](KuramotoS7Replay.lean) proves an actual simple-graph witness and the exact degree ratio, using [the supplied rational data](data/baseline_S7_rational.json). The two-square example is checked in [KuramotoMacroCalibration.lean](KuramotoMacroCalibration.lean).

## Research notes

- [Exact sharp upper bound for the orbit-uniform two-square family](docs/c4_two_exact_sharp_upper.md): analytic proof that its supremum is 11/16, with [the explicit sharpness construction](docs/exact_c4_family.md). The four points within each of the two squares have equal masses within their orbit; the orbit totals may differ. This is not a global upper bound or a claim of priority. The analytic upper theorem is not fully Lean-formalized.
- [Exact first-variation obstruction at the seven-cluster threshold](docs/S7_FIRST_VARIATION_OBSTRUCTION.md): a strictly negative leading degree slope, less than \(-9/100\), for smooth perturbations of the specified limiting seven-cluster pattern. [Exact dual coefficients](data/s7_tangent_dual_certificate.json) and an [independent standard-library verifier](scripts/verify_s7_tangent_certificate.py) are supplied. The general asymptotic proof is not fully Lean-formalized; different limiting patterns or nonsmooth rates are outside its scope. The [supporting dipole note](docs/SATELLITE_OBSTRUCTION.md) supplies the leading formulas used there.

### Previous project assessments (Chinese)

[四项课题的理论水准和发表潜力](docs/previous-project-assessments.zh.md) is the supplied Chinese assessment document, reproduced verbatim. It assesses four separate prior topics; their source repositories are not reproduced here.

## References and license

- K. P. O'Keeffe, [*Beyond 11/16: dense Kuramoto networks that resist synchrony*](https://arxiv.org/html/2610.21271v2).
- K. P. O'Keeffe, [*Below 3/4: the critical connectivity of Kuramoto networks is at most 0.717*](https://arxiv.org/html/2611.40684v1).
- E. A. Canale, [*From weighted to unweighted graphs in Synchronizing Graph Theory* (arXiv:2209.06362v3)](https://arxiv.org/html/2209.06362v3), especially §V for the established 11/16 construction.
- [Lean](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4), pinned in the build files.

Repository-original materials are provided under [Apache License 2.0](LICENSE). See [NOTICE.md](NOTICE.md) for attribution and the limits of that license with respect to referenced works. No scholarly novelty or publication acceptance is asserted.
