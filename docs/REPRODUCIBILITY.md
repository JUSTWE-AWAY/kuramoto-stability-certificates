# Reproducibility and certificate interfaces

## Clean build

The source project uses Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. `lean-toolchain` selects the exact Lean version and `lake-manifest.json` locks Mathlib and its inherited dependencies. No project `.olean`, dependency checkout or machine-specific cache is included.

From a fresh clone with [elan](https://github.com/leanprover/elan):

```sh
lean --version
lake --version
lake exe cache get  # optional: dependency artifacts only
lake build
lake env lean KuramotoStabilityCertificates.lean
python3 -B scripts/verify_release.py
```

On Windows use `python` if `python3` is not available. The build configuration includes all 18 research modules and the entry module, treats Lean warnings as errors, and configures an audit of the axiom dependencies of the `KuramotoCertificate` namespace. The only allowed axioms are `propext`, `Classical.choice`, `Quot.sound`. The entry additionally prints the axiom dependencies of the main certificate and calibration theorems. The independent Python command verifies `MANIFEST.sha256` and the exact rational inputs; it is not a substitute for `lake build`. The supplied arithmetic checks use assertions; do not run Python with `-O` or `PYTHONOPTIMIZE` enabled. See the [release verification status](VERIFICATION_STATUS.md) for what was actually checked before publication.

## Certificate interfaces

The graph type `CanonicalGraph n` stores each unordered edge exactly once (`i<j`). `CanonicalGraph.density_lower` certifies the true finite minimum degree divided by `n−1` via exact integer cross-multiplication. The non-synchrony test is on the unit-circle coordinates, not merely on representatives of the angles. Gauge positive definiteness and strict energy minimum modulo overall rotation are separate conclusions.

### Explicit finite graphs

For exact rational circle points, `RationalCandidate` validates `(cᵢ,sᵢ)` with `cᵢ²+sᵢ²=1`, exact balance, distinct points and a finite edge list. Its anchored Hessian is `L_aug=L+e_ref e_refᵀ`, where the quadratic form of `L` is the sum over unordered edges of `cosDiff(i,j)(zᵢ−zⱼ)²`. The supplied rational `A,B,d` must satisfy

```
L_aug = Aᵀ diag(d) A,    d > 0,    B A = I.
```

The factor may be rectangular and some original cosine weights may be negative. `RationalCandidate.witness_of_check` gives the actual equilibrium, gauge strict positive definiteness, local minimality and the requested degree lower bound. Main files: [KuramotoMatrix.lean](../KuramotoMatrix.lean), [KuramotoRational.lean](../KuramotoRational.lean), [KuramotoCore.lean](../KuramotoCore.lean), [KuramotoInput.lean](../KuramotoInput.lean).

### Nonzero-residual initial centers

`RationalNearCandidate` instead accepts a positive rational margin `c`, an anchored shifted factor `L_aug=cI+Aᵀdiag(d)A` with `d≥0`, an L1 residual bound `ρ`, and a radius `R`. It checks unit-circle and robust phase-separation constraints, and

```
0 < R < 1/2,    ρ + 8 |E| R² < c R / 2.
```

The proof uses explicit trigonometric remainders and a compact gauge ball to find an interior minimizer at an actual zero of the Kuramoto balance. The Hessian remains strictly positive in the resulting witness. This is a conservative sufficient condition, not a complete interval-root solver. See [KuramotoNear.lean](../KuramotoNear.lean), [KuramotoNearRational.lean](../KuramotoNearRational.lean) and [KuramotoNearCalibration.lean](../KuramotoNearCalibration.lean).

### Compressed macrostate / large graph

The deterministic blowup route has fine clusters `a`, coarse groups `group(a)`, positive integer `copies[a]`, and a positive cyclic fiber size `g`. Let `m[a]=copies[a]·g` and `N=Σ_a m[a]`. The integers `width[a,b]≤g` are symmetric; group-internal edges are complete except for self, and edges between groups use a modular cyclic-difference interval of that width. The auxiliary augmented neighbor counts are exact:

```
D[a,b] = copies[b] * (g if group(a)=group(b) else width[a,b]).
```

The graph has no self loops; the true degree in cluster `a` is `Σ_b D[a,b]−1`. This one-count correction is proved in [KuramotoBlocksGraph.lean](../KuramotoBlocksGraph.lean).

The small quotient Hessian uses the symmetric weights `m[a]D[a,b] cosDiff(a,b)`. Its strict positivity can be checked by the factored anchored matrix and left inverse. For each coarse group, `c[group]` is a lower bound on every in-group phase cosine. On centered transverse perturbations it suffices to check, for each cluster `a`,

```
c[group(a)] * Σ_{b: group(b)=group(a)} m[b]
    > 2 Σ_{b: group(b)≠group(a)} D[a,b] max(0, −cosDiff(a,b)).
```

The within-cluster mean directions and centered directions are proved Hessian-orthogonal using the exact equitable row sums; the inequality above supplies the full transverse bound. These hypotheses are checked, not silently assumed. The scoped proof does not cover arbitrary macro templates lacking complete coarse groups or the stated strict bound. The compressed route currently assumes an exactly balanced rational macrostate; there is not yet a compressed implicit-root certificate on the quotient.

Main files: [KuramotoBlocks.lean](../KuramotoBlocks.lean), [KuramotoBlocksPD.lean](../KuramotoBlocksPD.lean), [KuramotoBlocksWitness.lean](../KuramotoBlocksWitness.lean), [KuramotoBlowup.lean](../KuramotoBlowup.lean), [KuramotoMacroMatrix.lean](../KuramotoMacroMatrix.lean), [KuramotoMacroRational.lean](../KuramotoMacroRational.lean). The corresponding independent mathematical construction is [DETERMINISTIC_BLOWUP.md](DETERMINISTIC_BLOWUP.md).

The generator `scripts/make_macro_candidate.py` accepts rational-string JSON fields `x` (positive normalized masses), `phases` (unit circle pairs), `P` (symmetric densities) and `groups` (coarse labels). It computes exact integer blowup counts and the anchored LDL factor; it rejects nonzero balances, nonpositive relevant margins, or an impossible specified target. For example:

```sh
python3 -B scripts/make_macro_candidate.py data/two-square-small.json
python3 -B scripts/make_macro_candidate.py data/two-square-small.json --format lean --namespace GeneratedCandidate
```

The second command prints source text. To verify a generated source, save it separately and run `lake env lean GeneratedCandidate.lean` after `lake build` (with the actual filename substituted). A Python pass alone is not a certified Lean pass. For genuine new inputs, `--target 693/1000` may be used; the generator requires the augmented macro degree to be strictly higher, and chooses a large enough integer fiber multiple to account for the removal of self counts at finite `N`. It never searches for improved phase configurations.

## Included inputs and checks

| Input or result | Source and verification |
| --- | --- |
| Six-cycle | Exact direct instance in `KuramotoCalibration.lean`; rational nonstationary center with a nearby true witness in `KuramotoNearCalibration.lean`. |
| Two-square finite examples | `data/exact_c4_certificates.json`, deterministically regenerated by `scripts/exact_c4_family.py`; largest listed finite graph proved in `KuramotoMacroCalibration.lean`. |
| Seven-cluster rational baseline | `data/baseline_S7_rational.json`, regenerated by `scripts/exact_macro.py`; independent rational factor/literal audit in `scripts/audit_s7_data.py`; actual graph theorem in `KuramotoS7Replay.lean`. |
| First-variation dual | `data/s7_tangent_dual_certificate.json`; independent polynomial/interval verification by `scripts/verify_s7_tangent_certificate.py`. The analytic derivation is in `docs/S7_FIRST_VARIATION_OBSTRUCTION.md` and is not fully Lean-formalized. |
| Chinese previous-project assessment | `docs/previous-project-assessments.zh.md`, supplied document retained verbatim; the four prior projects' source code is not included. |

The exact S7 data byte SHA-256 is `159d494862d4d6d5f33bce1a426b449ae785551d57b37c9b48d0205993d64129`. The audit reconstructs its rational factor independently and compares the literal inputs in the Lean source. Its theorem proves the exact ratio lies between `0.69290502464936` and `0.69290502464937`, strictly below the published lower bound. The two-square finite theorem proves the stated exact regular degree ratio; the analytic upper theorem for the full orbit-uniform family is in `docs/c4_two_exact_sharp_upper.md` and is not fully Lean-formalized.

The default Python verification uses no third-party packages and does not overwrite any input. The following optional extra algebraic checks require [SymPy](https://www.sympy.org/):

```sh
python3 -B scripts/check_sharp_arithmetic.py
python3 -B scripts/s7_tangent_exact.py
python3 -B scripts/satellite_no_go.py
```

The latter two concern the first-variation dual and supporting dipole calculation. The finite grid in the satellite script is illustrative only, not the basis of a universal theorem. An optional generator write uses an explicitly selected fresh output path, never the supplied data. Raw exploratory searches, solver logs, caches and any unreviewed stronger asymptotic extensions are intentionally not part of this release.
