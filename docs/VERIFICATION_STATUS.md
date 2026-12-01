# Release verification status (2026-12-01)

This records the evidence at preparation of the public source candidate. It is not a claim of publication acceptance or of a new Kuramoto lower bound.

## Lean and Lake

- Selected toolchain: Lean `4.37.0-rc1` (`0b77e12952ad39077d80d8bd6b66d601f225c321`), Lake `5.0.0-src+0b77e12`.
- Locked Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- All 18 research modules had passed direct Lean compilation before packaging, including the six-cycle, the exact macro blowup and S7 replay. Sixteen module files are byte-identical to those inputs; the other two differ only in documentation comments to correct repository-relative source references. The main printed declarations used only `propext`, `Classical.choice`, and `Quot.sound`.
- A fresh portable `lake build` **has not been completed locally for this release candidate**. Local dependency materialization was stopped; no partial cache is included in the source repository. The configured [official Lean GitHub Action](https://github.com/leanprover/lean-action) is the planned independent clean Ubuntu build of the committed release. Its eventual workflow result, not the earlier direct Lean checks, is the evidence for the standard Lake entry point.

## Exact arithmetic

The following commands were executed from the release source tree (all returned exit 0):

| Check | Result |
| --- | --- |
| `python -B scripts/verify_release.py` | Manifest hashes verified; both finite graph families' data regenerated; S7 factor/literal readback passed; all 30 first-variation stationarity coefficients and exact multiplier/slope signs passed; candidate generator checked and below-bound S7 correctly rejected for the 0.693 target. |
| `python -B scripts/check_sharp_arithmetic.py` | Exact algebra and derivative identities for the written two-square proof checked (SymPy 1.14.0). |
| `python -B scripts/s7_tangent_exact.py` | Exact selected 22-row dual, all stationarity identities and rational signs regenerated; supplied JSON matched (SymPy 1.14.0). |
| `python -B scripts/satellite_no_go.py` | Exact supporting dipole identities and rational constants checked; the 30,625-point sanity grid is illustrative, not proof of a universal inequality (SymPy 1.14.0). |

The full analytic proofs of the restricted upper bound and smooth first-variation obstruction are not claimed to be Lean-formalized. The exact instance witnesses and general sufficient certificate theorems are separate from those analytic claims. Full exploratory logs and machine caches are not part of this release.

`MANIFEST.sha256` lists the public source and data hashes (excluding the manifest itself). The standard verification command is `python -B scripts/verify_release.py`.
