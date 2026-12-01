"""Generate a Lean-ready rational macro certificate, without writing any files.

Input JSON: x (positive rational masses summing to one), phases (rational unit
circle pairs), P (symmetric rational densities in [0,1]), groups (coarse labels).
All within-coarse-group P entries must be 1. Approximate inputs are rejected.
The output of --format lean is source text; the caller chooses where to save it.
"""

import argparse
from fractions import Fraction as F
import json
from math import lcm
from pathlib import Path
import re
import sys

from audit_s7_data import grounded_ldl, invert, mat, vec


UPPER_PUBLISHED = F(692907706369586363651333, 10 ** 24)


def ceil(x):
    return -(-x.numerator // x.denominator)


def read_candidate(raw, target=None, fiber_multiple=1):
    x = [F(str(t)) for t in raw["x"]]
    n = len(x)
    if n < 2 or sum(x) != 1 or not all(z > 0 for z in x):
        raise ValueError("need at least two strictly positive masses summing to one")
    phases = [[F(str(t)) for t in point] for point in raw["phases"]]
    p = [[F(str(t)) for t in row] for row in raw["P"]]
    groups_raw = raw["groups"]
    if len(phases) != n or len(p) != n or len(groups_raw) != n or any(len(row) != n for row in p):
        raise ValueError("phase/mass/density/group dimensions disagree")
    if any(len(point) != 2 or sum(z*z for z in point) != 1 for point in phases):
        raise ValueError("every phase must be exactly on the rational unit circle")
    if len({tuple(point) for point in phases}) < 2:
        raise ValueError("synchronized phase data")
    labels = list(dict.fromkeys(groups_raw))
    groups = [labels.index(z) for z in groups_raw]
    h = len(labels)
    if any(not 0 <= p[i][j] <= 1 or p[i][j] != p[j][i]
           for i in range(n) for j in range(n)):
        raise ValueError("P must be symmetric in [0,1]")
    if any(p[i][j] != 1 for i in range(n) for j in range(n) if groups[i] == groups[j]):
        raise ValueError("this deterministic route requires complete coarse-group blocks")

    def cosine(i, j):
        return phases[i][0]*phases[j][0] + phases[i][1]*phases[j][1]

    def sine(i, j):
        return phases[i][1]*phases[j][0] - phases[i][0]*phases[j][1]

    if any(sum(x[j]*p[i][j]*sine(i,j) for j in range(n)) for i in range(n)):
        raise ValueError("nonzero exact macro equilibrium residual")
    cos_lower = [min(cosine(i,j) for i in range(n) for j in range(n)
                     if groups[i] == b == groups[j]) for b in range(h)]
    transverse = []
    for i in range(n):
        mass = sum(x[j] for j in range(n) if groups[j] == groups[i])
        negative = sum(x[j]*p[i][j]*max(0,-cosine(i,j)) for j in range(n) if groups[j] != groups[i])
        transverse.append(cos_lower[groups[i]]*mass - 2*negative)
    if min(transverse) <= 0:
        raise ValueError("nonpositive deterministic transverse margin")

    macro_degree = min(sum(x[j]*p[i][j] for j in range(n)) for i in range(n))
    denominator = lcm(*(v.denominator for v in x), *(v.denominator for row in p for v in row))
    if fiber_multiple < 1:
        raise ValueError("fiber multiple must be positive")
    if target is not None:
        if not 0 <= target < 1:
            raise ValueError("target density must be in [0,1)")
        if macro_degree <= target:
            raise ValueError("augmented macro degree does not strictly exceed this target")
        fiber_multiple = max(fiber_multiple, ceil((1-target)/(denominator**2*(macro_degree-target))))
    copies = [int(denominator*z) for z in x]
    g = denominator*fiber_multiple
    order = denominator*g
    m = [z*g for z in copies]
    width = [[int(g*z) for z in row] for row in p]
    d_counts = [[copies[j]*(g if groups[i] == groups[j] else width[i][j])
                 for j in range(n)] for i in range(n)]
    degree_rows = [sum(row)-1 for row in d_counts]
    degree = min(degree_rows)
    ratio = F(degree,order-1)
    assert ratio == (order*macro_degree-1)/(order-1)
    if target is None:
        target = ratio
    assert ratio >= target

    weight = [[x[i]*x[j]*p[i][j]*cosine(i,j) for j in range(n)] for i in range(n)]
    lap = [[(sum(weight[i]) if i == j else 0)-weight[i][j] for j in range(n)] for i in range(n)]
    try:
        l,pivots = grounded_ldl([row[1:] for row in lap[1:]])
    except AssertionError as exc:
        raise ValueError("nonpositive grounded macro LDL pivot") from exc
    a = [[F(1)] + [F(0)]*(n-1)]
    for i in range(n-1):
        row = [l[j][i] for j in range(n-1)]
        a.append([-sum(row)] + row)
    b = invert(a)
    d = [F(1)] + [order**2*z for z in pivots]
    for i in range(n):
        for j in range(n):
            assert sum(b[i][q]*a[q][j] for q in range(n)) == F(i == j)
            assert sum(d[q]*a[q][i]*a[q][j] for q in range(n)) == order**2*lap[i][j]+F(i == j == 0)
    return {"k":n,"h":h,"copies":copies,"cycleSize":g,"groups":groups,"width":width,
            "phases":phases,"cosLower":cos_lower,"A":a,"B":b,"d":d,"order":order,"degree":degree,
            "degreeRow":degree_rows.index(degree),"target":target,"ratio":ratio,
            "macro_degree":macro_degree,"fiber_multiple":fiber_multiple,"transverse":transverse}


def lean_source(z, namespace):
    n,h=z["k"],z["h"]
    t=z["target"]
    out=f"""module

public import KuramotoMacroRational
public import KuramotoBaseline
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! Automatically generated exact arithmetic candidate. Check the supplied data source
and any scientific novelty independently. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace KuramotoCertificate.Blocks.{namespace}

def expectedN : ℕ := {z['order']}
def degree : ℕ := {z['degree']}
def num : ℕ := {t.numerator}
def den : ℕ := {t.denominator}

def data : RationalMacroCandidate {n} {h} {n} where
  copies := {vec(z['copies'])}
  cycleSize := {z['cycleSize']}
  coarse := {vec(z['groups'])}
  width := {mat(z['width']).replace(chr(10),chr(10)+'  ')}
  phases := ⟨{vec([p[0] for p in z['phases']])}, {vec([p[1] for p in z['phases']])}⟩
  cosLower := {vec(z['cosLower'])}
  ref := 0
  A := {mat(z['A']).replace(chr(10),chr(10)+'  ')}
  B := {mat(z['B']).replace(chr(10),chr(10)+'  ')}
  d := {vec(z['d'])}

theorem order_checked : data.vertexCount = expectedN := by decide +kernel

theorem actualOrder : Blowup.N data.copies data.cycleSize = expectedN := by
  rw [← data.vertexCount_eq_N]
  exact order_checked

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem checks_pass : data.check degree = true := by decide +kernel

theorem certificate :
    ∃ G : CanonicalGraph (Blowup.N data.copies data.cycleSize),
      ∃ ref : Fin (Blowup.N data.copies data.cycleSize),
      ∃ θ : Fin (Blowup.N data.copies data.cycleSize) → ℝ,
        (∀ i, G.dynamics θ i = 0) ∧ CircleCoords.AngleNonSync θ ∧ GaugeStrictPD G.edges θ ref ∧
        StrictMinModuloRotation G.edges θ ∧
        (num : ℝ)/den ≤ (G.graph.minDegree : ℝ)/((Blowup.N data.copies data.cycleSize-1 : ℕ) : ℝ) := by
  exact data.witness_of_check (degree := degree) (num := num) (den := den)
    checks_pass (by decide +kernel) (by decide +kernel)
"""
    if t >= UPPER_PUBLISHED:
        out+="""
theorem beats_published (q : ℝ) (hq : 0 < q) (hz : PublishedBaseline.p q = 0) :
    ∃ G : CanonicalGraph (Blowup.N data.copies data.cycleSize),
      ∃ ref : Fin (Blowup.N data.copies data.cycleSize),
      ∃ θ : Fin (Blowup.N data.copies data.cycleSize) → ℝ,
        (∀ i, G.dynamics θ i = 0) ∧ CircleCoords.AngleNonSync θ ∧ GaugeStrictPD G.edges θ ref ∧
        StrictMinModuloRotation G.edges θ ∧
        PublishedBaseline.mu q < (G.graph.minDegree : ℝ)/((Blowup.N data.copies data.cycleSize-1 : ℕ) : ℝ) := by
  obtain ⟨G, ref, θ, he, hs, hp, hm, hd⟩ := certificate
  have htarget : (692907706369586363651333 : ℝ)/1000000000000000000000000 ≤ (num : ℝ)/den := by
    norm_num [num, den]
  exact ⟨G, ref, θ, he, hs, hp, hm, ((PublishedBaseline.mu_bracket_24 q hq hz).2.trans_le htarget).trans_le hd⟩
"""
    out+=f"\nend KuramotoCertificate.Blocks.{namespace}\n\n#print axioms KuramotoCertificate.Blocks.{namespace}.checks_pass\n#print axioms KuramotoCertificate.Blocks.{namespace}.certificate\n"
    if t >= UPPER_PUBLISHED:
        out+=f"#print axioms KuramotoCertificate.Blocks.{namespace}.beats_published\n"
    return out


def main():
    if not __debug__:
        raise RuntimeError("Run with exact arithmetic assertions enabled (without -O).")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input",type=Path)
    parser.add_argument("--target",type=F)
    parser.add_argument("--fiber-multiple",type=int,default=1)
    parser.add_argument("--format",choices=("summary","lean"),default="summary")
    parser.add_argument("--namespace",default="GeneratedCandidate")
    args=parser.parse_args()
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*",args.namespace):
        parser.error("invalid Lean namespace")
    try:
        z=read_candidate(json.loads(args.input.read_text(encoding="utf-8-sig")),args.target,args.fiber_multiple)
    except (ValueError, KeyError, OSError) as exc:
        parser.error(str(exc))
    if args.format=="lean":
        sys.stdout.reconfigure(encoding="utf-8")
        print(lean_source(z,args.namespace),end="")
    else:
        print(json.dumps({"clusters":z["k"],"coarse_groups":z["h"],"graph_order":str(z["order"]),
            "degree":str(z["degree"]),"degree_row":z["degreeRow"],"ratio":str(z["ratio"]),
            "macro_degree":str(z["macro_degree"]),"target":str(z["target"]),
            "passes_target":z["ratio"]>=z["target"],"strictly_above_published_upper_bracket":z["ratio"]>=UPPER_PUBLISHED,
            "fiber_multiple":z["fiber_multiple"],"note":"exact arithmetic candidate; Lean source still must compile"},indent=2))


if __name__=="__main__":
    main()
