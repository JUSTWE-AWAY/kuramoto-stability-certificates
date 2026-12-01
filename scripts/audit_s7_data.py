"""Rebuild the exact rational S7 macro factor and compare the Lean literals.

Read-only audit, standard Python library only. The supplied rational baseline
is a pinned input; this script never alters that input or the Lean source.
"""

import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent.parent
INPUT = ROOT / "data" / "baseline_S7_rational.json"
SOURCE = ROOT / "KuramotoS7Replay.lean"
INPUT_SHA256 = "159D494862D4D6D5F33BCE1A426B449AE785551D57B37C9B48D0205993D64129"


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest().upper()


def invert(a):
    n = len(a)
    x = [list(row) for row in a]
    b = [[F(i == j) for j in range(n)] for i in range(n)]
    for i in range(n):
        p = next(j for j in range(i, n) if x[j][i])
        x[i], x[p] = x[p], x[i]
        b[i], b[p] = b[p], b[i]
        d = x[i][i]
        x[i] = [t / d for t in x[i]]
        b[i] = [t / d for t in b[i]]
        for j in range(n):
            if i != j:
                d = x[j][i]
                x[j] = [u - d * v for u, v in zip(x[j], x[i])]
                b[j] = [u - d * v for u, v in zip(b[j], b[i])]
    assert all(x[i][j] == F(i == j) for i in range(n) for j in range(n))
    return b


def grounded_ldl(q):
    n = len(q)
    l = [[F(i == j) for j in range(n)] for i in range(n)]
    d = []
    for i in range(n):
        pivot = q[i][i] - sum(d[j] * l[i][j] ** 2 for j in range(i))
        assert pivot > 0
        d.append(pivot)
        for j in range(i + 1, n):
            l[j][i] = (q[j][i] - sum(d[t] * l[j][t] * l[i][t] for t in range(i))) / pivot
    return l, d


def calculate(t):
    n = 7
    x = list(map(F, t["x"]))
    p = [list(map(F, row)) for row in t["P"]]
    phase = [list(map(F, row)) for row in t["phases"]]
    copies = list(map(int, t["X"]))
    g = int(t["ring_g"])
    expect_n, expect_degree = int(t["N"]), int(t["delta"])
    group = t["groups"]

    assert sum(x) == 1 and all(c > 0 for c in copies) and g > 0
    assert sum(copies) * g == expect_n and all(c * g == expect_n * xx for c, xx in zip(copies, x))
    assert all(c * c + s * s == 1 for c, s in phase)
    assert len({tuple(pair) for pair in phase}) > 1
    assert all(0 <= p[i][j] <= 1 and p[i][j] == p[j][i]
               for i in range(n) for j in range(n))

    def cos(i, j):
        return phase[i][0] * phase[j][0] + phase[i][1] * phase[j][1]

    def sin(i, j):
        return phase[i][1] * phase[j][0] - phase[i][0] * phase[j][1]

    width_f = [[g * z for z in row] for row in p]
    assert all(z.denominator == 1 for row in width_f for z in row)
    width = [[int(z) for z in row] for row in width_f]
    assert all(p[i][j] == 1 for i in range(n) for j in range(n) if group[i] == group[j])
    count = [[copies[j] * (g if group[i] == group[j] else width[i][j])
              for j in range(n)] for i in range(n)]
    size = [c * g for c in copies]
    for i in range(n):
        assert sum(count[i][j] * sin(i, j) for j in range(n)) == 0
        assert all(cos(i, j) >= F(9, 10) for j in range(n) if group[i] == group[j])
        mass = sum(size[j] for j in range(n) if group[i] == group[j])
        negative = sum(count[i][j] * max(0, -cos(i, j))
                       for j in range(n) if group[i] != group[j])
        assert F(9, 10) * mass > 2 * negative
    degree = [sum(row) - 1 for row in count]
    assert min(degree) == expect_degree and degree.index(expect_degree) == 4

    weight = [[x[i] * x[j] * p[i][j] * cos(i, j) for j in range(n)] for i in range(n)]
    assert all(expect_n ** 2 * weight[i][j] == size[i] * count[i][j] * cos(i, j)
               for i in range(n) for j in range(n))
    lap = [[(sum(weight[i]) if i == j else 0) - weight[i][j]
            for j in range(n)] for i in range(n)]
    assert all(sum(row) == 0 for row in lap)
    l, pivots = grounded_ldl([row[1:] for row in lap[1:]])
    a = [[F(1)] + [F(0)] * (n - 1)]
    for i in range(n - 1):
        row = [l[j][i] for j in range(n - 1)]
        a.append([-sum(row)] + row)
    b = invert(a)
    d = [F(1)] + [expect_n ** 2 * t for t in pivots]
    assert all(v > 0 for v in d)
    for i in range(n):
        for j in range(n):
            assert sum(b[i][k] * a[k][j] for k in range(n)) == F(i == j)
            assert sum(d[k] * a[k][i] * a[k][j] for k in range(n)) == (
                expect_n ** 2 * lap[i][j] + F(i == j == 0))

    return {"cycleSize": g, "expectedN": expect_n, "expectedDegree": expect_degree,
            "copies": copies, "width": width, "A": a, "B": b, "d": d,
            "coarse": group, "c": [q[0] for q in phase], "s": [q[1] for q in phase]}


def vec(values):
    return "![" + ", ".join(map(str, values)) + "]"


def mat(rows):
    return "![\n  " + ",\n  ".join(map(vec, rows)) + "]"


def audit_source(data, source):
    text = source.read_text(encoding="utf-8")
    for key in ("cycleSize", "expectedN", "expectedDegree"):
        assert f"def {key} : ℕ := {data[key]}" in text, key
    assert f"def copies : Fin 7 → ℕ := {vec(data['copies'])}" in text
    assert f"def width : Fin 7 → Fin 7 → ℕ := {mat(data['width'])}" in text
    for key in ("A", "B"):
        assert f"def {key} : Fin 7 → Fin 7 → ℚ := {mat(data[key])}" in text, key
    assert f"def d : Fin 7 → ℚ := {vec(data['d'])}" in text
    assert f"coarse := {vec(data['coarse'])}" in text
    assert f"phases := ⟨{vec(data['c'])}, {vec(data['s'])}⟩" in text
    assert "cosLower := fun _ ↦ 9/10" in text


def main():
    if not __debug__:
        raise RuntimeError("Run the exact verification without Python optimization (-O).")
    ap = argparse.ArgumentParser()
    ap.add_argument("--input", type=Path, default=INPUT)
    ap.add_argument("--source", type=Path, default=SOURCE)
    args = ap.parse_args()
    actual_hash = sha256(args.input)
    assert actual_hash == INPUT_SHA256, "baseline input changed"
    data = calculate(json.loads(args.input.read_text(encoding="utf-8-sig")))
    audit_source(data, args.source)
    print("Pinned input SHA256:", actual_hash)
    print("Lean source SHA256:", sha256(args.source))
    print("Vertex count digits:", len(str(data["expectedN"])))
    print("Minimum-degree row:", 4)
    print("Exact unit, balance, transverse, degree, factor, left inverse, Lean literal equality: PASS")


if __name__ == "__main__":
    main()
