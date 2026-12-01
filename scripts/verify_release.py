"""Read-only verification of the supplied rational inputs, using Python's standard library."""

import argparse
import hashlib
import json
from fractions import Fraction as F
from pathlib import Path
import re
import subprocess
import sys

from make_macro_candidate import read_candidate


ROOT = Path(__file__).resolve().parent.parent
MATHLIB = "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"


def verify_manifest():
    seen = set()
    for line in (ROOT / "MANIFEST.sha256").read_text(encoding="utf-8").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        assert match, f"invalid manifest row: {line}"
        digest, name = match.groups()
        rel = Path(name)
        assert not rel.is_absolute() and ".." not in rel.parts
        assert name not in seen
        seen.add(name)
        path = (ROOT / rel).resolve()
        assert path.is_relative_to(ROOT) and path.is_file(), name
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, name
    assert seen, "empty manifest"
    print(f"Manifest: {len(seen)} file hashes verified.", flush=True)


def run_script(name):
    print(f"\nChecking scripts/{name}", flush=True)
    subprocess.run([sys.executable, "-B", str(ROOT / "scripts" / name)], cwd=ROOT, check=True)


def main():
    if not __debug__:
        raise RuntimeError("Run the exact verification without Python optimization (-O).")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-manifest", action="store_true", help="only for preparing a new manifest")
    args = parser.parse_args()
    assert (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip() == "leanprover/lean4:v4.37.0-rc1"
    lock = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    assert next(p for p in lock["packages"] if p["name"] == "mathlib")["rev"] == MATHLIB
    if not args.skip_manifest:
        verify_manifest()
    for name in ("audit_s7_data.py", "baseline_normalization.py", "exact_macro.py",
                 "exact_c4_family.py", "verify_s7_tangent_certificate.py"):
        run_script(name)
    fixture = json.loads((ROOT / "data" / "two-square-small.json").read_text(encoding="utf-8"))
    example = read_candidate(fixture)
    assert (example["order"], example["degree"], example["ratio"]) == (14400, 9839, F(9839, 14399))
    s7 = json.loads((ROOT / "data" / "baseline_S7_rational.json").read_text(encoding="utf-8"))
    example = read_candidate(s7)
    assert example["ratio"] == F(s7["actual_connectivity"])
    try:
        read_candidate(s7, F(693, 1000))
    except ValueError as error:
        assert "does not strictly exceed this target" in str(error)
    else:
        raise AssertionError("the below-bound S7 baseline must not pass the 0.693 target")
    print("Candidate generator: exact fixture, pinned S7 replay, and expected target rejection PASS.")
    print("All standard-library release checks PASS. Lean verification is a separate lake build.")


if __name__ == "__main__":
    main()
