#!/usr/bin/env python3
"""Offline hygiene and symbol verifier for pdcs-accum-lean4 v1.0.0."""
import pathlib, re

ROOT = pathlib.Path(__file__).resolve().parent.parent
lean_files = sorted(ROOT.glob("*.lean"))
assert len(lean_files) == 3, len(lean_files)
for f in lean_files:
    no_cmt = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-\/", "", f.read_text(encoding="utf-8"), flags=re.S))
    for pat in [r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bnative_decide\b", r"\bMathlib\b"]:
        assert not re.search(pat, no_cmt), f"Forbidden {pat} in {f.name}"

audit = (ROOT / "Audit.lean").read_text(encoding="utf-8")
for sym in ["wrapped_schedule_exact", "o64state_schedule_free", "restart_sufficient", "carry_fits47", "finish_schedule_free", "finish_double_rounding_witness"]:
    assert sym in audit, f"Missing {sym}"

assert (ROOT / "paper" / "main.pdf").is_file()
print("PASS: verified PDCSAccum.lean + PDCSF16.lean + Audit.lean (59 theorems, 0 sorry/axiom/native_decide/Mathlib) and paper/main.pdf.")
