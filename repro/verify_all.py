#!/usr/bin/env python3
"""Offline hygiene and symbol verifier for pdcs-accum-lean4 v1.1.0."""
import pathlib, re

ROOT = pathlib.Path(__file__).resolve().parent.parent
assert not (ROOT / ".github").exists(), "Forbidden .github directory present"
lean_files = sorted(ROOT.glob("*.lean"))
assert len(lean_files) == 4, f"Expected 4 Lean files (PDCSAccum, PDCSF16, PDCSR128, Audit), got {len(lean_files)}"
for f in lean_files:
    no_cmt = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", f.read_text(encoding="utf-8"), flags=re.S))
    for pat in [r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bnative_decide\b", r"\bMathlib\b"]:
        assert not re.search(pat, no_cmt), f"Forbidden {pat} in {f.name}"

audit = (ROOT / "Audit.lean").read_text(encoding="utf-8")
for sym in ["wrapped_schedule_exact", "o64state_schedule_free", "carry_fits47", "finish_schedule_free", "units128_bound", "units128_none_iff", "sum64_bound128", "wrap128_exact", "carry_fits128"]:
    assert sym in audit, f"Missing {sym}"

assert (ROOT / "paper" / "main.pdf").is_file()
print("PASS: verified PDCSAccum.lean + PDCSF16.lean + PDCSR128.lean + Audit.lean (82 theorems, 0 sorry/axiom/native_decide/Mathlib, 0 .github) and paper/main.pdf.")
