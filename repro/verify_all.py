#!/usr/bin/env python3
"""Offline hygiene, audit-list and code-digest verifier for pdcs-accum-lean4 v1.2.0 (no Lean needed)."""
import hashlib, pathlib, re

ROOT = pathlib.Path(__file__).resolve().parent.parent

# SHA-256 of each module's code with all comments removed and whitespace collapsed, computed from the sources
# that passed the dual-ISA build, axiom, pp.all-freeze and leanchecker --fresh checks.
VERIFIED_CODE = {
    "PDCSAccum": "4dd1fdd770ac5cc4df3f394168998edecccb3d6b93ec8d013ebbe6776d0dc7f5",
    "PDCSF16": "c1128423c40f1feb2092cf37001b139b6741ce1542e9b9d13c026ad5884f1b70",
    "PDCSR128": "0a21b929513da9429d89eedbc4080ac27b0507d83bfaa379d76620065e0cf935",
}
EXPECTED_THEOREMS = {"PDCSAccum": 39, "PDCSF16": 20, "PDCSR128": 23}
PROBES = ["P01_pdcs_nonvacuity.lean", "P02_pdcsf16_nonvacuity.lean", "P03_pdcsr128_nonvacuity.lean"]


def code_only(src: str) -> str:
    out, i, depth = [], 0, 0
    while i < len(src):
        if src.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and src.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            i += 1; continue
        if src.startswith("--", i):
            j = src.find("\n", i); i = len(src) if j < 0 else j; continue
        out.append(src[i]); i += 1
    return " ".join("".join(out).split())


assert not (ROOT / ".github").exists(), "Forbidden .github directory present"
lean_files = sorted(ROOT.glob("*.lean")) + [ROOT / "probes" / p for p in PROBES]
assert len(lean_files) == 7, f"Expected 4 top-level Lean files plus 3 probes, got {len(lean_files)}"
for f in lean_files:
    assert f.is_file(), f"Missing {f.relative_to(ROOT)}"
    body = code_only(f.read_text(encoding="utf-8"))
    for pat in [r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bnative_decide\b", r"\bunsafe\b", r"\bMathlib\b"]:
        assert not re.search(pat, body), f"Forbidden {pat} in {f.relative_to(ROOT)}"

audit = (ROOT / "Audit.lean").read_text(encoding="utf-8")
audited = re.findall(r"^#print axioms (\S+)$", audit, flags=re.M)
assert len(audited) == len(set(audited)) == 82, f"Expected 82 distinct audited names, got {len(audited)}"
for mod, n in EXPECTED_THEOREMS.items():
    src = code_only((ROOT / f"{mod}.lean").read_text(encoding="utf-8"))
    names = re.findall(r"\btheorem\s+(\S+)", src)
    assert len(names) == n, f"{mod}: expected {n} theorems, found {len(names)}"
    missing = [x for x in names if f"{mod}.{x}" not in audited]
    assert not missing, f"{mod}: theorems missing from Audit.lean: {missing}"
    digest = hashlib.sha256(src.encode("utf-8")).hexdigest()
    assert digest == VERIFIED_CODE[mod], f"{mod}: code digest {digest} differs from the verified sources"

assert (ROOT / "paper" / "main.pdf").is_file(), "Missing paper/main.pdf"
print("PASS: 82/82 theorems audited (39 + 20 + 23); code digests match the verified sources; "
      "3 probes present; 0 sorry/admit/axiom/native_decide/unsafe/Mathlib; no .github; paper/main.pdf present.")
