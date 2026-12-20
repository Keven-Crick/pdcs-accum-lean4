# Portable Deterministic Accumulation State: Schedule-Free Restart Carries for Binary16 and Range-Bounded Binary32 in Pure Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25449386.svg)](https://doi.org/10.5281/zenodo.25449386)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20(Init%20only)-1B3B6F.svg)](lean-toolchain)

**Author:** Keven Crick (`kevencrick@icloud.com`, ORCID: [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205))  
**Version:** `1.2.0` (December 20, 2026) · **Zenodo DOI:** [`10.5281/zenodo.25449386`](https://doi.org/10.5281/zenodo.25449386) (Concept DOI: [`10.5281/zenodo.25442491`](https://doi.org/10.5281/zenodo.25442491))  
**Paper:** [`paper/main.pdf`](paper/main.pdf) (10 pages: problem setting, dated prior-art comparison, full theorem statements and proof architecture, two-ISA empirical study, limitations, reproduction)  
**License:** Apache-2.0

## What this is

A streaming computation that keeps a running reduction (here, the per-channel mean of the leading 64 key vectors of an attention head, used as a centering offset before 4-bit quantization) can be paused, resumed, forked or migrated only if its saved state is a well-defined function of the input rows. FP32 running sums are not: their bytes depend on chunking, threads and reduction tree. This package makes the carry an exact integer on a fixed grid and proves, in pure-`Init` Lean 4.37.0, that it is schedule-free, fits a fixed-width word, and is sufficient for bit-identical restart at every cut, including cuts inside the 64-row window.

## Verified modules (82 / 82 public theorems, standard axioms only)

No Mathlib, no `sorry`, no `native_decide`, no `axiom` declarations. Built and replayed with `leanchecker --fresh` on x86_64 and aarch64; the `pp.all` digest of the 25 headline declarations is byte-identical across ISAs: `dc7dc1e759c64c395c5a90c6d30fdb1095ce655bcd27b46d3046bb05217c14f4`.

| Module | Theorems | Classical axioms | `propext` only | None | Content |
|---|---:|---:|---:|---:|---|
| `PDCSAccum.lean` | 39 | 25 | 7 | 7 | Wrapped fixed-point accumulation is exact under every tree when `n*M < 2^(w-1)`; window-64 state in closed form and schedule-free; snapshot/restart/fork sufficiency; exact distance/score selector equivalence |
| `PDCSF16.lean` | 20 | 8 | 0 | 12 | Every finite binary16 is an integer multiple of `2^-24`; any sum of at most 64 fits a 47-bit carry; single round-half-even of the mean to binary16; double-rounding witness at `0x3c01` |
| `PDCSR128.lean` | 23 | 6 | 0 | 17 | Binary32 with `x = ±0` or `2^-82 <= |x| < 2^16` is an integer multiple of `2^-105` below `2^121`; exact violation characterization; any sum of at most 64 fits a 128-bit carry (1,028 B per 64-dim head); single RNE to binary16 with witnesses |

Non-vacuity probes (`probes/P01..P03`) show that the wrap models really wrap (`wrap 47 (2^46) = -2^46`, `wrap 128 (2^127) = -2^127`), that the theorem hypotheses are satisfiable, and that the declared binary32 range has real violations.

Version 1.2.0 changes no theorem statement or proof relative to 1.1.0. It adds the full paper, the probe files, a code-digest check (`repro/verify_all.py`) tying the released sources to the verified ones (the Lean files differ from them only inside comments), and clearer module-header wording.

## Empirical results reported in the paper (not machine-checked)

- **Synthetic, x86_64 and aarch64:** 437/437 output files and 19/19 input sets byte-identical across ISAs over 38 configurations; FP32 sequential accumulation differs from the exactly rounded mean by one binary16 ULP in 128/128 channels on 12/12 near-tie rows (pre-registered prediction); an unpinned FP32 chunk-tree carry changes its bytes at 60 of 63 sub-window cuts while outputs stay identical. One negative-control gate was revised after observing results; this is disclosed.
- **Real keys (SmolLM2-135M, all 90 KV heads per ISA, rule sealed before data):** 9/180 heads order-sensitive (Clopper-Pearson 95%: [2.31%, 9.28%] per head; [87.8%, 99.98%] for a 90-head snapshot); the 128-bit carry equals a generic exact superaccumulator byte for byte on 42/42 head-ISA pairs with 0 range violations.
- **Throughput:** x86_64-only, non-authoritative shared-host smoke; the placement decision (exact carry in the write path or only at snapshot time) is open.

## Scope

Integer semantics and abstract streaming (`PDCSAccum`), finite binary16 inputs (`PDCSF16`), and binary32 inputs inside the declared range (`PDCSR128`) only. **Nothing is claimed about out-of-range binary32 inputs, BF16, FP32 hardware arithmetic, or any upstream GPU/CPU kernel.** No theorem states that `finish`/`finish128` equal IEEE roundTiesToEven for every input; see the paper's limitations section. **Priority is unassessed** (dated comparison, December 20, 2026).

## Contribution category

- **Formalization:** pure-`Init` Lean 4 statements and proofs of schedule freedom, carry width, single rounding and restart sufficiency.
- **Independent Verification:** two-ISA measurements of byte identity, double rounding and carry hazard on synthetic and real keys.
- **Original Discovery / Rediscovery + Extension:** none claimed; exact fixed-point accumulation and single rounding are established techniques.
- **Compounding leverage:** the carry contract and proofs can be reused by any windowed streaming statistic that must survive chunking, threading, branching and restarts.

## Credits and related work

Unimatch (arXiv:2611.37869v1), SamePath (arXiv:2612.11575v1), Vosti (arXiv:2609.38981v1), FrontierReplay (arXiv:2611.26020v1), PRO-KV (arXiv:2612.19709v1), Yuan et al. (arXiv:2506.09501v2), Neal (arXiv:1505.05571v1), Kulisch (doi:10.1515/9783110203196), Demmel and Nguyen (doi:10.1109/TC.2014.2345391). The binary16 grid construction follows Keven Crick's reference oracle `fp16_mean64.py`.

## Reproducing

```bash
sha256sum --strict -c SHA256SUMS
python3 repro/verify_all.py
lake build PDCSAccum PDCSF16 PDCSR128
lake env lean Audit.lean
for p in probes/*.lean; do lake env lean "$p"; done
for m in PDCSAccum PDCSF16 PDCSR128; do lake env leanchecker --fresh "$m"; done
```

## Citation

See [`CITATION.cff`](CITATION.cff).
