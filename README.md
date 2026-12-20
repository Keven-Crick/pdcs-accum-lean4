# Schedule-Free Fixed-Point Accumulation, Exact 47-Bit Binary16 Carry, and Range-Bounded 128-Bit Binary32 Carry in Pure Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25447102.svg)](https://doi.org/10.5281/zenodo.25447102)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20(Init%20only)-1B3B6F.svg)](lean-toolchain)

**Author:** Keven Crick (`kevencrick@icloud.com`, ORCID: [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205))  
**Version:** `1.1.0` (December 20, 2026) · **Zenodo DOI:** [`10.5281/zenodo.25447102`](https://doi.org/10.5281/zenodo.25447102) (Concept DOI: [`10.5281/zenodo.25442491`](https://doi.org/10.5281/zenodo.25442491))  
**Paper:** [`paper/main.pdf`](paper/main.pdf)  
**Scope & Priority:** Pure-`Init` `Lean 4.37.0` (`82 / 82` standard-axiom public theorems, zero `Mathlib`, zero `sorry`, zero `native_decide`, dual-ISA `x86_64` + `aarch64` `leanchecker --fresh` verified, byte-identical cross-ISA `pp.all` freeze `dc7dc1e7…`). Covers integer semantics, abstract streaming, finite IEEE `binary16` inputs, and range-bounded IEEE `binary32` inputs ($\pm 0$ or $2^{-82} \le |x| < 2^{16}$) **only** — **nothing is claimed about out-of-range `binary32` inputs, `BF16`, `FP32` hardware arithmetic, or any upstream GPU/CPU kernel**. **Priority is unassessed** (dated December 20, 2026 comparison).

---

## Verified Modules (`82 / 82` Public Theorems, `0` Nonstandard Axioms)

- **`PDCSAccum.lean` (`39` theorems, unchanged vs. `v1.0.0`):** Wrapped fixed-point exactness under $n M < 2^{w-1}$ (`no_overflow`, `wrapped_schedule_exact`, `wrapped_schedules_agree`), schedule-free 64-row once-rounded state (`o64state_schedule_free`), snapshot/restart/fork sufficiency (`restart_sufficient`, `fork_from_snapshot`, `early_fork`), and exact selector-distance equivalence (`sel3_dist_eq_score`, `nearer_iff`).
- **`PDCSF16.lean` (`20` theorems, unchanged vs. `v1.0.0`):** Exact $2^{-24}$ grid bound for every finite IEEE `binary16` value (`units_bound`), $\pm 2^{46}$ sum bound for $\le 64$ values (`sum64_bound`), exact 47-bit wrapped carry (`wrap47_exact`, `carry_fits47`), schedule-free single round-half-even directly to `binary16` (`finish_schedule_free`), and closed double-rounding witness at `0x3c01`.
- **`PDCSR128.lean` (`23` theorems, new in `v1.1.0`, combined freeze `dc7dc1e7…`):** Exact $2^{-105}$ grid decoding and violation characterization for IEEE `binary32` inside $\pm 0$ or $2^{-82} \le |x| < 2^{16}$ (`units128_bound`, `units128_none_iff`), $< 2^{121}$ per term and $< 2^{127}$ for any $\le 64$-term summation tree (`sum64_bound128`, `wrap128_exact`, `carry_fits128`), carry round-trip, and schedule-free single round-half-even to `binary16` with double-rounding witness.

## Credits

Related deterministic inference and exact summation literature: Vosti (`arXiv:2609.38981v1`), SamePath (`arXiv:2612.11575v1`), PRO-KV (`arXiv:2612.19709v1`), Yuan et al. (`arXiv:2506.09501v2`), Neal (`arXiv:1505.05571v1`), and Unimatch.

## Reproducing Locally

```bash
sha256sum --strict -c SHA256SUMS
python3 repro/verify_all.py
lake build PDCSAccum PDCSF16 PDCSR128 Audit
leanchecker --fresh PDCSAccum && leanchecker --fresh PDCSF16 && leanchecker --fresh PDCSR128
```
