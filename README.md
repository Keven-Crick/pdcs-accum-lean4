# Schedule-Free Fixed-Point Accumulation and Exact 47-Bit Binary16 Carry Semantics in Pure Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25442492.svg)](https://doi.org/10.5281/zenodo.25442492)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20(Init%20only)-1B3B6F.svg)](lean-toolchain)

**Author:** Keven Crick (`kevencrick@icloud.com`, ORCID: [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205))  
**Version:** `1.0.0` (December 20, 2026) · **Zenodo DOI:** [`10.5281/zenodo.25442492`](https://doi.org/10.5281/zenodo.25442492) (Concept DOI: [`10.5281/zenodo.25442491`](https://doi.org/10.5281/zenodo.25442491))  
**Paper:** [`paper/main.pdf`](paper/main.pdf)  
**Scope & Priority:** Pure-`Init` `Lean 4.37.0` (`59 / 59` standard-axiom public theorems, zero `Mathlib`, zero `sorry`, zero `native_decide`, dual-ISA `x86_64` + `aarch64` `leanchecker --fresh` verified, byte-identical cross-ISA `pp.all` freeze `90625155…`). Covers integer semantics, abstract streaming, and finite IEEE `binary16` inputs **only** — **nothing is claimed about `BF16` or `FP32` inputs, `FP32` hardware arithmetic, or any upstream GPU/CPU kernel**. **Priority is unassessed** (dated December 20, 2026 comparison).

---

## Verified Modules

- **`PDCSAccum.lean` (`39` theorems, freeze `e87723b0…`):** Wrapped fixed-point exactness under $n M < 2^{w-1}$ (`no_overflow`, `wrapped_schedule_exact`, `wrapped_schedules_agree`), schedule-free 64-row once-rounded state (`o64state_short`, `o64state_long`, `o64state_schedule_free`), snapshot/restart/fork sufficiency (`restart_sufficient`, `fork_from_snapshot`, `early_fork`), and exact selector-distance equivalence (`sel3_dist_eq_score`, `nearer_iff`).
- **`PDCSF16.lean` (`20` theorems, combined freeze `90625155…`):** Exact $2^{-24}$ grid bound for every finite IEEE `binary16` value (`units_bound`), $\pm 2^{46}$ sum bound for $\le 64$ values (`sum64_bound`), exact 47-bit wrapped carry (`wrap47_exact`, `carry_fits47`), schedule-free single round-half-even directly to `binary16` (`finish_schedule_free`, `rneDiv_err`, `rshiftRNE_err`), and closed double-rounding witness at `0x3c01` (`finish_double_rounding_witness`).

## Credits

Related deterministic inference and exact summation literature: Vosti (`arXiv:2609.38981v1`), SamePath (`arXiv:2612.11575v1`), PRO-KV (`arXiv:2612.19709v1`), Yuan et al. (`arXiv:2506.09501v2`), Neal (`arXiv:1505.05571v1`), and Unimatch.

## Reproducing Locally

```bash
sha256sum --strict -c SHA256SUMS
python3 repro/verify_all.py
lake build PDCSAccum PDCSF16 Audit
leanchecker --fresh PDCSAccum && leanchecker --fresh PDCSF16
```
