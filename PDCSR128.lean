/-
PDCSR128 — Pure-Init Lean 4.37.0 range-bounded exact binary32 (128-bit) carry companion module of PDCSAccum and PDCSF16.
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

import PDCSAccum
import PDCSF16

namespace PDCSR128

open PDCSAccum PDCSF16

/-- 2^97, the largest unit shift of an in-range binary32 (e = 142). -/
def B97 : Nat := 158456325028528675187087900672

/-- (2^24 - 1) * 2^97: the largest in-range magnitude in units of 2^-105 (just below 2^16). -/
def MAXT : Nat := 2658455833113506717278938933472788480

theorem b97_eq : B97 = 2 ^ 97 := by decide
theorem maxt_eq : MAXT = (2 ^ 24 - 1) * 2 ^ 97 := by decide
theorem maxt_lt : MAXT < 2 ^ 121 := by decide

/-- Exponent field and fraction of a binary32 bit pattern b (< 2^32). -/
def efield (b : Nat) : Nat := (b / 8388608) % 256
def frac (b : Nat) : Nat := b % 8388608

/-- Magnitude in units of 2^-105 of a normal binary32 with exponent field e in [45, 142]. -/
def mag (e f : Nat) : Nat := (8388608 + f) * 2 ^ (e - 45)

/-- Signed units of an in-range pattern; `none` = R128 violation (out of the declared range, or inf/NaN). -/
def units128 (b : Nat) : Option Int :=
  if b % 2147483648 = 0 then some 0
  else if 45 ≤ efield b ∧ efield b < 143 then
    some (if (b / 2147483648) % 2 = 1 then -((mag (efield b) (frac b) : Nat) : Int) else ((mag (efield b) (frac b) : Nat) : Int))
  else none

theorem mag_le (e f : Nat) (he : e < 143) (hf : f < 8388608) : mag e f ≤ MAXT := by
  unfold mag
  have h1 : 2 ^ (e - 45) ≤ 2 ^ 97 := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 8388608 + f ≤ 16777215 := by omega
  have h3 : (8388608 + f) * 2 ^ (e - 45) ≤ 16777215 * 2 ^ 97 := Nat.mul_le_mul h2 h1
  have h4 : (16777215 : Nat) * 2 ^ 97 = MAXT := by decide
  omega

theorem units128_bound (b : Nat) (u : Int) (h : units128 b = some u) :
    -(MAXT : Int) ≤ u ∧ u ≤ (MAXT : Int) := by
  unfold units128 at h
  split at h
  · have hu := Option.some.inj h
    rw [← hu]
    have : (0 : Int) ≤ (MAXT : Int) := by unfold MAXT; omega
    omega
  · split at h
    · rename_i hr
      have hm := mag_le (efield b) (frac b) hr.2 (Nat.mod_lt _ (by decide))
      have hu := Option.some.inj h
      rw [← hu]
      split <;> omega
    · cases h

theorem units128_none_iff (b : Nat) :
    units128 b = none ↔ (b % 2147483648 ≠ 0 ∧ ¬ (45 ≤ efield b ∧ efield b < 143)) := by
  unfold units128
  constructor
  · intro h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i h1 h2
        exact ⟨h1, h2⟩
  · intro ⟨h1, h2⟩
    rw [ite_eq_right h1, ite_eq_right h2]

theorem pow127 : (2 : Int) ^ 127 = 170141183460469231731687303715884105728 := by decide

/-- Any sum of at most 64 in-range binary32 unit values is strictly inside (-2^127, 2^127). -/
theorem sum64_bound128 (l : List Int) (hl : l.length ≤ 64) (h : ∀ x ∈ l, -(MAXT : Int) ≤ x ∧ x ≤ (MAXT : Int)) :
    -((2 : Int) ^ 127) < lsum l ∧ lsum l < (2 : Int) ^ 127 := by
  have hb := lsum_bound (MAXT : Int) l h
  rw [pow127]
  unfold MAXT at hb
  constructor <;> omega

/-- Any schedule (any reduction tree) of at most 64 in-range rows, accumulated in wrapping 128-bit words, is exact. -/
theorem wrap128_exact (t : RTree) (hl : t.leaves.length ≤ 64)
    (h : ∀ x ∈ t.leaves, -(MAXT : Int) ≤ x ∧ x ≤ (MAXT : Int)) : t.evalW 128 = t.eval := by
  have hs := sum64_bound128 t.leaves hl h
  rw [← RTree.eval_eq_lsum, pow127] at hs
  have e : (2 : Int) ^ (128 - 1) = 170141183460469231731687303715884105728 := by decide
  exact wrapped_schedule_exact 128 (by decide) t (by rw [e]; omega) (by rw [e]; omega)

/-- Checkpoint carry for a cut below 64 under R128: the once64 state is (count, exact unit sum) and the sum round-trips
through a 128-bit two's-complement word (`wrap 128` = decode of the serialized word). -/
theorem carry_fits128 (l : List Int) (hl : l.length < 64)
    (h : ∀ x ∈ l, -(MAXT : Int) ≤ x ∧ x ≤ (MAXT : Int)) :
    o64state l = .acc l.length (lsum l) ∧ wrap 128 (lsum l) = lsum l := by
  have hs := sum64_bound128 l (by omega) h
  rw [pow127] at hs
  have e : (2 : Int) ^ (128 - 1) = 170141183460469231731687303715884105728 := by decide
  exact ⟨o64state_short l hl, wrap_of_range 128 (by decide) _ (by rw [e]; omega) (by rw [e]; omega)⟩

/-! ## Single round-half-even of the 64-row mean to binary16 (mean units 2^-111; f16 subnormal spacing 2^87 units).
Valid when the result is finite (|mean| <= 65504); an overflowing center is a violation in the kit (fail closed). -/

/-- Bit length for sums below 2^128, in four stages of at most 32 halvings each (bounded recursion depth for kernel
`decide`; PDCSF16.bitlen alone uses fuel 64; its witnesses recursed at most 47 levels). -/
def bitlen128 (n : Nat) : Nat :=
  if n < 4294967296 then bitlenAux 32 n
  else if n < 18446744073709551616 then 32 + bitlenAux 32 (n / 4294967296)
  else if n < 79228162514264337593543950336 then 64 + bitlenAux 32 (n / 18446744073709551616)
  else 96 + bitlenAux 32 (n / 79228162514264337593543950336)

def finish128 (total : Int) : Nat :=
  if total < 0 then
    (max 87 (bitlen128 total.natAbs - 11) - 87) * 1024 + rshiftRNE total.natAbs (max 87 (bitlen128 total.natAbs - 11)) + 32768
  else
    (max 87 (bitlen128 total.natAbs - 11) - 87) * 1024 + rshiftRNE total.natAbs (max 87 (bitlen128 total.natAbs - 11))

/-- The 64 copies of 1.0 average to 1.0 = 0x3c00. -/
theorem finish128_one : finish128 (64 * 40564819207303340847894502572032) = 0x3c00 := by decide
/-- Double-rounding witness on the FP32 grid: rows {64, 2^-5, 2^-24, 0 x 61}; exact mean rounds once to 0x3c01. -/
theorem finish128_double_rounding_witness :
    finish128 (2596148429267413814265248164610048 + 1267650600228229401496703205376 + 2417851639229258349412352) = 0x3c01 := by
  decide
/-- The exact tie 1 + 2^-11 goes to the even neighbour 0x3c00. -/
theorem finish128_tie_even : finish128 (2596148429267413814265248164610048 + 1267650600228229401496703205376) = 0x3c00 := by
  decide
theorem finish128_zero : finish128 0 = 0 := by decide

/-! ## Concrete range witnesses -/
theorem units128_one : units128 0x3F800000 = some 40564819207303340847894502572032 := by decide
theorem units128_neg_zero : units128 0x80000000 = some 0 := by decide
theorem units128_min_in_range : units128 0x16800000 = some 8388608 := by decide
theorem units128_max_in_range : units128 0x477FFFFF = some 2658455833113506717278938933472788480 := by decide
theorem units128_two_pow_16_violates : units128 0x47800000 = none := by decide
theorem units128_subnormal_violates : units128 0x00000001 = none := by decide
theorem units128_below_range_violates : units128 0x16000000 = none := by decide
theorem units128_inf_violates : units128 0x7F800000 = none := by decide

/-- The R128 center is a function of the multiset of in-range rows: any schedule gives the same bits. -/
theorem finish128_schedule_free (t u : RTree) (h : List.Perm t.leaves u.leaves) : finish128 t.eval = finish128 u.eval := by
  rw [schedule_independent t u h]

end PDCSR128
