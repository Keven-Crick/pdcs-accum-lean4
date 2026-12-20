/-
PDCSF16 — Pure-Init Lean 4.37.0 binary16 exact-carry companion module of PDCSAccum (Copyright (c) 2026 Keven Crick, Apache-2.0).
INPUT CONTRACT: finite IEEE binary16 bit patterns ONLY. Nothing here applies to BF16 or FP32 inputs (their exact grids
need resolution 2^-133 / 2^-149 and far more than 47 bits); those contracts are kept separate.
Design credit: the integer-grid sum, the 47-bit carry bound and the single ties-to-even rounding follow Keven Crick's
oracle inputs/exact-grid-and-fp16-oracle-20261220/fp16_mean64.py (sha256 730a4a4f...), restated and proved here.

Every finite binary16 is an exact integer multiple of 2^-24 ("units"). Stated and proved:
  * `units_bound`: |units| <= 65504 * 2^24 = MAXU for every finite pattern; e = 31 (inf/NaN) is rejected (`none`);
  * `sum64_bound`, `wrap47_exact`, `carry_fits47`: any <= 64-row sum (any schedule, any tree) satisfies |s| < 2^46,
    so a 47-bit two's-complement carry word is exact;
  * `rshiftRNE_err`: the single round-half-to-even shift is within half an output step;
  * `finish_*`: concrete checks, including the double-rounding witness (exact mean -> 0x3c01).
-/
import PDCSAccum

namespace PDCSF16

open PDCSAccum

/-- 65504 * 2^24: the largest finite binary16 magnitude in units of 2^-24. -/
def MAXU : Nat := 1098974756864

theorem maxu_eq : MAXU = 65504 * 2 ^ 24 := by decide

/-- Magnitude in units of 2^-24 from exponent field e and fraction f. -/
def mag (e f : Nat) : Nat := if e = 0 then f else (1024 + f) * 2 ^ (e - 1)

/-- Signed units of a binary16 bit pattern b (< 65536); `none` for exponent field 31 (needs an explicit fallback). -/
def units (b : Nat) : Option Int :=
  if (b / 1024) % 32 = 31 then none
  else some (if (b / 32768) % 2 = 1 then -((mag ((b / 1024) % 32) (b % 1024) : Nat) : Int)
             else ((mag ((b / 1024) % 32) (b % 1024) : Nat) : Int))

theorem mag_le (e f : Nat) (he : e ≤ 30) (hf : f < 1024) : mag e f ≤ MAXU := by
  unfold mag
  split
  · unfold MAXU; omega
  · have h1 : 2 ^ (e - 1) ≤ 2 ^ 29 := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 1024 + f ≤ 2047 := by omega
    have h3 : (1024 + f) * 2 ^ (e - 1) ≤ 2047 * 2 ^ 29 := Nat.mul_le_mul h2 h1
    have h4 : (2047 : Nat) * 2 ^ 29 = MAXU := by decide
    omega

theorem units_bound (b : Nat) (u : Int) (h : units b = some u) : -(MAXU : Int) ≤ u ∧ u ≤ (MAXU : Int) := by
  unfold units at h
  split at h
  · cases h
  · have hm := mag_le ((b / 1024) % 32) (b % 1024) (by omega) (Nat.mod_lt _ (by decide))
    have hu := Option.some.inj h
    rw [← hu]
    split <;> omega

theorem units_inf : units 0x7c00 = none := by decide
theorem units_one : units 0x3c00 = some 16777216 := by decide
theorem units_max : units 0x7bff = some 1098974756864 := by decide
theorem units_min_sub : units 0x8001 = some (-1) := by decide

theorem pow46 : (2 : Int) ^ 46 = 70368744177664 := by decide

/-- Any sum of at most 64 FP16 unit values is strictly inside (-2^46, 2^46). -/
theorem sum64_bound (l : List Int) (hl : l.length ≤ 64) (h : ∀ x ∈ l, -(MAXU : Int) ≤ x ∧ x ≤ (MAXU : Int)) :
    -((2 : Int) ^ 46) < lsum l ∧ lsum l < (2 : Int) ^ 46 := by
  have hb := lsum_bound (MAXU : Int) l h
  rw [pow46]
  unfold MAXU at hb
  constructor <;> omega

/-- Any schedule (any reduction tree) of at most 64 FP16 rows, accumulated in wrapping 47-bit words, is exact. -/
theorem wrap47_exact (t : RTree) (hl : t.leaves.length ≤ 64)
    (h : ∀ x ∈ t.leaves, -(MAXU : Int) ≤ x ∧ x ≤ (MAXU : Int)) : t.evalW 47 = t.eval := by
  have hs := sum64_bound t.leaves hl h
  rw [← RTree.eval_eq_lsum, pow46] at hs
  have e : (2 : Int) ^ (47 - 1) = 70368744177664 := by decide
  exact wrapped_schedule_exact 47 (by decide) t (by rw [e]; omega) (by rw [e]; omega)

/-- Checkpoint carry for a cut below 64 under the FP16 contract: the once64 state is (count, exact unit sum) and the
sum round-trips through a 47-bit two's-complement word (`wrap 47` = decode of the serialized word). -/
theorem carry_fits47 (l : List Int) (hl : l.length < 64)
    (h : ∀ x ∈ l, -(MAXU : Int) ≤ x ∧ x ≤ (MAXU : Int)) :
    o64state l = .acc l.length (lsum l) ∧ wrap 47 (lsum l) = lsum l := by
  have hs := sum64_bound l (by omega) h
  rw [pow46] at hs
  have e : (2 : Int) ^ (47 - 1) = 70368744177664 := by decide
  exact ⟨o64state_short l hl, wrap_of_range 47 (by decide) _ (by rw [e]; omega) (by rw [e]; omega)⟩

/-! ## Single round-half-to-even shift and the FP16 finish -/

def rneDiv (q r d : Nat) : Nat := if 2 * r > d ∨ (2 * r = d ∧ q % 2 = 1) then q + 1 else q

theorem rneDiv_err (q r d : Nat) (h2 : r < d) :
    2 * (rneDiv q r d * d) ≤ 2 * (d * q + r) + d ∧ 2 * (d * q + r) ≤ 2 * (rneDiv q r d * d) + d := by
  unfold rneDiv
  split
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q d]; omega
  · rw [Nat.mul_comm q d]; omega

/-- n / 2^s rounded half to even. -/
def rshiftRNE (n s : Nat) : Nat := rneDiv (n / 2 ^ s) (n % 2 ^ s) (2 ^ s)

theorem rshiftRNE_err (n s : Nat) :
    2 * (rshiftRNE n s * 2 ^ s) ≤ 2 * n + 2 ^ s ∧ 2 * n ≤ 2 * (rshiftRNE n s * 2 ^ s) + 2 ^ s := by
  have := rneDiv_err (n / 2 ^ s) (n % 2 ^ s) (2 ^ s) (Nat.mod_lt n (Nat.two_pow_pos s))
  rw [Nat.div_add_mod] at this
  exact this

def bitlenAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else 1 + bitlenAux fuel (n / 2)

def bitlen (n : Nat) : Nat := bitlenAux 64 n

/-- Exact 64-row mean (total in units of 2^-24, mean in units of 2^-30) rounded once to a binary16 bit pattern
(the oracle's `finish`; exact cancellation gives +0, a negative mean rounding to zero gives -0). -/
def finish (total : Int) : Nat :=
  if total < 0 then
    (max 6 (bitlen total.natAbs - 11) - 6) * 1024 + rshiftRNE total.natAbs (max 6 (bitlen total.natAbs - 11)) + 32768
  else
    (max 6 (bitlen total.natAbs - 11) - 6) * 1024 + rshiftRNE total.natAbs (max 6 (bitlen total.natAbs - 11))

theorem finish_one : finish 1073741824 = 0x3c00 := by decide
/-- Double-rounding witness: 64 + 2^-5 + 2^-24 over 64 rows. The exact mean rounds once to 0x3c01. -/
theorem finish_double_rounding_witness : finish (1073741824 + 524288 + 1) = 0x3c01 := by decide
/-- The exact tie 1 + 2^-11 goes to the even neighbour 0x3c00. -/
theorem finish_tie_even : finish (1073741824 + 524288) = 0x3c00 := by decide
theorem finish_zero : finish 0 = 0 := by decide
theorem finish_neg_to_zero : finish (-1) = 0x8000 := by decide
theorem finish_max : finish (64 * 1098974756864) = 0x7bff := by decide

/-- The FP16 mean is a function of the multiset of rows: any schedule gives the same bits. -/
theorem finish_schedule_free (t u : RTree) (h : List.Perm t.leaves u.leaves) : finish t.eval = finish u.eval := by
  rw [schedule_independent t u h]

end PDCSF16
