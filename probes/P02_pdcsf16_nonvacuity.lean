import PDCSF16
open PDCSAccum PDCSF16

-- a concrete normal half decodes to its exact unit count (0x3c01 = 1 + 2^-10 -> 1025 * 2^14 units)
example : units 0x3c01 = some 16793600 := by decide
-- the single-rounding finish maps 64 copies back to the same half
example : finish (64 * 16793600) = 0x3c01 := by decide
-- the 47-bit word really wraps at 2^46 (the bound is not vacuous)
example : wrap 47 (2 ^ 46) = -(2 ^ 46) := by decide
-- the hypotheses of carry_fits47 are satisfiable on a concrete short prefix
example : o64state [1, 2] = .acc 2 3 ∧ wrap 47 (lsum [1, 2]) = lsum [1, 2] :=
  carry_fits47 [1, 2] (by decide) (by decide)
