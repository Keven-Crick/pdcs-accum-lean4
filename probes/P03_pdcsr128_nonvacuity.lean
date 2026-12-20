import PDCSR128
open PDCSAccum PDCSR128

-- 1.0f decodes to exactly 2^105 units of 2^-105
example : units128 0x3F800000 = some 40564819207303340847894502572032 := by decide
-- the single-rounding finish maps 64 copies of 1.0 back to 0x3c00
example : finish128 (64 * 40564819207303340847894502572032) = 0x3c00 := by decide
-- the 128-bit word really wraps at 2^127 (the bound is not vacuous)
example : wrap 128 (2 ^ 127) = -(2 ^ 127) := by decide
-- the declared range has a real hole: 2^-83 (exponent field 44) is a violation
example : units128 0x16000000 = none := by decide
-- the hypotheses of carry_fits128 are satisfiable on a concrete short prefix
example : o64state [1, 2] = .acc 2 3 ∧ wrap 128 (lsum [1, 2]) = lsum [1, 2] :=
  carry_fits128 [1, 2] (by decide) (by decide)
