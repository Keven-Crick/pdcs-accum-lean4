import PDCSAccum
open PDCSAccum

-- 8-bit wrap really wraps (the overflow model is not vacuous)
example : wrap 8 200 = -56 := by decide
-- partial sum 200 overflows 8 bits, the exact total 50 is in range: the wrapped schedule still returns it
example : (RTree.node (RTree.node (.leaf 100) (.leaf 100)) (.leaf (-150))).evalW 8 = 50 := by decide
-- the hypotheses of wrapped_schedule_exact are satisfiable
example : (RTree.node (.leaf 100) (.leaf (-150))).evalW 8 = (RTree.node (.leaf 100) (.leaf (-150))).eval :=
  wrapped_schedule_exact 8 (by decide) _ (by decide) (by decide)
-- lowest-index tie rule and the closed-form once64 short state on a concrete prefix
example : sel3 5 3 3 = 1 := by decide
example : o64state [1, 2, 3] = .acc 3 6 := by decide
example : div64 (-33) = -1 := by decide
