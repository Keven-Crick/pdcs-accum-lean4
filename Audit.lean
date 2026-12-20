/-
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/
import PDCSAccum
import PDCSF16

#print axioms PDCSAccum.lsum_nil
#print axioms PDCSAccum.lsum_cons
#print axioms PDCSAccum.lsum_append
#print axioms PDCSAccum.lsum_perm
#print axioms PDCSAccum.RTree.eval_eq_lsum
#print axioms PDCSAccum.schedule_independent
#print axioms PDCSAccum.RTree.evalW_eq_wrap
#print axioms PDCSAccum.wrap_of_range
#print axioms PDCSAccum.wrapped_schedule_exact
#print axioms PDCSAccum.wrapped_schedules_agree
#print axioms PDCSAccum.lsum_bound
#print axioms PDCSAccum.no_overflow
#print axioms PDCSAccum.once64_int32_headroom
#print axioms PDCSAccum.once64_int64_headroom
#print axioms PDCSAccum.score_int64_headroom
#print axioms PDCSAccum.sq_le_of_abs_le
#print axioms PDCSAccum.div64_err
#print axioms PDCSAccum.div64_range
#print axioms PDCSAccum.div64_mono
#print axioms PDCSAccum.sumTo_add
#print axioms PDCSAccum.sumTo_sub
#print axioms PDCSAccum.dist_eq
#print axioms PDCSAccum.nearer_iff
#print axioms PDCSAccum.sel3_shift
#print axioms PDCSAccum.sel3_dist_eq_score
#print axioms PDCSAccum.sel3_lt3
#print axioms PDCSAccum.Machine.run_append
#print axioms PDCSAccum.Machine.run_length
#print axioms PDCSAccum.prefix_stable
#print axioms PDCSAccum.branch_independent
#print axioms PDCSAccum.restart_sufficient
#print axioms PDCSAccum.fork_from_snapshot
#print axioms PDCSAccum.run_fst_foldl
#print axioms PDCSAccum.acc_closed
#print axioms PDCSAccum.frozen_absorbs
#print axioms PDCSAccum.o64state_short
#print axioms PDCSAccum.o64state_long
#print axioms PDCSAccum.o64state_schedule_free
#print axioms PDCSAccum.early_fork
#print axioms PDCSF16.maxu_eq
#print axioms PDCSF16.mag_le
#print axioms PDCSF16.units_bound
#print axioms PDCSF16.units_inf
#print axioms PDCSF16.units_one
#print axioms PDCSF16.units_max
#print axioms PDCSF16.units_min_sub
#print axioms PDCSF16.pow46
#print axioms PDCSF16.sum64_bound
#print axioms PDCSF16.wrap47_exact
#print axioms PDCSF16.carry_fits47
#print axioms PDCSF16.rneDiv_err
#print axioms PDCSF16.rshiftRNE_err
#print axioms PDCSF16.finish_one
#print axioms PDCSF16.finish_double_rounding_witness
#print axioms PDCSF16.finish_tie_even
#print axioms PDCSF16.finish_zero
#print axioms PDCSF16.finish_neg_to_zero
#print axioms PDCSF16.finish_max
#print axioms PDCSF16.finish_schedule_free
