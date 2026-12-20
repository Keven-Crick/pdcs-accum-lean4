/-
Portable Deterministic Computational State (PDCSAccum) — Pure-Init Lean 4.37.0 formalization (Copyright (c) 2026 Keven Crick, Apache-2.0).
Research_Lab desk draft, internal only. Pure Lean 4.37.0 `Init` (no Mathlib, no `sorry`/`axiom`/`native_decide`).

Model. A fixed-point accumulation contract for the causal key-centering path of the Silon shared-prefix packet
(centers.py `once64` / `nearest`, test_early_fork.py), with machine words modelled as `Int.bmod · (2^w)`
(two's-complement wrap; the C++ side must use unsigned arithmetic so that wrap is defined, not UB).

What is stated and proved here:
  §1  exact integer sums are independent of the reduction schedule (any permutation, any binary tree);
  §2  wrapped w-bit accumulation (any tree, intermediate overflow allowed) equals the exact sum whenever the
      exact sum is in range;
  §3  range bounds: n terms bounded by M sum to at most n*M; concrete INT32 / INT64 headroom instances;
  §4  the pinned rounding division `(s + 32) / 64` (round half up), its error and range bounds;
  §5  selector: integer squared distance vs the `2 x·c - |c|^2` score are exactly equivalent (no flips), and the
      3-way lowest-index-tie argmin is invariant under the common shift;
  §6  causal streaming machines: prefix stability, branch independence, restart-state sufficiency (abstract);
  §7  the once64 channel automaton: closed-form state for every cut (count + exact sum for cut < 64, frozen center
      for cut >= 64), hence the restart state is a pure function of the prefix rows, independent of chunking.
Scope: integer semantics only. Nothing here speaks about FP32, about upstream kernels producing equal keys, or about
the quantizer (Q4) bytes beyond "same center + same input ⇒ same bytes", which is a function-application fact.
-/

namespace PDCSAccum

/-! ## §1 Exact integer sums are schedule-independent -/

def lsum : List Int → Int
  | [] => 0
  | x :: xs => x + lsum xs

theorem lsum_nil : lsum [] = 0 := rfl

theorem lsum_cons (x : Int) (xs : List Int) : lsum (x :: xs) = x + lsum xs := rfl

theorem lsum_append (a b : List Int) : lsum (a ++ b) = lsum a + lsum b := by
  induction a with
  | nil => simp [lsum]
  | cons x xs ih => simp only [List.cons_append, lsum, ih]; omega

/-- Any permutation of the terms (any thread/lane assignment) gives the same exact sum. -/
theorem lsum_perm {a b : List Int} (h : List.Perm a b) : lsum a = lsum b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [lsum, ih]
  | swap x y l => simp only [lsum]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- A reduction schedule: any binary tree of additions (split-K, warp shuffles, chunked prefill, all-reduce). -/
inductive RTree where
  | leaf : Int → RTree
  | node : RTree → RTree → RTree

def RTree.leaves : RTree → List Int
  | .leaf x => [x]
  | .node l r => l.leaves ++ r.leaves

def RTree.eval : RTree → Int
  | .leaf x => x
  | .node l r => l.eval + r.eval

theorem RTree.eval_eq_lsum (t : RTree) : t.eval = lsum t.leaves := by
  induction t with
  | leaf x => simp [RTree.eval, RTree.leaves, lsum]
  | node l r ihl ihr => simp only [RTree.eval, RTree.leaves, lsum_append, ihl, ihr]

/-- Schedule independence: two reduction trees over the same multiset of terms agree exactly. -/
theorem schedule_independent (t u : RTree) (h : List.Perm t.leaves u.leaves) : t.eval = u.eval := by
  rw [RTree.eval_eq_lsum, RTree.eval_eq_lsum]; exact lsum_perm h

/-! ## §2 Wrapped w-bit two's-complement accumulation -/

/-- w-bit two's-complement wrap: the value an `int{w}_t` holds after reinterpretation of `uint{w}_t` arithmetic. -/
def wrap (w : Nat) (z : Int) : Int := Int.bmod z (2 ^ w)

/-- Tree evaluation where every addition wraps to w bits. -/
def RTree.evalW (w : Nat) : RTree → Int
  | .leaf x => wrap w x
  | .node l r => wrap w (l.evalW w + r.evalW w)

/-- Wrapped evaluation of any tree equals the wrap of the exact sum (wrapping is a ring map mod 2^w). -/
theorem RTree.evalW_eq_wrap (w : Nat) (t : RTree) : t.evalW w = wrap w t.eval := by
  induction t with
  | leaf x => rfl
  | node l r ihl ihr =>
    simp only [RTree.evalW, RTree.eval, ihl, ihr, wrap]
    rw [Int.bmod_add_bmod, Int.add_bmod_bmod]

/-- Wrap is the identity on the representable range [-2^(w-1), 2^(w-1)). -/
theorem wrap_of_range (w : Nat) (hw : 0 < w) (z : Int)
    (hlo : -((2 : Int) ^ (w - 1)) ≤ z) (hhi : z < (2 : Int) ^ (w - 1)) : wrap w z = z := by
  unfold wrap
  have hp : (2 : Nat) ^ w = 2 * 2 ^ (w - 1) := by
    cases w with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  have hc : (((2 : Nat) ^ (w - 1) : Nat) : Int) = (2 : Int) ^ (w - 1) := by simp
  apply Int.bmod_eq_of_le
  · rw [hp]; omega
  · rw [hp]; omega

/-- Main §2 theorem: if the exact total fits in w bits, every wrapped schedule returns it exactly,
even if partial sums overflowed. -/
theorem wrapped_schedule_exact (w : Nat) (hw : 0 < w) (t : RTree)
    (hlo : -((2 : Int) ^ (w - 1)) ≤ t.eval) (hhi : t.eval < (2 : Int) ^ (w - 1)) :
    t.evalW w = t.eval := by
  rw [RTree.evalW_eq_wrap, wrap_of_range w hw _ hlo hhi]

/-- Corollary: two schedules over the same terms agree bit-for-bit in w bits, with no range hypothesis at all. -/
theorem wrapped_schedules_agree (w : Nat) (t u : RTree) (h : List.Perm t.leaves u.leaves) :
    t.evalW w = u.evalW w := by
  rw [RTree.evalW_eq_wrap, RTree.evalW_eq_wrap, schedule_independent t u h]

/-! ## §3 Range / overflow bounds -/

theorem lsum_bound (M : Int) : ∀ (l : List Int), (∀ x ∈ l, -M ≤ x ∧ x ≤ M) →
    -((l.length : Int) * M) ≤ lsum l ∧ lsum l ≤ (l.length : Int) * M
  | [], _ => by simp [lsum]
  | x :: xs, h => by
    have hx := h x (List.mem_cons_self ..)
    have ih := lsum_bound M xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have e : ((xs.length + 1 : Nat) : Int) * M = (xs.length : Int) * M + M := by
      simp [Int.natCast_add, Int.add_mul]
    simp only [List.length_cons, lsum, e]
    omega

/-- No-overflow criterion: n terms each in [-M, M] with n*M < 2^(w-1) never overflow a w-bit accumulator,
under any schedule. -/
theorem no_overflow (w : Nat) (hw : 0 < w) (M : Int) (t : RTree)
    (hb : ∀ x ∈ t.leaves, -M ≤ x ∧ x ≤ M) (hn : (t.leaves.length : Int) * M < (2 : Int) ^ (w - 1)) :
    t.evalW w = t.eval := by
  have hs := lsum_bound M t.leaves hb
  rw [← RTree.eval_eq_lsum] at hs
  exact wrapped_schedule_exact w hw t (by omega) (by omega)

/-- once64 session sum, INT32: 64 rows with |q| ≤ 2^25 - 1 fit (64·(2^25-1) < 2^31). -/
theorem once64_int32_headroom : (64 : Int) * (2 ^ 25 - 1) < 2 ^ 31 := by decide

/-- once64 session sum, INT64: 64 rows with |q| ≤ 2^56 - 1 fit. -/
theorem once64_int64_headroom : (64 : Int) * (2 ^ 56 - 1) < 2 ^ 63 := by decide

/-- Selector score, INT64: 128 channels of squared differences with |x - c| ≤ 2^27 fit (128·2^54 = 2^61). -/
theorem score_int64_headroom : (128 : Int) * (2 ^ 27 * 2 ^ 27) < 2 ^ 63 := by decide

/-- Squares of bounded differences are bounded (per-term premise of the score bound). -/
theorem sq_le_of_abs_le (d D : Int) (h1 : -D ≤ d) (h2 : d ≤ D) : 0 ≤ d * d ∧ d * d ≤ D * D := by
  constructor
  · rcases Int.le_total 0 d with h | h
    · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
      simpa [Int.neg_mul_neg] using this
  · have hD : 0 ≤ D := by omega
    rcases Int.le_total 0 d with h | h
    · exact Int.mul_le_mul h2 h2 h hD
    · have a1 : -d ≤ D := by omega
      have := Int.mul_le_mul a1 a1 (by omega) hD
      simpa [Int.neg_mul_neg] using this

/-! ## §4 Pinned rounding division (mean of 64 rows) -/

/-- Round-half-up division by 64: floor((s + 32) / 64). `Int./` is floor division for positive divisors. -/
def div64 (s : Int) : Int := (s + 32) / 64

theorem div64_err (s : Int) : -32 < 64 * div64 s - s ∧ 64 * div64 s - s ≤ 32 := by
  unfold div64; constructor <;> omega

/-- Range closure: the mean of 64 values in [-M, M] is in [-M, M]; the center needs no wider format than a key. -/
theorem div64_range (M s : Int) (h1 : -(64 * M) ≤ s) (h2 : s ≤ 64 * M) : -M ≤ div64 s ∧ div64 s ≤ M := by
  unfold div64; constructor <;> omega

theorem div64_mono (a b : Int) (h : a ≤ b) : div64 a ≤ div64 b := by
  unfold div64; omega

/-! ## §5 Selector: exact equivalence of the two scorings, lowest-index ties -/

/-- Sum of f 0 .. f (n-1), left to right (the order is irrelevant by §1; this is just a definition). -/
def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_add (n : Nat) (f g : Nat → Int) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => simp [sumTo]
  | succ k ih => simp only [sumTo, ih]; omega

theorem sumTo_sub (n : Nat) (f g : Nat → Int) :
    sumTo n (fun i => f i - g i) = sumTo n f - sumTo n g := by
  induction n with
  | zero => simp [sumTo]
  | succ k ih => simp only [sumTo, ih]; omega

/-- Squared Euclidean distance over n channels. -/
def dist (n : Nat) (x c : Nat → Int) : Int := sumTo n (fun i => (x i - c i) * (x i - c i))

/-- The Quant_Lab write-path score: 2 x·c - |c|^2 (larger is closer). -/
def score (n : Nat) (x c : Nat → Int) : Int := sumTo n (fun i => 2 * (x i * c i) - c i * c i)

def sq (n : Nat) (x : Nat → Int) : Int := sumTo n (fun i => x i * x i)

/-- Exact identity: dist = |x|^2 - score. In integers there is no rounding, so no decision can flip. -/
theorem dist_eq (n : Nat) (x c : Nat → Int) : dist n x c = sq n x - score n x c := by
  induction n with
  | zero => simp [dist, sq, score, sumTo]
  | succ k ih =>
    simp only [dist, sq, score, sumTo] at ih ⊢
    have e : (x k - c k) * (x k - c k) = x k * x k - (2 * (x k * c k) - c k * c k) := by
      simp only [Int.mul_sub, Int.mul_comm]; omega
    rw [ih, e]; omega

theorem nearer_iff (n : Nat) (x a b : Nat → Int) :
    dist n x a ≤ dist n x b ↔ score n x b ≤ score n x a := by
  rw [dist_eq, dist_eq]; omega

/-- 3-way argmin with the packet's stable tie order (plain=0, calibration=1, session=2): earlier wins ties. -/
def sel3 (d0 d1 d2 : Int) : Nat :=
  if d1 < d0 then (if d2 < d1 then 2 else 1) else (if d2 < d0 then 2 else 0)

theorem sel3_shift (k d0 d1 d2 : Int) : sel3 (d0 + k) (d1 + k) (d2 + k) = sel3 d0 d1 d2 := by
  unfold sel3
  by_cases h1 : d1 < d0 <;> by_cases h2 : d2 < d1 <;> by_cases h3 : d2 < d0 <;>
    simp [h1, h2, h3, Int.add_lt_add_iff_right]

/-- Selecting by distance or by (negated) score yields the same selector byte, exactly. -/
theorem sel3_dist_eq_score (n : Nat) (x c0 c1 c2 : Nat → Int) :
    sel3 (dist n x c0) (dist n x c1) (dist n x c2)
      = sel3 (-score n x c0) (-score n x c1) (-score n x c2) := by
  rw [dist_eq, dist_eq, dist_eq]
  have := sel3_shift (sq n x) (-score n x c0) (-score n x c1) (-score n x c2)
  rw [← this]
  congr 1 <;> omega

theorem sel3_lt3 (d0 d1 d2 : Int) : sel3 d0 d1 d2 < 3 := by
  unfold sel3; split <;> split <;> omega

/-! ## §6 Causal streaming machines: prefix stability, branching, restart sufficiency -/

/-- A causal streaming computation: state S, input X, per-row output Y emitted from the pre-step state. -/
structure Machine (S X Y : Type) where
  step : S → X → S
  emit : S → X → Y

def Machine.run {S X Y : Type} (m : Machine S X Y) : S → List X → S × List Y
  | s, [] => (s, [])
  | s, x :: xs => let r := m.run (m.step s x) xs; (r.1, m.emit s x :: r.2)

theorem Machine.run_append {S X Y : Type} (m : Machine S X Y) (s : S) (p a : List X) :
    m.run s (p ++ a) = ((m.run (m.run s p).1 a).1, (m.run s p).2 ++ (m.run (m.run s p).1 a).2) := by
  induction p generalizing s with
  | nil => simp [Machine.run]
  | cons x xs ih => simp only [List.cons_append, Machine.run, ih, List.cons_append]

theorem Machine.run_length {S X Y : Type} (m : Machine S X Y) (s : S) (l : List X) :
    (m.run s l).2.length = l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons x xs ih => simp [Machine.run, ih]

/-- Prefix stability: the rows emitted for P are unchanged by any continuation A. -/
theorem prefix_stable {S X Y : Type} (m : Machine S X Y) (s : S) (p a : List X) :
    (m.run s (p ++ a)).2.take p.length = (m.run s p).2 := by
  rw [Machine.run_append]
  have := Machine.run_length m s p
  rw [List.take_append_of_le_length (by omega), ← this, List.take_length]

/-- Branch independence: P+A and P+B emit identical rows for P. -/
theorem branch_independent {S X Y : Type} (m : Machine S X Y) (s : S) (p a b : List X) :
    (m.run s (p ++ a)).2.take p.length = (m.run s (p ++ b)).2.take p.length := by
  rw [prefix_stable, prefix_stable]

/-- Restart sufficiency: if a codec round-trips the state at the cut, resuming from the decoded snapshot
reproduces exactly the cold run's suffix rows and final state. Nothing but the snapshot is needed. -/
theorem restart_sufficient {S X Y B : Type} (m : Machine S X Y) (enc : S → B) (dec : B → S)
    (hcodec : ∀ s, dec (enc s) = s) (s0 : S) (p a : List X) :
    m.run (dec (enc (m.run s0 p).1)) a
      = ((m.run s0 (p ++ a)).1, (m.run s0 (p ++ a)).2.drop p.length) := by
  rw [hcodec, Machine.run_append]
  have := Machine.run_length m s0 p
  simp [← this]

/-- Fork-after-restore: two branches resumed from one snapshot emit the cold rows of their own branch. -/
theorem fork_from_snapshot {S X Y B : Type} (m : Machine S X Y) (enc : S → B) (dec : B → S)
    (hcodec : ∀ s, dec (enc s) = s) (s0 : S) (p a b : List X) :
    (m.run (dec (enc (m.run s0 p).1)) a).2 = (m.run s0 (p ++ a)).2.drop p.length ∧
    (m.run (dec (enc (m.run s0 p).1)) b).2 = (m.run s0 (p ++ b)).2.drop p.length := by
  rw [restart_sufficient m enc dec hcodec, restart_sufficient m enc dec hcodec]
  exact ⟨rfl, rfl⟩

/-! ## §7 The once64 channel automaton (one channel; channels are independent lanes) -/

/-- Restart state of one channel: before row 64 a count and an exact integer sum; afterwards the frozen center. -/
inductive O64 where
  | acc : Nat → Int → O64
  | frozen : Int → O64
deriving DecidableEq

def o64step : O64 → Int → O64
  | .acc n s, x => if n + 1 = 64 then .frozen (div64 (s + x)) else .acc (n + 1) (s + x)
  | .frozen c, _ => .frozen c

/-- Center used to encode the current row: 0 while accumulating (rows 0..63), the frozen mean from row 64 on. -/
def o64emit : O64 → Int → Int
  | .acc _ _, _ => 0
  | .frozen c, _ => c

def once64 : Machine O64 Int Int := ⟨o64step, o64emit⟩

def o64state (l : List Int) : O64 := (once64.run (.acc 0 0) l).1

theorem run_fst_foldl (l : List Int) (s : O64) : (once64.run s l).1 = l.foldl o64step s := by
  induction l generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [Machine.run, List.foldl]; exact ih _

theorem acc_closed (l : List Int) (n : Nat) (s : Int) (h : n + l.length < 64) :
    l.foldl o64step (.acc n s) = .acc (n + l.length) (s + lsum l) := by
  induction l generalizing n s with
  | nil => simp [lsum]
  | cons x xs ih =>
    simp only [List.length_cons] at h
    simp only [List.foldl, o64step, show n + 1 ≠ 64 by omega, ite_false]
    rw [ih (n + 1) (s + x) (by omega)]
    simp only [List.length_cons, lsum]
    congr 1
    · omega
    · omega

theorem frozen_absorbs (l : List Int) (c : Int) : l.foldl o64step (.frozen c) = .frozen c := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl, o64step]; exact ih

/-- Closed form for cut < 64: the restart state is (count, exact sum) — the 516 B contract
(u32 count + 128 × i32 sums), with the sum computable by any schedule (§1–§3). -/
theorem o64state_short (l : List Int) (h : l.length < 64) : o64state l = .acc l.length (lsum l) := by
  unfold o64state; rw [run_fst_foldl, acc_closed l 0 0 (by omega)]; simp

/-- Closed form for cut ≥ 64: the restart state is the frozen center of the leading 64 rows; later rows are irrelevant. -/
theorem o64state_long (l : List Int) (h : 64 ≤ l.length) :
    o64state l = .frozen (div64 (lsum (l.take 64))) := by
  unfold o64state
  rw [run_fst_foldl]
  obtain ⟨y, ys, hd⟩ : ∃ y ys, l.drop 63 = y :: ys := by
    match h' : l.drop 63 with
    | [] => have := congrArg List.length h'; simp at this; omega
    | y :: ys => exact ⟨y, ys, rfl⟩
  have h64 : l.take 64 = l.take 63 ++ [y] := by
    rw [show (64 : Nat) = 63 + 1 from rfl, List.take_add, hd]; simp
  have hl63 : (l.take 63).length = 63 := by simp; omega
  rw [h64, lsum_append]
  conv => lhs; rw [← List.take_append_drop 63 l, hd, List.foldl_append, acc_closed _ 0 0 (by omega), hl63]
  simp only [List.foldl, o64step, ite_true]
  rw [frozen_absorbs]
  simp [lsum]

/-- Chunk / schedule invariance of the restart state: any two row lists that agree as multisets on their
leading min(len, 64) rows (e.g. the same rows summed by a different chunking or thread schedule), and have the
same length class, give the identical serialized state. Stated for the short case, where it matters. -/
theorem o64state_schedule_free (a b : List Int) (ha : a.length < 64) (hp : List.Perm a b) :
    o64state a = o64state b := by
  have hb : b.length < 64 := by rw [← hp.length_eq]; exact ha
  rw [o64state_short a ha, o64state_short b hb, lsum_perm hp, hp.length_eq]

/-- Early-fork theorem (test_early_fork.py, all cuts 1..63, as a statement): resuming from the serialized
short state of P reproduces the cold rows of P+A for every A, with no access to P's rows. -/
theorem early_fork (enc : O64 → List UInt8) (dec : List UInt8 → O64) (hcodec : ∀ s, dec (enc s) = s)
    (p a : List Int) :
    (once64.run (dec (enc (o64state p))) a).2 = (once64.run (.acc 0 0) (p ++ a)).2.drop p.length := by
  have := restart_sufficient once64 enc dec hcodec (.acc 0 0) p a
  unfold o64state; rw [this]

end PDCSAccum
