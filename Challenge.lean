module

/-!
# Exact sizes of networks that select the three or four largest of n elements: the statements

A standard comparator network on `n` lines (`LTP.Network n`) is a list of comparators `(lo, hi)` with `lo < hi < n`; a
comparator puts the minimum of the values on its two lines on `lo` and the maximum on `hi`, and `Network.eval` applies
the comparators in order to a vector of natural numbers. `Selects t n N` says that `N` selects the `t` largest of `n`
inputs: on every input, every value on the lines `n - t, …, n - 1` is at least every value on the lines
`0, …, n - t - 1`. `MinSelect t n s` says that `s` is the least size of such a network, `U_t(n) = s`.

The statements below formalize results of the paper "Exact sizes of networks that select the three or four largest of n
elements" (version 2, doi:10.5281/zenodo.23801189). A lower bound `b` on `U_t(n)` is stated for every network: if `N`
selects the `t` largest of `n` inputs, then `N` has at least `b` comparators.

* `LTP.Select.step` and `LTP.Select.lower_step` (Lemma 1.4, the step lemma): for `t ≥ 2` and `n ≥ t + 1`, every network
  that selects the `t` largest of `n` inputs yields one for `n - 1` inputs with at least two fewer comparators, so
  `U_t(n) ≥ U_t(n - 1) + 2`;
* `LTP.Select.U3_le10` (Theorem 1.1 for `4 ≤ n ≤ 10`): `U_3(n) = 2n - 5 + ⌊lg(n - 3)⌋`;
* `LTP.Select.U3_upper_exists` (the upper bound of Theorem 1.1, for `4 ≤ n ≤ 18`): some network selects the 3 largest of
  `n` inputs with `2n - 5 + ⌊lg(n - 3)⌋` comparators;
* `LTP.Select.U4_le7` (Theorem 1.3 for `n = 6, 7`): `U_4(n) = 3n - 10`;
* `LTP.Select.U4_upper_exists` (the upper bound of Theorem 1.3, for `6 ≤ n ≤ 12`): some network selects the 4 largest of
  `n` inputs with `3n - 10` comparators;
* `LTP.Select.select_lower_pow2` (Theorem A): for `t = 2^k` with `k ≥ 2` and `n ≥ t + 1`,
  `U_t(n) ≥ (k + 1)(n - t) + k - 1`; its cases `LTP.Select.U4_lower_3n_sub_11` (`U_4(n) ≥ 3n - 11` for `n ≥ 5`, the
  bound of Corollary 5.7) and `LTP.Select.U8_lower_4n_sub_30` (`U_8(n) ≥ 4n - 30` for `n ≥ 9`);
* `LTP.Select.select_lower_pow2_band` (Theorem B): for `t = 2^k` with `k ≥ 4` and `n ≥ t + 1`,
  `U_t(n) ≥ (k + 1)(n - t) + 2k - 5`; its case `LTP.Select.U64_lower_7n_sub_441` (`U_64(n) ≥ 7n - 441` for `n ≥ 65`);
* `LTP.Select.select_lower_general` and `LTP.Select.select_lower_general_band` (the second bound of Corollary D): for
  `2^k ≤ t < 2^(k+1)` and `n ≥ t + 1`, `U_t(n) ≥ (n - t)(k + 1) + (t - 2^k) + k - 1` when `k ≥ 1`, and the same with
  `2k - 5` in place of `k - 1` when `k ≥ 4`;
* `LTP.Select.select_lower_classes` (Remark 5.8): for `n ≥ t + 1`, `k = ⌈lg(t + 1)⌉` (that is, `t + 1 ≤ 2^k < 2(t + 1)`)
  and `3 · 2^J ≤ 2t`, `U_t(n) ≥ (n - t)k + J`; and `LTP.Select.select_lower_alek_succ`, its case `J = 1`: for `t ≥ 3`,
  `U_t(n) ≥ (n - t)⌈lg(t + 1)⌉ + 1`.

The definitions are copied verbatim from `LTP/Defs.lean` and `LTP/Select/Basic.lean`, and the statements from the
modules that `Solution.lean` names.
-/

@[expose] public section

namespace LTP

/-- A standard comparator on `m` channels: minimum to `lo`, maximum to `hi`. -/
structure Comparator (m : Nat) where
  lo : Nat
  hi : Nat
  lt : lo < hi
  bound : hi < m

/-- A comparator network on `m` channels. Its size is its length. -/
abbrev Network (m : Nat) := List (Comparator m)

/-- Apply one comparator. -/
def Comparator.apply (c : Comparator m) (v : Nat → Nat) : Nat → Nat :=
  fun k => if k = c.lo then min (v c.lo) (v c.hi) else if k = c.hi then max (v c.lo) (v c.hi) else v k

/-- Evaluate a network, first comparator first. -/
def Network.eval (N : Network m) (v : Nat → Nat) : Nat → Nat :=
  N.foldl (fun w c => c.apply w) v

end LTP

namespace LTP.Select

open LTP

/-- `N` selects the `t` largest of its `n` inputs: on every input, every value on the lines `n - t, …, n - 1` is at
least every value on the lines `0, …, n - t - 1`. -/
def Selects (t n : Nat) (N : Network n) : Prop :=
  ∀ v : Nat → Nat, ∀ i j : Nat, i < n - t → n - t ≤ j → j < n → N.eval v i ≤ N.eval v j

/-- `s` is the least size of a standard network that selects the `t` largest of `n` inputs: U_t(n) = s. -/
def MinSelect (t n s : Nat) : Prop :=
  (∀ N : Network n, Selects t n N → s ≤ N.length) ∧ ∃ N : Network n, Selects t n N ∧ N.length = s

/-- The step lemma: for `t ≥ 2` and `n ≥ t + 1`, every network that selects the `t` largest of `n` inputs yields one
for `n - 1` inputs with at least two fewer comparators. -/
theorem step (t n : Nat) (ht : 2 ≤ t) (hn : t + 1 ≤ n) (N : Network n) (hN : Selects t n N) :
    ∃ N' : Network (n - 1), Selects t (n - 1) N' ∧ N'.length + 2 ≤ N.length := by
  sorry

/-- U_t(n) ≥ U_t(n - 1) + 2 for `t ≥ 2` and `n ≥ t + 1`, as a transfer of lower bounds. -/
theorem lower_step (t n b : Nat) (ht : 2 ≤ t) (hn : t + 1 ≤ n)
    (hb : ∀ N : Network (n - 1), Selects t (n - 1) N → b ≤ N.length) :
    ∀ N : Network n, Selects t n N → b + 2 ≤ N.length := by
  sorry

/-- U_3(n) = 2n - 5 + ⌊lg(n - 3)⌋ for 4 ≤ n ≤ 10. -/
theorem U3_le10 (n : Nat) (h4 : 4 ≤ n) (h10 : n ≤ 10) : MinSelect 3 n (2 * n - 5 + Nat.log2 (n - 3)) := by
  sorry

/-- For 4 ≤ n ≤ 18, some network selects the 3 largest of n inputs with 2n - 5 + ⌊lg(n - 3)⌋ comparators. -/
theorem U3_upper_exists (n : Nat) (h4 : 4 ≤ n) (h18 : n ≤ 18) :
    ∃ N : Network n, Selects 3 n N ∧ N.length = 2 * n - 5 + Nat.log2 (n - 3) := by
  sorry

/-- U_4(n) = 3n - 10 for n = 6, 7. -/
theorem U4_le7 (n : Nat) (h6 : 6 ≤ n) (h7 : n ≤ 7) : MinSelect 4 n (3 * n - 10) := by
  sorry

/-- For 6 ≤ n ≤ 12, some network selects the 4 largest of n inputs with 3n - 10 comparators. -/
theorem U4_upper_exists (n : Nat) (h6 : 6 ≤ n) (h12 : n ≤ 12) :
    ∃ N : Network n, Selects 4 n N ∧ N.length = 3 * n - 10 := by
  sorry

/-- For t = 2^k with k ≥ 2 and n ≥ t + 1: U_t(n) ≥ (n - t)(k + 1) + k - 1. -/
theorem select_lower_pow2 (k n : Nat) (hk : 2 ≤ k) (hn : 2 ^ k + 1 ≤ n) (N : Network n) (hN : Selects (2 ^ k) n N) :
    (n - 2 ^ k) * (k + 1) + (k - 1) ≤ N.length := by
  sorry

/-- U_4(n) ≥ 3n - 11 for n ≥ 5. -/
theorem U4_lower_3n_sub_11 (n : Nat) (hn : 5 ≤ n) (N : Network n) (hN : Selects 4 n N) : 3 * n - 11 ≤ N.length := by
  sorry

/-- U_8(n) ≥ 4n - 30 for n ≥ 9. -/
theorem U8_lower_4n_sub_30 (n : Nat) (hn : 9 ≤ n) (N : Network n) (hN : Selects 8 n N) : 4 * n - 30 ≤ N.length := by
  sorry

/-- For t = 2^k with k ≥ 4 and n ≥ t + 1: U_t(n) ≥ (n - t)(k + 1) + 2k - 5. -/
theorem select_lower_pow2_band (k n : Nat) (hk : 4 ≤ k) (hn : 2 ^ k + 1 ≤ n) (N : Network n)
    (hN : Selects (2 ^ k) n N) : (n - 2 ^ k) * (k + 1) + (2 * k - 5) ≤ N.length := by
  sorry

/-- U_64(n) ≥ 7n - 441 for n ≥ 65. -/
theorem U64_lower_7n_sub_441 (n : Nat) (hn : 65 ≤ n) (N : Network n) (hN : Selects 64 n N) : 7 * n - 441 ≤ N.length := by
  sorry

/-- For 2^k ≤ t < 2^(k+1) with k ≥ 1 and n ≥ t + 1: U_t(n) ≥ (n - t)(k + 1) + (t - 2^k) + k - 1. -/
theorem select_lower_general (t n k : Nat) (hk : 1 ≤ k) (hkt : 2 ^ k ≤ t) (htk : t < 2 ^ (k + 1)) (hn : t + 1 ≤ n)
    (N : Network n) (hN : Selects t n N) : (n - t) * (k + 1) + (t - 2 ^ k) + (k - 1) ≤ N.length := by
  sorry

/-- For 2^k ≤ t < 2^(k+1) with k ≥ 4 and n ≥ t + 1: U_t(n) ≥ (n - t)(k + 1) + (t - 2^k) + 2k - 5. -/
theorem select_lower_general_band (t n k : Nat) (hk : 4 ≤ k) (hkt : 2 ^ k ≤ t) (htk : t < 2 ^ (k + 1)) (hn : t + 1 ≤ n)
    (N : Network n) (hN : Selects t n N) : (n - t) * (k + 1) + (t - 2 ^ k) + (2 * k - 5) ≤ N.length := by
  sorry

/-- Alekseev's bound plus J: for n ≥ t + 1, k = ⌈lg(t + 1)⌉ and 3 · 2^J ≤ 2t, a network that selects the t largest of n
inputs has at least (n - t) k + J comparators. -/
theorem select_lower_classes (t n k J : Nat) (hn : t + 1 ≤ n) (hk1 : t + 1 ≤ 2 ^ k) (hk2 : 2 ^ k < 2 * (t + 1))
    (hJ : 3 * 2 ^ J ≤ 2 * t) (N : Network n) (hN : Selects t n N) : (n - t) * k + J ≤ N.length := by
  sorry

/-- Alekseev's bound plus one: for t ≥ 3, n ≥ t + 1 and k = ⌈lg(t + 1)⌉, a network that selects the t largest of n
inputs has at least (n - t) k + 1 comparators. -/
theorem select_lower_alek_succ (t n k : Nat) (ht : 3 ≤ t) (hn : t + 1 ≤ n) (hk1 : t + 1 ≤ 2 ^ k)
    (hk2 : 2 ^ k < 2 * (t + 1)) (N : Network n) (hN : Selects t n N) : (n - t) * k + 1 ≤ N.length := by
  sorry

end LTP.Select
