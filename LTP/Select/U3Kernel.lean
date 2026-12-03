module

public import LTP.Select.Step
public import LTP.Select.Cert4
public import LTP.Select.Cert5
public import LTP.Select.Cert7
public import LTP.Select.Upper

@[expose] public section

/-!
# Selecting the 3 largest: the results checked by the kernel alone

The theorems `lower_3_4`, `lower_3_5`, `lower_3_7` and `lower_chain` are copied from `LTP/Select/Lower.lean` of the Lean
record (not in this repository), which also holds the bound for n = 11 checked by compiled code; their tables are
checked by the kernel alone. `U3_lower_le10` is the part of `U3_lower` (`LTP/Select/Lower.lean`) for 4 ≤ n ≤ 10, with
the same proof, and `U3_le10` combines it with Yao's networks (`U3_upper`) as `U3` (`LTP/Select/U3.lean` of the record)
does for 4 ≤ n ≤ 18. `U3_upper_exists` states `U3_upper` without naming the networks.
-/

namespace LTP.Select

open LTP

/-- U_3(4) ≥ 3 (by a certificate). -/
theorem lower_3_4 : ∀ N : Network 4, Selects 3 4 N → 3 ≤ N.length := lower_of_start (by decide) start4 closed4

/-- U_3(5) ≥ 6 (by a certificate). -/
theorem lower_3_5 : ∀ N : Network 5, Selects 3 5 N → 6 ≤ N.length := lower_of_start (by decide) start5 closed5

/-- U_3(7) ≥ 11 (by a certificate). -/
theorem lower_3_7 : ∀ N : Network 7, Selects 3 7 N → 11 ≤ N.length := lower_of_start (by decide) start7 closed7

/-- The step lemma, `k` times. -/
theorem lower_chain (n b : Nat) (hn : 3 ≤ n) (h : ∀ N : Network n, Selects 3 n N → b ≤ N.length) :
    ∀ k, ∀ N : Network (n + k), Selects 3 (n + k) N → b + 2 * k ≤ N.length
  | 0 => fun N hN => by simpa using h N hN
  | k + 1 => fun N hN => by
    have := lower_step 3 (n + k + 1) (b + 2 * k) (by decide) (by omega) (lower_chain n b hn h k) N hN
    omega

/-- U_3(n) ≥ 2n - 5 + ⌊lg(n - 3)⌋ for 4 ≤ n ≤ 10. -/
theorem U3_lower_le10 (n : Nat) (h4 : 4 ≤ n) (h10 : n ≤ 10) :
    ∀ N : Network n, Selects 3 n N → 2 * n - 5 + Nat.log2 (n - 3) ≤ N.length := by
  intro N hN
  have e : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := lower_3_4 N hN
    have v : Nat.log2 (4 - 3) = 0 := by decide +kernel
    omega
  · have := lower_3_5 N hN
    have v : Nat.log2 (5 - 3) = 1 := by decide +kernel
    omega
  · have := lower_chain 5 6 (by decide) lower_3_5 1 N hN
    have v : Nat.log2 (6 - 3) = 1 := by decide +kernel
    omega
  · have := lower_3_7 N hN
    have v : Nat.log2 (7 - 3) = 2 := by decide +kernel
    omega
  · have := lower_chain 7 11 (by decide) lower_3_7 1 N hN
    have v : Nat.log2 (8 - 3) = 2 := by decide +kernel
    omega
  · have := lower_chain 7 11 (by decide) lower_3_7 2 N hN
    have v : Nat.log2 (9 - 3) = 2 := by decide +kernel
    omega
  · have := lower_chain 7 11 (by decide) lower_3_7 3 N hN
    have v : Nat.log2 (10 - 3) = 2 := by decide +kernel
    omega

/-- U_3(n) = 2n - 5 + ⌊lg(n - 3)⌋ for 4 ≤ n ≤ 10. -/
theorem U3_le10 (n : Nat) (h4 : 4 ≤ n) (h10 : n ≤ 10) : MinSelect 3 n (2 * n - 5 + Nat.log2 (n - 3)) :=
  ⟨U3_lower_le10 n h4 h10, yao3 n, (U3_upper n h4 (by omega)).1, (U3_upper n h4 (by omega)).2⟩

/-- For 4 ≤ n ≤ 18, some network selects the 3 largest of n inputs with 2n - 5 + ⌊lg(n - 3)⌋ comparators. -/
theorem U3_upper_exists (n : Nat) (h4 : 4 ≤ n) (h18 : n ≤ 18) :
    ∃ N : Network n, Selects 3 n N ∧ N.length = 2 * n - 5 + Nat.log2 (n - 3) :=
  ⟨yao3 n, U3_upper n h4 h18⟩

end LTP.Select
