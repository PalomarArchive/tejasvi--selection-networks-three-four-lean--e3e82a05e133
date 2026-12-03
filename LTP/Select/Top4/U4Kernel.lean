module

public import LTP.Select.Top4.Cert6
public import LTP.Select.Top4.Cert7
public import LTP.Select.Top4.Upper

@[expose] public section

/-!
# Selecting the 4 largest: the results checked by the kernel alone

The theorems `lower_4_6` and `lower_4_7` are copied from `LTP/Select/Top4/Lower.lean` of the Lean record (not in this
repository), which also holds the bounds for n = 8, 9, 10 checked by compiled code; their tables are checked by the
kernel alone. `U4_le7` combines them with the networks of `U4_upper` as `U4` (`LTP/Select/Top4/U4.lean` of the record)
does for 6 ≤ n ≤ 10. `U4_upper_exists` states `U4_upper` without naming the networks.
-/

namespace LTP.Select

open LTP

/-- U_4(6) ≥ 8 (by a certificate). -/
theorem lower_4_6 : ∀ N : Network 6, Selects 4 6 N → 8 ≤ N.length := lower_of_start (by decide) start4_6 closed4_6

/-- U_4(7) ≥ 11 (by a certificate). -/
theorem lower_4_7 : ∀ N : Network 7, Selects 4 7 N → 11 ≤ N.length := lower_of_start (by decide) start4_7 closed4_7

/-- U_4(n) ≥ 3n - 10 for n = 6, 7. -/
theorem U4_lower_le7 (n : Nat) (h6 : 6 ≤ n) (h7 : n ≤ 7) :
    ∀ N : Network n, Selects 4 n N → 3 * n - 10 ≤ N.length := by
  intro N hN
  have e : n = 6 ∨ n = 7 := by omega
  rcases e with rfl | rfl
  · have := lower_4_6 N hN; omega
  · have := lower_4_7 N hN; omega

/-- U_4(n) = 3n - 10 for n = 6, 7. -/
theorem U4_le7 (n : Nat) (h6 : 6 ≤ n) (h7 : n ≤ 7) : MinSelect 4 n (3 * n - 10) :=
  ⟨U4_lower_le7 n h6 h7, sel4 n, (U4_upper n h6 (by omega)).1, (U4_upper n h6 (by omega)).2⟩

/-- For 6 ≤ n ≤ 12, some network selects the 4 largest of n inputs with 3n - 10 comparators. -/
theorem U4_upper_exists (n : Nat) (h6 : 6 ≤ n) (h12 : n ≤ 12) :
    ∃ N : Network n, Selects 4 n N ∧ N.length = 3 * n - 10 :=
  ⟨sel4 n, U4_upper n h6 h12⟩

end LTP.Select
