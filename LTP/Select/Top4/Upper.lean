module

public import LTP.Select.BitSlice
public import LTP.Select.Top4.Nets

@[expose] public section

/-!
# Upper bounds for the 4 largest

Each network is checked on all `2^n` inputs of 0s and 1s at once, by the kernel (`selCheck`, LTP/Select/BitSlice.lean),
and its length is 3n - 10.
-/

namespace LTP.Select

open LTP

theorem sel4_check_6 : selCheck 4 6 (sel4 6) = true := by decide +kernel
theorem sel4_check_7 : selCheck 4 7 (sel4 7) = true := by decide +kernel
theorem sel4_check_8 : selCheck 4 8 (sel4 8) = true := by decide +kernel
theorem sel4_check_9 : selCheck 4 9 (sel4 9) = true := by decide +kernel
theorem sel4_check_10 : selCheck 4 10 (sel4 10) = true := by decide +kernel
theorem sel4_check_11 : selCheck 4 11 (sel4 11) = true := by decide +kernel
theorem sel4_check_12 : selCheck 4 12 (sel4 12) = true := by decide +kernel

/-- The network `sel4 n` selects the 4 largest of n inputs with 3n - 10 comparators, 6 ≤ n ≤ 12. -/
theorem U4_upper (n : Nat) (h6 : 6 ≤ n) (h12 : n ≤ 12) :
    Selects 4 n (sel4 n) ∧ (sel4 n).length = 3 * n - 10 := by
  have : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨selects_of_selCheck sel4_check_6, by decide +kernel⟩
  · exact ⟨selects_of_selCheck sel4_check_7, by decide +kernel⟩
  · exact ⟨selects_of_selCheck sel4_check_8, by decide +kernel⟩
  · exact ⟨selects_of_selCheck sel4_check_9, by decide +kernel⟩
  · exact ⟨selects_of_selCheck sel4_check_10, by decide +kernel⟩
  · exact ⟨selects_of_selCheck sel4_check_11, by decide +kernel⟩
  · exact ⟨selects_of_selCheck sel4_check_12, by decide +kernel⟩

end LTP.Select
