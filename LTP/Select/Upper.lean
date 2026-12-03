module

public import LTP.Select.BitSlice
public import LTP.Select.Yao

@[expose] public section

/-!
# Upper bounds: Yao's networks select the 3 largest

Each network is checked on all `2^n` inputs of 0s and 1s at once, by the kernel (`selCheck`, LTP/Select/BitSlice.lean),
and its length is 2n - 5 + ⌊lg(n - 3)⌋.
-/

namespace LTP.Select

open LTP

theorem yao3_check_4 : selCheck 3 4 (yao3 4) = true := by decide +kernel
theorem yao3_check_5 : selCheck 3 5 (yao3 5) = true := by decide +kernel
theorem yao3_check_6 : selCheck 3 6 (yao3 6) = true := by decide +kernel
theorem yao3_check_7 : selCheck 3 7 (yao3 7) = true := by decide +kernel
theorem yao3_check_8 : selCheck 3 8 (yao3 8) = true := by decide +kernel
theorem yao3_check_9 : selCheck 3 9 (yao3 9) = true := by decide +kernel
theorem yao3_check_10 : selCheck 3 10 (yao3 10) = true := by decide +kernel
theorem yao3_check_11 : selCheck 3 11 (yao3 11) = true := by decide +kernel
theorem yao3_check_12 : selCheck 3 12 (yao3 12) = true := by decide +kernel
theorem yao3_check_13 : selCheck 3 13 (yao3 13) = true := by decide +kernel
theorem yao3_check_14 : selCheck 3 14 (yao3 14) = true := by decide +kernel
theorem yao3_check_15 : selCheck 3 15 (yao3 15) = true := by decide +kernel
theorem yao3_check_16 : selCheck 3 16 (yao3 16) = true := by decide +kernel
theorem yao3_check_17 : selCheck 3 17 (yao3 17) = true := by decide +kernel
theorem yao3_check_18 : selCheck 3 18 (yao3 18) = true := by decide +kernel

theorem yao3_selects (n : Nat) (h4 : 4 ≤ n) (h18 : n ≤ 18) : Selects 3 n (yao3 n) := by
  apply selects_of_selCheck
  have : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact yao3_check_4
  · exact yao3_check_5
  · exact yao3_check_6
  · exact yao3_check_7
  · exact yao3_check_8
  · exact yao3_check_9
  · exact yao3_check_10
  · exact yao3_check_11
  · exact yao3_check_12
  · exact yao3_check_13
  · exact yao3_check_14
  · exact yao3_check_15
  · exact yao3_check_16
  · exact yao3_check_17
  · exact yao3_check_18

theorem yao3_length (n : Nat) (h4 : 4 ≤ n) (h18 : n ≤ 18) :
    (yao3 n).length = 2 * n - 5 + Nat.log2 (n - 3) := by
  have : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Yao's network selects the 3 largest of n inputs with 2n - 5 + ⌊lg(n - 3)⌋ comparators, 4 ≤ n ≤ 18. -/
theorem U3_upper (n : Nat) (h4 : 4 ≤ n) (h18 : n ≤ 18) :
    Selects 3 n (yao3 n) ∧ (yao3 n).length = 2 * n - 5 + Nat.log2 (n - 3) :=
  ⟨yao3_selects n h4 h18, yao3_length n h4 h18⟩

end LTP.Select
