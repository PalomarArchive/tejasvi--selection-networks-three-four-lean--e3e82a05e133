module

public import LTP.Select.Basic

@[expose] public section

/-!
# Checking a selector on all 0-1 inputs at once

The `2^n` inputs of 0s and 1s on `n` lines are coded by `p < 2^n`: line `k` carries bit `k` of `p` (`bitv p`). The
column of line `k` is the number whose bit `p` is the value of line `k` on the input `p` (`col n k`). On 0s and 1s the
minimum is `&&&` and the maximum is `|||`, so a comparator acts on the columns bitwise (`bapply`), and bit `p` of the
evaluated columns is the output of the network on the input `p` (`slice_beval`). `selCheck` compares the columns of the
lines below and above `n - t`; it is a computation on numbers of `2^n` bits, which the kernel does with its arithmetic
on big numbers. `selects_of_selCheck` turns a successful check into `Selects t n N`.
-/

namespace LTP.Select

open LTP

/-- The 0-1 input with code `p`: line `i` carries bit `i` of `p`. -/
def bitv (p : Nat) : Nat → Nat := fun i => if p.testBit i then 1 else 0

/-- The code of `v` on the lines `0, …, n - 1`: bit `k` is set iff `k < n` and `v k = 1`. -/
def mask (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => mask v n ||| (if v n = 1 then 2 ^ n else 0)

theorem testBit_mask (v : Nat → Nat) (n p : Nat) :
    (mask v n).testBit p = (decide (p < n) && decide (v p = 1)) := by
  induction n with
  | zero => simp [mask]
  | succ n ih =>
    rw [mask, Nat.testBit_or, ih]
    by_cases hp : p = n
    · subst hp
      by_cases h : v p = 1 <;> simp [h, Nat.testBit_two_pow_self]
    · have h1 : (if v n = 1 then 2 ^ n else 0).testBit p = false := by
        split
        · exact Nat.testBit_two_pow_of_ne (fun e => hp e.symm)
        · simp
      rw [h1]
      have e : (p < n + 1) ↔ (p < n) := by omega
      simp [e]

theorem mask_lt (v : Nat → Nat) (n : Nat) : mask v n < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ (fun i hi => by rw [testBit_mask]; simp; omega)

theorem bitv_mask {v : Nat → Nat} (h1 : ∀ k, v k ≤ 1) {n k : Nat} (hk : k < n) : bitv (mask v n) k = v k := by
  unfold bitv
  rw [testBit_mask]
  have := h1 k
  by_cases h : v k = 1 <;> simp [hk, h] <;> omega

/-! ## Columns -/

/-- The column of line `k` over the inputs `p < 2^n`: bit `p` is bit `k` of `p`. -/
def col : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, k => if k = n then (2 ^ 2 ^ n - 1) <<< 2 ^ n else col n k ||| (col n k <<< 2 ^ n)

theorem testBit_col : ∀ n k p, (col n k).testBit p = (decide (p < 2 ^ n) && p.testBit k)
  | 0, k, p => by
    by_cases hp : p = 0
    · subst hp; simp [col, Nat.zero_testBit]
    · simp [col, Nat.zero_testBit]; omega
  | n + 1, k, p => by
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    by_cases hk : k = n
    · subst hk
      simp only [col, ↓reduceIte, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases h1 : p < 2 ^ k
      · rw [Nat.testBit_lt_two_pow h1]
        have : ¬ p ≥ 2 ^ k := by omega
        simp [this]
      · by_cases h2 : p < 2 ^ (k + 1)
        · have hq : p = 2 ^ k + (p - 2 ^ k) := by omega
          have hb : p.testBit k = true := by
            rw [hq, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]
            rfl
          simp [hb, h2]
          omega
        · simp [h2]
          omega
    · simp only [col, hk, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_col n k]
      by_cases h1 : p < 2 ^ n
      · have : ¬ p ≥ 2 ^ n := by omega
        simp [h1, this, show p < 2 ^ (n + 1) by omega]
      · by_cases h2 : p < 2 ^ (n + 1)
        · have hq : p = 2 ^ n + (p - 2 ^ n) := by omega
          have hb : p.testBit k = (p - 2 ^ n).testBit k := by
            by_cases hkn : k < n
            · conv => lhs; rw [hq]
              exact Nat.testBit_two_pow_add_gt hkn _
            · have hnk : n < k := by omega
              have hle : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hnk
              rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
          simp [h1, h2, hb, show p ≥ 2 ^ n by omega, show p - 2 ^ n < 2 ^ n by omega]
        · simp [h1, h2, show p ≥ 2 ^ n by omega, show ¬ p - 2 ^ n < 2 ^ n by omega]

/-! ## Networks on columns -/

/-- A comparator on columns: `&&&` on `lo`, `|||` on `hi`. -/
def bapply (c : Comparator m) (w : Nat → Nat) : Nat → Nat :=
  fun k => if k = c.lo then w c.lo &&& w c.hi else if k = c.hi then w c.lo ||| w c.hi else w k

/-- A network on columns, first comparator first. -/
def beval (N : Network m) (w : Nat → Nat) : Nat → Nat := N.foldl (fun w c => bapply c w) w

/-- Bit `p` of every line. -/
def slice (p : Nat) (w : Nat → Nat) : Nat → Nat := fun k => if (w k).testBit p then 1 else 0

theorem slice_bapply (c : Comparator m) (p : Nat) (w : Nat → Nat) : slice p (bapply c w) = c.apply (slice p w) := by
  funext k
  simp only [slice, bapply, Comparator.apply]
  by_cases h1 : k = c.lo
  · simp only [h1, ↓reduceIte, Nat.testBit_and]
    cases (w c.lo).testBit p <;> cases (w c.hi).testBit p <;> rfl
  · by_cases h2 : k = c.hi
    · have hne : c.hi ≠ c.lo := Nat.ne_of_gt c.lt
      simp only [h2, hne, ↓reduceIte, Nat.testBit_or]
      cases (w c.lo).testBit p <;> cases (w c.hi).testBit p <;> rfl
    · simp only [h1, h2, ↓reduceIte]

theorem slice_beval (N : Network m) (p : Nat) (w : Nat → Nat) : slice p (beval N w) = N.eval (slice p w) := by
  induction N generalizing w with
  | nil => rfl
  | cons c N ih =>
    show slice p (beval N (bapply c w)) = Network.eval N (c.apply (slice p w))
    rw [ih, slice_bapply]

/-! ## The check -/

/-- On every input of 0s and 1s, each line below `n - t` ends at most as large as each line from `n - t` on: bitwise,
the column of the lower line is contained in the column of the upper one. -/
def selCheck (t n : Nat) (N : Network n) : Bool :=
  let w := beval N (col n)
  (List.range (n - t)).all fun i => (List.range t).all fun j => (w i &&& w (n - t + j)) == w i

theorem selects_of_selCheck {t n : Nat} {N : Network n} (h : selCheck t n N = true) : Selects t n N := by
  apply selects_of_01
  intro v h1 i j hi hj hjn
  let p := mask v n
  have hp : p < 2 ^ n := mask_lt v n
  -- `v` and `slice p (col n)` agree on the lines `< n`
  have hagree : ∀ k, k < n → v k = slice p (col n) k := by
    intro k hk
    simp only [slice, testBit_col, hp, decide_true, Bool.true_and]
    rw [← bitv_mask h1 hk]
    rfl
  have hc := eval_congr N hagree
  rw [hc i (by omega), hc j hjn, ← slice_beval]
  have hij := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) (j - (n - t))
    (List.mem_range.mpr (by omega))
  rw [show n - t + (j - (n - t)) = j by omega] at hij
  simp only [beq_iff_eq] at hij
  have hb := congrArg (fun x => x.testBit p) hij
  simp only [Nat.testBit_and] at hb
  simp only [slice]
  by_cases hbi : (beval N (col n) i).testBit p
  · rw [hbi, Bool.true_and] at hb
    simp [hbi, hb]
  · simp [hbi]

end LTP.Select
