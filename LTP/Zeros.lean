module

public import LTP.Defs

@[expose] public section

/-!
# Counting zeros of monotone 0-1 rows

`zcount f n` = the number of `j < n` with `f j = 0`. For a monotone 0-1 function the zeros form a prefix, so the count
of the pointwise min (intersection of up-sets: a 0 where either is 0) is the max of the counts, and the count of the
pointwise max is the min.
-/

namespace LTP

def zcount (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => zcount f n + (if f n = 0 then 1 else 0)

/-- Monotone 0-1 function on the naturals. -/
def Mono01 (f : Nat → Nat) : Prop := (∀ j, f j ≤ 1) ∧ ∀ j j', j ≤ j' → f j ≤ f j'

theorem zcount_le (f : Nat → Nat) (n : Nat) : zcount f n ≤ n := by
  induction n with
  | zero => simp [zcount]
  | succ n ih => simp only [zcount]; split <;> omega

theorem zcount_all (f : Nat → Nat) (n : Nat) (h : ∀ j, j < n → f j = 0) : zcount f n = n := by
  induction n with
  | zero => simp [zcount]
  | succ n ih =>
    simp only [zcount]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    simp [h n (Nat.lt_succ_self n)]

/-- If a monotone 0-1 function is 0 at `n`, it is 0 below `n`. -/
theorem Mono01.zero_below {f : Nat → Nat} (hf : Mono01 f) {n : Nat} (h0 : f n = 0) :
    ∀ j, j < n + 1 → f j = 0 := by
  intro j hj
  have := hf.2 j n (by omega)
  omega

theorem zcount_min {f g : Nat → Nat} (hf : Mono01 f) (hg : Mono01 g) (n : Nat) :
    zcount (fun j => min (f j) (g j)) n = max (zcount f n) (zcount g n) := by
  induction n with
  | zero => simp [zcount]
  | succ n ih =>
    have hfn := hf.1 n
    have hgn := hg.1 n
    by_cases h1 : f n = 0
    · have hall : ∀ j, j < n + 1 → min (f j) (g j) = 0 := by
        intro j hj; have := hf.zero_below h1 j hj; simp [this]
      rw [zcount_all _ _ hall, zcount_all f (n + 1) (hf.zero_below h1)]
      have := zcount_le g (n + 1); omega
    · by_cases h2 : g n = 0
      · have hall : ∀ j, j < n + 1 → min (f j) (g j) = 0 := by
          intro j hj; have := hg.zero_below h2 j hj; simp [this]
        rw [zcount_all _ _ hall, zcount_all g (n + 1) (hg.zero_below h2)]
        have := zcount_le f (n + 1); omega
      · have hm : min (f n) (g n) ≠ 0 := by omega
        simp only [zcount, hm, h1, h2, ite_false, Nat.add_zero]
        exact ih

theorem zcount_max {f g : Nat → Nat} (hf : Mono01 f) (hg : Mono01 g) (n : Nat) :
    zcount (fun j => max (f j) (g j)) n = min (zcount f n) (zcount g n) := by
  induction n with
  | zero => simp [zcount]
  | succ n ih =>
    have hfn := hf.1 n
    have hgn := hg.1 n
    by_cases h1 : f n = 0
    · by_cases h2 : g n = 0
      · have hall : ∀ j, j < n + 1 → max (f j) (g j) = 0 := by
          intro j hj
          have a1 := hf.zero_below h1 j hj
          have a2 := hg.zero_below h2 j hj
          simp [a1, a2]
        rw [zcount_all _ _ hall, zcount_all f (n + 1) (hf.zero_below h1),
          zcount_all g (n + 1) (hg.zero_below h2)]
        simp
      · -- f n = 0, g n = 1: f is 0 up to n, the max is 1 at n
        have hmx : max (f n) (g n) ≠ 0 := by omega
        have hf' : zcount f n = n := zcount_all f n (fun j hj => hf.zero_below h1 j (Nat.lt_succ_of_lt hj))
        have hgle := zcount_le g n
        simp only [zcount]
        rw [if_neg hmx, if_pos h1, if_neg h2, ih, hf']
        omega
    · have hmx : max (f n) (g n) ≠ 0 := by omega
      by_cases h2 : g n = 0
      · have hg' : zcount g n = n := zcount_all g n (fun j hj => hg.zero_below h2 j (Nat.lt_succ_of_lt hj))
        have hfle := zcount_le f n
        simp only [zcount]
        rw [if_neg hmx, if_neg h1, if_pos h2, ih, hg']
        omega
      · simp only [zcount, hmx, h1, h2, ite_false, Nat.add_zero]
        exact ih

/-- Monotone in the function: a pointwise larger 0-1 function has fewer zeros. -/
theorem zcount_anti {f g : Nat → Nat} (h : ∀ j, f j ≤ g j) (n : Nat) : zcount g n ≤ zcount f n := by
  induction n with
  | zero => simp [zcount]
  | succ n ih =>
    simp only [zcount]
    have := h n
    split <;> split <;> omega

end LTP
