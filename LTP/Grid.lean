module

public import LTP.Defs

@[expose] public section

/-!
# The merging 0-1 set

`u a b i j` (for `i ≤ a`, `j ≤ b`) is the 0-1 input whose A-part (channels `0, …, a-1`) has ones exactly on its top
`i` channels and whose B-part (channels `a, …, a+b-1`) has ones exactly on its top `j` channels.
-/

namespace LTP

/-- The grid input `u(i, j)` of the merging set `M(a, b)`. -/
def u (a b i j : Nat) : Nat → Nat :=
  fun k => if k < a then (if a ≤ k + i then 1 else 0)
    else if k < a + b then (if a + b ≤ k + j then 1 else 0) else 0

theorem u_le_one (a b i j k : Nat) : u a b i j k ≤ 1 := by
  unfold u; split <;> (try split) <;> (try split) <;> omega

/-- The grid inputs are monotone in `i` and in `j`. -/
theorem u_mono {a b i j i' j' : Nat} (hi : i ≤ i') (hj : j ≤ j') : ∀ k, u a b i j k ≤ u a b i' j' k := by
  intro k; unfold u
  by_cases h1 : k < a
  · simp only [h1, ite_true]; split <;> split <;> omega
  · by_cases h2 : k < a + b
    · simp only [h1, h2, ite_true, ite_false]; split <;> split <;> omega
    · simp only [h1, h2, ite_false]; exact Nat.le_refl _

/-- Every grid input is made of two sorted chains. -/
theorem u_twoChain (a b i j : Nat) : TwoChain a b (u a b i j) := by
  constructor
  · intro x y hxy hy
    unfold u
    have hx : x < a := Nat.lt_of_le_of_lt hxy hy
    simp only [hx, hy, ite_true]; split <;> split <;> omega
  · intro x y hax hxy hy
    unfold u
    have hx1 : ¬ x < a := by omega
    have hy1 : ¬ y < a := by omega
    have hx2 : x < a + b := by omega
    simp only [hx1, hy1, hx2, hy, ite_true, ite_false]; split <;> split <;> omega

end LTP
