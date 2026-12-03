module


@[expose] public section

/-!
# Comparator networks and merging

Vectors are functions `Nat → Nat`; a network on `m` channels only reads and writes the channels `0, …, m-1`.
A standard comparator `(lo, hi)` with `lo < hi < m` puts the minimum on `lo` and the maximum on `hi`.
A network merges `(a, b)` if it sorts (nondecreasing on channels `0, …, a+b-1`) every input whose first `a` entries
and whose last `b` entries are each nondecreasing. Everything is stated for natural-number values; the 0-1 inputs
used by the lower-bound argument are special natural-number inputs, so no 0-1 principle is needed for lower bounds.
-/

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

/-- Nondecreasing on the channels `0, …, m-1`. -/
def Sorted (m : Nat) (v : Nat → Nat) : Prop :=
  ∀ i j : Nat, i ≤ j → j < m → v i ≤ v j

/-- The first `a` entries are nondecreasing and so are the entries `a, …, a+b-1`. -/
def TwoChain (a b : Nat) (v : Nat → Nat) : Prop :=
  (∀ i j : Nat, i ≤ j → j < a → v i ≤ v j) ∧ (∀ i j : Nat, a ≤ i → i ≤ j → j < a + b → v i ≤ v j)

/-- `N` merges `(a, b)`: it sorts every input made of two sorted chains of lengths `a` and `b`. -/
def Merges (a b : Nat) (N : Network (a + b)) : Prop :=
  ∀ v : Nat → Nat, TwoChain a b v → Sorted (a + b) (N.eval v)

@[simp] theorem Network.eval_nil (v : Nat → Nat) : Network.eval ([] : Network m) v = v := rfl

@[simp] theorem Network.eval_cons (c : Comparator m) (N : Network m) (v : Nat → Nat) :
    Network.eval (c :: N) v = Network.eval N (c.apply v) := rfl

theorem Network.eval_append (N₁ N₂ : Network m) (v : Nat → Nat) :
    Network.eval (N₁ ++ N₂) v = Network.eval N₂ (Network.eval N₁ v) := by
  simp [Network.eval, List.foldl_append]

/-- Comparators are monotone: pointwise larger inputs give pointwise larger outputs. -/
theorem Comparator.apply_mono (c : Comparator m) {v w : Nat → Nat} (h : ∀ k, v k ≤ w k) :
    ∀ k, c.apply v k ≤ c.apply w k := by
  intro k
  unfold Comparator.apply
  have h1 := h c.lo
  have h2 := h c.hi
  split
  · exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) h1, Nat.le_trans (Nat.min_le_right _ _) h2⟩
  · split
    · exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _), Nat.le_trans h2 (Nat.le_max_right _ _)⟩
    · exact h k

/-- Networks are monotone. -/
theorem Network.eval_mono (N : Network m) {v w : Nat → Nat} (h : ∀ k, v k ≤ w k) :
    ∀ k, N.eval v k ≤ N.eval w k := by
  induction N generalizing v w with
  | nil => exact h
  | cons c N ih => exact ih (c.apply_mono h)

/-- A comparator maps 0-1 vectors to 0-1 vectors. -/
theorem Comparator.apply_le_one (c : Comparator m) {v : Nat → Nat} (h : ∀ k, v k ≤ 1) :
    ∀ k, c.apply v k ≤ 1 := by
  intro k
  unfold Comparator.apply
  split
  · exact Nat.le_trans (Nat.min_le_left _ _) (h _)
  · split
    · exact Nat.max_le.mpr ⟨h _, h _⟩
    · exact h k

theorem Network.eval_le_one (N : Network m) {v : Nat → Nat} (h : ∀ k, v k ≤ 1) :
    ∀ k, N.eval v k ≤ 1 := by
  induction N generalizing v with
  | nil => exact h
  | cons c N ih => exact ih (c.apply_le_one h)

end LTP
