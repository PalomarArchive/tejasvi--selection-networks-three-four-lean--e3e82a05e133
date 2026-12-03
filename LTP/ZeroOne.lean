module

public import LTP.Potential

@[expose] public section

/-!
# A 0-1 principle for merging, and the grid inputs suffice

* Monotone maps `φ : Nat → Nat` commute with `min`, `max`, hence with every comparator network.
* 0-1 principle: a network that sorts every 0-1 two-chain input merges every natural-number two-chain input
  (threshold maps `x ↦ [θ ≤ x]`).
* A 0-1 two-chain input agrees on the channels `< a + b` with some grid input `u a b i j`, and networks only read
  those channels; so it suffices to check the `(a+1)(b+1)` grid inputs, which `native_decide` can do.
-/

namespace LTP

def Monotone' (φ : Nat → Nat) : Prop := ∀ x y, x ≤ y → φ x ≤ φ y

theorem mono_min {φ : Nat → Nat} (hφ : Monotone' φ) (x y : Nat) : φ (min x y) = min (φ x) (φ y) := by
  rcases Nat.le_total x y with h | h
  · rw [Nat.min_eq_left h, Nat.min_eq_left (hφ x y h)]
  · rw [Nat.min_eq_right h, Nat.min_eq_right (hφ y x h)]

theorem mono_max {φ : Nat → Nat} (hφ : Monotone' φ) (x y : Nat) : φ (max x y) = max (φ x) (φ y) := by
  rcases Nat.le_total x y with h | h
  · rw [Nat.max_eq_right h, Nat.max_eq_right (hφ x y h)]
  · rw [Nat.max_eq_left h, Nat.max_eq_left (hφ y x h)]

theorem apply_comp (c : Comparator m) {φ : Nat → Nat} (hφ : Monotone' φ) (v : Nat → Nat) :
    c.apply (fun k => φ (v k)) = fun k => φ (c.apply v k) := by
  funext k
  unfold Comparator.apply
  split
  · exact (mono_min hφ _ _).symm
  · split
    · exact (mono_max hφ _ _).symm
    · rfl

theorem eval_comp (N : Network m) {φ : Nat → Nat} (hφ : Monotone' φ) (v : Nat → Nat) :
    N.eval (fun k => φ (v k)) = fun k => φ (N.eval v k) := by
  induction N generalizing v with
  | nil => rfl
  | cons c N ih => rw [Network.eval_cons, apply_comp c hφ v, ih]; rfl

def thr (θ : Nat) : Nat → Nat := fun x => if θ ≤ x then 1 else 0

theorem thr_mono (θ : Nat) : Monotone' (thr θ) := by
  intro x y h; unfold thr; split <;> split <;> omega

theorem twoChain_comp {a b : Nat} {v : Nat → Nat} (hv : TwoChain a b v) {φ : Nat → Nat} (hφ : Monotone' φ) :
    TwoChain a b (fun k => φ (v k)) :=
  ⟨fun i j h1 h2 => hφ _ _ (hv.1 i j h1 h2), fun i j h1 h2 h3 => hφ _ _ (hv.2 i j h1 h2 h3)⟩

/-- The 0-1 principle for merging networks. -/
theorem merges_of_01 {a b : Nat} (N : Network (a + b))
    (h : ∀ v : Nat → Nat, TwoChain a b v → (∀ k, v k ≤ 1) → Sorted (a + b) (N.eval v)) : Merges a b N := by
  intro v hv i j hij hj
  apply Classical.byContradiction
  intro hlt
  have hlt' : N.eval v j < N.eval v i := by omega
  let θ := N.eval v i
  have hs := h (fun k => thr θ (v k)) (twoChain_comp hv (thr_mono θ)) (fun k => by unfold thr; split <;> omega)
    i j hij hj
  rw [eval_comp N (thr_mono θ) v] at hs
  simp only [thr] at hs
  have e1 : θ ≤ N.eval v i := Nat.le_refl _
  have e2 : ¬ θ ≤ N.eval v j := by omega
  simp [e1, e2] at hs

/-- Networks only read the channels `< m`. -/
theorem eval_congr (N : Network m) {v w : Nat → Nat} (h : ∀ k, k < m → v k = w k) :
    ∀ k, k < m → N.eval v k = N.eval w k := by
  induction N generalizing v w with
  | nil => exact h
  | cons c N ih =>
    intro k hk
    simp only [Network.eval_cons]
    refine ih ?_ k hk
    intro k hk
    unfold Comparator.apply
    rw [h c.lo (Nat.lt_trans c.lt c.bound), h c.hi c.bound, h k hk]

/-- A 0-1 two-chain input agrees with a grid input on the channels `< a + b`. -/
theorem grid_of_01 {a b : Nat} {v : Nat → Nat} (hv : TwoChain a b v) (h1 : ∀ k, v k ≤ 1) :
    ∃ i j, i ≤ a ∧ j ≤ b ∧ ∀ k, k < a + b → v k = u a b i j k := by
  let w : Nat → Nat := fun k => v (a + k)
  have hA : Sorted a v := fun i j hij hj => hv.1 i j hij hj
  have hB : Sorted b w := fun i j hij hj => hv.2 (a + i) (a + j) (by omega) (by omega) (by omega)
  have hle : ∀ f : Nat → Nat, (∀ k, f k ≤ 1) → ∀ m, rsum m (fun k => (f k : Int)) ≤ (m : Int) := by
    intro f hf m
    induction m with
    | zero => simp [rsum]
    | succ m ih => rw [rsum_succ]; have := hf m; omega
  let i := (rsum a (fun k => (v k : Int))).toNat
  let j := (rsum b (fun k => (w k : Int))).toNat
  have hi : i ≤ a := by have := hle v h1 a; omega
  have hj : j ≤ b := by have := hle w (fun k => h1 (a + k)) b; omega
  refine ⟨i, j, hi, hj, fun k hk => ?_⟩
  unfold u
  by_cases hka : k < a
  · rw [ite_eq_left hka, sorted01_value a v hA h1 k hka]
    split <;> split <;> omega
  · rw [ite_eq_right hka, ite_eq_left hk]
    have hk' : k = a + (k - a) := by omega
    have hw := sorted01_value b w hB (fun k => h1 (a + k)) (k - a) (by omega)
    have : v k = w (k - a) := by simp only [w]; rw [← hk']
    rw [this, hw]
    split <;> split <;> omega

/-- Checking the grid inputs suffices. -/
theorem merges_of_grid {a b : Nat} (N : Network (a + b))
    (h : ∀ i j, i ≤ a → j ≤ b → Sorted (a + b) (N.eval (u a b i j))) : Merges a b N := by
  apply merges_of_01
  intro v hv h1 x y hxy hy
  obtain ⟨i, j, hi, hj, hvu⟩ := grid_of_01 hv h1
  have hc := eval_congr N hvu
  rw [hc x (by omega), hc y hy]
  exact h i j hi hj x y hxy hy

/-- Decidable sortedness on the channels `< m` (adjacent pairs). -/
def sortedB (m : Nat) (v : Nat → Nat) : Bool := (List.range m).all (fun k => k + 1 ≥ m || decide (v k ≤ v (k + 1)))

theorem sorted_of_sortedB {m : Nat} {v : Nat → Nat} (h : sortedB m v = true) : Sorted m v := by
  have hadj : ∀ k, k + 1 < m → v k ≤ v (k + 1) := by
    intro k hk
    have := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, decide_eq_true_eq, ge_iff_le] at this
    rcases this with h' | h'
    · omega
    · exact h'
  intro i j hij hj
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ j ih =>
    by_cases hi : i = j + 1
    · subst hi; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega) (by omega)) (hadj j (by omega))

/-- The decidable grid check. -/
def mergesGrid (a b : Nat) (N : Network (a + b)) : Bool :=
  (List.range (a + 1)).all (fun i => (List.range (b + 1)).all (fun j => sortedB (a + b) (N.eval (u a b i j))))

theorem merges_of_mergesGrid {a b : Nat} {N : Network (a + b)} (h : mergesGrid a b N = true) : Merges a b N := by
  apply merges_of_grid
  intro i j hi hj
  have h1 := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr (by omega))
  exact sorted_of_sortedB h2

end LTP
