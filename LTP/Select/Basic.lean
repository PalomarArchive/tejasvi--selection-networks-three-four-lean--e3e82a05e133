module

public import LTP.ZeroOne

@[expose] public section

/-!
# Selection networks: definitions and basic facts

Networks are standard (`LTP.Network`): a comparator `(lo, hi)` with `lo < hi < n` puts the minimum on `lo` and the
maximum on `hi`, and inputs are vectors of natural numbers. `Selects t n N`: on every input, each value on the lines
`n - t, …, n - 1` is at least each value on the lines `0, …, n - t - 1`. A network only permutes the values on its
lines, so this says that the `t` largest inputs end on the lines `n - t, …, n - 1`, in some order (with ties, some `t`
largest). `MinSelect t n s` says that `s` is the least size of such a network: U_t(n) = s.

The 0-1 principle (`selects_of_01`) reduces the check of a selector to the inputs of 0s and 1s. A network keeps the sum
of the values on its lines (`eval_vsum`); hence a selector sends every 0-1 input with exactly `t` ones to the vector
with ones exactly on the lines `n - t, …, n - 1` (`selects_top`), which is what the lower bounds use.
-/

namespace LTP.Select

open LTP

/-- `N` selects the `t` largest of its `n` inputs: on every input, every value on the lines `n - t, …, n - 1` is at
least every value on the lines `0, …, n - t - 1`. -/
def Selects (t n : Nat) (N : Network n) : Prop :=
  ∀ v : Nat → Nat, ∀ i j : Nat, i < n - t → n - t ≤ j → j < n → N.eval v i ≤ N.eval v j

/-- `s` is the least size of a standard network that selects the `t` largest of `n` inputs: U_t(n) = s. -/
def MinSelect (t n s : Nat) : Prop :=
  (∀ N : Network n, Selects t n N → s ≤ N.length) ∧ ∃ N : Network n, Selects t n N ∧ N.length = s

/-- The 0-1 principle for selection: it is enough to check the inputs with values 0 and 1. -/
theorem selects_of_01 (t n : Nat) (N : Network n)
    (h : ∀ v : Nat → Nat, (∀ k, v k ≤ 1) → ∀ i j : Nat, i < n - t → n - t ≤ j → j < n → N.eval v i ≤ N.eval v j) :
    Selects t n N := by
  intro v i j hi hj hjn
  apply Classical.byContradiction
  intro hlt
  have hlt' : N.eval v j < N.eval v i := by omega
  let θ := N.eval v i
  have hs := h (fun k => thr θ (v k)) (fun k => by unfold thr; split <;> omega) i j hi hj hjn
  rw [eval_comp N (thr_mono θ) v] at hs
  simp only [thr] at hs
  have e1 : θ ≤ N.eval v i := Nat.le_refl _
  have e2 : ¬ θ ≤ N.eval v j := by omega
  simp [e1, e2] at hs

/-! ## The sum of the values -/

/-- The sum of the values on the lines `0, …, k - 1`. -/
def vsum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, v => vsum k v + v k

theorem vsum_congr {v w : Nat → Nat} : ∀ k, (∀ i, i < k → v i = w i) → vsum k v = vsum k w
  | 0, _ => rfl
  | k + 1, h => by
    simp only [vsum]
    rw [vsum_congr k (fun i hi => h i (by omega)), h k (by omega)]

theorem vsum_split (v : Nat → Nat) (a : Nat) : ∀ b, vsum (a + b) v = vsum a v + vsum b (fun j => v (a + j))
  | 0 => rfl
  | b + 1 => by
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [vsum]
    rw [vsum_split v a b]
    omega

theorem le_vsum (v : Nat → Nat) : ∀ k i, i < k → v i ≤ vsum k v
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, i, h => by
    simp only [vsum]
    by_cases hi : i = k
    · subst hi; omega
    · have := le_vsum v k i (by omega); omega

theorem vsum_le_one {v : Nat → Nat} (h1 : ∀ k, v k ≤ 1) : ∀ k, vsum k v ≤ k
  | 0 => Nat.le_refl _
  | k + 1 => by simp only [vsum]; have := vsum_le_one h1 k; have := h1 k; omega

theorem vsum_eq_zero {v : Nat → Nat} : ∀ k, (∀ i, i < k → v i = 0) → vsum k v = 0
  | 0, _ => rfl
  | k + 1, h => by simp only [vsum]; rw [vsum_eq_zero k (fun i hi => h i (by omega)), h k (by omega)]

theorem eq_one_of_vsum {v : Nat → Nat} (h1 : ∀ k, v k ≤ 1) : ∀ k, vsum k v = k → ∀ i, i < k → v i = 1
  | 0, _, i, h => absurd h (Nat.not_lt_zero _)
  | k + 1, h, i, hi => by
    simp only [vsum] at h
    have h2 := vsum_le_one h1 k
    have h3 := h1 k
    by_cases hik : i = k
    · subst hik; omega
    · exact eq_one_of_vsum h1 k (by omega) i (by omega)

/-- `v` with the value `x` on the line `p`. -/
def upd (v : Nat → Nat) (p x : Nat) : Nat → Nat := fun k => if k = p then x else v k

theorem upd_eq (v : Nat → Nat) (p x k : Nat) : upd v p x k = if k = p then x else v k := rfl

theorem vsum_upd (v : Nat → Nat) (p x : Nat) : ∀ k,
    vsum k (upd v p x) + (if p < k then v p else 0) = vsum k v + (if p < k then x else 0)
  | 0 => by simp [vsum]
  | k + 1 => by
    have ih := vsum_upd v p x k
    simp only [vsum]
    rw [upd_eq]
    by_cases hk : k = p
    · subst hk
      have hc : vsum k (upd v k x) = vsum k v := vsum_congr k (fun j hj => by simp [upd, Nat.ne_of_lt hj])
      simp only [Nat.lt_succ_self, ↓reduceIte]
      omega
    · by_cases hp : p < k
      · simp only [hk, hp, show p < k + 1 by omega, ↓reduceIte] at ih ⊢
        omega
      · have hp' : ¬ p < k + 1 := by omega
        simp only [hk, hp, hp', ↓reduceIte] at ih ⊢
        omega

/-- A comparator keeps the sum of the values on the lines `0, …, n - 1`. -/
theorem apply_vsum (c : Comparator n) (v : Nat → Nat) : vsum n (c.apply v) = vsum n v := by
  have hlo : c.lo < n := Nat.lt_trans c.lt c.bound
  have hne : c.lo ≠ c.hi := Nat.ne_of_lt c.lt
  have e : c.apply v = upd (upd v c.hi (max (v c.lo) (v c.hi))) c.lo (min (v c.lo) (v c.hi)) := by
    funext k
    simp only [Comparator.apply, upd]
  have h1 := vsum_upd (upd v c.hi (max (v c.lo) (v c.hi))) c.lo (min (v c.lo) (v c.hi)) n
  have h2 := vsum_upd v c.hi (max (v c.lo) (v c.hi)) n
  simp only [hlo, c.bound, ↓reduceIte] at h1 h2
  have h3 : upd v c.hi (max (v c.lo) (v c.hi)) c.lo = v c.lo := by simp [upd, hne]
  rw [h3] at h1
  rw [e]
  omega

/-- A network keeps the sum of the values on its lines. -/
theorem eval_vsum (N : Network n) (v : Nat → Nat) : vsum n (N.eval v) = vsum n v := by
  induction N generalizing v with
  | nil => rfl
  | cons c N ih => rw [Network.eval_cons, ih, apply_vsum]

/-- A selector sends every 0-1 input with exactly `t` ones to the vector with ones exactly on the lines
`n - t, …, n - 1`. -/
theorem selects_top {t n : Nat} {N : Network n} (hN : Selects t n N) (ht : t ≤ n) {v : Nat → Nat}
    (h1 : ∀ k, v k ≤ 1) (hs : vsum n v = t) : ∀ k, k < n → N.eval v k = if n - t ≤ k then 1 else 0 := by
  have hy1 := Network.eval_le_one N h1
  have hys : vsum n (N.eval v) = t := by rw [eval_vsum]; exact hs
  have hsplit := vsum_split (N.eval v) (n - t) t
  rw [show n - t + t = n by omega] at hsplit
  -- every line below `n - t` ends with 0
  have hbot : ∀ i, i < n - t → N.eval v i = 0 := by
    intro i hi
    apply Classical.byContradiction
    intro hne
    have hi1 : N.eval v i = 1 := by have := hy1 i; omega
    have htop : ∀ j, j < t → N.eval v (n - t + j) = 1 := by
      intro j hj
      have := hN v i (n - t + j) hi (by omega) (by omega)
      have := hy1 (n - t + j)
      omega
    have hT : vsum t (fun j => N.eval v (n - t + j)) = t := by
      have : ∀ k, k ≤ t → vsum k (fun j => N.eval v (n - t + j)) = k := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih => simp only [vsum]; rw [ih (by omega), htop k (by omega)]
      exact this t (Nat.le_refl _)
    have hB := le_vsum (N.eval v) (n - t) i hi
    omega
  have hB0 : vsum (n - t) (N.eval v) = 0 := vsum_eq_zero (n - t) hbot
  have hT : vsum t (fun j => N.eval v (n - t + j)) = t := by omega
  intro k hk
  by_cases hkt : n - t ≤ k
  · simp only [hkt, ↓reduceIte]
    have := eq_one_of_vsum (v := fun j => N.eval v (n - t + j)) (fun j => hy1 _) t hT (k - (n - t)) (by omega)
    simpa [show n - t + (k - (n - t)) = k by omega] using this
  · simp only [hkt, ↓reduceIte]
    exact hbot k (by omega)

end LTP.Select
