module

public import LTP.Select.Step

@[expose] public section

/-!
# Alekseev's bound plus one

With k = ⌈lg(t + 1)⌉, that is t + 1 ≤ 2^k and 2^(k-1) < t + 1 (written 2^k < 2 (t + 1)), every network that selects
the t largest of n inputs, t ≥ 3 and n ≥ t + 1, has at least (n - t) k + 1 comparators (`select_lower_alek_succ`, one
more than Alekseev's bound). For t = 4 (k = 3) this gives U_4(n) ≥ 3n - 11 for n ≥ 5 (`U4_lower_3n_sub_11`).

The proof follows the 0-1 inputs. For a map `F` from inputs to vectors (the network up to some comparator), a line `l`
is hit at level `s` (`Hit`) if it holds 1 on some 0-1 input with at most `s` ones on the lines `0, …, n - 1`, and dark
at level `s` otherwise. The potential `pot` adds up the numbers of dark lines at the levels 1, 2, 4, …, 2^(k-1).

* No line is dark before the first comparator (`pot_id`). At the end the lines `0, …, n - t - 1` are dark at every
  level up to t (`one_on_top`), and 2^(k-1) ≤ t, so the potential is at least (n - t) k (`pot_end`).
* A comparator changes only its two lines: the line of the maximum becomes the "or" of the two, the line of the minimum
  their "and". At a level s the number of dark lines grows, by one, exactly when both lines are hit at s and their
  "and" is dark at s (`dark_step`). Then the union of the two inputs, with at most 2s ones, hits the "and" at every
  level from 2s on. The levels are powers of two, so at most one level grows: the potential grows by at most one per
  comparator (`gain_sum_le_one`).
* A line is special if it is dark at level 1 and hit at level 3 (`Spec`). The first comparator makes one, its "and"
  line (`spec_first`). A comparator that meets a special line and adds one to the potential leaves a special line
  (`spec_step`). A special line at the end is not one of the lines `0, …, n - t - 1`, which are dark at level t ≥ 3,
  so it is one more dark line at level 1 (`dark_end_spec`). Hence either some comparator adds nothing to the potential
  or the potential at the end is at least (n - t) k + 1 (`pot_main`); either way the network has at least
  (n - t) k + 1 comparators.
-/

namespace LTP.Select

open LTP

namespace Alek

open Classical

/-- `F` is monotone. -/
def VMono (F : (Nat → Nat) → Nat → Nat) : Prop := ∀ x y : Nat → Nat, (∀ i, x i ≤ y i) → ∀ i, F x i ≤ F y i

/-- `F` sends 0-1 vectors to 0-1 vectors. -/
def V01 (F : (Nat → Nat) → Nat → Nat) : Prop := ∀ x : Nat → Nat, (∀ i, x i ≤ 1) → ∀ i, F x i ≤ 1

/-- Line `l` of `F` is hit at level `s`: it holds 1 on some 0-1 input with at most `s` ones on the lines
`0, …, n - 1`. -/
def Hit (n : Nat) (F : (Nat → Nat) → Nat → Nat) (l s : Nat) : Prop :=
  ∃ x : Nat → Nat, (∀ i, x i ≤ 1) ∧ vsum n x ≤ s ∧ F x l = 1

/-- The number of lines `l < n` that are dark at level `s` (not hit at level `s`). -/
noncomputable def dark (n : Nat) (F : (Nat → Nat) → Nat → Nat) (s : Nat) : Nat :=
  vsum n (fun l => if Hit n F l s then 0 else 1)

/-- The potential: the numbers of dark lines at the levels `1, 2, …, 2 ^ (k - 1)`, added up. -/
noncomputable def pot (n k : Nat) (F : (Nat → Nat) → Nat → Nat) : Nat := vsum k (fun j => dark n F (2 ^ j))

/-- `F` has a special line: a line `l < n` that is dark at level 1 and hit at level 3. -/
def Spec (n : Nat) (F : (Nat → Nat) → Nat → Nat) : Prop := ∃ l, l < n ∧ ¬ Hit n F l 1 ∧ Hit n F l 3

/-- 1 if `F` has a special line, else 0. -/
noncomputable def spec (n : Nat) (F : (Nat → Nat) → Nat → Nat) : Nat := if Spec n F then 1 else 0

/-- 1 if the comparator `c` adds a dark line at level `s`: both its lines are hit at `s` and their "and" is dark at
`s`. -/
noncomputable def gain {n : Nat} (c : Comparator n) (F : (Nat → Nat) → Nat → Nat) (s : Nat) : Nat :=
  if Hit n F c.lo s ∧ Hit n F c.hi s ∧ ¬ Hit n (fun x => c.apply (F x)) c.lo s then 1 else 0

/-! ## Sums -/

theorem vsum_add (f g : Nat → Nat) : ∀ k, vsum k (fun j => f j + g j) = vsum k f + vsum k g
  | 0 => rfl
  | k + 1 => by simp only [vsum]; rw [vsum_add f g k]; omega

theorem vsum_max_le (x y : Nat → Nat) : ∀ k, vsum k (fun i => max (x i) (y i)) ≤ vsum k x + vsum k y
  | 0 => Nat.le_refl _
  | k + 1 => by
    simp only [vsum]
    have := vsum_max_le x y k
    have : max (x k) (y k) ≤ x k + y k := Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
    omega

/-- Two functions that agree off the lines `a` and `b`. -/
theorem vsum_two {f g : Nat → Nat} {a b n : Nat} (hab : a ≠ b) (ha : a < n) (hb : b < n)
    (h : ∀ l, l ≠ a → l ≠ b → f l = g l) : vsum n f + g a + g b = vsum n g + f a + f b := by
  have e : f = upd (upd g b (f b)) a (f a) := by
    funext l
    rw [upd_eq, upd_eq]
    by_cases h1 : l = a
    · rw [ite_eq_left h1, h1]
    · rw [ite_eq_right h1]
      by_cases h2 : l = b
      · rw [ite_eq_left h2, h2]
      · rw [ite_eq_right h2, h l h1 h2]
  have h1 := vsum_upd (upd g b (f b)) a (f a) n
  have h2 := vsum_upd g b (f b) n
  simp only [ha, hb, ↓reduceIte] at h1 h2
  have h3 : upd g b (f b) a = g a := by rw [upd_eq, ite_eq_right hab]
  rw [h3, ← e] at h1
  omega

theorem two_le_vsum (x : Nat → Nat) {a b n : Nat} (hab : a < b) (hb : b < n) : x a + x b ≤ vsum n x := by
  have h1 := le_vsum x b a hab
  have h2 := vsum_split x (b + 1) (n - (b + 1))
  rw [show b + 1 + (n - (b + 1)) = n by omega] at h2
  have h3 : vsum (b + 1) x = vsum b x + x b := rfl
  omega

theorem vsum_ge {f : Nat → Nat} {m n : Nat} (hmn : m ≤ n) (hb : ∀ j, j < m → f j = 1) : m ≤ vsum n f := by
  have hsplit := vsum_split f m (n - m)
  rw [show m + (n - m) = n by omega] at hsplit
  have h1 := vsum_const_one m hb
  omega

theorem vsum_ge_succ {f : Nat → Nat} {m n l : Nat} (hmn : m ≤ n) (hb : ∀ j, j < m → f j = 1) (hml : m ≤ l)
    (hl : l < n) (hfl : f l = 1) : m + 1 ≤ vsum n f := by
  have hsplit := vsum_split f m (n - m)
  rw [show m + (n - m) = n by omega] at hsplit
  have h1 := vsum_const_one m hb
  have h2 := le_vsum (fun j => f (m + j)) (n - m) (l - m) (by omega)
  have h3 : f (m + (l - m)) = 1 := by rw [show m + (l - m) = l by omega]; exact hfl
  omega

theorem vsum_lower {f : Nat → Nat} {m e : Nat} (h0 : m + e ≤ f 0) :
    ∀ k, (∀ j, j < k + 1 → m ≤ f j) → m * (k + 1) + e ≤ vsum (k + 1) f
  | 0, _ => by simp only [vsum]; omega
  | k + 1, hf => by
    have ih := vsum_lower h0 k (fun j hj => hf j (by omega))
    have e1 : m * (k + 1 + 1) = m * (k + 1) + m := by rw [Nat.mul_add m (k + 1) 1]; omega
    have := hf (k + 1) (by omega)
    show m * (k + 1 + 1) + e ≤ vsum (k + 1) f + f (k + 1)
    omega

/-- A sum of values at most 1 in which no two values are 1 is at most 1. -/
theorem vsum_le_one_of_excl {f : Nat → Nat} (h1 : ∀ j, f j ≤ 1) (h2 : ∀ i j, i < j → f i = 1 → f j = 0) :
    ∀ k, vsum k f ≤ 1
  | 0 => Nat.zero_le _
  | k + 1 => by
    simp only [vsum]
    by_cases hk : f k = 1
    · have h0 : vsum k f = 0 := vsum_eq_zero k (fun i hi => by
        have e1 := h1 i
        rcases Nat.lt_or_ge (f i) 1 with h | h
        · omega
        · have := h2 i k hi (by omega); omega)
      omega
    · have := vsum_le_one_of_excl h1 h2 k
      have := h1 k
      omega

/-! ## One comparator -/

theorem apply_lo {n : Nat} (c : Comparator n) (v : Nat → Nat) : c.apply v c.lo = min (v c.lo) (v c.hi) := by
  simp [Comparator.apply]

theorem apply_hi {n : Nat} (c : Comparator n) (v : Nat → Nat) : c.apply v c.hi = max (v c.lo) (v c.hi) := by
  have h : c.hi ≠ c.lo := by have := c.lt; omega
  simp [Comparator.apply, h]

theorem apply_other {n : Nat} (c : Comparator n) (v : Nat → Nat) {l : Nat} (h1 : l ≠ c.lo) (h2 : l ≠ c.hi) :
    c.apply v l = v l := by
  simp [Comparator.apply, h1, h2]

theorem hit_mono {n : Nat} {F : (Nat → Nat) → Nat → Nat} {l s s' : Nat} (h : Hit n F l s) (hs : s ≤ s') :
    Hit n F l s' := by
  obtain ⟨x, h1, h2, h3⟩ := h
  exact ⟨x, h1, Nat.le_trans h2 hs, h3⟩

theorem hit_other {n : Nat} (c : Comparator n) (F : (Nat → Nat) → Nat → Nat) {l s : Nat} (h1 : l ≠ c.lo)
    (h2 : l ≠ c.hi) : Hit n (fun x => c.apply (F x)) l s ↔ Hit n F l s := by
  constructor
  · rintro ⟨x, hx1, hx2, hx3⟩
    have e : c.apply (F x) l = 1 := hx3
    rw [apply_other c _ h1 h2] at e
    exact ⟨x, hx1, hx2, e⟩
  · rintro ⟨x, hx1, hx2, hx3⟩
    refine ⟨x, hx1, hx2, ?_⟩
    show c.apply (F x) l = 1
    rw [apply_other c _ h1 h2]
    exact hx3

/-- The line of the maximum is the "or" of the two lines. -/
theorem hit_hi {n : Nat} (c : Comparator n) {F : (Nat → Nat) → Nat → Nat} (hF : V01 F) (s : Nat) :
    Hit n (fun x => c.apply (F x)) c.hi s ↔ Hit n F c.lo s ∨ Hit n F c.hi s := by
  constructor
  · rintro ⟨x, hx1, hx2, hx3⟩
    have e : c.apply (F x) c.hi = 1 := hx3
    rw [apply_hi] at e
    have e1 := hF x hx1 c.lo
    have e2 := hF x hx1 c.hi
    by_cases h : F x c.lo = 1
    · exact Or.inl ⟨x, hx1, hx2, h⟩
    · exact Or.inr ⟨x, hx1, hx2, by omega⟩
  · rintro (⟨x, hx1, hx2, hx3⟩ | ⟨x, hx1, hx2, hx3⟩)
    · refine ⟨x, hx1, hx2, ?_⟩
      show c.apply (F x) c.hi = 1
      rw [apply_hi]
      have e2 := hF x hx1 c.hi
      omega
    · refine ⟨x, hx1, hx2, ?_⟩
      show c.apply (F x) c.hi = 1
      rw [apply_hi]
      have e1 := hF x hx1 c.lo
      omega

/-- The line of the minimum is the "and" of the two lines. -/
theorem hit_lo {n : Nat} (c : Comparator n) {F : (Nat → Nat) → Nat → Nat} (hF : V01 F) {s : Nat}
    (h : Hit n (fun x => c.apply (F x)) c.lo s) : Hit n F c.lo s ∧ Hit n F c.hi s := by
  obtain ⟨x, hx1, hx2, hx3⟩ := h
  have e : c.apply (F x) c.lo = 1 := hx3
  rw [apply_lo] at e
  have e1 := hF x hx1 c.lo
  have e2 := hF x hx1 c.hi
  exact ⟨⟨x, hx1, hx2, by omega⟩, ⟨x, hx1, hx2, by omega⟩⟩

/-- The union of an input that hits the line `lo` and an input that hits the line `hi` hits their "and". -/
theorem hit_union {n : Nat} (c : Comparator n) {F : (Nat → Nat) → Nat → Nat} (hM : VMono F) (hF : V01 F)
    {a b : Nat} (ha : Hit n F c.lo a) (hb : Hit n F c.hi b) : Hit n (fun x => c.apply (F x)) c.lo (a + b) := by
  obtain ⟨x, hx1, hx2, hx3⟩ := ha
  obtain ⟨y, hy1, hy2, hy3⟩ := hb
  have hz1 : ∀ i, max (x i) (y i) ≤ 1 := fun i => Nat.max_le.mpr ⟨hx1 i, hy1 i⟩
  refine ⟨fun i => max (x i) (y i), hz1, Nat.le_trans (vsum_max_le x y n) (by omega), ?_⟩
  show c.apply (F (fun i => max (x i) (y i))) c.lo = 1
  rw [apply_lo]
  have e1 := hM x (fun i => max (x i) (y i)) (fun i => Nat.le_max_left _ _) c.lo
  have e2 := hM y (fun i => max (x i) (y i)) (fun i => Nat.le_max_right _ _) c.hi
  have e3 := hF (fun i => max (x i) (y i)) hz1 c.lo
  have e4 := hF (fun i => max (x i) (y i)) hz1 c.hi
  omega

theorem ite_arith {P Q P' Q' : Prop} (hQ' : Q' ↔ P ∨ Q) (hP' : P' → P ∧ Q) :
    (if P' then 0 else 1) + (if Q' then 0 else 1) =
      (if P then 0 else 1) + (if Q then 0 else 1) + (if P ∧ Q ∧ ¬ P' then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases h : P' <;> simp_all

/-- At each level a comparator adds `gain` dark lines. -/
theorem dark_step {n : Nat} (c : Comparator n) {F : (Nat → Nat) → Nat → Nat} (hF : V01 F) (s : Nat) :
    dark n (fun x => c.apply (F x)) s = dark n F s + gain c F s := by
  have hlo : c.lo < n := Nat.lt_trans c.lt c.bound
  have hne : c.lo ≠ c.hi := Nat.ne_of_lt c.lt
  have e := vsum_two (f := fun l => if Hit n (fun x => c.apply (F x)) l s then 0 else 1)
    (g := fun l => if Hit n F l s then 0 else 1) hne hlo c.bound
    (fun l h1 h2 => by simp only [hit_other c F h1 h2])
  have key := ite_arith (hit_hi c hF s) (hit_lo c hF)
  unfold dark gain
  omega

theorem pot_step {n : Nat} (c : Comparator n) {F : (Nat → Nat) → Nat → Nat} (hF : V01 F) (k : Nat) :
    pot n k (fun x => c.apply (F x)) = pot n k F + vsum k (fun j => gain c F (2 ^ j)) := by
  unfold pot
  rw [← vsum_add]
  exact vsum_congr k (fun j _ => dark_step c hF (2 ^ j))

theorem gain_le_one {n : Nat} (c : Comparator n) (F : (Nat → Nat) → Nat → Nat) (s : Nat) : gain c F s ≤ 1 := by
  unfold gain; split <;> omega

theorem gain_eq_zero_of_hit {n : Nat} (c : Comparator n) (F : (Nat → Nat) → Nat → Nat) {s : Nat}
    (h : Hit n (fun x => c.apply (F x)) c.lo s) : gain c F s = 0 := by
  unfold gain; rw [ite_eq_right (fun h' => h'.2.2 h)]

theorem gain_eq_zero_of_lo {n : Nat} (c : Comparator n) (F : (Nat → Nat) → Nat → Nat) {s : Nat}
    (h : ¬ Hit n F c.lo s) : gain c F s = 0 := by
  unfold gain; rw [ite_eq_right (fun h' => h h'.1)]

theorem gain_eq_zero_of_hi {n : Nat} (c : Comparator n) (F : (Nat → Nat) → Nat → Nat) {s : Nat}
    (h : ¬ Hit n F c.hi s) : gain c F s = 0 := by
  unfold gain; rw [ite_eq_right (fun h' => h h'.2.1)]

/-- A gain at level `s` rules out a gain at every level from `2 s` on. -/
theorem gain_excl {n : Nat} (c : Comparator n) {F : (Nat → Nat) → Nat → Nat} (hM : VMono F) (hF : V01 F)
    {s s' : Nat} (h1 : gain c F s = 1) (hs : 2 * s ≤ s') : gain c F s' = 0 := by
  unfold gain at h1
  by_cases h : Hit n F c.lo s ∧ Hit n F c.hi s ∧ ¬ Hit n (fun x => c.apply (F x)) c.lo s
  · exact gain_eq_zero_of_hit c F (hit_mono (hit_union c hM hF h.1 h.2.1) (by omega))
  · rw [ite_eq_right h] at h1; exact absurd h1 (by decide)

/-- A comparator adds at most one to the potential. -/
theorem gain_sum_le_one {n : Nat} (c : Comparator n) {F : (Nat → Nat) → Nat → Nat} (hM : VMono F) (hF : V01 F)
    (k : Nat) : vsum k (fun j => gain c F (2 ^ j)) ≤ 1 :=
  vsum_le_one_of_excl (fun j => gain_le_one c F _) (fun i j hij h => gain_excl c hM hF h (by
    have := Nat.pow_le_pow_right (show 2 > 0 by decide) (show i + 1 ≤ j by omega)
    rw [Nat.pow_succ] at this
    omega)) k

/-- A comparator that adds one to the potential of a map with a special line leaves a special line. -/
theorem spec_step {n : Nat} (c : Comparator n) {F : (Nat → Nat) → Nat → Nat} (hM : VMono F) (hF : V01 F)
    (hS : Spec n F) (k : Nat) :
    vsum k (fun j => gain c F (2 ^ j)) = 0 ∨ Spec n (fun x => c.apply (F x)) := by
  obtain ⟨l, hl, h1, h3⟩ := hS
  have hlo : c.lo < n := Nat.lt_trans c.lt c.bound
  -- if a line of `c` is dark at level 1 and the "and" is hit at level 4, only the level 2 can gain
  have zero_off : (¬ Hit n F c.lo 1 ∨ ¬ Hit n F c.hi 1) → Hit n (fun x => c.apply (F x)) c.lo 4 →
      ¬ (Hit n F c.lo 2 ∧ Hit n F c.hi 2 ∧ ¬ Hit n (fun x => c.apply (F x)) c.lo 2) →
      vsum k (fun j => gain c F (2 ^ j)) = 0 := by
    intro hd h4 h2
    apply vsum_eq_zero
    intro j _
    match j with
    | 0 =>
      show gain c F 1 = 0
      rcases hd with hd | hd
      · exact gain_eq_zero_of_lo c F hd
      · exact gain_eq_zero_of_hi c F hd
    | 1 =>
      show gain c F 2 = 0
      unfold gain
      rw [ite_eq_right h2]
    | j + 2 =>
      show gain c F (2 ^ (j + 2)) = 0
      exact gain_eq_zero_of_hit c F (hit_mono h4 (by
        have h := Nat.pow_le_pow_right (show 2 > 0 by decide) (show 2 ≤ j + 2 by omega)
        exact h))
  by_cases hll : l = c.lo
  · subst hll
    by_cases hm : Hit n F c.hi 1
    · by_cases g2 : Hit n F c.lo 2 ∧ Hit n F c.hi 2 ∧ ¬ Hit n (fun x => c.apply (F x)) c.lo 2
      · exact Or.inr ⟨c.lo, hlo, fun h => g2.2.2 (hit_mono h (by decide)), hit_union c hM hF g2.1 hm⟩
      · exact Or.inl (zero_off (Or.inl h1) (hit_union c hM hF h3 hm) g2)
    · refine Or.inr ⟨c.hi, c.bound, ?_, (hit_hi c hF 3).mpr (Or.inl h3)⟩
      rw [hit_hi c hF 1]
      intro h
      rcases h with h | h
      · exact h1 h
      · exact hm h
  · by_cases hlh : l = c.hi
    · subst hlh
      by_cases hm : Hit n F c.lo 1
      · by_cases g2 : Hit n F c.lo 2 ∧ Hit n F c.hi 2 ∧ ¬ Hit n (fun x => c.apply (F x)) c.lo 2
        · exact Or.inr ⟨c.lo, hlo, fun h => g2.2.2 (hit_mono h (by decide)), hit_union c hM hF hm g2.2.1⟩
        · exact Or.inl (zero_off (Or.inr h1) (hit_union c hM hF hm h3) g2)
      · refine Or.inr ⟨c.hi, c.bound, ?_, (hit_hi c hF 3).mpr (Or.inr h3)⟩
        rw [hit_hi c hF 1]
        intro h
        rcases h with h | h
        · exact hm h
        · exact h1 h
    · exact Or.inr ⟨l, hl, by rw [hit_other c F hll hlh]; exact h1, by rw [hit_other c F hll hlh]; exact h3⟩

theorem spec_le_one (n : Nat) (F : (Nat → Nat) → Nat → Nat) : spec n F ≤ 1 := by
  unfold spec; split <;> omega

/-! ## The whole network -/

/-- Along a network the potential grows by at most its size; one more if a special line is lost. -/
theorem pot_main {n : Nat} (k : Nat) : ∀ (N : Network n) (F : (Nat → Nat) → Nat → Nat), VMono F → V01 F →
    pot n k (fun x => Network.eval N (F x)) + spec n F ≤ pot n k F + N.length + spec n (fun x => Network.eval N (F x))
  | [], F, _, _ => by
    show pot n k F + spec n F ≤ pot n k F + 0 + spec n F
    omega
  | c :: N, F, hM, hF => by
    have hM1 : VMono (fun x => c.apply (F x)) := fun x y h => c.apply_mono (hM x y h)
    have hF1 : V01 (fun x => c.apply (F x)) := fun x h => c.apply_le_one (hF x h)
    have ih : pot n k (fun x => Network.eval N (c.apply (F x))) + spec n (fun x => c.apply (F x)) ≤
        pot n k (fun x => c.apply (F x)) + N.length + spec n (fun x => Network.eval N (c.apply (F x))) :=
      pot_main k N (fun x => c.apply (F x)) hM1 hF1
    have hstep := pot_step c hF k
    have hg := gain_sum_le_one c hM hF k
    have key : vsum k (fun j => gain c F (2 ^ j)) + spec n F ≤ 1 + spec n (fun x => c.apply (F x)) := by
      unfold spec
      by_cases hS : Spec n F
      · rcases spec_step c hM hF hS k with h | h
        · rw [ite_eq_left hS]; omega
        · rw [ite_eq_left hS, ite_eq_left h]; omega
      · rw [ite_eq_right hS]; omega
    show pot n k (fun x => Network.eval N (c.apply (F x))) + spec n F ≤
      pot n k F + (N.length + 1) + spec n (fun x => Network.eval N (c.apply (F x)))
    omega

theorem pot_id (n k : Nat) : pot n k (fun x => x) = 0 := by
  unfold pot
  apply vsum_eq_zero
  intro j _
  show dark n (fun x => x) (2 ^ j) = 0
  unfold dark
  apply vsum_eq_zero
  intro l hl
  show (if Hit n (fun x => x) l (2 ^ j) then 0 else 1) = 0
  rw [ite_eq_left]
  refine ⟨fun i => if i = l then 1 else 0, fun i => by show (if i = l then 1 else 0) ≤ 1; split <;> omega, ?_, ?_⟩
  · rw [vsum_ind, ite_eq_left hl]
    exact Nat.two_pow_pos j
  · show (if l = l then 1 else 0) = 1
    simp

/-- The first comparator makes a special line: its "and" line. -/
theorem spec_first {n : Nat} (c : Comparator n) : spec n (fun x => c.apply x) = 1 := by
  unfold spec
  rw [ite_eq_left]
  refine ⟨c.lo, Nat.lt_trans c.lt c.bound, ?_, ?_⟩
  · rintro ⟨x, hx1, hx2, hx3⟩
    have e : c.apply x c.lo = 1 := hx3
    rw [apply_lo] at e
    have := two_le_vsum x c.lt c.bound
    have := hx1 c.lo
    have := hx1 c.hi
    omega
  · refine ⟨fun i => if i = c.lo ∨ i = c.hi then 1 else 0,
      fun i => by show (if i = c.lo ∨ i = c.hi then 1 else 0) ≤ 1; split <;> omega, ?_, ?_⟩
    · rw [vsum_pair _ _ (Nat.ne_of_lt c.lt), ite_eq_left (Nat.lt_trans c.lt c.bound), ite_eq_left c.bound]
      decide
    · show c.apply (fun i => if i = c.lo ∨ i = c.hi then 1 else 0) c.lo = 1
      rw [apply_lo]
      simp

theorem pot_first {n : Nat} (c : Comparator n) (k : Nat) : pot n k (fun x => c.apply x) ≤ 1 := by
  have h : pot n k (fun x => c.apply x) = pot n k (fun x => x) + vsum k (fun j => gain c (fun x => x) (2 ^ j)) :=
    pot_step c (F := fun x => x) (fun x h => h) k
  have h0 := pot_id n k
  have hg := gain_sum_le_one c (F := fun x => x) (fun x y h => h) (fun x h => h) k
  omega

/-! ## The end of a selector -/

theorem dark_end {t n : Nat} {N : Network n} (hN : Selects t n N) (htn : t ≤ n) {s : Nat} (hs : s ≤ t) :
    n - t ≤ dark n (fun x => Network.eval N x) s := by
  unfold dark
  apply vsum_ge (by omega)
  intro l hl
  show (if Hit n (fun x => Network.eval N x) l s then 0 else 1) = 1
  rw [ite_eq_right]
  rintro ⟨x, hx1, hx2, hx3⟩
  have := one_on_top hN htn hx1 (Nat.le_trans hx2 hs) (by omega) hx3
  omega

theorem dark_end_spec {t n : Nat} {N : Network n} (hN : Selects t n N) (htn : t ≤ n) (ht : 3 ≤ t) :
    n - t + spec n (fun x => Network.eval N x) ≤ dark n (fun x => Network.eval N x) 1 := by
  have hb : ∀ l, l < n - t → (if Hit n (fun x => Network.eval N x) l 1 then 0 else 1) = 1 := fun l hl => by
    rw [ite_eq_right]
    rintro ⟨x, hx1, hx2, hx3⟩
    have := one_on_top hN htn hx1 (by omega) (by omega) hx3
    omega
  unfold spec
  by_cases hS : Spec n (fun x => Network.eval N x)
  · rw [ite_eq_left hS]
    obtain ⟨l, hl, h1, h3⟩ := hS
    have hlt : n - t ≤ l := by
      obtain ⟨x, hx1, hx2, hx3⟩ := h3
      exact one_on_top hN htn hx1 (by omega) hl hx3
    unfold dark
    exact vsum_ge_succ (by omega) hb hlt hl (by rw [ite_eq_right h1])
  · rw [ite_eq_right hS, Nat.add_zero]
    exact dark_end hN htn (by omega)

theorem pot_end {t n k : Nat} (ht : 3 ≤ t) (htn : t ≤ n) (hk2 : 2 ^ (k + 1) < 2 * (t + 1)) {N : Network n}
    (hN : Selects t n N) :
    (n - t) * (k + 1) + spec n (fun x => Network.eval N x) ≤ pot n (k + 1) (fun x => Network.eval N x) := by
  unfold pot
  refine vsum_lower (f := fun j => dark n (fun x => Network.eval N x) (2 ^ j)) (dark_end_spec hN htn ht) k ?_
  intro j hj
  apply dark_end hN htn
  have h1 := Nat.pow_le_pow_right (show 2 > 0 by decide) (show j + 1 ≤ k + 1 by omega)
  rw [Nat.pow_succ] at h1
  omega

end Alek

/-- Alekseev's bound plus one: for t ≥ 3, n ≥ t + 1 and k = ⌈lg(t + 1)⌉, a network that selects the t largest of n
inputs has at least (n - t) k + 1 comparators. -/
theorem select_lower_alek_succ (t n k : Nat) (ht : 3 ≤ t) (hn : t + 1 ≤ n) (hk1 : t + 1 ≤ 2 ^ k)
    (hk2 : 2 ^ k < 2 * (t + 1)) (N : Network n) (hN : Selects t n N) : (n - t) * k + 1 ≤ N.length := by
  have htn : t ≤ n := by omega
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
    cases k with
    | zero => rw [Nat.pow_zero] at hk1; omega
    | succ k => exact ⟨k, rfl⟩
  have hend := Alek.pot_end ht htn hk2 hN
  have hpos : 1 ≤ (n - t) * (k' + 1) := Nat.mul_pos (by omega) (Nat.succ_pos k')
  cases N with
  | nil =>
    have h0 : Alek.pot n (k' + 1) (fun x => Network.eval ([] : Network n) x) = 0 := Alek.pot_id n (k' + 1)
    omega
  | cons c N' =>
    have hM1 : Alek.VMono (fun x => c.apply x) := fun x y h => c.apply_mono h
    have hF1 : Alek.V01 (fun x => c.apply x) := fun x h => c.apply_le_one h
    have hG : Alek.pot n (k' + 1) (fun x => Network.eval N' (c.apply x)) + Alek.spec n (fun x => c.apply x) ≤
        Alek.pot n (k' + 1) (fun x => c.apply x) + N'.length + Alek.spec n (fun x => Network.eval N' (c.apply x)) :=
      Alek.pot_main (k' + 1) N' (fun x => c.apply x) hM1 hF1
    have hS1 := Alek.spec_first c
    have hP1 := Alek.pot_first c (k' + 1)
    have hend' : (n - t) * (k' + 1) + Alek.spec n (fun x => Network.eval N' (c.apply x)) ≤
        Alek.pot n (k' + 1) (fun x => Network.eval N' (c.apply x)) := hend
    show (n - t) * (k' + 1) + 1 ≤ N'.length + 1
    omega

/-- U_4(n) ≥ 3n - 11 for n ≥ 5. -/
theorem U4_lower_3n_sub_11 (n : Nat) (hn : 5 ≤ n) (N : Network n) (hN : Selects 4 n N) : 3 * n - 11 ≤ N.length :=
  Nat.le_trans (by omega) (select_lower_alek_succ 4 n 3 (by decide) hn (by decide) (by decide) N hN)

end LTP.Select
