module

public import LTP.Select.Alek

@[expose] public section

/-!
# Alekseev's bound plus J, powers of two and U_8

With k = ⌈lg(t + 1)⌉, that is t + 1 ≤ 2^k and 2^(k-1) < t + 1 (written 2^k < 2 (t + 1)), and J with 3 · 2^(J-1) ≤ t
(written 3 · 2^J ≤ 2t), every network that selects the t largest of n inputs, n ≥ t + 1, has at least (n - t) k + J
comparators (`select_lower_classes`; J = 1 gives `select_lower_alek_succ` again). For t = 2^k with k ≥ 2 this gives
(n - t)(k + 1) + k - 1 (`select_lower_pow2`), and for t = 8 it gives U_8(n) ≥ 4n - 30 for n ≥ 9 (`U8_lower_4n_sub_30`).

The proof adds classes to the potential of LTP/Select/Alek.lean. A line is in class i if it is dark at level 2^i and hit
at level 3 · 2^i (`InCls`; the lines of class 0 are the special lines of Alek.lean). The potential `potC` is `pot` plus,
for each class i < J, one if the class has been entered and is empty now (`chi`). The entered classes are carried
along; a class whose level 2^i has a dark line has been entered (`ClsInv`, kept by `clsInv_step`: the "and" of two lines
hit at 2^i that is dark at 2^i is in class i).

* A comparator empties a class i only if it meets the last line of the class with a line hit at 2^i, and their "and"
  is dark at 3 · 2^i (`lost_struct`). Then the "and" is hit at 4 · 2^i, so the comparator empties no other class
  (`lost_unique`) and adds nothing to `pot` (`lost_gain_zero`). So `potC` grows by at most one per comparator
  (`potC_step`).
* At the end the lines 0, …, n - t - 1 are dark at every level up to t, so every class has been entered, and a class
  that is not empty has a line among the t outputs, one more dark line at level 2^i (`potC_end`). So `potC` is at least
  (n - t) k + J at the end; it is 0 at the start.
-/

namespace LTP.Select

open LTP

namespace Alek

open Classical

/-- Line `l` of `F` is in class `i`: it is dark at level `2 ^ i` and hit at level `3 * 2 ^ i`. -/
def InCls (n : Nat) (F : (Nat → Nat) → Nat → Nat) (l i : Nat) : Prop :=
  ¬ Hit n F l (2 ^ i) ∧ Hit n F l (3 * 2 ^ i)

/-- Class `i` of `F` has a line `l < n`. -/
def Occ (n : Nat) (F : (Nat → Nat) → Nat → Nat) (i : Nat) : Prop := ∃ l, l < n ∧ InCls n F l i

/-- 1 if class `i` has been entered (`E i`) and is empty now, else 0. -/
noncomputable def chi (n : Nat) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop) (i : Nat) : Nat :=
  if E i ∧ ¬ Occ n F i then 1 else 0

/-- The potential with the classes `0, …, J - 1`. -/
noncomputable def potC (n k J : Nat) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop) : Nat :=
  pot n k F + vsum J (fun i => chi n F E i)

/-- Every class `i < J` whose level `2 ^ i` has a dark line has been entered. -/
def ClsInv (n J : Nat) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop) : Prop :=
  ∀ i, i < J → (∃ l, l < n ∧ ¬ Hit n F l (2 ^ i)) → E i

/-- The comparator `c` empties class `i`. -/
def Lost {n : Nat} (c : Comparator n) (F : (Nat → Nat) → Nat → Nat) (i : Nat) : Prop :=
  Occ n F i ∧ ¬ Occ n (fun x => c.apply (F x)) i

/-! ## Sums and powers -/

theorem vsum_le_vsum {f g : Nat → Nat} : ∀ k, (∀ i, i < k → f i ≤ g i) → vsum k f ≤ vsum k g
  | 0, _ => Nat.le_refl _
  | k + 1, h => by
    simp only [vsum]
    have := vsum_le_vsum k (fun i hi => h i (by omega))
    have := h k (by omega)
    omega

theorem vsum_const (m : Nat) : ∀ k, vsum k (fun _ => m) = m * k
  | 0 => rfl
  | k + 1 => by simp only [vsum]; rw [vsum_const m k, Nat.mul_add, Nat.mul_one]

theorem two_pow_le_of_lt {i j : Nat} (h : i < j) : 2 * 2 ^ i ≤ 2 ^ j := by
  have := Nat.pow_le_pow_right (show 2 > 0 by decide) (show i + 1 ≤ j by omega)
  rw [Nat.pow_succ] at this
  omega

theorem hit_id {n l s : Nat} (hl : l < n) (hs : 1 ≤ s) : Hit n (fun x => x) l s := by
  refine ⟨fun i => if i = l then 1 else 0, fun i => by show (if i = l then 1 else 0) ≤ 1; split <;> omega, ?_, ?_⟩
  · rw [vsum_ind, ite_eq_left hl]
    exact hs
  · show (if l = l then 1 else 0) = 1
    simp

/-! ## One comparator -/

theorem inCls_other {n : Nat} (c : Comparator n) (F : (Nat → Nat) → Nat → Nat) {l i : Nat} (h1 : l ≠ c.lo)
    (h2 : l ≠ c.hi) : InCls n (fun x => c.apply (F x)) l i ↔ InCls n F l i := by
  unfold InCls
  rw [hit_other c F h1 h2, hit_other c F h1 h2]

/-- A comparator that empties class `i` meets its last line with a line hit at `2 ^ i`, and their "and" is dark at
`3 * 2 ^ i`. -/
theorem lost_struct {n : Nat} (c : Comparator n) {F : (Nat → Nat) → Nat → Nat} (hF : V01 F) {i : Nat}
    (h : Lost c F i) :
    ((Hit n F c.lo (2 ^ i) ∧ ¬ Hit n F c.hi (2 ^ i) ∧ Hit n F c.hi (3 * 2 ^ i)) ∨
      (Hit n F c.hi (2 ^ i) ∧ ¬ Hit n F c.lo (2 ^ i) ∧ Hit n F c.lo (3 * 2 ^ i))) ∧
    ¬ Hit n (fun x => c.apply (F x)) c.lo (3 * 2 ^ i) := by
  obtain ⟨⟨l, hl, hd, hh⟩, hno⟩ := h
  have hlo : c.lo < n := Nat.lt_trans c.lt c.bound
  have hor : ¬ InCls n (fun x => c.apply (F x)) c.hi i := fun h' => hno ⟨c.hi, c.bound, h'⟩
  have hand : ¬ InCls n (fun x => c.apply (F x)) c.lo i := fun h' => hno ⟨c.lo, hlo, h'⟩
  unfold InCls at hor hand
  rw [hit_hi c hF, hit_hi c hF] at hor
  have hl2 : l = c.lo ∨ l = c.hi := by
    by_cases e1 : l = c.lo
    · exact Or.inl e1
    · by_cases e2 : l = c.hi
      · exact Or.inr e2
      · exact absurd ⟨l, hl, (inCls_other c F e1 e2).mpr ⟨hd, hh⟩⟩ hno
  rcases hl2 with e | e
  · subst e
    have hp : Hit n F c.lo (2 ^ i) ∨ Hit n F c.hi (2 ^ i) :=
      Classical.byContradiction fun hn => hor ⟨hn, Or.inl hh⟩
    have hhi : Hit n F c.hi (2 ^ i) := hp.resolve_left hd
    have hnp : ¬ Hit n (fun x => c.apply (F x)) c.lo (2 ^ i) := fun h' => hd (hit_lo c hF h').1
    exact ⟨Or.inr ⟨hhi, hd, hh⟩, fun h' => hand ⟨hnp, h'⟩⟩
  · subst e
    have hp : Hit n F c.lo (2 ^ i) ∨ Hit n F c.hi (2 ^ i) :=
      Classical.byContradiction fun hn => hor ⟨hn, Or.inr hh⟩
    have hlo' : Hit n F c.lo (2 ^ i) := hp.resolve_right hd
    have hnp : ¬ Hit n (fun x => c.apply (F x)) c.lo (2 ^ i) := fun h' => hd (hit_lo c hF h').2
    exact ⟨Or.inl ⟨hlo', hd, hh⟩, fun h' => hand ⟨hnp, h'⟩⟩

theorem lost_hit4 {n : Nat} (c : Comparator n) {F : (Nat → Nat) → Nat → Nat} (hM : VMono F) (hF : V01 F) {i : Nat}
    (h : Lost c F i) : Hit n (fun x => c.apply (F x)) c.lo (4 * 2 ^ i) := by
  rcases (lost_struct c hF h).1 with ⟨ha, _, hb⟩ | ⟨ha, _, hb⟩
  · exact hit_mono (hit_union c hM hF ha hb) (by omega)
  · exact hit_mono (hit_union c hM hF hb ha) (by omega)

theorem gain_eq_zero_of_imp {n : Nat} (c : Comparator n) (F : (Nat → Nat) → Nat → Nat) {s : Nat}
    (h : Hit n F c.lo s → Hit n F c.hi s → Hit n (fun x => c.apply (F x)) c.lo s) : gain c F s = 0 := by
  unfold gain
  rw [ite_eq_right (fun h' => h'.2.2 (h h'.1 h'.2.1))]

/-- A comparator that empties a class adds nothing to `pot`. -/
theorem lost_gain_zero {n : Nat} (c : Comparator n) {F : (Nat → Nat) → Nat → Nat} (hM : VMono F) (hF : V01 F)
    {i : Nat} (h : Lost c F i) (j : Nat) : gain c F (2 ^ j) = 0 := by
  have h4 := lost_hit4 c hM hF h
  obtain ⟨hs, h3⟩ := lost_struct c hF h
  by_cases hji : j ≤ i
  · have hle : 2 ^ j ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hji
    rcases hs with ⟨_, hd, _⟩ | ⟨_, hd, _⟩
    · exact gain_eq_zero_of_hi c F (fun h' => hd (hit_mono h' hle))
    · exact gain_eq_zero_of_lo c F (fun h' => hd (hit_mono h' hle))
  · by_cases hj : j = i + 1
    · subst hj
      apply gain_eq_zero_of_imp
      intro hlo hhi
      exfalso
      apply h3
      have e : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ]; omega
      rcases hs with ⟨ha, _, _⟩ | ⟨ha, _, _⟩
      · exact hit_mono (hit_union c hM hF ha hhi) (by omega)
      · exact hit_mono (hit_union c hM hF hlo ha) (by omega)
    · have hle : 4 * 2 ^ i ≤ 2 ^ j := by
        have := Nat.pow_le_pow_right (show 2 > 0 by decide) (show i + 1 + 1 ≤ j by omega)
        rw [Nat.pow_succ, Nat.pow_succ] at this
        omega
      exact gain_eq_zero_of_hit c F (hit_mono h4 hle)

/-- A comparator empties at most one class. -/
theorem lost_unique {n : Nat} (c : Comparator n) {F : (Nat → Nat) → Nat → Nat} (hM : VMono F) (hF : V01 F)
    {i j : Nat} (hi : Lost c F i) (hj : Lost c F j) : i = j := by
  have key : ∀ a b, Lost c F a → Lost c F b → a < b → False := by
    intro a b ha hb hab
    have h4 := lost_hit4 c hM hF ha
    have h3 := (lost_struct c hF hb).2
    have := two_pow_le_of_lt hab
    exact h3 (hit_mono h4 (by omega))
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (key i j hi hj h).elim
  · exact h
  · exact (key j i hj hi h).elim

theorem lost_sum_le_one {n : Nat} (c : Comparator n) {F : (Nat → Nat) → Nat → Nat} (hM : VMono F) (hF : V01 F)
    (J : Nat) : vsum J (fun i => if Lost c F i then 1 else 0) ≤ 1 :=
  vsum_le_one_of_excl (fun i => by show (if Lost c F i then 1 else 0) ≤ 1; split <;> omega)
    (fun i j _ hi => by
      have hi' : (if Lost c F i then 1 else 0) = 1 := hi
      have hLi : Lost c F i := Classical.byContradiction fun h => by
        rw [ite_eq_right h] at hi'
        exact absurd hi' (by decide)
      show (if Lost c F j then 1 else 0) = 0
      exact ite_eq_right (fun hLj => absurd (lost_unique c hM hF hLi hLj) (by omega))) J

theorem chi_step {n : Nat} (c : Comparator n) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop) (i : Nat) :
    chi n (fun x => c.apply (F x)) (fun i => E i ∨ Occ n (fun x => c.apply (F x)) i) i ≤
      chi n F E i + (if Lost c F i then 1 else 0) := by
  unfold chi
  by_cases h1 : (E i ∨ Occ n (fun x => c.apply (F x)) i) ∧ ¬ Occ n (fun x => c.apply (F x)) i
  · rw [ite_eq_left h1]
    have hE : E i := h1.1.resolve_right h1.2
    by_cases h2 : Occ n F i
    · rw [ite_eq_left (show Lost c F i from ⟨h2, h1.2⟩)]
      omega
    · rw [ite_eq_left (show E i ∧ ¬ Occ n F i from ⟨hE, h2⟩)]
      omega
  · rw [ite_eq_right h1]
    omega

/-- The entered classes after a comparator: those before and those that have a line now. -/
theorem clsInv_step {n J : Nat} (c : Comparator n) {F : (Nat → Nat) → Nat → Nat} (hM : VMono F) (hF : V01 F)
    {E : Nat → Prop} (hI : ClsInv n J F E) :
    ClsInv n J (fun x => c.apply (F x)) (fun i => E i ∨ Occ n (fun x => c.apply (F x)) i) := by
  intro i hi ⟨l, hl, hd⟩
  show E i ∨ Occ n (fun x => c.apply (F x)) i
  have hlo : c.lo < n := Nat.lt_trans c.lt c.bound
  by_cases e1 : l = c.lo
  · subst e1
    by_cases hb : Hit n F c.lo (2 ^ i) ∧ Hit n F c.hi (2 ^ i)
    · right
      exact ⟨c.lo, hl, hd, hit_mono (hit_union c hM hF hb.1 hb.2) (by omega)⟩
    · left
      apply hI i hi
      by_cases h1 : Hit n F c.lo (2 ^ i)
      · exact ⟨c.hi, c.bound, fun h2 => hb ⟨h1, h2⟩⟩
      · exact ⟨c.lo, hl, h1⟩
  · by_cases e2 : l = c.hi
    · subst e2
      left
      apply hI i hi
      rw [hit_hi c hF] at hd
      exact ⟨c.lo, hlo, fun h => hd (Or.inl h)⟩
    · left
      exact hI i hi ⟨l, hl, by rwa [hit_other c F e1 e2] at hd⟩

/-- A comparator adds at most one to `potC`. -/
theorem potC_step {n : Nat} (c : Comparator n) {F : (Nat → Nat) → Nat → Nat} (hM : VMono F) (hF : V01 F)
    (k J : Nat) (E : Nat → Prop) :
    potC n k J (fun x => c.apply (F x)) (fun i => E i ∨ Occ n (fun x => c.apply (F x)) i) ≤ potC n k J F E + 1 := by
  unfold potC
  have hstep := pot_step c hF k
  have hg := gain_sum_le_one c hM hF k
  have hchi : vsum J (fun i => chi n (fun x => c.apply (F x)) (fun i => E i ∨ Occ n (fun x => c.apply (F x)) i) i) ≤
      vsum J (fun i => chi n F E i) + vsum J (fun i => if Lost c F i then 1 else 0) := by
    rw [← vsum_add]
    exact vsum_le_vsum J (fun i _ => chi_step c F E i)
  have hl1 := lost_sum_le_one c hM hF J
  by_cases hex : ∃ i, i < J ∧ Lost c F i
  · obtain ⟨i, _, hi⟩ := hex
    have h0 : vsum k (fun j => gain c F (2 ^ j)) = 0 := vsum_eq_zero k (fun j _ => lost_gain_zero c hM hF hi j)
    omega
  · have h0 : vsum J (fun i => if Lost c F i then 1 else 0) = 0 :=
      vsum_eq_zero J (fun i hi => ite_eq_right (fun h => hex ⟨i, hi, h⟩))
    omega

/-! ## The whole network -/

theorem potC_main {n : Nat} (k J : Nat) : ∀ (N : Network n) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop),
    VMono F → V01 F → ClsInv n J F E →
    ∃ E' : Nat → Prop, ClsInv n J (fun x => Network.eval N (F x)) E' ∧
      potC n k J (fun x => Network.eval N (F x)) E' ≤ potC n k J F E + N.length
  | [], F, E, _, _, hI => ⟨E, hI, Nat.le_add_right _ _⟩
  | c :: N, F, E, hM, hF, hI => by
    have hM1 : VMono (fun x => c.apply (F x)) := fun x y h => c.apply_mono (hM x y h)
    have hF1 : V01 (fun x => c.apply (F x)) := fun x h => c.apply_le_one (hF x h)
    obtain ⟨E2, hI2, hle⟩ := potC_main k J N (fun x => c.apply (F x))
      (fun i => E i ∨ Occ n (fun x => c.apply (F x)) i) hM1 hF1 (clsInv_step c hM hF hI)
    have hle' : potC n k J (fun x => Network.eval N (c.apply (F x))) E2 ≤
        potC n k J (fun x => c.apply (F x)) (fun i => E i ∨ Occ n (fun x => c.apply (F x)) i) + N.length := hle
    have hs := potC_step c hM hF k J E
    refine ⟨E2, hI2, ?_⟩
    show potC n k J (fun x => Network.eval N (c.apply (F x))) E2 ≤ potC n k J F E + (N.length + 1)
    omega

theorem clsInv_id (n J : Nat) : ClsInv n J (fun x => x) (fun _ => False) := by
  intro i _ ⟨l, hl, hd⟩
  exact hd (hit_id hl (Nat.two_pow_pos i))

theorem potC_id (n k J : Nat) : potC n k J (fun x => x) (fun _ => False) = 0 := by
  unfold potC
  rw [pot_id]
  have : vsum J (fun i => chi n (fun x => x) (fun _ => False) i) = 0 :=
    vsum_eq_zero J (fun i _ => by
      show chi n (fun x => x) (fun _ => False) i = 0
      unfold chi
      exact ite_eq_right (fun h => h.1))
  omega

/-- At the end of a selector every class has been entered, and each class with a line adds one dark line. -/
theorem potC_end {t n k J : Nat} (htn : t + 1 ≤ n) (hk2 : 2 ^ k < 2 * (t + 1)) (hJ : 3 * 2 ^ J ≤ 2 * t)
    (hJk : J ≤ k) {N : Network n} (hN : Selects t n N) {E : Nat → Prop}
    (hI : ClsInv n J (fun x => Network.eval N x) E) :
    (n - t) * k + J ≤ potC n k J (fun x => Network.eval N x) E := by
  have ht : t ≤ n := by omega
  have hlev : ∀ j, j < k → 2 ^ j ≤ t := fun j hj => by
    have := Nat.pow_le_pow_right (show 2 > 0 by decide) (show j + 1 ≤ k by omega)
    rw [Nat.pow_succ] at this
    omega
  have hcls : ∀ i, i < J → 3 * 2 ^ i ≤ t := fun i hi => by
    have := Nat.pow_le_pow_right (show 2 > 0 by decide) (show i + 1 ≤ J by omega)
    rw [Nat.pow_succ] at this
    omega
  -- the lines below `n - t` are dark at every level up to `t`
  have hbot : ∀ l s, l < n - t → s ≤ t → ¬ Hit n (fun x => Network.eval N x) l s := by
    rintro l s hl hs ⟨x, hx1, hx2, hx3⟩
    have := one_on_top hN ht hx1 (Nat.le_trans hx2 hs) (by omega) hx3
    omega
  -- every class has been entered
  have hE : ∀ i, i < J → E i := fun i hi =>
    hI i hi ⟨0, by omega, hbot 0 (2 ^ i) (by omega) (hlev i (by omega))⟩
  -- the dark lines at each level
  have hlevel : ∀ j, j < k → n - t + (if j < J ∧ Occ n (fun x => Network.eval N x) j then 1 else 0) ≤
      dark n (fun x => Network.eval N x) (2 ^ j) := by
    intro j hj
    unfold dark
    by_cases ho : j < J ∧ Occ n (fun x => Network.eval N x) j
    · rw [ite_eq_left ho]
      obtain ⟨l, hl, hd, hh⟩ := ho.2
      have hlt : n - t ≤ l := by
        obtain ⟨x, hx1, hx2, hx3⟩ := hh
        exact one_on_top hN ht hx1 (Nat.le_trans hx2 (hcls j ho.1)) hl hx3
      exact vsum_ge_succ (by omega) (fun l' hl' => ite_eq_right (hbot l' (2 ^ j) hl' (hlev j hj))) hlt hl
        (ite_eq_right hd)
    · rw [ite_eq_right ho, Nat.add_zero]
      exact vsum_ge (by omega) (fun l' hl' => ite_eq_right (hbot l' (2 ^ j) hl' (hlev j hj)))
  -- adding up the levels
  have h1 := vsum_le_vsum k hlevel
  have h2 := vsum_add (fun _ => n - t) (fun j => if j < J ∧ Occ n (fun x => Network.eval N x) j then 1 else 0) k
  have h3 := vsum_const (n - t) k
  have hs := vsum_split (fun j => if j < J ∧ Occ n (fun x => Network.eval N x) j then 1 else 0) J (k - J)
  rw [show J + (k - J) = k by omega] at hs
  have h4 : vsum (k - J) (fun j => if J + j < J ∧ Occ n (fun x => Network.eval N x) (J + j) then 1 else 0) = 0 :=
    vsum_eq_zero (k - J) (fun j _ => ite_eq_right (fun h => absurd h.1 (by omega)))
  have h5 : vsum J (fun j => if j < J ∧ Occ n (fun x => Network.eval N x) j then 1 else 0) =
      vsum J (fun i => if Occ n (fun x => Network.eval N x) i then 1 else 0) := by
    apply vsum_congr
    intro i hi
    show (if i < J ∧ Occ n (fun x => Network.eval N x) i then 1 else 0) =
      (if Occ n (fun x => Network.eval N x) i then 1 else 0)
    by_cases ho : Occ n (fun x => Network.eval N x) i
    · rw [ite_eq_left ⟨hi, ho⟩, ite_eq_left ho]
    · rw [ite_eq_right (fun h => ho h.2), ite_eq_right ho]
  -- the empty classes
  have h6 : vsum J (fun i => chi n (fun x => Network.eval N x) E i) =
      vsum J (fun i => if Occ n (fun x => Network.eval N x) i then 0 else 1) := by
    apply vsum_congr
    intro i hi
    show chi n (fun x => Network.eval N x) E i = (if Occ n (fun x => Network.eval N x) i then 0 else 1)
    unfold chi
    by_cases ho : Occ n (fun x => Network.eval N x) i
    · rw [ite_eq_right (fun h => h.2 ho), ite_eq_left ho]
    · rw [ite_eq_left ⟨hE i hi, ho⟩, ite_eq_right ho]
  have h7 := vsum_add (fun i => if Occ n (fun x => Network.eval N x) i then 1 else 0)
    (fun i => if Occ n (fun x => Network.eval N x) i then 0 else 1) J
  have h8 : vsum J (fun i => (if Occ n (fun x => Network.eval N x) i then 1 else 0) +
      (if Occ n (fun x => Network.eval N x) i then 0 else 1)) = J :=
    vsum_const_one J (fun i _ => by
      show (if Occ n (fun x => Network.eval N x) i then 1 else 0) +
        (if Occ n (fun x => Network.eval N x) i then 0 else 1) = 1
      by_cases ho : Occ n (fun x => Network.eval N x) i
      · rw [ite_eq_left ho, ite_eq_left ho]
      · rw [ite_eq_right ho, ite_eq_right ho])
  unfold potC pot
  omega

end Alek

/-- Alekseev's bound plus J: for n ≥ t + 1, k = ⌈lg(t + 1)⌉ and 3 · 2^J ≤ 2t, a network that selects the t largest of n
inputs has at least (n - t) k + J comparators. -/
theorem select_lower_classes (t n k J : Nat) (hn : t + 1 ≤ n) (hk1 : t + 1 ≤ 2 ^ k) (hk2 : 2 ^ k < 2 * (t + 1))
    (hJ : 3 * 2 ^ J ≤ 2 * t) (N : Network n) (hN : Selects t n N) : (n - t) * k + J ≤ N.length := by
  have hJk : J ≤ k := by
    apply Classical.byContradiction
    intro h
    have := Nat.pow_le_pow_right (show 2 > 0 by decide) (show k + 1 ≤ J by omega)
    rw [Nat.pow_succ] at this
    omega
  obtain ⟨E', hI', hle⟩ := Alek.potC_main k J N (fun x => x) (fun _ => False) (fun x y h => h) (fun x h => h)
    (Alek.clsInv_id n J)
  have hI'' : Alek.ClsInv n J (fun x => Network.eval N x) E' := hI'
  have hle' : Alek.potC n k J (fun x => Network.eval N x) E' ≤
      Alek.potC n k J (fun x => x) (fun _ => False) + N.length := hle
  have h0 := Alek.potC_id n k J
  have hend := Alek.potC_end hn hk2 hJ hJk hN hI''
  omega

/-- For t = 2^k with k ≥ 2 and n ≥ t + 1: U_t(n) ≥ (n - t)(k + 1) + k - 1. -/
theorem select_lower_pow2 (k n : Nat) (hk : 2 ≤ k) (hn : 2 ^ k + 1 ≤ n) (N : Network n) (hN : Selects (2 ^ k) n N) :
    (n - 2 ^ k) * (k + 1) + (k - 1) ≤ N.length := by
  have hpos := Nat.two_pow_pos k
  have e1 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  have e2 : 2 ^ (k - 1 + 1) = 2 ^ (k - 1) * 2 := Nat.pow_succ 2 (k - 1)
  rw [show k - 1 + 1 = k by omega] at e2
  exact select_lower_classes (2 ^ k) n (k + 1) (k - 1) hn (by omega) (by omega) (by omega) N hN

/-- U_8(n) ≥ 4n - 30 for n ≥ 9. -/
theorem U8_lower_4n_sub_30 (n : Nat) (hn : 9 ≤ n) (N : Network n) (hN : Selects 8 n N) : 4 * n - 30 ≤ N.length :=
  Nat.le_trans (by omega) (select_lower_classes 8 n 4 2 hn (by decide) (by decide) (by decide) N hN)

end LTP.Select
