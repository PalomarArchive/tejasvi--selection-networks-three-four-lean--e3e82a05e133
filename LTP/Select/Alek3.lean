module

public import LTP.Select.Alek2

@[expose] public section

/-!
# One more for t = 2^k, k ≥ 5

For t = 2^k with k ≥ 5, every network that selects the t largest of n inputs, n ≥ t + 1, has at least
(n - t)(k + 1) + k comparators (`select_lower_pow2_ge5`), one more than `select_lower_pow2`.

A line of a map `F` has weight w (in the sense of the levels) if it is hit at level w and dark at level w - 1. Suppose a
network has only (n - t)(k + 1) + k - 1 comparators. The potential `potC` of LTP/Select/Alek2.lean, with the levels
1, 2, …, 2^k and the classes 0, …, k - 2, is 0 at the start, at least this number at the end, and grows by at most one
per comparator. So every comparator adds exactly one (`TightRun`, `tight_of_eq`) and the end is exact. A comparator that
adds exactly one brings no class back (`tight_facts`, from the exact split `potC_split`), and at an exact end every
output line is hit at level 3 (`potC_end_out3`): no line is in class 2 or 3, has weight 4, or has its weight in the band
[25, 29] (`EndOK`). Three properties of the state are kept by every comparator that adds exactly one, and fail at the
end, so they never hold:
* class 3 is empty while class 2 has a line (`p34_never`): emptying class 2 puts its last line into class 3;
* class 2 is empty and some line has weight 4 (`p4_never`): such a line stays at 4 or enters class 2;
* class 3 is empty, and the band is empty or some line has its weight in [4, 24] (`band_never`, through `QB`). When
  class 3 is emptied, the helper has weight at most 3, so the moved line lands in [25, 27]. Afterwards a band line moves
  only with a helper of weight at least 4, so in the band, and the line of the maximum keeps a weight in the band.
Class 3 has been entered and is empty at the end, so the third property holds there: a contradiction.
-/

namespace LTP.Select

open LTP

namespace Alek

open Classical

/-! ## Runs -/

/-- The entered classes after the comparator `c`: those entered before, and those that have a line now. -/
def stepE {n : Nat} (c : Comparator n) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop) : Nat → Prop :=
  fun i => E i ∨ Occ n (fun x => c.apply (F x)) i

/-- The entered classes at the end of `N`. -/
def runE {n : Nat} : Network n → ((Nat → Nat) → Nat → Nat) → (Nat → Prop) → Nat → Prop
  | [], _, E => E
  | c :: N, F, E => runE N (fun x => c.apply (F x)) (stepE c F E)

/-- Every comparator of `N` adds exactly one to `potC`. -/
def TightRun {n : Nat} (k J : Nat) : Network n → ((Nat → Nat) → Nat → Nat) → (Nat → Prop) → Prop
  | [], _, _ => True
  | c :: N, F, E => potC n k J (fun x => c.apply (F x)) (stepE c F E) = potC n k J F E + 1 ∧
      TightRun k J N (fun x => c.apply (F x)) (stepE c F E)

/-- A class below `J` that has a line has been entered. -/
def OccE (n J : Nat) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop) : Prop := ∀ i, i < J → Occ n F i → E i

theorem occE_step {n J : Nat} (c : Comparator n) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop) :
    OccE n J (fun x => c.apply (F x)) (stepE c F E) := fun _ _ h => Or.inr h

theorem occE_id (n J : Nat) : OccE n J (fun x => x) (fun _ => False) := by
  intro i _ ⟨l, hl, hd, _⟩
  exact absurd (hit_id hl (Nat.two_pow_pos i)) hd

theorem potC_run_le {n : Nat} (k J : Nat) : ∀ (N : Network n) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop),
    VMono F → V01 F → potC n k J (fun x => Network.eval N (F x)) (runE N F E) ≤ potC n k J F E + N.length
  | [], _, _, _, _ => Nat.le_add_right _ _
  | c :: N, F, E, hM, hF => by
    have hM1 : VMono (fun x => c.apply (F x)) := fun x y h => c.apply_mono (hM x y h)
    have hF1 : V01 (fun x => c.apply (F x)) := fun x h => c.apply_le_one (hF x h)
    have ih : potC n k J (fun x => Network.eval N (c.apply (F x))) (runE N (fun x => c.apply (F x)) (stepE c F E)) ≤
        potC n k J (fun x => c.apply (F x)) (stepE c F E) + N.length := potC_run_le k J N _ _ hM1 hF1
    have hs : potC n k J (fun x => c.apply (F x)) (stepE c F E) ≤ potC n k J F E + 1 := potC_step c hM hF k J E
    show potC n k J (fun x => Network.eval N (c.apply (F x))) (runE N (fun x => c.apply (F x)) (stepE c F E)) ≤
      potC n k J F E + (N.length + 1)
    omega

theorem clsInv_run {n J : Nat} : ∀ (N : Network n) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop),
    VMono F → V01 F → ClsInv n J F E → ClsInv n J (fun x => Network.eval N (F x)) (runE N F E)
  | [], _, _, _, _, hI => hI
  | c :: N, F, E, hM, hF, hI => by
    have hM1 : VMono (fun x => c.apply (F x)) := fun x y h => c.apply_mono (hM x y h)
    have hF1 : V01 (fun x => c.apply (F x)) := fun x h => c.apply_le_one (hF x h)
    exact clsInv_run N (fun x => c.apply (F x)) (stepE c F E) hM1 hF1 (clsInv_step c hM hF hI)

/-- A run whose potential grows by its size is tight. -/
theorem tight_of_eq {n : Nat} (k J : Nat) : ∀ (N : Network n) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop),
    VMono F → V01 F → potC n k J F E + N.length ≤ potC n k J (fun x => Network.eval N (F x)) (runE N F E) →
    TightRun k J N F E
  | [], _, _, _, _, _ => trivial
  | c :: N, F, E, hM, hF, h => by
    have hM1 : VMono (fun x => c.apply (F x)) := fun x y h => c.apply_mono (hM x y h)
    have hF1 : V01 (fun x => c.apply (F x)) := fun x h => c.apply_le_one (hF x h)
    have hs : potC n k J (fun x => c.apply (F x)) (stepE c F E) ≤ potC n k J F E + 1 := potC_step c hM hF k J E
    have hr := potC_run_le k J N (fun x => c.apply (F x)) (stepE c F E) hM1 hF1
    have h' : potC n k J F E + (N.length + 1) ≤
        potC n k J (fun x => Network.eval N (c.apply (F x))) (runE N (fun x => c.apply (F x)) (stepE c F E)) := h
    exact ⟨by omega, tight_of_eq k J N _ _ hM1 hF1 (by omega)⟩

/-! ## The exact split of a step -/

/-- 1 if class `i` comes back at the comparator `c`: it has been entered, is empty, and has a line after `c`. -/
noncomputable def reent {n : Nat} (c : Comparator n) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop) (i : Nat) : Nat :=
  if E i ∧ ¬ Occ n F i ∧ Occ n (fun x => c.apply (F x)) i then 1 else 0

theorem chi_split {n J : Nat} (c : Comparator n) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop) (hO : OccE n J F E)
    {i : Nat} (hi : i < J) :
    chi n (fun x => c.apply (F x)) (stepE c F E) i + reent c F E i = chi n F E i + (if Lost c F i then 1 else 0) := by
  have hOi := hO i hi
  unfold chi reent stepE Lost
  by_cases hE : E i <;> by_cases h0 : Occ n F i <;> by_cases h1 : Occ n (fun x => c.apply (F x)) i <;> simp_all

theorem potC_split {n : Nat} (c : Comparator n) {F : (Nat → Nat) → Nat → Nat} (hF : V01 F) (k J : Nat)
    {E : Nat → Prop} (hO : OccE n J F E) :
    potC n k J (fun x => c.apply (F x)) (stepE c F E) + vsum J (fun i => reent c F E i) =
      potC n k J F E + vsum k (fun j => gain c F (2 ^ j)) + vsum J (fun i => if Lost c F i then 1 else 0) := by
  unfold potC
  have hstep := pot_step c hF k
  have h1 := vsum_add (fun i => chi n (fun x => c.apply (F x)) (stepE c F E) i) (fun i => reent c F E i) J
  have h2 := vsum_add (fun i => chi n F E i) (fun i => if Lost c F i then 1 else 0) J
  have h3 : vsum J (fun i => chi n (fun x => c.apply (F x)) (stepE c F E) i + reent c F E i) =
      vsum J (fun i => chi n F E i + (if Lost c F i then 1 else 0)) :=
    vsum_congr J (fun i hi => chi_split c F E hO hi)
  omega

/-- A comparator that adds exactly one to `potC` brings no class back, and adds one to `pot` or empties a class. -/
theorem tight_facts {n : Nat} (c : Comparator n) {F : (Nat → Nat) → Nat → Nat} (hM : VMono F) (hF : V01 F) (k J : Nat)
    {E : Nat → Prop} (hO : OccE n J F E)
    (ht : potC n k J (fun x => c.apply (F x)) (stepE c F E) = potC n k J F E + 1) :
    (∀ i, i < J → ¬ (E i ∧ ¬ Occ n F i ∧ Occ n (fun x => c.apply (F x)) i)) ∧
    (vsum k (fun j => gain c F (2 ^ j)) = 1 ∨ ∃ i, i < J ∧ Lost c F i) := by
  have hsp := potC_split c hF k J hO
  have hg := gain_sum_le_one c hM hF k
  have hl := lost_sum_le_one c hM hF J
  have hcomb : vsum k (fun j => gain c F (2 ^ j)) + vsum J (fun i => if Lost c F i then 1 else 0) ≤ 1 := by
    by_cases hex : ∃ i, i < J ∧ Lost c F i
    · obtain ⟨i, _, hi⟩ := hex
      have : vsum k (fun j => gain c F (2 ^ j)) = 0 := vsum_eq_zero k (fun j _ => lost_gain_zero c hM hF hi j)
      omega
    · have : vsum J (fun i => if Lost c F i then 1 else 0) = 0 :=
        vsum_eq_zero J (fun i hi => ite_eq_right (fun h => hex ⟨i, hi, h⟩))
      omega
  have hr0 : vsum J (fun i => reent c F E i) = 0 := by omega
  refine ⟨fun i hi h => ?_, ?_⟩
  · have h1 : reent c F E i ≤ vsum J (fun i => reent c F E i) := le_vsum (fun i => reent c F E i) J i hi
    have h2 : reent c F E i = 1 := by unfold reent; rw [ite_eq_left h]
    omega
  · by_cases hex : ∃ i, i < J ∧ Lost c F i
    · exact Or.inr hex
    · left
      have : vsum J (fun i => if Lost c F i then 1 else 0) = 0 :=
        vsum_eq_zero J (fun i hi => ite_eq_right (fun h => hex ⟨i, hi, h⟩))
      omega

/-! ## Weights and the three properties -/

/-- Class `i` has been entered and is empty. -/
def Emp (n : Nat) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop) (i : Nat) : Prop := E i ∧ ¬ Occ n F i

/-- Line `l` has weight 4. -/
def W4 (n : Nat) (F : (Nat → Nat) → Nat → Nat) (l : Nat) : Prop := ¬ Hit n F l 3 ∧ Hit n F l 4

/-- Line `l` has its weight in [4, 24]. -/
def Mid (n : Nat) (F : (Nat → Nat) → Nat → Nat) (l : Nat) : Prop := ¬ Hit n F l 3 ∧ Hit n F l 24

/-- Line `l` has its weight in the band [25, 29]. -/
def Band (n : Nat) (F : (Nat → Nat) → Nat → Nat) (l : Nat) : Prop := ¬ Hit n F l 24 ∧ Hit n F l 29

/-- Class 3 is empty while class 2 has a line. -/
def P34 (n : Nat) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop) : Prop := Emp n F E 3 ∧ Occ n F 2

/-- Class 2 is empty and some line has weight 4. -/
def P4 (n : Nat) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop) : Prop := Emp n F E 2 ∧ ∃ l, l < n ∧ W4 n F l

/-- If class 3 is empty, some line has its weight in the band and none in [4, 24]. -/
def QB (n : Nat) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop) : Prop :=
  Emp n F E 3 → (∃ l, l < n ∧ Band n F l) ∧ ∀ l, l < n → ¬ Mid n F l

/-- The end of a run: every line is dark at level 29 or hit at level 3, and classes 2 and 3 have been entered. -/
def EndOK (n : Nat) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop) : Prop :=
  (∀ l, l < n → ¬ Hit n F l 29 ∨ Hit n F l 3) ∧ E 2 ∧ E 3

theorem endOK_occ2 {n : Nat} {F : (Nat → Nat) → Nat → Nat} {E : Nat → Prop} (h : EndOK n F E) : ¬ Occ n F 2 := by
  rintro ⟨l, hl, hd, hh⟩
  rcases h.1 l hl with h29 | h3
  · exact h29 (hit_mono hh (by decide))
  · exact hd (hit_mono h3 (by decide))

theorem endOK_occ3 {n : Nat} {F : (Nat → Nat) → Nat → Nat} {E : Nat → Prop} (h : EndOK n F E) : ¬ Occ n F 3 := by
  rintro ⟨l, hl, hd, hh⟩
  rcases h.1 l hl with h29 | h3
  · exact h29 (hit_mono hh (by decide))
  · exact hd (hit_mono h3 (by decide))

theorem endOK_w4 {n : Nat} {F : (Nat → Nat) → Nat → Nat} {E : Nat → Prop} (h : EndOK n F E) {l : Nat} (hl : l < n) :
    ¬ W4 n F l := by
  rintro ⟨hd, hh⟩
  rcases h.1 l hl with h29 | h3
  · exact h29 (hit_mono hh (by decide))
  · exact hd h3

theorem endOK_band {n : Nat} {F : (Nat → Nat) → Nat → Nat} {E : Nat → Prop} (h : EndOK n F E) {l : Nat}
    (hl : l < n) : ¬ Band n F l := by
  rintro ⟨hd, hh⟩
  rcases h.1 l hl with h29 | h3
  · exact h29 hh
  · exact hd (hit_mono h3 (by decide))

/-- Emptying class 2 puts its last line into class 3, so a comparator that adds exactly one keeps `P34`. -/
theorem p34_step {n k J : Nat} (hJ : 3 < J) (c : Comparator n) {F : (Nat → Nat) → Nat → Nat} (hM : VMono F)
    (hF : V01 F) {E : Nat → Prop} (hO : OccE n J F E)
    (ht : potC n k J (fun x => c.apply (F x)) (stepE c F E) = potC n k J F E + 1) (h : P34 n F E) :
    P34 n (fun x => c.apply (F x)) (stepE c F E) := by
  obtain ⟨hnr, _⟩ := tight_facts c hM hF k J hO ht
  obtain ⟨⟨hE3, hno3⟩, hocc2⟩ := h
  have hno3' : ¬ Occ n (fun x => c.apply (F x)) 3 := fun h' => hnr 3 hJ ⟨hE3, hno3, h'⟩
  refine ⟨⟨Or.inl hE3, hno3'⟩, ?_⟩
  apply Classical.byContradiction
  intro hno2
  have hlost : Lost c F 2 := ⟨hocc2, hno2⟩
  have h16 := lost_hit4 c hM hF hlost
  have h12 := (lost_struct c hF hlost).2
  have hlo : c.lo < n := Nat.lt_trans c.lt c.bound
  exact hno3' ⟨c.lo, hlo, fun h' => h12 (hit_mono h' (by decide)), hit_mono h16 (by decide)⟩

/-- A line of weight 4 stays at 4 or enters class 2, so a comparator that adds exactly one keeps `P4`. -/
theorem p4_step {n k J : Nat} (hJ : 3 < J) (c : Comparator n) {F : (Nat → Nat) → Nat → Nat} (hM : VMono F)
    (hF : V01 F) {E : Nat → Prop} (hO : OccE n J F E)
    (ht : potC n k J (fun x => c.apply (F x)) (stepE c F E) = potC n k J F E + 1) (h : P4 n F E) :
    P4 n (fun x => c.apply (F x)) (stepE c F E) := by
  obtain ⟨hnr, _⟩ := tight_facts c hM hF k J hO ht
  obtain ⟨⟨hE2, hno2⟩, l, hl, hl3, hl4⟩ := h
  have hno2' : ¬ Occ n (fun x => c.apply (F x)) 2 := fun h' => hnr 2 (by omega) ⟨hE2, hno2, h'⟩
  refine ⟨⟨Or.inl hE2, hno2'⟩, ?_⟩
  have hlo : c.lo < n := Nat.lt_trans c.lt c.bound
  by_cases e1 : l = c.lo
  · subst e1
    by_cases hz : Hit n F c.hi 3
    · have h7 : Hit n (fun x => c.apply (F x)) c.lo (4 + 3) := hit_union c hM hF hl4 hz
      have hd3 : ¬ Hit n (fun x => c.apply (F x)) c.lo 3 := fun h' => hl3 (hit_lo c hF h').1
      by_cases h4 : Hit n (fun x => c.apply (F x)) c.lo 4
      · exact ⟨c.lo, hlo, hd3, h4⟩
      · exact absurd ⟨c.lo, hlo, h4, hit_mono h7 (by decide)⟩ hno2'
    · refine ⟨c.hi, c.bound, ?_, ?_⟩
      · rw [hit_hi c hF]
        rintro (h' | h')
        · exact hl3 h'
        · exact hz h'
      · rw [hit_hi c hF]
        exact Or.inl hl4
  · by_cases e2 : l = c.hi
    · subst e2
      by_cases hz : Hit n F c.lo 3
      · have h7 : Hit n (fun x => c.apply (F x)) c.lo (3 + 4) := hit_union c hM hF hz hl4
        have hd3 : ¬ Hit n (fun x => c.apply (F x)) c.lo 3 := fun h' => hl3 (hit_lo c hF h').2
        by_cases h4 : Hit n (fun x => c.apply (F x)) c.lo 4
        · exact ⟨c.lo, hlo, hd3, h4⟩
        · exact absurd ⟨c.lo, hlo, h4, hit_mono h7 (by decide)⟩ hno2'
      · refine ⟨c.hi, c.bound, ?_, ?_⟩
        · rw [hit_hi c hF]
          rintro (h' | h')
          · exact hz h'
          · exact hl3 h'
        · rw [hit_hi c hF]
          exact Or.inr hl4
    · exact ⟨l, hl, by rwa [hit_other c F e1 e2], by rwa [hit_other c F e1 e2]⟩

/-- A comparator that meets a band line and a line hit at level 3 adds nothing to `pot` and empties no class. -/
theorem not_tight_band {n k J : Nat} (c : Comparator n) {F : (Nat → Nat) → Nat → Nat} (hM : VMono F) (hF : V01 F)
    {E : Nat → Prop} (hO : OccE n J F E)
    (hcase : (¬ Hit n F c.lo 24 ∧ Hit n F c.lo 29 ∧ Hit n F c.hi 3) ∨
      (¬ Hit n F c.hi 24 ∧ Hit n F c.hi 29 ∧ Hit n F c.lo 3)) :
    ¬ potC n k J (fun x => c.apply (F x)) (stepE c F E) = potC n k J F E + 1 := by
  intro ht
  obtain ⟨_, hgl⟩ := tight_facts c hM hF k J hO ht
  have h32 : Hit n (fun x => c.apply (F x)) c.lo 32 := by
    rcases hcase with ⟨_, h29, h3⟩ | ⟨_, h29, h3⟩
    · exact hit_union c hM hF h29 h3
    · exact hit_union c hM hF h3 h29
  have hG : vsum k (fun j => gain c F (2 ^ j)) = 0 := by
    apply vsum_eq_zero
    intro j _
    show gain c F (2 ^ j) = 0
    by_cases hj : j ≤ 4
    · have hle : 2 ^ j ≤ 24 := by
        have := Nat.pow_le_pow_right (show 2 > 0 by decide) hj
        have h16 : 2 ^ 4 = 16 := by decide
        omega
      rcases hcase with ⟨hd, _, _⟩ | ⟨hd, _, _⟩
      · exact gain_eq_zero_of_lo c F (fun h' => hd (hit_mono h' hle))
      · exact gain_eq_zero_of_hi c F (fun h' => hd (hit_mono h' hle))
    · have hle : 32 ≤ 2 ^ j := by
        have := Nat.pow_le_pow_right (show 2 > 0 by decide) (show 5 ≤ j by omega)
        have h32' : 2 ^ 5 = 32 := by decide
        omega
      exact gain_eq_zero_of_hit c F (hit_mono h32 hle)
  have hnl : ∀ i, i < J → ¬ Lost c F i := by
    intro i _ hi
    obtain ⟨hs, h3i⟩ := lost_struct c hF hi
    by_cases hi3 : i ≤ 3
    · have hp : 2 ^ i ≤ 8 := by
        have := Nat.pow_le_pow_right (show 2 > 0 by decide) hi3
        have h8 : 2 ^ 3 = 8 := by decide
        omega
      rcases hcase with ⟨hd, _, _⟩ | ⟨hd, _, _⟩ <;> rcases hs with ⟨ha, _, hc⟩ | ⟨ha, _, hc⟩
      · exact hd (hit_mono ha (by omega))
      · exact hd (hit_mono hc (by omega))
      · exact hd (hit_mono hc (by omega))
      · exact hd (hit_mono ha (by omega))
    · have hp : 16 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (show 2 > 0 by decide) (show 4 ≤ i by omega)
        have h16 : 2 ^ 4 = 16 := by decide
        omega
      exact h3i (hit_mono h32 (by omega))
  rcases hgl with h1 | ⟨i, hi, hli⟩
  · omega
  · exact hnl i hi hli

/-- A comparator that adds exactly one keeps `QB`, if `P4` and `P34` fail after it. -/
theorem qb_step {n k J : Nat} (hJ : 3 < J) (c : Comparator n) {F : (Nat → Nat) → Nat → Nat} (hM : VMono F)
    (hF : V01 F) {E : Nat → Prop} (hO : OccE n J F E) (hI : ClsInv n J F E)
    (ht : potC n k J (fun x => c.apply (F x)) (stepE c F E) = potC n k J F E + 1)
    (hn4 : ¬ P4 n (fun x => c.apply (F x)) (stepE c F E)) (hn34 : ¬ P34 n (fun x => c.apply (F x)) (stepE c F E))
    (h : QB n F E) : QB n (fun x => c.apply (F x)) (stepE c F E) := by
  intro hE3'
  have hlo : c.lo < n := Nat.lt_trans c.lt c.bound
  have hno2' : ¬ Occ n (fun x => c.apply (F x)) 2 := fun h' => hn34 ⟨hE3', h'⟩
  obtain ⟨hE3or, hno3'⟩ := hE3'
  by_cases hS3 : Occ n F 3
  · -- class 3 is emptied now
    have hlost : Lost c F 3 := ⟨hS3, hno3'⟩
    obtain ⟨hs, h24⟩ := lost_struct c hF hlost
    have hE2 : E 2 := by
      apply hI 2 (by omega)
      rcases hs with ⟨_, hd, _⟩ | ⟨_, hd, _⟩
      · exact ⟨c.hi, c.bound, fun h' => hd (hit_mono h' (by decide))⟩
      · exact ⟨c.lo, hlo, fun h' => hd (hit_mono h' (by decide))⟩
    have hW4 : ∀ l, l < n → ¬ W4 n (fun x => c.apply (F x)) l :=
      fun l hl hw => hn4 ⟨⟨Or.inl hE2, hno2'⟩, l, hl, hw⟩
    -- the helper is hit at level 3, so the moved line lands in the band
    have hhelp : (Hit n F c.lo 3 ∧ Hit n F c.hi 24) ∨ (Hit n F c.hi 3 ∧ Hit n F c.lo 24) := by
      rcases hs with ⟨hx8, hy8, hy24⟩ | ⟨hx8, hy8, hy24⟩
      · by_cases hx3 : Hit n F c.lo 3
        · exact Or.inl ⟨hx3, hy24⟩
        · exfalso
          have hd3 : ¬ Hit n (fun x => c.apply (F x)) c.hi 3 := by
            rw [hit_hi c hF]
            rintro (h' | h')
            · exact hx3 h'
            · exact hy8 (hit_mono h' (by decide))
          by_cases h4 : Hit n (fun x => c.apply (F x)) c.hi 4
          · exact hW4 c.hi c.bound ⟨hd3, h4⟩
          · exact hno2' ⟨c.hi, c.bound, h4, by rw [hit_hi c hF]; exact Or.inl (hit_mono hx8 (by decide))⟩
      · by_cases hx3 : Hit n F c.hi 3
        · exact Or.inr ⟨hx3, hy24⟩
        · exfalso
          have hd3 : ¬ Hit n (fun x => c.apply (F x)) c.hi 3 := by
            rw [hit_hi c hF]
            rintro (h' | h')
            · exact hy8 (hit_mono h' (by decide))
            · exact hx3 h'
          by_cases h4 : Hit n (fun x => c.apply (F x)) c.hi 4
          · exact hW4 c.hi c.bound ⟨hd3, h4⟩
          · exact hno2' ⟨c.hi, c.bound, h4, by rw [hit_hi c hF]; exact Or.inr (hit_mono hx8 (by decide))⟩
    have hor3 : Hit n (fun x => c.apply (F x)) c.hi 3 := by
      rw [hit_hi c hF]
      rcases hhelp with ⟨hx3, _⟩ | ⟨hx3, _⟩
      · exact Or.inl hx3
      · exact Or.inr hx3
    refine ⟨⟨c.lo, hlo, h24, ?_⟩, ?_⟩
    · rcases hhelp with ⟨hx3, hy24⟩ | ⟨hx3, hy24⟩
      · exact hit_mono (hit_union c hM hF hx3 hy24) (by decide)
      · exact hit_mono (hit_union c hM hF hy24 hx3) (by decide)
    · intro l hl ⟨hd3, hh24⟩
      by_cases e1 : l = c.lo
      · subst e1
        exact h24 hh24
      · by_cases e2 : l = c.hi
        · subst e2
          exact hd3 hor3
        · rw [hit_other c F e1 e2] at hd3 hh24
          by_cases h4 : Hit n F l 4
          · exact hW4 l hl ⟨by rwa [hit_other c F e1 e2], by rwa [hit_other c F e1 e2]⟩
          · by_cases h12 : Hit n F l 12
            · exact hno2' ⟨l, hl, by rwa [hit_other c F e1 e2], by rw [hit_other c F e1 e2]; exact h12⟩
            · exact hno3' ⟨l, hl, by rw [hit_other c F e1 e2]; exact fun h' => h12 (hit_mono h' (by decide)),
                by rw [hit_other c F e1 e2]; exact hh24⟩
  · -- class 3 was empty already
    have hE3 : E 3 := hE3or.resolve_right hno3'
    obtain ⟨⟨b, hb, hbd, hbh⟩, hmid⟩ := h ⟨hE3, hS3⟩
    have hE2 : E 2 := hI 2 (by omega) ⟨b, hb, fun h' => hbd (hit_mono h' (by decide))⟩
    have hW4 : ∀ l, l < n → ¬ W4 n (fun x => c.apply (F x)) l :=
      fun l hl hw => hn4 ⟨⟨Or.inl hE2, hno2'⟩, l, hl, hw⟩
    -- a line hit at level 24 before the comparator is hit at level 3
    have h3of24 : ∀ l, l < n → Hit n F l 24 → Hit n F l 3 := fun l hl h' =>
      Classical.byContradiction fun h3 => hmid l hl ⟨h3, h'⟩
    refine ⟨?_, ?_⟩
    · -- a band line after the comparator
      by_cases e1 : b = c.lo
      · subst e1
        by_cases hz : Hit n F c.hi 24
        · exact absurd ht (not_tight_band c hM hF hO (Or.inl ⟨hbd, hbh, h3of24 c.hi c.bound hz⟩))
        · refine ⟨c.hi, c.bound, ?_, ?_⟩
          · rw [hit_hi c hF]
            rintro (h' | h')
            · exact hbd h'
            · exact hz h'
          · rw [hit_hi c hF]
            exact Or.inl hbh
      · by_cases e2 : b = c.hi
        · subst e2
          by_cases hz : Hit n F c.lo 24
          · exact absurd ht (not_tight_band c hM hF hO (Or.inr ⟨hbd, hbh, h3of24 c.lo hlo hz⟩))
          · refine ⟨c.hi, c.bound, ?_, ?_⟩
            · rw [hit_hi c hF]
              rintro (h' | h')
              · exact hz h'
              · exact hbd h'
            · rw [hit_hi c hF]
              exact Or.inr hbh
        · exact ⟨b, hb, by rwa [hit_other c F e1 e2], by rwa [hit_other c F e1 e2]⟩
    · -- no line has its weight in [4, 24] after the comparator
      intro l hl ⟨hd3, hh24⟩
      by_cases e1 : l = c.lo
      · subst e1
        obtain ⟨hl24, hh24'⟩ := hit_lo c hF hh24
        have h6 : Hit n (fun x => c.apply (F x)) c.lo (3 + 3) :=
          hit_union c hM hF (h3of24 c.lo hlo hl24) (h3of24 c.hi c.bound hh24')
        by_cases h4 : Hit n (fun x => c.apply (F x)) c.lo 4
        · exact hW4 c.lo hlo ⟨hd3, h4⟩
        · exact hno2' ⟨c.lo, hlo, h4, hit_mono h6 (by decide)⟩
      · by_cases e2 : l = c.hi
        · subst e2
          rw [hit_hi c hF] at hd3 hh24
          rcases hh24 with h' | h'
          · exact hd3 (Or.inl (h3of24 c.lo hlo h'))
          · exact hd3 (Or.inr (h3of24 c.hi c.bound h'))
        · rw [hit_other c F e1 e2] at hd3 hh24
          exact hmid l hl ⟨hd3, hh24⟩

/-! ## The properties never hold in a tight run with an exact end -/

theorem p34_never {n k J : Nat} (hJ : 3 < J) : ∀ (N : Network n) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop),
    VMono F → V01 F → OccE n J F E → TightRun k J N F E →
    EndOK n (fun x => Network.eval N (F x)) (runE N F E) → ¬ P34 n F E
  | [], F, E, _, _, _, _, hend => by
    have hend' : EndOK n F E := hend
    exact fun h => endOK_occ2 hend' h.2
  | c :: N, F, E, hM, hF, hO, ⟨ht, hrest⟩, hend => by
    have hM1 : VMono (fun x => c.apply (F x)) := fun x y h => c.apply_mono (hM x y h)
    have hF1 : V01 (fun x => c.apply (F x)) := fun x h => c.apply_le_one (hF x h)
    exact fun h => p34_never hJ N _ _ hM1 hF1 (occE_step c F E) hrest hend (p34_step hJ c hM hF hO ht h)

theorem p4_never {n k J : Nat} (hJ : 3 < J) : ∀ (N : Network n) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop),
    VMono F → V01 F → OccE n J F E → TightRun k J N F E →
    EndOK n (fun x => Network.eval N (F x)) (runE N F E) → ¬ P4 n F E
  | [], F, E, _, _, _, _, hend => by
    have hend' : EndOK n F E := hend
    exact fun ⟨_, l, hl, hw⟩ => endOK_w4 hend' hl hw
  | c :: N, F, E, hM, hF, hO, ⟨ht, hrest⟩, hend => by
    have hM1 : VMono (fun x => c.apply (F x)) := fun x y h => c.apply_mono (hM x y h)
    have hF1 : V01 (fun x => c.apply (F x)) := fun x h => c.apply_le_one (hF x h)
    exact fun h => p4_never hJ N _ _ hM1 hF1 (occE_step c F E) hrest hend (p4_step hJ c hM hF hO ht h)

theorem band_never {n k J : Nat} (hJ : 3 < J) : ∀ (N : Network n) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop),
    VMono F → V01 F → OccE n J F E → ClsInv n J F E → TightRun k J N F E →
    EndOK n (fun x => Network.eval N (F x)) (runE N F E) → QB n F E → False
  | [], F, E, _, _, _, _, _, hend, hq => by
    have hend' : EndOK n F E := hend
    obtain ⟨⟨l, hl, hb⟩, _⟩ := hq ⟨hend'.2.2, endOK_occ3 hend'⟩
    exact endOK_band hend' hl hb
  | c :: N, F, E, hM, hF, hO, hI, ⟨ht, hrest⟩, hend, hq => by
    have hM1 : VMono (fun x => c.apply (F x)) := fun x y h => c.apply_mono (hM x y h)
    have hF1 : V01 (fun x => c.apply (F x)) := fun x h => c.apply_le_one (hF x h)
    have hn4 := p4_never hJ N _ _ hM1 hF1 (occE_step c F E) hrest hend
    have hn34 := p34_never hJ N _ _ hM1 hF1 (occE_step c F E) hrest hend
    exact band_never hJ N _ _ hM1 hF1 (occE_step c F E) (clsInv_step c hM hF hI) hrest hend
      (qb_step hJ c hM hF hO hI ht hn4 hn34 hq)

/-! ## An exact end -/

theorem vsum_ge_succ2 {f : Nat → Nat} {m n a b : Nat} (hmn : m ≤ n) (hb0 : ∀ j, j < m → f j = 1) (ha : m ≤ a)
    (han : a < n) (hb : m ≤ b) (hbn : b < n) (hab : a ≠ b) (hfa : f a = 1) (hfb : f b = 1) : m + 2 ≤ vsum n f := by
  have hsplit := vsum_split f m (n - m)
  rw [show m + (n - m) = n by omega] at hsplit
  have h1 := vsum_const_one m hb0
  have h2 : f (m + (a - m)) + f (m + (b - m)) ≤ vsum (n - m) (fun j => f (m + j)) := by
    rcases Nat.lt_or_ge (a - m) (b - m) with h | h
    · exact two_le_vsum (n := n - m) (fun j => f (m + j)) h (by omega)
    · have h' : b - m < a - m := by omega
      have := two_le_vsum (n := n - m) (fun j => f (m + j)) h' (by omega)
      omega
  rw [show m + (a - m) = a by omega, show m + (b - m) = b by omega] at h2
  omega

/-- At the end of a selector, an output line that is dark at level 3 adds one more dark line at level 1. -/
theorem potC_end_out3 {t n k J : Nat} (htn : t + 1 ≤ n) (hk2 : 2 ^ k < 2 * (t + 1)) (hJ : 3 * 2 ^ J ≤ 2 * t)
    (hJk : J ≤ k) (hk1 : 1 ≤ k) (ht3 : 3 ≤ t) {N : Network n} (hN : Selects t n N) {E : Nat → Prop}
    (hI : ClsInv n J (fun x => Network.eval N x) E) {l0 : Nat} (hl0 : n - t ≤ l0) (hl0n : l0 < n)
    (hd0 : ¬ Hit n (fun x => Network.eval N x) l0 3) :
    (n - t) * k + J + 1 ≤ potC n k J (fun x => Network.eval N x) E := by
  have ht : t ≤ n := by omega
  have hlev : ∀ j, j < k → 2 ^ j ≤ t := fun j hj => by
    have := Nat.pow_le_pow_right (show 2 > 0 by decide) (show j + 1 ≤ k by omega)
    rw [Nat.pow_succ] at this
    omega
  have hcls : ∀ i, i < J → 3 * 2 ^ i ≤ t := fun i hi => by
    have := Nat.pow_le_pow_right (show 2 > 0 by decide) (show i + 1 ≤ J by omega)
    rw [Nat.pow_succ] at this
    omega
  have hbot : ∀ l s, l < n - t → s ≤ t → ¬ Hit n (fun x => Network.eval N x) l s := by
    rintro l s hl hs ⟨x, hx1, hx2, hx3⟩
    have := one_on_top hN ht hx1 (Nat.le_trans hx2 hs) (by omega) hx3
    omega
  have hE : ∀ i, i < J → E i := fun i hi =>
    hI i hi ⟨0, by omega, hbot 0 (2 ^ i) (by omega) (hlev i (by omega))⟩
  have hlevel : ∀ j, j < k → n - t + (if j < J ∧ Occ n (fun x => Network.eval N x) j then 1 else 0) +
      (if j = 0 then 1 else 0) ≤ dark n (fun x => Network.eval N x) (2 ^ j) := by
    intro j hj
    unfold dark
    have hb0 : ∀ l', l' < n - t → (if Hit n (fun x => Network.eval N x) l' (2 ^ j) then 0 else 1) = 1 :=
      fun l' hl' => ite_eq_right (hbot l' (2 ^ j) hl' (hlev j hj))
    by_cases hj0 : j = 0
    · subst hj0
      have hf0 : (if Hit n (fun x => Network.eval N x) l0 (2 ^ 0) then 0 else 1) = 1 :=
        ite_eq_right (fun h' => hd0 (hit_mono h' (by decide)))
      rw [ite_eq_left (rfl : (0 : Nat) = 0)]
      by_cases ho : 0 < J ∧ Occ n (fun x => Network.eval N x) 0
      · rw [ite_eq_left ho]
        obtain ⟨l, hl, hd, hh⟩ := ho.2
        have hlt : n - t ≤ l := by
          obtain ⟨x, hx1, hx2, hx3⟩ := hh
          exact one_on_top hN ht hx1 (Nat.le_trans hx2 (by omega)) hl hx3
        have hne : l0 ≠ l := fun e => hd0 (e ▸ hh)
        have := vsum_ge_succ2 (by omega) hb0 hl0 hl0n hlt hl hne hf0 (ite_eq_right hd)
        omega
      · rw [ite_eq_right ho]
        have := vsum_ge_succ (by omega) hb0 hl0 hl0n hf0
        omega
    · rw [ite_eq_right hj0, Nat.add_zero]
      by_cases ho : j < J ∧ Occ n (fun x => Network.eval N x) j
      · rw [ite_eq_left ho]
        obtain ⟨l, hl, hd, hh⟩ := ho.2
        have hlt : n - t ≤ l := by
          obtain ⟨x, hx1, hx2, hx3⟩ := hh
          exact one_on_top hN ht hx1 (Nat.le_trans hx2 (hcls j ho.1)) hl hx3
        exact vsum_ge_succ (by omega) hb0 hlt hl (ite_eq_right hd)
      · rw [ite_eq_right ho, Nat.add_zero]
        exact vsum_ge (by omega) hb0
  have h1 := vsum_le_vsum k hlevel
  have h2 := vsum_add (fun j => n - t + (if j < J ∧ Occ n (fun x => Network.eval N x) j then 1 else 0))
    (fun j => if j = 0 then 1 else 0) k
  have h2' := vsum_add (fun _ => n - t) (fun j => if j < J ∧ Occ n (fun x => Network.eval N x) j then 1 else 0) k
  have h3 := vsum_const (n - t) k
  have h0 : vsum k (fun j => if j = 0 then 1 else 0) = 1 := by
    rw [vsum_ind 0 k, ite_eq_left (show 0 < k by omega)]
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

/-- For t = 2^k with k ≥ 5 and n ≥ t + 1: U_t(n) ≥ (n - t)(k + 1) + k. -/
theorem select_lower_pow2_ge5 (k n : Nat) (hk : 5 ≤ k) (hn : 2 ^ k + 1 ≤ n) (N : Network n) (hN : Selects (2 ^ k) n N) :
    (n - 2 ^ k) * (k + 1) + k ≤ N.length := by
  apply Classical.byContradiction
  intro hlt
  have hpos := Nat.two_pow_pos k
  have e1 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  have e2 : 2 ^ (k - 1 + 1) = 2 ^ (k - 1) * 2 := Nat.pow_succ 2 (k - 1)
  rw [show k - 1 + 1 = k by omega] at e2
  have h32 : 32 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (show 2 > 0 by decide) hk
    have h5 : 2 ^ 5 = 32 := by decide
    omega
  have hJ3 : 3 < k - 1 := by omega
  have hD := select_lower_pow2 k n (by omega) hn N hN
  have hM0 : Alek.VMono (fun x => x) := fun x y h => h
  have hF0 : Alek.V01 (fun x => x) := fun x h => h
  -- the run from the start
  have hle : Alek.potC n (k + 1) (k - 1) (fun x => Network.eval N x) (Alek.runE N (fun x => x) (fun _ => False)) ≤
      Alek.potC n (k + 1) (k - 1) (fun x => x) (fun _ => False) + N.length :=
    Alek.potC_run_le (k + 1) (k - 1) N (fun x => x) (fun _ => False) hM0 hF0
  have h0 := Alek.potC_id n (k + 1) (k - 1)
  have hI : Alek.ClsInv n (k - 1) (fun x => Network.eval N x) (Alek.runE N (fun x => x) (fun _ => False)) :=
    Alek.clsInv_run N (fun x => x) (fun _ => False) hM0 hF0 (Alek.clsInv_id n (k - 1))
  have hend := Alek.potC_end hn (show 2 ^ (k + 1) < 2 * (2 ^ k + 1) by omega)
    (show 3 * 2 ^ (k - 1) ≤ 2 * 2 ^ k by omega) (show k - 1 ≤ k + 1 by omega) hN hI
  -- every comparator adds exactly one
  have htight : Alek.TightRun (k + 1) (k - 1) N (fun x => x) (fun _ => False) :=
    Alek.tight_of_eq (k + 1) (k - 1) N (fun x => x) (fun _ => False) hM0 hF0 (by
      show Alek.potC n (k + 1) (k - 1) (fun x => x) (fun _ => False) + N.length ≤
        Alek.potC n (k + 1) (k - 1) (fun x => Network.eval N x) (Alek.runE N (fun x => x) (fun _ => False))
      omega)
  -- at the exact end every output line is hit at level 3
  have hout : ∀ l, n - 2 ^ k ≤ l → l < n → Alek.Hit n (fun x => Network.eval N x) l 3 := by
    intro l hl hln
    apply Classical.byContradiction
    intro hd
    have := Alek.potC_end_out3 hn (show 2 ^ (k + 1) < 2 * (2 ^ k + 1) by omega)
      (show 3 * 2 ^ (k - 1) ≤ 2 * 2 ^ k by omega) (show k - 1 ≤ k + 1 by omega) (by omega) (by omega) hN hI hl hln hd
    omega
  have hbot : ∀ l, l < n - 2 ^ k → ¬ Alek.Hit n (fun x => Network.eval N x) l 29 := by
    rintro l hl ⟨x, hx1, hx2, hx3⟩
    have := one_on_top hN (by omega) hx1 (by omega) (by omega) hx3
    omega
  have hEnd : Alek.EndOK n (fun x => Network.eval N x) (Alek.runE N (fun x => x) (fun _ => False)) := by
    refine ⟨fun l hl => ?_, hI 2 (by omega) ⟨0, by omega, fun h => hbot 0 (by omega) (Alek.hit_mono h (by decide))⟩,
      hI 3 (by omega) ⟨0, by omega, fun h => hbot 0 (by omega) (Alek.hit_mono h (by decide))⟩⟩
    by_cases hl' : l < n - 2 ^ k
    · exact Or.inl (hbot l hl')
    · exact Or.inr (hout l (by omega) hl)
  exact Alek.band_never hJ3 N (fun x => x) (fun _ => False) hM0 hF0 (Alek.occE_id n (k - 1))
    (Alek.clsInv_id n (k - 1)) htight hEnd (fun h => h.1.elim)

end LTP.Select
