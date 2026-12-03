module

public import LTP.Select.Alek3
public import LTP.Select.MaxStep
public import LTP.Select.Alek4

@[expose] public section

/-!
# The top band: 2k - 5 more for t = 2^k, k ≥ 4

For t = 2^k with k ≥ 4, every network that selects the t largest of n inputs, n ≥ t + 1, has at least
(n - t)(k + 1) + 2k - 5 comparators (`select_lower_pow2_band`). For 2^k ≤ t < 2^(k+1) with k ≥ 4 the bound is
(n - t)(k + 1) + (t - 2^k) + 2k - 5 (`select_lower_general_band`, by the induction of LTP/Select/MaxStep.lean), and for
t = 64 it is U_64(n) ≥ 7n - 441 (`U64_lower_7n_sub_441`).

A line has weight w if it is hit at level w and dark at level w - 1. With the levels 1, 2, …, 2^k and the classes
0, …, k - 2 of LTP/Select/Alek2.lean, the number of comparators is the potential `potC` at the end plus the deficit
`DefRun`, the sum over the comparators of one minus the growth of `potC` (`potC_run_eq`). Let h = 2^(k-2): class k - 2
holds the weights in (h, 3h], and the band holds those in (3h, 4h].
* At the end every output line v adds its dark levels less its classes (`potC_end_dfct`). An output in class k - 2 or
  in the band already gives the bound.
* Otherwise all outputs have weight at most h; let A be the largest. Take the last comparator that empties class k - 2
  (`split_last`). After it no line has its weight in (A, h] (`midA_never`), the moved line lands in (3h, 3h + A]
  (`tau_band`), and no line enters the band. A band line of weight at most v can only move with a helper of weight at
  most A; if it stays in the band the comparator is a pure waste and adds one to the deficit (`band_waste`). So the
  deficit is at least (4h - v) / A while some line has its weight in (3h, v] (`band_count`), and at least
  (h - A) / A in all.
* The dark levels of the output of weight A, less its classes, plus (h - A) / A are at least k - 4 (`band_arith`).
-/

namespace LTP.Select

open LTP

namespace Alek

open Classical

/-! ## Runs: the deficit, appending, and the last time a class is emptied -/

/-- The deficit of a run: the sum over its comparators of one minus the growth of `potC`. -/
noncomputable def DefRun {n : Nat} (k J : Nat) : Network n → ((Nat → Nat) → Nat → Nat) → (Nat → Prop) → Nat
  | [], _, _ => 0
  | c :: N, F, E => (potC n k J F E + 1 - potC n k J (fun x => c.apply (F x)) (stepE c F E)) +
      DefRun k J N (fun x => c.apply (F x)) (stepE c F E)

theorem potC_run_eq {n : Nat} (k J : Nat) : ∀ (N : Network n) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop),
    VMono F → V01 F →
    potC n k J (fun x => Network.eval N (F x)) (runE N F E) + DefRun k J N F E = potC n k J F E + N.length
  | [], _, _, _, _ => rfl
  | c :: N, F, E, hM, hF => by
    have hM1 : VMono (fun x => c.apply (F x)) := fun x y h => c.apply_mono (hM x y h)
    have hF1 : V01 (fun x => c.apply (F x)) := fun x h => c.apply_le_one (hF x h)
    have ih : potC n k J (fun x => Network.eval N (c.apply (F x))) (runE N (fun x => c.apply (F x)) (stepE c F E)) +
        DefRun k J N (fun x => c.apply (F x)) (stepE c F E) =
        potC n k J (fun x => c.apply (F x)) (stepE c F E) + N.length := potC_run_eq k J N _ _ hM1 hF1
    have hs : potC n k J (fun x => c.apply (F x)) (stepE c F E) ≤ potC n k J F E + 1 := potC_step c hM hF k J E
    show potC n k J (fun x => Network.eval N (c.apply (F x))) (runE N (fun x => c.apply (F x)) (stepE c F E)) +
        ((potC n k J F E + 1 - potC n k J (fun x => c.apply (F x)) (stepE c F E)) +
          DefRun k J N (fun x => c.apply (F x)) (stepE c F E)) = potC n k J F E + (N.length + 1)
    omega

theorem runE_append {n : Nat} : ∀ (N1 N2 : Network n) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop),
    runE (N1 ++ N2) F E = runE N2 (fun x => Network.eval N1 (F x)) (runE N1 F E)
  | [], _, _, _ => rfl
  | c :: N1, N2, F, E => runE_append N1 N2 (fun x => c.apply (F x)) (stepE c F E)

theorem defRun_append {n : Nat} (k J : Nat) : ∀ (N1 N2 : Network n) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop),
    DefRun k J (N1 ++ N2) F E = DefRun k J N1 F E + DefRun k J N2 (fun x => Network.eval N1 (F x)) (runE N1 F E)
  | [], N2, F, E => by
    show DefRun k J N2 F E = 0 + DefRun k J N2 (fun x => F x) E
    rw [Nat.zero_add]
  | c :: N1, N2, F, E => by
    show (potC n k J F E + 1 - potC n k J (fun x => c.apply (F x)) (stepE c F E)) +
        DefRun k J (N1 ++ N2) (fun x => c.apply (F x)) (stepE c F E) =
      ((potC n k J F E + 1 - potC n k J (fun x => c.apply (F x)) (stepE c F E)) +
        DefRun k J N1 (fun x => c.apply (F x)) (stepE c F E)) +
      DefRun k J N2 (fun x => Network.eval N1 (c.apply (F x))) (runE N1 (fun x => c.apply (F x)) (stepE c F E))
    rw [defRun_append k J N1 N2]
    omega

/-- Class `i` has a line at some state of the run, the first one included. -/
def OccSome {n : Nat} (i : Nat) : Network n → ((Nat → Nat) → Nat → Nat) → (Nat → Prop) → Prop
  | [], F, _ => Occ n F i
  | c :: N, F, E => Occ n F i ∨ OccSome i N (fun x => c.apply (F x)) (stepE c F E)

/-- Class `i` has no line at any state of the run, the first one included. -/
def NeverOcc {n : Nat} (i : Nat) : Network n → ((Nat → Nat) → Nat → Nat) → (Nat → Prop) → Prop
  | [], F, _ => ¬ Occ n F i
  | c :: N, F, E => ¬ Occ n F i ∧ NeverOcc i N (fun x => c.apply (F x)) (stepE c F E)

theorem occSome_of_occ {n i : Nat} : ∀ (N : Network n) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop),
    Occ n F i → OccSome i N F E
  | [], _, _, h => h
  | _ :: _, _, _, h => Or.inl h

theorem neverOcc_head {n i : Nat} : ∀ (N : Network n) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop),
    NeverOcc i N F E → ¬ Occ n F i
  | [], _, _, h => h
  | _ :: _, _, _, h => h.1

theorem neverOcc_of_not {n i : Nat} : ∀ (N : Network n) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop),
    ¬ OccSome i N F E → NeverOcc i N F E
  | [], _, _, h => h
  | _ :: N, _, _, h => ⟨fun h' => h (Or.inl h'), neverOcc_of_not N _ _ (fun h' => h (Or.inr h'))⟩

theorem runE_occSome {n i : Nat} : ∀ (N : Network n) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop),
    runE N F E i → E i ∨ OccSome i N F E
  | [], _, _, h => Or.inl h
  | c :: N, F, E, h => by
    rcases runE_occSome N (fun x => c.apply (F x)) (stepE c F E) h with h1 | h1
    · rcases h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inr (occSome_of_occ N _ _ h2))
    · exact Or.inr (Or.inr h1)

/-- The last state of a run where class `i` has a line, and the comparator that empties it for good. -/
theorem split_last {n : Nat} (i : Nat) : ∀ (N : Network n) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop),
    OccSome i N F E → ¬ Occ n (fun x => Network.eval N (F x)) i →
    ∃ (N1 : Network n) (c : Comparator n) (N2 : Network n), N = N1 ++ c :: N2 ∧
      Occ n (fun x => Network.eval N1 (F x)) i ∧
      NeverOcc i N2 (fun x => c.apply (Network.eval N1 (F x))) (stepE c (fun x => Network.eval N1 (F x)) (runE N1 F E))
  | [], _, _, h, hend => absurd h hend
  | c :: N, F, E, h, hend => by
    by_cases hs : OccSome i N (fun x => c.apply (F x)) (stepE c F E)
    · obtain ⟨N1, c', N2, e, h1, h2⟩ := split_last i N _ _ hs hend
      exact ⟨c :: N1, c', N2, by rw [e]; rfl, h1, h2⟩
    · have h0 : Occ n F i := Or.resolve_right h hs
      exact ⟨[], c, N, rfl, h0, neverOcc_of_not N _ _ hs⟩

/-! ## After the last emptying of a class -/

/-- Some line has its weight in (A, h]. -/
def MidA (n : Nat) (F : (Nat → Nat) → Nat → Nat) (A h : Nat) : Prop := ∃ l, l < n ∧ ¬ Hit n F l A ∧ Hit n F l h

/-- Some line has its weight in (3h, v]. -/
def BandV (n : Nat) (F : (Nat → Nat) → Nat → Nat) (h v : Nat) : Prop :=
  ∃ l, l < n ∧ ¬ Hit n F l (3 * h) ∧ Hit n F l v

theorem bandV_mono {n : Nat} {F : (Nat → Nat) → Nat → Nat} {h v w : Nat} (hb : BandV n F h v) (hvw : v ≤ w) :
    BandV n F h w := by
  obtain ⟨l, hl, h3, hv⟩ := hb
  exact ⟨l, hl, h3, hit_mono hv hvw⟩

/-- While class `T` stays empty, a line of weight in (A, 2^T] keeps one. -/
theorem midA_step {n : Nat} (c : Comparator n) {F : (Nat → Nat) → Nat → Nat} (hM : VMono F) (hF : V01 F)
    {A T : Nat} (hA : A ≤ 2 ^ T) (hno : ¬ Occ n (fun x => c.apply (F x)) T) (h : MidA n F A (2 ^ T)) :
    MidA n (fun x => c.apply (F x)) A (2 ^ T) := by
  obtain ⟨l, hl, hlA, hlh⟩ := h
  have hlo : c.lo < n := Nat.lt_trans c.lt c.bound
  by_cases e1 : l = c.lo
  · subst e1
    by_cases hy : Hit n F c.hi A
    · have hand : Hit n (fun x => c.apply (F x)) c.lo (2 ^ T + A) := hit_union c hM hF hlh hy
      have hdA : ¬ Hit n (fun x => c.apply (F x)) c.lo A := fun h' => hlA (hit_lo c hF h').1
      by_cases hh : Hit n (fun x => c.apply (F x)) c.lo (2 ^ T)
      · exact ⟨c.lo, hlo, hdA, hh⟩
      · exact absurd ⟨c.lo, hlo, hh, hit_mono hand (by omega)⟩ hno
    · refine ⟨c.hi, c.bound, ?_, ?_⟩
      · rw [hit_hi c hF]
        rintro (h' | h')
        · exact hlA h'
        · exact hy h'
      · rw [hit_hi c hF]
        exact Or.inl hlh
  · by_cases e2 : l = c.hi
    · subst e2
      by_cases hy : Hit n F c.lo A
      · have hand : Hit n (fun x => c.apply (F x)) c.lo (A + 2 ^ T) := hit_union c hM hF hy hlh
        have hdA : ¬ Hit n (fun x => c.apply (F x)) c.lo A := fun h' => hlA (hit_lo c hF h').2
        by_cases hh : Hit n (fun x => c.apply (F x)) c.lo (2 ^ T)
        · exact ⟨c.lo, hlo, hdA, hh⟩
        · exact absurd ⟨c.lo, hlo, hh, hit_mono hand (by omega)⟩ hno
      · refine ⟨c.hi, c.bound, ?_, ?_⟩
        · rw [hit_hi c hF]
          rintro (h' | h')
          · exact hy h'
          · exact hlA h'
        · rw [hit_hi c hF]
          exact Or.inr hlh
    · exact ⟨l, hl, by rwa [hit_other c F e1 e2], by rwa [hit_other c F e1 e2]⟩

theorem midA_never {n A T : Nat} (hA : A ≤ 2 ^ T) : ∀ (R : Network n) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop),
    VMono F → V01 F → NeverOcc T R F E → ¬ MidA n (fun x => Network.eval R (F x)) A (2 ^ T) →
    ¬ MidA n F A (2 ^ T)
  | [], _, _, _, _, _, hend => hend
  | c :: R, F, E, hM, hF, hN, hend => by
    have hM1 : VMono (fun x => c.apply (F x)) := fun x y h => c.apply_mono (hM x y h)
    have hF1 : V01 (fun x => c.apply (F x)) := fun x h => c.apply_le_one (hF x h)
    obtain ⟨_, hN2⟩ := hN
    exact fun h => midA_never hA R _ _ hM1 hF1 hN2 hend (midA_step c hM hF hA (neverOcc_head R _ _ hN2) h)

/-- A band line meeting a line hit at `A`, with its new weight still in the band: a pure waste. -/
theorem band_waste {n K J T : Nat} (hJ : J = T + 1) (hK : K = T + 3) (c : Comparator n)
    {F : (Nat → Nat) → Nat → Nat} (hM : VMono F) (hF : V01 F) {E : Nat → Prop} (hO : OccE n J F E) {A v : Nat}
    (hv : v + A ≤ 4 * 2 ^ T)
    (hcase : (¬ Hit n F c.lo (3 * 2 ^ T) ∧ Hit n F c.lo v ∧ Hit n F c.hi A) ∨
      (¬ Hit n F c.hi (3 * 2 ^ T) ∧ Hit n F c.hi v ∧ Hit n F c.lo A)) :
    potC n K J (fun x => c.apply (F x)) (stepE c F E) = potC n K J F E := by
  have hsp := potC_split c hF K J hO
  have h4 : Hit n (fun x => c.apply (F x)) c.lo (4 * 2 ^ T) := by
    rcases hcase with ⟨_, hv', hA'⟩ | ⟨_, hv', hA'⟩
    · exact hit_mono (hit_union c hM hF hv' hA') hv
    · exact hit_mono (hit_union c hM hF hA' hv') (by omega)
  have hG : vsum K (fun j => gain c F (2 ^ j)) = 0 := by
    apply vsum_eq_zero
    intro j hj
    show gain c F (2 ^ j) = 0
    by_cases hjT : j ≤ T + 1
    · have hle : 2 ^ j ≤ 3 * 2 ^ T := by
        have := Nat.pow_le_pow_right (show 2 > 0 by decide) hjT
        rw [Nat.pow_succ] at this
        omega
      rcases hcase with ⟨hd, _, _⟩ | ⟨hd, _, _⟩
      · exact gain_eq_zero_of_lo c F (fun h' => hd (hit_mono h' hle))
      · exact gain_eq_zero_of_hi c F (fun h' => hd (hit_mono h' hle))
    · have hjeq : j = T + 2 := by omega
      subst hjeq
      have e : 2 ^ (T + 2) = 4 * 2 ^ T := by rw [Nat.pow_succ, Nat.pow_succ]; omega
      exact gain_eq_zero_of_hit c F (by rw [e]; exact h4)
  have hL : vsum J (fun i => if Lost c F i then 1 else 0) = 0 := by
    apply vsum_eq_zero
    intro i hi
    apply ite_eq_right
    intro hli
    obtain ⟨hs, _⟩ := lost_struct c hF hli
    have hle : 2 ^ i ≤ 2 ^ T := Nat.pow_le_pow_right (by decide) (by omega)
    rcases hcase with ⟨hd, _, _⟩ | ⟨hd, _, _⟩ <;> rcases hs with ⟨ha, _, hb⟩ | ⟨ha, _, hb⟩
    · exact hd (hit_mono ha (by omega))
    · exact hd (hit_mono hb (by omega))
    · exact hd (hit_mono hb (by omega))
    · exact hd (hit_mono ha (by omega))
  have hR : vsum J (fun i => reent c F E i) = 0 := by
    apply vsum_eq_zero
    intro i hi
    show reent c F E i = 0
    unfold reent
    apply ite_eq_right
    rintro ⟨_, hno, l, hl, hd, hh⟩
    have hle : 2 ^ i ≤ 2 ^ T := Nat.pow_le_pow_right (by decide) (by omega)
    apply hno
    by_cases e1 : l = c.lo
    · subst e1
      exfalso
      obtain ⟨hl3, hh3⟩ := hit_lo c hF hh
      rcases hcase with ⟨hd', _, _⟩ | ⟨hd', _, _⟩
      · exact hd' (hit_mono hl3 (by omega))
      · exact hd' (hit_mono hh3 (by omega))
    · by_cases e2 : l = c.hi
      · subst e2
        rw [hit_hi c hF] at hd hh
        rcases hcase with ⟨hd', _, _⟩ | ⟨hd', _, _⟩
        · rcases hh with h' | h'
          · exact absurd (hit_mono h' (by omega)) hd'
          · exact ⟨c.hi, c.bound, fun h'' => hd (Or.inr h''), h'⟩
        · rcases hh with h' | h'
          · exact ⟨c.lo, Nat.lt_trans c.lt c.bound, fun h'' => hd (Or.inl h''), h'⟩
          · exact absurd (hit_mono h' (by omega)) hd'
      · exact ⟨l, hl, by rwa [hit_other c F e1 e2] at hd, by rwa [hit_other c F e1 e2] at hh⟩
  omega

/-- While class `T` stays empty and no line has its weight in (A, 2^T], a line of weight in (3h, v] costs at least
(4h - v) / A in deficit before the band empties (h = 2^T). -/
theorem band_count {n K J T A : Nat} (hJ : J = T + 1) (hK : K = T + 3) (hA1 : 1 ≤ A) (hAh : A ≤ 2 ^ T) :
    ∀ (R : Network n) (F : (Nat → Nat) → Nat → Nat) (E : Nat → Prop) (v : Nat), VMono F → V01 F → OccE n J F E →
      NeverOcc T R F E → ¬ MidA n (fun x => Network.eval R (F x)) A (2 ^ T) →
      ¬ BandV n (fun x => Network.eval R (F x)) (2 ^ T) (4 * 2 ^ T) →
      BandV n F (2 ^ T) v → v ≤ 4 * 2 ^ T → (4 * 2 ^ T - v) / A ≤ DefRun K J R F E
  | [], _, _, _, _, _, _, _, _, hendB, hB, hv => absurd (bandV_mono hB hv) hendB
  | c :: R, F, E, v, hM, hF, hO, hN, hendM, hendB, hB, hv => by
    have hM1 : VMono (fun x => c.apply (F x)) := fun x y h => c.apply_mono (hM x y h)
    have hF1 : V01 (fun x => c.apply (F x)) := fun x h => c.apply_le_one (hF x h)
    have hmid : ¬ MidA n F A (2 ^ T) := midA_never hAh (c :: R) F E hM hF hN hendM
    obtain ⟨hN1, hN2⟩ := hN
    have ih : ∀ v', BandV n (fun x => c.apply (F x)) (2 ^ T) v' → v' ≤ 4 * 2 ^ T →
        (4 * 2 ^ T - v') / A ≤ DefRun K J R (fun x => c.apply (F x)) (stepE c F E) := fun v' hB' hv' =>
      band_count hJ hK hA1 hAh R (fun x => c.apply (F x)) (stepE c F E) v' hM1 hF1 (occE_step c F E) hN2 hendM
        hendB hB' hv'
    show (4 * 2 ^ T - v) / A ≤ (potC n K J F E + 1 - potC n K J (fun x => c.apply (F x)) (stepE c F E)) +
      DefRun K J R (fun x => c.apply (F x)) (stepE c F E)
    by_cases hB1 : BandV n (fun x => c.apply (F x)) (2 ^ T) v
    · have := ih v hB1 hv
      omega
    · obtain ⟨l, hl, hl3, hlv⟩ := hB
      have hlo : c.lo < n := Nat.lt_trans c.lt c.bound
      have hcase : (¬ Hit n F c.lo (3 * 2 ^ T) ∧ Hit n F c.lo v ∧ Hit n F c.hi A) ∨
          (¬ Hit n F c.hi (3 * 2 ^ T) ∧ Hit n F c.hi v ∧ Hit n F c.lo A) := by
        by_cases e1 : l = c.lo
        · subst e1
          refine Or.inl ⟨hl3, hlv, ?_⟩
          apply Classical.byContradiction
          intro hyA
          by_cases hyh : Hit n F c.hi (2 ^ T)
          · exact hmid ⟨c.hi, c.bound, hyA, hyh⟩
          · by_cases hy3 : Hit n F c.hi (3 * 2 ^ T)
            · exact hN1 ⟨c.hi, c.bound, hyh, hy3⟩
            · apply hB1
              refine ⟨c.hi, c.bound, ?_, ?_⟩
              · rw [hit_hi c hF]
                rintro (h' | h')
                · exact hl3 h'
                · exact hy3 h'
              · rw [hit_hi c hF]
                exact Or.inl hlv
        · by_cases e2 : l = c.hi
          · subst e2
            refine Or.inr ⟨hl3, hlv, ?_⟩
            apply Classical.byContradiction
            intro hyA
            by_cases hyh : Hit n F c.lo (2 ^ T)
            · exact hmid ⟨c.lo, hlo, hyA, hyh⟩
            · by_cases hy3 : Hit n F c.lo (3 * 2 ^ T)
              · exact hN1 ⟨c.lo, hlo, hyh, hy3⟩
              · apply hB1
                refine ⟨c.hi, c.bound, ?_, ?_⟩
                · rw [hit_hi c hF]
                  rintro (h' | h')
                  · exact hy3 h'
                  · exact hl3 h'
                · rw [hit_hi c hF]
                  exact Or.inr hlv
          · exact absurd ⟨l, hl, by rwa [hit_other c F e1 e2], by rwa [hit_other c F e1 e2]⟩ hB1
      by_cases hvA : v + A ≤ 4 * 2 ^ T
      · have hw := band_waste hJ hK c hM hF hO hvA hcase
        have hB2 : BandV n (fun x => c.apply (F x)) (2 ^ T) (v + A) := by
          rcases hcase with ⟨hd, hv', hA'⟩ | ⟨hd, hv', hA'⟩
          · exact ⟨c.lo, hlo, fun h' => hd (hit_lo c hF h').1, hit_union c hM hF hv' hA'⟩
          · exact ⟨c.lo, hlo, fun h' => hd (hit_lo c hF h').2, hit_mono (hit_union c hM hF hA' hv') (by omega)⟩
        have := ih (v + A) hB2 hvA
        have hdiv : (4 * 2 ^ T - v) / A = (4 * 2 ^ T - (v + A)) / A + 1 := by
          rw [show 4 * 2 ^ T - v = (4 * 2 ^ T - (v + A)) + A by omega, Nat.add_div_right _ (by omega)]
        omega
      · have : (4 * 2 ^ T - v) / A = 0 := Nat.div_eq_of_lt (by omega)
        omega

/-- The comparator that empties class `T` for good moves its last line into (3h, 3h + A] (h = 2^T). -/
theorem tau_band {n T A : Nat} (c : Comparator n) {F : (Nat → Nat) → Nat → Nat} (hM : VMono F) (hF : V01 F)
    (hocc : Occ n F T) (hno : ¬ Occ n (fun x => c.apply (F x)) T)
    (hmid : ¬ MidA n (fun x => c.apply (F x)) A (2 ^ T)) (hAh : A ≤ 2 ^ T) :
    BandV n (fun x => c.apply (F x)) (2 ^ T) (3 * 2 ^ T + A) := by
  obtain ⟨hs, h3⟩ := lost_struct c hF (⟨hocc, hno⟩ : Lost c F T)
  have hlo : c.lo < n := Nat.lt_trans c.lt c.bound
  refine ⟨c.lo, hlo, h3, ?_⟩
  rcases hs with ⟨hz, hb, hb3⟩ | ⟨hz, hb, hb3⟩
  · have hzA : Hit n F c.lo A := by
      apply Classical.byContradiction
      intro hzA
      apply hmid
      refine ⟨c.hi, c.bound, ?_, ?_⟩
      · rw [hit_hi c hF]
        rintro (h' | h')
        · exact hzA h'
        · exact hb (hit_mono h' hAh)
      · rw [hit_hi c hF]
        exact Or.inl hz
    exact hit_mono (hit_union c hM hF hzA hb3) (by omega)
  · have hzA : Hit n F c.hi A := by
      apply Classical.byContradiction
      intro hzA
      apply hmid
      refine ⟨c.hi, c.bound, ?_, ?_⟩
      · rw [hit_hi c hF]
        rintro (h' | h')
        · exact hb (hit_mono h' hAh)
        · exact hzA h'
      · rw [hit_hi c hF]
        exact Or.inr hz
    exact hit_mono (hit_union c hM hF hb3 hzA) (by omega)

/-! ## The end of a selector, line by line -/

/-- At the end of a selector, an output line `v` adds its dark levels, less the number of its classes. -/
theorem potC_end_dfct {t n k J : Nat} (htn : t + 1 ≤ n) (hk2 : 2 ^ k < 2 * (t + 1)) (hJ : 3 * 2 ^ J ≤ 2 * t)
    (hJk : J ≤ k) {N : Network n} (hN : Selects t n N) {E : Nat → Prop}
    (hI : ClsInv n J (fun x => Network.eval N x) E) {v : Nat} (hv : n - t ≤ v) (hvn : v < n) :
    (n - t) * k + J + vsum k (fun j => if Hit n (fun x => Network.eval N x) v (2 ^ j) then 0 else 1) ≤
      potC n k J (fun x => Network.eval N x) E +
        vsum J (fun i => if InCls n (fun x => Network.eval N x) v i then 1 else 0) := by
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
      (if Hit n (fun x => Network.eval N x) v (2 ^ j) then 0 else 1) ≤
      dark n (fun x => Network.eval N x) (2 ^ j) +
        (if j < J ∧ InCls n (fun x => Network.eval N x) v j then 1 else 0) := by
    intro j hj
    unfold dark
    have hb0 : ∀ l', l' < n - t → (if Hit n (fun x => Network.eval N x) l' (2 ^ j) then 0 else 1) = 1 :=
      fun l' hl' => ite_eq_right (hbot l' (2 ^ j) hl' (hlev j hj))
    by_cases hvj : Hit n (fun x => Network.eval N x) v (2 ^ j)
    · rw [ite_eq_left hvj, Nat.add_zero]
      by_cases ho : j < J ∧ Occ n (fun x => Network.eval N x) j
      · rw [ite_eq_left ho]
        obtain ⟨l, hl, hd, hh⟩ := ho.2
        have hlt : n - t ≤ l := by
          obtain ⟨x, hx1, hx2, hx3⟩ := hh
          exact one_on_top hN ht hx1 (Nat.le_trans hx2 (hcls j ho.1)) hl hx3
        have := vsum_ge_succ (by omega) hb0 hlt hl (ite_eq_right hd)
        omega
      · rw [ite_eq_right ho, Nat.add_zero]
        have := vsum_ge (f := fun l => if Hit n (fun x => Network.eval N x) l (2 ^ j) then 0 else 1) (n := n)
          (by omega) hb0
        omega
    · rw [ite_eq_right hvj]
      have hfv : (if Hit n (fun x => Network.eval N x) v (2 ^ j) then 0 else 1) = 1 := ite_eq_right hvj
      by_cases ho : j < J ∧ Occ n (fun x => Network.eval N x) j
      · rw [ite_eq_left ho]
        obtain ⟨l, hl, hd, hh⟩ := ho.2
        have hlt : n - t ≤ l := by
          obtain ⟨x, hx1, hx2, hx3⟩ := hh
          exact one_on_top hN ht hx1 (Nat.le_trans hx2 (hcls j ho.1)) hl hx3
        by_cases hvc : j < J ∧ InCls n (fun x => Network.eval N x) v j
        · rw [ite_eq_left hvc]
          have := vsum_ge_succ (by omega) hb0 hv hvn hfv
          omega
        · rw [ite_eq_right hvc, Nat.add_zero]
          have hne : v ≠ l := by
            intro e
            subst e
            exact hvc ⟨ho.1, hd, hh⟩
          have := vsum_ge_succ2 (by omega) hb0 hv hvn hlt hl hne hfv (ite_eq_right hd)
          omega
      · rw [ite_eq_right ho, Nat.add_zero]
        have := vsum_ge_succ (by omega) hb0 hv hvn hfv
        omega
  have h1 := vsum_le_vsum k hlevel
  have h2 := vsum_add (fun j => n - t + (if j < J ∧ Occ n (fun x => Network.eval N x) j then 1 else 0))
    (fun j => if Hit n (fun x => Network.eval N x) v (2 ^ j) then 0 else 1) k
  have h2' := vsum_add (fun _ => n - t) (fun j => if j < J ∧ Occ n (fun x => Network.eval N x) j then 1 else 0) k
  have h2'' := vsum_add (fun j => dark n (fun x => Network.eval N x) (2 ^ j))
    (fun j => if j < J ∧ InCls n (fun x => Network.eval N x) v j then 1 else 0) k
  have h3 := vsum_const (n - t) k
  -- the indicators of `j < J` sum over `J`
  have hcut : ∀ P : Nat → Prop, vsum k (fun j => if j < J ∧ P j then 1 else 0) =
      vsum J (fun j => if P j then 1 else 0) := by
    intro P
    have hs := vsum_split (fun j => if j < J ∧ P j then 1 else 0) J (k - J)
    rw [show J + (k - J) = k by omega] at hs
    have h4 : vsum (k - J) (fun j => if J + j < J ∧ P (J + j) then 1 else 0) = 0 :=
      vsum_eq_zero (k - J) (fun j _ => ite_eq_right (fun h => absurd h.1 (by omega)))
    have h5 : vsum J (fun j => if j < J ∧ P j then 1 else 0) = vsum J (fun j => if P j then 1 else 0) := by
      apply vsum_congr
      intro i hi
      show (if i < J ∧ P i then 1 else 0) = (if P i then 1 else 0)
      by_cases ho : P i
      · rw [ite_eq_left ⟨hi, ho⟩, ite_eq_left ho]
      · rw [ite_eq_right (fun h => ho h.2), ite_eq_right ho]
    omega
  have hc1 := hcut (fun j => Occ n (fun x => Network.eval N x) j)
  have hc2 := hcut (fun j => InCls n (fun x => Network.eval N x) v j)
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

/-! ## Arithmetic -/

theorem exists_least {P : Nat → Prop} : ∀ m, (∃ b, b ≤ m ∧ P b) → ∃ a, P a ∧ ∀ b, b < a → ¬ P b
  | 0, ⟨b, hb, hP⟩ => ⟨0, by rw [show b = 0 by omega] at hP; exact hP, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1, ⟨b, hb, hP⟩ => by
    by_cases hm : ∃ b', b' ≤ m ∧ P b'
    · exact exists_least m hm
    · refine ⟨b, hP, fun b' hb' hPb' => hm ⟨b', by omega, hPb'⟩⟩

theorem three_succ_le (d : Nat) : 3 * (d + 1) ≤ 4 * 2 ^ d := by
  induction d with
  | zero => decide
  | succ d ih =>
    have := Nat.two_pow_pos d
    rw [Nat.pow_succ]
    omega

theorem le_two_pow (d : Nat) : d ≤ 2 ^ d := by
  induction d with
  | zero => decide
  | succ d ih =>
    have := Nat.two_pow_pos d
    rw [Nat.pow_succ]
    omega

/-- The case analysis of the top band: (h - A) / A plus the dark levels of the output of weight A, less its classes,
is at least T - 2, for h = 2^T and A in the half-level given by `i`. -/
theorem band_arith {T A i : Nat} (hT : 2 ≤ T) (hA1 : 1 ≤ A) (hAT : A ≤ 2 ^ T) (hAi : A ≤ 2 ^ i)
    (hmin : ∀ j, j < i → 2 ^ j < A) :
    (if 1 ≤ i then 1 else 0) + (if 2 ≤ i ∧ A ≤ 3 * 2 ^ (i - 2) then 1 else 0) + (T - 2) ≤ i + (2 ^ T - A) / A := by
  have hiT : i ≤ T := by
    apply Classical.byContradiction
    intro h
    have := hmin T (by omega)
    omega
  have hA0 : 0 < A := by omega
  by_cases hi0 : i = 0
  · subst hi0
    have hA : A = 1 := by
      have : (2 : Nat) ^ 0 = 1 := rfl
      omega
    subst hA
    have := le_two_pow T
    have c1 : (if 1 ≤ 0 then 1 else 0) = 0 := ite_eq_right (by omega)
    have c2 : (if 2 ≤ 0 ∧ 1 ≤ 3 * 2 ^ (0 - 2) then 1 else 0) = 0 := ite_eq_right (fun h => absurd h.1 (by omega))
    rw [c1, c2, Nat.div_one]
    have := Nat.two_pow_pos T
    omega
  · by_cases hi1 : i = 1
    · subst hi1
      have h0 := hmin 0 (by omega)
      have hA : A = 2 := by
        have e0 : (2 : Nat) ^ 0 = 1 := rfl
        have e1 : (2 : Nat) ^ 1 = 2 := rfl
        omega
      subst hA
      have c1 : (if 1 ≤ 1 then 1 else 0) = 1 := ite_eq_left (by omega)
      have c2 : (if 2 ≤ 1 ∧ 2 ≤ 3 * 2 ^ (1 - 2) then 1 else 0) = 0 := ite_eq_right (fun h => absurd h.1 (by omega))
      rw [c1, c2]
      -- (2^T - 2) / 2 ≥ T - 2
      have hle : (T - 2) * 2 ≤ 2 ^ T - 2 := by
        obtain ⟨S, rfl⟩ : ∃ S, T = S + 1 := ⟨T - 1, by omega⟩
        have := le_two_pow S
        rw [Nat.pow_succ]
        omega
      have := (Nat.le_div_iff_mul_le (show 0 < 2 by decide)).mpr hle
      omega
    · -- i ≥ 2
      have hi2 : 2 ≤ i := by omega
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, T = d + m + 2 := ⟨T - m - 2, by omega⟩
      have hP : 2 ^ (d + m + 2) = 2 ^ d * (4 * 2 ^ m) := by
        rw [Nat.pow_add, Nat.pow_add]
        have : (2 : Nat) ^ 2 = 4 := rfl
        rw [this, Nat.mul_assoc, Nat.mul_comm (2 ^ m) 4]
      have hm1 := hmin (m + 1) (by omega)
      have em1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
      have hsub : m + 2 - 2 = m := by omega
      rw [hsub]
      have c1 : (if 1 ≤ m + 2 then 1 else 0) = 1 := ite_eq_left (by omega)
      rw [c1]
      by_cases hA3 : A ≤ 3 * 2 ^ m
      · have c2 : (if 2 ≤ m + 2 ∧ A ≤ 3 * 2 ^ m then 1 else 0) = 1 := ite_eq_left ⟨by omega, hA3⟩
        rw [c2]
        -- d ≤ (2^T - A) / A since (d + 1) * A ≤ 2^T
        have hmul : (d + 1) * A ≤ 2 ^ (d + m + 2) := by
          rw [hP]
          calc (d + 1) * A ≤ (d + 1) * (3 * 2 ^ m) := Nat.mul_le_mul_left _ hA3
            _ = (3 * (d + 1)) * 2 ^ m := by rw [← Nat.mul_assoc, Nat.mul_comm (d + 1) 3]
            _ ≤ (4 * 2 ^ d) * 2 ^ m := Nat.mul_le_mul_right _ (three_succ_le d)
            _ = 2 ^ d * (4 * 2 ^ m) := by rw [Nat.mul_comm 4 (2 ^ d), Nat.mul_assoc]
        have hle : d * A ≤ 2 ^ (d + m + 2) - A := by
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
        have := (Nat.le_div_iff_mul_le hA0).mpr hle
        omega
      · have c2 : (if 2 ≤ m + 2 ∧ A ≤ 3 * 2 ^ m then 1 else 0) = 0 := ite_eq_right (fun h => hA3 h.2)
        rw [c2]
        -- d - 1 ≤ (2^T - A) / A since d * A ≤ 2^T
        have hAi' : A ≤ 4 * 2 ^ m := by
          have : 2 ^ (m + 2) = 4 * 2 ^ m := by
            rw [Nat.pow_add]
            have h4 : (2 : Nat) ^ 2 = 4 := rfl
            rw [h4]
            omega
          omega
        have hmul : d * A ≤ 2 ^ (d + m + 2) := by
          rw [hP]
          calc d * A ≤ d * (4 * 2 ^ m) := Nat.mul_le_mul_left _ hAi'
            _ ≤ 2 ^ d * (4 * 2 ^ m) := Nat.mul_le_mul_right _ (le_two_pow d)
        by_cases hd0 : d = 0
        · subst hd0
          exact Nat.le_trans (by omega) (Nat.le_add_right _ _)
        · have hle : (d - 1) * A ≤ 2 ^ (d + m + 2) - A := by
            have : (d - 1) * A + A = d * A := by
              have hd1 : d = (d - 1) + 1 := by omega
              conv => rhs; rw [hd1]
              rw [Nat.add_mul, Nat.one_mul]
            omega
          have := (Nat.le_div_iff_mul_le hA0).mpr hle
          omega

/-! ## The output analysis -/

theorem not_hit_zero {n : Nat} (N : Network n) {l : Nat} (hl : l < n) :
    ¬ Hit n (fun x => Network.eval N x) l 0 := by
  rintro ⟨x, hx1, hx2, hx3⟩
  have hz : ∀ i, i < n → x i = 0 := fun i hi => by
    have := le_vsum x n i hi
    omega
  have e := eval_congr N (v := x) (w := fun _ => 0) hz l hl
  have e0 : Network.eval N (fun _ => 0) = fun _ => 0 := eval_of_sorted N (fun _ _ _ _ => Nat.le_refl 0)
  have hx3' : Network.eval N x l = 1 := hx3
  rw [e, e0] at hx3'
  simp at hx3'

/-- The sum over `K` of the indicator of `c = a` and `Q` is at most the indicator of `Q`. -/
theorem vsum_point_le (K a : Nat) (Q : Prop) [Decidable Q] :
    vsum K (fun c => if c = a ∧ Q then 1 else 0) ≤ if Q then 1 else 0 := by
  by_cases hQ : Q
  · rw [ite_eq_left hQ]
    have h1 := vsum_ind a K
    have h2 : vsum K (fun c => if c = a ∧ Q then 1 else 0) = vsum K (fun x => if x = a then 1 else 0) := by
      apply vsum_congr
      intro c _
      show (if c = a ∧ Q then 1 else 0) = (if c = a then 1 else 0)
      by_cases hc : c = a
      · rw [ite_eq_left ⟨hc, hQ⟩, ite_eq_left hc]
      · rw [ite_eq_right (fun h => hc h.1), ite_eq_right hc]
    rw [h2, h1]
    split <;> omega
  · rw [ite_eq_right hQ]
    exact Nat.le_of_eq (vsum_eq_zero K (fun c _ => ite_eq_right (fun h => hQ h.2)))

end Alek

/-- For t = 2^k with k ≥ 4 and n ≥ t + 1: U_t(n) ≥ (n - t)(k + 1) + 2k - 5. -/
theorem select_lower_pow2_band (k n : Nat) (hk : 4 ≤ k) (hn : 2 ^ k + 1 ≤ n) (N : Network n)
    (hN : Selects (2 ^ k) n N) : (n - 2 ^ k) * (k + 1) + (2 * k - 5) ≤ N.length := by
  classical
  obtain ⟨T, rfl⟩ : ∃ T, k = T + 2 := ⟨k - 2, by omega⟩
  have hT2 : 2 ≤ T := by omega
  have e4 : 2 ^ (T + 2) = 4 * 2 ^ T := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  have e3 : 2 ^ (T + 3) = 8 * 2 ^ T := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; omega
  have e1 : 2 ^ (T + 1) = 2 * 2 ^ T := by rw [Nat.pow_succ]; omega
  have hpos := Nat.two_pow_pos T
  have hM0 : Alek.VMono (fun x => x) := fun x y h => h
  have hF0 : Alek.V01 (fun x => x) := fun x h => h
  have hrun := Alek.potC_run_eq (T + 3) (T + 1) N (fun x => x) (fun _ => False) hM0 hF0
  have h0 := Alek.potC_id n (T + 3) (T + 1)
  have hI : Alek.ClsInv n (T + 1) (fun x => Network.eval N x) (Alek.runE N (fun x => x) (fun _ => False)) :=
    Alek.clsInv_run N (fun x => x) (fun _ => False) hM0 hF0 (Alek.clsInv_id n (T + 1))
  have hrun' : Alek.potC n (T + 3) (T + 1) (fun x => Network.eval N x) (Alek.runE N (fun x => x) (fun _ => False)) +
      Alek.DefRun (T + 3) (T + 1) N (fun x => x) (fun _ => False) = N.length := by
    have h' : Alek.potC n (T + 3) (T + 1) (fun x => Network.eval N x) (Alek.runE N (fun x => x) (fun _ => False)) +
        Alek.DefRun (T + 3) (T + 1) N (fun x => x) (fun _ => False) =
        Alek.potC n (T + 3) (T + 1) (fun x => x) (fun _ => False) + N.length := hrun
    omega
  have htn : 2 ^ (T + 2) ≤ n := by omega
  have hbot : ∀ l s, l < n - 2 ^ (T + 2) → s ≤ 2 ^ (T + 2) → ¬ Alek.Hit n (fun x => Network.eval N x) l s := by
    rintro l s hl hs ⟨x, hx1, hx2, hx3⟩
    have := one_on_top hN htn hx1 (Nat.le_trans hx2 hs) (by omega) hx3
    omega
  have h01 : ∀ i, (if n - 2 ^ (T + 2) ≤ i then 1 else 0) ≤ 1 := fun i => by split <;> omega
  have houtt : ∀ l, n - 2 ^ (T + 2) ≤ l → l < n → Alek.Hit n (fun x => Network.eval N x) l (2 ^ (T + 2)) := by
    intro l hl hln
    have hsel := selects_top hN htn h01 (vsum_top (2 ^ (T + 2)) n htn) l hln
    refine ⟨fun x => if n - 2 ^ (T + 2) ≤ x then 1 else 0, h01, Nat.le_of_eq (vsum_top (2 ^ (T + 2)) n htn), ?_⟩
    show Network.eval N (fun x => if n - 2 ^ (T + 2) ≤ x then 1 else 0) l = 1
    rw [hsel, ite_eq_left hl]
  have hacc : ∀ v, n - 2 ^ (T + 2) ≤ v → v < n →
      (n - 2 ^ (T + 2)) * (T + 3) + (T + 1) +
        vsum (T + 3) (fun j => if Alek.Hit n (fun x => Network.eval N x) v (2 ^ j) then 0 else 1) ≤
      Alek.potC n (T + 3) (T + 1) (fun x => Network.eval N x) (Alek.runE N (fun x => x) (fun _ => False)) +
        vsum (T + 1) (fun i => if Alek.InCls n (fun x => Network.eval N x) v i then 1 else 0) := fun v hv hvn =>
    Alek.potC_end_dfct hn (by omega) (by omega) (by omega) hN hI hv hvn
  show (n - 2 ^ (T + 2)) * (T + 2 + 1) + (2 * (T + 2) - 5) ≤ N.length
  rw [show T + 2 + 1 = T + 3 by omega, show 2 * (T + 2) - 5 = (T + 1) + (T - 2) by omega]
  by_cases hc1 : ∃ v, n - 2 ^ (T + 2) ≤ v ∧ v < n ∧ Alek.InCls n (fun x => Network.eval N x) v T
  · -- an output in class T: T + 1 dark levels, at most two classes
    obtain ⟨v, hv, hvn, hvd, hvh⟩ := hc1
    have hphi : T + 1 ≤ vsum (T + 3) (fun j => if Alek.Hit n (fun x => Network.eval N x) v (2 ^ j) then 0 else 1) :=
      Alek.vsum_ge (by omega) (fun j hj => ite_eq_right (fun h' => hvd (Alek.hit_mono h'
        (Nat.pow_le_pow_right (by decide) (by omega)))))
    have hcls : vsum (T + 1) (fun i => if Alek.InCls n (fun x => Network.eval N x) v i then 1 else 0) ≤ 2 := by
      have hpt : ∀ i, i < T + 1 → (if Alek.InCls n (fun x => Network.eval N x) v i then 1 else 0) ≤
          (if i = T - 1 ∧ True then 1 else 0) + (if i = T ∧ True then 1 else 0) := by
        intro i hi
        by_cases hin : Alek.InCls n (fun x => Network.eval N x) v i
        · rw [ite_eq_left hin]
          by_cases hiT : i = T
          · have hcond : i = T ∧ True := ⟨hiT, trivial⟩
            rw [ite_eq_left hcond]
            omega
          · by_cases hiT1 : i = T - 1
            · have hcond : i = T - 1 ∧ True := ⟨hiT1, trivial⟩
              rw [ite_eq_left hcond]
              omega
            · exfalso
              have hle : 3 * 2 ^ i ≤ 2 ^ T := by
                have := Nat.pow_le_pow_right (show 2 > 0 by decide) (show i + 1 + 1 ≤ T by omega)
                rw [Nat.pow_succ, Nat.pow_succ] at this
                omega
              exact hvd (Alek.hit_mono hin.2 hle)
        · rw [ite_eq_right hin]
          omega
      have h1 := Alek.vsum_le_vsum (T + 1) hpt
      have h2 := Alek.vsum_add (fun i => if i = T - 1 ∧ True then 1 else 0) (fun i => if i = T ∧ True then 1 else 0)
        (T + 1)
      have h3 := Alek.vsum_point_le (T + 1) (T - 1) True
      have h4 := Alek.vsum_point_le (T + 1) T True
      rw [ite_eq_left trivial] at h3 h4
      omega
    have := hacc v hv hvn
    omega
  · by_cases hc2 : ∃ v, n - 2 ^ (T + 2) ≤ v ∧ v < n ∧ ¬ Alek.Hit n (fun x => Network.eval N x) v (3 * 2 ^ T) ∧
        Alek.Hit n (fun x => Network.eval N x) v (4 * 2 ^ T)
    · -- an output in the band: T + 2 dark levels, no class
      obtain ⟨v, hv, hvn, hvd, _⟩ := hc2
      have hphi : T + 2 ≤ vsum (T + 3) (fun j => if Alek.Hit n (fun x => Network.eval N x) v (2 ^ j) then 0 else 1) :=
        Alek.vsum_ge (by omega) (fun j hj => ite_eq_right (fun h' => hvd (Alek.hit_mono h' (by
          have := Nat.pow_le_pow_right (show 2 > 0 by decide) (show j ≤ T + 1 by omega)
          omega))))
      have hcls : vsum (T + 1) (fun i => if Alek.InCls n (fun x => Network.eval N x) v i then 1 else 0) = 0 :=
        vsum_eq_zero (T + 1) (fun i hi => ite_eq_right (fun hin => hvd (Alek.hit_mono hin.2 (by
          have := Nat.pow_le_pow_right (show 2 > 0 by decide) (show i ≤ T by omega)
          omega))))
      have := hacc v hv hvn
      omega
    · -- every output has weight at most 2^T
      have houth : ∀ l, n - 2 ^ (T + 2) ≤ l → l < n → Alek.Hit n (fun x => Network.eval N x) l (2 ^ T) := by
        intro l hl hln
        have h4 : Alek.Hit n (fun x => Network.eval N x) l (4 * 2 ^ T) := by rw [← e4]; exact houtt l hl hln
        have h3 : Alek.Hit n (fun x => Network.eval N x) l (3 * 2 ^ T) :=
          Classical.byContradiction fun h' => hc2 ⟨l, hl, hln, h', h4⟩
        exact Classical.byContradiction fun h' => hc1 ⟨l, hl, hln, h', h3⟩
      -- A: the largest output weight
      obtain ⟨A, hPA, hminA⟩ := Alek.exists_least (P := fun s => ∀ l, n - 2 ^ (T + 2) ≤ l → l < n →
        Alek.Hit n (fun x => Network.eval N x) l s) (2 ^ T) ⟨2 ^ T, Nat.le_refl _, houth⟩
      have hA1 : 1 ≤ A := by
        apply Classical.byContradiction
        intro h
        have hA0 : A = 0 := by omega
        rw [hA0] at hPA
        exact Alek.not_hit_zero N (show n - 1 < n by omega) (hPA (n - 1) (by omega) (by omega))
      have hAh : A ≤ 2 ^ T := by
        apply Classical.byContradiction
        intro h
        exact hminA (2 ^ T) (by omega) houth
      obtain ⟨v, hv, hvn, hvA⟩ : ∃ v, n - 2 ^ (T + 2) ≤ v ∧ v < n ∧
          ¬ Alek.Hit n (fun x => Network.eval N x) v (A - 1) := by
        apply Classical.byContradiction
        intro h
        apply hminA (A - 1) (by omega)
        intro l hl hln
        exact Classical.byContradiction fun h' => h ⟨l, hl, hln, h'⟩
      have hvA' : Alek.Hit n (fun x => Network.eval N x) v A := hPA v hv hvn
      -- i: the level of A
      obtain ⟨i, hAi, hmini⟩ := Alek.exists_least (P := fun j => A ≤ 2 ^ j) T ⟨T, Nat.le_refl _, hAh⟩
      have hmin' : ∀ j, j < i → 2 ^ j < A := fun j hj => by
        have := hmini j hj
        omega
      have hiT : i ≤ T := by
        apply Classical.byContradiction
        intro h
        exact hmini T (by omega) hAh
      -- the dark levels and the classes of v
      have hphi : i ≤ vsum (T + 3) (fun j => if Alek.Hit n (fun x => Network.eval N x) v (2 ^ j) then 0 else 1) :=
        Alek.vsum_ge (by omega) (fun j hj => ite_eq_right (fun h' => hvA (Alek.hit_mono h' (by
          have := hmin' j hj
          omega))))
      have hcls : vsum (T + 1) (fun c => if Alek.InCls n (fun x => Network.eval N x) v c then 1 else 0) ≤
          (if 1 ≤ i then 1 else 0) + (if 2 ≤ i ∧ A ≤ 3 * 2 ^ (i - 2) then 1 else 0) := by
        have hpt : ∀ c, c < T + 1 → (if Alek.InCls n (fun x => Network.eval N x) v c then 1 else 0) ≤
            (if c = i - 1 ∧ 1 ≤ i then 1 else 0) + (if c = i - 2 ∧ (2 ≤ i ∧ A ≤ 3 * 2 ^ (i - 2)) then 1 else 0) := by
          intro c _
          by_cases hin : Alek.InCls n (fun x => Network.eval N x) v c
          · rw [ite_eq_left hin]
            obtain ⟨hd, hh⟩ := hin
            have hlo : 2 ^ c < A := by
              apply Classical.byContradiction
              intro h'
              exact hd (Alek.hit_mono hvA' (by omega))
            have hhi : A ≤ 3 * 2 ^ c := by
              apply Classical.byContradiction
              intro h'
              exact hvA (Alek.hit_mono hh (by omega))
            have hci : c < i := by
              apply Classical.byContradiction
              intro h'
              have := Nat.pow_le_pow_right (show 2 > 0 by decide) (show i ≤ c by omega)
              omega
            have hci2 : i ≤ c + 2 := by
              apply Classical.byContradiction
              intro h'
              have h2 := hmin' (c + 1 + 1) (by omega)
              rw [Nat.pow_succ, Nat.pow_succ] at h2
              omega
            by_cases hc1' : c = i - 1
            · have hcond : c = i - 1 ∧ 1 ≤ i := ⟨hc1', by omega⟩
              rw [ite_eq_left hcond]
              omega
            · have hc2' : c = i - 2 := by omega
              have hcond : c = i - 2 ∧ (2 ≤ i ∧ A ≤ 3 * 2 ^ (i - 2)) := ⟨hc2', by omega, by rw [← hc2']; exact hhi⟩
              rw [ite_eq_left hcond]
              omega
          · rw [ite_eq_right hin]
            omega
        have h1 := Alek.vsum_le_vsum (T + 1) hpt
        have h2 := Alek.vsum_add (fun c => if c = i - 1 ∧ 1 ≤ i then 1 else 0)
          (fun c => if c = i - 2 ∧ (2 ≤ i ∧ A ≤ 3 * 2 ^ (i - 2)) then 1 else 0) (T + 1)
        have h3 := Alek.vsum_point_le (T + 1) (i - 1) (1 ≤ i)
        have h4 := Alek.vsum_point_le (T + 1) (i - 2) (2 ≤ i ∧ A ≤ 3 * 2 ^ (i - 2))
        omega
      -- the band: the last comparator that empties class T
      have hE : Alek.runE N (fun x => x) (fun _ => False) T :=
        hI T (by omega) ⟨0, by omega, hbot 0 (2 ^ T) (by omega) (by omega)⟩
      have hsome : Alek.OccSome T N (fun x => x) (fun _ => False) := by
        rcases Alek.runE_occSome N (fun x => x) (fun _ => False) hE with h' | h'
        · exact h'.elim
        · exact h'
      have hendT : ¬ Alek.Occ n (fun x => Network.eval N x) T := by
        rintro ⟨l, hl, hd, hh⟩
        by_cases hlb : l < n - 2 ^ (T + 2)
        · exact hbot l (3 * 2 ^ T) hlb (by omega) hh
        · exact hd (houth l (by omega) hl)
      have hendM : ¬ Alek.MidA n (fun x => Network.eval N x) A (2 ^ T) := by
        rintro ⟨l, hl, hd, hh⟩
        by_cases hlb : l < n - 2 ^ (T + 2)
        · exact hbot l (2 ^ T) hlb (by omega) hh
        · exact hd (hPA l (by omega) hl)
      have hendB : ¬ Alek.BandV n (fun x => Network.eval N x) (2 ^ T) (4 * 2 ^ T) := by
        rintro ⟨l, hl, hd, hh⟩
        by_cases hlb : l < n - 2 ^ (T + 2)
        · exact hbot l (4 * 2 ^ T) hlb (by omega) hh
        · exact hd (Alek.hit_mono (houth l (by omega) hl) (by omega))
      obtain ⟨N1, c, N2, e, hocc, hnever⟩ := Alek.split_last T N (fun x => x) (fun _ => False) hsome hendT
      subst e
      have heq : (fun x => Network.eval N2 (c.apply (Network.eval N1 x))) =
          (fun x => Network.eval (N1 ++ c :: N2) x) := by
        funext x
        exact (Network.eval_append N1 (c :: N2) x).symm
      have hMX : Alek.VMono (fun x => Network.eval N1 x) := fun x y h => Network.eval_mono N1 h
      have hFX : Alek.V01 (fun x => Network.eval N1 x) := fun x h => Network.eval_le_one N1 h
      have hMX1 : Alek.VMono (fun x => c.apply (Network.eval N1 x)) := fun x y h => c.apply_mono (hMX x y h)
      have hFX1 : Alek.V01 (fun x => c.apply (Network.eval N1 x)) := fun x h => c.apply_le_one (hFX x h)
      have hendM' : ¬ Alek.MidA n (fun x => Network.eval N2 (c.apply (Network.eval N1 x))) A (2 ^ T) := by
        rw [heq]; exact hendM
      have hendB' : ¬ Alek.BandV n (fun x => Network.eval N2 (c.apply (Network.eval N1 x))) (2 ^ T) (4 * 2 ^ T) := by
        rw [heq]; exact hendB
      have hmid1 := Alek.midA_never hAh N2 _ _ hMX1 hFX1 hnever hendM'
      have hB := Alek.tau_band c hMX hFX hocc (Alek.neverOcc_head N2 _ _ hnever) hmid1 hAh
      have hcount := Alek.band_count (K := T + 3) (J := T + 1) rfl rfl hA1 hAh N2 _ _ _ hMX1 hFX1
        (Alek.occE_step c _ _) hnever hendM' hendB' hB (by omega)
      have hsplit := Alek.defRun_append (T + 3) (T + 1) N1 (c :: N2) (fun x => x) (fun _ => False)
      have hsplit' : Alek.DefRun (T + 3) (T + 1) (c :: N2) (fun x => Network.eval N1 x)
          (Alek.runE N1 (fun x => x) (fun _ => False)) ≥
          Alek.DefRun (T + 3) (T + 1) N2 (fun x => c.apply (Network.eval N1 x))
            (Alek.stepE c (fun x => Network.eval N1 x) (Alek.runE N1 (fun x => x) (fun _ => False))) :=
        Nat.le_add_left _ _
      have hnum : 4 * 2 ^ T - (3 * 2 ^ T + A) = 2 ^ T - A := by omega
      rw [hnum] at hcount
      have hcount' : (2 ^ T - A) / A ≤ Alek.DefRun (T + 3) (T + 1) N2 (fun x => c.apply (Network.eval N1 x))
          (Alek.stepE c (fun x => Network.eval N1 x) (Alek.runE N1 (fun x => x) (fun _ => False))) := hcount
      have harith := Alek.band_arith hT2 hA1 hAh hAi hmin'
      have := hacc v hv hvn
      omega

/-- For 2^k ≤ t < 2^(k+1) with k ≥ 4 and n ≥ t + 1: U_t(n) ≥ (n - t)(k + 1) + (t - 2^k) + 2k - 5. -/
theorem select_lower_general_band (t n k : Nat) (hk : 4 ≤ k) (hkt : 2 ^ k ≤ t) (htk : t < 2 ^ (k + 1)) (hn : t + 1 ≤ n)
    (N : Network n) (hN : Selects t n N) : (n - t) * (k + 1) + (t - 2 ^ k) + (2 * k - 5) ≤ N.length := by
  have key : ∀ d t n (N : Network n), t = 2 ^ k + d → t < 2 ^ (k + 1) → t + 1 ≤ n → Selects t n N →
      (n - t) * (k + 1) + (t - 2 ^ k) + (2 * k - 5) ≤ N.length := by
    intro d
    induction d with
    | zero =>
      intro t n N ht _ hn hN
      have ht' : t = 2 ^ k := by omega
      subst ht'
      have := select_lower_pow2_band k n hk hn N hN
      omega
    | succ d ih =>
      intro t n N ht htk hn hN
      have hpos := Nat.two_pow_pos k
      obtain ⟨N', hN', hlen⟩ := step_max t n (by omega) hn N hN
      have := ih (t - 1) (n - 1) N' (by omega) (by omega) (by omega) hN'
      rw [show n - 1 - (t - 1) = n - t by omega] at this
      omega
  exact key (t - 2 ^ k) t n N (by omega) htk hn hN

/-- U_64(n) ≥ 7n - 441 for n ≥ 65. -/
theorem U64_lower_7n_sub_441 (n : Nat) (hn : 65 ≤ n) (N : Network n) (hN : Selects 64 n N) : 7 * n - 441 ≤ N.length :=
  Nat.le_trans (by rw [show (2 : Nat) ^ 6 = 64 by decide]; omega) (select_lower_pow2_band 6 n (by decide) hn N hN)

end LTP.Select
