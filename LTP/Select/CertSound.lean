module

public import LTP.Select.Masks

@[expose] public section

/-!
# A certificate for lower bounds on U_t(n), and its soundness

A network that selects the `t` largest of `n` inputs sends every 0-1 input with `t` ones to the same vector (`top`).
On codes, its comparators are moves `mv lo hi`; it suffices that no `D` of them shrink the set `V` of codes of `t` ones
to one code. The table holds the states up to a relabeling of the lines, and a relabeling can turn a comparator into a
move from a higher line to a lower one, so the check covers the moves `mv a b` for every ordered pair of distinct lines.

A certificate is a table of states (sorted codes) with depths. `Closed` says what the check proves about it: every state
has codes of `t` ones only and at least two different codes; and for each state at depth `j < D` and each move, the
moved state is the state itself, or needs more than `D - j - 1` further moves by the bound `lbS`, or is a relabeling
(`relabelBy`, by a permutation `isPerm`) of a state of the table at depth at most `j + 1`. `lower_of_closed`: if the
table also holds a relabeling of `V` at depth 0, every selector has more than `D` comparators. Along a selector, the
image of `V` after `i` comparators is a relabeling of a state of the table at depth at most `i` (`Inv`); the bound
`lbS` of each moved state is at most the number of comparators left, since the rest of the network, relabeled, shrinks
it to one code (`lbS_le`).
-/

namespace LTP.Select

open LTP

/-! ## Bits -/

theorem tb_pow (a k : Nat) : (2 ^ a).testBit k = decide (a = k) := by
  by_cases h : a = k
  · subst h; simp [Nat.testBit_two_pow_self]
  · simp [Nat.testBit_two_pow_of_ne h, h]

theorem testBit_mv_of (a b x k : Nat) (hab : a ≠ b) (h : x.testBit a = true ∧ x.testBit b = false) :
    (mv a b x).testBit k = (if k = a then false else if k = b then true else x.testBit k) := by
  have hc : (x.testBit a && !x.testBit b) = true := by simp [h.1, h.2]
  unfold mv
  simp only [hc, ↓reduceIte, Nat.testBit_xor, tb_pow]
  by_cases hka : k = a
  · rw [hka]; simp [h.1, Ne.symm hab]
  · by_cases hkb : k = b
    · rw [hkb]; simp [h.2, hab, Ne.symm hab]
    · simp [hka, hkb, show ¬ a = k from fun e => hka e.symm, show ¬ b = k from fun e => hkb e.symm]

theorem mv_of_not (a b x : Nat) (h : ¬ (x.testBit a = true ∧ x.testBit b = false)) : mv a b x = x := by
  have hc : (x.testBit a && !x.testBit b) = false := by
    cases ha : x.testBit a <;> cases hb : x.testBit b <;> simp_all
  unfold mv
  simp [hc]

theorem testBit_live (S : List Nat) (j : Nat) : (live S).testBit j = true ↔ ∃ y ∈ S, y.testBit j = true := by
  have key : ∀ (l : List Nat) (acc : Nat),
      (l.foldl (· ||| ·) acc).testBit j = true ↔ acc.testBit j = true ∨ ∃ y ∈ l, y.testBit j = true := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons y l ih =>
      intro acc
      rw [List.foldl_cons, ih, Nat.testBit_or]
      simp only [Bool.or_eq_true, List.mem_cons, exists_eq_or_imp, or_assoc]
  unfold live
  rw [key]
  simp

theorem testBit_rl_aux (σ : Nat → Nat) (x j : Nat) : ∀ (l : List Nat) (acc : Nat),
    (l.foldl (fun acc k => if x.testBit k then acc ||| 2 ^ σ k else acc) acc).testBit j = true ↔
      acc.testBit j = true ∨ ∃ k ∈ l, x.testBit k = true ∧ σ k = j
  | [], acc => by simp
  | k :: l, acc => by
    rw [List.foldl_cons, testBit_rl_aux σ x j l]
    cases hk : x.testBit k
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, exists_eq_or_imp, hk, false_and, false_or]
    · simp only [↓reduceIte, Nat.testBit_or, tb_pow, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons,
        exists_eq_or_imp, hk, true_and, or_assoc]

theorem testBit_rl (n : Nat) (σ : Nat → Nat) (x j : Nat) :
    (rl n σ x).testBit j = true ↔ ∃ k, k < n ∧ x.testBit k = true ∧ σ k = j := by
  unfold rl
  rw [testBit_rl_aux]
  simp [List.mem_range]

/-! ## Relabelings by permutations -/

/-- `σ` maps the lines `0, …, n - 1` injectively into themselves. -/
def GoodPerm (n : Nat) (σ : Nat → Nat) : Prop :=
  (∀ k, k < n → σ k < n) ∧ ∀ k₁ k₂, k₁ < n → k₂ < n → σ k₁ = σ k₂ → k₁ = k₂

theorem goodPerm_of_isPerm {n : Nat} {τ : List Nat} (h : isPerm n τ = true) : GoodPerm n (fun k => τ.getD k k) := by
  simp only [isPerm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlen, hall⟩, hnd⟩ := h
  refine ⟨fun k hk => ?_, fun k₁ k₂ h1 h2 he => ?_⟩
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < τ.length), Option.getD_some]
    exact hall _ (List.getElem_mem _)
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k₁ < τ.length),
      List.getElem?_eq_getElem (by omega : k₂ < τ.length), Option.getD_some] at he
    have e1 := List.Nodup.idxOf_getElem hnd k₁ (by omega)
    have e2 := List.Nodup.idxOf_getElem hnd k₂ (by omega)
    rw [he] at e1
    omega

theorem isPerm_range (n : Nat) : isPerm n (List.range n) = true := by
  simp [isPerm, List.nodup_range]

theorem goodPerm_comp {n : Nat} {σ τ : Nat → Nat} (hσ : GoodPerm n σ) (hτ : GoodPerm n τ) :
    GoodPerm n (fun k => τ (σ k)) :=
  ⟨fun k hk => hτ.1 _ (hσ.1 k hk), fun k₁ k₂ h1 h2 he => hσ.2 k₁ k₂ h1 h2 (hτ.2 _ _ (hσ.1 k₁ h1) (hσ.1 k₂ h2) he)⟩

theorem testBit_rl_perm {n : Nat} {σ : Nat → Nat} (hσ : GoodPerm n σ) (x k : Nat) (hk : k < n) :
    (rl n σ x).testBit (σ k) = x.testBit k := by
  cases hx : x.testBit k
  · cases h : (rl n σ x).testBit (σ k)
    · rfl
    · obtain ⟨k', hk', hb, he⟩ := (testBit_rl n σ x (σ k)).mp h
      rw [hσ.2 k' k hk' hk he] at hb
      rw [hx] at hb; exact absurd hb (by simp)
  · exact (testBit_rl n σ x (σ k)).mpr ⟨k, hk, hx, rfl⟩

/-- Relabeling commutes with moves. -/
theorem rl_mv {n : Nat} {σ : Nat → Nat} (hσ : GoodPerm n σ) {a b : Nat} (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (x : Nat) : rl n σ (mv a b x) = mv (σ a) (σ b) (rl n σ x) := by
  have hσab : σ a ≠ σ b := fun e => hab (hσ.2 a b ha hb e)
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hm : x.testBit a = true ∧ x.testBit b = false
  · have hm' : (rl n σ x).testBit (σ a) = true ∧ (rl n σ x).testBit (σ b) = false := by
      rw [testBit_rl_perm hσ x a ha, testBit_rl_perm hσ x b hb]; exact hm
    rw [testBit_mv_of (σ a) (σ b) (rl n σ x) j hσab hm']
    by_cases hja : j = σ a
    · subst hja
      simp only [↓reduceIte]
      rw [testBit_rl_perm hσ (mv a b x) a ha, testBit_mv_of a b x a hab hm]
      simp
    · by_cases hjb : j = σ b
      · subst hjb
        simp only [hσab.symm, ↓reduceIte]
        rw [testBit_rl_perm hσ (mv a b x) b hb, testBit_mv_of a b x b hab hm]
        simp [Ne.symm hab]
      · simp only [hja, hjb, ↓reduceIte]
        apply Bool.eq_iff_iff.mpr
        rw [testBit_rl, testBit_rl]
        constructor
        · rintro ⟨k, hk, hbit, he⟩
          refine ⟨k, hk, ?_, he⟩
          rw [testBit_mv_of a b x k hab hm] at hbit
          have hka : k ≠ a := fun e => hja (by rw [← he, e])
          have hkb : k ≠ b := fun e => hjb (by rw [← he, e])
          simpa [hka, hkb] using hbit
        · rintro ⟨k, hk, hbit, he⟩
          refine ⟨k, hk, ?_, he⟩
          rw [testBit_mv_of a b x k hab hm]
          have hka : k ≠ a := fun e => hja (by rw [← he, e])
          have hkb : k ≠ b := fun e => hjb (by rw [← he, e])
          simpa [hka, hkb] using hbit
  · have hm' : ¬ ((rl n σ x).testBit (σ a) = true ∧ (rl n σ x).testBit (σ b) = false) := by
      rw [testBit_rl_perm hσ x a ha, testBit_rl_perm hσ x b hb]; exact hm
    rw [mv_of_not a b x hm, mv_of_not (σ a) (σ b) (rl n σ x) hm']

/-- Relabeling twice is relabeling by the composite. -/
theorem rl_rl {n : Nat} {σ : Nat → Nat} (hσ : ∀ k, k < n → σ k < n) (τ : Nat → Nat) (x : Nat) :
    rl n τ (rl n σ x) = rl n (fun k => τ (σ k)) x := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [testBit_rl, testBit_rl]
  constructor
  · rintro ⟨k', hk', hbit, he⟩
    obtain ⟨k, hk, hb, he'⟩ := (testBit_rl n σ x k').mp hbit
    exact ⟨k, hk, hb, by rw [he', he]⟩
  · rintro ⟨k, hk, hb, he⟩
    exact ⟨σ k, hσ k hk, (testBit_rl n σ x (σ k)).mpr ⟨k, hk, hb, rfl⟩, he⟩

/-! ## Sorting without repetitions keeps the members -/

theorem mem_mergeU : ∀ (f : Nat) (l₁ l₂ : List Nat) (y : Nat), y ∈ mergeU f l₁ l₂ ↔ y ∈ l₁ ∨ y ∈ l₂
  | 0, l₁, l₂, y => by simp [mergeU]
  | _ + 1, [], l₂, y => by simp [mergeU]
  | _ + 1, x :: l₁, [], y => by simp [mergeU]
  | f + 1, x :: l₁, z :: l₂, y => by
    simp only [mergeU]
    by_cases h1 : x < z
    · simp only [h1, ↓reduceIte, List.mem_cons, mem_mergeU f l₁ (z :: l₂) y, or_assoc]
    · by_cases h2 : z < x
      · simp only [h1, h2, ↓reduceIte, List.mem_cons, mem_mergeU f (x :: l₁) l₂ y]
        by_cases a1 : y = z <;> by_cases a2 : y = x <;> by_cases a3 : y ∈ l₁ <;> by_cases a4 : y ∈ l₂ <;>
          simp [a1, a2, a3, a4]
      · have hxz : x = z := by omega
        subst hxz
        simp only [h1, ↓reduceIte, List.mem_cons, mem_mergeU f l₁ l₂ y]
        by_cases a2 : y = x <;> by_cases a3 : y ∈ l₁ <;> by_cases a4 : y ∈ l₂ <;> simp [a2, a3, a4]

theorem mem_flatten_pairsU (y : Nat) : ∀ ls : List (List Nat), (∃ l ∈ pairsU ls, y ∈ l) ↔ ∃ l ∈ ls, y ∈ l
  | [] => by simp [pairsU]
  | [l] => by simp [pairsU]
  | l₁ :: l₂ :: ls => by
    simp only [pairsU, List.mem_cons, exists_eq_or_imp, mem_mergeU, mem_flatten_pairsU y ls, or_assoc]

theorem mem_flatten_iterU (y : Nat) : ∀ (r : Nat) (ls : List (List Nat)), (∃ l ∈ iterU r ls, y ∈ l) ↔ ∃ l ∈ ls, y ∈ l
  | 0, ls => by simp [iterU]
  | r + 1, ls => by rw [iterU, mem_flatten_iterU y r, mem_flatten_pairsU]

theorem mem_insU (x y : Nat) : ∀ l : List Nat, y ∈ insU x l ↔ y = x ∨ y ∈ l
  | [] => by simp [insU]
  | z :: l => by
    simp only [insU]
    by_cases h1 : x < z
    · simp [h1]
    · by_cases h2 : z < x
      · simp only [h1, h2, ↓reduceIte, List.mem_cons, mem_insU x y l]
        by_cases a1 : y = z <;> by_cases a2 : y = x <;> by_cases a3 : y ∈ l <;> simp [a1, a2, a3]
      · have : x = z := by omega
        subst this
        simp only [h1, ↓reduceIte, List.mem_cons]
        by_cases a2 : y = x <;> by_cases a3 : y ∈ l <;> simp [a2, a3]

theorem mem_isortU (y : Nat) : ∀ l : List Nat, y ∈ isortU l ↔ y ∈ l
  | [] => by simp [isortU]
  | x :: l => by rw [isortU, mem_insU, mem_isortU y l, List.mem_cons]

theorem mem_norm (l : List Nat) (y : Nat) : y ∈ norm l ↔ y ∈ l := by
  unfold norm
  split
  · rename_i r hr
    split
    · have key := mem_flatten_iterU y 16 (l.map fun x => [x])
      rw [hr] at key
      have h1 : (∃ l' ∈ [r], y ∈ l') ↔ y ∈ r := by simp
      have h2 : (∃ l' ∈ l.map (fun x => [x]), y ∈ l') ↔ y ∈ l := by
        constructor
        · rintro ⟨l', hl', hy⟩
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl'
          rw [List.mem_singleton] at hy
          rw [hy]; exact ha
        · intro hy
          exact ⟨[y], List.mem_map_of_mem hy, List.mem_singleton_self y⟩
      rw [← h1, key, h2]
    · exact mem_isortU y l
  · exact mem_isortU y l

theorem incr_of_incrB : ∀ l : List Nat, incrB l = true → Incr l
  | [], _ => trivial
  | [_], _ => trivial
  | x :: y :: l, h => by
    simp only [incrB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, incr_of_incrB (y :: l) h.2⟩

theorem incr_cons_lt : ∀ (x : Nat) (l : List Nat), Incr (x :: l) → ∀ y ∈ l, x < y
  | _, [], _, y, hy => absurd hy List.not_mem_nil
  | x, z :: l, h, y, hy => by
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.mp hy with e | e
    · rw [e]; exact h1
    · exact Nat.lt_trans h1 (incr_cons_lt z l h2 y e)

theorem incr_tail : ∀ (x : Nat) (l : List Nat), Incr (x :: l) → Incr l
  | _, [], _ => trivial
  | _, _ :: _, h => h.2

theorem incr_insU (x : Nat) : ∀ l : List Nat, Incr l → Incr (insU x l)
  | [], _ => trivial
  | z :: l, h => by
    simp only [insU]
    by_cases h1 : x < z
    · simp only [h1, ↓reduceIte]; exact ⟨h1, h⟩
    · by_cases h2 : z < x
      · simp only [h1, h2, ↓reduceIte]
        have ih := incr_insU x l (incr_tail z l h)
        cases hl : insU x l with
        | nil => trivial
        | cons w l' =>
          rw [hl] at ih
          refine ⟨?_, ih⟩
          have hw : w ∈ insU x l := by rw [hl]; exact List.mem_cons_self
          rcases (mem_insU x w l).mp hw with e | e
          · rw [e]; exact h2
          · exact incr_cons_lt z l h w e
      · simp only [h1, h2, ↓reduceIte]; exact h

theorem incr_isortU : ∀ l : List Nat, Incr (isortU l)
  | [] => trivial
  | x :: l => incr_insU x (isortU l) (incr_isortU l)

theorem incr_norm (l : List Nat) : Incr (norm l) := by
  unfold norm
  split
  · split
    · rename_i h; exact incr_of_incrB _ h
    · exact incr_isortU l
  · exact incr_isortU l

theorem nodup_of_incr : ∀ l : List Nat, Incr l → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => List.nodup_cons.mpr ⟨fun hx => Nat.lt_irrefl x (incr_cons_lt x l h x hx),
      nodup_of_incr l (incr_tail x l h)⟩

/-! ## Counting -/

/-- An injective map from a list without repetitions into a list: the first is not longer. -/
theorem length_le_of_inj (f : Nat → Nat) : ∀ (A C : List Nat), A.Nodup →
    (∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) → (∀ x ∈ A, f x ∈ C) → A.length ≤ C.length
  | [], _, _, _, _ => Nat.zero_le _
  | x :: A, C, hnd, hinj, hC => by
    have hx := hC x List.mem_cons_self
    have hnd' := (List.nodup_cons.mp hnd)
    have := length_le_of_inj f A (C.erase (f x)) hnd'.2
      (fun a ha b hb e => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) e)
      (fun a ha => by
        have hne : f a ≠ f x := fun e => hnd'.1 (by
          rw [hinj a (List.mem_cons_of_mem x ha) x List.mem_cons_self e] at ha; exact ha)
        exact (List.mem_erase_of_ne hne).mpr (hC a (List.mem_cons_of_mem x ha)))
    rw [List.length_erase_of_mem hx] at this
    have : 0 < C.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

theorem length_flatMap_two : ∀ T : List Nat, (T.flatMap fun z => [2 * z, 2 * z + 1]).length = 2 * T.length
  | [] => rfl
  | z :: T => by simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
      length_flatMap_two T]; omega

/-- A move maps at most two codes to one. -/
theorem length_le_two_mul (a b : Nat) (S : List Nat) (hS : S.Nodup) :
    S.length ≤ 2 * (norm (S.map (mv a b))).length := by
  let T := norm (S.map (mv a b))
  let fl : Nat → Bool := fun x => x.testBit a && !x.testBit b
  let g : Nat → Nat := fun x => 2 * mv a b x + (if fl x then 1 else 0)
  let C := T.flatMap fun z => [2 * z, 2 * z + 1]
  have hC : C.length = 2 * T.length := length_flatMap_two T
  rw [← hC]
  apply length_le_of_inj g S C hS
  · intro x _ y _ hxy
    simp only [g] at hxy
    cases hx : fl x <;> cases hy : fl y <;> simp only [hx, hy, Bool.false_eq_true, ↓reduceIte] at hxy
    · -- neither moves
      have ex : mv a b x = x := by unfold mv; simp only [fl] at hx; simp [hx]
      have ey : mv a b y = y := by unfold mv; simp only [fl] at hy; simp [hy]
      omega
    · omega
    · omega
    · -- both move: undo the move
      have e : mv a b x = mv a b y := by omega
      unfold mv at e
      simp only [fl] at hx hy
      simp only [hx, hy, ↓reduceIte] at e
      have := congrArg (fun z => z ^^^ 2 ^ b ^^^ 2 ^ a) e
      simp only [Nat.xor_assoc, Nat.xor_comm (2 ^ a) (2 ^ b), Nat.xor_self, Nat.xor_zero] at this
      exact this
  · intro x hx
    simp only [C, List.mem_flatMap]
    refine ⟨mv a b x, (mem_norm _ _).mpr (List.mem_map_of_mem hx), ?_⟩
    simp only [g]
    cases fl x <;> simp

theorem clog2_le {m r : Nat} (h : m ≤ 2 ^ r) : clog2 m ≤ r := by
  unfold clog2
  split
  · exact Nat.zero_le _
  · rename_i hm
    have h1 : m - 1 ≠ 0 := by omega
    have : Nat.log2 (m - 1) < r := (Nat.log2_lt h1).mpr (by omega)
    omega

/-! ## Weights -/

theorem vsum_mono {f g : Nat → Nat} (h : ∀ k, f k ≤ g k) : ∀ m, vsum m f ≤ vsum m g
  | 0 => Nat.le_refl _
  | m + 1 => by simp only [vsum]; have := vsum_mono h m; have := h m; omega

theorem vsum_add (f g : Nat → Nat) : ∀ m, vsum m (fun k => f k + g k) = vsum m f + vsum m g
  | 0 => rfl
  | m + 1 => by simp only [vsum]; rw [vsum_add f g m]; omega

theorem vsum_ind_le (a : Nat) : ∀ m, vsum m (fun k => if k = a then 1 else 0) ≤ 1
  | 0 => Nat.zero_le _
  | m + 1 => by
    simp only [vsum]
    have ih := vsum_ind_le a m
    by_cases h : m = a
    · subst h
      have : vsum m (fun k => if k = m then 1 else 0) = 0 :=
        vsum_eq_zero m (fun k hk => by simp [Nat.ne_of_lt hk])
      simp [this]
    · simp [h]; omega

theorem bitv_le_one (x k : Nat) : bitv x k ≤ 1 := by unfold bitv; split <;> omega

/-- A move keeps the number of 1s. -/
theorem wt_mv {n a b : Nat} (ha : a < n) (hb : b < n) (hab : a ≠ b) (x : Nat) : wt n (mv a b x) = wt n x := by
  by_cases hm : x.testBit a = true ∧ x.testBit b = false
  · have e : bitv (mv a b x) = upd (upd (bitv x) a 0) b 1 := by
      funext k
      simp only [bitv, upd, testBit_mv_of a b x k hab hm]
      by_cases hkb : k = b
      · subst hkb; simp [Ne.symm hab]
      · by_cases hka : k = a
        · subst hka; simp [hab]
        · simp [hka, hkb]
    unfold wt
    rw [e]
    have h1 := vsum_upd (upd (bitv x) a 0) b 1 n
    have h2 := vsum_upd (bitv x) a 0 n
    simp only [ha, hb, ↓reduceIte] at h1 h2
    have e1 : upd (bitv x) a 0 b = 0 := by simp [upd, Ne.symm hab, bitv, hm.2]
    have e2 : bitv x a = 1 := by simp [bitv, hm.1]
    rw [e1] at h1
    rw [e2] at h2
    omega
  · rw [mv_of_not a b x hm]

/-- A move empties at most one line. -/
theorem wt_live_le (n a b : Nat) (S : List Nat) : wt n (live S) ≤ wt n (live (S.map (mv a b))) + 1 := by
  have hpt : ∀ k, bitv (live S) k ≤ bitv (live (S.map (mv a b))) k + (if k = a then 1 else 0) := by
    intro k
    by_cases hka : k = a
    · simp only [hka, ↓reduceIte]; have := bitv_le_one (live S) a; omega
    · simp only [hka, ↓reduceIte, Nat.add_zero]
      unfold bitv
      by_cases hk : (live S).testBit k = true
      · obtain ⟨y, hy, hyk⟩ := (testBit_live S k).mp hk
        have : (live (S.map (mv a b))).testBit k = true := by
          rw [testBit_live]
          refine ⟨mv a b y, List.mem_map_of_mem hy, ?_⟩
          by_cases hab : a = b
          · subst hab; rw [mv_of_not a a y (by intro h; rw [h.1] at h; exact absurd h.2 (by simp))]; exact hyk
          by_cases hm : y.testBit a = true ∧ y.testBit b = false
          · rw [testBit_mv_of a b y k hab hm]
            by_cases hkb : k = b
            · simp [hkb, Ne.symm hab]
            · simp [hka, hkb, hyk]
          · rw [mv_of_not a b y hm]; exact hyk
        simp [hk, this]
      · simp [hk]
  have := vsum_mono hpt n
  rw [vsum_add] at this
  have := vsum_ind_le a n
  unfold wt
  omega

theorem live_of_all_eq (S : List Nat) (z : Nat) (h : ∀ y ∈ S, y = z) : ∀ k, bitv (live S) k ≤ bitv z k := by
  intro k
  unfold bitv
  by_cases hk : (live S).testBit k = true
  · obtain ⟨y, hy, hyk⟩ := (testBit_live S k).mp hk
    rw [h y hy] at hyk
    simp [hk, hyk]
  · simp [hk]

/-! ## The bound `lbS` is sound -/

/-- Generalized moves, first move first. -/
def runG (M : List (Nat × Nat)) (x : Nat) : Nat := M.foldl (fun x p => mv p.1 p.2 x) x

theorem wt_live_le_of_collapse {n t : Nat} : ∀ (M : List (Nat × Nat)) (S : List Nat),
    (∀ p ∈ M, p.1 < n ∧ p.2 < n) → (∀ y ∈ S, wt n y = t) → (∃ z, ∀ y ∈ S, runG M y = z) →
    wt n (live S) ≤ M.length + t
  | [], S, _, hw, ⟨z, hz⟩ => by
    simp only [runG, List.foldl_nil] at hz
    have := vsum_mono (live_of_all_eq S z hz) n
    rcases S with _ | ⟨y, S⟩
    · simp [wt, live, bitv, vsum_eq_zero]
    · have h1 := hw y List.mem_cons_self
      rw [hz y List.mem_cons_self] at h1
      unfold wt at h1 ⊢
      simp only [List.length_nil, Nat.zero_add]
      omega
  | (a, b) :: M, S, hM, hw, ⟨z, hz⟩ => by
    have hab := hM (a, b) List.mem_cons_self
    have hw' : ∀ y ∈ S.map (mv a b), wt n y = t := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      by_cases he : a = b
      · subst he; rw [mv_of_not a a x (by intro h; rw [h.1] at h; exact absurd h.2 (by simp))]; exact hw x hx
      · rw [wt_mv hab.1 hab.2 he]; exact hw x hx
    have ih := wt_live_le_of_collapse M (S.map (mv a b)) (fun p hp => hM p (List.mem_cons_of_mem _ hp)) hw'
      ⟨z, fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        have := hz x hx
        simp only [runG, List.foldl_cons] at this
        exact this⟩
    have := wt_live_le n a b S
    simp only [List.length_cons]
    omega

theorem nodup_norm (l : List Nat) : (norm l).Nodup := nodup_of_incr (norm l) (incr_norm l)

theorem nodup_moveL (a b : Nat) (S : List Nat) : (moveL a b S).Nodup := by
  unfold moveL; exact nodup_norm _

theorem length_le_of_collapse (M : List (Nat × Nat)) : ∀ (S : List Nat), S.Nodup →
    (∃ z, ∀ y ∈ S, runG M y = z) → S.length ≤ 2 ^ M.length := by
  induction M with
  | nil =>
    intro S hnd hc
    obtain ⟨z, hz⟩ := hc
    have hz' : ∀ y ∈ S, y = z := fun y hy => hz y hy
    simp only [List.length_nil, Nat.pow_zero]
    match S, hnd, hz' with
    | [], _, _ => simp
    | [_], _, _ => simp
    | x :: y :: S, hnd, hz' =>
      have h1 := hz' x List.mem_cons_self
      have h2 := hz' y (List.mem_cons_of_mem _ List.mem_cons_self)
      have hmem : x ∈ y :: S := by rw [h1, ← h2]; exact List.mem_cons_self
      exact absurd hmem (List.nodup_cons.mp hnd).1
  | cons p M ih =>
    intro S hnd hc
    obtain ⟨z, hz⟩ := hc
    have h1 := ih (norm (S.map (mv p.1 p.2))) (nodup_norm _) ⟨z, fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((mem_norm _ _).mp hy)
      exact hz x hx⟩
    have h2 := length_le_two_mul p.1 p.2 S hnd
    simp only [List.length_cons, Nat.pow_succ]
    omega

/-- The bound `lbS` of a sorted state is at most the length of any sequence of moves that shrinks it to one code. -/
theorem lbS_le {n t : Nat} (M : List (Nat × Nat)) (S : List Nat) (hS : S.Nodup) (hM : ∀ p ∈ M, p.1 < n ∧ p.2 < n)
    (hw : ∀ y ∈ S, wt n y = t) (hc : ∃ z, ∀ y ∈ S, runG M y = z) : lbS n t S ≤ M.length := by
  unfold lbS
  have h1 := wt_live_le_of_collapse M S hM hw hc
  have h2 := clog2_le (length_le_of_collapse M S hS hc)
  omega

/-! ## A selector collapses the inputs with `t` ones -/

theorem bitv_mv (c : Comparator n) (x : Nat) : bitv (mv c.lo c.hi x) = c.apply (bitv x) := by
  funext k
  have hab : c.lo ≠ c.hi := Nat.ne_of_lt c.lt
  unfold Comparator.apply
  by_cases hm : x.testBit c.lo = true ∧ x.testBit c.hi = false
  · simp only [bitv, testBit_mv_of c.lo c.hi x k hab hm, hm.1, hm.2]
    by_cases hlo : k = c.lo
    · simp [hlo]
    · by_cases hhi : k = c.hi
      · simp [hhi]
      · simp [hlo, hhi]
  · rw [mv_of_not _ _ _ hm]
    simp only [bitv]
    by_cases hlo : k = c.lo
    · rw [hlo]
      simp only [↓reduceIte]
      cases h1 : x.testBit c.lo <;> cases h2 : x.testBit c.hi <;> simp_all
    · by_cases hhi : k = c.hi
      · rw [hhi]
        simp only [Ne.symm hab, ↓reduceIte]
        cases h1 : x.testBit c.lo <;> cases h2 : x.testBit c.hi <;> simp_all
      · simp [hlo, hhi]

theorem eval_bitv (N : List (Comparator n)) (x : Nat) : Network.eval N (bitv x) = bitv (runMoves N x) := by
  induction N generalizing x with
  | nil => rfl
  | cons c N ih => rw [Network.eval_cons, ← bitv_mv, ih]; rfl

theorem mv_lt {a b x n : Nat} (ha : a < n) (hb : b < n) (hx : x < 2 ^ n) : mv a b x < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  have hxi : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hi))
  by_cases hab : a = b
  · subst hab
    rw [mv_of_not a a x (by intro h; rw [h.1] at h; exact absurd h.2 (by simp))]; exact hxi
  · by_cases hm : x.testBit a = true ∧ x.testBit b = false
    · rw [testBit_mv_of a b x i hab hm]; simp [show i ≠ a by omega, show i ≠ b by omega, hxi]
    · rw [mv_of_not a b x hm]; exact hxi

theorem runMoves_lt (N : List (Comparator n)) : ∀ x, x < 2 ^ n → runMoves N x < 2 ^ n := by
  induction N with
  | nil => intro x hx; exact hx
  | cons c N ih =>
    intro x hx
    exact ih _ (mv_lt (Nat.lt_trans c.lt c.bound) c.bound hx)

theorem runMoves_eq_of_selects {t n : Nat} {N : Network n} (hN : Selects t n N) (ht : t ≤ n)
    {x y : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n) (hwx : wt n x = t) (hwy : wt n y = t) :
    runMoves N x = runMoves N y := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · have h1 := selects_top hN ht (fun k => bitv_le_one x k) hwx k hk
    have h2 := selects_top hN ht (fun k => bitv_le_one y k) hwy k hk
    rw [eval_bitv] at h1 h2
    have : bitv (runMoves N x) k = bitv (runMoves N y) k := by rw [h1, h2]
    unfold bitv at this
    cases h3 : (runMoves N x).testBit k <;> cases h4 : (runMoves N y).testBit k <;> simp_all
  · have hle : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (runMoves_lt N x hx) hle),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (runMoves_lt N y hy) hle)]

/-! ## Closed tables give lower bounds -/

/-- What the check of a certificate proves. -/
def Closed (n t D : Nat) (tab : List (List Nat × Nat)) : Prop :=
  ∀ e ∈ tab, (∀ y ∈ e.1, y < 2 ^ n ∧ wt n y = t) ∧ (∃ y ∈ e.1, y ≠ e.1.headD 0) ∧
    (e.2 < D → ∀ a b, a < n → b < n → a ≠ b →
      moveL a b e.1 = e.1 ∨ D < lbS n t (moveL a b e.1) + e.2 + 1 ∨
      ∃ e' ∈ tab, e'.2 ≤ e.2 + 1 ∧ ∃ τ, isPerm n τ = true ∧ e'.1 = relabelBy n τ (moveL a b e.1))

theorem runMoves_append (A B : List (Comparator n)) (x : Nat) :
    runMoves (A ++ B) x = runMoves B (runMoves A x) := by
  simp [runMoves, List.foldl_append]

theorem runG_map_rl {n : Nat} {σ : Nat → Nat} (hσ : GoodPerm n σ) : ∀ (L : List (Comparator n)) (x : Nat),
    runG (L.map fun c => (σ c.lo, σ c.hi)) (rl n σ x) = rl n σ (runMoves L x)
  | [], _ => rfl
  | c :: L, x => by
    have := rl_mv hσ (Nat.lt_trans c.lt c.bound) c.bound (Nat.ne_of_lt c.lt) x
    simp only [List.map_cons, runG, List.foldl_cons] at this ⊢
    rw [← this]
    exact runG_map_rl hσ L (mv c.lo c.hi x)

theorem mem_relabelBy (n : Nat) (τ S : List Nat) (z : Nat) :
    z ∈ relabelBy n τ S ↔ ∃ y ∈ S, z = rl n (fun k => τ.getD k k) y := by
  unfold relabelBy
  rw [mem_norm, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩

theorem mem_moveL (a b : Nat) (S : List Nat) (y : Nat) : y ∈ moveL a b S ↔ ∃ y₀ ∈ S, y = mv a b y₀ := by
  unfold moveL
  rw [mem_norm, List.mem_map]
  constructor
  · rintro ⟨y₀, hy, rfl⟩; exact ⟨y₀, hy, rfl⟩
  · rintro ⟨y₀, hy, rfl⟩; exact ⟨y₀, hy, rfl⟩

/-- A closed table that holds a relabeling of `V` at depth 0: every selector has more than `D` comparators. -/
theorem lower_of_closed (n t D : Nat) (tab : List (List Nat × Nat)) (V : List Nat)
    (hV : ∀ x ∈ V, x < 2 ^ n ∧ wt n x = t) (hVne : V ≠ []) (htn : t ≤ n)
    (h0 : ∃ e ∈ tab, e.2 = 0 ∧ ∃ τ, isPerm n τ = true ∧ e.1 = relabelBy n τ V)
    (hC : Closed n t D tab) :
    ∀ N : Network n, Selects t n N → D + 1 ≤ N.length := by
  intro N hN
  apply Classical.byContradiction
  intro hlen
  have hk : N.length ≤ D := by omega
  -- the image of a code after the first `i` comparators, up to a relabeling, is in the table
  have inv : ∀ i, i ≤ N.length → ∃ e ∈ tab, e.2 ≤ i ∧ ∃ σ, GoodPerm n σ ∧
      ∀ y, y ∈ e.1 ↔ ∃ x ∈ V, y = rl n σ (runMoves (N.take i) x) := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨e, he, he0, τ, hτ, heq⟩ := h0
      refine ⟨e, he, by omega, _, goodPerm_of_isPerm hτ, fun y => ?_⟩
      have h00 : ∀ x, runMoves (N.take 0) x = x := fun x => by simp [runMoves]
      rw [heq, mem_relabelBy]
      constructor
      · rintro ⟨y₀, hy₀, rfl⟩; exact ⟨y₀, hy₀, by rw [h00]⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by rw [h00]⟩
    | succ i ih =>
      intro hi
      obtain ⟨e, he, hej, σ, hσ, hmem⟩ := ih (by omega)
      have hil : i < N.length := by omega
      let c := N[i]
      have htake : N.take (i + 1) = N.take i ++ [c] := List.take_succ_eq_append_getElem hil
      have hP : ∀ x, runMoves (N.take (i + 1)) x = mv c.lo c.hi (runMoves (N.take i) x) := by
        intro x; rw [htake, runMoves_append]; rfl
      have hlo : c.lo < n := Nat.lt_trans c.lt c.bound
      have hab : σ c.lo ≠ σ c.hi := fun h => Nat.ne_of_lt c.lt (hσ.2 _ _ hlo c.bound h)
      -- the moved state, in the coordinates of the table
      have hS' : ∀ y, y ∈ moveL (σ c.lo) (σ c.hi) e.1 ↔ ∃ x ∈ V, y = rl n σ (runMoves (N.take (i + 1)) x) := by
        intro y
        rw [mem_moveL]
        constructor
        · rintro ⟨y₀, hy₀, rfl⟩
          obtain ⟨x, hx, rfl⟩ := (hmem y₀).mp hy₀
          exact ⟨x, hx, by rw [hP, rl_mv hσ hlo c.bound (Nat.ne_of_lt c.lt)]⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨_, (hmem _).mpr ⟨x, hx, rfl⟩, by rw [hP, rl_mv hσ hlo c.bound (Nat.ne_of_lt c.lt)]⟩
      obtain ⟨hw, -, hstep⟩ := hC e he
      rcases hstep (by omega) (σ c.lo) (σ c.hi) (hσ.1 _ hlo) (hσ.1 _ c.bound) hab with hsame | hprune | hfound
      · -- the move changes nothing
        refine ⟨e, he, by omega, σ, hσ, fun y => ?_⟩
        rw [← hS', hsame]
      · -- impossible: the rest of the network, relabeled, shrinks the moved state to one code
        exfalso
        let M := (N.drop (i + 1)).map fun c => (σ c.lo, σ c.hi)
        have hM : ∀ p ∈ M, p.1 < n ∧ p.2 < n := by
          intro p hp
          obtain ⟨c', -, rfl⟩ := List.mem_map.mp hp
          exact ⟨hσ.1 _ (Nat.lt_trans c'.lt c'.bound), hσ.1 _ c'.bound⟩
        obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil V hVne
        have hcol : ∃ z, ∀ y ∈ moveL (σ c.lo) (σ c.hi) e.1, runG M y = z := by
          refine ⟨rl n σ (runMoves N x0), fun y hy => ?_⟩
          obtain ⟨x, hx, rfl⟩ := (hS' y).mp hy
          rw [runG_map_rl hσ, ← runMoves_append, List.take_append_drop,
            runMoves_eq_of_selects hN htn (hV x hx).1 (hV x0 hx0).1 (hV x hx).2 (hV x0 hx0).2]
        have hwt : ∀ y ∈ moveL (σ c.lo) (σ c.hi) e.1, wt n y = t := by
          intro y hy
          obtain ⟨y₀, hy₀, rfl⟩ := (mem_moveL _ _ _ _).mp hy
          rw [wt_mv (hσ.1 _ hlo) (hσ.1 _ c.bound) hab]
          exact (hw y₀ hy₀).2
        have hlb := lbS_le M (moveL (σ c.lo) (σ c.hi) e.1) (nodup_moveL _ _ _) hM hwt hcol
        simp only [M, List.length_map, List.length_drop] at hlb
        omega
      · -- the moved state is a relabeling of a state of the table
        obtain ⟨e', he', he'j, τ, hτ, heq⟩ := hfound
        have hτ' := goodPerm_of_isPerm hτ
        refine ⟨e', he', by omega, _, goodPerm_comp hσ hτ', fun z => ?_⟩
        rw [heq, mem_relabelBy]
        constructor
        · rintro ⟨y, hy, rfl⟩
          obtain ⟨x, hx, rfl⟩ := (hS' y).mp hy
          exact ⟨x, hx, rl_rl hσ.1 (fun k => τ.getD k k) _⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨_, (hS' _).mpr ⟨x, hx, rfl⟩, (rl_rl hσ.1 (fun k => τ.getD k k) _).symm⟩
  obtain ⟨e, he, -, σ, -, hmem⟩ := inv N.length (Nat.le_refl _)
  obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil V hVne
  have hall : ∀ y ∈ e.1, y = rl n σ (runMoves N x0) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (hmem y).mp hy
    rw [List.take_length, runMoves_eq_of_selects hN htn (hV x hx).1 (hV x0 hx0).1 (hV x hx).2 (hV x0 hx0).2]
  obtain ⟨-, ⟨y, hy, hne⟩, -⟩ := hC e he
  cases h : e.1 with
  | nil => rw [h] at hy; exact absurd hy List.not_mem_nil
  | cons y₁ l =>
    have hy₁ : y₁ ∈ e.1 := by rw [h]; exact List.mem_cons_self
    rw [h] at hne
    simp only [List.headD_cons] at hne
    exact hne (by rw [hall y hy, hall y₁ hy₁])

end LTP.Select
