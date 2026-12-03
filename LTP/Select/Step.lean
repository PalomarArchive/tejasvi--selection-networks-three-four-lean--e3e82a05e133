module

public import LTP.Select.Basic
public import LTP.General

@[expose] public section

/-!
# The step lemma: U_t(n) ≥ U_t(n - 1) + 2 for t ≥ 2 and n ≥ t + 1

Follow the minimum of an input: a comparator that meets it moves it to its `lo` line (`mline`), and `touches N l`
counts the comparators that meet the minimum entered on line `l`.

* In every network that selects the `t` largest of `n` inputs (t ≥ 2, n ≥ t + 1), the minimum entered on some line
  meets at least two comparators (`exists_two_touches`). Otherwise every line is used, the first comparator on each
  line keeps the minimum of that line on its `lo` line for good (it "kills" that line), no comparator is the first one
  on both of its lines, and the killed lines are distinct and all below `n - t`: too many lines for `n - t`.
* Deleting the comparators that meet the minimum entered on that line (each of them only routes the other value) and
  untangling gives a network on `n - 1` lines that selects the `t` largest, with at least two fewer comparators
  (`step`).
-/

namespace LTP.Select

open LTP

/-! ## Inputs of low and high weight -/

theorem vsum_const_one {f : Nat → Nat} : ∀ k, (∀ j, j < k → f j = 1) → vsum k f = k
  | 0, _ => rfl
  | k + 1, h => by simp only [vsum]; rw [vsum_const_one k (fun j hj => h j (by omega)), h k (by omega)]

theorem vsum_lt_of_zero {f : Nat → Nat} (h1 : ∀ j, f j ≤ 1) : ∀ k j, j < k → f j = 0 → vsum k f + 1 ≤ k
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, j, hj, hz => by
    simp only [vsum]
    by_cases hjk : j = k
    · subst hjk; have := vsum_le_one h1 j; omega
    · have := vsum_lt_of_zero h1 k j (by omega) hz; have := h1 k; omega

/-- A selector puts every 1 of a 0-1 input with at most `t` ones on the lines `n - t, …, n - 1`. -/
theorem one_on_top {t n : Nat} {N : Network n} (hN : Selects t n N) (ht : t ≤ n) {v : Nat → Nat}
    (h1 : ∀ k, v k ≤ 1) (hs : vsum n v ≤ t) {k : Nat} (_hk : k < n) (hv : N.eval v k = 1) : n - t ≤ k := by
  apply Classical.byContradiction
  intro hlt
  have hlt : k < n - t := by omega
  have hy1 := Network.eval_le_one N h1
  have hT : vsum t (fun j => N.eval v (n - t + j)) = t := by
    apply vsum_const_one
    intro j hj
    have := hN v k (n - t + j) hlt (by omega) (by omega)
    have := hy1 (n - t + j)
    omega
  have hB := le_vsum (N.eval v) (n - t) k hlt
  have hsplit := vsum_split (N.eval v) (n - t) t
  rw [show n - t + t = n by omega] at hsplit
  have := eval_vsum N v
  omega

/-- A selector puts every 0 of a 0-1 input with at least `t` ones on the lines `0, …, n - t - 1`. -/
theorem zero_on_bottom {t n : Nat} {N : Network n} (hN : Selects t n N) (ht : t ≤ n) {v : Nat → Nat}
    (h1 : ∀ k, v k ≤ 1) (hs : t ≤ vsum n v) {k : Nat} (hk : k < n) (hv : N.eval v k = 0) : k < n - t := by
  apply Classical.byContradiction
  intro hge
  have hge : n - t ≤ k := by omega
  have hy1 := Network.eval_le_one N h1
  have hbot : ∀ i, i < n - t → N.eval v i = 0 := fun i hi => by have := hN v i k hi hge hk; omega
  have hB0 : vsum (n - t) (N.eval v) = 0 := vsum_eq_zero _ hbot
  have hT : vsum t (fun j => N.eval v (n - t + j)) + 1 ≤ t :=
    vsum_lt_of_zero (fun j => hy1 _) t (k - (n - t)) (by omega)
      (by show N.eval v (n - t + (k - (n - t))) = 0; rw [show n - t + (k - (n - t)) = k by omega]; exact hv)
  have hsplit := vsum_split (N.eval v) (n - t) t
  rw [show n - t + t = n by omega] at hsplit
  have := eval_vsum N v
  omega

/-! ## The path of the minimum -/

/-- The line of the minimum after `N`, if it is entered on line `l`: a comparator that meets it moves it to `lo`. -/
def mline : List (Comparator n) → Nat → Nat
  | [], l => l
  | c :: N, l => mline N (if c.lo = l ∨ c.hi = l then c.lo else l)

/-- The number of comparators of `N` that meet the minimum entered on line `l`. -/
def touches : List (Comparator n) → Nat → Nat
  | [], _ => 0
  | c :: N, l => if c.lo = l ∨ c.hi = l then touches N c.lo + 1 else touches N l

/-- No comparator of `N` uses the line `l`. -/
def Untouched (N : List (Comparator n)) (l : Nat) : Prop := ∀ c ∈ N, c.lo ≠ l ∧ c.hi ≠ l

theorem untouched_of_touches_zero : ∀ (N : List (Comparator n)) (l : Nat), touches N l = 0 → Untouched N l
  | [], _, _ => fun _ h => absurd h (List.not_mem_nil)
  | c :: N, l, h => by
    simp only [touches] at h
    by_cases hc : c.lo = l ∨ c.hi = l
    · simp only [hc, ↓reduceIte] at h; omega
    · simp only [hc, ↓reduceIte] at h
      intro c' hc'
      rcases List.mem_cons.mp hc' with e | e
      · subst e; omega
      · exact untouched_of_touches_zero N l h c' e

theorem mline_untouched : ∀ (N : List (Comparator n)) (l : Nat), Untouched N l → mline N l = l
  | [], _, _ => rfl
  | c :: N, l, h => by
    have hc := h c List.mem_cons_self
    simp only [mline, show ¬ (c.lo = l ∨ c.hi = l) by omega, ↓reduceIte]
    exact mline_untouched N l (fun c' hc' => h c' (List.mem_cons_of_mem c hc'))

theorem eval_untouched : ∀ (N : List (Comparator n)) (l : Nat), Untouched N l → ∀ v, Network.eval N v l = v l
  | [], _, _, _ => rfl
  | c :: N, l, h, v => by
    have hc := h c List.mem_cons_self
    rw [Network.eval_cons, eval_untouched N l (fun c' hc' => h c' (List.mem_cons_of_mem c hc'))]
    simp [Comparator.apply, Ne.symm hc.1, Ne.symm hc.2]

theorem mline_lt : ∀ (N : List (Comparator n)) (l : Nat), l < n → mline N l < n
  | [], _, h => h
  | c :: N, l, h => by
    simp only [mline]
    apply mline_lt N
    split
    · exact Nat.lt_trans c.lt c.bound
    · exact h

/-- The first comparator that meets the minimum entered on `l`. -/
theorem split_first : ∀ (N : List (Comparator n)) (l : Nat), 1 ≤ touches N l →
    ∃ A c B, N = A ++ c :: B ∧ Untouched A l ∧ (c.lo = l ∨ c.hi = l) ∧ touches N l = touches B c.lo + 1 ∧
      mline N l = mline B c.lo
  | [], _, h => by simp [touches] at h
  | c :: N, l, h => by
    by_cases hc : c.lo = l ∨ c.hi = l
    · refine ⟨[], c, N, rfl, fun _ h => absurd h List.not_mem_nil, hc, ?_, ?_⟩
      · simp [touches, hc]
      · simp [mline, hc]
    · simp only [touches, hc, ↓reduceIte] at h
      obtain ⟨A, c', B, e, hA, hc', ht, hm⟩ := split_first N l h
      refine ⟨c :: A, c', B, by rw [e]; rfl, ?_, hc', ?_, ?_⟩
      · intro c'' h''
        rcases List.mem_cons.mp h'' with e' | e'
        · subst e'; omega
        · exact hA c'' e'
      · simp only [touches, hc, ↓reduceIte]; exact ht
      · simp only [mline, hc, ↓reduceIte]; exact hm

/-- The minimum stays the minimum and ends on `mline N l`. -/
theorem eval_mline : ∀ (N : List (Comparator n)) (l : Nat) (v : Nat → Nat), (∀ x, v l ≤ v x) →
    Network.eval N v (mline N l) = v l
  | [], _, _, _ => rfl
  | c :: N, l, v, hv => by
    rw [Network.eval_cons]
    simp only [mline]
    have hmin : ∀ x, c.apply v (if c.lo = l ∨ c.hi = l then c.lo else l) ≤ c.apply v x := by
      intro x
      have e : c.apply v (if c.lo = l ∨ c.hi = l then c.lo else l) = v l := by
        by_cases hc : c.lo = l ∨ c.hi = l
        · simp only [hc, ↓reduceIte, Comparator.apply]
          have h1 := hv c.lo
          have h2 := hv c.hi
          rcases hc with e | e <;> rw [← e] at h1 h2 ⊢ <;> omega
        · simp only [hc, ↓reduceIte, Comparator.apply]
          simp [show l ≠ c.lo by omega, show l ≠ c.hi by omega]
      rw [e]
      unfold Comparator.apply
      have h1 := hv c.lo
      have h2 := hv c.hi
      have h3 := hv x
      split
      · omega
      · split <;> omega
    rw [eval_mline N _ (c.apply v) hmin]
    by_cases hc : c.lo = l ∨ c.hi = l
    · simp only [hc, ↓reduceIte, Comparator.apply]
      have h1 := hv c.lo
      have h2 := hv c.hi
      rcases hc with e | e <;> rw [← e] at h1 h2 ⊢ <;> omega
    · simp only [hc, ↓reduceIte, Comparator.apply]
      simp [show l ≠ c.lo by omega, show l ≠ c.hi by omega]

/-! ## Some minimum meets two comparators -/

theorem pigeonhole : ∀ (k b : Nat) (f : Nat → Nat), (∀ x, x < k → f x < b) →
    (∀ x y, x < k → y < k → f x = f y → x = y) → k ≤ b
  | 0, _, _, _, _ => Nat.zero_le _
  | k + 1, b, f, hf, hinj => by
    have hne : ∀ x, x < k → f x ≠ f k := fun x hx e => by have := hinj x k (by omega) (by omega) e; omega
    have hb : 1 ≤ b := by have := hf k (by omega); omega
    have := pigeonhole k (b - 1) (fun x => if f x < f k then f x else f x - 1)
      (fun x hx => by
        have h1 := hf x (by omega); have h2 := hf k (by omega); have h3 := hne x hx
        split <;> omega)
      (fun x y hx hy hxy => by
        have h3 := hne x hx; have h4 := hne y hy
        apply hinj x y (by omega) (by omega)
        split at hxy <;> split at hxy <;> omega)
    omega

theorem vsum_ind (l : Nat) : ∀ k, vsum k (fun x => if x = l then 1 else 0) = if l < k then 1 else 0
  | 0 => by simp [vsum]
  | k + 1 => by
    simp only [vsum, vsum_ind l k]
    by_cases h : k = l
    · subst h; simp
    · simp only [h, ↓reduceIte]
      by_cases h2 : l < k
      · simp [h2, show l < k + 1 by omega]
      · simp [h2, show ¬ l < k + 1 by omega]

theorem vsum_coind (l : Nat) : ∀ k, vsum k (fun x => if x = l then 0 else 1) + (if l < k then 1 else 0) = k
  | 0 => by simp [vsum]
  | k + 1 => by
    have ih := vsum_coind l k
    simp only [vsum]
    by_cases h : k = l
    · subst h; simp only [Nat.lt_irrefl, ↓reduceIte] at ih; simp; omega
    · simp only [h, ↓reduceIte]
      by_cases h2 : l < k
      · simp only [h2, show l < k + 1 by omega, ↓reduceIte] at ih ⊢; omega
      · simp only [h2, show ¬ l < k + 1 by omega, ↓reduceIte] at ih ⊢; omega

theorem vsum_pair (a d : Nat) (had : a ≠ d) : ∀ k,
    vsum k (fun x => if x = a ∨ x = d then 1 else 0) = (if a < k then 1 else 0) + (if d < k then 1 else 0)
  | 0 => by simp [vsum]
  | k + 1 => by
    simp only [vsum, vsum_pair a d had k]
    by_cases h1 : k = a
    · subst h1
      simp only [true_or, ↓reduceIte, Nat.lt_irrefl, Nat.lt_succ_self]
      by_cases h2 : d < k
      · simp [h2, show d < k + 1 by omega]
      · simp [h2, show ¬ d < k + 1 by omega]
    · by_cases h2 : k = d
      · subst h2
        simp only [h1, or_true, ↓reduceIte, Nat.lt_irrefl, Nat.lt_succ_self]
        by_cases h3 : a < k
        · simp [h3, show a < k + 1 by omega]
        · simp [h3, show ¬ a < k + 1 by omega]
      · simp only [h1, h2, or_self, ↓reduceIte, Nat.add_zero]
        by_cases h3 : a < k <;> by_cases h4 : d < k <;>
          simp [h3, h4, show (a < k + 1) ↔ a < k by omega, show (d < k + 1) ↔ d < k by omega]

/-- In a network that selects the `t` largest of `n` inputs, `t ≥ 2`, `n ≥ t + 1`, the minimum entered on some line
meets at least two comparators. -/
theorem exists_two_touches {t n : Nat} {N : Network n} (hN : Selects t n N) (ht : 2 ≤ t) (hn : t + 1 ≤ n) :
    ∃ i, i < n ∧ 2 ≤ touches N i := by
  apply Classical.byContradiction
  intro hcon
  have hle : ∀ i, i < n → touches N i ≤ 1 := fun i hi => by
    apply Classical.byContradiction; intro h; exact hcon ⟨i, hi, by omega⟩
  have htn : t ≤ n := by omega
  -- the inputs with one 1, with one 0, and with two 1s
  have he1 : ∀ l, l < n → vsum n (fun x => if x = l then 1 else 0) = 1 := fun l hl => by
    rw [vsum_ind]; simp [hl]
  have hz1 : ∀ l, l < n → vsum n (fun x => if x = l then 0 else 1) = n - 1 := fun l hl => by
    have := vsum_coind l n; simp only [hl, ↓reduceIte] at this; omega
  have b1 : ∀ l k : Nat, (fun x : Nat => if x = l then 1 else 0) k ≤ 1 := fun l k => by
    show (if k = l then 1 else 0) ≤ 1; split <;> omega
  have b0 : ∀ l k : Nat, (fun x : Nat => if x = l then 0 else 1) k ≤ 1 := fun l k => by
    show (if k = l then 0 else 1) ≤ 1; split <;> omega
  -- every line is met: the minimum entered on it meets exactly one comparator
  have hone : ∀ i, i < n → touches N i = 1 := by
    intro i hi
    have := hle i hi
    apply Classical.byContradiction
    intro hne
    have hU := untouched_of_touches_zero N i (by omega)
    have h1 : N.eval (fun x => if x = i then 1 else 0) i = 1 := by rw [eval_untouched N i hU]; simp
    have h0 : N.eval (fun x => if x = i then 0 else 1) i = 0 := by rw [eval_untouched N i hU]; simp
    have := one_on_top hN htn (b1 i) (by rw [he1 i hi]; omega) hi h1
    have := zero_on_bottom hN htn (b0 i) (by rw [hz1 i hi]; omega) hi h0
    omega
  -- the minimum entered on `i` ends below `n - t`
  have hbot : ∀ i, i < n → mline N i < n - t := by
    intro i hi
    have hv : N.eval (fun x => if x = i then 0 else 1) (mline N i) = 0 := by
      rw [eval_mline N i _ (fun x => by simp)]; simp
    exact zero_on_bottom hN htn (b0 i) (by rw [hz1 i hi]; omega) (mline_lt N i hi) hv
  -- the decomposition at the first comparator that meets the minimum
  have hsplit : ∀ i, i < n → ∃ A c B, N = A ++ c :: B ∧ Untouched A i ∧ (c.lo = i ∨ c.hi = i) ∧
      Untouched B c.lo ∧ mline N i = c.lo := by
    intro i hi
    obtain ⟨A, c, B, e, hA, hc, ht', hm⟩ := split_first N i (by have := hone i hi; omega)
    have hB : Untouched B c.lo := untouched_of_touches_zero B c.lo (by rw [hone i hi] at ht'; omega)
    exact ⟨A, c, B, e, hA, hc, hB, by rw [hm, mline_untouched B c.lo hB]⟩
  -- distinct lines give distinct end lines
  have hinj : ∀ i j, i < n → j < n → mline N i = mline N j → i = j := by
    intro i j hi hj hm
    apply Classical.byContradiction
    intro hij
    obtain ⟨A, c, B, e, hA, hc, hB, hmi⟩ := hsplit i hi
    obtain ⟨A', c', B', e', hA', hc', hB', hmj⟩ := hsplit j hj
    have hlo : c.lo = c'.lo := by rw [← hmi, ← hmj, hm]
    have e2 : A ++ c :: B = A' ++ c' :: B' := by rw [← e, ← e']
    rcases Nat.lt_trichotomy A.length A'.length with hl | hl | hl
    · -- `c'` comes after `c`, inside `B`, and uses the line `c.lo`
      rcases List.append_eq_append_iff.mp e2 with ⟨a', h1, h2⟩ | ⟨c'', h1, h2⟩
      · cases a' with
        | nil => simp at h1; rw [h1] at hl; omega
        | cons x a'' =>
          have h2' : B = a'' ++ c' :: B' := by simp at h2; exact h2.2
          have hmem : c' ∈ B := by rw [h2']; simp
          exact (hB c' hmem).1 hlo.symm
      · have := congrArg List.length h1; simp at this; omega
    · obtain ⟨hA2, hcB⟩ := List.append_inj e2 hl
      have hcc : c = c' := by simp at hcB; exact hcB.1
      subst hA2
      subst hcc
      -- `c` is the first comparator on both of its lines
      have hboth : (c.lo = i ∧ c.hi = j) ∨ (c.lo = j ∧ c.hi = i) := by
        rcases hc with h1 | h1 <;> rcases hc' with h2 | h2 <;> omega
      have hlo_u : Untouched A c.lo ∧ Untouched A c.hi := by
        rcases hboth with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact ⟨hA, hA'⟩
        · rw [h1, h2]; exact ⟨hA', hA⟩
      have hval : ∀ v, Network.eval N v c.lo = min (v c.lo) (v c.hi) := by
        intro v
        rw [e, Network.eval_append, Network.eval_cons, eval_untouched B c.lo hB]
        simp only [Comparator.apply, ↓reduceIte]
        rw [eval_untouched A c.lo hlo_u.1, eval_untouched A c.hi hlo_u.2]
      have hlt := c.lt
      have hcn : c.hi < n := c.bound
      have hne : c.lo ≠ c.hi := Nat.ne_of_lt hlt
      have hv2 : N.eval (fun x => if x = c.lo ∨ x = c.hi then 1 else 0) c.lo = 1 := by rw [hval]; simp
      have hv0 : N.eval (fun x => if x = c.lo then 0 else 1) c.lo = 0 := by rw [hval]; simp
      have h2s : vsum n (fun x => if x = c.lo ∨ x = c.hi then 1 else 0) = 2 := by
        rw [vsum_pair c.lo c.hi hne]; simp [Nat.lt_trans hlt hcn, hcn]
      have := one_on_top hN htn (fun k => by show (if k = c.lo ∨ k = c.hi then 1 else 0) ≤ 1; split <;> omega)
        (by rw [h2s]; omega) (Nat.lt_trans hlt hcn) hv2
      have := zero_on_bottom hN htn (b0 c.lo) (by rw [hz1 c.lo (Nat.lt_trans hlt hcn)]; omega)
        (Nat.lt_trans hlt hcn) hv0
      omega
    · -- symmetric: `c` comes after `c'`
      rcases List.append_eq_append_iff.mp e2.symm with ⟨a', h1, h2⟩ | ⟨c'', h1, h2⟩
      · cases a' with
        | nil => simp at h1; rw [h1] at hl; omega
        | cons x a'' =>
          have h2' : B' = a'' ++ c :: B := by simp at h2; exact h2.2
          have hmem : c ∈ B' := by rw [h2']; simp
          exact (hB' c hmem).1 hlo
      · have := congrArg List.length h1; simp at this; omega
  have := pigeonhole n (n - t) (mline N) hbot hinj
  omega

/-! ## Deleting the path of the minimum

On generalized networks (LTP/General.lean) a comparator `(p, q)` that meets the minimum on `p` changes nothing, and
one that meets it on `q` swaps its two lines; the swap is moved past the rest of the network by relabeling, as in
`untangle`. What is left never uses the line of the minimum and is read through a permutation (`prune_exists`). -/

theorem geval_cons (c : GComparator m) (G : GNetwork m) (v : Nat → Nat) :
    GNetwork.eval (c :: G) v = GNetwork.eval G (c.apply v) := rfl

theorem geval_untouched : ∀ (G : List (GComparator m)) (l : Nat), (∀ c ∈ G, c.p ≠ l ∧ c.q ≠ l) →
    ∀ v, GNetwork.eval G v l = v l
  | [], _, _, _ => rfl
  | c :: G, l, h, v => by
    have hc := h c List.mem_cons_self
    rw [geval_cons, geval_untouched G l (fun c' hc' => h c' (List.mem_cons_of_mem c hc'))]
    simp [GComparator.apply, Ne.symm hc.1, Ne.symm hc.2]

theorem gapply_comp (c : GComparator m) {φ : Nat → Nat} (hφ : Monotone' φ) (v : Nat → Nat) :
    c.apply (fun k => φ (v k)) = fun k => φ (c.apply v k) := by
  funext k
  unfold GComparator.apply
  split
  · exact (mono_min hφ _ _).symm
  · split
    · exact (mono_max hφ _ _).symm
    · rfl

theorem geval_comp (G : List (GComparator m)) {φ : Nat → Nat} (hφ : Monotone' φ) (v : Nat → Nat) :
    GNetwork.eval G (fun k => φ (v k)) = fun k => φ (GNetwork.eval G v k) := by
  induction G generalizing v with
  | nil => rfl
  | cons c G ih => rw [geval_cons, gapply_comp c hφ v, ih]; rfl

/-- The number of comparators of `G` that meet the minimum entered on line `l` (it moves to `p`). -/
def touchesG : List (GComparator n) → Nat → Nat
  | [], _ => 0
  | c :: G, l => if c.p = l ∨ c.q = l then touchesG G c.p + 1 else touchesG G l

theorem touchesG_toG : ∀ (N : List (Comparator n)) (l : Nat), touchesG (N.map Comparator.toG) l = touches N l
  | [], _ => rfl
  | c :: N, l => by
    simp only [List.map_cons, touchesG, touches, Comparator.toG]
    by_cases hc : c.lo = l ∨ c.hi = l
    · simp only [hc, ↓reduceIte]; rw [touchesG_toG N c.lo]
    · simp only [hc, ↓reduceIte]; rw [touchesG_toG N l]

theorem touchesG_relabel (τ : Perm n) : ∀ (G : List (GComparator n)) (l : Nat), l < n →
    touchesG (G.map (GComparator.relabel τ)) (τ.f l) = touchesG G l
  | [], _, _ => rfl
  | c :: G, l, hl => by
    simp only [List.map_cons, touchesG, GComparator.relabel]
    have e1 : τ.f c.p = τ.f l ↔ c.p = l := ⟨fun h => τ.inj c.hp hl h, fun h => by rw [h]⟩
    have e2 : τ.f c.q = τ.f l ↔ c.q = l := ⟨fun h => τ.inj c.hq hl h, fun h => by rw [h]⟩
    by_cases hc : c.p = l ∨ c.q = l
    · have hc' : τ.f c.p = τ.f l ∨ τ.f c.q = τ.f l := by rcases hc with h | h; exact Or.inl (e1.mpr h); exact Or.inr (e2.mpr h)
      simp only [hc, hc', ↓reduceIte]
      rw [touchesG_relabel τ G c.p c.hp]
    · have hc' : ¬ (τ.f c.p = τ.f l ∨ τ.f c.q = τ.f l) := by
        rintro (h | h)
        · exact hc (Or.inl (e1.mp h))
        · exact hc (Or.inr (e2.mp h))
      simp only [hc, hc', ↓reduceIte]
      rw [touchesG_relabel τ G l hl]

/-- Deleting the comparators that meet the minimum entered on `l`. -/
theorem prune_exists (k : Nat) : ∀ (G : List (GComparator n)) (l : Nat), l < n → G.length = k →
    ∃ (G' : List (GComparator n)) (π : Perm n), G'.length + touchesG G l = G.length ∧
      (∀ c ∈ G', c.p ≠ l ∧ c.q ≠ l) ∧
      ∀ w : Nat → Nat, (∀ x, x < n → x ≠ l → w l < w x) →
        ∀ x, x < n → GNetwork.eval G w x = GNetwork.eval G' w (π.g x) := by
  induction k with
  | zero =>
    intro G l _ hG
    rw [List.length_eq_zero_iff] at hG
    subst hG
    exact ⟨[], Perm.id n, rfl, fun _ h => absurd h List.not_mem_nil, fun _ _ _ _ => rfl⟩
  | succ k ih =>
    intro G l hl hG
    cases G with
    | nil => simp at hG
    | cons c rest =>
      have hlen : rest.length = k := by simp at hG; exact hG
      by_cases hp : c.p = l
      · -- the minimum is on `p`: `c` changes nothing
        obtain ⟨G', π, h1, h2, h3⟩ := ih rest l hl hlen
        refine ⟨G', π, ?_, h2, fun w hw x hx => ?_⟩
        · simp only [touchesG, hp, true_or, ↓reduceIte, List.length_cons]; omega
        · have hcw : c.apply w = w := by
            funext y
            have hq : c.q ≠ l := fun e => c.ne (hp.trans e.symm)
            have hlt := hw c.q c.hq hq
            unfold GComparator.apply
            rw [hp]
            split
            · rename_i hy; rw [hy, Nat.min_eq_left (Nat.le_of_lt hlt)]
            · split
              · rename_i hy; rw [hy, Nat.max_eq_right (Nat.le_of_lt hlt)]
              · rfl
          rw [geval_cons, hcw]
          exact h3 w hw x hx
      · by_cases hq : c.q = l
        · -- the minimum is on `q`: `c` swaps its lines; move the swap past the rest
          let τ : Perm n := Perm.swap c.p c.q c.hp c.hq
          obtain ⟨G', π, h1, h2, h3⟩ :=
            ih (rest.map (GComparator.relabel τ)) l hl (by rw [List.length_map]; exact hlen)
          refine ⟨G', τ.comp π, ?_, h2, fun w hw x hx => ?_⟩
          · have hτ : τ.f c.p = l := by
              show swapF c.p c.q c.p = l
              simp [swapF, hq]
            have := touchesG_relabel τ rest c.p c.hp
            rw [hτ] at this
            rw [this] at h1
            simp only [touchesG, hq, or_true, ↓reduceIte, List.length_cons]
            rw [List.length_map] at h1
            omega
          · have hcw : ∀ y, y < n → w y = c.apply w (τ.g y) := by
              intro y _
              have hpq := hw c.p c.hp hp
              show w y = c.apply w (swapF c.p c.q y)
              unfold GComparator.apply swapF
              rw [hq]
              have hlp : l ≠ c.p := fun e => hp e.symm
              by_cases h1 : y = c.p
              · simp [h1, hlp, Nat.max_eq_left (Nat.le_of_lt hpq)]
              · by_cases h2 : y = l
                · simp [h2, hlp, Nat.min_eq_right (Nat.le_of_lt hpq)]
                · simp [h1, h2]
            have hrel := relabel_eval τ rest hcw (τ.f x) (τ.hf x hx)
            rw [τ.gf x hx] at hrel
            rw [geval_cons, ← hrel, h3 w hw (τ.f x) (τ.hf x hx)]
            rfl
        · -- `c` does not meet the minimum: keep it
          obtain ⟨G', π, h1, h2, h3⟩ := ih rest l hl hlen
          refine ⟨c :: G', π, ?_, ?_, fun w hw x hx => ?_⟩
          · simp only [touchesG, hp, hq, or_self, ↓reduceIte, List.length_cons]; omega
          · intro c' hc'
            rcases List.mem_cons.mp hc' with e | e
            · subst e; exact ⟨hp, hq⟩
            · exact h2 c' e
          · have hw' : ∀ y, y < n → y ≠ l → c.apply w l < c.apply w y := by
              intro y hy hyl
              have hl' : c.apply w l = w l := by simp [GComparator.apply, Ne.symm hp, Ne.symm hq]
              rw [hl']
              have h1 := hw c.p c.hp hp
              have h2 := hw c.q c.hq hq
              have h3 := hw y hy hyl
              unfold GComparator.apply
              split
              · omega
              · split <;> omega
            rw [geval_cons, h3 (c.apply w) hw' x hx, geval_cons]

/-! ## Removing a line that no comparator uses -/

/-- The `k`-th line other than `i`, and back. -/
def dl (i k : Nat) : Nat := if k < i then k else k + 1
def dlInv (i x : Nat) : Nat := if x < i then x else x - 1

theorem dlInv_dl (i k : Nat) : dlInv i (dl i k) = k := by
  unfold dl dlInv
  by_cases h : k < i
  · simp [h]
  · simp [h, show ¬ k + 1 < i by omega]

theorem dl_dlInv {i x : Nat} (h : x ≠ i) : dl i (dlInv i x) = x := by
  unfold dl dlInv
  by_cases h1 : x < i
  · simp [h1]
  · simp [h1, show ¬ x - 1 < i by omega]
    omega

theorem dl_ne (i k : Nat) : dl i k ≠ i := by unfold dl; split <;> omega

theorem dl_lt {i k n : Nat} (hk : k < n - 1) (hi : i < n) : dl i k < n := by unfold dl; split <;> omega

theorem dlInv_lt {i x n : Nat} (hx : x < n) (hxi : x ≠ i) (hi : i < n) : dlInv i x < n - 1 := by
  unfold dlInv; split <;> omega

/-- A comparator that does not use the line `i`, on the other `n - 1` lines. -/
def delComp (i : Nat) (hi : i < n) (c : GComparator n) (h : c.p ≠ i ∧ c.q ≠ i) : GComparator (n - 1) :=
  ⟨dlInv i c.p, dlInv i c.q, fun e => c.ne (by
      have := congrArg (dl i) e
      rwa [dl_dlInv h.1, dl_dlInv h.2] at this),
    dlInv_lt c.hp h.1 hi, dlInv_lt c.hq h.2 hi⟩

/-- A network that does not use the line `i`, on the other `n - 1` lines. -/
def delNet (i : Nat) (hi : i < n) (G : List (GComparator n)) : List (GComparator (n - 1)) :=
  G.filterMap fun c => if h : c.p ≠ i ∧ c.q ≠ i then some (delComp i hi c h) else none

theorem delNet_length (i : Nat) (hi : i < n) : ∀ (G : List (GComparator n)), (∀ c ∈ G, c.p ≠ i ∧ c.q ≠ i) →
    (delNet i hi G).length = G.length
  | [], _ => rfl
  | c :: G, h => by
    have hc := h c List.mem_cons_self
    simp only [delNet, List.filterMap_cons, hc, ne_eq, not_false_eq_true, and_self, ↓reduceDIte,
      List.length_cons]
    have := delNet_length i hi G (fun c' hc' => h c' (List.mem_cons_of_mem c hc'))
    simp only [delNet] at this
    rw [this]

theorem delNet_eval (i : Nat) (hi : i < n) : ∀ (G : List (GComparator n)), (∀ c ∈ G, c.p ≠ i ∧ c.q ≠ i) →
    ∀ w : Nat → Nat, ∀ k, k < n - 1 →
      GNetwork.eval (delNet i hi G) (fun j => w (dl i j)) k = GNetwork.eval G w (dl i k)
  | [], _, _, _, _ => rfl
  | c :: G, h, w, k, hk => by
    have hc := h c List.mem_cons_self
    have hG : ∀ c' ∈ G, c'.p ≠ i ∧ c'.q ≠ i := fun c' hc' => h c' (List.mem_cons_of_mem c hc')
    have e : delNet i hi (c :: G) = delComp i hi c hc :: delNet i hi G := by
      simp only [delNet, List.filterMap_cons, hc, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
    rw [e, geval_cons, geval_cons]
    have hw : (delComp i hi c hc).apply (fun j => w (dl i j)) = fun j => c.apply w (dl i j) := by
      funext j
      have e1 : j = dlInv i c.p ↔ dl i j = c.p :=
        ⟨fun e => by rw [e, dl_dlInv hc.1], fun e => by rw [← e, dlInv_dl]⟩
      have e2 : j = dlInv i c.q ↔ dl i j = c.q :=
        ⟨fun e => by rw [e, dl_dlInv hc.2], fun e => by rw [← e, dlInv_dl]⟩
      show (if j = dlInv i c.p then min (w (dl i (dlInv i c.p))) (w (dl i (dlInv i c.q)))
          else if j = dlInv i c.q then max (w (dl i (dlInv i c.p))) (w (dl i (dlInv i c.q))) else w (dl i j)) =
        (if dl i j = c.p then min (w c.p) (w c.q) else if dl i j = c.q then max (w c.p) (w c.q) else w (dl i j))
      rw [dl_dlInv hc.1, dl_dlInv hc.2]
      simp only [e1, e2]
    rw [hw]
    exact delNet_eval i hi G hG (c.apply w) k hk

/-! ## Counting lemmas -/

theorem vsum_del (f : Nat → Nat) {i n : Nat} (hi : i < n) : vsum n f = f i + vsum (n - 1) (fun k => f (dl i k)) := by
  have h1 := vsum_split f i (n - i)
  rw [show i + (n - i) = n by omega] at h1
  have h2 := vsum_split (fun k => f (dl i k)) i (n - 1 - i)
  rw [show i + (n - 1 - i) = n - 1 by omega] at h2
  have h3 : vsum i (fun k => f (dl i k)) = vsum i f :=
    vsum_congr i (fun k hk => by simp [dl, hk])
  have h4 : vsum (n - i) (fun j => f (i + j)) = f i + vsum (n - 1 - i) (fun j => f (dl i (i + j))) := by
    have e : n - i = 1 + (n - 1 - i) := by omega
    rw [e, vsum_split (fun j => f (i + j)) 1 (n - 1 - i)]
    simp only [vsum, Nat.zero_add, Nat.add_zero]
    congr 1
    apply vsum_congr
    intro j _
    simp only [dl, show ¬ i + j < i by omega, ↓reduceIte]
    rw [show i + (1 + j) = i + j + 1 by omega]
  rw [h1, h2, h3, h4]
  omega

theorem vsum_top (t : Nat) : ∀ n, t ≤ n → vsum n (fun x => if n - t ≤ x then 1 else 0) = t := by
  intro n htn
  have h := vsum_split (fun x => if n - t ≤ x then 1 else 0) (n - t) t
  rw [show n - t + t = n by omega] at h
  rw [h, vsum_eq_zero (n - t) (fun i hi => by simp [show ¬ n - t ≤ i by omega]),
    vsum_const_one t (fun j _ => by simp)]
  omega

/-- An upward closed predicate on `0, …, M - 1` holds exactly from `M - (its count)` on. -/
theorem upclosed_count (P : Nat → Prop) [DecidablePred P] : ∀ M, (∀ a b, a < M → b < M → a ≤ b → P a → P b) →
    ∀ y, y < M → (P y ↔ M - vsum M (fun y => if P y then 1 else 0) ≤ y)
  | 0, _, _, hy => absurd hy (Nat.not_lt_zero _)
  | M + 1, hP, y, hy => by
    have hle := vsum_le_one (v := fun y => if P y then 1 else 0)
      (fun k => by show (if P k then 1 else 0) ≤ 1; split <;> omega) M
    by_cases hM : P M
    · have ih := upclosed_count P M (fun a b ha hb hab hpa => hP a b (by omega) (by omega) hab hpa)
      simp only [vsum, hM, ↓reduceIte]
      by_cases hyM : y = M
      · subst hyM; simp only [hM, true_iff]; omega
      · rw [ih y (by omega)]; omega
    · have hnone : ∀ a, a < M + 1 → ¬ P a := fun a ha hpa => hM (hP a M ha (by omega) (by omega) hpa)
      have h0 : vsum M (fun y => if P y then 1 else 0) = 0 :=
        vsum_eq_zero M (fun a ha => by simp [hnone a (by omega)])
      simp only [vsum, hM, ↓reduceIte, h0]
      simp only [hnone y hy, false_iff]
      omega

/-! ## The step lemma -/

/-- The step lemma: for `t ≥ 2` and `n ≥ t + 1`, every network that selects the `t` largest of `n` inputs yields one
for `n - 1` inputs with at least two fewer comparators. -/
theorem step (t n : Nat) (ht : 2 ≤ t) (hn : t + 1 ≤ n) (N : Network n) (hN : Selects t n N) :
    ∃ N' : Network (n - 1), Selects t (n - 1) N' ∧ N'.length + 2 ≤ N.length := by
  obtain ⟨i, hi, h2⟩ := exists_two_touches hN ht hn
  obtain ⟨G', π, hlen, hU, hsem⟩ := prune_exists _ (N.map Comparator.toG) i hi rfl
  rw [touchesG_toG, List.length_map] at hlen
  obtain ⟨S, ρ, hSlen, hSsem⟩ := untangle (delNet i hi G').length (delNet i hi G') rfl
  have hDlen := delNet_length i hi G' hU
  refine ⟨S, ?_, by omega⟩
  -- the input of `N` made from an input `u` of `S`
  let w : (Nat → Nat) → Nat → Nat := fun u x => if x = i then 0 else u (dlInv i x) + 1
  have hwmin : ∀ u x, x < n → x ≠ i → w u i < w u x := by
    intro u x _ hx; simp [w, hx]
  have hwdl : ∀ u, (fun j => w u (dl i j)) = fun j => u j + 1 := by
    intro u; funext j; simp [w, dl_ne, dlInv_dl]
  -- the lines of `N` and of `S`
  let θinv : Nat → Nat := fun y => π.f (dl i (ρ.g y))
  have hθinv_lt : ∀ y, y < n - 1 → θinv y < n := fun y hy => π.hf _ (dl_lt (ρ.hg y hy) hi)
  have hθinv_g : ∀ y, y < n - 1 → π.g (θinv y) = dl i (ρ.g y) := fun y hy => π.gf _ (dl_lt (ρ.hg y hy) hi)
  -- the key relation: the outputs of `N` and `S` differ by 1, away from the minimum
  have hkey : ∀ u y, y < n - 1 → N.eval (w u) (θinv y) = S.eval u y + 1 := by
    intro u y hy
    have e1 := hsem (w u) (hwmin u) (θinv y) (hθinv_lt y hy)
    rw [eval_toG, hθinv_g y hy] at e1
    have e2 := delNet_eval i hi G' hU (w u) (ρ.g y) (ρ.hg y hy)
    rw [hwdl u] at e2
    have e3 := congrFun (geval_comp (delNet i hi G') (φ := fun x => x + 1)
      (fun x y h => by show x + 1 ≤ y + 1; omega) u) (ρ.g y)
    have e4 := hSsem u (ρ.g y) (ρ.hg y hy)
    rw [ρ.fg y hy] at e4
    rw [e1, ← e2, e3, e4]
  have hmin0 : ∀ u, N.eval (w u) (π.f i) = 0 := by
    intro u
    rw [← eval_toG, hsem (w u) (hwmin u) (π.f i) (π.hf i hi), π.gf i hi, geval_untouched G' i hU]
    simp [w]
  -- every line of `N` other than `π.f i` is some `θinv y`
  have hcover : ∀ x, x < n → x ≠ π.f i → ∃ y, y < n - 1 ∧ θinv y = x := by
    intro x hx hxi
    have hgx : π.g x ≠ i := fun e => hxi (by rw [← e, π.fg x hx])
    refine ⟨ρ.f (dlInv i (π.g x)), ρ.hf _ (dlInv_lt (π.hg x hx) hgx hi), ?_⟩
    show π.f (dl i (ρ.g (ρ.f (dlInv i (π.g x))))) = x
    rw [ρ.gf _ (dlInv_lt (π.hg x hx) hgx hi), dl_dlInv hgx, π.fg x hx]
  -- the minimum ends below `n - t`
  have hxbot : π.f i < n - t := by
    apply Classical.byContradiction
    intro hge
    obtain ⟨y, hy, hyx⟩ := hcover 0 (by omega) (by omega)
    have := hN (w (fun _ => 0)) 0 (π.f i) (by omega) (by omega) (π.hf i hi)
    have h0 := hmin0 (fun _ => 0)
    have hk := hkey (fun _ => 0) y hy
    rw [hyx] at hk
    rw [h0, hk] at this
    omega
  have hθinv_ne : ∀ y, y < n - 1 → θinv y ≠ π.f i := by
    intro y hy e
    have := congrArg π.g e
    rw [hθinv_g y hy, π.gf i hi] at this
    exact dl_ne i _ this
  -- `P y`: the line of `N` that corresponds to the line `y` of `S` is one of the top `t`
  let P : Nat → Prop := fun y => n - t ≤ θinv y
  have hsel : ∀ u a b, a < n - 1 → b < n - 1 → ¬ P a → P b → S.eval u a ≤ S.eval u b := by
    intro u a b ha hb hPa hPb
    have := hN (w u) (θinv a) (θinv b) (by simp only [P] at hPa; omega) hPb (hθinv_lt b hb)
    rw [hkey u a ha, hkey u b hb] at this
    omega
  have hid : S.eval (fun k => k) = fun k => k := eval_of_sorted S (fun i j h _ => h)
  have hup : ∀ a b, a < n - 1 → b < n - 1 → a ≤ b → P a → P b := by
    intro a b ha hb hab hPa
    apply Classical.byContradiction
    intro hPb
    have := hsel (fun k => k) b a hb ha hPb hPa
    rw [hid] at this
    have hba : a = b := by simp only at this; omega
    subst hba
    exact hPb hPa
  -- exactly `t` lines of `S` satisfy `P`
  have hcount : vsum (n - 1) (fun y => if P y then 1 else 0) = t := by
    let u : Nat → Nat := fun y => if P y then 1 else 0
    have hu1 : ∀ k, u k ≤ 1 := fun k => by simp only [u]; split <;> omega
    have hus : S.eval u = u := eval_of_sorted S (fun a b hab hb => by
      simp only [u]
      by_cases hPa : P a
      · simp [hPa, hup a b (by omega) hb hab hPa]
      · simp [hPa])
    have hthr : ∀ x, x < n → thr 2 (N.eval (w u) x) = if n - t ≤ x then 1 else 0 := by
      intro x hx
      by_cases hxi : x = π.f i
      · subst hxi
        rw [hmin0]
        simp [thr, show ¬ n - t ≤ π.f i by omega]
      · obtain ⟨y, hy, hyx⟩ := hcover x hx hxi
        rw [← hyx, hkey u y hy, hus]
        simp only [thr, u, P]
        by_cases hP : n - t ≤ θinv y <;> simp [hP]
    have h1 : vsum n (fun x => thr 2 (N.eval (w u) x)) = t := by
      rw [vsum_congr n hthr, vsum_top t n (by omega)]
    rw [← eval_comp N (thr_mono 2) (w u), eval_vsum, vsum_del _ hi] at h1
    have h2 : vsum (n - 1) (fun k => thr 2 (w u (dl i k))) = vsum (n - 1) u := by
      apply vsum_congr
      intro k _
      simp only [w, dl_ne, ↓reduceIte, dlInv_dl, thr]
      have := hu1 k
      split <;> omega
    have h3 : thr 2 (w u i) = 0 := by simp [thr, w]
    rw [h2, h3] at h1
    simpa [u] using h1
  intro u a b ha hb hbn
  have hb' : b < n - 1 := hbn
  have hPa : ¬ P a := by
    rw [upclosed_count P (n - 1) hup a (by omega), hcount]; omega
  have hPb : P b := by
    rw [upclosed_count P (n - 1) hup b hb', hcount]; omega
  exact hsel u a b (by omega) hb' hPa hPb

/-- U_t(n) ≥ U_t(n - 1) + 2 for `t ≥ 2` and `n ≥ t + 1`, as a transfer of lower bounds. -/
theorem lower_step (t n b : Nat) (ht : 2 ≤ t) (hn : t + 1 ≤ n)
    (hb : ∀ N : Network (n - 1), Selects t (n - 1) N → b ≤ N.length) :
    ∀ N : Network n, Selects t n N → b + 2 ≤ N.length := by
  intro N hN
  obtain ⟨N', hN', hl⟩ := step t n ht hn N hN
  have := hb N' hN'
  omega

end LTP.Select
