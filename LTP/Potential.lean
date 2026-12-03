module

public import LTP.Grid
public import LTP.Zeros

@[expose] public section

/-!
# The lead-pattern potential and its soundness (plain version)

State: for every grid point `(i, j)` the current vector `S i j` (at the start `u a b i j`, after a network
`N.eval (u a b i j)`). The pattern of channel `k` is `(i, j) ↦ S i j k ∈ {0, 1}`, monotone in `i` and `j`.
Its staircase is the list `t_0, …, t_a` with `t_i` = the number of `j ≤ b` where the pattern is 0
(= the least `j` with value 1, or `b + 1`). Union of patterns = pointwise min of staircases, intersection =
pointwise max. A comparator turns the staircases `(f, g)` of its two channels into `(pmax f g, pmin f g)`
(min-output = intersection first).

The potential is `Σ_{k < m} w (staircase of channel k)`. One comparator changes it by
`w (pmin f g) + w (pmax f g) - w f - w g`, which is 0 when `f, g` are comparable and at most `den` by the
certificate condition otherwise. Summing over the network gives `Φ ≤ den * N.length`.

STATUS (2026-10-27 23:32Z): complete, no `sorry`. Main result: `lower_bound_plain`.
-/

namespace LTP

/-- Number of `j ∈ {0, …, b}` with `f j = 0`. -/
def zeros (b : Nat) (f : Nat → Nat) : Nat := zcount f (b + 1)

/-- The staircase of channel `k` in the state `S`. -/
def stair (a b : Nat) (S : Nat → Nat → Nat → Nat) (k : Nat) : List Nat :=
  (List.range (a + 1)).map (fun i => zeros b (fun j => S i j k))

/-- Pointwise min and max of staircases (union and intersection of up-sets). -/
def pmin (f g : List Nat) : List Nat := List.zipWith min f g
def pmax (f g : List Nat) : List Nat := List.zipWith max f g

/-- `f ≤ g` pointwise (same length). -/
def sle (f g : List Nat) : Bool := (List.zipWith (fun x y => decide (x ≤ y)) f g).all id

def comparable (f g : List Nat) : Bool := sle f g || sle g f

/-- A valid staircase of `M(a, b)`: length `a + 1`, entries `≤ b + 1`, nonincreasing. -/
def validStair (a b : Nat) (t : List Nat) : Prop :=
  t.length = a + 1 ∧ (∀ x ∈ t, x ≤ b + 1) ∧ ∀ i, i + 1 < t.length → t[i+1]! ≤ t[i]!

/-- The potential of a state on `m` channels. -/
def pot (a b m : Nat) (w : List Nat → Int) (S : Nat → Nat → Nat → Nat) : Int :=
  ((List.range m).map (fun k => w (stair a b S k))).sum

/-- The plain certificate condition. -/
def CondPlain (a b : Nat) (den : Int) (w : List Nat → Int) : Prop :=
  ∀ f g, validStair a b f → validStair a b g → comparable f g = false →
    w (pmin f g) + w (pmax f g) - w f - w g ≤ den

/-- A state is a monotone 0-1 family of vectors on the grid. -/
def MonoState (S : Nat → Nat → Nat → Nat) : Prop :=
  (∀ i j k, S i j k ≤ 1) ∧ (∀ i j i' j' k, i ≤ i' → j ≤ j' → S i j k ≤ S i' j' k)

theorem monoState_u (a b : Nat) : MonoState (fun i j => u a b i j) :=
  ⟨fun i j k => u_le_one a b i j k, fun _ _ _ _ k hi hj => u_mono hi hj k⟩

theorem monoState_apply (c : Comparator m) {S : Nat → Nat → Nat → Nat} (h : MonoState S) :
    MonoState (fun i j => c.apply (S i j)) :=
  ⟨fun i j k => c.apply_le_one (h.1 i j) k,
   fun i j i' j' k hi hj => c.apply_mono (fun k' => h.2 i j i' j' k' hi hj) k⟩

/-- Staircases of a monotone state are valid. -/
theorem stair_valid {a b : Nat} {S : Nat → Nat → Nat → Nat} (h : MonoState S) (k : Nat) :
    validStair a b (stair a b S k) := by
  refine ⟨by simp [stair], ?_, ?_⟩
  · intro x hx
    simp only [stair, List.mem_map, List.mem_range] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact zcount_le _ _
  · intro i hi
    simp only [stair, List.length_map, List.length_range] at hi
    have h1 : i < a + 1 := by omega
    simp only [stair, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      List.getElem?_range h1, Option.map_some, Option.getD_some]
    unfold zeros
    exact zcount_anti (fun j => h.2 i j (i + 1) j k (Nat.le_succ i) (Nat.le_refl j)) _

theorem mono01_row {S : Nat → Nat → Nat → Nat} (h : MonoState S) (i k : Nat) : Mono01 (fun j => S i j k) :=
  ⟨fun j => h.1 i j k, fun j j' hj => h.2 i j i j' k (Nat.le_refl i) hj⟩

theorem stair_apply_other (c : Comparator m) (S : Nat → Nat → Nat → Nat) (k : Nat) (h1 : k ≠ c.lo)
    (h2 : k ≠ c.hi) : stair a b (fun i j => c.apply (S i j)) k = stair a b S k := by
  unfold stair
  congr 1
  funext i
  unfold zeros
  congr 1
  funext j
  simp [Comparator.apply, h1, h2]

theorem stair_apply_lo (c : Comparator m) {S : Nat → Nat → Nat → Nat} (h : MonoState S) :
    stair a b (fun i j => c.apply (S i j)) c.lo = pmax (stair a b S c.lo) (stair a b S c.hi) := by
  unfold stair pmax
  rw [List.zipWith_map, List.zipWith_self]
  congr 1
  funext i
  unfold zeros
  have e : (fun j => c.apply (S i j) c.lo) = (fun j => min (S i j c.lo) (S i j c.hi)) := by
    funext j; simp [Comparator.apply]
  rw [e, zcount_min (mono01_row h i c.lo) (mono01_row h i c.hi)]

theorem stair_apply_hi (c : Comparator m) {S : Nat → Nat → Nat → Nat} (h : MonoState S) :
    stair a b (fun i j => c.apply (S i j)) c.hi = pmin (stair a b S c.lo) (stair a b S c.hi) := by
  unfold stair pmin
  rw [List.zipWith_map, List.zipWith_self]
  congr 1
  funext i
  unfold zeros
  have hne : c.hi ≠ c.lo := Nat.ne_of_gt c.lt
  have e : (fun j => c.apply (S i j) c.hi) = (fun j => max (S i j c.lo) (S i j c.hi)) := by
    funext j; simp [Comparator.apply, hne]
  rw [e, zcount_max (mono01_row h i c.lo) (mono01_row h i c.hi)]

/-- `Σ_{k < m} F k` over `List.range`. -/
def rsum (m : Nat) (F : Nat → Int) : Int := ((List.range m).map F).sum

theorem rsum_succ (m : Nat) (F : Nat → Int) : rsum (m + 1) F = rsum m F + F m := by
  simp [rsum, List.range_succ, List.map_append, List.sum_append]

/-- Changing a function at one point below `m` changes the sum by the difference there. -/
theorem rsum_update1 {m lo : Nat} (hm : lo < m) (F G : Nat → Int) (hFG : ∀ k, k ≠ lo → G k = F k) :
    rsum m G = rsum m F + (G lo - F lo) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [rsum_succ, rsum_succ]
    by_cases h : lo < m
    · rw [ih h, hFG m (by omega)]; omega
    · have hlo : lo = m := by omega
      have hs : rsum m G = rsum m F := by
        unfold rsum
        congr 1
        apply List.map_congr_left
        intro k hk
        exact hFG k (by have := List.mem_range.mp hk; omega)
      rw [hs, hlo]; omega

/-- Changing a function at two points below `m`. -/
theorem rsum_update2 {m lo hi : Nat} (hlh : lo < hi) (hm : hi < m) (F G : Nat → Int)
    (hFG : ∀ k, k ≠ lo → k ≠ hi → G k = F k) :
    rsum m G = rsum m F + (G lo - F lo) + (G hi - F hi) := by
  let H : Nat → Int := fun k => if k = hi then F k else G k
  have h1 : rsum m G = rsum m H + (G hi - H hi) :=
    rsum_update1 hm H G (fun k hk => by simp [H, hk])
  have h2 : rsum m H = rsum m F + (H lo - F lo) :=
    rsum_update1 (by omega) F H (fun k hk => by
      by_cases hkh : k = hi
      · simp [H, hkh]
      · simp [H, hkh]; exact hFG k hk hkh)
  have e1 : H hi = F hi := by simp [H]
  have e2 : H lo = G lo := by simp [H, Nat.ne_of_lt hlh]
  rw [h1, h2, e1, e2]

/-- The step lemma: one comparator changes the potential by the pair term of its two channels. -/
theorem pot_apply (a b : Nat) (w : List Nat → Int) (c : Comparator m) {S : Nat → Nat → Nat → Nat}
    (h : MonoState S) :
    pot a b m w (fun i j => c.apply (S i j)) =
      pot a b m w S + (w (pmin (stair a b S c.lo) (stair a b S c.hi)) +
        w (pmax (stair a b S c.lo) (stair a b S c.hi)) - w (stair a b S c.lo) - w (stair a b S c.hi)) := by
  have key := rsum_update2 c.lt c.bound (fun k => w (stair a b S k))
    (fun k => w (stair a b (fun i j => c.apply (S i j)) k))
    (fun k h1 h2 => congrArg w (stair_apply_other c S k h1 h2))
  have e : ∀ T : Nat → Nat → Nat → Nat, pot a b m w T = rsum m (fun k => w (stair a b T k)) := fun _ => rfl
  rw [e, e, key, stair_apply_lo c h, stair_apply_hi c h]
  omega

theorem sle_pmin_pmax : ∀ (f g : List Nat), f.length = g.length → sle f g = true →
    pmin f g = f ∧ pmax f g = g
  | [], [], _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | x :: f, y :: g, hl, hs => by
    simp only [sle, List.zipWith_cons_cons, List.all_cons, id, Bool.and_eq_true, decide_eq_true_eq] at hs
    have ih := sle_pmin_pmax f g (by simpa using hl) (by simpa [sle] using hs.2)
    simp only [pmin, pmax, List.zipWith_cons_cons] at ih ⊢
    exact ⟨by rw [ih.1, Nat.min_eq_left hs.1], by rw [ih.2, Nat.max_eq_right hs.1]⟩

theorem pmin_comm (f g : List Nat) : pmin f g = pmin g f := by
  unfold pmin; exact List.zipWith_comm_of_comm (fun x y => Nat.min_comm x y)

theorem pmax_comm (f g : List Nat) : pmax f g = pmax g f := by
  unfold pmax; exact List.zipWith_comm_of_comm (fun x y => Nat.max_comm x y)

/-- Comparable staircases: the pair term is 0. -/
theorem pair_term_comparable (w : List Nat → Int) {f g : List Nat} (hl : f.length = g.length)
    (hc : comparable f g = true) : w (pmin f g) + w (pmax f g) - w f - w g = 0 := by
  unfold comparable at hc
  rcases Bool.or_eq_true_iff.mp hc with h | h
  · have := sle_pmin_pmax f g hl h
    rw [this.1, this.2]; omega
  · have := sle_pmin_pmax g f hl.symm h
    rw [pmin_comm, pmax_comm, this.1, this.2]; omega

/-- Soundness over a network, from any monotone state. -/
theorem pot_network (a b : Nat) (den : Int) (w : List Nat → Int) (hw : CondPlain a b den w) (hden : 0 ≤ den) :
    ∀ (N : Network m) (S : Nat → Nat → Nat → Nat), MonoState S →
      pot a b m w (fun i j => N.eval (S i j)) - pot a b m w S ≤ den * N.length := by
  intro N
  induction N with
  | nil => intro S _; simp
  | cons c N ih =>
    intro S hS
    have h1 := ih (fun i j => c.apply (S i j)) (monoState_apply c hS)
    have hstep := pot_apply a b w c hS
    have hv1 := stair_valid (a := a) (b := b) hS c.lo
    have hv2 := stair_valid (a := a) (b := b) hS c.hi
    have hpair : w (pmin (stair a b S c.lo) (stair a b S c.hi)) + w (pmax (stair a b S c.lo) (stair a b S c.hi)) -
        w (stair a b S c.lo) - w (stair a b S c.hi) ≤ den := by
      by_cases hc : comparable (stair a b S c.lo) (stair a b S c.hi) = true
      · rw [pair_term_comparable w (by rw [hv1.1, hv2.1]) hc]; exact hden
      · exact hw _ _ hv1 hv2 (by simpa using hc)
    have e : (fun i j => Network.eval (c :: N) (S i j)) = (fun i j => Network.eval N (c.apply (S i j))) := rfl
    have hlen : (((c :: N).length : Nat) : Int) = (N.length : Int) + 1 := by simp
    rw [e, hlen, Int.mul_add, Int.mul_one]
    generalize den * (N.length : Int) = X at *
    omega

/-- The output staircases of a sorting network on the grid. -/
def Tstair (a b m k : Nat) : List Nat :=
  (List.range (a + 1)).map (fun i => zeros b (fun j => if m ≤ i + j + k then 1 else 0))

/-- `Φ = Σ_k w(T_k) - Σ_k w(X_k)`, with the input staircases computed from the grid inputs themselves. -/
def phi (a b : Nat) (w : List Nat → Int) : Int :=
  ((List.range (a + b)).map (fun k => w (Tstair a b (a + b) k))).sum - pot a b (a + b) w (fun i j => u a b i j)

/-- A comparator keeps the sum of the entries on its channels. -/
theorem rsum_apply (c : Comparator m) (v : Nat → Nat) :
    rsum m (fun k => (c.apply v k : Int)) = rsum m (fun k => (v k : Int)) := by
  have key := rsum_update2 c.lt c.bound (fun k => (v k : Int)) (fun k => (c.apply v k : Int))
    (fun k h1 h2 => by simp [Comparator.apply, h1, h2])
  rw [key]
  have hlo : c.apply v c.lo = min (v c.lo) (v c.hi) := by simp [Comparator.apply]
  have hhi : c.apply v c.hi = max (v c.lo) (v c.hi) := by simp [Comparator.apply, Nat.ne_of_gt c.lt]
  simp only [hlo, hhi]
  omega

theorem rsum_eval (N : Network m) (v : Nat → Nat) :
    rsum m (fun k => (N.eval v k : Int)) = rsum m (fun k => (v k : Int)) := by
  induction N generalizing v with
  | nil => rfl
  | cons c N ih => rw [Network.eval_cons, ih, rsum_apply]

/-- Closed form of the partial sums of a grid input. -/
theorem rsum_u_partial (a b i j : Nat) (hi : i ≤ a) (hj : j ≤ b) (n : Nat) :
    rsum n (fun k => (u a b i j k : Int)) =
      ((min n a - min n (a - i) + (min n (a + b) - min n (a + b - j)) : Nat) : Int) := by
  induction n with
  | zero => simp [rsum]
  | succ n ih =>
    rw [rsum_succ, ih]
    unfold u
    split <;> (try split) <;> (try split) <;> omega

theorem rsum_u (a b i j : Nat) (hi : i ≤ a) (hj : j ≤ b) :
    rsum (a + b) (fun k => (u a b i j k : Int)) = (i + j : Nat) := by
  rw [rsum_u_partial a b i j hi hj]
  congr 1
  omega

theorem rsum_nonneg (m : Nat) (v : Nat → Nat) : 0 ≤ rsum m (fun k => (v k : Int)) := by
  induction m with
  | zero => simp [rsum]
  | succ m ih => rw [rsum_succ]; omega

/-- If all entries `k ≤ j < m` are 1, the sum is at least `m - k`. -/
theorem rsum_ge_tail (m k : Nat) (v : Nat → Nat) (h : ∀ j, k ≤ j → j < m → v j = 1) :
    ((m - k : Nat) : Int) ≤ rsum m (fun j => (v j : Int)) := by
  induction m with
  | zero => simp [rsum]
  | succ m ih =>
    rw [rsum_succ]
    by_cases hkm : k ≤ m
    · have := ih (fun j h1 h2 => h j h1 (by omega))
      have hv := h m hkm (Nat.lt_succ_self m)
      rw [hv]; omega
    · have := rsum_nonneg m v; omega

/-- If the entries `j ≤ k` are 0 and all entries are at most 1, the sum is at most `m - (k+1)`. -/
theorem rsum_le_head (m k : Nat) (v : Nat → Nat) (h0 : ∀ j, j ≤ k → v j = 0) (h1 : ∀ j, v j ≤ 1) :
    rsum m (fun j => (v j : Int)) ≤ ((m - (k + 1) : Nat) : Int) := by
  induction m with
  | zero => simp [rsum]
  | succ m ih =>
    rw [rsum_succ]
    by_cases hkm : m ≤ k
    · rw [h0 m hkm]; omega
    · have := h1 m; omega

/-- A sorted 0-1 vector on `m` channels with entry sum `s` is `0…0 1…1` with `s` ones. -/
theorem sorted01_value (m : Nat) (v : Nat → Nat) (hs : Sorted m v) (h1 : ∀ j, v j ≤ 1) (k : Nat) (hk : k < m) :
    v k = if m ≤ (rsum m (fun j => (v j : Int))).toNat + k then 1 else 0 := by
  have hnn := rsum_nonneg m v
  by_cases hv : v k = 0
  · have h0 : ∀ j, j ≤ k → v j = 0 := fun j hj => by have := hs j k hj hk; omega
    have := rsum_le_head m k v h0 h1
    rw [hv]; split <;> omega
  · have hv1 : v k = 1 := by have := h1 k; omega
    have ht : ∀ j, k ≤ j → j < m → v j = 1 := fun j hkj hj => by
      have := hs k j hkj hj; have := h1 j; omega
    have := rsum_ge_tail m k v ht
    rw [hv1]; split <;> omega

theorem zcount_congr {f g : Nat → Nat} (n : Nat) (h : ∀ j, j < n → f j = g j) : zcount f n = zcount g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [zcount]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

/-- A merging network ends in the output staircases. -/
theorem pot_merges (a b : Nat) (w : List Nat → Int) (N : Network (a + b)) (hN : Merges a b N) :
    pot a b (a + b) w (fun i j => N.eval (u a b i j)) =
      ((List.range (a + b)).map (fun k => w (Tstair a b (a + b) k))).sum := by
  have hval : ∀ i j k, i ≤ a → j ≤ b → k < a + b →
      N.eval (u a b i j) k = if a + b ≤ i + j + k then 1 else 0 := by
    intro i j k hi hj hk
    have hs := hN (u a b i j) (u_twoChain a b i j)
    have h1 := N.eval_le_one (u_le_one a b i j)
    rw [sorted01_value (a + b) _ hs h1 k hk, rsum_eval, rsum_u a b i j hi hj]
    split <;> split <;> omega
  unfold pot
  congr 1
  apply List.map_congr_left
  intro k hk
  have hk' := List.mem_range.mp hk
  congr 1
  unfold stair Tstair
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  unfold zeros
  exact zcount_congr (b + 1) (fun j hj => hval i j k (by omega) (by omega) hk')

/-- THE LOWER BOUND (plain LTP): `Φ ≤ den * size` for every merging network. -/
theorem lower_bound_plain (a b : Nat) (den : Int) (w : List Nat → Int) (hw : CondPlain a b den w)
    (hden : 0 ≤ den) (N : Network (a + b)) (hN : Merges a b N) : phi a b w ≤ den * N.length := by
  have h := pot_network a b den w hw hden N (fun i j => u a b i j) (monoState_u a b)
  rw [pot_merges a b w N hN] at h
  unfold phi
  exact h

end LTP
