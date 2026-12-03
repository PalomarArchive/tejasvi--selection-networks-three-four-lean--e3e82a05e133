module

public import LTP.Defs

@[expose] public section

/-!
# The general definition: either comparator direction, any input layout, any output order

A generalized comparator `(p, q)` puts the minimum on `p` and the maximum on `q`, whichever of `p`, `q` is smaller.
A general `(a, b)`-merging network on `a + b` channels receives input `k` (`x_{k+1}` for `k < a`, `y_{k-a+1}` for
`a ≤ k`) on channel `σ k` and delivers the `k`-th smallest output on channel `ρ k`, for permutations `σ`, `ρ` of the
channels. Every such network gives a standard network with the A-then-B layout and the same size (Knuth, TAOCP 5.3.4,
Ex. 16): relabel the channels so that the inputs are in A-then-B order, then untangle the reversed comparators one at
a time (`untangle`). The output order of the resulting standard network is forced to be the identity by the input
`0, 1, …, a+b-1`, which every standard network leaves fixed. So the least size is the same in both settings
(`minMerge_iff_gen`).
-/

namespace LTP

/-- A permutation of the channels `0, …, m-1`, with its inverse. -/
structure Perm (m : Nat) where
  f : Nat → Nat
  g : Nat → Nat
  hf : ∀ k, k < m → f k < m
  hg : ∀ k, k < m → g k < m
  gf : ∀ k, k < m → g (f k) = k
  fg : ∀ k, k < m → f (g k) = k

def Perm.id (m : Nat) : Perm m :=
  ⟨fun k => k, fun k => k, fun _ h => h, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩

def Perm.symm (σ : Perm m) : Perm m := ⟨σ.g, σ.f, σ.hg, σ.hf, σ.fg, σ.gf⟩

/-- First `τ`, then `σ`. -/
def Perm.comp (σ τ : Perm m) : Perm m :=
  ⟨fun k => σ.f (τ.f k), fun k => τ.g (σ.g k), fun k h => σ.hf _ (τ.hf k h), fun k h => τ.hg _ (σ.hg k h),
   fun k h => by rw [σ.gf _ (τ.hf k h), τ.gf k h],
   fun k h => by rw [τ.fg _ (σ.hg k h), σ.fg k h]⟩

theorem Perm.inj (σ : Perm m) {i j : Nat} (hi : i < m) (hj : j < m) (h : σ.f i = σ.f j) : i = j := by
  rw [← σ.gf i hi, h, σ.gf j hj]

def swapF (p q : Nat) (k : Nat) : Nat := if k = p then q else if k = q then p else k

theorem swapF_swapF (p q k : Nat) : swapF p q (swapF p q k) = k := by
  unfold swapF
  by_cases h1 : k = p
  · subst h1
    by_cases h2 : q = k
    · subst h2; simp
    · simp [h2]
  · by_cases h2 : k = q
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- The transposition of the channels `p` and `q`. -/
def Perm.swap (p q : Nat) (hp : p < m) (hq : q < m) : Perm m :=
  ⟨swapF p q, swapF p q, fun k hk => by unfold swapF; split <;> (try split) <;> omega,
   fun k hk => by unfold swapF; split <;> (try split) <;> omega,
   fun k _ => swapF_swapF p q k, fun k _ => swapF_swapF p q k⟩

/-- A generalized comparator: minimum to `p`, maximum to `q`, in either direction. -/
structure GComparator (m : Nat) where
  p : Nat
  q : Nat
  ne : p ≠ q
  hp : p < m
  hq : q < m

/-- A general comparator network on `m` channels. Its size is its length. -/
abbrev GNetwork (m : Nat) := List (GComparator m)

def GComparator.apply (c : GComparator m) (v : Nat → Nat) : Nat → Nat :=
  fun k => if k = c.p then min (v c.p) (v c.q) else if k = c.q then max (v c.p) (v c.q) else v k

def GNetwork.eval (N : GNetwork m) (v : Nat → Nat) : Nat → Nat :=
  N.foldl (fun w c => c.apply w) v

/-- `N` merges `(a, b)` with the input layout `σ` (input `k` on channel `σ k`) and the output order `ρ` (the `k`-th
smallest output on channel `ρ k`). -/
def GMerges (a b : Nat) (σ ρ : Perm (a + b)) (N : GNetwork (a + b)) : Prop :=
  ∀ v : Nat → Nat, TwoChain a b v → Sorted (a + b) (fun k => N.eval (fun c => v (σ.g c)) (ρ.f k))

/-! ## Standard networks are general networks -/

def Comparator.toG (c : Comparator m) : GComparator m :=
  ⟨c.lo, c.hi, Nat.ne_of_lt c.lt, Nat.lt_trans c.lt c.bound, c.bound⟩

theorem eval_toG (N : Network m) (v : Nat → Nat) : GNetwork.eval (N.map Comparator.toG) v = N.eval v := by
  induction N generalizing v with
  | nil => rfl
  | cons c N ih => exact ih (c.apply v)

theorem gmerges_of_merges {a b : Nat} {N : Network (a + b)} (h : Merges a b N) :
    GMerges a b (Perm.id _) (Perm.id _) (N.map Comparator.toG) := by
  intro v hv i j hij hj
  show GNetwork.eval (N.map Comparator.toG) (fun c => v c) i ≤ GNetwork.eval (N.map Comparator.toG) (fun c => v c) j
  rw [eval_toG]
  exact h v hv i j hij hj

/-! ## Relabeling and untangling -/

/-- Rename the channels by `τ`. -/
def GComparator.relabel (τ : Perm m) (c : GComparator m) : GComparator m :=
  ⟨τ.f c.p, τ.f c.q, fun h => c.ne (τ.inj c.hp c.hq h), τ.hf _ c.hp, τ.hf _ c.hq⟩

theorem relabel_apply (τ : Perm m) (c : GComparator m) {v w : Nat → Nat} (h : ∀ k, k < m → w k = v (τ.g k)) :
    ∀ k, k < m → (c.relabel τ).apply w k = c.apply v (τ.g k) := by
  intro k hk
  unfold GComparator.apply GComparator.relabel
  dsimp only
  rw [h _ (τ.hf _ c.hp), h _ (τ.hf _ c.hq), τ.gf _ c.hp, τ.gf _ c.hq]
  have e1 : k = τ.f c.p ↔ τ.g k = c.p := ⟨fun e => by rw [e, τ.gf _ c.hp], fun e => by rw [← e, τ.fg _ hk]⟩
  have e2 : k = τ.f c.q ↔ τ.g k = c.q := ⟨fun e => by rw [e, τ.gf _ c.hq], fun e => by rw [← e, τ.fg _ hk]⟩
  by_cases h1 : τ.g k = c.p
  · rw [ite_eq_left (e1.mpr h1), ite_eq_left h1]
  · rw [ite_eq_right (fun e => h1 (e1.mp e)), ite_eq_right h1]
    by_cases h2 : τ.g k = c.q
    · rw [ite_eq_left (e2.mpr h2), ite_eq_left h2]
    · rw [ite_eq_right (fun e => h2 (e2.mp e)), ite_eq_right h2, h k hk]

/-- A relabeled network on the relabeled input gives the relabeled output. -/
theorem relabel_eval (τ : Perm m) (N : GNetwork m) {v w : Nat → Nat} (h : ∀ k, k < m → w k = v (τ.g k)) :
    ∀ k, k < m → GNetwork.eval (N.map (GComparator.relabel τ)) w k = N.eval v (τ.g k) := by
  induction N generalizing v w with
  | nil => exact h
  | cons c N ih => exact ih (relabel_apply τ c h)

/-- A reversed comparator is the standard one on the same two channels, followed by swapping them. -/
theorem apply_swap (c : GComparator m) (hqp : c.q < c.p) (v : Nat → Nat) (k : Nat) :
    Comparator.apply (⟨c.q, c.p, hqp, c.hp⟩ : Comparator m) v k = c.apply v (swapF c.p c.q k) := by
  have hne := c.ne
  unfold Comparator.apply GComparator.apply swapF
  dsimp only
  by_cases h1 : k = c.q
  · subst h1
    simp [Ne.symm hne, Nat.min_comm]
  · by_cases h2 : k = c.p
    · subst h2
      simp [hne, Ne.symm hne, Nat.max_comm]
    · simp [h1, h2]

/-- Untangling: a general network is a standard network of the same size, read in a permuted order. -/
theorem untangle (n : Nat) : ∀ N : GNetwork m, N.length = n →
    ∃ S : Network m, ∃ π : Perm m, S.length = n ∧ ∀ v k, k < m → N.eval v k = S.eval v (π.f k) := by
  induction n with
  | zero =>
    intro N hN
    rw [List.length_eq_zero_iff] at hN
    subst hN
    exact ⟨[], Perm.id m, rfl, fun _ _ _ => rfl⟩
  | succ n ih =>
    intro N hN
    cases N with
    | nil => simp at hN
    | cons c N' =>
      have hN' : N'.length = n := by simp at hN; exact hN
      by_cases hpq : c.p < c.q
      · obtain ⟨S, π, hS, hSN⟩ := ih N' hN'
        refine ⟨⟨c.p, c.q, hpq, c.hq⟩ :: S, π, by simp [hS], fun v k hk => ?_⟩
        show GNetwork.eval N' (c.apply v) k = Network.eval S (Comparator.apply ⟨c.p, c.q, hpq, c.hq⟩ v) (π.f k)
        rw [hSN _ k hk]
        rfl
      · have hqp : c.q < c.p := by have := c.ne; omega
        obtain ⟨S, π, hS, hSN⟩ :=
          ih (N'.map (GComparator.relabel (Perm.swap c.p c.q c.hp c.hq))) (by rw [List.length_map]; exact hN')
        refine ⟨⟨c.q, c.p, hqp, c.hp⟩ :: S, π.comp (Perm.swap c.p c.q c.hp c.hq), by simp [hS], fun v k hk => ?_⟩
        have hk' : swapF c.p c.q k < m := (Perm.swap (m := m) c.p c.q c.hp c.hq).hf k hk
        have hrel := relabel_eval (Perm.swap c.p c.q c.hp c.hq) N' (v := c.apply v)
          (w := Comparator.apply ⟨c.q, c.p, hqp, c.hp⟩ v) (fun k' _ => apply_swap c hqp v k') _ hk'
        have e : (Perm.swap c.p c.q c.hp c.hq : Perm m).g (swapF c.p c.q k) = k := swapF_swapF c.p c.q k
        rw [e] at hrel
        show GNetwork.eval N' (c.apply v) k =
          Network.eval S (Comparator.apply ⟨c.q, c.p, hqp, c.hp⟩ v) (π.f (swapF c.p c.q k))
        rw [← hrel, hSN (Comparator.apply ⟨c.q, c.p, hqp, c.hp⟩ v) (swapF c.p c.q k) hk']

/-! ## The reduction -/

theorem apply_of_sorted (c : Comparator m) {v : Nat → Nat} (hv : Sorted m v) : c.apply v = v := by
  funext k
  have h := hv c.lo c.hi (Nat.le_of_lt c.lt) c.bound
  unfold Comparator.apply
  split
  · rename_i hk; rw [hk, Nat.min_eq_left h]
  · split
    · rename_i hk; rw [hk, Nat.max_eq_right h]
    · rfl

/-- A standard network leaves a sorted input unchanged. -/
theorem eval_of_sorted (N : Network m) {v : Nat → Nat} (hv : Sorted m v) : N.eval v = v := by
  induction N with
  | nil => rfl
  | cons c N ih => show Network.eval N (c.apply v) = v; rw [apply_of_sorted c hv]; exact ih

/-- A permutation that is monotone on `0, …, m-1` is the identity there. -/
theorem eq_id_of_mono (r : Perm m) (hs : ∀ i j, i ≤ j → j < m → r.f i ≤ r.f j) : ∀ k, k < m → r.f k = k := by
  have hlow : ∀ k, k < m → k ≤ r.f k := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hs k (k + 1) (by omega) hk
      have h3 : r.f k ≠ r.f (k + 1) := fun e => by have := r.inj (by omega) hk e; omega
      omega
  have hhigh : ∀ j, j < m → r.f (m - 1 - j) ≤ m - 1 - j := by
    intro j
    induction j with
    | zero => intro hm; have := r.hf (m - 1 - 0) (by omega); omega
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hs (m - 1 - (j + 1)) (m - 1 - j) (by omega) (by omega)
      have h3 : r.f (m - 1 - (j + 1)) ≠ r.f (m - 1 - j) := fun e => by
        have := r.inj (by omega) (by omega) e; omega
      omega
  intro k hk
  have h1 := hlow k hk
  have h2 := hhigh (m - 1 - k) (by omega)
  have e : m - 1 - (m - 1 - k) = k := by omega
  rw [e] at h2
  omega

/-- A general merging network gives a standard A-then-B merging network of the same size. -/
theorem std_of_gmerges {a b : Nat} {σ ρ : Perm (a + b)} {N : GNetwork (a + b)} (h : GMerges a b σ ρ N) :
    ∃ S : Network (a + b), Merges a b S ∧ S.length = N.length := by
  obtain ⟨S, π, hS, hSN⟩ := untangle _ (N.map (GComparator.relabel σ.symm)) rfl
  let r := π.comp (σ.symm.comp ρ)
  have key : ∀ v k, k < a + b → N.eval (fun c => v (σ.g c)) (ρ.f k) = S.eval v (r.f k) := by
    intro v k hk
    have hk1 : σ.g (ρ.f k) < a + b := σ.hg _ (ρ.hf k hk)
    have h1 := relabel_eval σ.symm N (v := fun c => v (σ.g c)) (w := v)
      (fun k' hk' => by show v k' = v (σ.g (σ.f k')); rw [σ.gf k' hk']) _ hk1
    have h3 := hSN v _ hk1
    show _ = S.eval v (π.f (σ.g (ρ.f k)))
    rw [← h3, h1]
    show GNetwork.eval N (fun c => v (σ.g c)) (ρ.f k) = GNetwork.eval N (fun c => v (σ.g c)) (σ.f (σ.g (ρ.f k)))
    rw [σ.fg _ (ρ.hf k hk)]
  have hr : ∀ k, k < a + b → r.f k = k := by
    apply eq_id_of_mono r
    intro i j hij hj
    have hs := h (fun k => k) ⟨fun _ _ h1 _ => h1, fun _ _ _ h2 _ => h2⟩ i j hij hj
    have e := eval_of_sorted S (v := fun k => k) (fun _ _ h _ => h)
    have ki := key (fun k => k) i (by omega)
    have kj := key (fun k => k) j hj
    rw [e] at ki kj
    simp only at ki kj hs
    omega
  refine ⟨S, fun v hv i j hij hj => ?_, by rw [hS, List.length_map]⟩
  have hs := h v hv i j hij hj
  have ki := key v i (by omega)
  have kj := key v j hj
  rw [hr i (by omega)] at ki
  rw [hr j hj] at kj
  simp only at hs
  omega

/-- `s` is the least size of a standard A-then-B `(a, b)`-merging network. -/
def MinMerge (a b s : Nat) : Prop :=
  (∀ N : Network (a + b), Merges a b N → s ≤ N.length) ∧ ∃ N : Network (a + b), Merges a b N ∧ N.length = s

/-- `s` is the least size of a general `(a, b)`-merging network (any comparator directions, input layout and output
order). -/
def MinMergeGen (a b s : Nat) : Prop :=
  (∀ σ ρ : Perm (a + b), ∀ N : GNetwork (a + b), GMerges a b σ ρ N → s ≤ N.length) ∧
  ∃ σ ρ : Perm (a + b), ∃ N : GNetwork (a + b), GMerges a b σ ρ N ∧ N.length = s

theorem minMerge_iff_gen {a b s : Nat} : MinMerge a b s ↔ MinMergeGen a b s := by
  constructor
  · intro h
    refine ⟨fun σ ρ N hN => ?_, ?_⟩
    · obtain ⟨S, hS, hl⟩ := std_of_gmerges hN
      rw [← hl]; exact h.1 S hS
    · obtain ⟨N, hN, hl⟩ := h.2
      exact ⟨Perm.id _, Perm.id _, N.map Comparator.toG, gmerges_of_merges hN, by rw [List.length_map, hl]⟩
  · intro h
    refine ⟨fun N hN => ?_, ?_⟩
    · have := h.1 _ _ _ (gmerges_of_merges hN)
      rwa [List.length_map] at this
    · obtain ⟨σ, ρ, N, hN, hl⟩ := h.2
      obtain ⟨S, hS, hl'⟩ := std_of_gmerges hN
      exact ⟨S, hS, by rw [hl', hl]⟩

end LTP
