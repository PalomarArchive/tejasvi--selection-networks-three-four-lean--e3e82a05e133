module

public import LTP.Select.Alek2

@[expose] public section

/-!
# The path of the maximum, and a lower bound for every t

For 2^k ≤ t < 2^(k+1) with k ≥ 1 and n ≥ t + 1, every network that selects the t largest of n inputs has at least
(n - t)(k + 1) + (t - 2^k) + k - 1 comparators (`select_lower_general`).

Follow the maximum of an input: a comparator that meets it moves it to its `hi` line (on generalized networks, to `q`),
and `touchesMax G l` counts the comparators that meet the maximum entered on line `l`. As for the minimum in
LTP/Select/Step.lean, deleting these comparators (each of them only routes the other value) and untangling gives a
standard network on n - 1 lines (`prune_max_exists`, `step_max`). The maximum ends on one of the t output lines, and
the lines of the new network that correspond to the other t - 1 output lines are its top t - 1 lines, because a
standard network leaves a sorted input unchanged; so the new network selects the t - 1 largest. The first comparator
meets the maximum entered on its line `lo` (`exists_max_touch`), so U_t(n) ≥ U_(t-1)(n - 1) + 1. Induction on t - 2^k,
from `select_lower_pow2` (and from `select_lower_classes` with J = 0 for k = 1), gives the bound.
-/

namespace LTP.Select

open LTP

/-! ## Deleting the path of the maximum -/

/-- The number of comparators of `G` that meet the maximum entered on line `l` (it moves to `q`). -/
def touchesMax {n : Nat} : List (GComparator n) → Nat → Nat
  | [], _ => 0
  | c :: G, l => if c.p = l ∨ c.q = l then touchesMax G c.q + 1 else touchesMax G l

theorem touchesMax_relabel {n : Nat} (τ : Perm n) : ∀ (G : List (GComparator n)) (l : Nat), l < n →
    touchesMax (G.map (GComparator.relabel τ)) (τ.f l) = touchesMax G l
  | [], _, _ => rfl
  | c :: G, l, hl => by
    simp only [List.map_cons, touchesMax, GComparator.relabel]
    have e1 : τ.f c.p = τ.f l ↔ c.p = l := ⟨fun h => τ.inj c.hp hl h, fun h => by rw [h]⟩
    have e2 : τ.f c.q = τ.f l ↔ c.q = l := ⟨fun h => τ.inj c.hq hl h, fun h => by rw [h]⟩
    by_cases hc : c.p = l ∨ c.q = l
    · have hc' : τ.f c.p = τ.f l ∨ τ.f c.q = τ.f l := by
        rcases hc with h | h
        · exact Or.inl (e1.mpr h)
        · exact Or.inr (e2.mpr h)
      simp only [hc, hc', ↓reduceIte]
      rw [touchesMax_relabel τ G c.q c.hq]
    · have hc' : ¬ (τ.f c.p = τ.f l ∨ τ.f c.q = τ.f l) := by
        rintro (h | h)
        · exact hc (Or.inl (e1.mp h))
        · exact hc (Or.inr (e2.mp h))
      simp only [hc, hc', ↓reduceIte]
      rw [touchesMax_relabel τ G l hl]

/-- Deleting the comparators that meet the maximum entered on `l`. -/
theorem prune_max_exists {n : Nat} (k : Nat) : ∀ (G : List (GComparator n)) (l : Nat), l < n → G.length = k →
    ∃ (G' : List (GComparator n)) (π : Perm n), G'.length + touchesMax G l = G.length ∧
      (∀ c ∈ G', c.p ≠ l ∧ c.q ≠ l) ∧
      ∀ w : Nat → Nat, (∀ x, x < n → x ≠ l → w x < w l) →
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
      by_cases hq : c.q = l
      · -- the maximum is on `q`: `c` changes nothing
        obtain ⟨G', π, h1, h2, h3⟩ := ih rest l hl hlen
        refine ⟨G', π, ?_, h2, fun w hw x hx => ?_⟩
        · simp only [touchesMax, hq, or_true, ↓reduceIte, List.length_cons]; omega
        · have hcw : c.apply w = w := by
            funext y
            have hp : c.p ≠ l := fun e => c.ne (e.trans hq.symm)
            have hlt := hw c.p c.hp hp
            unfold GComparator.apply
            rw [hq]
            split
            · rename_i hy; rw [hy, Nat.min_eq_left (Nat.le_of_lt hlt)]
            · split
              · rename_i hy; rw [hy, Nat.max_eq_right (Nat.le_of_lt hlt)]
              · rfl
          rw [geval_cons, hcw]
          exact h3 w hw x hx
      · by_cases hp : c.p = l
        · -- the maximum is on `p`: `c` swaps its lines; move the swap past the rest
          let τ : Perm n := Perm.swap c.p c.q c.hp c.hq
          obtain ⟨G', π, h1, h2, h3⟩ :=
            ih (rest.map (GComparator.relabel τ)) l hl (by rw [List.length_map]; exact hlen)
          refine ⟨G', τ.comp π, ?_, h2, fun w hw x hx => ?_⟩
          · have hτ : τ.f c.q = l := by
              show swapF c.p c.q c.q = l
              simp [swapF, hp]
            have := touchesMax_relabel τ rest c.q c.hq
            rw [hτ] at this
            rw [this] at h1
            simp only [touchesMax, hp, true_or, ↓reduceIte, List.length_cons]
            rw [List.length_map] at h1
            omega
          · have hcw : ∀ y, y < n → w y = c.apply w (τ.g y) := by
              intro y _
              have hqp := hw c.q c.hq hq
              show w y = c.apply w (swapF c.p c.q y)
              unfold GComparator.apply swapF
              rw [hp]
              by_cases h1 : y = c.q
              · simp [h1, hq, Nat.min_eq_right (Nat.le_of_lt hqp)]
              · by_cases h2 : y = l
                · simp [h2, hq, Nat.max_eq_left (Nat.le_of_lt hqp)]
                · simp [h1, h2]
            have hrel := relabel_eval τ rest hcw (τ.f x) (τ.hf x hx)
            rw [τ.gf x hx] at hrel
            rw [geval_cons, ← hrel, h3 w hw (τ.f x) (τ.hf x hx)]
            rfl
        · -- `c` does not meet the maximum: keep it
          obtain ⟨G', π, h1, h2, h3⟩ := ih rest l hl hlen
          refine ⟨c :: G', π, ?_, ?_, fun w hw x hx => ?_⟩
          · simp only [touchesMax, hp, hq, or_self, ↓reduceIte, List.length_cons]; omega
          · intro c' hc'
            rcases List.mem_cons.mp hc' with e | e
            · subst e; exact ⟨hp, hq⟩
            · exact h2 c' e
          · have hw' : ∀ y, y < n → y ≠ l → c.apply w y < c.apply w l := by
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

/-- In a network that selects the `t ≥ 1` largest of `n ≥ t + 1` inputs, the maximum entered on some line meets a
comparator. -/
theorem exists_max_touch {t n : Nat} {N : Network n} (hN : Selects t n N) (ht : 1 ≤ t) (hn : t + 1 ≤ n) :
    ∃ i, i < n ∧ 1 ≤ touchesMax (N.map Comparator.toG) i := by
  cases N with
  | nil =>
    exfalso
    have hn1 : n - 1 ≠ 0 := by omega
    have := hN (fun x => if x = 0 then 1 else 0) 0 (n - 1) (by omega) (by omega) (by omega)
    simp [hn1] at this
  | cons c N' =>
    refine ⟨c.lo, Nat.lt_trans c.lt c.bound, ?_⟩
    rw [List.map_cons]
    unfold touchesMax
    rw [ite_eq_left (show c.toG.p = c.lo ∨ c.toG.q = c.lo from Or.inl rfl)]
    omega

/-- Deleting the path of the maximum: for `t ≥ 1` and `n ≥ t + 1`, every network that selects the `t` largest of `n`
inputs yields one that selects the `t - 1` largest of `n - 1` inputs, with at least one comparator fewer. -/
theorem step_max (t n : Nat) (ht : 1 ≤ t) (hn : t + 1 ≤ n) (N : Network n) (hN : Selects t n N) :
    ∃ N' : Network (n - 1), Selects (t - 1) (n - 1) N' ∧ N'.length + 1 ≤ N.length := by
  obtain ⟨i, hi, h1⟩ := exists_max_touch hN ht hn
  obtain ⟨G', π, hlen, hU, hsem⟩ := prune_max_exists _ (N.map Comparator.toG) i hi rfl
  rw [List.length_map] at hlen
  obtain ⟨S, ρ, hSlen, hSsem⟩ := untangle (delNet i hi G').length (delNet i hi G') rfl
  have hDlen := delNet_length i hi G' hU
  refine ⟨S, ?_, by omega⟩
  -- the input of `N` made from an input `u` of `S`, with the maximum on line `i`
  let w : (Nat → Nat) → Nat → Nat := fun u x => if x = i then vsum (n - 1) u + 1 else u (dlInv i x)
  have hwmax : ∀ u x, x < n → x ≠ i → w u x < w u i := by
    intro u x hx hxi
    have := le_vsum u (n - 1) (dlInv i x) (dlInv_lt hx hxi hi)
    simp only [w, hxi, ↓reduceIte]
    omega
  have hwdl : ∀ u, (fun j => w u (dl i j)) = u := by
    intro u; funext j; simp [w, dl_ne, dlInv_dl]
  -- the lines of `N` and of `S`
  let θinv : Nat → Nat := fun y => π.f (dl i (ρ.g y))
  have hθinv_lt : ∀ y, y < n - 1 → θinv y < n := fun y hy => π.hf _ (dl_lt (ρ.hg y hy) hi)
  have hθinv_g : ∀ y, y < n - 1 → π.g (θinv y) = dl i (ρ.g y) := fun y hy => π.gf _ (dl_lt (ρ.hg y hy) hi)
  -- the key relation: the outputs of `N` and `S` agree away from the maximum
  have hkey : ∀ u y, y < n - 1 → N.eval (w u) (θinv y) = S.eval u y := by
    intro u y hy
    have e1 := hsem (w u) (hwmax u) (θinv y) (hθinv_lt y hy)
    rw [eval_toG, hθinv_g y hy] at e1
    have e2 := delNet_eval i hi G' hU (w u) (ρ.g y) (ρ.hg y hy)
    rw [hwdl u] at e2
    have e4 := hSsem u (ρ.g y) (ρ.hg y hy)
    rw [ρ.fg y hy] at e4
    rw [e1, ← e2, e4]
  have hmaxv : ∀ u, N.eval (w u) (π.f i) = vsum (n - 1) u + 1 := by
    intro u
    rw [← eval_toG, hsem (w u) (hwmax u) (π.f i) (π.hf i hi), π.gf i hi, geval_untouched G' i hU]
    simp [w]
  -- every line of `N` other than `π.f i` is some `θinv y`
  have hcover : ∀ x, x < n → x ≠ π.f i → ∃ y, y < n - 1 ∧ θinv y = x := by
    intro x hx hxi
    have hgx : π.g x ≠ i := fun e => hxi (by rw [← e, π.fg x hx])
    refine ⟨ρ.f (dlInv i (π.g x)), ρ.hf _ (dlInv_lt (π.hg x hx) hgx hi), ?_⟩
    show π.f (dl i (ρ.g (ρ.f (dlInv i (π.g x))))) = x
    rw [ρ.gf _ (dlInv_lt (π.hg x hx) hgx hi), dl_dlInv hgx, π.fg x hx]
  -- the zero input stays zero
  have hz : S.eval (fun _ => 0) = fun _ => 0 := eval_of_sorted S (fun _ _ _ _ => Nat.le_refl 0)
  -- the maximum ends on one of the top `t` lines
  have hxtop : n - t ≤ π.f i := by
    apply Classical.byContradiction
    intro hlt
    obtain ⟨y, hy, hyx⟩ := hcover (n - 1) (by omega) (by omega)
    have := hN (w (fun _ => 0)) (π.f i) (n - 1) (by omega) (by omega) (by omega)
    have hk := hkey (fun _ => 0) y hy
    rw [hyx] at hk
    have hz' : S.eval (fun _ => 0) y = 0 := congrFun hz y
    rw [hmaxv, hk, hz'] at this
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
    exact this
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
  -- exactly `t - 1` lines of `S` satisfy `P`
  have hcount : vsum (n - 1) (fun y => if P y then 1 else 0) = t - 1 := by
    let u : Nat → Nat := fun y => if P y then 1 else 0
    have hu1 : ∀ k, u k ≤ 1 := fun k => by simp only [u]; split <;> omega
    have hus : S.eval u = u := eval_of_sorted S (fun a b hab hb => by
      simp only [u]
      by_cases hPa : P a
      · simp [hPa, hup a b (by omega) hb hab hPa]
      · simp [hPa])
    have hthr : ∀ x, x < n → thr 1 (N.eval (w u) x) = if n - t ≤ x then 1 else 0 := by
      intro x hx
      by_cases hxi : x = π.f i
      · subst hxi
        rw [hmaxv]
        simp [thr, hxtop]
      · obtain ⟨y, hy, hyx⟩ := hcover x hx hxi
        rw [← hyx, hkey u y hy, hus]
        simp only [thr, u, P]
        by_cases hP : n - t ≤ θinv y <;> simp [hP]
    have h1 : vsum n (fun x => thr 1 (N.eval (w u) x)) = t := by
      rw [vsum_congr n hthr, vsum_top t n (by omega)]
    rw [← eval_comp N (thr_mono 1) (w u), eval_vsum, vsum_del _ hi] at h1
    have h2 : vsum (n - 1) (fun k => thr 1 (w u (dl i k))) = vsum (n - 1) u := by
      apply vsum_congr
      intro k _
      simp only [w, dl_ne, ↓reduceIte, dlInv_dl, thr]
      have := hu1 k
      split <;> omega
    have h3 : thr 1 (w u i) = 1 := by simp [thr, w]
    rw [h2, h3] at h1
    show vsum (n - 1) u = t - 1
    omega
  intro u a b ha hb hbn
  have hb' : b < n - 1 := hbn
  have hPa : ¬ P a := by
    rw [upclosed_count P (n - 1) hup a (by omega), hcount]; omega
  have hPb : P b := by
    rw [upclosed_count P (n - 1) hup b hb', hcount]; omega
  exact hsel u a b (by omega) hb' hPa hPb

/-- For 2^k ≤ t < 2^(k+1) with k ≥ 1 and n ≥ t + 1: U_t(n) ≥ (n - t)(k + 1) + (t - 2^k) + k - 1. -/
theorem select_lower_general (t n k : Nat) (hk : 1 ≤ k) (hkt : 2 ^ k ≤ t) (htk : t < 2 ^ (k + 1)) (hn : t + 1 ≤ n)
    (N : Network n) (hN : Selects t n N) : (n - t) * (k + 1) + (t - 2 ^ k) + (k - 1) ≤ N.length := by
  have key : ∀ d t n (N : Network n), t = 2 ^ k + d → t < 2 ^ (k + 1) → t + 1 ≤ n → Selects t n N →
      (n - t) * (k + 1) + (t - 2 ^ k) + (k - 1) ≤ N.length := by
    intro d
    induction d with
    | zero =>
      intro t n N ht _ hn hN
      have ht' : t = 2 ^ k := by omega
      subst ht'
      by_cases hk2 : 2 ≤ k
      · have := select_lower_pow2 k n hk2 hn N hN
        omega
      · have hk1 : k = 1 := by omega
        subst hk1
        have := select_lower_classes 2 n 2 0 hn (by decide) (by decide) (by decide) N hN
        show (n - 2) * (1 + 1) + (2 - 2) + (1 - 1) ≤ N.length
        omega
    | succ d ih =>
      intro t n N ht htk hn hN
      have hpos := Nat.two_pow_pos k
      obtain ⟨N', hN', hlen⟩ := step_max t n (by omega) hn N hN
      have := ih (t - 1) (n - 1) N' (by omega) (by omega) (by omega) hN'
      rw [show n - 1 - (t - 1) = n - t by omega] at this
      omega
  exact key (t - 2 ^ k) t n N (by omega) htk hn hN

end LTP.Select
