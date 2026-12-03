module

public import LTP.Select.CertSound

@[expose] public section

/-!
# Checking a certificate

Two checks prove `Closed` for a table of states with depths:
* `checkDepthN`, evaluated as compiled code: for each moved state that is neither unchanged nor pruned, it computes the
  canonical form (`canon`, a relabeling by a validated permutation) and finds it in the table by binary search
  (`lookup`, which only answers with entries of the table);
* `checkKR`, small enough for the kernel: the certificate also gives, for each state and move, the entry of the table
  and the permutation, and the check only relabels and compares.
The large tables are stored as hexadecimal strings, one per depth: each state is the bitset of its codes over
`allMasks n t` (`decodeLayers`).
-/

namespace LTP.Select

open LTP

/-! ## Lookup -/

def lookupAux (tab : Array (List Nat × Nat)) (key : List Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | f + 1, lo, hi =>
    if lo < hi then
      match tab[(lo + hi) / 2]? with
      | some e =>
        if e.1 == key then some e.2
        else if lexLt e.1 key then lookupAux tab key f ((lo + hi) / 2 + 1) hi
        else lookupAux tab key f lo ((lo + hi) / 2)
      | none => none
    else none

/-- Binary search (sound for any table: it only answers with entries). -/
def lookup (tab : Array (List Nat × Nat)) (key : List Nat) : Option Nat := lookupAux tab key 64 0 tab.size

theorem lookupAux_sound (tab : Array (List Nat × Nat)) (key : List Nat) :
    ∀ f lo hi j, lookupAux tab key f lo hi = some j → (key, j) ∈ tab.toList
  | 0, _, _, _, h => by simp [lookupAux] at h
  | f + 1, lo, hi, j, h => by
    simp only [lookupAux] at h
    split at h
    · split at h
      · rename_i e he
        split at h
        · rename_i hk
          simp only [Option.some.injEq] at h
          have hmem : e ∈ tab.toList := by
            rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? he
          have : e = (key, j) := by
            rw [beq_iff_eq] at hk
            cases e; simp_all
          rw [← this]; exact hmem
        · split at h
          · exact lookupAux_sound tab key f _ hi j h
          · exact lookupAux_sound tab key f lo _ j h
      · simp at h
    · simp at h

theorem lookup_sound {tab : Array (List Nat × Nat)} {key : List Nat} {j : Nat} (h : lookup tab key = some j) :
    (key, j) ∈ tab.toList := lookupAux_sound tab key 64 0 tab.size j h

/-! ## The checks -/

theorem mem_allPairs {n a b : Nat} (ha : a < n) (hb : b < n) (hab : a ≠ b) : (a, b) ∈ allPairs n := by
  simp only [allPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq,
    Prod.mk.injEq]
  exact ⟨a, ha, b, ⟨hb, fun h => hab h.symm⟩, rfl, rfl⟩

/-- The codes are `< 2^n` with `t` ones, and there are two different codes. -/
def baseOK (n t : Nat) (e : List Nat × Nat) : Bool :=
  e.1.all (fun y => decide (y < 2 ^ n) && wt n y == t) && e.1.any (· != e.1.headD 0)

def succOKN (n t D : Nat) (tab : Array (List Nat × Nat)) (e : List Nat × Nat) (p : Nat × Nat) : Bool :=
  let S' := moveL p.1 p.2 e.1
  S' == e.1 || decide (D < lbS n t S' + e.2 + 1) ||
    match lookup tab (canon n S') with
    | some j => decide (j ≤ e.2 + 1)
    | none => false

def entryOKN (n t D : Nat) (tab : Array (List Nat × Nat)) (e : List Nat × Nat) : Bool :=
  baseOK n t e && (decide (D ≤ e.2) || (allPairs n).all (succOKN n t D tab e))

/-- The native check of the entries with depth `d`. -/
def checkDepthN (n t D : Nat) (tab : Array (List Nat × Nat)) (d : Nat) : Bool :=
  tab.all fun e => e.2 != d || entryOKN n t D tab e

/-- All depths are at most `D`. -/
def depthsOK (D : Nat) (tab : Array (List Nat × Nat)) : Bool := tab.all fun e => decide (e.2 ≤ D)

theorem baseOK_spec {n t : Nat} {e : List Nat × Nat} (h : baseOK n t e = true) :
    (∀ y ∈ e.1, y < 2 ^ n ∧ wt n y = t) ∧ (∃ y ∈ e.1, y ≠ e.1.headD 0) := by
  simp only [baseOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true,
    bne_iff_ne, ne_eq] at h
  exact ⟨h.1, h.2⟩

theorem canon_eq (n : Nat) (S : List Nat) :
    ∃ τ, isPerm n τ = true ∧ canon n S = relabelBy n τ S := by
  have e : canon n S =
      relabelBy n (if isPerm n (canonPerm n S) = true then canonPerm n S else List.range n) S := rfl
  by_cases h : isPerm n (canonPerm n S) = true
  · exact ⟨_, h, by simp only [e, h, ↓reduceIte]⟩
  · exact ⟨_, isPerm_range n, by simp only [e, h, Bool.false_eq_true, ↓reduceIte]⟩

theorem closed_of_entryOKN {n t D : Nat} {tab : Array (List Nat × Nat)}
    (h : ∀ e ∈ tab.toList, entryOKN n t D tab e = true) : Closed n t D tab.toList := by
  intro e he
  have he' := h e he
  simp only [entryOKN, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at he'
  obtain ⟨hb, hs⟩ := he'
  obtain ⟨h1, h2⟩ := baseOK_spec hb
  refine ⟨h1, h2, fun hj a b ha hb' hab => ?_⟩
  rcases hs with hD | hall
  · omega
  · have hp := List.all_eq_true.mp hall (a, b) (mem_allPairs ha hb' hab)
    simp only [succOKN, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
    rcases hp with (hsame | hprune) | hfound
    · exact Or.inl hsame
    · exact Or.inr (Or.inl hprune)
    · right; right
      split at hfound
      · rename_i j hj'
        obtain ⟨τ, hτ, hc⟩ := canon_eq n (moveL a b e.1)
        refine ⟨(canon n (moveL a b e.1), j), lookup_sound hj', ?_, τ, hτ, by dsimp only; exact hc⟩
        simpa using hfound
      · exact absurd hfound (by simp)

theorem closed_of_depths {n t D : Nat} {tab : Array (List Nat × Nat)}
    (h : ∀ d, d < D + 1 → checkDepthN n t D tab d = true) (hd : depthsOK D tab = true) :
    Closed n t D tab.toList := by
  apply closed_of_entryOKN
  intro e he
  have he' := Array.mem_toList_iff.mp he
  have hle : e.2 ≤ D := by
    have := Array.all_eq_true_iff_forall_mem.mp hd e he'
    simpa using this
  have := Array.all_eq_true_iff_forall_mem.mp (h e.2 (by omega)) e he'
  simpa using this

theorem forall_lt_succ {p : Nat → Prop} {m : Nat} (h : ∀ d, d < m → p d) (hm : p m) :
    ∀ d, d < m + 1 → p d := by
  intro d hd
  rcases Nat.lt_succ_iff_lt_or_eq.mp hd with h' | h'
  · exact h d h'
  · exact h' ▸ hm

theorem forall_lt_zero (p : Nat → Prop) : ∀ d, d < 0 → p d := fun d h => absurd h (Nat.not_lt_zero d)

/-! ## The kernel check with stored edges -/

/-- An edge: `0` when the move leaves the state unchanged or is pruned, and `1 + i + 2^20 · Σ_k τ_k 16^k` for the
entry `i` and the permutation `τ`. -/
def decodeEdge (n c : Nat) : Option (Nat × List Nat) :=
  match c with
  | 0 => none
  | c + 1 => some (c % 2 ^ 20, (List.range n).map fun k => c / 2 ^ 20 / 16 ^ k % 16)

def succOKK (n t D : Nat) (tab : Array (List Nat × Nat)) (e : List Nat × Nat) (p : Nat × Nat)
    (ed : Option (Nat × List Nat)) : Bool :=
  let S' := moveL p.1 p.2 e.1
  match ed with
  | none => S' == e.1 || decide (D < lbS n t S' + e.2 + 1)
  | some (i, τ) =>
    match tab[i]? with
    | some e' => decide (e'.2 ≤ e.2 + 1) && isPerm n τ && e'.1 == relabelBy n τ S'
    | none => false

theorem succOKK_sound {n t D : Nat} {tab : Array (List Nat × Nat)} {e : List Nat × Nat} {a b : Nat}
    {ed : Option (Nat × List Nat)} (h : succOKK n t D tab e (a, b) ed = true) :
    moveL a b e.1 = e.1 ∨ D < lbS n t (moveL a b e.1) + e.2 + 1 ∨
      ∃ e' ∈ tab.toList, e'.2 ≤ e.2 + 1 ∧ ∃ τ, isPerm n τ = true ∧ e'.1 = relabelBy n τ (moveL a b e.1) := by
  simp only [succOKK] at h
  split at h
  · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with hsame | hprune
    · exact Or.inl hsame
    · exact Or.inr (Or.inl hprune)
  · rename_i i' τ
    split at h
    · rename_i e' he'
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨hd, hτ⟩, heq⟩ := h
      right; right
      refine ⟨e', ?_, hd, τ, hτ, heq⟩
      rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? he'
    · exact absurd h (by simp)

/-- The edges of an entry follow the order of `allPairs n`. -/
def entryOKK (n t D : Nat) (tab : Array (List Nat × Nat)) (e : List Nat × Nat) (eds : List Nat) : Bool :=
  baseOK n t e && (decide (D ≤ e.2) ||
    (eds.length == (allPairs n).length &&
      ((allPairs n).zip eds).all fun pe => succOKK n t D tab e pe.1 (decodeEdge n pe.2)))

/-- The kernel check of the entries `lo, …, lo + len - 1`. -/
def checkKR (n t D : Nat) (tab : Array (List Nat × Nat)) (edges : Array (List Nat)) (lo len : Nat) : Bool :=
  (List.range' lo len).all fun i => entryOKK n t D tab tab[i]! edges[i]!

theorem checkKR_iff {n t D : Nat} {tab : Array (List Nat × Nat)} {edges : Array (List Nat)} {lo len : Nat} :
    checkKR n t D tab edges lo len = true ↔
      ∀ i, lo ≤ i → i < lo + len → entryOKK n t D tab tab[i]! edges[i]! = true := by
  simp only [checkKR, List.all_eq_true, List.mem_range'_1]
  constructor
  · intro h i h1 h2; exact h i ⟨h1, h2⟩
  · intro h i hi; exact h i hi.1 hi.2

theorem closed_of_checkKR {n t D : Nat} {tab : Array (List Nat × Nat)} {edges : Array (List Nat)}
    (h : ∀ i, i < tab.size → entryOKK n t D tab tab[i]! edges[i]! = true) : Closed n t D tab.toList := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  rw [Array.length_toList] at hi
  have hok := h i hi
  rw [show tab[i]! = tab.toList[i] by simp [hi]] at hok
  simp only [entryOKK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨hb, hs⟩ := hok
  obtain ⟨h1, h2⟩ := baseOK_spec hb
  refine ⟨h1, h2, fun hj a b ha hb' hab => ?_⟩
  rcases hs with hD | ⟨hlen, hzip⟩
  · omega
  · have hp : (a, b) ∈ allPairs n := mem_allPairs ha hb' hab
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hp
    have hk' : k < edges[i]!.length := by omega
    have hmz : ((allPairs n)[k], edges[i]![k]) ∈ (allPairs n).zip edges[i]! := by
      have := List.getElem_mem (l := (allPairs n).zip edges[i]!) (n := k)
        (by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨hk, hk'⟩)
      simpa using this
    have hs' := hzip _ hmz
    rw [hke] at hs'
    exact succOKK_sound hs'

/-! ## Stored tables -/

def hexVal (c : UInt8) : Nat := if c ≤ 57 then c.toNat - 48 else c.toNat - 87

/-- The codes of one state, from the `w` hex digits of `b` at position `i`: digit `j` holds the bits
`4 (w - 1 - j), …, 4 (w - 1 - j) + 3` of the bitset over `ms`. -/
def decodeState (ms : Array Nat) (b : ByteArray) (i w : Nat) : List Nat :=
  (List.range (4 * w)).filterMap fun k =>
    if (hexVal b[i + (w - 1 - k / 4)]!).testBit (k % 4) then ms[k]? else none

/-- The states of one layer, all at depth `d`. -/
def decodeLayer (ms : Array Nat) (w d : Nat) (s : String) : List (List Nat × Nat) :=
  let b := s.toUTF8
  (List.range (b.size / w)).map fun r => (decodeState ms b (r * w) w, d)

def decodeLayers (ms : Array Nat) (w : Nat) : Nat → List String → List (List Nat × Nat)
  | _, [] => []
  | d, s :: L => decodeLayer ms w d s ++ decodeLayers ms w (d + 1) L

/-- The table sorted by state, for `lookup`. -/
def sortTab (tab : Array (List Nat × Nat)) : Array (List Nat × Nat) :=
  tab.qsort fun x y => lexLt x.1 y.1

/-! ## The lower bound from a checked table -/

theorem allMasks_spec (n t : Nat) : ∀ x ∈ allMasks n t, x < 2 ^ n ∧ wt n x = t := by
  intro x hx
  simp only [allMasks, List.mem_filter, List.mem_range, beq_iff_eq] at hx
  exact hx

/-- The start: entry `i0` has depth 0 and the codes of `t` ones (relabeled by the identity). -/
def startOK (n t : Nat) (tab : Array (List Nat × Nat)) (i0 : Nat) : Bool :=
  !(allMasks n t).isEmpty &&
    match tab[i0]? with
    | some e => e.2 == 0 && e.1 == relabelBy n (List.range n) (allMasks n t)
    | none => false

theorem start_of_startOK {n t : Nat} {tab : Array (List Nat × Nat)} {i0 : Nat} (h : startOK n t tab i0 = true) :
    allMasks n t ≠ [] ∧
      ∃ e ∈ tab.toList, e.2 = 0 ∧ ∃ τ, isPerm n τ = true ∧ e.1 = relabelBy n τ (allMasks n t) := by
  simp only [startOK, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨hne, h⟩ := h
  refine ⟨hne, ?_⟩
  split at h
  · rename_i e he
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨e, by rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? he, h.1, _, isPerm_range n, h.2⟩
  · exact absurd h (by simp)

theorem lower_of_start {n t D : Nat} (htn : t ≤ n) {tab : Array (List Nat × Nat)} {i0 : Nat}
    (hs : startOK n t tab i0 = true) (hC : Closed n t D tab.toList) :
    ∀ N : Network n, Selects t n N → D + 1 ≤ N.length := by
  obtain ⟨hne, h0⟩ := start_of_startOK hs
  exact lower_of_closed n t D tab.toList (allMasks n t) (allMasks_spec n t) hne htn h0 hC

/-- The start, found by `lookup`. -/
def startLookup (n t : Nat) (tab : Array (List Nat × Nat)) : Bool :=
  !(allMasks n t).isEmpty && lookup tab (relabelBy n (List.range n) (allMasks n t)) == some 0

theorem lower_of_startLookup {n t D : Nat} (htn : t ≤ n) {tab : Array (List Nat × Nat)}
    (hs : startLookup n t tab = true) (hC : Closed n t D tab.toList) :
    ∀ N : Network n, Selects t n N → D + 1 ≤ N.length := by
  simp only [startLookup, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq] at hs
  have h0 : (relabelBy n (List.range n) (allMasks n t), 0) ∈ tab.toList := lookup_sound hs.2
  exact lower_of_closed n t D tab.toList (allMasks n t) (allMasks_spec n t) hs.1 htn
    ⟨_, h0, rfl, List.range n, isPerm_range n, by dsimp only⟩ hC

/-- The table from its layers, sorted for `lookup`. -/
def tabOfLayers (n t w : Nat) (L : List String) : Array (List Nat × Nat) :=
  sortTab (decodeLayers (allMasks n t).toArray w 0 L).toArray

end LTP.Select
