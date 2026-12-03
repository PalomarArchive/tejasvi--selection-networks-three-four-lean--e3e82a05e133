module

public import LTP.Select.BitSlice
public import Std.Data.HashSet

@[expose] public section

/-!
# Sets of 0-1 vectors under comparators

A 0-1 vector on the lines `0, …, n - 1` is coded by `x < 2^n` (line `k` carries bit `k`, `bitv x`). A comparator with
the maximum on `b` sends the 1 of line `a` to line `b` if `a` holds a 1 and `b` a 0 (`mv a b`), whichever of `a`, `b`
is smaller (a generalized comparator). A state is a list of such codes kept sorted and without repetitions (`norm`);
`moveL a b` applies `mv a b` to a state, and `rl n σ` renames the lines by `σ`. The lower bound `lbS` on the number of
moves that shrink a state to a single vector: a move empties at most one line, and maps at most two codes to one.
-/

namespace LTP.Select

open LTP

/-- Move the 1 of line `a` to line `b` if `a` holds a 1 and `b` a 0. -/
def mv (a b x : Nat) : Nat := if x.testBit a && !x.testBit b then x ^^^ 2 ^ a ^^^ 2 ^ b else x

/-- The moves of a standard network on a code, first comparator first. -/
def runMoves (N : List (Comparator n)) (x : Nat) : Nat := N.foldl (fun x c => mv c.lo c.hi x) x

/-- The number of 1s on the lines `0, …, n - 1`. -/
def wt (n x : Nat) : Nat := vsum n (bitv x)

/-- Rename the lines: bit `σ k` of `rl n σ x` is bit `k` of `x`, for `k < n`. -/
def rl (n : Nat) (σ : Nat → Nat) (x : Nat) : Nat :=
  (List.range n).foldl (fun acc k => if x.testBit k then acc ||| 2 ^ σ k else acc) 0

/-! ## Sorting without repetitions -/

/-- Merge two increasing lists into one, dropping repetitions (with fuel). -/
def mergeU : Nat → List Nat → List Nat → List Nat
  | 0, l₁, l₂ => l₁ ++ l₂
  | _ + 1, [], l₂ => l₂
  | _ + 1, x :: l₁, [] => x :: l₁
  | f + 1, x :: l₁, y :: l₂ =>
    if x < y then x :: mergeU f l₁ (y :: l₂)
    else if y < x then y :: mergeU f (x :: l₁) l₂
    else x :: mergeU f l₁ l₂

def pairsU : List (List Nat) → List (List Nat)
  | [] => []
  | [l] => [l]
  | l₁ :: l₂ :: ls => mergeU (l₁.length + l₂.length) l₁ l₂ :: pairsU ls

def iterU : Nat → List (List Nat) → List (List Nat)
  | 0, ls => ls
  | r + 1, ls => iterU r (pairsU ls)

/-- Strictly increasing. -/
def Incr : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: l => x < y ∧ Incr (y :: l)

def incrB : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: l => decide (x < y) && incrB (y :: l)

/-- Sort without repetitions: a bottom-up merge sort with 16 rounds; `incrB` checks the result, and the input is
returned sorted by insertion if a list is longer than 2^16 (never used). -/
def insU (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: l => if x < y then x :: y :: l else if y < x then y :: insU x l else y :: l

def isortU : List Nat → List Nat
  | [] => []
  | x :: l => insU x (isortU l)

def norm (l : List Nat) : List Nat :=
  match iterU 16 (l.map fun x => [x]) with
  | [r] => if incrB r then r else isortU l
  | _ => isortU l

/-- Apply `mv a b` to every code of a state. -/
def moveL (a b : Nat) (S : List Nat) : List Nat := norm (S.map (mv a b))

/-- The lines that hold a 1 in some code of the state. -/
def live (S : List Nat) : Nat := S.foldl (· ||| ·) 0

/-- ⌈lg m⌉. -/
def clog2 (m : Nat) : Nat := if m ≤ 1 then 0 else Nat.log2 (m - 1) + 1

/-- A lower bound on the number of moves that shrink the state `S` (each code with `t` ones) to one code. -/
def lbS (n t : Nat) (S : List Nat) : Nat := max (wt n (live S) - t) (clog2 S.length)

/-! ## The canonical relabeling (untrusted: only its being a relabeling matters) -/

/-- A hash of two numbers below 2^31 into a number below 2^31 (all intermediate values fit in 63 bits). -/
def mixN (h x : Nat) : Nat :=
  let z := (h * 1000003 + x * 999983 + 12345) % 2147483648
  let z := ((z ^^^ (z >>> 16)) * 2246822519) % 2147483648
  let z := ((z ^^^ (z >>> 13)) * 3266489917) % 2147483648
  z ^^^ (z >>> 16)

/-- The number of distinct values in a small array. -/
def distinctCount (a : Array Nat) : Nat :=
  let s := a.qsort (· < ·)
  (List.range s.size).foldl (fun c i => if i == 0 || s[i]! != s[i - 1]! then c + 1 else c) 0

/-- Colour refinement on the lines of a state, given by the lines of each code: a line's new colour mixes its colour
with the sum, over the codes that hold it, of a hash of the colours of the other lines of the code (a sum, so no
sorting). -/
def refineA (n : Nat) (B : Array (Array Nat)) (col0 : Array Nat) : Array Nat := Id.run do
  let mut col := col0
  let mut cnt := distinctCount col
  for _ in [0:n + 1] do
    let h1 := col.map fun c => mixN c 1
    let mut acc : Array Nat := Array.replicate n 0
    for bs in B do
      let mut tot := 0
      for l in bs do tot := tot + h1[l]!
      for l in bs do acc := acc.set! l ((acc[l]! + mixN ((tot - h1[l]!) % 2147483648) 2) % 2147483648)
    let col' := (Array.range n).map fun l => mixN col[l]! acc[l]!
    let cnt' := distinctCount col'
    col := col'
    if cnt' == cnt then break
    cnt := cnt'
  return col

/-- The lines of each code `< 2^12` (a table, computed once). -/
def bitsTab : Array (Array Nat) := (Array.range 4096).map fun m => ((List.range 12).filter m.testBit).toArray

def bitsOf (n m : Nat) : Array Nat := if m < 4096 then bitsTab[m]! else ((List.range n).filter m.testBit).toArray

/-- Rename the bits of a code by `σ` (an array). -/
def rlA (n : Nat) (σ : Array Nat) (m : Nat) : Nat := Id.run do
  let mut r := 0
  for l in [0:n] do
    if m.testBit l then r := r ||| (1 <<< σ[l]!)
  return r

/-- Binary search in a sorted array. -/
def bsearchA (a : Array Nat) (x : Nat) : Bool := Id.run do
  let mut lo := 0
  let mut hi := a.size
  while lo < hi do
    let mid := (lo + hi) / 2
    let y := a[mid]!
    if y == x then return true
    if y < x then lo := mid + 1 else hi := mid
  return false

/-- The transposition of `u` and `v` fixes the state (`P` marks its codes). -/
def isTwin (S : Array Nat) (P : ByteArray) (u v : Nat) : Bool :=
  let w := (1 <<< u) ||| (1 <<< v)
  S.all fun m => (m.testBit u == m.testBit v) || P.get! (m ^^^ w) == 1

def lexLtA (a b : Array Nat) : Bool := Id.run do
  for i in [0:min a.size b.size] do
    if a[i]! < b[i]! then return true
    if b[i]! < a[i]! then return false
  return a.size < b.size

/-- Individualization-refinement over the lines, one twin class representative per branch, at most `cap` leaves and
`fuel` levels; keeps the least relabeled state with its permutation. -/
def irA : Nat → (n : Nat) → Array Nat → Array (Array Nat) → ByteArray → Array Nat → Nat →
    Option (Array Nat × Array Nat) → Nat → Option (Array Nat × Array Nat) × Nat
  | 0, _, _, _, _, _, _, best, leaves => (best, leaves)
  | fuel + 1, n, S, B, P, col0, cap, best, leaves =>
  let col := refineA n B col0
  if distinctCount col == n || leaves ≥ cap then
    -- ranks: σ l = number of lines with a smaller colour (ties by line)
    let σ := Id.run do
      let mut σ : Array Nat := Array.replicate n 0
      for l in [0:n] do
        let mut c := 0
        for k in [0:n] do
          if col[k]! < col[l]! || (col[k]! == col[l]! && k < l) then c := c + 1
        σ := σ.set! l c
      return σ
    -- the relabeled state is computed only to compare two leaves
    let relab := fun (π : Array Nat) => (B.map fun bs => bs.foldl (fun r l => r ||| (1 <<< π[l]!)) 0).qsort (· < ·)
    let best' := match best with
      | none => some (#[], σ)
      | some (Rb, τ) =>
        let Rb := if Rb.isEmpty then relab τ else Rb
        let R := relab σ
        if lexLtA R Rb then some (R, σ) else some (Rb, τ)
    (best', leaves + 1)
  else
    let sizeOf := fun (c : Nat) => (List.range n).foldl (fun s k => if col[k]! == c then s + 1 else s) 0
    let cands := (List.range n).filter fun l => sizeOf col[l]! > 1
    let c0 := cands.foldl (fun m l => if col[l]! < m then col[l]! else m) (col[cands.head!]!)
    let cls := (List.range n).filter fun l => col[l]! == c0
    let reps := cls.foldl (fun (rs : List Nat) l => if rs.any (fun r => isTwin S P r l) then rs else rs ++ [l]) []
    reps.foldl (fun (acc : Option (Array Nat × Array Nat) × Nat) l =>
      if acc.2 ≥ cap then acc
      else irA fuel n S B P (col.set! l (mixN col[l]! 7777777)) cap acc.1 acc.2) (best, leaves)

/-- The candidate permutation of the canonical form (untrusted; `S` is sorted). -/
def canonPerm (n : Nat) (S : List Nat) : List Nat :=
  let A := S.toArray
  let B := A.map (bitsOf n)
  let col0 := Array.replicate n 0
  let P := A.foldl (fun (P : ByteArray) m => P.set! m 1) (ByteArray.mk (Array.replicate (2 ^ n) 0))
  match (irA (n + 2) n A B P col0 256 none 0).1 with
  | some (_, σ) => σ.toList
  | none => List.range n

def relabelBy (n : Nat) (σ : List Nat) (S : List Nat) : List Nat := norm (S.map (rl n fun k => σ.getD k k))

def lexLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x < y || (x == y && lexLt xs ys)

/-- `σ` lists a permutation of `0, …, n - 1`. -/
def isPerm (n : Nat) (σ : List Nat) : Bool := σ.length == n && σ.all (· < n) && decide σ.Nodup

/-- The canonical form of a state: a relabeling of it. -/
def canon (n : Nat) (S : List Nat) : List Nat :=
  let σ := canonPerm n S
  relabelBy n (if isPerm n σ then σ else List.range n) S

/-! ## The search that produces the layers (untrusted) -/

/-- All codes of `t` ones on `n` lines. -/
def allMasks (n t : Nat) : List Nat := (List.range (2 ^ n)).filter fun x => wt n x == t

def allPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun a => ((List.range n).filter (· != a)).map fun b => (a, b)

/-- Breadth-first search up to depth `D`: every state once, at the least depth where it is found; a successor is
dropped when its depth plus `lbS` exceeds `D`, or when the move changes nothing. Returns the states by layer. -/
def genLayers (n t D : Nat) : List (List (List Nat)) := Id.run do
  let s0 := canon n (allMasks n t)
  let mut seen : Std.HashSet (List Nat) := ({} : Std.HashSet (List Nat)).insert s0
  let mut layers : List (List (List Nat)) := [[s0]]
  let mut cur : List (List Nat) := [s0]
  for d in [0:D] do
    let mut next : Std.HashSet (List Nat) := {}
    for S in cur do
      for (a, b) in allPairs n do
        let S' := moveL a b S
        if S' != S && lbS n t S' + d + 1 ≤ D then
          let c := canon n S'
          if !seen.contains c then
            next := next.insert c
    let nl := next.toList.mergeSort fun x y => lexLt x y || x == y
    for c in nl do
      seen := seen.insert c
    layers := layers ++ [nl]
    cur := nl
  return layers

end LTP.Select
