module

public import LTP.Select.Yao

@[expose] public section

/-!
# Networks for the 4 largest of n, 6 ≤ n ≤ 12

For n = 6 the first network found by a breadth-first search over standard networks, for n = 7 Yao's network for
n = 7 with the lines reversed (the dual), for n = 8, …, 12 networks found by the selection search. The network for
`n` has 3n - 10 comparators (LTP/Select/Top4/Upper.lean).
-/

namespace LTP.Select

open LTP

/-- Networks that select the 4 largest of n inputs with 3n - 10 comparators, 6 ≤ n ≤ 12. -/
def sel4Pairs : Nat → List (Nat × Nat)
  | 6 => [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5)]
  | 7 => [(5, 6), (3, 4), (1, 2), (4, 6), (2, 4), (3, 5), (0, 1), (1, 5), (0, 3), (1, 2), (2, 3)]
  | 8 => [(0, 4), (6, 7), (0, 5), (1, 2), (4, 6), (0, 4), (2, 6), (1, 5), (5, 7), (3, 5), (2, 3), (3, 5), (1, 3), (3, 4)]
  | 9 =>
    [(0, 4), (4, 5), (1, 8), (1, 5), (6, 7), (0, 3), (4, 7), (0, 4), (5, 7), (2, 8), (5, 8), (1, 6), (5, 6), (3, 6),
    (2, 4), (3, 5), (4, 5)]
  | 10 =>
    [(2, 7), (6, 7), (4, 8), (0, 2), (7, 8), (4, 9), (0, 4), (2, 5), (7, 9), (6, 9), (1, 3), (3, 8), (5, 9), (3, 5),
    (1, 4), (2, 7), (3, 6), (5, 7), (5, 6), (4, 6)]
  | 11 =>
    [(0, 1), (0, 2), (1, 2), (2, 3), (4, 5), (1, 2), (0, 4), (2, 5), (3, 6), (3, 7), (3, 4), (7, 8), (4, 9), (5, 8),
    (4, 7), (2, 7), (5, 7), (6, 7), (1, 5), (5, 6), (6, 9), (5, 6), (6, 10)]
  | 12 =>
    [(0, 1), (2, 3), (0, 3), (1, 2), (2, 3), (4, 5), (0, 4), (2, 6), (5, 7), (4, 5), (8, 9), (1, 8), (2, 4), (10, 11),
    (3, 11), (4, 10), (3, 10), (3, 8), (9, 10), (6, 10), (6, 8), (7, 8), (5, 6), (7, 9), (6, 11), (6, 9)]
  | _ => []

def sel4 (n : Nat) : Network n := mkNet n (sel4Pairs n)

end LTP.Select
