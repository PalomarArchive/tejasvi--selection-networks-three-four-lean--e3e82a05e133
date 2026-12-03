module

public import LTP.Select.Alek3
public import LTP.Select.MaxStep

@[expose] public section

/-!
# The bound for every t, with one more for k ≥ 5

For 2^k ≤ t < 2^(k+1) with k ≥ 5 and n ≥ t + 1, every network that selects the t largest of n inputs has at least
(n - t)(k + 1) + (t - 2^k) + k comparators (`select_lower_general_ge5`), one more than `select_lower_general`. The proof
is the induction on t - 2^k of LTP/Select/MaxStep.lean, from U_t(n) ≥ U_(t-1)(n - 1) + 1 (`step_max`), with
`select_lower_pow2_ge5` for t = 2^k.
-/

namespace LTP.Select

open LTP

/-- For 2^k ≤ t < 2^(k+1) with k ≥ 5 and n ≥ t + 1: U_t(n) ≥ (n - t)(k + 1) + (t - 2^k) + k. -/
theorem select_lower_general_ge5 (t n k : Nat) (hk : 5 ≤ k) (hkt : 2 ^ k ≤ t) (htk : t < 2 ^ (k + 1)) (hn : t + 1 ≤ n)
    (N : Network n) (hN : Selects t n N) : (n - t) * (k + 1) + (t - 2 ^ k) + k ≤ N.length := by
  have key : ∀ d t n (N : Network n), t = 2 ^ k + d → t < 2 ^ (k + 1) → t + 1 ≤ n → Selects t n N →
      (n - t) * (k + 1) + (t - 2 ^ k) + k ≤ N.length := by
    intro d
    induction d with
    | zero =>
      intro t n N ht _ hn hN
      have ht' : t = 2 ^ k := by omega
      subst ht'
      have := select_lower_pow2_ge5 k n hk hn N hN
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
