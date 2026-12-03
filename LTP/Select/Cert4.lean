module

public import LTP.Select.CertCheck

@[expose] public section

/-!
# The certificate for `t = 3`, `n = 4`, `D = 2`

1 state; by depth [1, 0, 0]. Produced by an untrusted search; checked by the kernel.
-/

namespace LTP.Select

/-- The table: the states with their depths. Only the kernel evaluates it. -/
noncomputable def tab4 : Array (List Nat × Nat) := #[
  ([7, 11, 13, 14], 0)]

/-- The edges of each entry, coded as in `decodeEdge`. -/
noncomputable def edges4 : Array (List Nat) := #[
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem chk4_0 : checkKR 4 3 2 tab4 edges4 0 1 = true := by decide +kernel

theorem size4 : tab4.size = 1 := by decide +kernel

theorem closed4 : Closed 4 3 2 tab4.toList := by
  apply closed_of_checkKR
  intro i hi
  rw [size4] at hi
  exact checkKR_iff.mp chk4_0 i (by omega) (by omega)

theorem start4 : startOK 4 3 tab4 0 = true := by decide +kernel

end LTP.Select
