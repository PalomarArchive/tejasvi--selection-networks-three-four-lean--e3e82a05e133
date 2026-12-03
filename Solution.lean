module

public import LTP.Select.Step
public import LTP.Select.Alek
public import LTP.Select.Alek2
public import LTP.Select.Alek5
public import LTP.Select.MaxStep
public import LTP.Select.U3Kernel
public import LTP.Select.Top4.U4Kernel

/-!
# Exact sizes of networks that select the three or four largest of n elements: the proofs

The theorems that `Challenge.lean` states are proved under the same names, in the namespace `LTP.Select`, in
`LTP/Select/Step.lean` (`step`, `lower_step`), `LTP/Select/U3Kernel.lean` (`U3_le10`, `U3_upper_exists`),
`LTP/Select/Top4/U4Kernel.lean` (`U4_le7`, `U4_upper_exists`), `LTP/Select/Alek.lean` (`select_lower_alek_succ`,
`U4_lower_3n_sub_11`), `LTP/Select/Alek2.lean` (`select_lower_classes`, `select_lower_pow2`, `U8_lower_4n_sub_30`),
`LTP/Select/Alek5.lean` (`select_lower_pow2_band`, `select_lower_general_band`, `U64_lower_7n_sub_441`) and
`LTP/Select/MaxStep.lean` (`select_lower_general`); this module imports them. `comparator.json` lists them.
-/
