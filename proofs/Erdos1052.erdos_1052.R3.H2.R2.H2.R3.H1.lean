import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3

/-!
# Step Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H1

`gcd (1 + x) x = gcd 1 x = 1`.
-/

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R3
-- Credit: @SulkBash

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3.H1 :=
  fun _ _ => Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
