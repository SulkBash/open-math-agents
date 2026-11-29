import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1

/-!
# Step Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R1.H1

On the diagonal `v.1 = v.2 = w`, a witness `z ≠ w` on both `line[u.1, w]` and `line[u.2, w]` makes both
lines equal to `line[w, z]` (two distinct points of a line span it), contradicting
`line[u.1, v.1] ≠ line[u.2, v.2]`. So the filtered set is empty.
-/

-- Step Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R1
-- Credit: @SulkBash

open scoped Classical in
open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1.H1 := by
  intro S v hv
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro u - ⟨z, -, -, -, -, hzv1, -, hzv2, hne, hz1, hz2⟩
  apply hne
  have e1 : line[ℝ, v.1, z] = line[ℝ, u.1, v.1] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ u.1 v.1) hz1 (Ne.symm hzv1)
  have e2 : line[ℝ, v.2, z] = line[ℝ, u.2, v.2] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ u.2 v.2) hz2 (Ne.symm hzv2)
  rw [← e1, ← e2, hv]
