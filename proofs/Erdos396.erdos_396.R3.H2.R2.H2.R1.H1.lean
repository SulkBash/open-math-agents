import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1

/-!
# Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H1

The split carry criterion is monotone in `k`. For `k' ≤ k`:
* a prime `p ≤ k' + 1` also has `p ≤ k + 1`, and the sum over `range (k' + 1)` is at most the sum over
  `range (k + 1)`;
* a prime `p > k + 1` is handled by the large-prime clause for `k`, since `i ≤ k' ≤ k`;
* a prime `k' + 1 < p ≤ k + 1` has a single term `padicValNat p (n - i)` (with `i ≤ k`) bounded by the
  whole small-prime sum for `k`.
-/

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1
-- Credit: @SulkBash

open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1.H1 := by
  intro k k' n hk h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun p hp hpk => ?_, fun p hp hpk i hi => ?_⟩
  · calc ∑ i ∈ range (k' + 1), padicValNat p (n - i)
        ≤ ∑ i ∈ range (k + 1), padicValNat p (n - i) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      _ ≤ _ := h1 p hp (by omega)
  · by_cases hpk' : k + 1 < p
    · exact h2 p hp hpk' i (by omega)
    · have hone : padicValNat p (n - i) ≤ ∑ j ∈ range (k + 1), padicValNat p (n - j) :=
        Finset.single_le_sum (f := fun j => padicValNat p (n - j)) (fun j _ => Nat.zero_le _)
          (mem_range.mpr (by omega))
      exact hone.trans (h1 p hp (by omega))
