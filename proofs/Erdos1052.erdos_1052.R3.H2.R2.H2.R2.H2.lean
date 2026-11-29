import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2

/-!
# Step Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H2

All factors `1 + p ^ e_p` are nonzero, so `v₃` of the product is the sum of the `v₃(1 + p ^ e_p)`.
For `p ≡ 2 (mod 3)` with `e_p` odd, `p ^ e_p ≡ 2 (mod 3)`, so `3 ∣ 1 + p ^ e_p` and that term is at
least `1`; the sum therefore dominates the number of such `p`.
-/

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R2
-- Credit: @SulkBash

namespace Erdos1052ModThree

lemma pow_even_mod3 {p : ℕ} (k : ℕ) (h : p % 3 = 1 ∨ p % 3 = 2) : p ^ (2 * k) % 3 = 1 := by
  rw [pow_mul, Nat.pow_mod, Nat.pow_mod p 2]
  rcases h with h | h <;> rw [h] <;> norm_num

lemma pow_odd_mod3 {p : ℕ} (k : ℕ) (h : p % 3 = 2) : p ^ (2 * k + 1) % 3 = 2 := by
  rw [pow_succ, Nat.mul_mod, pow_even_mod3 k (Or.inr h), h]

lemma pow_mod3_of_one {p : ℕ} (e : ℕ) (h : p % 3 = 1) : p ^ e % 3 = 1 := by
  rw [Nat.pow_mod, h]
  simp

end Erdos1052ModThree

open Erdos1052ModThree in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2.H2 := by
  intro P e
  have hne : ∀ p ∈ P, 1 + p ^ e p ≠ 0 := fun p _ => by positivity
  rw [Nat.factorization_prod hne, Finset.sum_apply', Finset.card_filter]
  refine Finset.sum_le_sum (fun p _ => ?_)
  split_ifs with h
  · obtain ⟨h3, k, hk⟩ := h
    have hm : p ^ e p % 3 = 2 := by
      rw [hk]
      exact pow_odd_mod3 k h3
    have hd : 3 ∣ 1 + p ^ e p := by omega
    exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp hd
  · exact Nat.zero_le _
