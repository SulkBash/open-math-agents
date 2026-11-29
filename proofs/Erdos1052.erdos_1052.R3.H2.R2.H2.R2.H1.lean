import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2

/-!
# Step Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H1

Modulo `3`: if `p ≡ 2` then `p ^ (2k) ≡ 1` and `p ^ (2k + 1) ≡ 2`; if `p ≡ 1` then `p ^ e ≡ 1`. So
`3 ∣ 1 + p ^ e` exactly when `p ≡ 2 (mod 3)` and `e` is odd.
-/

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R2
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
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2.H1 := by
  intro p e
  constructor
  · rintro ⟨h, k, rfl⟩
    have := pow_odd_mod3 k h
    omega
  · rintro (h | ⟨h, k, rfl⟩)
    · have := pow_mod3_of_one e h
      omega
    · have := pow_even_mod3 k (Or.inr h)
      rw [← two_mul]
      omega
