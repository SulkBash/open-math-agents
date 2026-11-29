import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1

/-!
# Step Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H2

For an odd prime `p`, `p ^ 2 ≡ 1 (mod 4)`, so `p ^ e ≡ 1 (mod 4)` when `e` is even; and `p ≡ 1 (mod 4)`
gives the same for every `e`. Then `1 + p ^ e ≡ 2 (mod 4)` has `2`-adic valuation exactly `1`.
-/

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R1
-- Credit: @SulkBash

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1.H2 := by
  intro p e hp hp2 he
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have h4 : p ^ e % 4 = 1 := by
    rcases he with ⟨k, hk⟩ | h1
    · have hsq : p ^ 2 % 4 = 1 := by
        rw [Nat.pow_mod]
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h | h <;> simp [h]
      rw [hk, ← two_mul, pow_mul, Nat.pow_mod, hsq]
      simp
    · rw [Nat.pow_mod, h1]
      simp
  have hx : 1 + p ^ e = 2 * ((1 + p ^ e) / 2) := by omega
  have hy : ¬ 2 ∣ (1 + p ^ e) / 2 := by omega
  have hy0 : (1 + p ^ e) / 2 ≠ 0 := by omega
  rw [hx, Nat.factorization_mul (by norm_num) hy0, Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hy]
