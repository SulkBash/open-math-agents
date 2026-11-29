import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1

/-!
# Step Erdos396.erdos_396.R2.H2.R1.H1

Kummer: `v_p (centralBinom n)` counts the indices `i ≥ 1` with `p ^ i ≤ 2 * (n % p ^ i)` (carries of
`n + n` in base `p`). If the digit `d = (n / p ^ r) % p` satisfies `p ≤ 2 d`, then
`n % p ^ (r+1) = n % p ^ r + p ^ r * d ≥ p ^ r * d`, so `i = r + 1` is such an index.
-/

-- Step Erdos396.erdos_396.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R1
-- Credit: @SulkBash

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1.H1 := by
  intro n p r hp hd
  have hne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hcb : n.centralBinom = (n + n).choose n := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [hp.dvd_iff_one_le_factorization hne, hcb,
    Nat.factorization_choose' hp (by omega : Nat.log p (n + n) < r + 2 + Nat.log p (n + n))]
  apply Finset.card_pos.mpr
  refine ⟨r + 1, ?_⟩
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rw [Nat.mod_pow_succ, pow_succ]
  nlinarith [Nat.mul_le_mul_left (p ^ r) hd, Nat.zero_le (n % p ^ r)]
