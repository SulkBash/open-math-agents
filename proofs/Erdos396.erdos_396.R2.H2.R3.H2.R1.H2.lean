import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1

/-!
# Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H2

Put `q = p ^ j`, `n = q a + r` with `r = n % q < q`. Then `p ^ 2 ≤ q ≤ 2 r ≤ 2 n`, and
`2 n = (2 a + 1) q + (2 r - q)` with `0 ≤ 2 r - q < q`, so `(2 n) / q = 2 a + 1 > 2 (n / q)`.
-/

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R1
-- Credit: @SulkBash

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1.H2 := by
  intro n p j hp hj h
  have hq : 0 < p ^ j := pow_pos hp.pos j
  have hle : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj
  have hmod : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
  have hr : n % p ^ j < p ^ j := Nat.mod_lt n hq
  have hdiv := Nat.div_add_mod n (p ^ j)
  refine ⟨hle.trans (h.trans (Nat.mul_le_mul_left 2 hmod)), ?_⟩
  have key : (2 * n) / p ^ j = 2 * (n / p ^ j) + 1 := by
    apply Nat.div_eq_of_lt_le
    · nlinarith
    · nlinarith
  rw [key]
  omega
