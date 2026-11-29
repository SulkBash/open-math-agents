import OMAStatements.S_oeis_a121177
import Mathlib

/-!
For `r = 2n` with `n = k + 1 ≥ 1`: `(-1)^r = 1` and `r / 2 = n`, so
`m r = (1/2)·(3 - 2)·5^(n-1) - 1/2 = (5^(n-1) - 1)/2 = (5^n - 5)/10`.
-/

open OMA.S_oeis_a121177 in
theorem OMA.solution : type_of% @OMA.S_oeis_a121177.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [a, m]
  rw [show 2 * (k + 1) / 2 = k + 1 by omega,
    show ((-1 : ℚ)) ^ (2 * (k + 1)) = 1 by rw [pow_mul]; norm_num,
    show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by push_cast; ring, zpow_natCast, pow_succ]
  ring
