import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3

/-!
# Step Erdos1052.erdos_1052.R3.H2.R3.H3.R3.H2

Write `X = ∏_A (1 + p ^ -e_p)` and `Y = ∏_C (1 + p ^ -e_p)`; both are at least `1`. From `(1 + 2 ^ -a) X Y = 2` and `2 ^ -a > 0`, `X Y < 2`, hence also `X ≤ X Y < 2` and `Y ≤ X Y < 2`.
-/

-- Step Erdos1052.erdos_1052.R3.H2.R3.H3.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R3.H2.R3.H3.R3
-- Credit: @SulkBash


open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3.H2 := by
  intro n hn ha
  dsimp only
  intro h
  have hge : ∀ (s : Finset ℕ), (1 : ℚ) ≤ ∏ p ∈ s, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have h0 : (0 : ℚ) ≤ ((a : ℚ) ^ n.factorization a)⁻¹ := by positivity
      nlinarith
  have hX := hge (n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1)))
  have hY := hge (n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)))
  have hpos : (0 : ℚ) < ((2 : ℚ) ^ n.factorization 2)⁻¹ := by positivity
  set X := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1)), (1 + ((p : ℚ) ^ n.factorization p)⁻¹)
  set Y := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)), (1 + ((p : ℚ) ^ n.factorization p)⁻¹)
  have hXY : X * Y < 2 := by nlinarith
  refine ⟨hXY, by nlinarith, by nlinarith⟩
