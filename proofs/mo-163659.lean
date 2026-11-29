import OMAStatements.S_mo_163659
import Mathlib

/-!
If `det A = 1` then `A⁻¹ = adj A`, and `adj A i j = ± det (A.submatrix j.succAbove i.succAbove)`
(`Matrix.adjugate_fin_succ_eq_det_submatrix`). So the squared Frobenius norm of `A⁻¹` is exactly
`minorSquares A`. Both equivalences are then statements about square roots of the nonnegative
numbers `entrySquares A` and `minorSquares A` (`Real.sqrt_lt'`, `Real.sqrt_le_iff`).
-/

open OMA.S_mo_163659 in
theorem OMA.solution : type_of% @OMA.S_mo_163659.main := by
  intro n A hA x C
  have hinv : A⁻¹ = A.adjugate := by rw [Matrix.inv_def, hA]; simp
  have hM : entrySquares A⁻¹ = minorSquares A := by
    rw [hinv]
    unfold entrySquares minorSquares
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, mul_pow,
      show ((-1 : ℝ) ^ ((j : ℕ) + i)) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow],
      one_mul]
  have hE0 : 0 ≤ entrySquares A := by unfold entrySquares; positivity
  have hfA : frobeniusNorm A = Real.sqrt (entrySquares A) := rfl
  have hfAi : frobeniusNorm A⁻¹ = Real.sqrt (minorSquares A) := by
    rw [frobeniusNorm, hM]
  rw [hfAi, hfA]
  constructor
  · constructor
    · rintro ⟨h1, h2⟩
      have hx : 0 < x := lt_of_le_of_lt (Real.sqrt_nonneg _) h1
      exact ⟨hx, max_lt ((Real.sqrt_lt' hx).mp h1) ((Real.sqrt_lt' hx).mp h2)⟩
    · rintro ⟨hx, hmax⟩
      exact ⟨(Real.sqrt_lt' hx).mpr (lt_of_le_of_lt (le_max_left _ _) hmax),
        (Real.sqrt_lt' hx).mpr (lt_of_le_of_lt (le_max_right _ _) hmax)⟩
  · rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt hE0]
