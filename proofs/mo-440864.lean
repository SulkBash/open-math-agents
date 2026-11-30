import OMAStatements.S_mo_440864
import Mathlib

/-!
The statement is false as formalized. The hypothesis `δ ≤ √(1 - a₁) / 2` puts no upper bound on
`δ`, because `a₁ < 1` may be very negative. With `a₁ = -3`, the value `δ = 1` is allowed. Then
`u x = exp (x 0)` on `ℝ¹` is a counterexample:
* `u` is smooth and `u x ≤ exp |x 0| = 1 * exp (1 * ∑ |x i|)`;
* `-Δu + u = -exp (x 0) + exp (x 0) = 0 ≤ 0`;
* yet `u 0 = 1 > 0`.
-/

namespace OMA.P440864

lemma deriv_exp_add (c : ℝ) : deriv (fun t : ℝ => Real.exp (c + t)) = fun t => Real.exp (c + t) := by
  funext t
  exact (((hasDerivAt_id t).const_add c).exp).deriv.trans (by simp)

end OMA.P440864

open OMA.P440864 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_440864.main) := by
  intro h
  have hu := h 1 one_pos (-3) 1 1 (by norm_num) zero_le_one ?_ one_pos
    (fun x => Real.exp (x 0)) ?_ ?_ ?_ 0
  · simp at hu
    linarith [Real.exp_pos 0]
  · rw [show (1 : ℝ) - -3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · exact Real.contDiff_exp.comp (contDiff_apply ℝ ℝ 0)
  · intro x
    rw [Fin.sum_univ_one, one_mul, one_mul]
    exact Real.exp_le_exp.mpr (le_abs_self _)
  · intro x
    unfold OMA.S_mo_440864.laplacian
    rw [Fin.sum_univ_one]
    simp only [Pi.add_apply, Pi.single_eq_same]
    rw [deriv_exp_add, deriv_exp_add]
    simp
