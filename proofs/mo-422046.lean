import OMAStatements.S_mo_422046
import Mathlib

/-!
The statement is false. If `Φ` and `A` are smooth and vanish outside a compact set, every
partial derivative of `Φ` and of the components of `A` has integral `0` over `ℝ³` (integration
by parts against the constant `1`). So `∫ (∇Φ + ∇ × A) = 0`. A field `F = (b, 0, 0)`, where `b` is
a smooth bump supported in the unit ball, has `∫ F₀ = ∫ b > 0`. It therefore has no such
decomposition, although it vanishes outside the compact set `V = closedBall 0 1`.
-/

open MeasureTheory OMA.S_mo_422046
open scoped ContDiff

namespace OMA.P422046

/-- For a differentiable `g`, the coordinate partial derivative is the Fréchet derivative applied
to the coordinate vector. -/
lemma partialDeriv_eq (i : Fin 3) (g : (Fin 3 → ℝ) → ℝ) (hg : Differentiable ℝ g)
    (x : Fin 3 → ℝ) : partialDeriv i g x = fderiv ℝ g x (Pi.single i 1) := by
  unfold partialDeriv
  have h := (hg (Function.update x i (x i))).hasFDerivAt.comp_hasDerivAt (x i)
    (hasDerivAt_update x i (x i))
  rw [Function.update_eq_self] at h
  exact h.deriv

lemma integrable_partialDeriv (i : Fin 3) (g : (Fin 3 → ℝ) → ℝ) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) : Integrable (fun x => partialDeriv i g x) := by
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  simp_rw [partialDeriv_eq i g hd]
  exact ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hc.fderiv_apply ℝ _)

/-- A coordinate partial derivative of a smooth compactly supported function integrates to `0`. -/
lemma integral_partialDeriv (i : Fin 3) (g : (Fin 3 → ℝ) → ℝ) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) : ∫ x, partialDeriv i g x = 0 := by
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Fin 3 → ℝ => (1 : ℝ)) (g := g) (v := Pi.single i 1) ?_ ?_ ?_ ?_ ?_
  · simp_rw [partialDeriv_eq i g hd]
    simpa using h
  · simp
  · simp only [one_mul]
    exact ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)
  · simp only [one_mul]
    exact hg.continuous.integrable_of_hasCompactSupport hc
  · intro x _
    exact differentiableAt_const _
  · intro x _
    exact hd x

end OMA.P422046

open OMA.P422046 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422046.main) := by
  intro h
  let b : ContDiffBump (0 : Fin 3 → ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let V : Set (Fin 3 → ℝ) := Metric.closedBall 0 1
  have hV : IsCompact V := isCompact_closedBall 0 1
  let F : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x i => if i = 0 then b x else 0
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_pi]
    intro i
    by_cases hi : i = 0
    · simp only [F, hi, if_true]
      exact b.contDiff
    · simp only [F, hi, if_false]
      exact contDiff_const
  have hFV : ∀ x, x ∉ V → F x = 0 := by
    intro x hx
    have hb : b x = 0 := by
      rw [← Function.notMem_support, b.support_eq]
      intro hx'
      exact hx (Metric.ball_subset_closedBall hx')
    funext i
    simp [F, hb]
  obtain ⟨Φ, A, hΦ, hA, hΦV, hAV, hdec⟩ := h V hV F hF hFV
  have hcΦ : HasCompactSupport Φ := HasCompactSupport.intro hV hΦV
  have hAj : ∀ j, ContDiff ℝ ∞ (fun y => A y j) := fun j => (contDiff_pi.mp hA) j
  have hcA : ∀ j, HasCompactSupport (fun y => A y j) := fun j =>
    HasCompactSupport.intro hV (fun x hx => by simp [hAV x hx])
  have key : ∀ x, b x = partialDeriv 0 Φ x +
      (partialDeriv 1 (fun y => A y 2) x - partialDeriv 2 (fun y => A y 1) x) := by
    intro x
    have := congrFun (hdec x) 0
    simp only [F, if_pos rfl, Pi.add_apply] at this
    exact this
  have hint : ∫ x, b x = 0 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall key), integral_add, integral_sub,
      integral_partialDeriv 0 Φ hΦ hcΦ, integral_partialDeriv 1 _ (hAj 2) (hcA 2),
      integral_partialDeriv 2 _ (hAj 1) (hcA 1)]
    · simp
    · exact integrable_partialDeriv 1 _ (hAj 2) (hcA 2)
    · exact integrable_partialDeriv 2 _ (hAj 1) (hcA 1)
    · exact integrable_partialDeriv 0 Φ hΦ hcΦ
    · exact (integrable_partialDeriv 1 _ (hAj 2) (hcA 2)).sub
        (integrable_partialDeriv 2 _ (hAj 1) (hcA 1))
  exact (b.integral_pos (μ := volume)).ne' hint
