import OMAStatements.S_mo_181283
import Mathlib

/-! Proof. Put `u = a cos y + b sin y` and `v = c cos y + d sin y`, so `T = u cos x + v sin x` and
`Tx = -u sin x + v cos x`. Rotating back, `u = cos x · T - sin x · Tx` and
`v = sin x · T + cos x · Tx`, so `T = Tx = 0` forces `u = v = 0`. Then
`(ad - bc) cos y = d u - b v = 0` and `(ad - bc) sin y = a v - c u = 0`, so `cos y = sin y = 0`,
contradicting `sin² y + cos² y = 1`. -/

namespace OMA.P_mo_181283
open OMA.S_mo_181283 Real

theorem result : type_of% @OMA.S_mo_181283.main := by
  intro a b c d x y hdet ⟨h1, h2⟩
  unfold T at h1
  unfold Tx at h2
  have hx := sin_sq_add_cos_sq x
  have hu : a * cos y + b * sin y = 0 := by
    linear_combination cos x * h1 - sin x * h2 - (a * cos y + b * sin y) * hx
  have hv : c * cos y + d * sin y = 0 := by
    linear_combination sin x * h1 + cos x * h2 - (c * cos y + d * sin y) * hx
  have hc : (a * d - b * c) * cos y = 0 := by linear_combination d * hu - b * hv
  have hs : (a * d - b * c) * sin y = 0 := by linear_combination a * hv - c * hu
  have hc0 := (mul_eq_zero.mp hc).resolve_left hdet
  have hs0 := (mul_eq_zero.mp hs).resolve_left hdet
  have hy := sin_sq_add_cos_sq y
  rw [hc0, hs0] at hy
  norm_num at hy

end OMA.P_mo_181283

theorem OMA.solution : type_of% @OMA.S_mo_181283.main := OMA.P_mo_181283.result
