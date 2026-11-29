import OMAStatements.S_oeis_a076438
import Mathlib

/-!
Disproof: for the listed `k = 214`, the quadruples `(a, b, x, y) = (7, 3, 4, 7)` and
`(49, 3, 2, 7)` both satisfy `a ^ x = b ^ y + 214`, since `7⁴ = 49² = 2401 = 3⁷ + 214`. So the
solution quadruple is not unique. Uniqueness is over quadruples, so one power written two ways
counts twice.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a076438.main) := by
  intro h
  obtain ⟨t, -, ht⟩ := h 214 (by simp)
  have h1 := ht (7, 3, 4, 7) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have h2 := ht (49, 3, 2, 7) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have := h1.trans h2.symm
  simp at this
