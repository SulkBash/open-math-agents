import OMAStatements.S_mo_348003

/-!
# mo-348003: the boundary values at zero

`(-1 - 0 - √1)/8 = -1/4`, and every term `m(n+1) · 0^{n+1}` of the series vanishes.
-/

-- Problem: MathOverflow 348003
-- Credit: @SulkBash

theorem OMA.solution : type_of% @OMA.S_mo_348003.main := by
  refine ⟨by norm_num, fun m => by simp⟩
