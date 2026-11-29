import OMAStatements.S_arxiv_2611_29300
import Mathlib

/-! Summation by parts, by induction on `n`: going from `n` to `n + 1` adds
`B (m+n) (A (m+n) - A (m+n-1))` to both sides. -/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_29300.main := by
  intro R _ A B m n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have e1 : m + ((n + 1 : ℕ) : ℤ) - 1 = m + n := by push_cast; ring
    have e2 : m + ((n + 1 : ℕ) : ℤ) = m + n + 1 := by push_cast; ring
    rw [e1, e2]
    ring
