import OMAStatements.S_mo_121390

/-!
# mo-121390: solvability of Boolean-semiring linear systems

If `x` solves the system and `b i` is true, some column `j` with `C i j` has `x j`; this column is
absent from every false row, since otherwise that row would evaluate to true. Conversely, the
canonical candidate `x j := [column j is absent from all false rows]` makes no false row true and,
by the hypothesis, every true row true.
-/

-- Problem: MathOverflow 121390 (linear systems over the Boolean semiring)
-- Credit: @SulkBash

theorem OMA.solution : type_of% @OMA.S_mo_121390.main := by
  intro m n C b
  constructor
  · rintro ⟨x, hx⟩ i hi
    obtain ⟨j, hCj, hxj⟩ := (hx i).mpr hi
    refine ⟨j, hCj, fun k hk => ?_⟩
    by_contra hC
    have : b k = true := (hx k).mp ⟨j, by simpa using hC, hxj⟩
    rw [hk] at this
    exact Bool.false_ne_true this
  · intro h
    refine ⟨fun j => decide (∀ k, b k = false → C k j = false), fun i => ?_⟩
    constructor
    · rintro ⟨j, hCj, hxj⟩
      have hall := of_decide_eq_true hxj
      by_contra hbi
      have : C i j = false := hall i (by simpa using hbi)
      rw [hCj] at this
      simp at this
    · intro hbi
      obtain ⟨j, hCj, hall⟩ := h i hbi
      exact ⟨j, hCj, decide_eq_true hall⟩
