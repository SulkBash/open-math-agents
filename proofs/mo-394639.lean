import OMAStatements.S_mo_394639
import Mathlib

/-!
For irreducible `f`, `AdjoinRoot f` is a finite field, and the product of all units of a finite
field (more generally, of a finite integral domain) is `-1`. This is
`FiniteField.prod_univ_units_id_eq_neg_one`, the generalized Wilson theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_394639.main := by
  intro p hp f hf
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Irreducible f) := ⟨hf⟩
  have : Module.Finite (ZMod p) (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.ne_zero).finite
  have : Finite (AdjoinRoot f) := Module.finite_of_finite (ZMod p)
  let : Fintype (AdjoinRoot f) := Fintype.ofFinite _
  classical
  unfold OMA.S_mo_394639.polyWilsonProduct
  convert FiniteField.prod_univ_units_id_eq_neg_one (K := AdjoinRoot f)
