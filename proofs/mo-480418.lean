import OMAStatements.S_mo_480418
import Mathlib

/-! Proof. The counts for `n ≤ 5` (`1, 1, 2, 5, 14, 42` on both sides) are checked by kernel
evaluation. For the lattice, `D_n` is closed under pointwise `max` and `min` in `Fin n → Fin n`:
for `max`, if `j ≤ max (f i) (g i)` and (say) `g i` is the larger value then `j ≤ g i`, so
`max (f i) (g i) = g i ≤ g j ≤ max (f j) (g j)`; for `min`, `j ≤ min (f i) (g i)` gives both
`f i ≤ f j` and `g i ≤ g j`. So `D_n` is a sublattice of the distributive lattice `Fin n → Fin n`,
and pulling the structure back along the inclusion (`Function.Injective.distribLattice`) gives a
distributive lattice whose order is the pointwise order. -/

namespace OMA.P_mo_480418
open OMA.S_mo_480418

lemma mem_D {n : ℕ} (f : Fin n → Fin n) :
    f ∈ Dset n ↔ (∀ i, i ≤ f i) ∧ ∀ i j, i ≤ j → j ≤ f i → f i ≤ f j := by
  simp [Dset]

lemma sup_mem {n : ℕ} {f g : Fin n → Fin n} (hf : f ∈ Dset n) (hg : g ∈ Dset n) :
    f ⊔ g ∈ Dset n := by
  obtain ⟨hf1, hf2⟩ := (mem_D f).1 hf
  obtain ⟨hg1, hg2⟩ := (mem_D g).1 hg
  refine (mem_D _).2 ⟨fun i => le_sup_of_le_left (hf1 i), fun i j hij hj => ?_⟩
  simp only [Pi.sup_apply] at hj ⊢
  rcases le_total (f i) (g i) with h | h
  · rw [sup_eq_right.mpr h] at hj ⊢
    exact le_sup_of_le_right (hg2 i j hij hj)
  · rw [sup_eq_left.mpr h] at hj ⊢
    exact le_sup_of_le_left (hf2 i j hij hj)

lemma inf_mem {n : ℕ} {f g : Fin n → Fin n} (hf : f ∈ Dset n) (hg : g ∈ Dset n) :
    f ⊓ g ∈ Dset n := by
  obtain ⟨hf1, hf2⟩ := (mem_D f).1 hf
  obtain ⟨hg1, hg2⟩ := (mem_D g).1 hg
  refine (mem_D _).2 ⟨fun i => le_inf (hf1 i) (hg1 i), fun i j hij hj => ?_⟩
  simp only [Pi.inf_apply] at hj ⊢
  exact inf_le_inf (hf2 i j hij (le_trans hj inf_le_left)) (hg2 i j hij (le_trans hj inf_le_right))

theorem result : type_of% @OMA.S_mo_480418.main := by
  refine ⟨?_, fun n => ?_⟩
  · intro n hn
    interval_cases n <;> decide +kernel
  · letI : Max {f : Fin n → Fin n // f ∈ Dset n} := ⟨fun f g => ⟨f.1 ⊔ g.1, sup_mem f.2 g.2⟩⟩
    letI : Min {f : Fin n → Fin n // f ∈ Dset n} := ⟨fun f g => ⟨f.1 ⊓ g.1, inf_mem f.2 g.2⟩⟩
    exact ⟨Function.Injective.distribLattice Subtype.val Subtype.val_injective Iff.rfl Iff.rfl
      (fun _ _ => rfl) (fun _ _ => rfl), fun f g => Iff.rfl⟩

end OMA.P_mo_480418

theorem OMA.solution : type_of% @OMA.S_mo_480418.main := OMA.P_mo_480418.result
