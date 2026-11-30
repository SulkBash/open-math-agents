import OMAStatements.S_mo_260356
import Mathlib

/-! Proof. `Φ (f, g)` is the product isomorphism `(x, y) ↦ (f x, g y)`
(`Equiv.prodCongr`); it preserves tensor adjacency because `f` and `g` preserve adjacency. It is
compatible with composition by construction, and if `V` and `W` are nonempty then `f` and `g` can
be read off from `Φ (f, g)` by fixing the other coordinate. -/

namespace OMA.P_mo_260356
open OMA.S_mo_260356

def prodIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (a : (G ≃g G) × (H ≃g H)) :
    tensorGraph G H ≃g tensorGraph G H where
  toEquiv := Equiv.prodCongr a.1.toEquiv a.2.toEquiv
  map_rel_iff' := fun {x y} => by
    show G.Adj (a.1 x.1) (a.1 y.1) ∧ H.Adj (a.2 x.2) (a.2 y.2) ↔ G.Adj x.1 y.1 ∧ H.Adj x.2 y.2
    rw [a.1.map_adj_iff, a.2.map_adj_iff]

theorem result : type_of% @OMA.S_mo_260356.main := by
  intro V W G H
  refine ⟨prodIso, fun a x y => rfl, fun a b => ?_, fun hV hW => ?_⟩
  · ext ⟨x, y⟩ <;> rfl
  · intro a b hab
    obtain ⟨x⟩ := hV
    obtain ⟨y⟩ := hW
    have h1 : a.1 = b.1 := by
      ext x'
      exact congrArg (fun φ : tensorGraph G H ≃g tensorGraph G H => (φ (x', y)).1) hab
    have h2 : a.2 = b.2 := by
      ext y'
      exact congrArg (fun φ : tensorGraph G H ≃g tensorGraph G H => (φ (x, y')).2) hab
    exact Prod.ext h1 h2

end OMA.P_mo_260356

theorem OMA.solution : type_of% @OMA.S_mo_260356.main := OMA.P_mo_260356.result
