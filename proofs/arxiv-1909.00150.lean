import OMAStatements.S_arxiv_1909_00150
import Mathlib

-- Disproof of arxiv-1909.00150 (Kwasny-Przybylo: chi'_incl(G) <= ceil((1 + 1/(delta - 1)) Delta) for
-- connected G with delta >= 2, G not C_5).
-- Credit: @SulkBash
--
-- Counterexample: theta(2,2,3), i.e. K_{2,3} with one edge subdivided (known: Chen-Li, Axioms 2022).
-- Here delta = 2 and Delta = 3, so the bound is 6. With hubs 0, 3 and paths 0-4-3, 0-5-3, 0-1-2-3,
-- the inclusion constraints at the degree-2 vertices force the colour sets at 0 and 3 to be
-- disjoint (6 colours), and the middle edge 12 must avoid all of them: 7 colours are needed. The
-- finite core is checked by the kernel in `key`.

namespace OMA.Disproof_arxiv_1909_00150

open OMA.S_arxiv_1909_00150
/-- The edges of `θ(2,2,3)`: `K_{2,3}` (parts `{0,3}`, `{1,4,5}`) with the edge `13` subdivided
by the vertex `2`. -/
def E : List (Fin 6 × Fin 6) := [(0, 1), (0, 4), (0, 5), (1, 2), (2, 3), (3, 4), (3, 5)]

/-- The graph `θ(2,2,3)`. -/
def T : SimpleGraph (Fin 6) := SimpleGraph.fromRel fun a b => (a, b) ∈ E

instance : DecidableRel T.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)))

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Finite core: the seven edge colours `x0 = c(01)`, `x1 = c(04)`, `x2 = c(05)`, `y0 = c(23)`,
`y1 = c(34)`, `y2 = c(35)`, `m = c(12)` cannot satisfy the properness and inclusion constraints
with only six colours. -/
theorem key : ∀ x0 x1 : Fin 6, x0 ≠ x1 → ∀ x2 : Fin 6, x0 ≠ x2 → x1 ≠ x2 →
    ∀ y1 : Fin 6, x1 ≠ y1 → ¬ ({x1, y1} : Finset (Fin 6)) ⊆ {x0, x1, x2} →
    ∀ y2 : Fin 6, x2 ≠ y2 → y1 ≠ y2 → ¬ ({x2, y2} : Finset (Fin 6)) ⊆ {x0, x1, x2} →
    ∀ y0 : Fin 6, y0 ≠ y1 → y0 ≠ y2 →
      ¬ ({x1, y1} : Finset (Fin 6)) ⊆ {y0, y1, y2} → ¬ ({x2, y2} : Finset (Fin 6)) ⊆ {y0, y1, y2} →
    ∀ m : Fin 6, x0 ≠ m → m ≠ y0 → ¬ ({x0, m} : Finset (Fin 6)) ⊆ {x0, x1, x2} →
      ¬ ({m, y0} : Finset (Fin 6)) ⊆ {y0, y1, y2} → ¬ ({x0, m} : Finset (Fin 6)) ⊆ {m, y0} →
      False := by
  decide +kernel

end OMA.Disproof_arxiv_1909_00150

open OMA.Disproof_arxiv_1909_00150 OMA.S_arxiv_1909_00150 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00150.main) := by
  intro h
  have hmin : T.minDegree = 2 :=
    le_antisymm ((T.minDegree_le_degree 1).trans (by decide))
      (T.le_minDegree_of_forall_le_degree 2 (by decide))
  have hmax : T.maxDegree = 3 :=
    le_antisymm (T.maxDegree_le_of_forall_degree_le 3 (by decide))
      ((show 3 ≤ T.degree 0 by decide).trans (T.degree_le_maxDegree 0))
  have hconn : T.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨0, fun w => ?_⟩
    have a01 : T.Adj 0 1 := by decide
    have a04 : T.Adj 0 4 := by decide
    have a05 : T.Adj 0 5 := by decide
    have a12 : T.Adj 1 2 := by decide
    have a43 : T.Adj 4 3 := by decide
    fin_cases w
    · exact SimpleGraph.Reachable.refl _
    · exact a01.reachable
    · exact a01.reachable.trans a12.reachable
    · exact a04.reachable.trans a43.reachable
    · exact a04.reachable
    · exact a05.reachable
  have hC5 : IsEmpty (T ≃g SimpleGraph.cycleGraph 5) :=
    ⟨fun e => by simpa using Fintype.card_congr e.toEquiv⟩
  have hB : ⌈((1 : ℚ) + 1 / ((T.minDegree : ℚ) - 1)) * (T.maxDegree : ℚ)⌉₊ = 6 := by
    rw [hmin, hmax]; norm_num
  have hex := h (Fin 6) T hconn hmin.ge hC5
  rw [hB] at hex
  obtain ⟨c, hprop, hinc⟩ := hex
  have N0 : T.neighborFinset 0 = {1, 4, 5} := by decide
  have N1 : T.neighborFinset 1 = {0, 2} := by decide
  have N2 : T.neighborFinset 2 = {1, 3} := by decide
  have N3 : T.neighborFinset 3 = {2, 4, 5} := by decide
  have N4 : T.neighborFinset 4 = {0, 3} := by decide
  have N5 : T.neighborFinset 5 = {0, 3} := by decide
  have s40 : (s(4, 0) : Sym2 (Fin 6)) = s(0, 4) := Sym2.eq_swap
  have s43 : (s(4, 3) : Sym2 (Fin 6)) = s(3, 4) := Sym2.eq_swap
  have s50 : (s(5, 0) : Sym2 (Fin 6)) = s(0, 5) := Sym2.eq_swap
  have s53 : (s(5, 3) : Sym2 (Fin 6)) = s(3, 5) := Sym2.eq_swap
  have s32 : (s(3, 2) : Sym2 (Fin 6)) = s(2, 3) := Sym2.eq_swap
  have s10 : (s(1, 0) : Sym2 (Fin 6)) = s(0, 1) := Sym2.eq_swap
  have s21 : (s(2, 1) : Sym2 (Fin 6)) = s(1, 2) := Sym2.eq_swap
  have p01_04 := hprop 0 1 4 (by decide) (by decide) (by decide)
  have p01_05 := hprop 0 1 5 (by decide) (by decide) (by decide)
  have p04_05 := hprop 0 4 5 (by decide) (by decide) (by decide)
  have p40_43 := hprop 4 0 3 (by decide) (by decide) (by decide)
  have p50_53 := hprop 5 0 3 (by decide) (by decide) (by decide)
  have p32_34 := hprop 3 2 4 (by decide) (by decide) (by decide)
  have p32_35 := hprop 3 2 5 (by decide) (by decide) (by decide)
  have p34_35 := hprop 3 4 5 (by decide) (by decide) (by decide)
  have p10_12 := hprop 1 0 2 (by decide) (by decide) (by decide)
  have p21_23 := hprop 2 1 3 (by decide) (by decide) (by decide)
  have i40 := hinc 4 0 (by decide)
  have i50 := hinc 5 0 (by decide)
  have i43 := hinc 4 3 (by decide)
  have i53 := hinc 5 3 (by decide)
  have i10 := hinc 1 0 (by decide)
  have i23 := hinc 2 3 (by decide)
  have i12 := hinc 1 2 (by decide)
  simp only [s40, s43, s50, s53, s32, s10, s21] at p40_43 p50_53 p32_34 p32_35 p10_12 p21_23
  simp only [incidentColours, N0, N1, N2, N3, N4, N5, Finset.image_insert, Finset.image_singleton,
    s40, s43, s50, s53, s32, s10, s21] at i40 i50 i43 i53 i10 i23 i12
  exact key _ _ p01_04 _ p01_05 p04_05 _ p40_43 i40 _ p50_53 p34_35 i50 _ p32_34 p32_35 i43 i53
    _ p10_12 p21_23 i10 i23 i12
