import OMAStatements.S_arxiv_2312_16235

/-! A counterexample to `main` as stated: the spider with legs of lengths `1, 1, 3`
(centre `1`, legs `1-2`, `1-3`, `1-0-4-5`), rooted at the end `5` of its long leg, is a rooted
symmetric tree (levels `5 | 4 | 0 | 1 | 2, 3` with degrees `1 | 2 | 2 | 3 | 1, 1`), but in no
graceful labelling does the vertex `0` get the label `0`. -/

namespace OMA.P_arxiv_2312_16235

open OMA.S_arxiv_2312_16235 SimpleGraph

/-- the edges of the spider -/
def E : List (Fin 6 × Fin 6) := [(0, 4), (1, 0), (1, 2), (1, 3), (4, 5)]

def Gs : SimpleGraph (Fin 6) where
  Adj u v := (u, v) ∈ E ∨ (v, u) ∈ E
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp [E] at h⟩

instance : DecidableRel Gs.Adj := fun u v =>
  inferInstanceAs (Decidable ((u, v) ∈ E ∨ (v, u) ∈ E))

/-- the level of each vertex, seen from the root `5` -/
def lvl : Fin 6 → ℕ := ![2, 3, 4, 4, 1, 0]

lemma lvl_adj : ∀ u v : Fin 6, Gs.Adj u v → lvl v ≤ lvl u + 1 := by decide

lemma lvl_walk {u v : Fin 6} (p : Gs.Walk u v) : lvl v ≤ lvl u + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rename_i a b c
    have := lvl_adj a b h
    simp only [Walk.length_cons]
    omega

lemma reach5 : ∀ v : Fin 6, Gs.Reachable 5 v := by
  have a54 : Gs.Adj 5 4 := by decide
  have a40 : Gs.Adj 4 0 := by decide
  have a01 : Gs.Adj 0 1 := by decide
  have a12 : Gs.Adj 1 2 := by decide
  have a13 : Gs.Adj 1 3 := by decide
  intro v
  fin_cases v
  · exact a54.reachable.trans a40.reachable
  · exact (a54.reachable.trans a40.reachable).trans a01.reachable
  · exact ((a54.reachable.trans a40.reachable).trans a01.reachable).trans a12.reachable
  · exact ((a54.reachable.trans a40.reachable).trans a01.reachable).trans a13.reachable
  · exact a54.reachable
  · exact Reachable.refl _

lemma connected : Gs.Connected := (connected_iff_exists_forall_reachable Gs).2 ⟨5, reach5⟩

lemma card_edges : Nat.card Gs.edgeSet = 5 := by
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  decide

lemma isTree : Gs.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨connected, ?_⟩
  rw [card_edges, Nat.card_eq_fintype_card, Fintype.card_fin]

lemma dist_eq (v : Fin 6) : Gs.dist 5 v = lvl v := by
  apply le_antisymm
  · fin_cases v
    · exact dist_le ((Walk.nil.cons (show Gs.Adj 4 0 by decide)).cons (show Gs.Adj 5 4 by decide))
    · exact dist_le (((Walk.nil.cons (show Gs.Adj 0 1 by decide)).cons (show Gs.Adj 4 0 by decide)).cons
        (show Gs.Adj 5 4 by decide))
    · exact dist_le ((((Walk.nil.cons (show Gs.Adj 1 2 by decide)).cons (show Gs.Adj 0 1 by decide)).cons
        (show Gs.Adj 4 0 by decide)).cons (show Gs.Adj 5 4 by decide))
    · exact dist_le ((((Walk.nil.cons (show Gs.Adj 1 3 by decide)).cons (show Gs.Adj 0 1 by decide)).cons
        (show Gs.Adj 4 0 by decide)).cons (show Gs.Adj 5 4 by decide))
    · exact dist_le (Walk.nil.cons (show Gs.Adj 5 4 by decide))
    · simp [lvl]
  · obtain ⟨p, hp⟩ := (reach5 v).exists_walk_length_eq_dist
    have := lvl_walk p
    have h5 : lvl 5 = 0 := rfl
    omega

lemma symmetric : IsRootedSymmetricTree Gs 5 := by
  refine ⟨isTree, fun u w h => ?_⟩
  rw [dist_eq, dist_eq] at h
  revert h
  revert u w
  decide

/-- the label of an edge with end labels `x`, `y` -/
def lab (x y : ℕ) : ℕ := Int.natAbs ((x : ℤ) - y)

/-- all constraints of a graceful labelling with `f 0 = 0`, for the values `f 1, ..., f 5` -/
def chk (a1 a2 a3 a4 a5 : ℕ) : Bool :=
  (a1 != 0) && (a2 != 0) && (a3 != 0) && (a4 != 0) && (a5 != 0) &&
  (a1 != a2) && (a1 != a3) && (a1 != a4) && (a1 != a5) && (a2 != a3) && (a2 != a4) &&
  (a2 != a5) && (a3 != a4) && (a3 != a5) && (a4 != a5) &&
  (lab 0 a4 != lab a1 0) && (lab 0 a4 != lab a1 a2) && (lab 0 a4 != lab a1 a3) &&
  (lab 0 a4 != lab a4 a5) && (lab a1 0 != lab a1 a2) && (lab a1 0 != lab a1 a3) &&
  (lab a1 0 != lab a4 a5) && (lab a1 a2 != lab a1 a3) && (lab a1 a2 != lab a4 a5) &&
  (lab a1 a3 != lab a4 a5)

lemma chk_false : ∀ a1 : ℕ, a1 < 6 → ∀ a2 : ℕ, a2 < 6 → ∀ a3 : ℕ, a3 < 6 →
    ∀ a4 : ℕ, a4 < 6 → ∀ a5 : ℕ, a5 < 6 → chk a1 a2 a3 a4 a5 = false := by
  decide

set_option maxHeartbeats 1000000 in
/-- no graceful labelling of the spider puts `0` on the vertex `0` -/
lemma no_zero (f : Fin 6 → ℕ) (hf : IsGracefulLabelling Gs f) : f 0 ≠ 0 := by
  obtain ⟨hinj, hle, _, _, hdist⟩ := hf
  rw [card_edges] at hle
  intro h0
  have d : ∀ u v : Fin 6, u ≠ v → f u ≠ f v := fun u v huv => hinj.ne huv
  have e : ∀ u v x y : Fin 6, Gs.Adj u v → Gs.Adj x y → ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) →
      Int.natAbs ((f u : ℤ) - f v) ≠ Int.natAbs ((f x : ℤ) - f y) :=
    fun u v x y h1 h2 hn heq => hn (hdist u v x y h1 h2 heq)
  have h1 := hle 1; have h2 := hle 2; have h3 := hle 3; have h4 := hle 4; have h5 := hle 5
  have d10 := d 1 0 (by decide); have d20 := d 2 0 (by decide); have d30 := d 3 0 (by decide)
  have d40 := d 4 0 (by decide); have d50 := d 5 0 (by decide)
  have d12 := d 1 2 (by decide); have d13 := d 1 3 (by decide); have d14 := d 1 4 (by decide)
  have d15 := d 1 5 (by decide); have d23 := d 2 3 (by decide); have d24 := d 2 4 (by decide)
  have d25 := d 2 5 (by decide); have d34 := d 3 4 (by decide); have d35 := d 3 5 (by decide)
  have d45 := d 4 5 (by decide)
  have e1 := e 0 4 1 0 (by decide) (by decide) (by decide)
  have e2 := e 0 4 1 2 (by decide) (by decide) (by decide)
  have e3 := e 0 4 1 3 (by decide) (by decide) (by decide)
  have e4 := e 0 4 4 5 (by decide) (by decide) (by decide)
  have e5 := e 1 0 1 2 (by decide) (by decide) (by decide)
  have e6 := e 1 0 1 3 (by decide) (by decide) (by decide)
  have e7 := e 1 0 4 5 (by decide) (by decide) (by decide)
  have e8 := e 1 2 1 3 (by decide) (by decide) (by decide)
  have e9 := e 1 2 4 5 (by decide) (by decide) (by decide)
  have e10 := e 1 3 4 5 (by decide) (by decide) (by decide)
  have hc := chk_false (f 1) (by omega) (f 2) (by omega) (f 3) (by omega) (f 4) (by omega)
    (f 5) (by omega)
  rw [h0] at d10 d20 d30 d40 d50 e1 e2 e3 e4 e5 e6 e7
  have ht : chk (f 1) (f 2) (f 3) (f 4) (f 5) = true := by
    simp only [chk, lab, Bool.and_eq_true, bne_iff_ne, ne_eq]
    constructorm* _ ∧ _ <;> assumption
  rw [hc] at ht
  exact Bool.false_ne_true ht

end OMA.P_arxiv_2312_16235

open OMA.P_arxiv_2312_16235 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_16235.main) := by
  intro h
  obtain ⟨f, hf, hf0⟩ := h (Fin 6) Gs 5 symmetric 0
  exact no_zero f hf hf0
