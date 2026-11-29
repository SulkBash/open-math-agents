import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2

/-!
# Step Erdos101.erdos_101.R1.H2.R2.H2.R2.H1

Factor the nonzero polynomial `F` into primes, which is possible because `MvPolynomial (Fin 2) ℝ` is a UFD.
The distinct prime factors cover the zero set of `F` and each one divides `F`. There are at most
`deg F ≤ d` of them, since each has degree at least one and degrees add along the product.

The argument follows the lemmas `irreducible_degree_pos`, `count_factors_le_degree` and
`component_cover` of the merged reduction `reductions/Erdos101.erdos_101.R1.H2.R1.lean`. They are
reproduced here, with divisibility added, because a step file may import only its own reduction.
-/

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R2
-- Credit: @SulkBash (lemmas adapted from the merged reduction Erdos101.erdos_101.R1.H2.R1)

namespace Erdos101Cover

open EuclideanGeometry MvPolynomial

lemma irreducible_degree_pos {F : MvPolynomial (Fin 2) ℝ} (h : Irreducible F) :
    0 < F.totalDegree := by
  by_contra! hdeg
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg)
  have hc : F.coeff 0 ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    exact h.ne_zero he
  exact h.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hc).map C)

lemma count_factors_le_degree (s : Multiset (MvPolynomial (Fin 2) ℝ))
    (hs : ∀ F ∈ s, Irreducible F) : s.card ≤ s.prod.totalDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons F s ih =>
    have hF := hs F (by simp)
    have hr : ∀ G ∈ s, Irreducible G := fun G hG => hs G (by simp [hG])
    have hn : s.prod ≠ 0 := fun he => (hr 0 (Multiset.prod_eq_zero_iff.mp he)).ne_zero rfl
    rw [Multiset.card_cons, Multiset.prod_cons, totalDegree_mul_of_isDomain hF.ne_zero hn]
    have := irreducible_degree_pos hF
    have := ih hr
    omega

/-- The zero set of a nonzero polynomial of degree `d` is covered by at most `d` irreducible
factors, each of positive degree at most `d` and dividing it. -/
lemma component_cover' {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0) :
    ∃ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ F.totalDegree ∧
      (∀ G ∈ C, Irreducible G ∧ 1 ≤ G.totalDegree ∧ G.totalDegree ≤ F.totalDegree ∧ G ∣ F) ∧
      ∀ p : ℝ², eval (fun i => p i) F = 0 → ∃ G ∈ C, eval (fun i => p i) G = 0 := by
  classical
  obtain ⟨s, hprime, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors F hF
  have hirr : ∀ G ∈ s, Irreducible G := fun G hG => (hprime G hG).irreducible
  refine ⟨s.toFinset, (Multiset.toFinset_card_le _).trans ((count_factors_le_degree s hirr).trans
    (totalDegree_le_of_dvd_of_isDomain hassoc.dvd hF)), ?_, ?_⟩
  · intro G hG
    have hm := Multiset.mem_toFinset.mp hG
    have hdvd : G ∣ F := (Multiset.dvd_prod hm).trans hassoc.dvd
    exact ⟨hirr G hm, irreducible_degree_pos (hirr G hm),
      totalDegree_le_of_dvd_of_isDomain hdvd hF, hdvd⟩
  · intro p hp
    let e := eval (fun i => p i)
    have hz : e s.prod = 0 := (Associated.map e hassoc).eq_zero_iff.mpr hp
    rw [← Multiset.prod_hom s e] at hz
    obtain ⟨G, hG, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
    exact ⟨G, Multiset.mem_toFinset.mpr hG, he⟩

end Erdos101Cover

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2.H1 := by
  intro d F hF _ hd
  obtain ⟨C, hC, hG, hcov⟩ := Erdos101Cover.component_cover' hF
  refine ⟨C, hC.trans hd, fun G hGC => ?_, hcov⟩
  obtain ⟨h1, h2, h3, h4⟩ := hG G hGC
  exact ⟨h1, h2, h3.trans hd, h4⟩
