import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R3

/-!
# Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H1.R2.H2.R3.H2 (dyadic interpolation)

Let `N` be large and `j = Nat.log 2 N + 1`, so `N < 2 ^ j ≤ 2 N`. `r k` is monotone (a `k`-AP-free
subset of `[1, N]` is one of `[1, M]` for `N ≤ M`), so `r k N ≤ r k (2 ^ j) ≤ 2 ^ j exp (-c j ^ ε)`.
Since `log N < j log 2 < j`, `j ^ ε ≥ (log N) ^ ε`, and `2 ^ j ≤ 2 N`, this is at most
`2 N exp (-c (log N) ^ ε)`.

The helper lemmas `apFree_iff` and `exists_maximizer` are copied from the merged reduction
`Erdos142.erdos_142.variants.lower.R3` (credit @mucoucah).
-/

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H1.R2.H2.R3.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H1.R2.H2.R3
-- Credit: @SulkBash

namespace Erdos142Interp

open Erdos142 Filter

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩


/-- `r k` is monotone in `N`. -/
lemma r_mono (k : ℕ) {N M : ℕ} (h : N ≤ M) : r k N ≤ r k M := by
  rcases Nat.lt_or_ge 1 k with hk | hk
  · obtain ⟨S, hS, hf, he⟩ := exists_maximizer hk N
    rw [he]
    show S.card ≤ Set.IsAPOfLengthFree.maxCard k M
    unfold Set.IsAPOfLengthFree.maxCard
    apply le_csSup
    · refine ⟨M, ?_⟩
      rintro _ ⟨T, hT, -, rfl⟩
      simpa using Finset.card_le_card hT
    · exact ⟨S, hS.trans (Finset.Icc_subset_Icc le_rfl h), hf, rfl⟩
  · interval_cases k
    · simpa [r, Set.IsAPOfLengthFree.maxCard_zero] using h
    · simpa [r, Set.IsAPOfLengthFree.maxCard_one] using h

theorem interp : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R3.H2 := by
  intro k c ε hc hε hev
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp hev
  filter_upwards [eventually_ge_atTop (2 ^ J₀ + 2)] with N hN
  have hJpos : 0 < 2 ^ J₀ := by positivity
  have hN2n : 2 ≤ N := by omega
  set j := Nat.log 2 N + 1 with hjdef
  have hNj : N < 2 ^ j := Nat.lt_pow_succ_log_self (by norm_num) N
  have hlow : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have h2j : 2 ^ j ≤ 2 * N := by
    rw [hjdef, pow_succ]
    omega
  have hjJ : J₀ ≤ j := by
    by_contra hcon
    have : 2 ^ j ≤ 2 ^ J₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hmono : (r k N : ℝ) ≤ (r k (2 ^ j) : ℝ) := by exact_mod_cast r_mono k hNj.le
  have hb := hJ₀ j hjJ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set L := Real.log (N : ℝ) with hLdef
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hLj : L ≤ j := by
    have h1 : L < Real.log ((2 : ℝ) ^ j) := by
      apply Real.log_lt_log hN0
      exact_mod_cast hNj
    rw [Real.log_pow] at h1
    have := Real.log_two_lt_d9
    have hj0 : (0 : ℝ) ≤ j := by positivity
    nlinarith
  have hpow : L ^ ε ≤ (j : ℝ) ^ ε := Real.rpow_le_rpow hL0 hLj hε.le
  have hexp : Real.exp (-c * (j : ℝ) ^ ε) ≤ Real.exp (-c * L ^ ε) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hpow hc.le
    linarith
  have h2jR : (2 : ℝ) ^ j ≤ 2 * (N : ℝ) := by exact_mod_cast h2j
  calc (r k N : ℝ) ≤ (r k (2 ^ j) : ℝ) := hmono
    _ ≤ (2 : ℝ) ^ j * Real.exp (-c * (j : ℝ) ^ ε) := hb
    _ ≤ (2 * (N : ℝ)) * Real.exp (-c * L ^ ε) :=
        mul_le_mul h2jR hexp (Real.exp_nonneg _) (by positivity)
    _ = 2 * (N : ℝ) * Real.exp (-c * L ^ ε) := by ring

end Erdos142Interp

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R3.H2 :=
  Erdos142Interp.interp
