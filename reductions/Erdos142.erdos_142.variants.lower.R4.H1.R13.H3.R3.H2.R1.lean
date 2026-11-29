import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3

/-!
# Doubly dyadic summability from the prime-field bound (`k ≥ 3`)

The target asks, for every `k ≥ 3`, for `ε > 0` with
`∑ₘ 2 ^ ((1 + ε) m) * r k (2 ^ (2 ^ m)) / 2 ^ (2 ^ m) < ∞`. It follows from a saving beyond one
logarithm for `k`-AP-free subsets of `ZMod p`, by the usual embedding:

1. `H1` (embedding): a `k`-AP-free subset of `[1, N]`, reduced modulo a prime `p > 2 N`, stays
   `k`-AP-free in `ZMod p`. Consecutive gaps of a progression modulo `p` through the image are
   congruent modulo `p` and differ by less than `p`, so they are equal integers. This is elementary.
2. `H2` (prime-field saving): for every `k ≥ 3` there is `δ > 0` such that, for all large primes `p`,
   every `k`-AP-free `E ⊆ ZMod p` has `|E| ≤ p / (log p) ^ (1 + δ)`.

Put `j = 2 ^ m`. Bertrand's postulate gives a prime `p` with `2 * 2 ^ j < p ≤ 4 * 2 ^ j`; a maximal
`k`-AP-free subset of `[1, 2 ^ j]` embeds into `ZMod p` (`H1`), so `H2` and `log p ≥ j / 2` give
`r k (2 ^ j) / 2 ^ j ≤ K / j ^ (1 + δ) = K / 2 ^ ((1 + δ) m)` with `K = 4 * 2 ^ (1 + δ)`. With
`ε = δ / 2` the `m`-th term is eventually at most `K * (2 ^ (-δ / 2)) ^ m`, a convergent geometric
series.

The helper lemmas `apFree_iff` and `exists_maximizer` are copied from the merged reduction
`Erdos142.erdos_142.variants.lower.R3` (credit @mucoucah).
-/

-- Credit: @SulkBash

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3_H2_R1

open Erdos142 Filter

/-- Embedding: a `k`-AP-free subset of `[1, N]` stays `k`-AP-free modulo a prime `p > 2 N`. -/
def H1 : Prop :=
  ∀ k N p : ℕ, 2 ≤ k → 2 * N < p → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    ∃ E : Finset (ZMod p), E.card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E

/-- Saving beyond one logarithm for `k`-AP-free subsets of `ZMod p` (`k ≥ 3`, `p` a large prime). -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + δ)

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

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3.H2 := by
  intro h1 h2 k hk
  obtain ⟨δ, hδ, hev⟩ := h2 k hk
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hev
  refine ⟨δ / 2, by positivity, ?_⟩
  set K : ℝ := 4 * (2 : ℝ) ^ (1 + δ) with hK
  set q : ℝ := (2 : ℝ) ^ (-(δ / 2)) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hg : Summable (fun m : ℕ => K * q ^ m) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left K
  refine Summable.of_norm_bounded_eventually_nat hg ?_
  filter_upwards [eventually_ge_atTop (max P₀ 1)] with m hm
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hPm : P₀ ≤ m := le_trans (le_max_left _ _) hm
  have hmj : m < 2 ^ m := Nat.lt_two_pow_self
  set j : ℕ := 2 ^ m with hjdef
  have hj1 : 1 ≤ j := by omega
  have hjP : P₀ ≤ j := by omega
  -- a prime `p` with `2 * 2 ^ j < p ≤ 4 * 2 ^ j`
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * 2 ^ j) (by positivity)
  -- a maximal `k`-AP-free subset of `[1, 2 ^ j]`, moved into `ZMod p`
  have hk1 : 1 < k := by omega
  obtain ⟨S, hS, hfree, hcard⟩ := exists_maximizer hk1 (2 ^ j)
  have hfree' : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
    have := (apFree_iff hk1).mp hfree
    simpa using this
  obtain ⟨E, hEc, hEfree⟩ := h1 k (2 ^ j) p (by omega) hlt S hS hfree'
  have hj2 : j < 2 ^ j := Nat.lt_two_pow_self
  have hbound := hP₀ p (by omega) hp E hEfree
  -- real-variable estimates
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hP2 : (2 : ℝ) ^ j < (p : ℝ) := by
    have : 2 ^ j < p := by omega
    exact_mod_cast this
  have hP4 : (p : ℝ) ≤ 4 * (2 : ℝ) ^ j := by
    have : p ≤ 4 * 2 ^ j := by omega
    exact_mod_cast this
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogP : (j : ℝ) / 2 ≤ Real.log (p : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ j) ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by positivity) hP2.le
    rw [Real.log_pow] at h1
    nlinarith
  have hpow : (j : ℝ) ^ (1 + δ) / 2 ^ (1 + δ) ≤ Real.log (p : ℝ) ^ (1 + δ) := by
    rw [← Real.div_rpow hj0.le (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) hlogP (by linarith)
  have hjpos : 0 < (j : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos hj0 _
  have h2pos : (0 : ℝ) < 2 ^ (1 + δ) := by positivity
  have hr : (r k (2 ^ j) : ℝ) ≤ K * (2 : ℝ) ^ j / (j : ℝ) ^ (1 + δ) := by
    calc (r k (2 ^ j) : ℝ) = (E.card : ℝ) := by rw [hEc, hcard]
      _ ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + δ) := hbound
      _ ≤ (4 * (2 : ℝ) ^ j) / ((j : ℝ) ^ (1 + δ) / 2 ^ (1 + δ)) :=
          div_le_div₀ (by positivity) hP4 (by positivity) hpow
      _ = K * (2 : ℝ) ^ j / (j : ℝ) ^ (1 + δ) := by
          rw [hK]
          field_simp
  -- `j = 2 ^ m` as a real power
  have hjR : (j : ℝ) = (2 : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast, hjdef]
    norm_num
  have hJ : (j : ℝ) ^ (1 + δ) = (2 : ℝ) ^ ((m : ℝ) * (1 + δ)) := by
    rw [hjR, ← Real.rpow_mul (by norm_num)]
  have hqm : q ^ m = (2 : ℝ) ^ (-(δ / 2) * (m : ℝ)) := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  have hf0 : 0 ≤ (2 : ℝ) ^ ((1 + δ / 2) * (m : ℝ)) * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) := by
    positivity
  rw [Real.norm_of_nonneg hf0]
  calc (2 : ℝ) ^ ((1 + δ / 2) * (m : ℝ)) * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j)
      ≤ (2 : ℝ) ^ ((1 + δ / 2) * (m : ℝ)) * ((K * (2 : ℝ) ^ j / (j : ℝ) ^ (1 + δ)) / (2 : ℝ) ^ j) := by
        gcongr
    _ = K * ((2 : ℝ) ^ ((1 + δ / 2) * (m : ℝ)) / (2 : ℝ) ^ ((m : ℝ) * (1 + δ))) := by
        rw [hJ]
        field_simp
    _ = K * q ^ m := by
        rw [hqm, ← Real.rpow_sub (by norm_num)]
        congr 2
        ring

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3_H2_R1
