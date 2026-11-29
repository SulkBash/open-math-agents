import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R3

/-!
# From the prime-field bound to the dyadic fifth-power saving (`k ≥ 5`)

The target is the dyadic saving `r k (2 ^ m) ≤ 2 ^ m / m ^ 5` for all large `m`, for every `k ≥ 5`.
It follows from a logarithmic saving for `k`-AP-free subsets of `ZMod p`, `p` prime, by the usual
embedding:

1. `H1` (embedding): a `k`-AP-free subset of `[1, N]`, reduced modulo a prime `p > 2 N`, stays
   `k`-AP-free in `ZMod p`. Consecutive gaps of a progression modulo `p` through the image are
   congruent modulo `p` and differ by less than `p`, so they are equal integers. This is elementary.
2. `H2` (prime-field saving): for every `k ≥ 5` and all large primes `p`, every `k`-AP-free
   `E ⊆ ZMod p` has
   `|E| ≤ p / (log p) ^ 6`. This follows from the quasipolynomial bound for progressions
   (Leng–Sah–Sawhney), which beats every power of `log p`.

Given `m`, Bertrand's postulate gives a prime `p` with `2 * 2 ^ m < p ≤ 4 * 2 ^ m`. A maximal
`k`-AP-free subset of `[1, 2 ^ m]` embeds into `ZMod p` (`H1`), so `H2` bounds it by
`p / (log p) ^ 6 ≤ 4 * 2 ^ m / (m / 2) ^ 6 = 256 * 2 ^ m / m ^ 6`, using `log p ≥ m * log 2 ≥ m / 2`.
This is at most `2 ^ m / m ^ 5` once `m ≥ 256`.

The helper lemmas `apFree_iff` and `exists_maximizer` are copied from the merged reduction
`Erdos142.erdos_142.variants.lower.R3` (credit @mucoucah).
-/

-- Credit: @SulkBash

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R3_H2_R1

open Erdos142 Filter

/-- Embedding: a `k`-AP-free subset of `[1, N]` stays `k`-AP-free modulo a prime `p > 2 N`. -/
def H1 : Prop :=
  ∀ k N p : ℕ, 2 ≤ k → 2 * N < p → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    ∃ E : Finset (ZMod p), E.card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E

/-- Sixth-power logarithmic saving for `k`-AP-free subsets of `ZMod p` (`k ≥ 5`, `p` large prime). -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ 6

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

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R3.H2 := by
  intro h1 h2 k hk
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp (h2 k hk)
  filter_upwards [eventually_ge_atTop P₀, eventually_ge_atTop 256] with m hmP hm
  -- a prime `p` with `2 * 2 ^ m < p ≤ 4 * 2 ^ m`
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * 2 ^ m) (by positivity)
  -- a maximal `k`-AP-free subset of `[1, 2 ^ m]`, moved into `ZMod p`
  have hk1 : 1 < k := by omega
  obtain ⟨S, hS, hfree, hcard⟩ := exists_maximizer hk1 (2 ^ m)
  have hfree' : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
    have := (apFree_iff hk1).mp hfree
    simpa using this
  obtain ⟨E, hEc, hEfree⟩ := h1 k (2 ^ m) p (by omega) hlt S hS hfree'
  have hm2 : m < 2 ^ m := Nat.lt_two_pow_self
  have hbound := hP₀ p (by omega) hp E hEfree
  -- real-variable estimates
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm256 : (256 : ℝ) ≤ m := by exact_mod_cast hm
  have hP2 : (2 : ℝ) ^ m < (p : ℝ) := by
    have : 2 ^ m < p := by omega
    exact_mod_cast this
  have hP4 : (p : ℝ) ≤ 4 * (2 : ℝ) ^ m := by
    have : p ≤ 4 * 2 ^ m := by omega
    exact_mod_cast this
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogP : (m : ℝ) / 2 ≤ Real.log (p : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ m) ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by positivity) hP2.le
    rw [Real.log_pow] at h1
    nlinarith
  have hpow : ((m : ℝ) / 2) ^ 6 ≤ Real.log (p : ℝ) ^ 6 :=
    pow_le_pow_left₀ (by positivity) hlogP 6
  calc (r k (2 ^ m) : ℝ) = (E.card : ℝ) := by rw [hEc, hcard]
    _ ≤ (p : ℝ) / Real.log (p : ℝ) ^ 6 := hbound
    _ ≤ (4 * (2 : ℝ) ^ m) / ((m : ℝ) / 2) ^ 6 :=
        div_le_div₀ (by positivity) hP4 (by positivity) hpow
    _ ≤ (2 : ℝ) ^ m / (m : ℝ) ^ 5 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h5 : (0 : ℝ) ≤ (2 : ℝ) ^ m * (m : ℝ) ^ 5 := by positivity
        have e : ((m : ℝ) / 2) ^ 6 = (m : ℝ) ^ 6 / 64 := by ring
        rw [e]
        nlinarith [mul_nonneg h5 (show (0 : ℝ) ≤ (m : ℝ) - 256 by linarith)]

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R3_H2_R1
