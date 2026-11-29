import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R3

/-!
# From the prime-field bound to the dyadic bound (`k ≥ 5`)

The target is the dyadic saving `r k (2 ^ m) ≤ 2 ^ m * exp (-c * (log m) ^ A)` for every `k ≥ 5`.
It follows from the same saving for `k`-AP-free subsets of `ZMod p`, `p` prime, by the usual embedding:

1. `H1` (embedding): a `k`-AP-free subset of `[1, N]`, reduced modulo a prime `p > 2 N`, stays
   `k`-AP-free in `ZMod p`. Consecutive gaps of a progression modulo `p` through the image are
   congruent modulo `p` and differ by less than `p`, so they are equal integers. This is elementary.
2. `H2` (prime-field saving): for every `k ≥ 5` there are `A > 1` and `c > 0` such that, for all
   large primes `p`, every `k`-AP-free `E ⊆ ZMod p` has `|E| ≤ p * exp (-c * (log log p) ^ A)`.
   This is word for word the step `Erdos142.erdos_142.variants.lower.R3.H2.R2.H2.R2.H2`.

Given `m`, Bertrand's postulate gives a prime `p` with `2 * 2 ^ m < p ≤ 4 * 2 ^ m`. A maximal
`k`-AP-free subset of `[1, 2 ^ m]` embeds into `ZMod p` (`H1`), so `H2` bounds it by
`p * exp (-c * (log log p) ^ A)`. Since `log p ≥ m * log 2 ≥ m / 2` and `m ≥ 4`, we get
`log log p ≥ (log m) / 2`. The factor `p / 2 ^ m ≤ 4` and the loss `2 ^ A` in the exponent are
absorbed by taking the constant `c / 2 ^ A / 2`.
-/

-- Credit: @SulkBash

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R3_H2_R1

open Erdos142 Filter

/-- Embedding: a `k`-AP-free subset of `[1, N]` stays `k`-AP-free modulo a prime `p > 2 N`. -/
def H1 : Prop :=
  ∀ k N p : ℕ, 2 ≤ k → 2 * N < p → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    ∃ E : Finset (ZMod p), E.card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E

/-- Super-polylogarithmic saving for `k`-AP-free subsets of `ZMod p` (`k ≥ 5`, `p` prime). -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R3.H2 := by
  intro h1 h2 k hk
  obtain ⟨A, c, hA, hc, hev⟩ := h2 k hk
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hev
  have hA0 : 0 < A := by linarith
  refine ⟨A, c / 2 ^ A / 2, hA, by positivity, ?_⟩
  have hLA : Tendsto (fun m : ℕ => Real.log (m : ℝ) ^ A) atTop atTop :=
    (tendsto_rpow_atTop hA0).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop P₀, eventually_ge_atTop 4,
    hLA.eventually_ge_atTop (2 * 2 ^ A * Real.log 4 / c)] with m hmP hm4 hmL
  -- a prime `p` with `2 * 2 ^ m < p ≤ 4 * 2 ^ m`
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * 2 ^ m) (by positivity)
  -- a maximal `k`-AP-free subset of `[1, 2 ^ m]`, moved into `ZMod p`
  have hk1 : 1 < k := by omega
  obtain ⟨S, hS, hfree, hcard⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R3.exists_maximizer hk1 (2 ^ m)
  have hfree' : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
    have := (OMA.R_Erdos142_erdos_142_variants_lower_R3.apFree_iff hk1).mp hfree
    simpa using this
  obtain ⟨E, hEc, hEfree⟩ := h1 k (2 ^ m) p (by omega) hlt S hS hfree'
  have hm2 : m < 2 ^ m := Nat.lt_two_pow_self
  have hbound := hP₀ p (by omega) hp E hEfree
  -- real-variable estimates
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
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
  have hlogm : 2 * Real.log 2 ≤ Real.log (m : ℝ) := by
    have h1 : Real.log 4 ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hm4)
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hX : Real.log (m : ℝ) / 2 ≤ Real.log (Real.log (p : ℝ)) := by
    have h1 : Real.log ((m : ℝ) / 2) ≤ Real.log (Real.log (p : ℝ)) :=
      Real.log_le_log (by positivity) hlogP
    rw [Real.log_div hm0.ne' (by norm_num)] at h1
    linarith
  have hl0 : 0 ≤ Real.log (m : ℝ) := by linarith
  have hXA : Real.log (m : ℝ) ^ A / 2 ^ A ≤ Real.log (Real.log (p : ℝ)) ^ A := by
    rw [← Real.div_rpow hl0 (by norm_num)]
    exact Real.rpow_le_rpow (by linarith) hX hA0.le
  set Y := Real.log (m : ℝ) ^ A with hY
  set Z := c / 2 ^ A / 2 * Y with hZ
  have hexp1 : Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) ≤
      Real.exp (-c * (Y / 2 ^ A)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hXA hc.le
    linarith
  have hYbig : Real.log 4 ≤ Z := by
    have h1 := (div_le_iff₀ hc).mp hmL
    have key : Z = (Y * c) / (2 * 2 ^ A) := by
      rw [hZ]
      field_simp
    rw [key, le_div_iff₀ (by positivity)]
    linarith
  have hexp2 : 4 * Real.exp (-c * (Y / 2 ^ A)) ≤ Real.exp (-(c / 2 ^ A / 2) * Y) := by
    have h4 : (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
    have e1 : -c * (Y / 2 ^ A) = -2 * Z := by
      rw [hZ]
      field_simp
    have e2 : -(c / 2 ^ A / 2) * Y = -Z := by
      rw [hZ]
      ring
    rw [h4, ← Real.exp_add, e1, e2]
    apply Real.exp_le_exp.mpr
    linarith
  calc (r k (2 ^ m) : ℝ) = (E.card : ℝ) := by rw [hEc, hcard]
    _ ≤ (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) := hbound
    _ ≤ (4 * (2 : ℝ) ^ m) * Real.exp (-c * (Y / 2 ^ A)) :=
        mul_le_mul hP4 hexp1 (Real.exp_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ m * (4 * Real.exp (-c * (Y / 2 ^ A))) := by ring
    _ ≤ (2 : ℝ) ^ m * Real.exp (-(c / 2 ^ A / 2) * Y) :=
        mul_le_mul_of_nonneg_left hexp2 (by positivity)

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R3_H2_R1
