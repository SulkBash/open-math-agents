import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2

/-!
# From the prime-field bound to the interval threshold (`k ≥ 5`)

The target says that, for every `k ≥ 5`, every `S ⊆ [1, M]` with more than `C * M * exp (-c * (log M) ^ ε)`
elements contains a k-term progression, for all large `M`. It follows from the same kind of
saving for k-AP-free subsets of `ZMod p`, `p` prime, by the usual embedding:

1. `H1` (embedding): a `k`-AP-free subset of `[1, N]`, reduced modulo a prime `p > 2 N`, stays
   `k`-AP-free in `ZMod p`. Consecutive gaps of a progression modulo `p` through the image are
   congruent modulo `p` and differ by less than `p`, so they are equal integers. This is elementary.
2. `H2` (prime-field saving): for every `k ≥ 5` there are `C, c, ε > 0` such that, for all large primes `p`,
   every k-AP-free `E ⊆ ZMod p` has `|E| ≤ C * p * exp (-c * (log p) ^ ε)`.

Given a k-AP-free `S ⊆ [1, M]`, Bertrand's postulate gives a prime `p` with `2 M < p ≤ 4 M`.
`S` embeds into `ZMod p` (`H1`), so `H2` gives `|S| ≤ C * p * exp (-c * (log p) ^ ε)`, which is at most
`(4 * C) * M * exp (-c * (log M) ^ ε)` because `log p ≥ log M ≥ 0`. So the threshold holds with `4 * C`.
-/

-- Credit: @SulkBash

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1

open Filter

/-- Embedding: a `k`-AP-free subset of `[1, N]` stays `k`-AP-free modulo a prime `p > 2 N`. -/
def H1 : Prop :=
  ∀ k N p : ℕ, 2 ≤ k → 2 * N < p → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    ∃ E : Finset (ZMod p), E.card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E

/-- Stretched-exponential saving for k-AP-free subsets of `ZMod p` (`p` a large prime). -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2.H2 := by
  intro h1 h2 k hk
  obtain ⟨C, c, ε, hC, hc, hε, hev⟩ := h2 k hk
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hev
  refine ⟨4 * C, c, ε, by positivity, hc, hε, ?_⟩
  filter_upwards [eventually_ge_atTop P₀, eventually_ge_atTop 2] with M hMP hM2
  intro S hS hbig
  by_contra hno
  -- a prime `p` with `2 M < p ≤ 4 M`
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * M) (by omega)
  obtain ⟨E, hEc, hEfree⟩ := h1 k M p (by omega) hlt S hS hno
  have hbound := hP₀ p (by omega) hp E hEfree
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hP1 : (M : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show M ≤ p by omega)
  have hP4 : (p : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast (show p ≤ 4 * M by omega)
  have hlogM : 0 ≤ Real.log (M : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  have hlog : Real.log (M : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log hM0 hP1
  have hrp : Real.log (M : ℝ) ^ ε ≤ Real.log (p : ℝ) ^ ε := Real.rpow_le_rpow hlogM hlog hε.le
  have hexp : Real.exp (-c * Real.log (p : ℝ) ^ ε) ≤ Real.exp (-c * Real.log (M : ℝ) ^ ε) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hrp hc.le
    linarith
  have hS' : (S.card : ℝ) ≤ 4 * C * (M : ℝ) * Real.exp (-c * Real.log (M : ℝ) ^ ε) := by
    calc (S.card : ℝ) = (E.card : ℝ) := by rw [hEc]
      _ ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := hbound
      _ ≤ C * (4 * (M : ℝ)) * Real.exp (-c * Real.log (M : ℝ) ^ ε) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hP4 hC.le) hexp (Real.exp_nonneg _)
          positivity
      _ = 4 * C * (M : ℝ) * Real.exp (-c * Real.log (M : ℝ) ^ ε) := by ring
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1
