import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2

/-!
# Step Erdos1052.erdos_1052.R3.H2.R3.H3.R2.H2

The `2`-adic count `∑_{p odd} v₂(1 + p ^ e_p) = a + 1` (from `∏ (1 + p ^ e_p) = 2 n`, `1 + 2 ^ a` odd) has terms `1` on `A` and `≥ 2` on `C`, so `|A| + 2 |C| ≤ a + 1`. A prime `q ∣ 2 ^ a + 1` divides `2 n`; it is odd, so `q ∣ n` and `q` is an odd prime factor of `n`.
-/

-- Step Erdos1052.erdos_1052.R3.H2.R3.H3.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R3.H2.R3.H3.R2
-- Credit: @SulkBash

namespace Erdos1052AC

open Finset

lemma split (n : ℕ) : n.primeFactors.erase 2 = n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1)) ∪ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)) := by
  ext p
  simp only [mem_erase, mem_union, mem_filter]
  tauto

lemma disj (n : ℕ) : Disjoint (n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))) (n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1))) := by
  rw [disjoint_filter]
  intro p _ h1 h2
  exact h2.2 h1.2

lemma prod_split {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∏ p ∈ n.primeFactors.erase 2, f p = (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1)), f p) * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)), f p := by
  rw [split n, prod_union (disj n)]

lemma sum_split (n : ℕ) (f : ℕ → ℕ) :
    ∑ p ∈ n.primeFactors.erase 2, f p = (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1)), f p) + ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)), f p := by
  rw [split n, sum_union (disj n)]

lemma two_mem {n : ℕ} (hn0 : n ≠ 0) (ha : 1 ≤ n.factorization 2) : 2 ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr ha, hn0⟩

lemma odd_two_pow_add_one {a : ℕ} (ha : 1 ≤ a) : ¬ 2 ∣ 1 + 2 ^ a := by
  have h2d : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  generalize 2 ^ a = w at h2d ⊢
  omega

/-- `∑_{p odd} v₂(1 + p ^ e_p) = v₂(n) + 1` from `∏ (1 + p ^ e_p) = 2 n` when `n` is even. -/
lemma v2_erase {n : ℕ} (hn0 : n ≠ 0)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (ha : 1 ≤ n.factorization 2) :
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
  have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun p _ => by positivity
  have hfac : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      (2 * n).factorization 2 := by rw [hprod]
  rw [Nat.factorization_prod hne, Finset.sum_apply', Nat.factorization_mul (by norm_num) hn0,
    Finsupp.add_apply, Nat.prime_two.factorization_self,
    ← Finset.add_sum_erase _ _ (two_mem hn0 ha),
    Nat.factorization_eq_zero_of_not_dvd (odd_two_pow_add_one ha)] at hfac
  omega

lemma pow_mod_four_of_A {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : Even e ∨ p % 4 = 1) :
    p ^ e % 4 = 1 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  rcases h with ⟨k, hk⟩ | h1
  · have hsq : p ^ 2 % 4 = 1 := by
      rw [Nat.pow_mod]
      have : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases this with h | h <;> simp [h]
    rw [hk, ← two_mul, pow_mul, Nat.pow_mod, hsq]
    simp
  · rw [Nat.pow_mod, h1]
    simp

/-- Each `p ∈ A` contributes exactly `1` to the `2`-adic count. -/
lemma A_term {n p : ℕ} (hp : p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))) : (1 + p ^ n.factorization p).factorization 2 = 1 := by
  obtain ⟨hpf, hp2, h⟩ := mem_filter.mp hp
  have h4 := pow_mod_four_of_A (Nat.prime_of_mem_primeFactors hpf) hp2 h
  have hx : 1 + p ^ n.factorization p = 2 * ((1 + p ^ n.factorization p) / 2) := by omega
  have hy : ¬ 2 ∣ (1 + p ^ n.factorization p) / 2 := by omega
  have hy0 : (1 + p ^ n.factorization p) / 2 ≠ 0 := by omega
  rw [hx, Nat.factorization_mul (by norm_num) hy0, Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hy]

/-- Each `p ∈ C` is `3 (mod 4)` with odd exponent, so `4 ∣ 1 + p ^ e`. -/
lemma C_props {n p : ℕ} (hp : p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1))) :
    p % 4 = 3 ∧ Odd (n.factorization p) ∧ 2 ≤ (1 + p ^ n.factorization p).factorization 2 := by
  obtain ⟨hpf, hp2, h⟩ := mem_filter.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hpf
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
  push_neg at h
  obtain ⟨hne, h41⟩ := h
  have h43 : p % 4 = 3 := by omega
  have he : Odd (n.factorization p) := Nat.not_even_iff_odd.mp hne
  refine ⟨h43, he, ?_⟩
  obtain ⟨k, hk⟩ := he
  have hsq : p ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod, h43]
  have hpow : p ^ n.factorization p % 4 = 3 := by
    rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (p ^ 2), hsq, h43]
    simp
  have h4 : 2 ^ 2 ∣ 1 + p ^ n.factorization p := by omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4

lemma prod_pow_eq {n : ℕ} (hn0 : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h := Nat.factorization_prod_pow_eq_self hn0
  rw [Finsupp.prod, Nat.support_factorization] at h
  exact h

/-- `n = 2 ^ a * ((∏_A p ^ e_p) * ∏_C p ^ e_p)`. -/
lemma n_eq {n : ℕ} (hn0 : n ≠ 0) (h2 : 2 ∈ n.primeFactors) :
    n = 2 ^ n.factorization 2 *
      ((∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1)), p ^ n.factorization p) * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)), p ^ n.factorization p) := by
  have h := prod_pow_eq hn0
  rw [← mul_prod_erase _ _ h2, prod_split] at h
  exact h.symm

end Erdos1052AC

open Finset Erdos1052AC in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2.H2 := by
  intro n hn hprod ha hC
  have hn0 : n ≠ 0 := hn.ne'
  have h2 := two_mem hn0 ha
  constructor
  · have hs := v2_erase hn0 hprod ha
    rw [sum_split] at hs
    have hA : ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1)), (1 + p ^ n.factorization p).factorization 2 = (n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))).card := by
      rw [card_eq_sum_ones]
      exact sum_congr rfl (fun p hp => A_term hp)
    have hCs : 2 * (n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1))).card ≤ ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)), (1 + p ^ n.factorization p).factorization 2 := by
      rw [card_eq_sum_ones, mul_sum, mul_one]
      exact sum_le_sum (fun p hp => hC p hp)
    omega
  · intro q hq
    obtain ⟨hqp, hqd, -⟩ := Nat.mem_primeFactors.mp hq
    have hd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
      rw [← hprod]
      exact dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2
    have hq2n : q ∣ 2 * n := (show q ∣ 1 + 2 ^ n.factorization 2 by rw [add_comm]; exact hqd).trans hd
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact odd_two_pow_add_one ha (by rw [add_comm]; exact hqd)
    have hqn : q ∣ n := by
      rcases (Nat.Prime.dvd_mul hqp).mp hq2n with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h) hq2
      · exact h
    exact mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqp, hqn, hn0⟩⟩
