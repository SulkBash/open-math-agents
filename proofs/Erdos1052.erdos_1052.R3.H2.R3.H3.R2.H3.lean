import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2

/-!
# Step Erdos1052.erdos_1052.R3.H2.R3.H3.R2.H3

For an odd prime factor `q`, `q ^ e_q ∣ n ∣ 2 n = ∏_{p ∣ n} (1 + p ^ e_p) = (1 + q ^ e_q) * ((1 + 2 ^ a) ∏_{r ≠ 2, q} (1 + r ^ e_r))`, and `q ^ e_q` is coprime to `1 + q ^ e_q`.
-/

-- Step Erdos1052.erdos_1052.R3.H2.R3.H3.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R3.H2.R3.H3.R2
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
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2.H3 := by
  intro n hn hprod ha q hq
  have hn0 : n ≠ 0 := hn.ne'
  have h2 := two_mem hn0 ha
  have hqn : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
  have hq2n : q ^ n.factorization q ∣ 2 * n := hqn.mul_left 2
  rw [← hprod, ← mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) h2,
    ← mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) hq] at hq2n
  have hre : (1 + 2 ^ n.factorization 2) *
      ((1 + q ^ n.factorization q) *
        ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) =
      (1 + q ^ n.factorization q) * ((1 + 2 ^ n.factorization 2) *
        ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) := by ring
  rw [hre] at hq2n
  have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) :=
    Nat.coprime_comm.mp (Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _))
  exact hcop.dvd_of_dvd_mul_left hq2n
