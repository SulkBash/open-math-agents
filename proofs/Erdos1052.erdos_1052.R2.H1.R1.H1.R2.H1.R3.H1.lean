import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3

/-!
# Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R3.H1

Dividing `∏_{p ∣ n} (1 + p ^ e_p) = 2 n` (reduction Erdos1052.erdos_1052.R2) by `n = ∏ p ^ e_p` gives `∏ (1 + p ^ -e_p) = 2` in `ℚ`; splitting off `p = 2` gives the identity. With `t = 2 ^ -a ≤ 1/16`, `(1 + t) X = 2` forces `X ≥ 2 / (17/16) = 32/17`.
-/

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R3
-- Credit: @SulkBash

namespace Erdos1052R2Lin

open Finset

/-- `∏ (1 + p ^ e_p) = 2 n` for unitary perfect `n` (`sum_udiv_eq_prod`, `sum_udiv_of_isUnitaryPerfect`
of reduction Erdos1052.erdos_1052.R2). -/
lemma prod2n {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
  (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod h.2.ne').symm.trans
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect h).2

lemma split (n : ℕ) : n.primeFactors.erase 2 = n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ∪ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
  ext p
  simp only [mem_erase, mem_union, mem_filter]
  tauto

lemma disj (n : ℕ) : Disjoint (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) := by
  rw [disjoint_filter]
  intro p _ h1 h2
  exact h2.2 h1.2

lemma S_sub (n : ℕ) : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ⊆ n.primeFactors.erase 2 := by
  rw [split n]
  exact subset_union_left

lemma card_SR (n : ℕ) : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card + (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card = (n.primeFactors.erase 2).card := by
  rw [split n, card_union_of_disjoint (disj n)]

lemma two_mem {n : ℕ} (hn0 : n ≠ 0) (ha : 1 ≤ n.factorization 2) : 2 ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr ha, hn0⟩

lemma odd_two_pow_add_one {a : ℕ} (ha : 1 ≤ a) : ¬ 2 ∣ 1 + 2 ^ a := by
  have h2d : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  generalize 2 ^ a = w at h2d ⊢
  omega

lemma one_le_v2 {n p : ℕ} (hp : p ∈ n.primeFactors.erase 2) :
    1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
  obtain ⟨hp2, hpf⟩ := mem_erase.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hpf
  have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
  have hev : 2 ∣ 1 + p ^ n.factorization p := (odd_one.add_odd hodd).two_dvd
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp hev

lemma v2_all {n : ℕ} (hn0 : n ≠ 0)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 = 1 + n.factorization 2 := by
  have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun p _ => by positivity
  have hfac : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      (2 * n).factorization 2 := by rw [hprod]
  rw [Nat.factorization_prod hne, Finset.sum_apply', Nat.factorization_mul (by norm_num) hn0,
    Finsupp.add_apply, Nat.prime_two.factorization_self] at hfac
  exact hfac

/-- A unitary perfect number is even. -/
lemma even_n {n : ℕ} (hn0 : n ≠ 0)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    1 ≤ n.factorization 2 := by
  by_contra ha
  push_neg at ha
  have ha0 : n.factorization 2 = 0 := by omega
  have h2 : 2 ∉ n.primeFactors := by
    intro h
    have := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 (Nat.dvd_of_mem_primeFactors h)
    omega
  have hfac := v2_all hn0 hprod
  rw [ha0] at hfac
  have hge : n.primeFactors.card ≤
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    rw [card_eq_sum_ones]
    refine sum_le_sum (fun p hp => ?_)
    exact one_le_v2 (mem_erase.mpr ⟨fun h => h2 (h ▸ hp), hp⟩)
  have hcard : n.primeFactors.card ≤ 1 := by omega
  have hpp := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn0
  rcases n.primeFactors.eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rw [h, prod_empty] at hprod
    omega
  · have hs : n.primeFactors = {p} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hp, fun q hq => Finset.card_le_one.mp hcard q hq p hp⟩
    rw [hs, prod_singleton] at hprod hpp
    have h1 : n = 1 := by omega
    rw [h1, Nat.primeFactors_one] at hs
    exact absurd hs (Finset.singleton_ne_empty p).symm

/-- `∑_{p odd} v₂(1 + p ^ e_p) = a + 1`. -/
lemma v2_erase {n : ℕ} (hn0 : n ≠ 0)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (ha : 1 ≤ n.factorization 2) :
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
  have hfac := v2_all hn0 hprod
  rw [← Finset.add_sum_erase _ _ (two_mem hn0 ha),
    Nat.factorization_eq_zero_of_not_dvd (odd_two_pow_add_one ha)] at hfac
  omega

lemma card_erase_le {n : ℕ} (hn0 : n ≠ 0)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (ha : 1 ≤ n.factorization 2) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  rw [← v2_erase hn0 hprod ha, card_eq_sum_ones]
  exact sum_le_sum (fun p hp => one_le_v2 hp)

lemma prod_S_pow (n : ℕ) : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p ^ n.factorization p = ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p :=
  prod_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2.2, pow_one])

lemma prod_S_one_add (n : ℕ) :
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p ^ n.factorization p) = ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) :=
  prod_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2.2, pow_one])

lemma n_eq {n : ℕ} (hn0 : n ≠ 0) (h2 : 2 ∈ n.primeFactors) :
    n = 2 ^ n.factorization 2 *
      ((∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q) * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) := by
  have h := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn0
  rw [← mul_prod_erase _ _ h2, split, prod_union (disj n), prod_S_pow, mul_comm (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p)] at h
  exact h.symm

lemma prodSR {n : ℕ} (h2 : 2 ∈ n.primeFactors) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      (1 + 2 ^ n.factorization 2) * (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), (1 + q ^ n.factorization q)) * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) := by
  rw [← mul_prod_erase _ _ h2, split, prod_union (disj n), prod_S_one_add,
    mul_comm (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)), mul_assoc]

/-- An odd prime dividing a divisor of `2 n` divides `n` and is an odd prime factor. -/
lemma mem_erase_of_dvd {n q m : ℕ} (hn0 : n ≠ 0) (hq : q.Prime) (hq2 : q ≠ 2) (hqm : q ∣ m)
    (hm : m ∣ 2 * n) : q ∈ n.primeFactors.erase 2 := by
  have hq2n := hqm.trans hm
  have hqn : q ∣ n := by
    rcases (Nat.Prime.dvd_mul hq).mp hq2n with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h) hq2
    · exact h
  exact mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩⟩

lemma fermat_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ n.factorization 2) :
    1 + 2 ^ n.factorization 2 ∣ 2 * n := by
  rw [← prod2n hn]
  exact dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) (two_mem hn.2.ne' ha)

end Erdos1052R2Lin

namespace Erdos1052R2Lin

open Finset

lemma one_le_prodQ (n : ℕ) (s : Finset ℕ) :
    (1 : ℚ) ≤ ∏ p ∈ s, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h0 : (0 : ℚ) ≤ ((a : ℚ) ^ n.factorization a)⁻¹ := by positivity
    nlinarith

/-- `∏_{p ∣ n} (1 + p ^ -e_p) = 2` in `ℚ` (divide `∏ (1 + p ^ e_p) = 2 n` by `n = ∏ p ^ e_p`). -/
lemma qid {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) = 2 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h1 : ∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) =
      (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) /
        ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) := by
    rw [← prod_div_distrib]
    refine prod_congr rfl (fun p hp => ?_)
    have hp0 : (p : ℚ) ≠ 0 := by
      have := (Nat.prime_of_mem_primeFactors hp).pos
      positivity
    push_cast
    field_simp
    ring
  rw [h1, ← Nat.cast_prod, ← Nat.cast_prod, prod2n hn,
    OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn0]
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
  push_cast
  field_simp

lemma qsplit {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ n.factorization 2) :
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
  have h := qid hn
  rw [← mul_prod_erase _ _ (two_mem hn.2.ne' ha)] at h
  push_cast at h
  exact h

lemma prodS_le (n : ℕ) :
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹) ≤
      ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
  have hS : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹) = ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    prod_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2.2, pow_one])
  rw [hS, ← prod_sdiff (S_sub n)]
  have h1 := one_le_prodQ n ((n.primeFactors.erase 2) \ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
  have h2 : (0 : ℚ) ≤ ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    prod_nonneg (fun p _ => by positivity)
  nlinarith

end Erdos1052R2Lin

open Finset Erdos1052R2Lin in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3.H1 := by
  intro n hn ha
  have hq := qsplit hn (by omega)
  refine ⟨hq, ?_⟩
  have h2a : (2 : ℚ) ^ 4 ≤ 2 ^ n.factorization 2 := pow_le_pow_right₀ (by norm_num) ha
  have ht : ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ (2 ^ 4)⁻¹ := inv_anti₀ (by norm_num) h2a
  have hX := one_le_prodQ n (n.primeFactors.erase 2)
  set X := ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)
  norm_num at ht
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (by linarith : (0 : ℚ) ≤ X)]
