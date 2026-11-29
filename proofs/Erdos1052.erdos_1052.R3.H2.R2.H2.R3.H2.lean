import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3

/-!
# Step Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H2

Take `2`-adic valuations in `∏_{p ∣ n} (1 + p ^ e_p) = 2 n`: the factors are nonzero, so
`∑_{p ∣ n} v₂(1 + p ^ e_p) = 1 + v₂(n)`. Dropping the term at `p = 2` keeps the sum at most `1 + v₂(n)`,
and every odd `p` contributes at least `1` (an odd `p ^ e` makes `1 + p ^ e` even).
-/

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R3
-- Credit: @SulkBash

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3.H2 := by
  intro n hn hprod
  have hn0 : n ≠ 0 := hn.ne'
  have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun p _ => by positivity
  have hfac : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      (2 * n).factorization 2 := by rw [hprod]
  rw [Nat.factorization_prod hne, Finset.sum_apply', Nat.factorization_mul (by norm_num) hn0,
    Finsupp.add_apply, Nat.prime_two.factorization_self] at hfac
  have hle : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ≤
      1 + n.factorization 2 := by
    rw [← hfac]
    exact Finset.sum_le_sum_of_subset (Finset.erase_subset 2 _)
  have hge : (n.primeFactors.erase 2).card ≤
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum (fun p hp => ?_)
    obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpf
    have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
    have hev : 2 ∣ 1 + p ^ n.factorization p := (odd_one.add_odd hodd).two_dvd
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp hev
  omega
