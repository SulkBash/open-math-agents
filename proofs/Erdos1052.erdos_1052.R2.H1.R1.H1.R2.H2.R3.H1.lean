import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R3

/-!
# Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R3.H1

Distinct prime powers are pairwise coprime, and `gcd (a b) Q = gcd a Q * gcd b Q` for coprime `a, b`; induct over `R`.
-/

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R3
-- Credit: @SulkBash


namespace Erdos1052GcdMul

open Finset

lemma gcd_prod (f : ℕ → ℕ) (Q : ℕ) :
    ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      Nat.gcd (∏ p ∈ s, p ^ f p) Q = ∏ p ∈ s, Nat.gcd (p ^ f p) Q := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s ha ih =>
    intro hs
    rw [prod_insert ha, prod_insert ha, ← ih (fun p hp => hs p (mem_insert_of_mem hp))]
    have hcop : Nat.Coprime (a ^ f a) (∏ p ∈ s, p ^ f p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      apply Nat.coprime_pow_primes _ _ (hs a (mem_insert_self a s)) (hs p (mem_insert_of_mem hp))
      intro h
      exact ha (h ▸ hp)
    rw [Nat.gcd_comm, Nat.Coprime.gcd_mul Q hcop, Nat.gcd_comm Q, Nat.gcd_comm Q]

end Erdos1052GcdMul

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R3.H1 := by
  intro n Q
  dsimp only
  exact Erdos1052GcdMul.gcd_prod (fun p => n.factorization p) Q _
    (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
