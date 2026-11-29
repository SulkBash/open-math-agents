import OMAStatements.S_mo_23867
import Mathlib

/-!
# MO 23867: `k ^ ω(N) ≤ N` when every prime factor of `N` is at least `k`

Each of the `ω(N)` distinct prime factors is at least `k`, so `k ^ ω(N)` is at most their product,
and the product of the distinct prime factors divides `N`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_23867.main := by
  intro N k hN hk
  calc k ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p := Finset.pow_card_le_prod _ _ _ hk
    _ ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
