import Mathlib

/-!
# A105596: the signed self-convolution of A105595

Source: https://oeis.org/A105596 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @SulkBash.

Entry (Paul Barry, Apr 14 2005), offset 0:
a(n) = Sum_{k=0..n} A105595(k)*(-1)^k*A105595(n-k) (interpolated zeros suppressed).
Data: 1, 5, 13, 17, 25, 25, 33, 21, 9, -15, -23, -3, -11, -31, -47, ...
Comment: Conjecture : a(2n)=1 mod 4 for all n, a(2n+1)=0 for all n.

Formalization notes:
* `T` and `A105595` are copied verbatim from the merged statement statements/oeis-a105595.lean:
  A105594 is T(n, k) = mod(Sum_{j=0..n} abs(mu(binomial(n, j)))*mod(binomial(j, k), 2), 2), with
  mu the Moebius function `ArithmeticFunction.moebius` and mod the remainder `Int.emod`, and
  A105595(n) = Sum_{k=0..n} T(n, k), computed in ℤ.
* `c m` is the sum Sum_{k=0..m} A105595(k)*(-1)^k*A105595(m-k) of the name, before the
  interpolated zeros are suppressed; the entry is `a n = c (2 n)` (c(0..2) = 1, 0, 5 and
  a(0..1) = 1, 5).
* The comment speaks of the sequence with its interpolated zeros (otherwise a(2n+1)=0 would
  contradict the data, a(1) = 5), that is of `c`: c(2n) = 1 mod 4 and c(2n+1) = 0 for all n.
  In terms of the entry itself the first clause says that every term a(n) is 1 mod 4.
* `main` states both clauses, with `%` the remainder `Int.emod` (so `x % 4 = 1` is x = 1 mod 4).
-/

namespace OMA.S_oeis_a105596

/-- A105594: T(n, k) = (Sum_{j=0..n} |mu(binomial(n, j))| * (binomial(j, k) mod 2)) mod 2. -/
def T (n k : ℕ) : ℤ :=
  (∑ j ∈ Finset.range (n + 1),
    |ArithmeticFunction.moebius (n.choose j)| * ((j.choose k : ℤ) % 2)) % 2

/-- A105595: the row sums of A105594. -/
def A105595 (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), T n k

/-- Sum_{k=0..m} A105595(k)*(-1)^k*A105595(m-k), with the interpolated zeros. -/
def c (m : ℕ) : ℤ := ∑ k ∈ Finset.range (m + 1), A105595 k * (-1) ^ k * A105595 (m - k)

/-- A105596: the sequence `c` with its interpolated zeros suppressed. -/
def a (n : ℕ) : ℤ := c (2 * n)

/-- Barry's conjecture: c(2n) = 1 mod 4 and c(2n+1) = 0 for all n. -/
theorem main : (∀ n : ℕ, c (2 * n) % 4 = 1) ∧ (∀ n : ℕ, c (2 * n + 1) = 0) := by
  sorry

end OMA.S_oeis_a105596
