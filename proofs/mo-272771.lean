import OMAStatements.S_mo_272771
import Mathlib

/-! Proof. For `k = 0` take `g x = 2^(-x)`. For `k ≥ 1` let `γ = log 2 / k`, `b = 3k` and
`g x = c ((x + b) e^(-γ x))^k = c (x + b)^k 2^(-x)` with `c = 1 / ((6k)^k 3^k k!)`.
The inner function `u x = (x + b) e^(-γ x)` has `u'' = γ (γ (x + b) - 2) e^(-γ x) ≥ 0` on `[0, ∞)`
because `γ b = 3 log 2 > 2`; it is nonnegative there, so `u^k` and `g` are convex.
Since `x^k ≤ (x + b)^k`, `c 2^(-x) x^k ≤ g x` for `x ≥ 0`. Finally `c (n + 3k)^k ≤ ∑_{i ≤ k} C(n, i)`:
for `n < 3k` the left side is at most `1 ≤ C(n, 0)`, and for `n ≥ 3k` we have
`n + 3k ≤ 3 (n + 1 - k)` and `(n + 1 - k)^k ≤ k! C(n, k)`. -/

namespace OMA.P_mo_272771
open Real Set Filter Finset

lemma hlin (a x : ℝ) : HasDerivAt (fun x : ℝ => -(a * x)) (-a) x := by
  have := ((hasDerivAt_id' x).const_mul a).neg
  rw [mul_one] at this
  exact this

lemma convex_u (γ b : ℝ) (hγ : 0 ≤ γ) (hb : 2 ≤ γ * b) :
    ConvexOn ℝ (Ici 0) (fun x => (x + b) * exp (-(γ * x))) := by
  have h1 : ∀ x, HasDerivAt (fun x => (x + b) * exp (-(γ * x)))
      ((1 - γ * (x + b)) * exp (-(γ * x))) x := by
    intro x
    have := ((hasDerivAt_id' x).add_const b).mul (hlin γ x).exp
    convert this using 1
    all_goals first | rfl | ring
  have h2 : ∀ x, HasDerivAt (fun x => (1 - γ * (x + b)) * exp (-(γ * x)))
      (γ * (γ * (x + b) - 2) * exp (-(γ * x))) x := by
    intro x
    have := ((((hasDerivAt_id' x).add_const b).const_mul γ).const_sub 1).mul (hlin γ x).exp
    convert this using 1
    all_goals first | rfl | ring
  have hd : deriv (fun x => (x + b) * exp (-(γ * x))) =
      fun x => (1 - γ * (x + b)) * exp (-(γ * x)) :=
    funext fun x => (h1 x).deriv
  apply convexOn_of_deriv2_nonneg' (convex_Ici 0)
  · exact fun x _ => (h1 x).differentiableAt.differentiableWithinAt
  · rw [hd]; exact fun x _ => (h2 x).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : (0 : ℝ) ≤ x := hx
    show 0 ≤ deriv (deriv (fun x => (x + b) * exp (-(γ * x)))) x
    rw [hd, (h2 x).deriv]
    have : 0 ≤ γ * (x + b) - 2 := by nlinarith [mul_nonneg hγ hx']
    exact mul_nonneg (mul_nonneg hγ this) (exp_pos _).le

lemma convex_e (a : ℝ) : ConvexOn ℝ (Ici 0) (fun x => exp (-(a * x))) := by
  have h1 : ∀ x, HasDerivAt (fun x => exp (-(a * x))) (-a * exp (-(a * x))) x := by
    intro x
    have := (hlin a x).exp
    convert this using 1
    all_goals first | rfl | ring
  have h2 : ∀ x, HasDerivAt (fun x => -a * exp (-(a * x))) (a ^ 2 * exp (-(a * x))) x := by
    intro x
    have := (h1 x).const_mul (-a)
    convert this using 1
    all_goals first | rfl | ring
  have hd : deriv (fun x => exp (-(a * x))) = fun x => -a * exp (-(a * x)) :=
    funext fun x => (h1 x).deriv
  apply convexOn_of_deriv2_nonneg' (convex_Ici 0)
  · exact fun x _ => (h1 x).differentiableAt.differentiableWithinAt
  · rw [hd]; exact fun x _ => (h2 x).differentiableAt.differentiableWithinAt
  · intro x _
    show 0 ≤ deriv (deriv (fun x => exp (-(a * x)))) x
    rw [hd, (h2 x).deriv]
    positivity

lemma two_rpow_neg (x : ℝ) : (2 : ℝ) ^ (-x) = exp (-(log 2 * x)) := by
  rw [rpow_def_of_pos two_pos]; congr 1; ring

theorem result : type_of% @OMA.S_mo_272771.main := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨fun x => exp (-(log 2 * x)), convex_e (log 2), fun n => ?_, ?_⟩
    · show exp (-(log 2 * n)) ≤ (2 : ℝ) ^ (-(n : ℝ)) * ∑ i ∈ range (0 + 1), (n.choose i : ℝ)
      rw [two_rpow_neg]; simp
    · refine ⟨1, one_pos, Eventually.of_forall fun x => ?_⟩
      show 1 * ((2 : ℝ) ^ (-x) * x ^ 0) ≤ exp (-(log 2 * x))
      rw [two_rpow_neg, pow_zero, mul_one, one_mul]
  · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    set γ : ℝ := log 2 / k with hγdef
    set b : ℝ := 3 * k with hbdef
    have hb0 : 0 ≤ b := by positivity
    set D : ℝ := (6 * k) ^ k * (3 ^ k * (k.factorial : ℝ)) with hD
    have hDpos : 0 < D := by positivity
    set c : ℝ := 1 / D with hc
    have hcpos : 0 < c := by positivity
    have hγ : 0 ≤ γ := div_nonneg (log_nonneg one_le_two) hk'.le
    have hγb : 2 ≤ γ * b := by
      have : γ * b = 3 * log 2 := by rw [hγdef, hbdef]; field_simp
      rw [this]; linarith [log_two_gt_d9]
    have hid : ∀ x : ℝ, ((x + b) * exp (-(γ * x))) ^ k = (x + b) ^ k * exp (-(log 2 * x)) := by
      intro x
      rw [mul_pow, ← exp_nat_mul]
      congr 2
      rw [hγdef]; field_simp
    refine ⟨fun x => c * ((x + b) * exp (-(γ * x))) ^ k, ?_, fun n => ?_, ?_⟩
    · have hcv := (convex_u γ b hγ hγb).pow
        (fun x hx => mul_nonneg (by have : (0 : ℝ) ≤ x := hx; positivity) (exp_pos _).le) k
      have := hcv.smul hcpos.le
      simpa only [Pi.pow_apply, smul_eq_mul] using this
    · -- the lower bound at the integers
      set S : ℝ := ∑ i ∈ range (k + 1), (n.choose i : ℝ) with hS
      have hS1 : 1 ≤ S := by
        have := single_le_sum (f := fun i => (n.choose i : ℝ)) (fun i _ => by positivity)
          (mem_range.mpr (Nat.succ_pos k))
        simpa using this
      have hSk : (n.choose k : ℝ) ≤ S :=
        single_le_sum (f := fun i => (n.choose i : ℝ)) (fun i _ => by positivity)
          (mem_range.mpr (Nat.lt_succ_self k))
      have h3 : (1 : ℝ) ≤ 3 ^ k * (k.factorial : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
          (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k))
      have h6 : (1 : ℝ) ≤ (6 * k) ^ k := one_le_pow₀ (by linarith)
      have key : ((n : ℝ) + b) ^ k ≤ D * S := by
        rcases lt_or_ge n (3 * k) with hn | hn
        · have hnr : (n : ℝ) + b ≤ 6 * k := by
            rw [hbdef]; have : (n : ℝ) < 3 * k := by exact_mod_cast hn
            linarith
          calc ((n : ℝ) + b) ^ k ≤ (6 * k) ^ k := pow_le_pow_left₀ (by positivity) hnr k
            _ = (6 * k) ^ k * 1 * 1 := by ring
            _ ≤ D * S := by rw [hD]; gcongr
        · have hnk : k ≤ n + 1 := by omega
          have hcast : ((n + 1 - k : ℕ) : ℝ) = n + 1 - k := by
            rw [Nat.cast_sub hnk]; push_cast; ring
          have hnr : (n : ℝ) + b ≤ 3 * ((n + 1 - k : ℕ) : ℝ) := by
            rw [hcast, hbdef]; have : (3 * k : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          have hch := Nat.pow_le_choose (α := ℝ) k n
          rw [div_le_iff₀ (by positivity)] at hch
          calc ((n : ℝ) + b) ^ k ≤ (3 * ((n + 1 - k : ℕ) : ℝ)) ^ k :=
                pow_le_pow_left₀ (by positivity) hnr k
            _ = 3 ^ k * ((n + 1 - k : ℕ) : ℝ) ^ k := by rw [mul_pow]
            _ ≤ 3 ^ k * ((n.choose k : ℝ) * k.factorial) := by gcongr
            _ ≤ 3 ^ k * (S * k.factorial) := by gcongr
            _ = 1 * (3 ^ k * k.factorial) * S := by ring
            _ ≤ D * S := by rw [hD]; gcongr
      show c * (((n : ℝ) + b) * exp (-(γ * n))) ^ k ≤ (2 : ℝ) ^ (-(n : ℝ)) * S
      rw [hid, two_rpow_neg, hc]
      have hcS : 1 / D * ((n : ℝ) + b) ^ k ≤ S := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hDpos]; linarith
      calc 1 / D * (((n : ℝ) + b) ^ k * exp (-(log 2 * n)))
          = (1 / D * ((n : ℝ) + b) ^ k) * exp (-(log 2 * n)) := by ring
        _ ≤ S * exp (-(log 2 * n)) := by gcongr
        _ = exp (-(log 2 * n)) * S := by ring
    · refine ⟨c, hcpos, ?_⟩
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      show c * ((2 : ℝ) ^ (-x) * x ^ k) ≤ c * ((x + b) * exp (-(γ * x))) ^ k
      rw [hid, two_rpow_neg]
      have : x ^ k ≤ (x + b) ^ k := pow_le_pow_left₀ hx (by linarith) k
      have he := (exp_pos (-(log 2 * x))).le
      calc c * (exp (-(log 2 * x)) * x ^ k) ≤ c * (exp (-(log 2 * x)) * (x + b) ^ k) := by
            gcongr
        _ = c * ((x + b) ^ k * exp (-(log 2 * x))) := by ring

end OMA.P_mo_272771

theorem OMA.solution : type_of% @OMA.S_mo_272771.main := OMA.P_mo_272771.result
