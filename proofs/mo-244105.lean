import OMAStatements.S_mo_244105
import Mathlib

/-!
Disproof of MathOverflow 244105 as stated: in infinite dimensions a bijective analytic map
between open sets need not have an analytic (even continuous) inverse.

Work in the complex Banach space `G = ℕ →ᵇ ℂ` of bounded sequences. Let `S` be the right shift,
`(S x) 0 = 0` and `(S x) (n + 1) = x n`, a continuous linear map with `‖S x‖ ≤ ‖x‖`, and let `c` be
the constant sequence `10`. Put `U₁ = {x | ‖x - c‖ < 1, (x - c) 0 ≠ 0}`, `U₂ = ball 0 1`,
`U = U₁ ∪ U₂` and `V = ball 0 1`. Let `f x = x - c` near `U₁` and `f x = S x` otherwise. Then `f`
is analytic on the open set `U` and maps `U` bijectively onto `V`: `U₁` goes onto the part of
the ball with `y 0 ≠ 0`, and `U₂` goes onto the part with `y 0 = 0` (use the left shift). An
analytic inverse `g` on `V` would be continuous with values in `U ⊆ ball c 1 ∪ ball 0 1`, two
disjoint open sets that both meet `g '' V`. That contradicts the connectedness of the ball `V`.
-/

open OMA.S_mo_244105
open Metric

namespace OMA.P244105

/-- Bounded complex sequences. -/
abbrev G : Type := BoundedContinuousFunction ℕ ℂ

lemma norm_eval_le (x : G) (n : ℕ) : ‖x n‖ ≤ ‖x‖ := x.norm_coe_le_norm n

lemma cont_eval0 : Continuous (fun x : G => x 0) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun x y => ?_)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have := (x - y).norm_coe_le_norm 0
  simpa using this

/-- The shifted sequence `(0, x 0, x 1, …)`. -/
noncomputable def sh (x : G) : ℕ → ℂ := fun n => Nat.casesOn n 0 (fun k => x k)

lemma norm_sh_le (x : G) (n : ℕ) : ‖sh x n‖ ≤ ‖x‖ := by
  cases n with
  | zero => simp [sh]
  | succ k => exact norm_eval_le x k

lemma bdd_of_le (u : ℕ → ℂ) (C : ℝ) (hu : ∀ n, ‖u n‖ ≤ C) :
    ∀ m n : ℕ, dist (u m) (u n) ≤ 2 * C := fun m n => by
  rw [dist_eq_norm]
  calc ‖u m - u n‖ ≤ ‖u m‖ + ‖u n‖ := norm_sub_le _ _
    _ ≤ 2 * C := by linarith [hu m, hu n]

noncomputable def S0 (x : G) : G :=
  BoundedContinuousFunction.mkOfDiscrete (sh x) (2 * ‖x‖) (bdd_of_le _ _ (norm_sh_le x))

lemma S0_apply (x : G) (n : ℕ) : S0 x n = sh x n := rfl

lemma norm_S0_le (x : G) : ‖S0 x‖ ≤ ‖x‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg x)).2 fun n => norm_sh_le x n

/-- The right shift as a continuous linear map. -/
noncomputable def S : G →L[ℂ] G :=
  LinearMap.mkContinuous
    { toFun := S0
      map_add' := fun x y => by
        ext n; cases n <;> simp [S0_apply, sh]
      map_smul' := fun a x => by
        ext n; cases n <;> simp [S0_apply, sh] }
    1 (fun x => by simpa using norm_S0_le x)

lemma S_apply (x : G) (n : ℕ) : S x n = sh x n := rfl

lemma norm_S_le (x : G) : ‖S x‖ ≤ ‖x‖ := norm_S0_le x

lemma S_zero_coord (x : G) : S x 0 = 0 := rfl

lemma S_inj : Function.Injective S := by
  intro x y h
  ext n
  have := congrArg (fun z : G => z (n + 1)) h
  simpa [S_apply, sh] using this

/-- The left-shifted sequence `(y 1, y 2, …)`. -/
noncomputable def L (y : G) : G :=
  BoundedContinuousFunction.mkOfDiscrete (fun n => y (n + 1)) (2 * ‖y‖)
    (bdd_of_le _ _ (fun n => norm_eval_le y (n + 1)))

lemma norm_L_le (y : G) : ‖L y‖ ≤ ‖y‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg y)).2 fun n => norm_eval_le y (n + 1)

lemma S_L (y : G) (hy : y 0 = 0) : S (L y) = y := by
  ext n
  cases n with
  | zero => rw [S_apply]; simp [sh, hy]
  | succ k => rfl

/-- The far-away centre. -/
noncomputable def c : G := BoundedContinuousFunction.const ℕ (10 : ℂ)

lemma norm_c : (10 : ℝ) ≤ ‖c‖ := by
  simp [c]

lemma disj {x : G} (h1 : ‖x - c‖ < 1) (h2 : ‖x‖ < 1) : False := by
  have : ‖c‖ ≤ ‖x - c‖ + ‖x‖ := by
    calc ‖c‖ = ‖x - (x - c)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖x‖ + ‖x - c‖ := norm_sub_le _ _
      _ = ‖x - c‖ + ‖x‖ := add_comm _ _
  linarith [norm_c]

def U1 : Set G := {x | ‖x - c‖ < 1} ∩ {x | (x - c) 0 ≠ 0}

def U : Set G := U1 ∪ ball 0 1

noncomputable def f (x : G) : G := if ‖x - c‖ < 1 then x - c else S x

lemma isOpen_near : IsOpen {x : G | ‖x - c‖ < 1} :=
  isOpen_lt (continuous_id.sub continuous_const).norm continuous_const

lemma isOpen_U : IsOpen U := by
  refine IsOpen.union (isOpen_near.inter ?_) isOpen_ball
  exact isOpen_ne_fun (cont_eval0.comp (continuous_id.sub continuous_const)) continuous_const

lemma f_near {x : G} (h : ‖x - c‖ < 1) : f x = x - c := if_pos h

lemma f_ball {x : G} (h : ‖x‖ < 1) : f x = S x := if_neg fun h' => disj h' h

lemma analytic_f : AnalyticOnNhd ℂ f U := by
  intro x hx
  rcases hx with ⟨hx1, -⟩ | hx2
  · have hev : (fun z : G => z - c) =ᶠ[nhds x] f :=
      Filter.eventually_of_mem (isOpen_near.mem_nhds hx1) fun z hz => (f_near hz).symm
    exact (analyticAt_id.sub analyticAt_const).congr hev
  · have hx2' : x ∈ ball (0 : G) 1 := hx2
    have hev : (fun z : G => S z) =ᶠ[nhds x] f :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx2') fun z hz =>
        (f_ball (mem_ball_zero_iff.mp hz)).symm
    exact (S.analyticAt x).congr hev

lemma bij_f : Set.BijOn f U (ball 0 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x (⟨hx1, -⟩ | hx2)
    · rw [f_near hx1, mem_ball_zero_iff]; exact hx1
    · have hx2' := mem_ball_zero_iff.mp hx2
      rw [f_ball hx2', mem_ball_zero_iff]
      exact lt_of_le_of_lt (norm_S_le x) hx2'
  · rintro x (⟨hx1, hx0⟩ | hx2) y (⟨hy1, hy0⟩ | hy2) hxy
    · rw [f_near hx1, f_near hy1] at hxy
      exact sub_left_injective hxy
    · rw [f_near hx1, f_ball (mem_ball_zero_iff.mp hy2)] at hxy
      exact absurd (congrArg (fun z : G => z 0) hxy) hx0
    · rw [f_ball (mem_ball_zero_iff.mp hx2), f_near hy1] at hxy
      exact absurd (congrArg (fun z : G => z 0) hxy).symm hy0
    · rw [f_ball (mem_ball_zero_iff.mp hx2), f_ball (mem_ball_zero_iff.mp hy2)] at hxy
      exact S_inj hxy
  · intro y hy
    have hy' := mem_ball_zero_iff.mp hy
    by_cases h0 : y 0 = 0
    · have hL : ‖L y‖ < 1 := lt_of_le_of_lt (norm_L_le y) hy'
      refine ⟨L y, Or.inr (mem_ball_zero_iff.mpr hL), ?_⟩
      rw [f_ball hL, S_L y h0]
    · have h1 : ‖(y + c) - c‖ < 1 := by rw [add_sub_cancel_right]; exact hy'
      refine ⟨y + c, Or.inl ⟨h1, ?_⟩, ?_⟩
      · show ((y + c) - c) 0 ≠ 0
        rw [add_sub_cancel_right]; exact h0
      · rw [f_near h1, add_sub_cancel_right]

end OMA.P244105

open OMA.P244105 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244105.main) := by
  intro h
  obtain ⟨g, hg, hgf⟩ := h G G U (ball 0 1) f isOpen_U isOpen_ball analytic_f bij_f
  have hgc : ContinuousOn g (ball 0 1) := hg.continuousOn
  have hgU : ∀ y ∈ ball (0 : G) 1, g y ∈ U := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := bij_f.surjOn hy
    rw [hgf x hx]; exact hx
  -- a point sent near `c`
  set y₁ : G := BoundedContinuousFunction.const ℕ ((1 / 2 : ℝ) : ℂ) with hy₁
  have hy₁n : ‖y₁‖ < 1 := by
    rw [hy₁, BoundedContinuousFunction.norm_const_eq]; norm_num
  have hy₁0 : y₁ 0 ≠ 0 := by simp [hy₁]
  have h1 : ‖(y₁ + c) - c‖ < 1 := by rw [add_sub_cancel_right]; exact hy₁n
  have hU1 : y₁ + c ∈ U := Or.inl ⟨h1, by
    show ((y₁ + c) - c) 0 ≠ 0
    rw [add_sub_cancel_right]; exact hy₁0⟩
  have hg1 : g y₁ = y₁ + c := by
    have := hgf (y₁ + c) hU1
    rwa [f_near h1, add_sub_cancel_right] at this
  -- the origin is sent to itself
  have hU0 : (0 : G) ∈ U := Or.inr (mem_ball_self one_pos)
  have hg0 : g 0 = 0 := by
    have := hgf 0 hU0
    rwa [f_ball (by simp), map_zero] at this
  have hconn : IsPreconnected (ball (0 : G) 1) := (convex_ball 0 1).isPreconnected
  obtain ⟨y, -, ⟨-, hya⟩, ⟨-, hyb⟩⟩ := hconn _ _
    (hgc.isOpen_inter_preimage isOpen_ball isOpen_near)
    (hgc.isOpen_inter_preimage isOpen_ball (isOpen_ball (x := (0 : G)) (ε := 1)))
    (fun y hy => by
      rcases hgU y hy with ⟨hy1, -⟩ | hy2
      · exact Or.inl ⟨hy, hy1⟩
      · exact Or.inr ⟨hy, hy2⟩)
    ⟨y₁, mem_ball_zero_iff.mpr hy₁n, mem_ball_zero_iff.mpr hy₁n, by
      show ‖g y₁ - c‖ < 1
      rw [hg1]; exact h1⟩
    ⟨0, mem_ball_self one_pos, mem_ball_self one_pos, by
      show g 0 ∈ ball (0 : G) 1
      rw [hg0]; exact mem_ball_self one_pos⟩
  exact disj hya (mem_ball_zero_iff.mp hyb)
