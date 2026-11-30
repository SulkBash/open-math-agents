import OMAStatements.S_mo_420260
import Mathlib

/-!
The statement is false as formalized, because `f` is only assumed continuous. Take
`f x = -|x| + x - 1 + |x - 1|`, which is `-|x|` for `x ≤ 1` and `x - 2` for `x ≥ 1`. It has a
strict local maximum at `a = 0` and a strict local minimum at `b = 1`. Take the perturbation
`h ≡ 0`.

Then `Perturbed f h e (x, y) = f x + f y` for every `e`. At a point `p` within `1/2` of `(0, 1)`,
the slice `t ↦ f t + f p.2` near `p.1` is `-|t|` plus a constant. Its derivative is `∓1` away from
`0`, and it is not differentiable at `0`. So the Fréchet derivative never exists and vanishes
there, and no saddle lies within `δ = 1/2` of `(0, 1)`.
-/

open Filter Topology

namespace OMA.P420260

/-- The counterexample profile: `-|x|` on `(-∞, 1]` and `x - 2` on `[1, ∞)`. -/
noncomputable def f (x : ℝ) : ℝ := -|x| + x - 1 + |x - 1|

lemma f_cont : Continuous f := by
  unfold f
  fun_prop

lemma f_left (x : ℝ) (hx : x ≤ 1) : f x = -|x| := by
  unfold f
  rw [abs_of_nonpos (by linarith : x - 1 ≤ 0)]
  ring

lemma f_pos (x : ℝ) (hx : 0 ≤ x) : f x = -1 + |x - 1| := by
  unfold f
  rw [abs_of_nonneg hx]
  ring

lemma peak_zero : OMA.S_mo_420260.StrictPeak f 0 := by
  refine ⟨1, one_pos, fun x hx0 hx1 => ?_⟩
  rw [sub_zero] at hx0 hx1
  have hx : x ≤ 1 := le_of_lt (lt_of_le_of_lt (le_abs_self x) hx1)
  rw [f_left x hx, f_left 0 zero_le_one, abs_zero, neg_zero]
  linarith

lemma peak_one : OMA.S_mo_420260.StrictPeak (fun t => -f t) 1 := by
  refine ⟨1, one_pos, fun x hx0 hx1 => ?_⟩
  have hx : 0 ≤ x := by
    have := neg_abs_le (x - 1)
    linarith
  show -f x < -f 1
  rw [f_pos x hx, f_pos 1 zero_le_one, sub_self, abs_zero]
  linarith

lemma no_deriv (x : ℝ) (hx : |x| < 1) : ¬ HasDerivAt f 0 x := by
  intro hf
  have heq : f =ᶠ[𝓝 x] fun t => -|t| := by
    filter_upwards [Iio_mem_nhds (lt_of_le_of_lt (le_abs_self x) hx)] with t ht
    exact f_left t (le_of_lt ht)
  have h0 : HasDerivAt (fun t : ℝ => -|t|) 0 x := hf.congr_of_eventuallyEq heq.symm
  have h1 : HasDerivAt (fun t : ℝ => |t|) 0 x := by
    simpa using h0.const_mul (-1)
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have heq2 : (fun t : ℝ => |t|) =ᶠ[𝓝 x] Neg.neg := by
      filter_upwards [Iio_mem_nhds hneg] with t ht
      exact abs_of_neg ht
    have := h1.unique ((hasDerivAt_neg x).congr_of_eventuallyEq heq2)
    norm_num at this
  · exact not_differentiableAt_abs_zero h1.differentiableAt
  · have heq2 : (fun t : ℝ => |t|) =ᶠ[𝓝 x] fun t => t := by
      filter_upwards [Ioi_mem_nhds hpos] with t ht
      exact abs_of_pos ht
    have := h1.unique ((hasDerivAt_id' (x := x)).congr_of_eventuallyEq heq2)
    norm_num at this

end OMA.P420260

open OMA.P420260 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420260.main) := by
  intro h
  obtain ⟨η, hη, H⟩ := h f 0 1 (fun _ _ => 0) f_cont peak_zero peak_one
    (fun _ => continuous_const) (fun d hd => ⟨1, one_pos, fun _ _ _ _ => by simpa using hd⟩)
    (1 / 2) (by norm_num)
  obtain ⟨p, hp, hs, -, -⟩ := H (η / 2) (by rw [abs_of_pos (by linarith)]; linarith)
    (by rw [abs_of_pos (by linarith)]; linarith)
  have hx : |p.1| < 1 := by
    have h1 : dist p.1 0 < 1 / 2 :=
      lt_of_le_of_lt (le_max_left _ _) (by rwa [Prod.dist_eq] at hp)
    rw [Real.dist_eq, sub_zero] at h1
    linarith
  have hcurve : HasDerivAt (fun t : ℝ => ((t, p.2) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id' (x := p.1)).prodMk (hasDerivAt_const p.1 p.2)
  have hd := hs.comp_hasDerivAt p.1 hcurve
  rw [zero_apply] at hd
  have hf : HasDerivAt f 0 p.1 := by
    have := hd.sub_const (f p.2)
    have e : (fun t => (OMA.S_mo_420260.Perturbed f (fun _ _ => 0) (η / 2) ∘
        fun t => ((t, p.2) : ℝ × ℝ)) t - f p.2) = f := by
      funext t
      simp [OMA.S_mo_420260.Perturbed]
    rwa [e] at this
  exact no_deriv p.1 hx hf
