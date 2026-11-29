import OMAStatements.S_oeis_a227553
import Mathlib

/-!
Write `Q(x, y, z) = x^2 - y^2 - z^2`. The substitution `u = x - y` turns `Q = 1` into
`u (u + 2y) = 1 + z^2` (`card_sub`).

* Modulo an odd prime `p`: for `u ≠ 0` there is exactly one `y` for each `z`, and for `u = 0` we need
  `z^2 = -1`, so `a(p) = p(p - 1) + p · #{z : z^2 = -1}` (`card_field`). That is `(p + 1) p` or
  `(p - 1) p` according as `p ≡ 1` or `3 (mod 4)`.
* Hensel (`hensel`): modulo `p^(s+1)` every solution modulo `p^s` has exactly `p^2` lifts. A lift is
  `t + p^s c` with `c ∈ F_p^3`, and the condition is one affine-linear equation over `F_p` whose
  linear part is `2 (x, -y, -z) ≠ 0`. Hence `a(p^s) = p^(2s - 2) a(p)`.
* Modulo `2^s`, `s ≥ 2`: modulo 4 the factor `u` must be odd. Then `2y = (1 + z^2 - u^2)/u` is
  solvable iff `z` is even, with two solutions, so `a(2^s) = 2 · 2^(s-1) · 2^(s-1)` (`card_two_pow`).
-/

namespace OMA.P227553

open Finset

/-- The quadratic form. -/
def Q {R : Type*} [CommRing R] (t : R × R × R) : R := t.1 ^ 2 - t.2.1 ^ 2 - t.2.2 ^ 2

/-- The number of solutions of `Q = 1` in a finite ring. -/
noncomputable def N (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] : ℕ :=
  (univ.filter (fun t : R × R × R => Q t = 1)).card

lemma a_eq (n : ℕ) [NeZero n] : OMA.S_oeis_a227553.a227553 n = N (ZMod n) := by
  unfold OMA.S_oeis_a227553.a227553 N Q
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The substitution `u = x - y`. -/
lemma card_sub (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] :
    N R = (univ.filter (fun t : R × R × R => t.1 * (t.1 + 2 * t.2.1) = 1 + t.2.2 ^ 2)).card := by
  unfold N
  apply Finset.card_bij' (fun t _ => (t.1 - t.2.1, t.2.1, t.2.2)) (fun t _ => (t.1 + t.2.1, t.2.1, t.2.2))
  all_goals intro t ht
  all_goals first
    | (have h := ht
       simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
         Finset.coe_filter] at h ⊢
       simp only [Q] at h ⊢
       linear_combination h)
    | simp

/-- Counting by summing over all coordinates. -/
lemma card_sum (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] (P : R → R → R → Prop)
    [∀ u y z, Decidable (P u y z)] :
    (univ.filter (fun t : R × R × R => P t.1 t.2.1 t.2.2)).card =
      ∑ u : R, ∑ z : R, ∑ y : R, if P u y z then 1 else 0 := by
  rw [card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]

section field

variable (p : ℕ) [Fact p.Prime]

lemma inner_field (hp2 : p ≠ 2) (u c : ZMod p) :
    (∑ y : ZMod p, if u * (u + 2 * y) = c then 1 else 0) =
      if u = 0 then (if c = 0 then p else 0) else 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    have hp := (Fact.out : p.Prime)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this
    exact hp2 this
  split_ifs with hu hc
  · subst hu hc; simp [ZMod.card]
  · subst hu
    apply Finset.sum_eq_zero; intro y _; rw [if_neg]; simpa [eq_comm] using hc
  · have key : ∀ y : ZMod p, (u * (u + 2 * y) = c) ↔ y = (c - u ^ 2) / (2 * u) := by
      intro y
      rw [eq_div_iff (mul_ne_zero h2 hu)]
      constructor <;> intro h <;> linear_combination h
    simp only [key, Finset.sum_ite_eq', mem_univ, if_true]

lemma card_field (hp2 : p ≠ 2) :
    N (ZMod p) = p * (p - 1) + p * (univ.filter (fun z : ZMod p => z ^ 2 = -1)).card := by
  rw [card_sub, card_sum (ZMod p) (fun u y z => u * (u + 2 * y) = 1 + z ^ 2)]
  simp only [inner_field p hp2]
  rw [Fintype.sum_eq_add_sum_compl (0 : ZMod p)]
  have h1 : ∀ u ∈ ({0}ᶜ : Finset (ZMod p)),
      (∑ z : ZMod p, if u = 0 then (if 1 + z ^ 2 = 0 then p else 0) else 1) = p := by
    intro u hu
    rw [mem_compl, mem_singleton] at hu
    simp [hu, ZMod.card]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_compl, Finset.card_singleton,
    ZMod.card, smul_eq_mul]
  have h2 : (∑ z : ZMod p, if (0 : ZMod p) = 0 then (if 1 + z ^ 2 = 0 then p else 0) else 1) =
      p * (univ.filter (fun z : ZMod p => z ^ 2 = -1)).card := by
    simp only [if_true]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 2
    ext z; simp only [mem_filter, mem_univ, true_and]
    constructor <;> intro h <;> linear_combination h
  rw [h2]; ring

lemma card_sqrt_neg_one (hp2 : p ≠ 2) :
    (univ.filter (fun z : ZMod p => z ^ 2 = -1)).card = if p % 4 = 1 then 2 else 0 := by
  have hp := (Fact.out : p.Prime)
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  split_ifs with h4
  · obtain ⟨i, hi'⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
    have hi : i ^ 2 = -1 := by rw [hi']; ring
    have hi0 : i ≠ 0 := by rintro rfl; simp at hi
    have hne : i ≠ -i := by
      intro h; apply h2
      have : 2 * i = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_right hi0
    have : univ.filter (fun z : ZMod p => z ^ 2 = -1) = {i, -i} := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro hz
        have : (z - i) * (z + i) = 0 := by linear_combination hz - hi
        rcases mul_eq_zero.mp this with h | h
        · left; linear_combination h
        · right; linear_combination h
      · rintro (rfl | rfl) <;> linear_combination hi
    rw [this, card_pair hne]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ hz
    have : IsSquare (-1 : ZMod p) := ⟨z, by rw [← hz]; ring⟩
    have h3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp this
    omega

end field

lemma Q_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : R × R × R) :
    f (Q t) = Q (f t.1, f t.2.1, f t.2.2) := by
  simp [Q, map_sub, map_pow]

/-- Ring isomorphisms preserve the count. -/
lemma N_congr {R S : Type*} [CommRing R] [Fintype R] [DecidableEq R] [CommRing S] [Fintype S]
    [DecidableEq S] (e : R ≃+* S) : N R = N S := by
  unfold N
  apply Finset.card_bij' (fun t _ => (e t.1, e t.2.1, e t.2.2))
    (fun t _ => (e.symm t.1, e.symm t.2.1, e.symm t.2.2))
  case hi =>
    intro t ht
    have h : Q t = 1 := by simpa using ht
    have hm := Q_map (e : R →+* S) t
    simp only [RingHom.coe_coe] at hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hm, h, map_one]
  case hj =>
    intro t ht
    have h : Q t = 1 := by simpa using ht
    have hm := Q_map (e.symm : S →+* R) t
    simp only [RingHom.coe_coe] at hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hm, h, map_one]
  all_goals intro t _; simp

section linear

variable {p : ℕ} [Fact p.Prime]

lemma sum_unique (α β : ZMod p) (hα : α ≠ 0) (k : ℕ) :
    (∑ y : ZMod p, if β + α * y = 0 then k else 0) = k := by
  have key : ∀ y : ZMod p, (β + α * y = 0) ↔ y = -β / α := by
    intro y
    rw [eq_div_iff hα]
    constructor <;> intro h <;> linear_combination h
  simp only [key, Finset.sum_ite_eq', mem_univ, if_true]

lemma sum_const_cond (P : Prop) [Decidable P] (k : ℕ) :
    (∑ _y : ZMod p, if P then k else 0) = if P then p * k else 0 := by
  split_ifs <;> simp [ZMod.card]

lemma lin_count (a b c d : ZMod p) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (univ.filter (fun x : ZMod p × ZMod p × ZMod p =>
      d + a * x.1 + b * x.2.1 + c * x.2.2 = 0)).card = p ^ 2 := by
  rw [card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  by_cases hc : c ≠ 0
  · simp only [sum_unique c _ hc, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    ring
  have hc0 : c = 0 := by simpa using hc
  subst hc0
  simp only [zero_mul, add_zero, sum_const_cond, mul_one]
  by_cases hb : b ≠ 0
  · simp only [sum_unique b _ hb, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    ring
  have hb0 : b = 0 := by simpa using hb
  subst hb0
  have ha : a ≠ 0 := by tauto
  simp only [zero_mul, add_zero, sum_const_cond, sum_unique a d ha]
  ring

end linear

section hensel

variable (p : ℕ) [hpf : Fact p.Prime] (s : ℕ)

/-- Reduction modulo `p^s`. -/
abbrev red : ZMod (p ^ (s + 1)) →+* ZMod (p ^ s) :=
  ZMod.castHom (pow_dvd_pow p (Nat.le_succ s)) (ZMod (p ^ s))

/-- Reduction modulo `p`. -/
abbrev redF : ZMod (p ^ (s + 1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero s)) (ZMod p)

instance : NeZero (p ^ s) := ⟨pow_ne_zero _ hpf.out.ne_zero⟩

omit hpf in
lemma emb_congr (m m' : ℕ) (h : m % p = m' % p) :
    ((p ^ s * m : ℕ) : ZMod (p ^ (s + 1))) = ((p ^ s * m' : ℕ) : ZMod (p ^ (s + 1))) := by
  rw [ZMod.natCast_eq_natCast_iff', pow_succ, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, h]

/-- The kernel of `red` as the image of `F_p`. -/
def emb : ZMod p →+ ZMod (p ^ (s + 1)) where
  toFun c := ((p ^ s * c.val : ℕ) : ZMod (p ^ (s + 1)))
  map_zero' := by simp
  map_add' c d := by
    rw [ZMod.val_add, emb_congr p s _ (c.val + d.val) (Nat.mod_mod _ _), mul_add, Nat.cast_add]

lemma emb_apply (c : ZMod p) : emb p s c = ((p ^ s * c.val : ℕ) : ZMod (p ^ (s + 1))) := rfl

lemma emb_mul (c : ZMod p) (r : ZMod (p ^ (s + 1))) :
    emb p s c * r = emb p s (c * redF p s r) := by
  rw [emb_apply, emb_apply]
  conv_lhs => rw [← ZMod.natCast_zmod_val r]
  rw [← Nat.cast_mul, mul_assoc]
  apply emb_congr
  have hr : (redF p s r).val = r.val % p := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [ZMod.val_mul, Nat.mod_mod, hr, Nat.mul_mod, Nat.mul_mod c.val (r.val % p), Nat.mod_mod]

lemma emb_mul_emb (hs : 1 ≤ s) (c d : ZMod p) : emb p s c * emb p s d = 0 := by
  rw [emb_apply, emb_apply, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  have : p ^ (s + 1) ∣ p ^ s * p ^ s := by
    rw [← pow_add]; exact pow_dvd_pow p (by omega)
  exact this.trans ⟨c.val * d.val, by ring⟩

lemma emb_inj : Function.Injective (emb p s) := by
  intro c d h
  rw [emb_apply, emb_apply, ZMod.natCast_eq_natCast_iff'] at h
  have hp := hpf.out.pos
  have hc : p ^ s * c.val < p ^ (s + 1) := by
    rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt c) (pow_pos hp s)
  have hd : p ^ s * d.val < p ^ (s + 1) := by
    rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt d) (pow_pos hp s)
  rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd] at h
  exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left (pow_pos hp s) h)

lemma red_emb (c : ZMod p) : red p s (emb p s c) = 0 := by
  rw [emb_apply, map_natCast, ZMod.natCast_eq_zero_iff]
  exact dvd_mul_right _ _

lemma redF_emb (hs : 1 ≤ s) (c : ZMod p) : redF p s (emb p s c) = 0 := by
  rw [emb_apply, map_natCast, ZMod.natCast_eq_zero_iff]
  exact (dvd_pow_self p (by omega)).trans (dvd_mul_right _ _)

lemma ker_emb (t : ZMod (p ^ (s + 1))) (ht : red p s t = 0) : ∃ c, t = emb p s c := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at ht
  obtain ⟨m, hm⟩ := ht
  have hp := hpf.out.pos
  have hlt : m < p := by
    have := ZMod.val_lt t
    rw [hm, pow_succ] at this
    exact (Nat.mul_lt_mul_left (pow_pos hp s)).mp this
  refine ⟨(m : ZMod p), ?_⟩
  rw [emb_apply, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ← hm, ZMod.natCast_zmod_val]

lemma red_lift (a : ZMod (p ^ s)) : red p s ((a.val : ℕ) : ZMod (p ^ (s + 1))) = a := by
  rw [map_natCast, ZMod.natCast_zmod_val]

lemma fiber_card (hp2 : p ≠ 2) (hs : 1 ≤ s) (t0 : ZMod (p ^ s) × ZMod (p ^ s) × ZMod (p ^ s))
    (ht0 : Q t0 = 1) :
    (univ.filter (fun t : ZMod (p ^ (s + 1)) × ZMod (p ^ (s + 1)) × ZMod (p ^ (s + 1)) =>
      Q t = 1 ∧ (red p s t.1, red p s t.2.1, red p s t.2.2) = t0)).card = p ^ 2 := by
  set x0 : ZMod (p ^ (s + 1)) := ((t0.1.val : ℕ) : ZMod (p ^ (s + 1)))
  set y0 : ZMod (p ^ (s + 1)) := ((t0.2.1.val : ℕ) : ZMod (p ^ (s + 1)))
  set z0 : ZMod (p ^ (s + 1)) := ((t0.2.2.val : ℕ) : ZMod (p ^ (s + 1)))
  have hx0 : red p s x0 = t0.1 := red_lift p s _
  have hy0 : red p s y0 = t0.2.1 := red_lift p s _
  have hz0 : red p s z0 = t0.2.2 := red_lift p s _
  have hQT : red p s (Q (x0, y0, z0) - 1) = 0 := by
    rw [map_sub, map_one, Q_map, hx0, hy0, hz0, ht0, sub_self]
  obtain ⟨κ, hκ⟩ := ker_emb p s _ hQT
  set v1 := redF p s x0
  set v2 := redF p s y0
  set v3 := redF p s z0
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hpf.out Nat.prime_two).mp this)
  -- the lifts
  let G : ZMod p × ZMod p × ZMod p → ZMod (p ^ (s + 1)) × ZMod (p ^ (s + 1)) × ZMod (p ^ (s + 1)) :=
    fun c => (x0 + emb p s c.1, y0 + emb p s c.2.1, z0 + emb p s c.2.2)
  have key : ∀ c : ZMod p × ZMod p × ZMod p, Q (G c) - 1 =
      emb p s (κ + 2 * v1 * c.1 - 2 * v2 * c.2.1 - 2 * v3 * c.2.2) := by
    intro c
    have e1 := emb_mul p s c.1 (2 * x0)
    have e2 := emb_mul p s c.2.1 (2 * y0)
    have e3 := emb_mul p s c.2.2 (2 * z0)
    have s1 := emb_mul_emb p s hs c.1 c.1
    have s2 := emb_mul_emb p s hs c.2.1 c.2.1
    have s3 := emb_mul_emb p s hs c.2.2 c.2.2
    rw [map_mul (redF p s), map_ofNat (redF p s)] at e1 e2 e3
    simp only [map_sub, map_add]
    rw [← hκ, show 2 * v1 * c.1 = c.1 * (2 * v1) by ring, show 2 * v2 * c.2.1 = c.2.1 * (2 * v2) by ring,
      show 2 * v3 * c.2.2 = c.2.2 * (2 * v3) by ring, ← e1, ← e2, ← e3]
    simp only [G, Q]
    linear_combination s1 - s2 - s3
  have hG : Function.Injective G := by
    intro c d h
    simp only [G, Prod.mk.injEq, add_right_inj] at h
    obtain ⟨h1, h2', h3⟩ := h
    exact Prod.ext (emb_inj p s h1) (Prod.ext (emb_inj p s h2') (emb_inj p s h3))
  have hset : univ.filter (fun t : ZMod (p ^ (s + 1)) × ZMod (p ^ (s + 1)) × ZMod (p ^ (s + 1)) =>
      Q t = 1 ∧ (red p s t.1, red p s t.2.1, red p s t.2.2) = t0) =
      (univ.filter (fun c : ZMod p × ZMod p × ZMod p =>
        κ + 2 * v1 * c.1 + (-(2 * v2)) * c.2.1 + (-(2 * v3)) * c.2.2 = 0)).image G := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hQ, hr⟩
      have hr1 : red p s (t.1 - x0) = 0 := by
        rw [map_sub, hx0, ← congrArg Prod.fst hr]; simp
      have hr2 : red p s (t.2.1 - y0) = 0 := by
        rw [map_sub, hy0, ← congrArg (fun q => q.2.1) hr]; simp
      have hr3 : red p s (t.2.2 - z0) = 0 := by
        rw [map_sub, hz0, ← congrArg (fun q => q.2.2) hr]; simp
      obtain ⟨c1, hc1⟩ := ker_emb p s _ hr1
      obtain ⟨c2, hc2⟩ := ker_emb p s _ hr2
      obtain ⟨c3, hc3⟩ := ker_emb p s _ hr3
      have hGt : G (c1, c2, c3) = t := by
        simp only [G]
        ext
        · simp only; rw [← hc1]; ring
        · simp only; rw [← hc2]; ring
        · simp only; rw [← hc3]; ring
      refine ⟨(c1, c2, c3), ?_, hGt⟩
      have := key (c1, c2, c3)
      rw [hGt, hQ, sub_self] at this
      have := emb_inj p s (this.symm.trans (map_zero (emb p s)).symm)
      simp only at this ⊢
      linear_combination this
    · rintro ⟨c, hc, rfl⟩
      constructor
      · have := key c
        have hc' : κ + 2 * v1 * c.1 - 2 * v2 * c.2.1 - 2 * v3 * c.2.2 = 0 := by
          linear_combination hc
        rw [hc', map_zero] at this
        exact sub_eq_zero.mp this
      · simp only [G, map_add, red_emb, add_zero, hx0, hy0, hz0]
  rw [hset, Finset.card_image_of_injective _ hG]
  apply lin_count
  have hQF : v1 ^ 2 - v2 ^ 2 - v3 ^ 2 = 1 := by
    have := congrArg (redF p s) hκ
    rw [map_sub, map_one, Q_map, redF_emb p s hs] at this
    simp only [Q] at this
    linear_combination this
  by_contra hall
  push_neg at hall
  obtain ⟨ha, hb, hc⟩ := hall
  have : v1 = 0 := (mul_eq_zero.mp ha).resolve_left h2
  have : v2 = 0 := by
    have := neg_eq_zero.mp hb
    exact (mul_eq_zero.mp this).resolve_left h2
  have : v3 = 0 := by
    have := neg_eq_zero.mp hc
    exact (mul_eq_zero.mp this).resolve_left h2
  simp_all

lemma hensel (hp2 : p ≠ 2) (hs : 1 ≤ s) :
    N (ZMod (p ^ (s + 1))) = p ^ 2 * N (ZMod (p ^ s)) := by
  unfold N
  have hmap : ∀ t ∈ univ.filter (fun t : ZMod (p ^ (s + 1)) × ZMod (p ^ (s + 1)) × ZMod (p ^ (s + 1)) =>
      Q t = 1), (red p s t.1, red p s t.2.1, red p s t.2.2) ∈
      univ.filter (fun t0 : ZMod (p ^ s) × ZMod (p ^ s) × ZMod (p ^ s) => Q t0 = 1) := by
    intro t ht
    have h : Q t = 1 := by simpa using ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Q_map, h, map_one]
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  have hf : ∀ t0 ∈ univ.filter (fun t0 : ZMod (p ^ s) × ZMod (p ^ s) × ZMod (p ^ s) => Q t0 = 1),
      ((univ.filter (fun t : ZMod (p ^ (s + 1)) × ZMod (p ^ (s + 1)) × ZMod (p ^ (s + 1)) =>
        Q t = 1)).filter (fun a => (red p s a.1, red p s a.2.1, red p s a.2.2) = t0)).card =
        p ^ 2 := by
    intro t0 ht0
    rw [Finset.filter_filter]
    exact fiber_card p s hp2 hs t0 (by simpa using ht0)
  rw [Finset.sum_congr rfl hf, Finset.sum_const, smul_eq_mul, mul_comm]

end hensel

section two

variable (s : ℕ)

instance : NeZero (2 ^ s) := ⟨pow_ne_zero _ two_ne_zero⟩

/-- Parity in `ZMod (2^s)`. -/
abbrev r2 (hs : 1 ≤ s) : ZMod (2 ^ s) →+* ZMod 2 :=
  ZMod.castHom (dvd_pow_self 2 (by omega : s ≠ 0)) (ZMod 2)

lemma r2_eq_zero_iff (hs : 1 ≤ s) (x : ZMod (2 ^ s)) : r2 s hs x = 0 ↔ x.val % 2 = 0 := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  omega

lemma card_parity (hs : 1 ≤ s) (b : ZMod 2) :
    (univ.filter (fun x : ZMod (2 ^ s) => r2 s hs x = b)).card = 2 ^ (s - 1) := by
  have hswap : (univ.filter (fun x : ZMod (2 ^ s) => r2 s hs x = 0)).card =
      (univ.filter (fun x : ZMod (2 ^ s) => r2 s hs x = 1)).card := by
    apply Finset.card_bij' (fun x _ => x + 1) (fun x _ => x - 1)
    all_goals intro x hx
    all_goals simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    all_goals first
      | (rw [map_add, map_one, hx]; decide)
      | (rw [map_sub, map_one, hx]; decide)
      | ring
  have htot : (univ.filter (fun x : ZMod (2 ^ s) => r2 s hs x = 0)).card +
      (univ.filter (fun x : ZMod (2 ^ s) => r2 s hs x = 1)).card = 2 ^ s := by
    rw [← Finset.card_union_of_disjoint]
    · have : univ.filter (fun x : ZMod (2 ^ s) => r2 s hs x = 0) ∪
          univ.filter (fun x : ZMod (2 ^ s) => r2 s hs x = 1) = univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        generalize r2 s hs x = y
        revert y; decide
      rw [this, Finset.card_univ, ZMod.card]
    · rw [Finset.disjoint_filter]; intro x _ h; rw [h]; decide
  have h2 : 2 ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  fin_cases b
  · show (univ.filter (fun x : ZMod (2 ^ s) => r2 s hs x = 0)).card = _
    omega
  · show (univ.filter (fun x : ZMod (2 ^ s) => r2 s hs x = 1)).card = _
    omega

/-- `2 w = 0` only for `w = 0` and `w = 2^(s-1)`. -/
lemma zmod2_cases (a : ZMod 2) (h : a ≠ 0) : a = 1 := by revert a; decide

/-- `2 w = 0` only for `w = 0` and `w = 2^(s-1)`. -/
lemma two_mul_eq_zero (hs : 1 ≤ s) (w : ZMod (2 ^ s)) (hw : 2 * w = 0) :
    w = 0 ∨ w = ((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)) := by
  rcases Nat.lt_or_ge s 2 with hs1 | hs2
  · obtain rfl : s = 1 := by omega
    revert w; decide
  have hv := congrArg ZMod.val hw
  rw [ZMod.val_mul, ZMod.val_zero] at hv
  have h2v : (2 : ZMod (2 ^ s)).val = 2 := by
    rw [show (2 : ZMod (2 ^ s)) = ((2 : ℕ) : ZMod (2 ^ s)) by norm_num, ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (by
      calc 2 < 4 := by norm_num
        _ = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs2)
  rw [h2v] at hv
  have hlt := ZMod.val_lt w
  have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hv
  have hk' : w.val = 2 ^ (s - 1) * k := by
    have h3 : 2 ^ s * k = 2 * (2 ^ (s - 1) * k) := by rw [hpow, mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (hk.trans h3)
  have hk1 : k < 2 := by
    have : 2 ^ (s - 1) * k < 2 ^ (s - 1) * 2 := by
      rw [← hk', mul_comm (2 ^ (s - 1)) 2, ← hpow]; exact hlt
    exact Nat.lt_of_mul_lt_mul_left this
  interval_cases k
  · left; rw [← ZMod.natCast_zmod_val w, hk']; simp
  · right; rw [← ZMod.natCast_zmod_val w, hk', mul_one]

lemma count_half (hs : 1 ≤ s) (r : ZMod (2 ^ s)) :
    (∑ y : ZMod (2 ^ s), if 2 * y = r then 1 else 0) = if r2 s hs r = 0 then 2 else 0 := by
  split_ifs with hr
  · rw [r2_eq_zero_iff] at hr
    set y0 : ZMod (2 ^ s) := ((r.val / 2 : ℕ) : ZMod (2 ^ s))
    set h : ZMod (2 ^ s) := ((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s))
    have hy0 : 2 * y0 = r := by
      rw [show (2 : ZMod (2 ^ s)) = ((2 : ℕ) : ZMod (2 ^ s)) by norm_num, ← Nat.cast_mul,
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hr), ZMod.natCast_zmod_val]
    have hh : 2 * h = 0 := by
      rw [show (2 : ZMod (2 ^ s)) = ((2 : ℕ) : ZMod (2 ^ s)) by norm_num, ← Nat.cast_mul,
        ← pow_succ', show s - 1 + 1 = s by omega, ZMod.natCast_self]
    have hh0 : h ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have := Nat.le_of_dvd (pow_pos (by norm_num) _) h0
      have : 2 ^ (s - 1) < 2 ^ s := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    have hne : y0 ≠ y0 + h := by
      intro e; apply hh0; linear_combination -e
    have hset : univ.filter (fun y : ZMod (2 ^ s) => 2 * y = r) = {y0, y0 + h} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hy
        rcases two_mul_eq_zero s hs (y - y0) (by linear_combination hy - hy0) with e | e
        · left; linear_combination e
        · right; linear_combination e
      · rintro (rfl | rfl)
        · exact hy0
        · linear_combination hy0 + hh
    rw [← Finset.sum_filter, Finset.sum_const, hset, Finset.card_pair hne, smul_eq_mul, mul_one]
  · apply Finset.sum_eq_zero
    intro y _
    rw [if_neg]
    intro hy
    apply hr
    rw [← hy, map_mul, map_ofNat, show (2 : ZMod 2) = 0 from rfl, zero_mul]

lemma card_two_pow (hs : 2 ≤ s) : N (ZMod (2 ^ s)) = 2 ^ (2 * s - 1) := by
  have hs1 : 1 ≤ s := by omega
  rw [card_sub, card_sum (ZMod (2 ^ s)) (fun u y z => u * (u + 2 * y) = 1 + z ^ 2)]
  have h4 : (4 : ℕ) ∣ 2 ^ s := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 hs
  let r4 : ZMod (2 ^ s) →+* ZMod 4 := ZMod.castHom h4 (ZMod 4)
  have hr4 : ∀ x : ZMod (2 ^ s), r2 s hs1 x = 0 ↔ (r4 x).val % 2 = 0 := by
    intro x
    rw [r2_eq_zero_iff]
    have : (r4 x).val = x.val % 4 := by
      simp only [r4, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
    rw [this]; omega
  have inner : ∀ u z : ZMod (2 ^ s),
      (∑ y : ZMod (2 ^ s), if u * (u + 2 * y) = 1 + z ^ 2 then 1 else 0) =
        if r2 s hs1 u = 0 then 0 else (if r2 s hs1 z = 0 then 2 else 0) := by
    intro u z
    split_ifs with hu hz
    · apply Finset.sum_eq_zero
      intro y _
      rw [if_neg]
      intro h
      have := congrArg r4 h
      simp only [map_mul, map_add, map_pow, map_one, map_ofNat] at this
      have hu4 := (hr4 u).mp hu
      revert this hu4
      generalize r4 u = a; generalize r4 y = b; generalize r4 z = c
      revert a b c
      decide
    · -- u odd, z even
      have hu1 : r2 s hs1 u = 1 := zmod2_cases _ hu
      have huu : IsUnit u := by
        rw [← ZMod.natCast_zmod_val u, ZMod.isUnit_iff_coprime]
        have : u.val % 2 = 1 := by
          have := (r2_eq_zero_iff s hs1 u).not.mp hu; omega
        exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr this))
      obtain ⟨v, rfl⟩ := huu
      have hvv : (↑v : ZMod (2 ^ s)) * ↑v⁻¹ = 1 := Units.mul_inv v
      have key : ∀ y : ZMod (2 ^ s), (↑v * (↑v + 2 * y) = 1 + z ^ 2) ↔
          2 * y = (1 + z ^ 2) * ↑v⁻¹ - ↑v := by
        intro y
        constructor
        · intro h; linear_combination (↑v⁻¹ : ZMod (2 ^ s)) * h + (-(↑v + 2 * y)) * hvv
        · intro h; linear_combination (↑v : ZMod (2 ^ s)) * h + (1 + z ^ 2) * hvv
      simp only [key]
      rw [count_half s hs1, if_pos]
      rw [map_sub, map_mul, map_add, map_one, map_pow, hz, hu1]
      have : r2 s hs1 ↑v⁻¹ = 1 := by
        have h1 : r2 s hs1 ↑v * r2 s hs1 ↑v⁻¹ = 1 := by
          rw [← map_mul, Units.mul_inv, map_one]
        rw [hu1, one_mul] at h1; exact h1
      rw [this]; decide
    · -- u odd, z odd
      have hu1 : r2 s hs1 u = 1 := zmod2_cases _ hu
      have hz1 : r2 s hs1 z = 1 := zmod2_cases _ hz
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg]
      intro h
      have := congrArg (r2 s hs1) h
      simp only [map_mul, map_add, map_pow, map_one, map_ofNat, hu1, hz1] at this
      revert this
      generalize r2 s hs1 y = b
      revert b
      decide
  simp only [inner]
  have hz : ∀ u : ZMod (2 ^ s), (∑ z : ZMod (2 ^ s), if r2 s hs1 u = 0 then 0 else
      (if r2 s hs1 z = 0 then 2 else 0)) = if r2 s hs1 u = 0 then 0 else 2 * 2 ^ (s - 1) := by
    intro u
    split_ifs with hu
    · simp
    · rw [← Finset.sum_filter, Finset.sum_const, card_parity s hs1 0, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl (fun u _ => hz u), Finset.sum_ite, Finset.sum_const_zero, zero_add,
    Finset.sum_const, smul_eq_mul]
  have hodd : (univ.filter (fun u : ZMod (2 ^ s) => ¬ r2 s hs1 u = 0)) =
      univ.filter (fun u : ZMod (2 ^ s) => r2 s hs1 u = 1) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize r2 s hs1 u = a
    revert a; decide
  rw [hodd, card_parity s hs1 1, ← mul_assoc, ← pow_succ, ← pow_add]
  congr 1; omega

end two

lemma N_pow (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (s : ℕ) (hs : 1 ≤ s) :
    N (ZMod (p ^ s)) = p ^ (2 * (s - 1)) * N (ZMod p) := by
  induction s, hs using Nat.le_induction with
  | base => rw [N_congr (ZMod.ringEquivCongr (pow_one p))]; simp
  | succ k hk ih =>
    rw [hensel p k hp2 hk, ih, ← mul_assoc, ← pow_add]
    congr 2; omega

end OMA.P227553

open OMA.P227553 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227553.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [a_eq]; unfold N Q; decide
  · intro s hs; rw [a_eq, card_two_pow s hs]
  · intro p s hp hs hp4
    have := Fact.mk hp
    have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp4
    rw [a_eq, N_pow p hp2 s hs, card_field p hp2, card_sqrt_neg_one p hp2, if_pos hp4]
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    have h1 : p * (p - 1) + p * 2 = p * (p + 1) := by
      rw [← mul_add]; congr 1; have := hp.one_lt; omega
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show k + 1 - 1 = k by omega, h1]
    ring
  · intro p s hp hs hp4
    have := Fact.mk hp
    have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp4
    rw [a_eq, N_pow p hp2 s hs, card_field p hp2, card_sqrt_neg_one p hp2, if_neg (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show k + 1 - 1 = k by omega]
    ring
