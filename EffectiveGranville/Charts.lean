module

public import EffectiveGranville.Scale
import EffectiveGranville.RidoutFinite
import EffectiveRoth.Liouville
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.Linarith

/-! Changing projective charts in Granville's inequality and passing to real errors. -/

namespace EffectiveGranville.Descent
open Polynomial Real

variable {f : Polynomial ℤ} {d m : ℕ} {a q : ℤ}

private theorem reflect_degree {R : Type*} [Semiring R] {p : Polynomial R}
    (hp : p.natDegree ≤ d) : (reflect d p).natDegree ≤ d :=
  natDegree_reflect_le.trans (max_le le_rfl hp)

private theorem reflect_primitive (hf : f.IsPrimitive) (d : ℕ) : (reflect d f).IsPrimitive := by
  rintro c ⟨g, hg⟩
  refine hf c ⟨reflect d g, ?_⟩
  simpa only [reflect_reflect, reflect_C_mul] using congrArg (reflect d) hg

/-- A larger degree drop in the other chart would give a double zero at the origin. -/
private theorem reflect_gap {p : Polynomial ℚ} (hp : Squarefree p) (d : ℕ) :
    d ≤ (reflect d p).natDegree + 1 := by
  by_contra! h
  apply not_isUnit_X (hp X ?_)
  rw [← sq, X_pow_dvd_iff]
  intro i hi
  have hz := coeff_eq_zero_of_natDegree_lt
    (show (reflect d p).natDegree < d - i by omega)
  rwa [coeff_reflect, revAt_le (by omega), Nat.sub_sub_self (by omega)] at hz

/-- Reflect a square divisor back. Its reflection must be a unit by squarefreeness.
The original degree gap then leaves no room for even one factor of X in the divisor. -/
private theorem reflect_separable {p : Polynomial ℚ} (hp : p.Separable)
    (hd : p.natDegree ≤ d) (hg : d ≤ p.natDegree + 1) : (reflect d p).Separable := by
  apply PerfectField.separable_iff_squarefree.mpr
  rintro g ⟨r, he⟩
  have hne : g * g * r ≠ 0 := by rw [← he, Ne, reflect_eq_zero_iff]; exact hp.ne_zero
  have hgg : g * g ≠ 0 := left_ne_zero_of_mul hne
  have hgn : g ≠ 0 := left_ne_zero_of_mul hgg
  have hdeg := reflect_degree hd
  rw [he, natDegree_mul hgg (right_ne_zero_of_mul hne), natDegree_mul hgn hgn] at hdeg
  let k := d - (g.natDegree + g.natDegree)
  have hk : g.natDegree + g.natDegree + k = d := by unfold k; omega
  have hr : r.natDegree ≤ k := by unfold k; omega
  have hback : p = reflect g.natDegree g * reflect g.natDegree g * reflect k r := by
    calc
      p = reflect d (g * g * r) := by rw [← he, reflect_reflect]
      _ = _ := by
        rw [← hk, reflect_mul _ _ (natDegree_mul_le) hr, reflect_mul _ _ le_rfl le_rfl]
  have hu := hp.squarefree _ ⟨_, hback⟩
  have hb : p.natDegree ≤ k := by
    rw [hback]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_eq_zero_of_isUnit (hu.mul hu), zero_add]
    exact reflect_degree hr
  rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hgn]
  simp [show g.natDegree = 0 by omega]

private theorem reflect_height (f : Polynomial ℤ) (d : ℕ) : height (reflect d f) = height f := by
  rw [height, height, coeffNorm, coeffNorm, reflect_support,
    Finset.sum_image (revAt d).injective.injOn]
  simp only [coeff_reflect, revAt_invol]

private theorem reflect_eval (hd : f.natDegree ≤ d) (a q : ℤ) :
    homEval (reflect d f) d q a = homEval f d a q := by
  rw [homEval, homEval, reflect_support, Finset.sum_image (revAt d).injective.injOn]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := (le_natDegree_of_mem_supp _ hi).trans hd
  rw [coeff_reflect, revAt_invol, revAt_le h, Nat.sub_sub_self h, mul_right_comm]

private theorem neg_eval (hd : f.natDegree ≤ d) (a q : ℤ) :
    homEval f d (-a) (-q) = (-1)^d * homEval f d a q := by
  rw [homEval, homEval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := (le_natDegree_of_mem_supp _ hi).trans hd
  have hs : (-1 : ℤ)^d = (-1)^i * (-1)^(d-i) := by rw [← pow_add, Nat.add_sub_of_le h]
  rw [neg_eq_neg_one_mul a, neg_eq_neg_one_mul q, mul_pow, mul_pow, hs]
  ac_rfl

private theorem cutoff_product_pos (hp : f.IsPrimitive) (d m : ℕ) :
    0 < height f * granvilleCutoff d m :=
  mul_pos (zero_lt_one.trans_le (EffectiveRoth.height_one hp.ne_zero)) (exp_pos _)

private theorem log_rad_nonneg (n : ℕ) : 0 ≤ log (rad n) :=
  log_nonneg (by exact_mod_cast (show 1 ≤ rad n from Ridout.rad_pos n))

/-- The dominant coordinate can have either sign. Negating both coordinates
multiplies the value by a unit, preserving its radical. -/
private theorem dominant_denominator (h : Normalized) (hp : f.IsPrimitive)
    (hs : (f.map (Int.castRingHom ℚ)).Separable) (hf : f.natDegree ≤ d)
    (hg : d ≤ f.natDegree + 1) (hd : 3 ≤ d) (hm : 1 ≤ m)
    (ha : |a| ≤ |q|) (hc : IsCoprime a q) (hv : homEval f d a q ≠ 0)
    (hl : height f * granvilleCutoff d m < H a q) :
    (d:ℝ)*H a q - log (rad (homEval f d a q).natAbs) < (2+1/(m:ℝ)/2)*H a q := by
  have hH : H a q = log |(q:ℝ)| := by
    rw [H, max_eq_right (by exact_mod_cast ha)]
  rw [hH] at hl ⊢
  have hq : q ≠ 0 := by
    rintro rfl
    have : a = 0 := by simpa using ha
    subst a
    exact not_isCoprime_zero_zero hc
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · have hneg' : (q:ℝ) < 0 := by exact_mod_cast hneg
    rw [abs_of_neg hneg', ← Int.cast_neg] at hl ⊢
    rw [abs_of_neg hneg] at ha
    have he := neg_eval hf a q
    have hn : homEval f d (-a) (-q) ≠ 0 := by rw [he]; exact mul_ne_zero (by simp) hv
    have h' := h f d hp hs hf hg hd m hm (-a) (-q) (by rwa [abs_neg]) (neg_pos.mpr hneg)
      hc.neg_neg hn hl
    simpa only [he, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
      one_pow, one_mul] using h'
  · rw [abs_of_pos (by exact_mod_cast hpos : (0:ℝ) < q)] at hl ⊢
    rw [abs_of_pos hpos] at ha
    exact h f d hp hs hf hg hd m hm a q ha hpos hc hv hl

/-- Pass from the positive dominant denominator chart to all primitive pairs.
In degree two nonnegativity of the logarithmic radical suffices. -/
public theorem granville_of_normalized (h : Normalized) : GranvilleStrong := by
  intro f d hp hs hf hg hd m hm a q hc hv hl
  rcases hd.eq_or_lt with rfl | hd'
  · have hH := (cutoff_product_pos hp _ _).trans hl
    have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
    rw [Nat.cast_ofNat, add_mul]
    exact (sub_le_self _ (log_rad_nonneg _)).trans_lt (lt_add_of_pos_right _ (by positivity))
  rcases le_total |a| |q| with ha | hq
  · exact dominant_denominator h hp hs hf hg hd' hm ha hc hv hl
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hdmap := natDegree_map_eq_of_injective hinj (p := f)
  have hs' : ((reflect d f).map (Int.castRingHom ℚ)).Separable := by
    rw [← reflect_map]
    exact reflect_separable hs (by rwa [hdmap]) (by rwa [hdmap])
  have hg' := reflect_gap hs.squarefree d
  rw [reflect_map, natDegree_map_eq_of_injective hinj] at hg'
  have hH : H q a = H a q := by rw [H, H, max_comm]
  have he := reflect_eval hf a q
  have hr := dominant_denominator h (reflect_primitive hp d) hs' (reflect_degree hf) hg'
    hd' hm hq hc.symm (by rwa [he]) (by rwa [reflect_height, hH])
  rwa [hH, he] at hr

/-- Granville's bound above the cutoff, with a real error parameter. -/
public theorem granville_cutoff (h : GranvilleStrong) (f : Polynomial ℤ) (d : ℕ)
    (hp : f.IsPrimitive) (hs : (f.map (Int.castRingHom ℚ)).Separable)
    (hf : f.natDegree ≤ d) (hg : d ≤ f.natDegree + 1) (hd : 2 ≤ d)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) (a q : ℤ) (hc : IsCoprime a q)
    (hv : homEval f d a q ≠ 0) (hl : height f * granvilleCutoff d ⌈1 / ε⌉₊ < H a q) :
    (d:ℝ)*H a q - log (rad (homEval f d a q).natAbs) < (2+ε)*H a q := by
  have hm : 1 ≤ (⌈1 / ε⌉₊ : ℝ) :=
    ((le_div_iff₀ hε).mpr (by rwa [one_mul])).trans (Nat.le_ceil _)
  have hη : 1 / (⌈1 / ε⌉₊ : ℝ) ≤ ε := by
    rw [div_le_iff₀ (zero_lt_one.trans_le hm), mul_comm]
    exact (div_le_iff₀ hε).mp (Nat.le_ceil _)
  refine (h f d hp hs hf hg hd _ (by exact_mod_cast hm) a q hc hv hl).trans_le ?_
  exact mul_le_mul_of_nonneg_right (add_le_add_right (by linarith only [hη, hε]) _)
    ((cutoff_product_pos hp _ _).trans hl).le

private theorem height_nonneg (hc : IsCoprime a q) : 0 ≤ H a q := by
  apply log_nonneg
  by_cases ha : a = 0
  · have hq : q ≠ 0 := by rintro rfl; subst a; exact not_isCoprime_zero_zero hc
    exact le_max_of_le_right (by exact_mod_cast Int.one_le_abs hq)
  · exact le_max_of_le_left (by exact_mod_cast Int.one_le_abs ha)

/-- An additive bound valid at every height, including equality at the cutoff. -/
public theorem granville_additive (h : GranvilleStrong) (f : Polynomial ℤ) (d : ℕ)
    (hp : f.IsPrimitive) (hs : (f.map (Int.castRingHom ℚ)).Separable)
    (hf : f.natDegree ≤ d) (hg : d ≤ f.natDegree + 1) (hd : 2 ≤ d)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) (a q : ℤ) (hc : IsCoprime a q)
    (hv : homEval f d a q ≠ 0) :
    (d - 2 - ε : ℝ) * H a q <
      log (rad (homEval f d a q).natAbs) + d * height f * granvilleCutoff d ⌈1 / ε⌉₊ := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hpos := mul_pos hd' (cutoff_product_pos hp d ⌈1 / ε⌉₊)
  rcases lt_or_ge (height f * granvilleCutoff d ⌈1 / ε⌉₊) (H a q) with hl | hl
  · have hG := granville_cutoff h f d hp hs hf hg hd ε hε hε' a q hc hv hl
    linarith only [hG, hpos]
  have hr := log_rad_nonneg (homEval f d a q).natAbs
  rcases (height_nonneg hc).eq_or_lt with hzero | hH
  · rw [← hzero, mul_zero, mul_assoc]
    exact add_pos_of_nonneg_of_pos hr hpos
  have ht := mul_pos (show 0 < 2 + ε by positivity) hH
  linarith only [hr, ht, mul_le_mul_of_nonneg_left hl hd'.le]

end EffectiveGranville.Descent
