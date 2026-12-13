module

public import EffectiveGranville.Statement
import EffectiveGranville.RidoutForms
import EffectiveGranville.RidoutEstimates
import EffectiveRoth.Liouville
import Mathlib.Tactic.Linarith

/-! Roth and Ridout as consequences of the strong radical inequality.

The Roth application uses the original form. For Ridout we adjoin XY,
so the radical of the new form sees both coordinate valuations. -/

namespace EffectiveGranville
open Real Polynomial

namespace Ridout

variable {f g : Polynomial ℤ} {α ε P s : ℝ} {a q : ℤ} {D : ℕ}

private theorem log_rad_upper (hd : 2 ≤ f.natDegree) (hα : aeval α f = 0)
    (hq : 0 < q) (hP : 0 ≤ P) (hx : |α - (a : ℝ)/q| ≤ 1)
    (hbad : |α - (a : ℝ)/q| * P ≤ exp (log q * (-2-ε))) {n : ℕ}
    (hr : (rad n : ℝ) ≤ (q : ℝ)^D * |aeval ((a : ℝ)/q) f| * P * exp (2 * height f + s)) :
    log (rad n) ≤ D * log q + log q * (-2-ε) +
      3 * f.natDegree * height f + (2 * height f + s) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hu : |aeval ((a : ℝ)/q) f| ≤
      |α - (a : ℝ)/q| * exp (3 * f.natDegree * height f) :=
    EffectiveRoth.eval_upper hd hα hx
  apply (log_le_iff_le_exp (Nat.cast_pos.mpr (rad_pos n))).mpr
  calc
    _ ≤ _ := hr
    _ ≤ (q : ℝ)^D * (|α - (a : ℝ)/q| * exp (3 * f.natDegree * height f)) *
        P * exp (2 * height f + s) := by gcongr
    _ = (q : ℝ)^D * (|α - (a : ℝ)/q| * P) * exp (3 * f.natDegree * height f) *
        exp (2 * height f + s) := by ring
    _ ≤ (q : ℝ)^D * exp (log q * (-2-ε)) * exp (3 * f.natDegree * height f) *
        exp (2 * height f + s) := by gcongr
    _ = _ := by rw [exp_add _ (2 * height f + s), exp_add, exp_add, exp_add, exp_nat_mul, exp_log hq']

/-- The common real argument, with the degree and radical of the form
used in the application of Granville specified separately. -/
private theorem exclude (h : GranvilleStrong)
    (hd : 2 ≤ f.natDegree) (hα : aeval α f = 0)
    (hp : g.IsPrimitive) (hsep : (g.map (Int.castRingHom ℚ)).Separable)
    (hdeg : g.natDegree ≤ D) (hdeg' : D ≤ g.natDegree + 1)
    (hdD : f.natDegree ≤ D) (heq : height g = height f)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hq : 0 < q) (hc : IsCoprime a q)
    (hne : homEval g D a q ≠ 0) (hs : 0 ≤ s) (hP : 0 ≤ P)
    (hC : (height f + s) * granvilleCutoff D ⌈1/ε⌉₊ < log q)
    (hx : |α - (a : ℝ)/q| ≤ 1) (hbad : |α - (a : ℝ)/q| * P ≤ exp (log q * (-2-ε)))
    (hr : (rad (homEval g D a q).natAbs : ℝ) ≤
      (q : ℝ)^D * |aeval ((a : ℝ)/q) f| * P * exp (2 * height f + s)) : False := by
  have hD := hd.trans hdD
  have hf : f ≠ 0 := by intro he; simp [he] at hd
  have hh : 0 ≤ height f := zero_le_one.trans (EffectiveRoth.height_one hf)
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hH : log q ≤ H a q := log_le_log hq' ((le_abs_self _).trans (le_max_right _ _))
  have hm : 1 ≤ ⌈1/ε⌉₊ := Nat.ceil_pos.mpr (one_div_pos.mpr hε)
  have hη : 1 / (⌈1/ε⌉₊ : ℝ) ≤ ε :=
    (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr (by
      rw [mul_comm]
      exact (div_le_iff₀ hε).mp (Nat.le_ceil _))
  have hG := h g D hp hsep hdeg hdeg' hD _ hm a q hc hne (by
    rw [heq]
    exact ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hs)
      (exp_pos _).le).trans_lt hC).trans_le hH)
  have hH' := (real_bounds hf hα hq hx).2
  have hH0 : 0 ≤ H a q := (log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))).trans hH
  have hR := log_rad_upper hd hα hq hP hx hbad hr
  have hgap := margin hD hf hs hε hC
  have hdegree : (f.natDegree : ℝ) ≤ D := by exact_mod_cast hdD
  linarith only [hh, hG, hgap, hR, mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg (α := ℝ) D),
    mul_le_mul_of_nonneg_right hdegree hh, mul_le_mul_of_nonneg_right hη hH0,
    mul_le_mul_of_nonneg_left hH' hε.le, mul_le_mul_of_nonneg_right hε' hh, hH']

end Ridout

open Ridout

/-- Effective Roth with the original degree in the EV cutoff. -/
public theorem roth_of_granville (h : GranvilleStrong) : RothStatement := by
  intro f hp hi hd α hα ε hε hε' a q hq hc hC
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hi' := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp).mp hi
  have hv := hom_ne hd hi' a hq
  rw [rpow_def_of_pos hq']
  by_contra! hbad
  have hL : 0 ≤ log q := log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have hx := hbad.trans (exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos hL (by linarith)))
  refine exclude h hd hα hp hi'.separable le_rfl (Nat.le_succ _) le_rfl rfl hε hε'
    hq hc hv (s := 0) le_rfl (P := 1) zero_le_one (by simpa only [add_zero] using hC)
    hx (by simpa only [mul_one] using hbad) ?_
  have hu := Nat.le_of_dvd (Int.natAbs_pos.mpr hv) (Nat.prod_primeFactors_dvd _)
  have hh : 1 ≤ height f := EffectiveRoth.height_one hp.ne_zero
  rw [mul_one, add_zero, ← hom_abs f a hq]
  exact (Nat.cast_le.mpr hu).trans (le_mul_of_one_le_right (by positivity)
    (one_le_exp_iff.mpr (by linarith)))

/-- Effective Ridout for the coordinate targets, with the EV cutoff
at the degree of the form obtained by adjoining XY. -/
public theorem ridout_of_granville (h : GranvilleStrong) : RidoutStatement := by
  intro f hp hi hd α hα S hS ε hε hε' a q ha hq hc hC
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hi' := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp).mp hi
  have hv := hom_ne hd hi' a hq
  have he := hom_with_axes hp.ne_zero a hq
  have hne := he.trans_ne (mul_ne_zero (mul_ne_zero ha hq.ne') hv)
  have hs := logSum_nonneg hS
  have hD : 2 ≤ f.natDegree + 2 := by omega
  have hgap := margin hD hp.ne_zero hs hε hC
  have hh : 1 ≤ height f := EffectiveRoth.height_one hp.ne_zero
  have hL : 2 * height f < ε * log q := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (f.natDegree + 2)]
  let P := ∏ p ∈ S, ((padicNorm p (a : ℚ) * padicNorm p (q : ℚ) : ℚ) : ℝ)
  have hP : 0 ≤ P := Finset.prod_nonneg fun p _ =>
    Rat.cast_nonneg.mpr (mul_nonneg (padicNorm.nonneg _) (padicNorm.nonneg _))
  obtain ⟨hl, hu⟩ := coordinate_bounds hS ha hq
  rw [rpow_def_of_pos hq']
  by_contra! hbad
  have hx := near hp.ne_zero hα hq hL hl hbad
  have hb := (real_bounds hp.ne_zero hα hq hx).1
  refine exclude h hd hα (hp.mul monic_X.isPrimitive) (separable_with_axes hd hi')
    (by rw [natDegree_mul_X hp.ne_zero]; omega) (by rw [natDegree_mul_X hp.ne_zero])
    (by omega) (height_with_axes f) hε hε' hq hc hne hs hP hC hx hbad ?_
  rw [he, Int.natAbs_mul]
  calc
    _ ≤ (rad (a*q).natAbs : ℝ) * (homEval f f.natDegree a q).natAbs := by
      exact_mod_cast rad_mul_le _ _ (Int.natAbs_ne_zero.mpr hv)
    _ ≤ (|(a : ℝ)| * q * P * exp (logSum S)) * (homEval f f.natDegree a q).natAbs :=
      mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)
    _ ≤ (exp (2 * height f) * q * q * P * exp (logSum S)) *
        (homEval f f.natDegree a q).natAbs := by gcongr
    _ = _ := by rw [hom_abs f a hq, exp_add, pow_add]; ring

end EffectiveGranville
