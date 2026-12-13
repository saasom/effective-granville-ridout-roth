module

public import EffectiveGranville.ArchRoots
import Mathlib.Tactic.Linarith

/-! A sufficiently close root is real, and all other distances have bounded logarithmic cost. -/

noncomputable section
namespace EffectiveGranville.Arch
open Polynomial Real Finset
open scoped ComplexConjugate

variable {f : Polynomial ℤ} {d : ℕ}

public theorem hom_eq (hdeg : f.natDegree ≤ d) (a q : ℤ) (hq : 0 < q) :
    (homEval f d a q : ℝ) = (q : ℝ)^d * aeval ((a : ℝ)/q) f := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [homEval, aeval_def, eval₂_eq_sum, Polynomial.sum_def, mul_sum]
  push_cast
  refine sum_congr rfl fun i hi => ?_
  have hp : (q : ℝ)^d = (q : ℝ)^(d-i) * (q : ℝ)^i := by
    rw [← pow_add, Nat.sub_add_cancel ((le_natDegree_of_mem_supp _ hi).trans hdeg)]
  rw [div_pow, hp]
  change _ = _ * ((f.coeff i : ℝ) * _)
  field_simp

private theorem far_prod {s : Finset ℂ} {t : ℝ} {x : ℝ}
    (ht : 0 ≤ t) (hc : s.card ≤ d)
    (hfar : ∀ z ∈ s, exp (-t) ≤ ‖(x : ℂ) - z‖) :
    exp (-(d*t)) ≤ ∏ z ∈ s, ‖(x : ℂ) - z‖ := by
  calc
    _ ≤ exp (s.card * (-t)) := by
      rw [mul_neg, exp_le_exp]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) ht)
    _ = ∏ _ ∈ s, exp (-t) := by rw [prod_const, exp_nat_mul]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => (exp_pos _).le) hfar

private theorem conj_root {z : ℂ} (hz : aeval z f = 0) : aeval (conj z) f = 0 := by
  change aeval ((Complex.conjAe.restrictScalars ℤ) z) f = 0
  rw [aeval_algHom_apply, hz, map_zero]

public theorem contact_distance (hf : f ≠ 0)
    (hs : (f.map (Int.castRingHom ℚ)).Separable) (hdeg : f.natDegree ≤ d)
    {x : ℝ} (hx : aeval x f ≠ 0) :
    -log |aeval x f| ≤ d * (sepCost d (height f) + height f) ∨
    ∃ α : ℝ, aeval α f = 0 ∧ 0 < |x - α| ∧ |x - α| ≤ 1 ∧
      -log |aeval x f| ≤ -log |x - α| + d * (sepCost d (height f) + height f) := by
  obtain ⟨s, he, hc, hr, hprod⟩ := roots_spec hs
  let t := sepCost d (height f) + height f
  have hh : 1 ≤ height f := EffectiveRoth.height_one hf
  have hh' : 0 ≤ height f := zero_le_one.trans hh
  have ht : 0 ≤ t := by unfold t sepCost; positivity
  have hd : s.card ≤ d := hc.le.trans hdeg
  have hp : ∏ z ∈ s, ‖(x : ℂ) - z‖ ≤ |aeval x f| := by
    rw [hprod]
    exact le_mul_of_one_le_left (prod_nonneg fun _ _ => norm_nonneg _) (EffectiveRoth.leading_one hf)
  by_cases h : ∀ z ∈ s, exp (-t) ≤ ‖(x : ℂ) - z‖
  · left
    have hl := log_le_log (exp_pos _) ((far_prod ht hd h).trans hp)
    rw [log_exp] at hl
    change -log _ ≤ d * t
    linarith
  push Not at h
  obtain ⟨z, hz, hz'⟩ := h
  have unique (w : ℂ) (hw : w ∈ s) (hclose : ‖(x : ℂ) - w‖ < exp (-t)) : w = z := by
    by_contra hne
    have hl := separation hf hs he hd hr hdeg hw hz hne
    have hb := twice_le (-t) (height f) hh
    rw [show -t + height f = -sepCost d (height f) by unfold t; ring] at hb
    have ht' := norm_sub_le ((x : ℂ) - z) ((x : ℂ) - w)
    rw [sub_sub_sub_cancel_left] at ht'
    exact (lt_irrefl _) (lt_of_le_of_lt (hb.trans (hl.trans ht')) (add_lt_add hz' hclose))
  have hzre : (z.re : ℂ) = z := by
    apply Complex.conj_eq_iff_re.mp
    apply unique _ ((hr _).mpr (conj_root ((hr _).mp hz)))
    simpa only [map_sub, Complex.conj_ofReal] using
      ((Complex.norm_conj ((x : ℂ) - z)).trans_lt hz')
  have hα : aeval z.re f = 0 := by
    apply Complex.ofReal_injective
    change algebraMap ℝ ℂ (aeval z.re f) = _
    rw [← aeval_algebraMap_apply, Complex.ofReal_zero]
    exact (show aeval (z.re : ℂ) f = 0 by rw [hzre]; exact (hr _).mp hz)
  have heq : ‖(x : ℂ) - z‖ = |x - z.re| := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hzre]
  have hpos : 0 < |x - z.re| := abs_pos.mpr (sub_ne_zero.mpr (fun e => hx (e.symm ▸ hα)))
  rw [heq] at hz'
  refine Or.inr ⟨z.re, hα, hpos, hz'.le.trans (exp_le_one_iff.mpr (neg_nonpos.mpr ht)), ?_⟩
  have hf' : ∀ w ∈ s.erase z, exp (-t) ≤ ‖(x : ℂ) - w‖ := by
    intro w hw
    exact le_of_not_gt fun hw' => (mem_erase.mp hw).1 (unique w (mem_of_mem_erase hw) hw')
  rw [← mul_prod_erase s _ hz, heq] at hp
  have hl := log_le_log (mul_pos hpos (exp_pos _))
    ((mul_le_mul_of_nonneg_left (far_prod ht (card_erase_le.trans hd) hf') hpos.le).trans hp)
  rw [log_mul hpos.ne' (exp_pos _).ne', log_exp] at hl
  change -log _ ≤ -log _ + d * t
  linarith

end EffectiveGranville.Arch
