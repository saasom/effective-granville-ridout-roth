module

public import EffectiveRoth.Statement
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! Archimedean bounds and the elementary separation estimate. -/

public section
namespace EffectiveRoth
open Real Polynomial Finset
variable {f : Polynomial ℤ}

theorem coeffNorm_nonneg (f : Polynomial ℤ) : 0 ≤ coeffNorm f :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem coeff_le_norm (f : Polynomial ℤ) (i : ℕ) : |(f.coeff i : ℝ)| ≤ coeffNorm f := by
  by_cases h : i ∈ f.support
  · exact single_le_sum (f := fun j => |(f.coeff j : ℝ)|) (fun _ _ => abs_nonneg _) h
  · rw [notMem_support_iff.mp h, Int.cast_zero, abs_zero]
    exact coeffNorm_nonneg _

theorem leading_one (hf : f ≠ 0) : 1 ≤ |(f.leadingCoeff : ℝ)| := by
  exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hf)

theorem norm_one (hf : f ≠ 0) : 1 ≤ coeffNorm f :=
  (leading_one hf).trans (coeff_le_norm f f.natDegree)

theorem height_one (hf : f ≠ 0) : 1 ≤ height f :=
  le_add_of_nonneg_right (log_nonneg (norm_one hf))

theorem norm_exp (hf : f ≠ 0) : coeffNorm f ≤ exp (height f) := by
  have h := one_pos.trans_le (norm_one hf)
  calc
    _ = exp (log (coeffNorm f)) := (exp_log h).symm
    _ ≤ _ := exp_le_exp.mpr (le_add_of_nonneg_left zero_le_one)

theorem norm_plus_two (hf : f ≠ 0) : coeffNorm f + 2 ≤ exp (2 * height f) := by
  rw [two_mul, exp_add]
  have h : exp 1 ≤ exp (height f) := exp_le_exp.mpr (height_one hf)
  have h' := norm_exp hf
  have hb : 2 ≤ exp (height f) := by linarith [exp_one_gt_d9]
  nlinarith

theorem root_bound {K : Type*} [NormedField K] [CharZero K] [NormedAlgebra ℝ K]
    (hf : f ≠ 0) {α : K} (hα : aeval α f = 0) : ‖α‖ ≤ coeffNorm f + 1 := by
  let g := f.map (Int.castRingHom K)
  have hinj : Function.Injective (Int.castRingHom K) := Int.cast_injective
  have hg : g ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hf
  have hr : g.IsRoot α := by unfold g; rw [IsRoot.def, eval_map]; exact hα
  have hm : ∀ z : ℤ, ‖(z : K)‖ = |(z : ℝ)| := by
    intro z
    rw [← Real.norm_eq_abs, ← norm_algebraMap' K (z : ℝ), map_intCast]
  have hlead : 1 ≤ ‖g.leadingCoeff‖₊ := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnnorm]
    unfold g
    rw [leadingCoeff_map_of_injective hinj, Int.coe_castRingHom, hm]
    exact leading_one hf
  suffices h : g.cauchyBound ≤ (coeffNorm f).toNNReal + 1 by
    have hx := NNReal.coe_le_coe.mpr ((hr.norm_lt_cauchyBound hg).le.trans h)
    rw [coe_nnnorm, NNReal.coe_add, NNReal.coe_one, coe_toNNReal _ (coeffNorm_nonneg _)] at hx
    exact hx
  unfold cauchyBound
  refine add_le_add_left ((div_le_self (by positivity) hlead).trans ?_) _
  apply Finset.sup_le
  intro i _
  rw [← NNReal.coe_le_coe, coe_nnnorm, coe_toNNReal _ (coeffNorm_nonneg _)]
  unfold g
  rw [coeff_map, Int.coe_castRingHom, hm]
  exact coeff_le_norm _ _

theorem no_rational_root (hd : 2 ≤ f.natDegree) (hi : Irreducible (f.map (Int.castRingHom ℚ)))
    (r : ℚ) : aeval (r : ℝ) f ≠ 0 := by
  have hn : ¬ (f.map (Int.castRingHom ℚ)).IsRoot r := by
    intro h
    have assoc := (hi.dvd_iff.mp (dvd_iff_isRoot.mpr h)).resolve_left
      (irreducible_X_sub_C r).not_isUnit
    have hle := natDegree_le_of_dvd assoc.dvd (irreducible_X_sub_C r).ne_zero
    rw [natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℚ)
      from Int.cast_injective), natDegree_X_sub_C] at hle
    omega
  rw [IsRoot.def, eval_map] at hn
  have hx := (Rat.cast_injective (α := ℝ)).ne hn
  simpa [aeval_def, eval₂_eq_sum, Polynomial.sum_def] using hx

theorem eval_integral_lower (hd : 2 ≤ f.natDegree)
    (hi : Irreducible (f.map (Int.castRingHom ℚ))) (a q : ℤ) (hq : 0 < q) :
    1 ≤ (q : ℝ) ^ f.natDegree * |aeval ((a : ℝ)/q) f| := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hn := no_rational_root hd hi ((a : ℚ) / q)
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast] at hn
  let z := ∑ i ∈ f.support, f.coeff i * a^i * q^(f.natDegree-i)
  have hz : (z : ℝ) = (q : ℝ) ^ f.natDegree * aeval ((a : ℝ)/q) f := by
    unfold z
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def, mul_sum]
    push_cast
    refine sum_congr rfl fun i hi' => ?_
    have hp : (q : ℝ) ^ f.natDegree = (q : ℝ)^(f.natDegree-i) * (q : ℝ)^i := by
      rw [← pow_add, Nat.sub_add_cancel (le_natDegree_of_mem_supp _ hi')]
    rw [div_pow, hp]
    change _ = _ * ((f.coeff i : ℝ) * _)
    field_simp
  have hz' : z ≠ 0 := by
    intro h
    exact mul_ne_zero (pow_ne_zero _ hq'.ne') hn (hz.symm.trans (by rw [h, Int.cast_zero]))
  have h : 1 ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz'
  rwa [hz, abs_mul, abs_of_pos (pow_pos hq' _)] at h

theorem eval_upper (hd : 2 ≤ f.natDegree) {α x : ℝ} (hα : aeval α f = 0)
    (hx : |α - x| ≤ 1) :
    |aeval x f| ≤ |α - x| * exp (3 * f.natDegree * height f) := by
  have hf : f ≠ 0 := by intro he; simp [he] at hd
  have hh := height_one hf
  have hb : |α| ≤ coeffNorm f + 1 := by simpa using root_bound hf hα
  have hx' : |x| ≤ coeffNorm f + 2 := by
    have ht' := abs_sub_le x α 0
    rw [sub_zero, sub_zero, abs_sub_comm x α] at ht'
    linarith
  let R := exp (2 * height f)
  have hR : 1 ≤ R := one_le_exp_iff.mpr (by linarith)
  have hm : max |α| |x| ≤ R :=
    (max_le (by linarith : |α| ≤ coeffNorm f + 2) hx').trans (norm_plus_two hf)
  have hD : 0 < f.natDegree := by omega
  have hD' : 1 ≤ (f.natDegree : ℝ) := by exact_mod_cast hD
  have hb' : coeffNorm f * (f.natDegree : ℝ) * R^(f.natDegree-1) ≤
      exp (3 * f.natDegree * height f) := by
    have hu : (f.natDegree : ℝ) ≤ exp f.natDegree :=
      (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (norm_exp hf) hu (by positivity) (exp_pos _).le) (pow_nonneg (by linarith : 0 ≤ R) _)) ?_
    unfold R
    rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp, Nat.cast_sub hD, Nat.cast_one]
    nlinarith
  calc
    _ = |aeval α f - aeval x f| := by rw [hα, zero_sub, abs_neg]
    _ ≤ |α - x| * (coeffNorm f * (f.natDegree : ℝ) * R^(f.natDegree-1)) := by
      rw [aeval_def, aeval_def, eval₂_eq_sum, eval₂_eq_sum, Polynomial.sum_def,
        Polynomial.sum_def, ← sum_sub_distrib, coeffNorm, sum_mul, sum_mul, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
      have hi' := le_natDegree_of_mem_supp _ hi
      rw [← mul_sub, abs_mul]
      change |(f.coeff i : ℝ)| * _ ≤ _
      calc
        _ ≤ |(f.coeff i : ℝ)| * (|α - x| * i * max |α| |x| ^ (i-1)) :=
          mul_le_mul_of_nonneg_left (abs_pow_sub_pow_le α x i) (abs_nonneg _)
        _ ≤ |(f.coeff i : ℝ)| * (|α - x| * f.natDegree * R ^ (f.natDegree-1)) := by
          gcongr
          exact (pow_le_pow_left₀ (by positivity) hm _).trans
            (pow_le_pow_right₀ hR (Nat.sub_le_sub_right hi' 1))
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb' (abs_nonneg _)

theorem liouville (hd : 2 ≤ f.natDegree)
    (hi : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (hα : aeval α f = 0)
    (a q : ℤ) (hq : 0 < q) {e : ℝ} (he : e ≤ 0)
    (hbad : |α - (a : ℝ)/q| ≤ exp e) :
    0 ≤ f.natDegree * log q + e + 3 * f.natDegree * height f := by
  have hx := eval_upper hd hα (hbad.trans (exp_le_one_iff.mpr he))
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  apply one_le_exp_iff.mp
  rw [exp_add, exp_add, exp_nat_mul, exp_log hq', mul_assoc]
  exact (eval_integral_lower hd hi a q hq).trans
    (mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_right hbad (exp_pos _).le))
      (pow_nonneg hq'.le _))

end EffectiveRoth
