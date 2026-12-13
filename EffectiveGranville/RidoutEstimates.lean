module

public import EffectiveGranville.Statement
import EffectiveRoth.Liouville
import EffectiveRoth.Parameters
import Mathlib.Tactic.Linarith

/-! The margin in the EV cutoff and real estimates shared by Roth and Ridout. -/

namespace EffectiveGranville.Ridout
open Polynomial Real

variable {D m : ℕ} {ε s L : ℝ} {f : Polynomial ℤ} {α : ℝ} {a q : ℤ}

open EffectiveRoth.Bounds in
private theorem cutoff_lower (hD : 2 ≤ D) (m : ℕ) :
    (6 * (D : ℝ) + 16) * m ≤ granvilleCutoff D m := by
  have h : (6 * D + 16) * m ≤ EffectiveRoth.Bounds.n D m := by
    refine le_trans ?_ ((length_lt D m).le.trans ((length_le_S D m).trans
      ((S_le_k D m).trans (k_le_n D m))))
    unfold E
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have he : ∀ x : ℝ, x ≤ exp x := fun x =>
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp x)
  change _ ≤ exp (exp (EffectiveRoth.Bounds.n D m))
  exact le_trans (by exact_mod_cast h : (6 * (D : ℝ) + 16) * m ≤ EffectiveRoth.Bounds.n D m)
    ((he _).trans (he _))

/-- Twice the error allowed for the polynomial evaluation, the two
coordinate factors and the passage from log q to H, including logSum S. -/
public theorem margin (hD : 2 ≤ D) (hf : f ≠ 0) (hs : 0 ≤ s) (hε : 0 < ε)
    (hL : (height f + s) * granvilleCutoff D ⌈1/ε⌉₊ < L) :
    (6 * (D : ℝ) + 16) * height f + 2 * s < ε * L := by
  have hh : 1 ≤ height f := EffectiveRoth.height_one hf
  have h := (mul_le_mul_of_nonneg_left (cutoff_lower hD ⌈1/ε⌉₊)
    (show 0 ≤ height f + s by linarith)).trans_lt hL
  have hm : 1 ≤ ε * (⌈1/ε⌉₊ : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp (Nat.le_ceil _)
  calc
    _ ≤ (height f + s) * (6 * (D : ℝ) + 16) := by nlinarith [Nat.cast_nonneg (α := ℝ) D]
    _ ≤ (height f + s) * (6 * (D : ℝ) + 16) * (ε * (⌈1/ε⌉₊ : ℝ)) :=
      le_mul_of_one_le_right (by have : 0 ≤ height f := by linarith
                                 positivity) hm
    _ = ε * ((height f + s) * ((6 * (D : ℝ) + 16) * (⌈1/ε⌉₊ : ℝ))) := by ring
    _ < _ := mul_lt_mul_of_pos_left h hε

public theorem real_bounds (hf : f ≠ 0) (hα : aeval α f = 0) (hq : 0 < q)
    (hx : |α - (a : ℝ)/q| ≤ 1) :
    |(a : ℝ)| ≤ exp (2 * height f) * q ∧ H a q ≤ log q + 2 * height f := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hu : |α| ≤ coeffNorm f + 1 := by
    rw [← Real.norm_eq_abs]
    exact EffectiveRoth.root_bound hf hα
  have hb : |(a : ℝ)| ≤ exp (2 * height f) * q := by
    rw [← div_le_iff₀ hq']
    have ht := abs_sub_le ((a : ℝ)/q) α 0
    rw [sub_zero, sub_zero, abs_sub_comm _ α] at ht
    have hnorm : coeffNorm f + 2 ≤ exp (2 * height f) := EffectiveRoth.norm_plus_two hf
    rw [← abs_of_pos hq', ← abs_div]
    linarith
  refine ⟨hb, ?_⟩
  have hh : 1 ≤ height f := EffectiveRoth.height_one hf
  rw [H, abs_of_pos hq', ← exp_le_exp, exp_log (lt_of_lt_of_le hq' (le_max_right _ _)),
    exp_add, exp_log hq', mul_comm]
  exact max_le hb (le_mul_of_one_le_left hq'.le (one_le_exp_iff.mpr (by linarith)))

/-- A bad local product forces the rational point into the unit
neighbourhood where the polynomial evaluation estimate applies. -/
public theorem near (hf : f ≠ 0) (hα : aeval α f = 0) (hq : 0 < q)
    (hL : 2 * height f < ε * log q) {P : ℝ} (hP : 1 ≤ |(a : ℝ)| * q * P)
    (hbad : |α - (a : ℝ)/q| * P ≤ exp (log q * (-2-ε))) :
    |α - (a : ℝ)/q| ≤ 1 := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have he : |α - (a : ℝ)/q| * exp (ε * log q) ≤ |(a : ℝ)/q| := by
    calc
      _ ≤ |α - (a : ℝ)/q| * exp (ε * log q) * (|(a : ℝ)| * q * P) :=
        le_mul_of_one_le_right (by positivity) hP
      _ = (|α - (a : ℝ)/q| * P) * exp (ε * log q) * (|(a : ℝ)| * q) := by ring
      _ ≤ exp (log q * (-2-ε)) * exp (ε * log q) * (|(a : ℝ)| * q) := by
        gcongr
      _ = _ := by
        rw [← exp_add, show log q * (-2-ε) + ε * log q = -(log q + log q) by ring,
          exp_neg, exp_add, exp_log hq', abs_div, abs_of_pos hq']
        field_simp
  have hroot : |α| ≤ coeffNorm f + 1 := by
    rw [← Real.norm_eq_abs]
    exact EffectiveRoth.root_bound hf hα
  have hsum : |α| + 1 < exp (ε * log q) := by
    have hnorm : coeffNorm f + 2 ≤ exp (2 * height f) := EffectiveRoth.norm_plus_two hf
    linarith [exp_lt_exp.mpr hL]
  have ht := abs_sub_le ((a : ℝ)/q) α 0
  rw [sub_zero, sub_zero, abs_sub_comm _ α] at ht
  by_contra! h
  nlinarith [mul_lt_mul_of_pos_left hsum (zero_lt_one.trans h),
    mul_le_mul_of_nonneg_right h.le (abs_nonneg α)]

end EffectiveGranville.Ridout
