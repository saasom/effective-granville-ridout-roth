module

public import EffectiveRoth.Parameters
public import EffectiveRoth.Liouville
import Mathlib.Tactic.Linarith

/-! Reduction to degree at least three, integer reciprocal exponent, and
coprime numerator and denominator. Work over ℚ to avoid removing content. -/

@[expose] public section
noncomputable section
namespace EffectiveRoth
open Real Polynomial

/-- Data available at the start of the trace construction. -/
structure ExceptionData where
  f : Polynomial ℤ
  α : ℝ
  a : ℤ
  q : ℤ
  m : ℕ
  degree : 3 ≤ f.natDegree
  irred : Irreducible (f.map (Int.castRingHom ℚ))
  root : aeval α f = 0
  pos : 0 < q
  coprime : IsCoprime a q
  m_pos : 1 ≤ m
  large : height f * rothCutoff f.natDegree m < log q
  small : |α - (a : ℝ)/q| ≤ exp (log q * (-2 - 1 / (m : ℝ)))

theorem cutoff_pos (d m : ℕ) : 0 < rothCutoff d m := exp_pos _

theorem quadratic {f : Polynomial ℤ} (hd : f.natDegree = 2)
    (hi : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (hα : aeval α f = 0)
    (a q : ℤ) (hq : 0 < q) (m : ℕ) (hm : 1 ≤ m)
    (hC : height f * rothCutoff f.natDegree m < log q) :
    exp (log q * (-2 - 1/(m : ℝ))) < |α - (a : ℝ)/q| := by
  have hh := height_one (show f ≠ 0 by intro h; simp [h] at hd)
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hH := (mul_pos (one_pos.trans_le hh) (cutoff_pos _ _)).trans hC
  have hbound := (mul_le_mul_of_nonneg_left (Bounds.cutoff_lower hd.ge m)
    (zero_le_one.trans hh)).trans_lt hC
  by_contra! h
  have he : log q * (-2 - 1/(m : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hH.le (by linarith [one_div_pos.mpr hm'])
  have hL := liouville hd.ge hi hα a q hq he h
  rw [hd, Nat.cast_ofNat] at hL
  field_simp at hL
  nlinarith [mul_pos (one_pos.trans_le hh) hm']

theorem reciprocal_case (noEx : ExceptionData → False)
    {f : Polynomial ℤ} (hd : 2 ≤ f.natDegree)
    (hi : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (hα : aeval α f = 0)
    (a q : ℤ) (hq : 0 < q) (hc : IsCoprime a q) (m : ℕ) (hm : 1 ≤ m)
    (hC : height f * rothCutoff f.natDegree m < log q) :
    exp (log q * (-2 - 1/(m : ℝ))) < |α - (a : ℝ)/q| := by
  rcases hd.eq_or_lt with h | h
  · exact quadratic h.symm hi hα a q hq m hm hC
  by_contra! hbad
  exact noEx ⟨f, α, a, q, m, h, hi, hα, hq, hc, hm, hC, hbad⟩

theorem reduced_of_no_exception (noEx : ExceptionData → False) : ReducedStatement := by
  intro f hp hi hd α hα ε hε _ a q hq hc hC
  have hm : 1 ≤ ⌈1/ε⌉₊ := Nat.ceil_pos.mpr (one_div_pos.mpr hε)
  have hm' : (0:ℝ) < ⌈1/ε⌉₊ := Nat.cast_pos.mpr hm
  have hη : 1 / (⌈1/ε⌉₊ : ℝ) ≤ ε :=
    (div_le_iff₀ hm').mpr (by rw [mul_comm]; exact (div_le_iff₀ hε).mp (Nat.le_ceil _))
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  rw [rpow_def_of_pos (one_pos.trans_le hq')]
  refine lt_of_le_of_lt ?_ (reciprocal_case noEx hd
    ((IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp).mp hi) hα a q hq hc _ hm hC)
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left hη _) (log_nonneg hq'))

theorem reduce_fraction (x y : ℤ) (hy : 0 < y) :
    ∃ a q : ℤ, 0 < q ∧ q ≤ y ∧ IsCoprime a q ∧ (x : ℝ) / y = (a : ℝ) / q := by
  let r := Rat.divInt x y
  refine ⟨r.num, r.den, by exact_mod_cast r.den_pos, Int.le_of_dvd hy (Rat.den_dvd _ _),
    r.isCoprime_num_den, ?_⟩
  rw [Int.cast_natCast, ← Rat.cast_def]
  unfold r
  rw [Rat.divInt_eq_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]

theorem unreduced_of_no_exception (noEx : ExceptionData → False) : UnreducedStatement := by
  intro n f hd hi α hα x y hy hC
  obtain ⟨a, q, hq, hqy, hc, heq⟩ := reduce_fraction x y hy
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hy' : (1:ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  have hlog : 0 ≤ log y := log_nonneg hy'
  have hε : 0 < 1/((n:ℝ)+1) := by positivity
  have hs : -2 - 1/((n:ℝ)+1) ≤ -1 := by linarith
  rw [heq, rpow_def_of_pos (one_pos.trans_le hy')]
  by_cases h : height f * rothCutoff f.natDegree (n+1) < log q
  · have hr := reciprocal_case noEx hd hi hα a q hq hc (n+1) (Nat.succ_pos _) h
    rw [Nat.cast_add, Nat.cast_one] at hr
    exact lt_of_le_of_lt (exp_le_exp.mpr (mul_le_mul_of_nonpos_right
      (log_le_log hq' (by exact_mod_cast hqy)) (by linarith))) hr
  · push Not at h
    have hs' := mul_le_mul_of_nonneg_left hs hlog
    have he : log y * (-2 - 1/((n:ℝ)+1)) ≤ 0 := by linarith
    by_contra! hbad
    have hL := liouville hd hi hα a q hq he hbad
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) f.natDegree)]

end EffectiveRoth
