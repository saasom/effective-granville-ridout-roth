module

public import EffectiveGranville.Budget
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Tactic.Linarith

/-! Digit lengths, with the base coordinate counted in total degree. -/

public section
open EffectiveRoth
namespace EffectiveGranville.Descent.Budget
open Real
variable (b : Budget)

theorem hθ : 4 ≤ b.θ := by exact_mod_cast b.hbase_large.trans b.hbase_lo

theorem M_large : 100 ≤ b.M := by scl unfold [M] only [b.hL0]
theorem hq_cost : 2 * b.h < b.H/b.k := by scl only [b.hH, b.hh, b.hk0]
theorem E_cost : 30 * (b.d:ℝ)^3 * b.E * b.h < b.H/b.k := by
  scl only [b.hds, b.hes, b.hsL, b.hk, b.hL0, b.hH, b.hh]
theorem slack : 1 < b.H/b.k := by scl only [b.hH, b.hh, b.hk0]

theorem dg_pos : 0 < b.Dg := by unfold Dg; omega
theorem dy_pos : 0 < b.Dy := by unfold Dy; omega
theorem dv_pos : 0 < b.Dv := by unfold Dv; omega
theorem dmax_pos : 0 < b.Dmax := by scl unfold [Dmax] only [b.hk0]
theorem dg_le : b.Dg ≤ b.k := by
  have hd : (0:ℝ) < b.d := by exact_mod_cast b.hd
  have h : b.k*b.u/(b.d*b.E) ≤ (b.k:ℝ)/b.E := by
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (div_le_iff₀ hd).mpr (mul_le_mul_of_nonneg_left b.hu' (by positivity))
  have hc : b.k*b.u/(b.d*b.E) ≤ ((b.k-2 : ℕ):ℝ) := h.trans (by
    rw [Nat.cast_sub (by have := b.hk0; omega)]
    scl only [b.hE,b.hk0])
  unfold Dg
  have := Nat.ceil_le.mpr hc
  have := b.hk0
  omega
theorem dy_le : b.Dy ≤ b.k + 2 := by
  unfold Dy
  apply Nat.add_le_add_right
  apply Nat.ceil_le.mpr
  have hd := b.hd
  have hu := b.hu
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
theorem k_le_max : b.k + 2 ≤ b.Dmax := by
  unfold Dmax
  nlinarith [b.M_large, b.hk0]
theorem dv_le : b.Dv ≤ b.Dmax := by
  unfold Dmax Dv
  nlinarith [b.M_large, b.hk0, Nat.sub_le b.M 1]

theorem g_degree : (b.E : ℝ)*b.Dg + b.Dy ≤ b.k * (1+3/(b.E:ℝ)) := by
  have hd : (0 : ℝ) < b.d := by scl only [b.hd]
  have he : (0 : ℝ) < b.E := by scl only [b.hE]
  have hu : 0 ≤ b.u := by linarith [b.hu]
  have huv : 0 ≤ 1-b.u/b.d := sub_nonneg.mpr ((div_le_one hd).mpr b.hu')
  have g := Nat.ceil_lt_add_one (by positivity : 0 ≤ b.k*b.u/(b.d*b.E))
  have y := Nat.ceil_lt_add_one (by positivity : 0 ≤ b.k*(1-b.u/b.d))
  have ho : (3:ℝ) * b.E + 3 ≤ 3 * b.k / (b.E:ℝ) := by
    scl only [b.hE, b.hes, b.hsL, b.hk, b.hL0]
  have hx : (b.E:ℝ)*(b.k*b.u/(b.d*b.E)) = b.k*b.u/b.d := by field_simp
  unfold Dg Dy
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
  have hge := mul_lt_mul_of_pos_left g he
  simp only [div_eq_mul_inv] at hge hx ho y ⊢
  linarith only [hge, hx, ho, y]

theorem v_degree : (b.Dv:ℝ) ≤ (b.k:ℝ) * (b.M - (1:ℝ)/2) := by
  unfold Dv
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by have := b.M_large; omega)]
  push_cast
  have hk : (10:ℝ)^10 ≤ b.k := by exact_mod_cast b.hk0
  linarith

theorem aq_degree : ((b.k + 2 : ℕ):ℝ) ≤ b.k * (1+3/(b.E:ℝ)) := by
  push_cast
  rw [mul_add, mul_one]
  exact add_le_add_right (by scl only [b.hE, b.hes, b.hsL, b.hk, b.hL0]) _

theorem fits_digits (x : ℤ) (D : ℕ) (hx : |(x:ℝ)| < exp (D * (b.H/b.k))) :
    |x| < b.θ ^ D := by
  rw [exp_nat_mul] at hx
  exact_mod_cast hx.trans_le (pow_le_pow_left₀ (exp_pos _).le b.hbase_lo D)

theorem aq_fit (x : ℤ) (hx : |(x:ℝ)| ≤ exp (b.H + 2*b.h)) : |x| < b.θ^(b.k+2) := by
  apply b.fits_digits
  refine hx.trans_lt (exp_lt_exp.mpr ?_)
  have hk : (0 : ℝ) < b.k := by scl only [b.hk0]
  rw [Nat.cast_add, Nat.cast_ofNat, add_mul, mul_div_cancel₀ _ hk.ne']
  linarith [b.hq_cost, b.slack]

theorem g_fit (x : ℤ) (hx : |(x:ℝ)| ≤ exp (b.u*b.H/(b.d*b.E)+log 2)) :
    |x| < b.θ^b.Dg := by
  apply b.fits_digits
  refine hx.trans_lt (exp_lt_exp.mpr ?_)
  have hk : (0 : ℝ) < b.k := by scl only [b.hk0]
  have hc := mul_le_mul_of_nonneg_right (Nat.le_ceil (b.k*b.u/(b.d*b.E)))
    (by linarith [b.slack] : 0 ≤ b.H/b.k)
  rw [show (b.k*b.u/(b.d*b.E))*(b.H/b.k) = b.u*b.H/(b.d*b.E) by field_simp] at hc
  unfold Dg
  rw [Nat.cast_add, Nat.cast_ofNat]
  linarith [b.slack, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem y_fit (x : ℤ) (hx : |(x:ℝ)| ≤ exp ((1-b.u/b.d)*b.H+30*b.d^3*b.E*b.h)) :
    |x| < b.θ^b.Dy := by
  apply b.fits_digits
  refine hx.trans_lt (exp_lt_exp.mpr ?_)
  have hk : (0 : ℝ) < b.k := by scl only [b.hk0]
  have hc := mul_le_mul_of_nonneg_right (Nat.le_ceil (b.k*(1-b.u/b.d)))
    (by linarith [b.slack] : 0 ≤ b.H/b.k)
  rw [show b.k*(1-b.u/b.d)*(b.H/b.k) = (1-b.u/b.d)*b.H by field_simp] at hc
  unfold Dy
  rw [Nat.cast_add, Nat.cast_ofNat]
  linarith [b.slack, b.E_cost]

theorem v_fit (t : ℤ) (htp : 0 < t) (ht : (t:ℝ) ≤ exp (b.M * b.H + b.H/b.k + 1)) (v q : ℤ) (hq : (q:ℝ) = exp b.H) (hv : |v| * q ≤ 2 * t) :
    |v| < b.θ^b.Dv := by
  apply b.fits_digits
  have ht' : 0 ≤ (t:ℝ) := by positivity
  have hv' : |(v:ℝ)| * q ≤ 2 * (t:ℝ) := by exact_mod_cast hv
  apply lt_of_mul_lt_mul_right _ ((exp_pos _).le : 0 ≤ exp b.H)
  rw [hq] at hv'
  refine hv'.trans_lt ?_
  have h2 : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  refine (mul_le_mul h2 ht ht' (exp_pos _).le).trans_lt ?_
  rw [← exp_add, ← exp_add, exp_lt_exp]
  have hk : (0 : ℝ) < b.k := by scl only [b.hk0]
  unfold Dv
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by have := b.M_large; omega)]
  push_cast
  rw [add_mul, mul_assoc, mul_left_comm (b.k:ℝ), mul_div_cancel₀ _ hk.ne']
  linarith [b.slack]

end EffectiveGranville.Descent.Budget
