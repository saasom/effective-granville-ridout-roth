module

public import EffectiveGranville.Contacts
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Bounds for the homogeneous value and the multiplier of the short rows. -/

public section
open EffectiveRoth
namespace EffectiveGranville.Descent
open Real

variable {b : Budget} {f : Polynomial ℤ} {a q : ℤ}

/-- The same estimate will be used on the original pair and the lifted pair. -/
theorem hom_size (hd : f.natDegree ≤ b.deg) (hh : height f ≤ b.h)
    {R : ℝ} (ha : |(a:ℝ)| ≤ R) (hq : |(q:ℝ)| ≤ R) :
    |(homEval f b.deg a q : ℝ)| ≤ exp b.h * R^b.deg := by
  have hr := (abs_nonneg _).trans ha
  have hf : coeffNorm f ≤ exp b.h := by
    by_cases h : f = 0
    · simp [h, EffectiveGranville.coeffNorm, (exp_pos _).le]
    exact (norm_exp h).trans (exp_le_exp.mpr hh)
  apply le_trans _ (mul_le_mul_of_nonneg_right hf (pow_nonneg hr _))
  rw [homEval, Int.cast_sum, EffectiveGranville.coeffNorm, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  have hid := (Polynomial.le_natDegree_of_mem_supp i hi).trans hd
  simp only [Int.cast_mul, Int.cast_pow, abs_mul, abs_pow]
  rw [mul_assoc]
  calc
    _ ≤ |(f.coeff i:ℝ)| * (R^i * R^(b.deg-i)) := by gcongr
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hid]

namespace Start
variable (r : Start b f a q)
include r

theorem q_two : 2 ≤ q := by
  have h : (2:ℝ) ≤ q := by rw [r.hq]; scl only [b.hH, b.hh, b.hk0]
  exact_mod_cast h

theorem value_size : |(homEval f b.deg a q : ℝ)| ≤ exp b.h * (q:ℝ)^b.deg :=
  hom_size r.hdeg r.hheight (by exact_mod_cast r.ha)
    (le_of_eq (abs_of_nonneg (by rw [r.hq]; positivity)))

/-- The floor in the finite gain consumes less than one base digit. -/
theorem high_bounds :
    exp (b.M * b.H) ≤ ((b.t * r.facts.mass:ℤ):ℝ) ∧
    ((b.t * r.facts.mass:ℤ):ℝ) ≤ exp (b.M * b.H + b.H/b.k + 1) := by
  have hp : 0 < r.facts.mass := r.good.2.2.2.2.2.2.2.1
  have hmp : (0:ℝ) < r.facts.mass := by exact_mod_cast hp
  have hθ : (0:ℝ) < b.θ := (exp_pos _).trans_le b.hbase_lo
  have hk : (0:ℝ) < b.k := by scl only [b.hk0]
  have hg : 0 ≤ log (r.facts.mass:ℝ) :=
    log_nonneg (by exact_mod_cast (show 1 ≤ r.facts.mass by omega))
  have hH := b.hp
  have hlo : (b.gap:ℝ) ≤ b.k * log (r.facts.mass:ℝ) / b.H := by
    rw [r.gap]; exact Nat.floor_le (by positivity)
  have hhi : (b.k:ℝ) * log (r.facts.mass:ℝ) / b.H < b.gap + (1:ℝ) := by
    rw [r.gap]; exact Nat.lt_floor_add_one _
  have h₁ : (b.gap:ℝ)*(b.H/b.k) ≤ log (r.facts.mass:ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ hk, mul_comm _ (b.k:ℝ)]
    exact (le_div_iff₀ hH).mp hlo
  have h₂ : log (r.facts.mass:ℝ) < ((b.gap:ℝ)+1)*(b.H/b.k) := by
    rw [← mul_div_assoc, lt_div_iff₀ hk, mul_comm _ (b.k:ℝ)]
    exact (div_lt_iff₀ hH).mp hhi
  have hc : ((b.cut:ℝ)+b.gap)*(b.H/b.k) = b.M*b.H := by
    rw [← Nat.cast_add, b.cut_add, Nat.cast_mul]; field_simp
  have he : (b.cut:ℝ) * exp (-b.H/b.k) ≤ 1 := by
    scl unfold [Budget.M] only [b.hH, b.hh, b.hk0, b.hLk, b.cut_le]
  have hb : b.H/b.k ≤ log b.θ := (le_log_iff_exp_le hθ).mpr b.hbase_lo
  rw [Int.cast_mul, Budget.t, Int.cast_pow, ← le_log_iff_exp_le (by positivity),
    ← log_le_iff_le_exp (by positivity), log_mul (by positivity) hmp.ne', log_pow]
  constructor
  · linarith only [hc, h₁, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg b.cut : (0:ℝ) ≤ _)]
  · linarith only [hc, h₂, he, mul_le_mul_of_nonneg_left b.log_base
      (Nat.cast_nonneg b.cut : (0:ℝ) ≤ _)]

theorem high_fit : b.t * r.facts.mass < b.θ^b.Dhi := by
  have hk : (0:ℝ) < b.k := by scl only [b.hk0]
  apply lt_of_abs_lt
  apply b.fits_digits
  rw [abs_of_pos ((exp_pos _).trans_le r.high_bounds.1)]
  apply r.high_bounds.2.trans_lt
  apply exp_lt_exp.mpr
  rw [Budget.Dhi, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_mul,
    show (b.k:ℝ)*b.M*(b.H/b.k) = b.M*b.H by field_simp]
  linarith [b.slack]

theorem value_fit : |homEval f b.deg a q| < b.θ^b.Dmax := by
  apply b.fits_digits
  refine r.value_size.trans_lt ?_
  rw [r.hq, ← exp_nat_mul, ← exp_add, exp_lt_exp]
  have hk : (0:ℝ) < b.k := by scl only [b.hk0]
  rw [Budget.Dmax, Nat.cast_mul, Nat.cast_add_one, mul_assoc, mul_left_comm (b.k:ℝ),
    mul_div_cancel₀ _ hk.ne']
  scl unfold [Budget.M] only [b.hdeg, b.hsL, b.hL0, b.hH, b.hh, b.hk0]

end Start

/-- Reduce one Bézout coefficient and obtain the other by exact division. -/
theorem short_bezout (h : IsCoprime a q) (ha : |a| ≤ q) (hq : 2 ≤ q) :
    ∃ x y : ℤ, a*x + q*y = 1 ∧ |x| ≤ q ∧ |y| ≤ 1 + q := by
  obtain ⟨u,v,h⟩ := h
  let x := u % q
  let y := v + a * (u / q)
  have hx : |x| ≤ q := by
    rw [abs_of_nonneg (Int.emod_nonneg _ (by omega : q ≠ 0))]
    exact (Int.emod_lt_of_pos _ (by omega)).le
  have he : a*x + q*y = 1 := by
    calc
      _ = (u % q + q * (u / q))*a + v*q := by unfold x y; ring
      _ = 1 := by rw [Int.emod_add_mul_ediv, h]
  refine ⟨x,y,he,hx,?_⟩
  apply le_of_mul_le_mul_left _ (by omega : 0 < q)
  calc
    _ = |q*y| := by rw [abs_mul, abs_of_nonneg (by omega : 0 ≤ q)]
    _ = |1-a*x| := by rw [show 1-a*x = q*y by linarith]
    _ ≤ |(1:ℤ)| + |a*x| := abs_sub _ _
    _ ≤ q * (1+q) := by
      rw [abs_one, abs_mul, mul_add, mul_one]
      exact add_le_add (by omega) (mul_le_mul ha hx (abs_nonneg _) (by omega))

end EffectiveGranville.Descent
