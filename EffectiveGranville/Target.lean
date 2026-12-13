module

public import EffectiveGranville.Digits
public import EffectiveGranville.OrderTrace
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Tactic.Linarith

/-! Construct the target label and the fixed integer norm before any prime is chosen. -/

@[expose] public section
noncomputable section
open EffectiveRoth
namespace EffectiveGranville.Descent
open Real Polynomial

structure Target (b : Budget) where
  α : ℝ
  c : ℤ
  O : OrderData b.d α b.h c
  N : ℤ
  r : Values b
  z : b.Axis → ℤ
  hc : |(c:ℝ)| ≤ exp b.h
  hc0 : c ≠ 0
  hn : N ≠ 0
  hN : |(N:ℝ)| ≤ exp (5*b.d^2*b.h)
  hnorm : (N:ℂ) = ∏ j, aeval (O.roots j) (powerPoly r.g)
  small : ∀ j, j.val = 0 → ‖aeval (O.roots j) (powerPoly r.g)‖ ≤
    exp ((b.u/(b.d*b.E)-b.u/b.E)*b.H + 5*b.d*b.h)
  det : r.v.det ≠ 0
  eqs : r.Equations O.F c N
  gain : exp (b.M * b.H) ≤ (r.high:ℝ)
  unit : r.scalar = 1
  base : z none = b.θ
  decode : b.read z = r.val
  bound : ∀ x, |z x| ≤ b.θ

namespace Budget
variable (b : Budget)

theorem w_fit (q x : ℤ) (hq : (q:ℝ) = exp b.H) (hx : |x| ≤ 1 + q^(2*b.L)) :
    |x| < b.θ^b.Dmax := by
  apply b.fits_digits
  have hx' : |(x:ℝ)| ≤ 1 + (q:ℝ)^(2*b.L) := by exact_mod_cast hx
  rw [hq, ← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat] at hx'
  have hk : (0:ℝ) < b.k := by scl only [b.hk0]
  have he : 0 ≤ 2 * (b.L:ℝ) * b.H := by have := b.hp; positivity
  have hz : (1:ℝ) + 2*b.L*b.H < ((b.M:ℝ)+1)*b.H := by
    scl unfold [M] only [b.hL0, b.hH, b.hh, b.hk0]
  unfold Dmax
  rw [Nat.cast_mul, Nat.cast_add_one, mul_assoc, mul_left_comm (b.k:ℝ), mul_div_cancel₀ _ hk.ne']
  refine hx'.trans_lt (lt_of_le_of_lt ?_ (exp_lt_exp.mpr hz))
  rw [exp_add]
  nlinarith [add_one_le_exp 1, one_le_exp he]

end Budget
end EffectiveGranville.Descent
