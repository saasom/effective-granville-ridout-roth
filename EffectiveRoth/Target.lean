module

public import EffectiveRoth.Digits
public import EffectiveRoth.OrderTrace
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Tactic.Linarith

/-! Construct the target label and the fixed integer norm before any prime is chosen. -/

@[expose] public section
noncomputable section
namespace EffectiveRoth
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
  eqs : r.Equations O.F c N b.θ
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

theorem u_fit (x : ℤ) (hx : 0 ≤ x ∧ x < b.t) : |x| < b.θ^b.Dmax := by
  rw [abs_of_nonneg hx.1]
  exact hx.2.trans_le (pow_le_pow_right₀ (by linarith [b.hbase] : 1 ≤ b.θ)
    (Nat.mul_le_mul_left _ (Nat.le_succ b.M)))

theorem target_exists {α : ℝ} {c : ℤ} (O : OrderData b.d α b.h c)
    (a q : ℤ) (hc : |(c:ℝ)| ≤ exp b.h) (hc0 : c ≠ 0)
    (ha : |(a:ℝ)| ≤ exp (b.H + 2*b.h)) (hq : (q:ℝ) = exp b.H)
    (hcop : IsCoprime a q) (hbad : |α - (a:ℝ)/q| ≤ exp (b.H*(-2 - b.η))) :
    Nonempty (Target b) := by
  obtain ⟨g,y,N,hn,hN,he,hg,hy,hg0,hnorm⟩ := order_estimate O a q b.E b.η b.H
    b.hd b.hh hc ha hq b.hE b.hη b.hη1 b.hp (by rwa [mul_comm])
  have hq2 : 2 ≤ q := by
    have h : (2:ℝ) ≤ q := by rw [hq]; scl only [b.hH, b.hh, b.hk0]
    exact_mod_cast h
  have ha' : |a| ≤ q^2 := by
    have h : |(a:ℝ)| ≤ (q:ℝ)^2 := by
      rw [hq, sq, ← exp_add]
      exact ha.trans (exp_le_exp.mpr (by scl only [b.hH, b.hh, b.hk0]))
    exact_mod_cast h
  have ht' : q^(b.L^2) ≤ b.t := by
    have h : (q:ℝ)^b.M ≤ b.t := by rw [hq, ← exp_nat_mul]; exact b.ht
    exact_mod_cast h
  obtain ⟨u,v,w,hdet,hu,hv,hv',hw⟩ := short_rows b.L a q b.t
    (le_trans (by decide) b.hL0) hq2 ha' hcop ht'
  let r : Values b := ⟨a,q,g,y,u,v,w⟩
  have hfit : ∀ i, |r.val i| < b.θ^(b.len i) := by
    rintro (i | i | i | i | ⟨j,i⟩ | ⟨j,i⟩)
    · change |if i = 0 then a else q| < b.θ^(b.k+2)
      split
      · exact b.aq_fit _ ha
      · apply b.aq_fit
        rw [hq, abs_of_pos (exp_pos _)]
        exact exp_le_exp.mpr (by linarith [b.hh])
    · exact b.g_fit _ (hg i)
    · exact b.y_fit _ (hy i)
    · exact b.u_fit _ (hu i)
    · exact b.v_fit _ _ hq (hv' j i)
    · exact b.w_fit _ _ hq (hw j i)
  obtain ⟨z,hz,hr,hs⟩ := b.encode _ hfit
  exact ⟨⟨α,c,O,N,r,z,hc,hc0,hn,hN,hnorm,hg0,hdet,⟨he,hv⟩,hz,hr,hs⟩⟩

end Budget
namespace ExceptionData
variable (e : ExceptionData)

theorem target : Nonempty (Target e.budget) := by
  obtain ⟨O⟩ := e.order_nonempty
  have hq : (e.q:ℝ) = exp e.budget.H := (exp_log (by exact_mod_cast e.pos)).symm
  have he : e.budget.H * (-2 - e.budget.η) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos e.budget.hp.le (by linarith [e.budget.hη])
  have hx : |e.α - (e.a:ℝ)/e.q| ≤ 1 := e.small.trans (exp_le_one_iff.mpr he)
  have hr : |e.α| ≤ coeffNorm e.f + 1 := by simpa using root_bound e.ne_zero e.root
  have h : |(e.a:ℝ)/e.q| ≤ exp (2*height e.f) := by
    have hsub := abs_sub_le ((e.a:ℝ)/e.q) e.α 0
    rw [sub_zero, sub_zero, abs_sub_comm _ e.α] at hsub
    linarith [norm_plus_two e.ne_zero]
  have hq' : (0:ℝ) < e.q := by exact_mod_cast e.pos
  rw [abs_div, abs_of_pos hq', div_le_iff₀ hq', hq, ← exp_add, add_comm] at h
  exact e.budget.target_exists O e.a e.q e.hc (leadingCoeff_ne_zero.mpr e.ne_zero)
    h hq e.coprime e.small

end ExceptionData
end EffectiveRoth
