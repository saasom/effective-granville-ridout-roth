module

public import EffectiveGranville.StartBounds
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Assemble the target, including its finite contacts and the two coefficients
which make the linear factor equal to one. -/

@[expose] public section
open EffectiveRoth
namespace EffectiveGranville.Descent
open Real

variable {b : Budget} {f : Polynomial ℤ} {a q : ℤ}

def pack (b : Budget) (x y : ℤ) (p : Factors b.E b.A) : b.Extra → ℤ :=
  Sum.elim ![x,y,p.z] (fun i => ![p.D,p.Y,p.w] i.1 i.2)

theorem pack_bound {x y B : ℤ} {p : Factors b.E b.A}
    (hx : |x| ≤ B) (hy : |y| ≤ B) (hz : |p.z| ≤ B)
    (hd : ∀ i, |p.D i| ≤ B) (hY : ∀ i, |p.Y i| ≤ B)
    (hw : ∀ i, |p.w i| ≤ B) : ∀ i, |pack b x y p i| ≤ B := by
  rintro (j | ⟨j,i⟩)
  · fin_cases j
    · exact hx
    · exact hy
    · exact hz
  · fin_cases j
    · exact hd i
    · exact hY i
    · exact hw i

namespace Start
variable (r : Start b f a q)

theorem extra_fit {x y : ℤ} (hx : |x| ≤ q) (hy : |y| ≤ 1+q) :
    ∀ i, |pack b x y r.facts i| < b.θ^b.Dmax := by
  obtain ⟨-, -, hd, hdv, hY, hw, hz, -, -⟩ := r.good
  have hq := r.q_two
  have hxy : 1 + q < b.θ^b.Dmax := by
    have h : q ≤ q^(2*b.L) := by
      simpa using pow_le_pow_right₀ (by omega : 1 ≤ q)
        (by have := b.hL0; omega : 1 ≤ 2*b.L)
    have hb := b.w_fit q (1+q) r.hq (by rw [abs_of_nonneg (by omega)]; omega)
    exact (le_abs_self _).trans_lt hb
  have hs : (b.E:ℤ)^2 + 1 < b.θ^b.Dmax := by
    have he : (b.E:ℤ)^2 ≤ q := by
      have h : (b.E:ℝ)^2 ≤ q := by
        rw [r.hq]; scl only [b.he2,b.hsL,b.hLk,b.hH,b.hh,b.hk0]
      exact_mod_cast h
    omega
  have hmass : r.facts.mass < b.θ^b.Dmax := by
    have ht : 1 ≤ b.t := one_le_pow₀ (by have := b.hbase; omega : 1 ≤ b.θ)
    exact (le_mul_of_one_le_left (by linarith [r.good.2.2.2.2.2.2.2.1]) ht).trans_lt
      (r.high_fit.trans_le (pow_le_pow_right₀ (by have := b.hbase; omega) b.hi_le))
  have hv := r.value_fit
  intro i
  apply Int.lt_of_le_sub_one
  refine pack_bound (by omega) (by omega) (by omega) ?_ (fun j => by have := hY j; omega)
    (fun j => by have := hw j; omega) i
  intro j
  have h : r.facts.D j ≤ |homEval f b.deg a q| :=
    Int.le_of_dvd (abs_pos.mpr r.hv) (by rw [← Int.natCast_natAbs, Int.dvd_natAbs]; exact hdv j)
  rw [abs_of_nonneg (by linarith [hd j] : 0 ≤ r.facts.D j)]
  omega

/-- Construct all target data before the helper primes enter the construction. -/
theorem target (r : Start b f a q) :
    ∃ t : Target b, t.r.a = a ∧ t.r.q = q ∧ t.r.factors = r.facts ∧
      t.r.Contact f (t.z none) := by
  have hq2 := r.q_two
  have hqa : |(q:ℝ)| ≤ exp (b.H + 2*b.h) := by
    rw [r.hq, abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (by linarith [b.hh])
  have ha : |(a:ℝ)| ≤ exp (b.H + 2*b.h) :=
    (by exact_mod_cast r.ha : |(a:ℝ)| ≤ q).trans ((le_abs_self _).trans hqa)
  obtain ⟨g,y,N,hn,hN,he,hg,hy,hg0,hnorm⟩ := order_estimate r.O a q b.E b.u b.H
    b.hd b.hh r.hc ha r.hq b.hE b.hu b.hp r.hbad
  let m₀ := b.t * r.facts.mass
  have ht : q^(b.L^2) ≤ m₀ := by
    have h : (q:ℝ)^b.M ≤ m₀ := by rw [r.hq, ← exp_nat_mul]; exact r.high_bounds.1
    exact (pow_le_pow_right₀ (by omega : 1 ≤ q)
      (show b.L^2 ≤ b.M by rw [Budget.M]; omega)).trans (by exact_mod_cast h)
  have hm : 0 < m₀ := (pow_pos (by omega : 0 < q) _).trans_le ht
  obtain ⟨u,v,w,hdet,hu,hv,hv',hw⟩ := short_rows b.L a q m₀
    (le_trans (by decide) b.hL0) hq2 (r.ha.trans (by nlinarith)) r.hcop ht
  obtain ⟨x,z,hlin,hx,hz⟩ := short_bezout r.hcop r.ha hq2
  let R : Values b := ⟨m₀,1,pack b x z r.facts,a,q,g,y,u,v,w⟩
  have hfit : ∀ i, |R.val i| < b.θ^(b.len i) := by
    rintro (i | i | i | i | ⟨j,i⟩ | ⟨j,i⟩ | i | i | i)
    · change |if i = 0 then a else q| < b.θ^(b.k+2)
      split
      · exact b.aq_fit _ ha
      · exact b.aq_fit _ hqa
    · exact b.g_fit _ (hg i)
    · exact b.y_fit _ (hy i)
    · change |u i| < b.θ^b.Dmax
      rw [abs_of_nonneg (hu i).1]
      exact (hu i).2.trans (r.high_fit.trans_le
        (pow_le_pow_right₀ (by have := b.hbase; omega) b.hi_le))
    · exact b.v_fit m₀ hm r.high_bounds.2 _ _ r.hq (hv' j i)
    · exact b.w_fit _ _ r.hq (hw j i)
    · change |m₀| < b.θ^b.Dhi
      rw [abs_of_pos hm]; exact r.high_fit
    · change |(1:ℤ)| < b.θ^1
      rw [abs_one, pow_one]; exact b.hbase
    · exact r.extra_fit hx hz i
  obtain ⟨label,base,decode,bound⟩ := b.encode _ hfit
  have eqs : R.Equations r.O.F r.c N := by
    refine ⟨he, fun j i => ?_⟩
    change v j i = u j * 1 * a^i.val * q^(b.L-i.val) + m₀ * w j i
    rw [mul_one, hv]
  let t : Target b := ⟨r.α,r.c,r.O,N,R,label,r.hc,r.hc0,hn,hN,hnorm,hg0,hdet,eqs,
    r.high_bounds.1,rfl,base,decode,bound⟩
  refine ⟨t,rfl,rfl,rfl,r.good.1,?_,?_⟩
  · change (1:ℤ) = (a*x + q*z)^(b.s^12) * r.facts.bez
    rw [hlin, one_pow, r.good.2.1, mul_one]
  · change m₀ = (label none)^b.cut * r.facts.mass
    rw [base]; rfl

end Start
end EffectiveGranville.Descent
