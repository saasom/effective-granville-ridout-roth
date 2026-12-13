module

public import EffectiveGranville.StartLift
public import EffectiveGranville.StartTarget
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Simultaneous order and finite lifts at a helper. -/

@[expose] public section
open EffectiveRoth
namespace EffectiveGranville.Descent.Lifting
open Real

variable {b : Budget} {f : Polynomial ℤ} {a q : ℤ} {ℓ m : ℕ}

theorem cast_of_dvd {x y : ℤ} (h : (ℓ:ℤ)^b.s ∣ x - y) :
    (x : ZMod (ℓ^b.s)) = y := by
  symm
  rwa [ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow]

theorem dvd_of_cast {x y : ℤ} (h : (x : ZMod (ℓ^b.s)) = y) :
    (ℓ:ℤ)^b.s ∣ x - y := by
  rw [← Nat.cast_pow]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h.symm

theorem res_le (hl : 2 ≤ ℓ) (x : ℤ) : |res (ℓ^b.s) x| ≤ (ℓ:ℤ)^b.s := by
  have : NeZero (ℓ^b.s) := ⟨by positivity⟩
  rw [← Nat.cast_pow]
  exact res_size _

structure Core (t : Target b) (f : Polynomial ℤ) (ℓ : ℕ) where
  A : ℤ
  Q : ℤ
  g : Fin b.d → ℤ
  y : Fin b.d → ℤ
  p : Factors b.E b.A
  eq : OrderIdentity t.O.F b.E t.c A Q t.N g y
  contact : ∀ i, homEval f b.deg A Q = p.D i ^ multiplicity (E:=b.E) i * p.Y i
  a_cast : (A : ZMod (ℓ^b.s)) = t.r.a
  q_cast : (Q : ZMod (ℓ^b.s)) = t.r.q
  g_cast : ∀ i, (g i : ZMod (ℓ^b.s)) = t.r.g i
  y_cast : ∀ i, (y i : ZMod (ℓ^b.s)) = t.r.y i
  D_cast : ∀ i, (p.D i : ZMod (ℓ^b.s)) = t.r.factors.D i
  Y_cast : ∀ i, (p.Y i : ZMod (ℓ^b.s)) = t.r.factors.Y i
  w_cast : ∀ i, (p.w i : ZMod (ℓ^b.s)) = t.r.factors.w i
  z_cast : (p.z : ZMod (ℓ^b.s)) = t.r.factors.z
  a_le : |A| ≤ (ℓ:ℤ)^(b.s^6)
  q_le : |Q| ≤ (ℓ:ℤ)^(b.s^6)
  g_le : ∀ i, |g i| ≤ (ℓ:ℤ)^b.s
  y_le : ∀ i, |y i| ≤ (ℓ:ℤ)^(b.s^6)
  D_le : ∀ i, |p.D i| ≤ (ℓ:ℤ)^b.s
  Y_le : ∀ i, |p.Y i| ≤ (ℓ:ℤ)^(b.s^8)
  w_le : ∀ i, |p.w i| ≤ (ℓ:ℤ)^b.s
  z_le : |p.z| ≤ (ℓ:ℤ)^b.s

theorem core_exists (r : Start b f a q) (t : Target b) (ta : t.r.a = a)
    (tq : t.r.q = q) (tf : t.r.factors = r.facts) (hℓ : ℓ.Prime)
    (hl : (b.k:ℝ)^100 * b.h ≤ log ℓ) (avoid : ¬ (ℓ:ℤ) ∣ homEval f b.deg a q) :
    Nonempty (Core t f ℓ) := by
  have hl2 := hℓ.two_le
  have : NeZero (ℓ^b.s) := ⟨by positivity⟩
  have hn : |t.N| < (ℓ:ℤ) := by
    have hp : 5*(b.d:ℝ)^2*b.h < log ℓ := by
      scl only [hl,b.hh,b.hds,b.hsL,b.hLk,b.hk0]
    exact_mod_cast t.hN.trans_lt ((lt_log_iff_exp_lt (Nat.cast_pos.mpr hℓ.pos)).mp hp)
  have hh : b.h ≤ log ℓ := by scl only [hl,b.hh,b.hk0]
  obtain ⟨a₀,q₀,g,y,he,ha,hq,hg,hy,ha',hq',hg',hy'⟩ :=
    order_lift t.O t.r.a t.r.q t.N t.r.g t.r.y b.E b.s ℓ b.hd b.hds b.hes
      (le_trans (by decide) b.hs) b.hh hℓ hh t.hc hn t.hn t.hnorm t.eqs.1
  obtain ⟨D,hD,hd,hu,hz⟩ := divisors r hℓ hh avoid
  obtain ⟨x,hx,hx',hdv⟩ := clearing (b:=b) hℓ hD hu
  have mul_cast (u v : ℤ) (h : (ℓ:ℤ)^b.s ∣ u - v) : ((x*u:ℤ) : ZMod (ℓ^b.s)) = v := by
    rw [Int.cast_mul, hx, one_mul]
    exact cast_of_dvd (b:=b) h
  have hA := mul_cast _ _ ha
  have hQ := mul_cast _ _ hq
  have hA' := b.scaled_size hl2 hx' ha'
  have hQ' := b.scaled_size hl2 hx' hq'
  obtain ⟨Y,hV,hY,hY'⟩ := quotients r hℓ hh hd hu hz hdv (a₀:=a₀) (q₀:=q₀)
    (by rw [hA, ta]) (by rw [hQ, tq]) hA' hQ'
  let p : Factors b.E b.A := ⟨D,Y,fun i => res (ℓ^b.s) (t.r.factors.w i),
    res (ℓ^b.s) t.r.factors.z⟩
  exact ⟨⟨x*a₀,x*q₀,g,fun i => x*y i,p,scale_order (b:=b) x he,hV,hA,hQ,
    fun i => cast_of_dvd (b:=b) (hg i), fun i => mul_cast _ _ (hy i),
    fun i => by rw [tf]; exact hd i, fun i => by rw [tf]; exact hY i,
    fun i => res_cast _, res_cast _, hA',hQ',hg',fun i => b.scaled_size hl2 hx' (hy' i),
    hD,hY',fun i => res_le (b:=b) hl2 _, res_le (b:=b) hl2 _⟩⟩

namespace Core
variable {t : Target b} (c : Core t f ℓ)

theorem mass_cast : (c.p.mass : ZMod (ℓ^b.s)) = t.r.factors.mass := by
  simp only [Factors.mass, Factors.part, Int.cast_prod, Int.cast_pow, c.D_cast]

theorem bez_cast : (c.p.bez : ZMod (ℓ^b.s)) = t.r.factors.bez := by
  simp only [Factors.bez, Factors.part, Int.cast_add, Int.cast_mul, Int.cast_sum,
    Int.cast_prod, Int.cast_pow, c.D_cast, c.z_cast, c.w_cast, c.mass_cast]

theorem extra_cast [NeZero (ℓ^b.s)] (i : b.Extra) :
    (pack b (res (ℓ^b.s) (t.r.extra (.inl 0))) (res (ℓ^b.s) (t.r.extra (.inl 1)))
      c.p i : ZMod (ℓ^b.s)) = t.r.extra i := by
  rcases i with j | ⟨j,i⟩
  · fin_cases j
    · exact res_cast _
    · exact res_cast _
    · exact c.z_cast
  · fin_cases j
    · exact c.D_cast i
    · exact c.Y_cast i
    · exact c.w_cast i

end Core
end EffectiveGranville.Descent.Lifting
