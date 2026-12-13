module

public import EffectiveGranville.CertificatePrimes
public import EffectiveGranville.IntegralTrace
public import EffectiveGranville.Decoder
public import EffectiveGranville.Simulation
public import EffectiveGranville.Dimensions
import EffectiveGranville.TargetGain
import EffectiveGranville.HelperCost
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Algebra.Order.Floor.Semifield

/-! A single set of labels yields probes at arbitrarily large degrees.
Only after fixing each pair of probes do we select the certificate primes. -/

open EffectiveRoth
namespace EffectiveGranville.Descent
open Filter Real OAI.NumberTheory.ABC OAI.NumberTheory.EffectiveVojta.Obstruction

private theorem one_J (b : Budget) (T : ℕ) (hT : b.k ≤ T) : 1 ≤ b.J T := by
  have hL : 0 < b.L^200 := by scl only [b.hL0]
  unfold Budget.J Budget.ρ
  rw [one_div, inv_mul_eq_div, ← Nat.cast_pow, Nat.floor_div_eq_div, Nat.one_le_div_iff hL]
  exact b.hk.trans hT

public theorem contradict_labels {b : Budget} {t : Target b} {a : Frame b}
    [NeZero b.s] (l : Labels t a) (hs : Abundant l) :
    False := by
  classical
  have hc : (b.C:ℝ) + 4 ≤ a.P.σ.Cstar := by
    rw [Scale.Cstar,a.hS]
    scl unfold [Budget.C] only [b.hL0]
  have hr : a.P.σ.rho ≤ b.ρ := by
    rw [Scale.rho,a.hS]
    scl unfold [Budget.ρ] only [b.hL0]
  apply impossible a.P l.inputs (b.k^2+1) ((b.C:ℝ)+4) b.ρ hc hr
  apply Eventually.frequently
  filter_upwards [dimensions b a, eventually_ge_atTop (b.k^2), eventually_ge_atTop b.k,
    eventually_ge_atTop 1] with T hdim hT hk h1
  obtain ⟨hrow,hcol,haspect,hfull⟩ := hdim
  obtain ⟨u⟩ := trace_basis t T
  obtain ⟨v,hv,hsmall,hgain⟩ := target_gain u h1
  obtain ⟨w,M,hw,hM,hsim⟩ := simulations l u v
  let d : Probes a.P T := {
    Row := b.Row T
    Col := b.Col T
    aspect := haspect
    probe := u.probes l v w M
    small := by
      simp only [TraceBasis.probes,ite_true,a.hH]
      exact hsmall
    tiny := by
      intro i hi alt r k
      rw [a.hX,a.hH,TraceBasis.probes,ite_eq_right hi]
      cases alt
      · exact helper_cost l u h1 hfull i hi (w i) (M i) (hw i) (hM i) r k
      · simpa using (exp_pos (exp (-160*(b.X:ℝ))*T*b.obs)).le
    gain := by
      simp only [TraceBasis.probes,ite_true,Scale.zeta,a.hS,a.hH]
      exact hgain
    sim := hsim }
  refine ⟨d,hrow,hcol,(pairing_primes l hs T (one_J b T hk) hT (u.total v) hv).mono ?_⟩
  rintro p ⟨inst,hB,x,hx,hrx,hpair⟩
  refine ⟨inst,?_⟩
  rw [a.hs]
  exact decode l u x hx hrx hpair v hB w M

end EffectiveGranville.Descent
