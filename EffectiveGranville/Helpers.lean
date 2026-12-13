module

public import EffectiveGranville.Target
public import EffectiveGranville.OrderLift
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Tactic.Linarith

/-! Exact simultaneous arithmetic lifts. The norm is the target norm,
whereas the multiplier of the short rows is recomputed at the new base. -/

public section
open EffectiveRoth
namespace EffectiveGranville.Descent
open Real
namespace Budget
variable (b : Budget)

theorem obs_ge : b.H ≤ b.obs := by scl unfold [obs] only [b.hp]
theorem obs_pos : 0 < b.obs := b.hp.trans_le b.obs_ge

theorem small_label (x : ℤ) (hx : |x| ≤ b.θ) :
    |(x:ℝ)| ≤ exp (2*b.obs/b.k) := by
  have h : (0:ℝ) < b.θ := (exp_pos _).trans_le b.hbase_lo
  refine (by exact_mod_cast hx : |(x:ℝ)| ≤ b.θ).trans ((log_le_iff_le_exp h).mp ?_)
  apply b.log_base.trans
  scl only [b.hH, b.hh, b.hk0, b.obs_ge]

theorem tiny_label (ℓ : ℕ) (hl : 2 ≤ ℓ) (hu : log ℓ ≤ exp (-399*(b.X:ℝ))*b.obs)
    (x : ℤ) (hx : |x| ≤ (ℓ:ℤ)^(b.k^20)) :
    |(x:ℝ)| ≤ exp (exp (-390*(b.X:ℝ))*b.obs) := by
  refine (by exact_mod_cast hx : |(x:ℝ)| ≤ (ℓ:ℝ)^(b.k^20)).trans ?_
  rw [← exp_log (by positivity : (0:ℝ)<ℓ), ← exp_nat_mul]
  exact exp_le_exp.mpr (by scl only [hu,b.obs_pos,b.hk0,b.hkX])

theorem full_cost (ℓ : ℕ) (hl : 2 ≤ ℓ) (i : b.Entry) :
    (ℓ:ℤ)^(b.k^10) + b.len i * ((ℓ:ℤ)^b.s)^(b.len i) ≤ (ℓ:ℤ)^(b.k^20) := by
  scl unfold [Dmax,M] only [hl,b.hsL,b.hLk,b.hk0,b.hk,b.len_le i]

end Budget

end EffectiveGranville.Descent
