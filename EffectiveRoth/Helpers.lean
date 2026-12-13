module

public import EffectiveRoth.Target
public import EffectiveRoth.OrderLift
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Tactic.Linarith

/-! Exact simultaneous arithmetic lifts. The norm is the target norm,
whereas the multiplier of the short rows is recomputed at the new base. -/

public section
namespace EffectiveRoth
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

theorem row_lift_size (ℓ : ℕ) (hl : 2 ≤ ℓ) (i : b.RowIx)
    (θ a q u w : ℤ) (hθ : |θ| ≤ (ℓ:ℤ)^b.s)
    (ha : |a| ≤ (ℓ:ℤ)^(b.s^5)) (hq : |q| ≤ (ℓ:ℤ)^(b.s^5))
    (hu : |u| ≤ (ℓ:ℤ)^b.s) (hw : |w| ≤ (ℓ:ℤ)^b.s) :
    |u * a^i.val * q^(b.L-i.val) + θ^(b.k*b.M) * w| ≤ (ℓ:ℤ)^(b.k^10) := by
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, abs_pow]
  have h1 : 1 ≤ (ℓ:ℤ)^(b.s^5) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ ℓ))
  have hai := (pow_le_pow_left₀ (abs_nonneg _) ha i.val).trans
    (pow_le_pow_right₀ h1 (show i.val ≤ b.L by have := i.isLt; omega))
  have hqi := (pow_le_pow_left₀ (abs_nonneg _) hq (b.L-i.val)).trans
    (pow_le_pow_right₀ h1 (Nat.sub_le _ _))
  refine (add_le_add (mul_le_mul (mul_le_mul hu hai (by positivity) (by positivity))
    hqi (by positivity) (by positivity)) (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hθ _)
    hw (by positivity) (by positivity))).trans ?_
  scl unfold [M] only [hl,b.hsL,b.hLk,b.hk0,b.hk]

theorem full_cost (ℓ : ℕ) (hl : 2 ≤ ℓ) (i : b.Entry) :
    (ℓ:ℤ)^(b.k^10) + b.len i * ((ℓ:ℤ)^b.s)^(b.len i) ≤ (ℓ:ℤ)^(b.k^20) := by
  scl unfold [Dmax,M] only [hl,b.hsL,b.hLk,b.hk0,b.hk,b.len_le i]

end Budget

namespace Target
variable {b : Budget} (r : Target b)

theorem helper (ℓ : ℕ) (hℓ : ℓ.Prime) (hl : (b.k:ℝ)^100 * b.h ≤ log ℓ) :
    ∃ z : b.Axis → ℤ, ∃ v : Values b, v.Equations r.O.F r.c r.N (z none) ∧
      b.read z = v.val ∧ (∀ x, (ℓ:ℤ)^b.s ∣ z x - r.z x) ∧
      ∀ x, |z x| ≤ (ℓ:ℤ)^(b.k^20) := by
  have hl2 := hℓ.two_le
  have hn : |r.N| < (ℓ:ℤ) := by
    have hp : 5*(b.d:ℝ)^2*b.h < log ℓ := by
      scl only [hl,b.hh,b.hds,b.hsL,b.hLk,b.hk0]
    exact_mod_cast r.hN.trans_lt ((lt_log_iff_exp_lt (Nat.cast_pos.mpr hℓ.pos)).mp hp)
  have hh : b.h ≤ log ℓ := by scl only [hl,b.hh,b.hk0]
  obtain ⟨a,q,g,y,he,ha,hq,hg,hy,ha',hq',hg',hy'⟩ :=
    order_lift r.O r.r.a r.r.q r.N r.r.g r.r.y b.E b.s ℓ b.hd b.hds b.hes
      (le_trans (by decide) b.hs) b.hh hℓ hh r.hc hn r.hn r.hnorm r.eqs.1
  let m := (ℓ:ℤ)^b.s
  have hm : 0 < m := by unfold m; positivity
  have hmod (x : ℤ) : |x % m| ≤ m := by
    rw [abs_of_nonneg (Int.emod_nonneg _ hm.ne')]
    exact (Int.emod_lt_of_pos _ hm).le
  let θ := b.θ % m
  let u := fun j => r.r.u j % m
  let w := fun j i => r.r.w j i % m
  let v : Matrix b.RowIx b.RowIx ℤ := Matrix.of fun j i =>
    u j * a^i.val * q^(b.L-i.val) + θ^(b.k*b.M) * w j i
  let R : Values b := ⟨a,q,g,y,u,v,Matrix.of w⟩
  have hvc (j i) : m ∣ v j i - r.r.v j i := by
    rw [r.eqs.2]
    apply Int.modEq_iff_dvd.mp
    exact ((((Int.mod_modEq _ _).symm.mul ((Int.modEq_iff_dvd.mpr ha).pow _)).mul
      ((Int.modEq_iff_dvd.mpr hq).pow _)).add
      (((Int.mod_modEq _ _).symm.pow _).mul (Int.mod_modEq _ _).symm))
  have hcon : ∀ i, m ∣ R.val i - b.read r.z i := by
    rw [r.decode]
    rintro (i | i | i | i | ⟨j,i⟩ | ⟨j,i⟩)
    · change m ∣ (if i = 0 then a else q) - (if i = 0 then r.r.a else r.r.q)
      split <;> assumption
    · exact hg i
    · exact hy i
    · exact Int.modEq_iff_dvd.mp (Int.mod_modEq _ _).symm
    · exact hvc j i
    · exact Int.modEq_iff_dvd.mp (Int.mod_modEq _ _).symm
  have hθc : m ∣ θ - r.z none := by
    rw [r.base]; exact Int.modEq_iff_dvd.mp (Int.mod_modEq _ _).symm
  obtain ⟨z,hz,hr,hs,ht⟩ := b.encode_helper r.z R.val m θ hm (hmod _) hθc hcon
  refine ⟨z, R, by rw [hz]; exact ⟨he,fun _ _ => rfl⟩, hr, hs, ?_⟩
  have hm' : m ≤ (ℓ:ℤ)^(b.k^10) := by
    scl unfold [m] only [hl2,b.hsL,b.hLk,b.hk0]
  have hs' : (ℓ:ℤ)^(b.s^5) ≤ (ℓ:ℤ)^(b.k^10) := by
    scl only [hl2,b.hsL,b.hLk,b.hk0]
  have hv : ∀ i, |R.val i| ≤ (ℓ:ℤ)^(b.k^10) := by
    rintro (i | i | i | i | ⟨j,i⟩ | ⟨j,i⟩)
    · change |if i = 0 then a else q| ≤ _
      split
      · exact ha'.trans hs'
      · exact hq'.trans hs'
    · exact (hg' i).trans hm'
    · exact (hy' i).trans hs'
    · exact (hmod _).trans hm'
    · exact b.row_lift_size ℓ hl2 i _ _ _ _ _ (hmod _) ha' hq' (hmod _) (hmod _)
    · exact (hmod _).trans hm'
  rintro (_ | ⟨i,j⟩)
  · rw [hz]
    exact (hmod _).trans (by scl unfold [m] only [hl2,b.hsL,b.hLk,b.hk0])
  · exact (ht i j).trans ((add_le_add_left (hv i) _).trans (b.full_cost ℓ hl2 i))

end Target
end EffectiveRoth
