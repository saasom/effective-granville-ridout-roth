module

public import EffectiveRoth.Interfaces
public import EffectiveGranville.Trace
import EffectiveGranville.TraceWeight
import EffectiveGranville.RowBounds
import EffectiveRoth.OrderTraceCoeff
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! The target trace bound and the common divisor of the high rows. -/

noncomputable section
open EffectiveRoth
namespace EffectiveGranville.Descent
open Polynomial Real

namespace TargetGain

variable (b : Budget) (T : ℕ)

private def plain := ((b.C:ℝ)+3/b.k)*T*b.H
private def saved := ((b.M:ℝ)-b.δ/2+4*b.κ*b.ρ+3/b.k)*T*b.H
private def overhead := (1/(b.k:ℝ))*T*b.H

private lemma saved_nonneg : 0 ≤ saved b T := by
  have h : 0 ≤ (b.M:ℝ)-b.δ/2 := by scl unfold [Budget.M, Budget.δ] only [b.hL0]
  have hκ : 0 ≤ b.κ := b.hκ
  have hρ : 0 ≤ b.ρ := by unfold Budget.ρ; positivity
  have := b.hp
  unfold saved
  positivity

private lemma plain_nonneg : 0 ≤ plain b T := by
  have := b.hp
  unfold plain
  positivity

private lemma room : overhead b T + plain b T ≤ T*b.obs := by
  have hk : 1/(b.k:ℝ) + 3/b.k ≤ 1 := by scl only [b.hk0]
  unfold overhead plain Budget.obs
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk
    (Nat.cast_nonneg T)) b.hp.le]

private lemma large (hT : 1 ≤ T) :
    4*b.d^2*exp (3*b.d*b.h) < exp (overhead b T) := by
  have hd := b.hds.trans (b.hsL.trans b.hLk)
  scl unfold [overhead] only [b.hk0, hd, b.hh, b.hH, hT]

private lemma gain :
    saved b T + overhead b T + b.ρ*T*b.obs ≤ (↑(T-3*b.J T):ℝ)*(b.M*b.H) := by
  have h : 4*b.κ*b.ρ + 3/b.k + 1/b.k + 3*b.ρ*b.M + b.ρ*((b.C:ℝ)+1) ≤ b.δ/2 := by
    scl unfold [Budget.ρ, Budget.M, Budget.C, Budget.δ]
      only [b.hE, b.κ_le, b.hκ, b.hsL, b.hη1, b.hη, b.hL0, b.hk]
  have hj : (b.J T : ℝ) ≤ b.ρ*T := Nat.floor_le (by unfold Budget.ρ; positivity)
  have hn : T ≤ (T-3*b.J T) + 3*b.J T := by omega
  have hn' : (T:ℝ) ≤ ↑(T-3*b.J T) + 3*(b.J T:ℝ) := by exact_mod_cast hn
  have hd : (T:ℝ) - 3*b.ρ*T ≤ ↑(T-3*b.J T) := by linarith only [hj, hn']
  unfold saved overhead Budget.obs
  have hp := b.hp
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (Nat.cast_nonneg T)) hp.le, mul_le_mul_of_nonneg_right hd
      (by positivity : 0 ≤ b.M*b.H)]

private lemma big_trace (hT : 1 ≤ T) :
    2*b.d^2*exp (3*b.d*b.h) < exp (T*b.obs) := by
  have hp := (room b T)
  have he : overhead b T ≤ T*b.obs := by linarith only [hp, plain_nonneg b T]
  exact lt_of_le_of_lt (by gcongr; norm_num)
    ((large b T hT).trans_le (exp_le_exp.mpr he))

private lemma leakage (hT : 1 ≤ T) {B : ℝ} (hB : exp (T*b.obs)/2 ≤ B) :
    b.d*exp (3*b.d*b.h) * exp (plain b T) ≤ B := by
  have hd : 2*b.d*exp (3*b.d*b.h) ≤ exp (overhead b T) :=
    le_trans (by scl only [b.hd]) (large b T hT).le
  apply le_trans _ hB
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  calc
    _ = 2*b.d*exp (3*b.d*b.h) * exp (plain b T) := by ring
    _ ≤ exp (overhead b T) * exp (plain b T) := by gcongr
    _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr (room b T)

private lemma total_upper (hT : 1 ≤ T) {B : ℝ} (hB : B ≤ 2*exp (T*b.obs)) :
    B ≤ exp (2*T*b.obs) := by
  have h : 2 ≤ exp (T*b.obs) := by
    have h0 : 1 ≤ (T:ℝ)*b.obs := by scl unfold [Budget.obs] only [b.hH, b.hh, b.hk0, hT]
    linarith only [h0, add_one_le_exp (T*b.obs)]
  apply hB.trans
  rw [show 2*(T:ℝ)*b.obs = T*b.obs + T*b.obs by ring, exp_add]
  gcongr

private lemma cost_le : saved b T + overhead b T ≤ T*b.obs := by
  have hm : (b.M:ℝ) ≤ b.C := by scl unfold [Budget.M, Budget.C] only [b.hL0]
  have hp := b.hp
  have hr : 0 ≤ b.ρ*T*b.obs := by unfold Budget.ρ Budget.obs; positivity
  refine (le_add_of_nonneg_right hr).trans ((gain b T).trans ?_)
  unfold Budget.obs
  exact mul_le_mul (Nat.cast_le.mpr (Nat.sub_le _ _))
    (mul_le_mul_of_nonneg_right (hm.trans (by linarith)) hp.le) (by positivity)
    (Nat.cast_nonneg _)

variable {b T} {t : Target b} {v : Fin b.d → ℤ} {B : ℝ}

/-- The interpolation error is paid for even at the unsaved row bound.
Only the first embedding needs the stronger bound from (9). -/
private lemma weighted (hT : 1 ≤ T) (hB : exp (T*b.obs)/2 ≤ B)
    (j : Fin b.d) (x : ℂ)
    (hv : ‖polyValue v (t.O.roots j) - (if j.val = 0 then (exp (T*b.obs):ℂ) else 0)‖ ≤
      b.d * exp (3*b.d*b.h))
    (hx : ‖x‖ ≤ exp (plain b T)) (hs : j.val = 0 → ‖x‖ ≤ exp (saved b T)) :
    ‖polyValue v (t.O.roots j)‖ * ‖x‖ ≤ 4*B * exp (saved b T) := by
  have hp : 0 < B := lt_of_lt_of_le (by positivity) hB
  have he := leakage b T hT hB
  by_cases hj : j.val = 0
  · have hu : b.d * exp (3*b.d*b.h) ≤ B :=
      (le_mul_of_one_le_right (by positivity) (one_le_exp (plain_nonneg b T))).trans he
    simp only [hj, ↓reduceIte] at hv
    have hw := norm_le_norm_sub_add (polyValue v (t.O.roots j)) (exp (T*b.obs):ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)] at hw
    exact mul_le_mul (by linarith only [hu, hv, hB, hw, hp]) (hs hj) (norm_nonneg _)
      (by positivity)
  · simp only [hj, ↓reduceIte, sub_zero] at hv
    exact (mul_le_mul hv hx (norm_nonneg _) (by positivity)).trans
      (he.trans ((show B ≤ 4*B by linarith only [hp]).trans
        (le_mul_of_one_le_right (by positivity) (one_le_exp (saved_nonneg b T)))))

private lemma low_bound (u : TraceBasis t T) (hT : 1 ≤ T)
    (hB : exp (T*b.obs)/2 ≤ B)
    (hv : ∀ j : Fin b.d, ‖polyValue v (t.O.roots j) -
      (if j.val = 0 then (exp (T*b.obs):ℂ) else 0)‖ ≤ b.d * exp (3*b.d*b.h))
    (r : Fin b.d) (I : b.LowRow T) (k : b.FullCol T)
    (hx : ∀ j, ‖b.lowEntry T (t.O.roots j) t.z I k‖ ≤ exp (plain b T))
    (hs : ∀ j : Fin b.d, j.val = 0 →
      ‖b.lowEntry T (t.O.roots j) t.z I k‖ ≤ exp (saved b T)) :
    |(u.low v t.z r I k:ℝ)| ≤ exp (log B + (saved b T + overhead b T)) := by
  have hp : 0 < B := lt_of_lt_of_le (by positivity) hB
  rw [← Complex.norm_intCast, u.cast_low t.O.roots t.O.distinct t.O.root]
  calc
    _ ≤ ∑ _j : Fin b.d, exp (3*b.d*b.h) * (4*B * exp (saved b T)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [mul_assoc, norm_mul, norm_mul]
      exact mul_le_mul (OrderTrace.root_pow t.O b.hh j r)
        (weighted (t := t) hT hB j _ (hv j) (hx j) (hs j)) (by positivity) (exp_pos _).le
    _ = B * exp (saved b T) * (4*b.d*exp (3*b.d*b.h)) := by simp; ring
    _ ≤ B * exp (saved b T) * exp (overhead b T) := by
      have hd : 4*b.d*exp (3*b.d*b.h) ≤ exp (overhead b T) :=
        le_trans (by scl only [b.hd]) (large b T hT).le
      gcongr
    _ = _ := by rw [← add_assoc, exp_add, exp_add, exp_log hp]

private lemma size (hT : 1 ≤ T) (hb : B ≤ 2*exp (T*b.obs))
    {w : ℝ} (hw : w ≤ T*b.obs) :
    B * exp w ≤ exp (3*T*b.obs) := by
  calc
    _ ≤ exp (2*T*b.obs) * exp (T*b.obs) :=
      mul_le_mul (total_upper b T hT hb) (exp_le_exp.mpr hw) (exp_pos _).le (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

private lemma divisor_gain (t : Target b) {B : ℤ} (hB : 0 < B) :
    B * t.r.high^(T-3*b.J T) ≠ 0 ∧
    log (B:ℝ) + (saved b T + overhead b T) + b.ρ*T*b.obs ≤
      log |((B * t.r.high^(T-3*b.J T):ℤ):ℝ)| := by
  have hp : 0 < (B:ℝ) := by exact_mod_cast hB
  have ht : 0 < (t.r.high:ℝ) := (exp_pos _).trans_le t.gain
  have ht' : 0 < t.r.high := by exact_mod_cast ht
  refine ⟨(mul_pos hB (pow_pos ht' _)).ne', ?_⟩
  rw [Int.cast_mul, Int.cast_pow, abs_of_pos (by positivity), log_mul hp.ne'
    (pow_pos ht _).ne', log_pow, add_assoc]
  have hl : (b.M:ℝ)*b.H ≤ log t.r.high := (le_log_iff_exp_le ht).mpr t.gain
  exact add_le_add le_rfl ((gain b T).trans
    (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)))

end TargetGain
open TargetGain

/-- On the low rows the real trace has a saving, while the high rows
have a common integer divisor containing the very same trace. -/
public theorem target_gain {b : Budget} {t : Target b} {T : ℕ} (u : TraceBasis t T) (hT : 1 ≤ T) :
    ∃ v : Fin b.d → ℤ, u.total v ≠ 0 ∧
      (∀ alt r k, |(u.target v alt r k : ℝ)| ≤ exp (3*T*b.obs)) ∧
      ∃ (e : ℝ) (d : ℤ), d ≠ 0 ∧ (∀ r k, |(u.target v false r k:ℝ)| ≤ exp e) ∧
        (∀ r k, d ∣ u.target v true r k) ∧
        e + (1 / (b.L:ℝ)^200)*T*b.obs ≤ log |(d:ℝ)| := by
  obtain ⟨v, B, hB, hlo, hhi, he, hv⟩ :=
    trace_weight t.O b.hd b.hh (exp (T*b.obs)) (big_trace b T hT)
  have heq : u.total v = B := by
    have hc : (u.total v : ℂ) = (B:ℂ) :=
      (u.cast_total t.O.roots t.O.distinct t.O.root v).trans he.symm
    exact_mod_cast hc
  have hp : 0 < (B:ℝ) := by exact_mod_cast hB
  obtain ⟨hu, hd, hx, hs⟩ := target_rows t T hT
  let e := log (B:ℝ) + (saved b T + overhead b T)
  have hlow : ∀ r k, |(u.target v false r k:ℝ)| ≤ exp e := by
    rintro (I | ⟨r, I⟩) k
    · change |((0:ℤ):ℝ)| ≤ exp e
      simpa using (exp_pos e).le
    · exact low_bound u hT hlo hv r I (b.restrictCol T k)
        (fun j => hx j I _) (fun j hj => hs j hj I _)
  have hhigh : ∀ r k, |(u.target v true r k:ℝ)| ≤ exp (3*T*b.obs) := by
    rintro (I | y) k
    · change |((u.total v * b.highEntry T t.z I (b.restrictCol T k) : ℤ):ℝ)| ≤ _
      rw [heq, Int.cast_mul, abs_mul, abs_of_pos hp]
      have hw : plain b T ≤ T*b.obs :=
        (le_add_of_nonneg_left (by unfold overhead; have := b.hp; positivity)).trans (room b T)
      exact (mul_le_mul_of_nonneg_left (hu I _) hp.le).trans (size hT hhi hw)
    · change |((0:ℤ):ℝ)| ≤ _
      simpa using (exp_pos (3*T*b.obs)).le
  obtain ⟨hn, hg⟩ := divisor_gain (b := b) (T := T) t hB
  refine ⟨v, heq ▸ hB.ne', ?_, e, B*t.r.high^(T-3*b.J T), hn, hlow, ?_, hg⟩
  · rintro (_ | _) r k
    · refine (hlow r k).trans ?_
      unfold e
      rw [exp_add, exp_log hp]
      exact size hT hhi (cost_le b T)
    · exact hhigh r k
  · rintro (I | y) k
    · change B * t.r.high^(T-3*b.J T) ∣ u.total v * b.highEntry T t.z I (b.restrictCol T k)
      rw [heq]
      exact mul_dvd_mul_left _ (hd I _)
    · exact dvd_zero _

#print axioms target_gain

end EffectiveGranville.Descent
