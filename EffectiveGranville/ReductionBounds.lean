module

public import EffectiveGranville.Scale
import EffectiveRoth.Derivative
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Numerical estimates for converting a violation into the descent budget. -/

namespace EffectiveGranville.Descent
open Real EffectiveRoth.Bounds

private theorem margin {E A : ℝ} (hE : 10000 ≤ E) (hA : E ≤ A) :
    2*A*(1+3/E) + 2 ≤ A*(1-10/E)*(2+4999/E) := by
  have he : 0 < E := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hE (show 0 ≤ A by linarith),
    mul_le_mul_of_nonneg_left hA he.le]

/-- Combine archimedean contact and the finite excess before subtracting the
rounding loss in the number of digits. -/
public theorem reduction_balance {s E k m : ℕ} {H h u V R M D : ℝ}
    (hm : 1 ≤ m) (he : E = 10000 * m) (hes : E ≤ s) (hsk : s ≤ k)
    (hh : 1 ≤ h) (hH : (k:ℝ)^100*h ≤ H) (hu : 0 ≤ u)
    (harch : D*H - V ≤ u*H + h) (hbad : (2+1/(m:ℝ)/2)*H ≤ D*H - R)
    (hfin : ((s^6:ℕ):ℝ)*(1-10/(E:ℝ))*(V-R) ≤ M) :
    2*(s:ℝ)^6*(1+3/(E:ℝ)) + 1 ≤
      (⌊k*M/H⌋₊:ℝ)/k + u/E * ((E-4:ℕ):ℝ) * s^6 := by
  have hE : 10000 ≤ E := he ▸ Nat.le_mul_of_pos_right _ hm
  have hE' : (10000:ℝ) ≤ E := by exact_mod_cast hE
  have hEp : (0:ℝ) < E := by linarith
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hHp : 0 < H := by scl only [hH,hh,hk]
  have hsmall : h ≤ H/E := by scl only [hH,hh,hE,hes,hsk]
  have hη : 1/(m:ℝ)/2 = 5000/E := by
    rw [he, Nat.cast_mul, Nat.cast_ofNat]
    have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
    field_simp
    ring
  rw [hη] at hbad
  have hsum : (2+4999/(E:ℝ))*H ≤ V - R + u*H := by
    rw [div_eq_mul_inv] at hbad hsmall ⊢
    linarith only [hbad, harch, hsmall]
  have hcoef : 0 ≤ (s:ℝ)^6 * (1-10/(E:ℝ)) := by
    apply mul_nonneg (by positivity)
    exact sub_nonneg.mpr ((div_le_iff₀ hEp).mpr (by linarith))
  push_cast at hfin
  have hsum' := mul_le_mul_of_nonneg_left hsum hcoef
  have hu' : (s:ℝ)^6 * (1-10/(E:ℝ)) * u ≤ u/E * ((E-4:ℕ):ℝ) * s^6 := by
    rw [Nat.cast_sub (by omega : 4 ≤ E), Nat.cast_ofNat]
    field_simp
    nlinarith [mul_nonneg hu (pow_nonneg (Nat.cast_nonneg (α:=ℝ) s) 6)]
  have hmid : (s:ℝ)^6 * (1-10/(E:ℝ)) * (2+4999/(E:ℝ)) ≤
      M/H + u/E * ((E-4:ℕ):ℝ) * s^6 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hHp]
    linarith only [hsum', hfin, mul_le_mul_of_nonneg_right hu' hHp.le]
  have hfloor : M/H ≤ (⌊k*M/H⌋₊:ℝ)/k + 1 := by
    have hf := (Nat.lt_floor_add_one ((k:ℝ)*M/H)).le
    rw [mul_div_assoc] at hf
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hk)
    rw [mul_add, mul_div_cancel₀ _ (zero_lt_one.trans_le hk).ne', mul_one]
    exact hf.trans (by rw [← mul_div_assoc]; gcongr)
  have hA : (E:ℝ) ≤ (s:ℝ)^6 :=
    (Nat.cast_le.mpr hes).trans (by exact_mod_cast Nat.le_self_pow (by decide : (6:ℕ) ≠ 0) s)
  linarith only [margin hE' hA, hmid, hfloor]

public theorem reduction_gap {s d k L : ℕ} {M H V : ℝ}
    (hs : 10^10 ≤ s) (hd : d ≤ s) (hL : s^10 ≤ L)
    (hH : 0 < H) (hval : V ≤ ((d:ℝ)+1)*H)
    (hmass : M ≤ ((s^6:ℕ):ℝ)*V) :
    ⌊k*M/H⌋₊ ≤ k * L^2 := by
  have hdim : ((s^6:ℕ):ℝ)*((d:ℝ)+1) ≤ (L:ℝ)^2 := by scl only [hd, hs, hL]
  have hM := mul_le_mul_of_nonneg_left hval (Nat.cast_nonneg (s^6))
  rw [← mul_assoc] at hM
  have hm := hmass.trans (hM.trans (mul_le_mul_of_nonneg_right hdim hH.le))
  apply Nat.floor_le_of_le
  rw [Nat.cast_mul, Nat.cast_pow, div_le_iff₀ hH, mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)

variable {d m : ℕ}

public theorem degree_le_length (d : ℕ) (hm : 1 ≤ m) : d ≤ s d m := by
  have he : 1 ≤ E m := by unfold E; omega
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 10^10)).trans
    ((Nat.le_mul_of_pos_right _ he).trans (length_lt d m).le)

public theorem square_le_length (hd : 2 ≤ d) (m : ℕ) : E m ^ 2 ≤ s d m := by
  refine le_trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := E m)).le _) ?_
  rw [← pow_mul, mul_comm (E m)]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _
    (hd.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 10^10))))

public theorem length_power (hd : 2 ≤ d) (hm : 1 ≤ m) : s d m ^ 10 ≤ L d m := by
  let v := s d m
  have hv : 10 ≤ v := le_trans (by decide) (length_large hd hm)
  refine le_trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := v)).le _) ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) ((by nlinarith : v * 10 ≤ v^2).trans
    Nat.lt_two_pow_self.le)

/-- The lower edge of the window still absorbs the height of the order. -/
public theorem order_window (hd : 2 ≤ d) (hm : 1 ≤ m) {h H : ℝ}
    (hh : 1 ≤ h) (hH : h * EffectiveRoth.rothCutoff d m ≤ H) :
    (k d m:ℝ)^100 * ((d:ℝ)^10*h) ≤ exp (-400 * (X d m:ℝ)) * H := by
  have hk : (k d m:ℝ) ≤ X d m := Nat.cast_le.mpr ((k_le_n _ _).trans (n_le_X hd hm))
  have hd' : (d:ℝ) ≤ X d m :=
    (Nat.cast_le.mpr ((degree_le_length d hm).trans ((length_le_S _ _).trans
      (S_le_k _ _)))).trans hk
  refine le_trans ?_ (window_lower hd hm hh hH)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hh)
  refine (mul_le_mul (pow_mono_exp _ (Nat.cast_nonneg _) 100)
    (pow_mono_exp _ (Nat.cast_nonneg _) 10) (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  push_cast
  linarith [X_one hd hm]

public theorem supports_of_rank {r : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) (hr : r ≤ d) :
    (2*(8*(s d m)^6+1))^(4^(s d m-1)) ≤ L d m ∧
    12 + 8 * ((r:ℝ) + d) ≤ 1 / (E m : ℝ) * log (s d m) := by
  refine ⟨EffectiveRoth.fits _ (le_trans (by decide) (length_large hd hm)), ?_⟩
  have hE : (0:ℝ) < E m := Nat.cast_pos.mpr (by unfold E; omega)
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hr' : (r:ℝ) ≤ d := Nat.cast_le.mpr hr
  unfold s
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  field_simp
  nlinarith [log_two_gt_d9]

end EffectiveGranville.Descent
