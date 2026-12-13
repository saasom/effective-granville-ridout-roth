module

public import EffectiveRoth.Interfaces
public import EffectiveGranville.Trace
import EffectiveGranville.RowBounds
import EffectiveRoth.OrderTraceCoeff
import EffectiveRoth.OrderTraceOrder
import OAI.NumberTheory.Transcendence.Arith.Scl

/-! Size of the integral helper after tracing and column translation. -/

open EffectiveRoth
namespace EffectiveGranville.Descent
open Polynomial Real

namespace HelperCost

private theorem sum_bound {ι : Type} [Fintype ι] {x : ι → ℂ} {D E : ℝ}
    (hd : (Fintype.card ι : ℝ) ≤ exp D) (hx : ∀ j, ‖x j‖ ≤ exp E) :
    ‖∑ j, x j‖ ≤ exp (D + E) := by
  refine (norm_sum_le_of_le _ (n := fun _ => exp E) (fun j _ => hx j)).trans ?_
  simpa [exp_add] using mul_le_mul_of_nonneg_right hd (exp_pos E).le

private theorem mul_bound {x y : ℂ} {A B : ℝ}
    (hx : ‖x‖ ≤ exp A) (hy : ‖y‖ ≤ exp B) : ‖x*y‖ ≤ exp (A+B) := by
  rw [norm_mul, exp_add]
  exact mul_le_mul hx hy (norm_nonneg _) (exp_pos _).le

private theorem fin_card (d : ℕ) : (Fintype.card (Fin d) : ℝ) ≤ exp d := by
  rw [Fintype.card_fin]
  exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

variable {b : Budget} {t : Target b} {a : Frame b} {T : ℕ}

/-- Each power coefficient contributes one root power, and the low trace
contributes a second one. The high trace needs only the first. -/
private theorem stack_bound (u : TraceBasis t T) (w : Fin b.d → ℤ) (z : b.Axis → ℤ)
    {W R : ℝ} (hw : ∀ n, ‖(w n : ℂ)‖ ≤ exp W)
    (hh : ∀ I r, |(b.highEntry T z I r : ℝ)| ≤ exp R)
    (hl : ∀ j I r, ‖b.lowEntry T (t.O.roots j) z I r‖ ≤ exp R)
    (r : b.Row T) (k : b.FullCol T) :
    ‖((u.stack w z false - u.stack w z true) r k : ℂ)‖ ≤
      exp (b.d + (3*b.d*b.h + (b.d + (W + 3*b.d*b.h)) + R)) := by
  have hv (j : Fin b.d) :
      ‖polyValue w (t.O.roots j)‖ ≤ exp (b.d + (W + 3*b.d*b.h)) := by
    rw [polyValue, OrderTrace.eval_power]
    exact sum_bound (fin_card _) fun n => mul_bound (hw n) (OrderTrace.root_pow t.O b.hh j n)
  rcases r with I | ⟨i,I⟩
  · simp only [Matrix.sub_apply, TraceBasis.stack, Matrix.of_apply, Sum.elim_inl,
      Bool.false_eq_true, ↓reduceIte, zero_sub, Int.cast_neg, norm_neg, Int.cast_mul]
    rw [u.cast_total t.O.roots t.O.distinct t.O.root, Finset.sum_mul]
    refine sum_bound (fin_card _) fun j => mul_bound ((hv j).trans (exp_le_exp.mpr ?_)) ?_
    · exact le_add_of_nonneg_left (by have := b.hh; positivity)
    · rw [Complex.norm_intCast]
      exact hh I k
  · simp only [Matrix.sub_apply, TraceBasis.stack, Matrix.of_apply, Sum.elim_inr,
      Bool.false_eq_true, ↓reduceIte, sub_zero]
    rw [u.cast_low t.O.roots t.O.distinct t.O.root]
    exact sum_bound (fin_card _) fun j =>
      mul_bound (mul_bound (OrderTrace.root_pow t.O b.hh j i) (hv j)) (hl j I k)

private theorem exponent (a : Frame b) (i : Fin a.P.σ.N) (hT : 1 ≤ T)
    (hl : b.h ≤ log (a.P.prime i)) :
    (T:ℝ) + ((b.d + (3*b.d*b.h + (b.d + (T*log (a.P.prime i) + 3*b.d*b.h)) +
      (b.k:ℝ)^25*T*log (a.P.prime i))) + T*log (a.P.prime i)) ≤
      exp (-160*(b.X:ℝ))*T*b.obs := by
  refine le_trans (b := (b.k:ℝ)^30*T*log (a.P.prime i)) ?_ ?_
  · scl only [b.hds.trans (b.hsL.trans b.hLk), b.hk0, b.hh, hl, hT]
  · scl only [a.hi i, b.obs_pos, b.hk0, b.hkX]

end HelperCost

/-- The helper matrix at every non-target label meets the O2 height bound. -/
public theorem helper_cost {b : Budget} {t : Target b} {a : Frame b} {T : ℕ}
    (l : Labels t a) (u : TraceBasis t T) (hT : 1 ≤ T)
    (hcol : log (Fintype.card (b.FullCol T)) ≤ T)
    (i : Fin a.P.σ.N) (hi : i ≠ a.P.star) (w : Fin b.d → ℤ)
    (M : Matrix (b.FullCol T) (b.Col T) ℤ)
    (hw : ∀ n, |w n| ≤ (a.P.prime i:ℤ)^(a.P.prec T))
    (hM : ∀ r k, |M r k| ≤ (a.P.prime i:ℤ)^(a.P.prec T)) :
    ∀ r k, |(u.helper w (l.z i) M r k : ℝ)| ≤ exp (exp (-160*(b.X:ℝ))*T*b.obs) := by
  have hl : b.h ≤ log (a.P.prime i) := by scl only [a.lo i, b.hk0, b.hh]
  have hp : (a.P.prec T : ℝ) ≤ T := by
    have h : (a.P.prec T : ℝ) ≤ exp (-10*a.P.X)*T := Nat.floor_le (by positivity)
    rw [a.hX] at h
    exact h.trans (mul_le_of_le_one_left (Nat.cast_nonneg _)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))))
  have residue (x : ℤ) (hx : |x| ≤ (a.P.prime i:ℤ)^(a.P.prec T)) :
      ‖(x : ℂ)‖ ≤ exp (T*log (a.P.prime i)) := by
    refine le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hp
      (zero_le_one.trans (b.hh.trans hl))))
    rw [Complex.norm_intCast, exp_nat_mul, exp_log (Nat.cast_pos.mpr (a.primes i).pos)]
    exact_mod_cast hx
  obtain ⟨hh, hlow⟩ := helper_rows t T hT _ (a.primes i).two_le hl (l.z i) (l.tiny i hi)
  have hs := HelperCost.stack_bound u w (l.z i) (fun n => residue _ (hw n)) hh hlow
  intro r k
  rw [← Complex.norm_intCast, TraceBasis.helper, Matrix.mul_apply, Int.cast_sum]
  refine le_trans ?_ (exp_le_exp.mpr (HelperCost.exponent a i hT hl))
  refine HelperCost.sum_bound ((le_exp_log _).trans (exp_le_exp.mpr hcol)) fun j => ?_
  rw [Int.cast_mul]
  exact HelperCost.mul_bound (hs r j) (residue _ (hM j k))

#print axioms helper_cost

end EffectiveGranville.Descent
