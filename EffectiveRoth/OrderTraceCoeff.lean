module

public import EffectiveRoth.Interfaces
import EffectiveRoth.OrderTraceOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

noncomputable section
namespace EffectiveRoth
open Polynomial Real Matrix

namespace OrderTrace
variable {d : ℕ} {α h : ℝ} {c : ℤ}

private theorem det_bound (M : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℝ)
    (hm : ∀ i k, ‖M i k‖ ≤ w k) :
    ‖M.det‖ ≤ d.factorial * ∏ i, w i := by
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  have he : (d.factorial : ℝ) * ∏ i, w i =
      ∑ _ : Equiv.Perm (Fin d), ∏ i, w i := by
    simp [Fintype.card_perm]
  rw [he]
  apply Finset.sum_le_sum
  intro σ _
  have hs : ‖((σ.sign : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or σ.sign with hσ | hσ <;> simp [hσ]
  rw [norm_mul, hs, one_mul, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hm _ i)

public theorem root_pow (O : OrderData d α h c) (hh : 1 ≤ h) (j i : Fin d) :
    ‖O.roots j ^ i.val‖ ≤ exp (3 * d * h) := by
  rw [norm_pow]
  calc
    _ ≤ (exp (3*h)) ^ i.val := pow_le_pow_left₀ (norm_nonneg _) (O.bound j) _
    _ ≤ (exp (3*h)) ^ d := pow_le_pow_right₀ (one_le_exp (by linarith)) i.isLt.le
    _ = _ := by rw [← exp_nat_mul]; congr 1; ring

/-- Control a power coefficient by replacing its Vandermonde column with the
values, retaining just one factor of the bound for those values. -/
public theorem coeff_bound (O : OrderData d α h c) (hh : 1 ≤ h) (y : Fin d → ℤ)
    (t : ℝ) (hy : ∀ j, ‖aeval (O.roots j) (powerPoly y)‖ ≤ exp t) (i : Fin d) :
    |(y i : ℝ)| ≤ exp (t + 4 * d^2 * h) := by
  let V := vandermonde O.roots
  let b := fun j => aeval (O.roots j) (powerPoly y)
  let w := fun k => exp (3 * d * h) * (if k = i then exp t else 1)
  have he : (V.updateCol i b).det = (y i : ℂ) * V.det := by
    simpa only [V, b, eval_power, vandermonde_apply, smul_eq_mul] using
      (V.det_updateCol_sum i (fun k => (y k : ℂ)))
  have hm : ∀ j k, ‖(V.updateCol i b) j k‖ ≤ w k := by
    intro j k
    by_cases hk : k = i
    · subst k
      rw [updateCol_self]
      have h1 : 1 ≤ exp (3 * d * h) := one_le_exp (by have : 0 < h := lt_of_lt_of_le zero_lt_one hh; positivity)
      simpa [w, b] using
        ((hy j).trans (le_mul_of_one_le_left (exp_pos t).le h1))
    · rw [updateCol_ne hk]
      simpa [w, V, hk] using root_pow O hh j k
  have hf : (d.factorial : ℝ) ≤ exp (d^2 * h) := by
    have hd : (d : ℝ) ≤ exp (d*h) := by
      have := add_one_le_exp (d*h)
      nlinarith [show (0 : ℝ) ≤ d by positivity]
    calc
      _ ≤ (d : ℝ) ^ d := by exact_mod_cast Nat.factorial_le_pow d
      _ ≤ (exp (d*h)) ^ d := pow_le_pow_left₀ (by positivity) hd _
      _ = _ := by rw [← exp_nat_mul]; congr 1; ring
  calc
    _ ≤ ‖(V.updateCol i b).det‖ := by
      rw [he, norm_mul, Complex.norm_intCast]
      exact le_mul_of_one_le_right (abs_nonneg _) (det_lower O)
    _ ≤ d.factorial * ∏ k, w k := det_bound _ w hm
    _ = d.factorial * ((exp (3 * d * h)) ^ d * exp t) := by
      unfold w
      rw [Finset.prod_mul_distrib]
      simp
    _ ≤ exp (d^2 * h) * ((exp (3 * d * h)) ^ d * exp t) := by gcongr
    _ = _ := by rw [← exp_nat_mul, ← exp_add, ← exp_add]; congr 1; ring

end OrderTrace
end EffectiveRoth
