module

public import EffectiveRoth.Interfaces
import EffectiveRoth.OrderTraceOrder
import EffectiveRoth.OrderTraceCoeff
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Trace
import OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section
open EffectiveRoth
namespace EffectiveGranville.Descent
open Polynomial Real

variable {d : ℕ} {α h : ℝ} {c : ℤ}

/-- Dividing over the reals keeps all coefficients real. The quotient cannot vanish
at the first root as well as the others, since its degree is less than `d`. -/
private theorem real_isolator (O : OrderData d α h c) (j₀ : Fin d) (hj₀ : j₀.val = 0)
    (R : ℝ) : ∃ P : ℝ[X], P.natDegree < d ∧
      ∀ j, aeval (O.roots j) P = if j = j₀ then (R : ℂ) else 0 := by
  let x : ℝ := c * α
  let F := O.F.map (algebraMap ℤ ℝ)
  have hx : O.roots j₀ = algebraMap ℝ ℂ x := by
    rw [O.first j₀ hj₀]
    simp [x]
  have hF : ∀ j, aeval (O.roots j) F = 0 := fun j =>
    (aeval_map_algebraMap ℝ _ _).trans (O.root j)
  have hroot : F.IsRoot x := isRoot_of_aeval_algebraMap_eq_zero (S := ℂ) (hx ▸ hF j₀)
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hroot
  have hn : Q ≠ 0 := by
    intro he
    apply (O.monic.map (algebraMap ℤ ℝ)).ne_zero
    change F = 0
    rw [hQ, he, mul_zero]
  have hdeg : Q.natDegree < d := by
    have he : F.natDegree = d := (O.monic.natDegree_map _).trans O.degree
    rw [hQ, natDegree_mul (X_sub_C_ne_zero x) hn, natDegree_X_sub_C] at he
    omega
  have hother (j : Fin d) (hj : j ≠ j₀) : aeval (O.roots j) Q = 0 := by
    have he := hF j
    rw [hQ, map_mul, map_sub, aeval_X, aeval_C, ← hx] at he
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (O.distinct.ne hj))
  have hn₀ : Q.eval x ≠ 0 := by
    intro he
    apply Polynomial.map_ne_zero (f := algebraMap ℝ ℂ) hn
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ O.distinct
    · intro j
      rw [eval_map_algebraMap]
      by_cases hj : j = j₀
      · rw [hj, hx, aeval_algebraMap_apply_eq_algebraMap_eval, he, map_zero]
      · exact hother j hj
    · rw [Fintype.card_fin]
      exact natDegree_map_le.trans_lt hdeg
  refine ⟨C (R / Q.eval x) * Q, (natDegree_C_mul_le _ _).trans_lt hdeg, fun j => ?_⟩
  rw [map_mul, aeval_C]
  split
  · rename_i hj
    rw [hj, hx, aeval_algebraMap_apply_eq_algebraMap_eval, ← map_mul, div_mul_cancel₀ _ hn₀]
    rfl
  · rename_i hj
    rw [hother j hj, mul_zero]

/-- Rounding in the power basis costs at most one root-power bound per coefficient. -/
private theorem round_isolator (O : OrderData d α h c) (hh : 1 ≤ h)
    (P : ℝ[X]) (hp : P.natDegree < d) :
    ∃ v : Fin d → ℤ, ∀ j, ‖aeval (O.roots j) (powerPoly v) - aeval (O.roots j) P‖ ≤
      d * exp (3*d*h) := by
  refine ⟨fun i => round (P.coeff i.val), fun j => ?_⟩
  have he : aeval (O.roots j) P = ∑ i : Fin d, (P.coeff i.val : ℂ) * O.roots j ^ i.val := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow' hp,
      ← Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i) * X ^ i) d]
    simp
  rw [OrderTrace.eval_power, he, ← Finset.sum_sub_distrib]
  apply (norm_sum_le_of_le _ (n := fun _ => exp (3*d*h)) ?_).trans (by simp)
  intro i _
  rw [← sub_mul, norm_mul]
  have hround : ‖(round (P.coeff i.val) : ℂ) - (P.coeff i.val : ℂ)‖ ≤ 1 := by
    rw [norm_sub_rev, ← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact (abs_sub_round _).trans (by norm_num)
  exact (mul_le_mul_of_nonneg_right hround (norm_nonneg _)).trans
    (by rw [one_mul]; exact OrderTrace.root_pow O hh j i)

/-- The rounded real interpolation polynomial singles out the first embedding
up to a uniform error, and its integral trace is comparable to `R`. -/
public theorem trace_weight {d : ℕ} {α h : ℝ} {c : ℤ} (O : OrderData d α h c)
    (hd : 1 ≤ d) (hh : 1 ≤ h) (R : ℝ) (hR : 2*d^2*exp (3*d*h) < R) :
    ∃ v : Fin d → ℤ, ∃ B : ℤ, 0 < B ∧ R/2 ≤ (B:ℝ) ∧ (B:ℝ) ≤ 2*R ∧
      (B:ℂ) = ∑ j, aeval (O.roots j) (powerPoly v) ∧
      ∀ j : Fin d, ‖aeval (O.roots j) (powerPoly v) - (if j.val = 0 then (R:ℂ) else 0)‖ ≤
        d * exp (3*d*h) := by
  let j₀ : Fin d := ⟨0, by omega⟩
  obtain ⟨P, hp, he⟩ := real_isolator O j₀ rfl R
  obtain ⟨v, hv⟩ := round_isolator O hh P hp
  let B := (OrderTrace.mult O (powerPoly v)).trace
  have hB : (B : ℂ) = ∑ j, aeval (O.roots j) (powerPoly v) :=
    OrderTrace.trace_eq O (powerPoly v)
  have hsum : ∑ j, aeval (O.roots j) P = (R : ℂ) := by simp [he]
  have herr : |(B : ℝ) - R| ≤ d * (d * exp (3*d*h)) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_intCast,
      hB, ← hsum, ← Finset.sum_sub_distrib]
    exact (norm_sum_le_of_le _ (n := fun _ => d * exp (3*d*h)) (fun j _ => hv j)).trans
      (by simp)
  have hb : 0 < (B : ℝ) ∧ R/2 ≤ (B : ℝ) ∧ (B : ℝ) ≤ 2*R := by
    scl only [hR, herr]
  refine ⟨v, B, by exact_mod_cast hb.1, hb.2.1, hb.2.2, hB, fun j => ?_⟩
  have hj : j.val = 0 ↔ j = j₀ := show j.val = j₀.val ↔ j = j₀ from Fin.val_inj
  simpa only [hj, he] using hv j

#print axioms trace_weight

end EffectiveGranville.Descent
