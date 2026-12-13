module

public import EffectiveRoth.Interfaces
import EffectiveRoth.OrderTraceOrder
import EffectiveRoth.OrderTraceCoeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
open EffectiveRoth
namespace EffectiveGranville.Descent
open Polynomial Real Matrix

namespace OrderTrace
open EffectiveRoth.OrderTrace
variable {d : ℕ} {α h : ℝ} {c : ℤ}

/-- Partition the range into equal half-open intervals. -/
private theorem close_pair {ι : Type} [Fintype ι] (x : ι → ℝ) (B : ℝ)
    (hB : 0 < B) (hx : ∀ i, |x i| ≤ B) (m : ℕ) (hm : 0 < m)
    (hc : m < Fintype.card ι) :
    ∃ i j, i ≠ j ∧ |x i - x j| * m ≤ 3 * B := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let z := fun i => (x i + B) * m / (3 * B)
  have hz (i) : 0 ≤ z i := by
    have : 0 ≤ x i + B := by linarith [(abs_le.mp (hx i)).1]
    exact div_nonneg (mul_nonneg this hm'.le) (by positivity)
  have hu (i) : ⌊z i⌋₊ < m := by
    apply (Nat.floor_lt (hz i)).mpr
    apply (div_lt_iff₀ (by positivity : 0 < 3 * B)).mpr
    rw [mul_comm (m : ℝ)]
    exact mul_lt_mul_of_pos_right (by linarith [(abs_le.mp (hx i)).2]) hm'
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (⟨⌊z i⌋₊, hu i⟩ : Fin m)) (by simpa using hc)
  have he' : ⌊z i⌋₊ = ⌊z j⌋₊ := congrArg Fin.val he
  have ha : |z i - z j| ≤ 1 := by
    have hl := Nat.floor_le (hz i)
    have hh := Nat.lt_floor_add_one (z i)
    rw [he'] at hl hh
    exact abs_sub_le_iff.mpr (by
      constructor <;> linarith [Nat.floor_le (hz j), Nat.lt_floor_add_one (z j)])
  refine ⟨i,j,hij,?_⟩
  unfold z at ha
  rw [← sub_div, ← sub_mul, add_sub_add_right_eq_sub, abs_div, abs_mul,
    abs_of_pos hm', abs_of_pos (by positivity : 0 < 3*B)] at ha
  simpa only [one_mul] using (div_le_iff₀ (by positivity : 0 < 3 * B)).mp ha

private theorem eval_bound (O : OrderData d α h c) (hh : 1 ≤ h) (g : Fin d → ℤ)
    (t : ℝ) (hg : ∀ i, |(g i : ℝ)| ≤ t) (j : Fin d) :
    ‖aeval (O.roots j) (powerPoly g)‖ ≤ d * (t * exp (3 * d * h)) := by
  rw [eval_power]
  apply (norm_sum_le _ _).trans
  have hs := Finset.sum_le_card_nsmul Finset.univ
    (fun i => ‖(g i : ℂ) * O.roots j ^ i.val‖) (t * exp (3 * d * h))
    (fun i _ => by
      rw [norm_mul, Complex.norm_intCast]
      exact mul_le_mul (hg i) (root_pow O hh j i) (norm_nonneg _)
        ((abs_nonneg _).trans (hg i)))
  simpa using hs

private theorem cost (hd : 1 ≤ d) (hh : 1 ≤ h) (s : ℝ) :
    3 * (d * (exp (s + log 2) * exp (3 * d * h))) ≤ exp (5*d*h + s) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx : 2 * d ≤ exp (d*h) := by
    have hx' : 1 + d / 2 ≤ exp (d*h/2) := by nlinarith [add_one_le_exp (d*h/2)]
    rw [show (d:ℝ)*h = d*h/2 + d*h/2 by ring, exp_add]
    nlinarith [sq_nonneg ((d:ℝ)/2 - 1), exp_pos (d*h/2)]
  have hc : 6 * d ≤ exp (2*d*h) := by
    rw [show (2:ℝ)*d*h = d*h + d*h by ring, exp_add]
    have hx2 : 2.7 ≤ exp (d*h) := by
      exact le_trans (by linarith [exp_one_gt_d9] : 2.7 ≤ exp 1) (exp_le_exp.mpr (by nlinarith))
    have hx3 : 2.5*d ≤ exp (d*h) := by
      have he := add_one_le_exp (d*h-1)
      rw [show (d:ℝ)*h = 1 + (d*h-1) by ring, exp_add]
      exact mul_le_mul (by linarith [exp_one_gt_d9]) (by nlinarith) (by positivity) (exp_pos _).le
    nlinarith
  rw [exp_add s, exp_log (by norm_num : (0:ℝ) < 2)]
  calc
    _ = 6 * d * (exp (3*d*h) * exp s) := by ring
    _ ≤ exp (2*d*h) * (exp (3*d*h) * exp s) := by gcongr
    _ = _ := by rw [← exp_add, ← exp_add]; congr 1; ring


/-- Small value at a distinguished real root. The uniform estimate absorbs
the rounding cost, so the exponents cancel exactly in the norm. -/
public theorem small_value (O : OrderData d α h c) (hd : 1 ≤ d) (hh : 1 ≤ h)
    (s : ℝ) (hs : 0 ≤ s) (j₀ : Fin d) (hj₀ : j₀.val = 0) :
    ∃ g : Fin d → ℤ, g ≠ 0 ∧
      (∀ i, |(g i : ℝ)| ≤ exp (s + log 2)) ∧
      (∀ j, ‖aeval (O.roots j) (powerPoly g)‖ ≤ exp (5*d*h + s)) ∧
      ‖aeval (O.roots j₀) (powerPoly g)‖ ≤ exp (5*d*h + s - d*s) := by
  let R := ⌈exp s⌉₊
  have hr : 0 < R := Nat.ceil_pos.mpr (exp_pos s)
  have hru : (R : ℝ) ≤ exp (s + log 2) := by
    rw [exp_add, exp_log (by norm_num : (0 : ℝ) < 2)]
    unfold R
    linarith [Nat.ceil_lt_add_one (exp_pos s).le, one_le_exp hs]
  let B : ℝ := d * (exp (s + log 2) * exp (3 * d * h))
  have hB : 0 < B := by
    have : 0 < d := by omega
    unfold B
    positivity
  let v := fun (r : Fin d → Fin (R+1)) i => ((r i).val : ℤ)
  let x := fun r => ∑ i, (v r i : ℝ) * (c * α) ^ i.val
  have hv (r i) : 0 ≤ (v r i : ℝ) ∧ (v r i : ℝ) ≤ exp (s + log 2) := by
    simp only [v, Int.cast_natCast]
    exact ⟨by positivity, le_trans (by exact_mod_cast Nat.le_of_lt_succ (r i).isLt) hru⟩
  have hcast (r) : (x r : ℂ) = aeval (O.roots j₀) (powerPoly (v r)) := by
    simp [x, eval_power, O.first j₀ hj₀]
  have hx (r) : |x r| ≤ B := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast]
    apply eval_bound O hh
    intro i
    rw [abs_of_nonneg (hv r i).1]
    exact (hv r i).2
  have hcard : R ^ d < Fintype.card (Fin d → Fin (R+1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.pow_lt_pow_left (by omega) (by omega)
  obtain ⟨r,t,hne,hpair⟩ := close_pair x B hB hx _ (pow_pos hr d) hcard
  let g := fun i => v r i - v t i
  have hg : g ≠ 0 := by
    intro he
    apply hne
    funext i
    apply Fin.ext
    have hi := congrFun he i
    simpa [g, v, sub_eq_zero] using hi
  have hgb (i) : |(g i : ℝ)| ≤ exp (s + log 2) := by
    rw [show g i = v r i - v t i from rfl, Int.cast_sub]
    exact abs_sub_le_iff.mpr (by constructor <;> linarith [(hv r i).1, (hv r i).2,
      (hv t i).1, (hv t i).2])
  have hcost : 3 * B ≤ exp (5*d*h + s) := cost hd hh s
  refine ⟨g, hg, hgb, fun j => (eval_bound O hh g _ hgb j).trans (by linarith), ?_⟩
  have he : aeval (O.roots j₀) (powerPoly g) = ((x r - x t : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, hcast, hcast, eval_power, eval_power, eval_power]
    simp [g, sub_mul, Finset.sum_sub_distrib]
  rw [he, Complex.norm_real, Real.norm_eq_abs, exp_sub,
    le_div_iff₀ (exp_pos _), exp_nat_mul]
  apply le_trans _ (hpair.trans hcost)
  rw [Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le (Nat.le_ceil _) _) (abs_nonneg _)

end OrderTrace
end EffectiveGranville.Descent
