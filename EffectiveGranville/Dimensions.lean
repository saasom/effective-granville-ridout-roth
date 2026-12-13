module

public import EffectiveRoth.Interfaces
public import EffectiveGranville.Layout
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Algebra.Order.Floor.Semifield

/-! Row and column dimensions for the grouped Taylor matrices. -/

noncomputable section
open EffectiveRoth
namespace EffectiveGranville.Descent
open Polynomial Filter Real
open OAI.NumberTheory.Transcendence.PolyAction

private theorem J_eq_div (b : Budget) (T : ℕ) :
    b.J T = T / b.L^200 := by
  unfold Budget.J Budget.ρ
  rw [one_div, inv_mul_eq_div, ← Nat.cast_pow, Nat.floor_div_eq_div]

private theorem low_le_high (b : Budget) (T : ℕ) (hJ : 1 ≤ b.J T) (i : b.Block T) :
    b.lowLimit T i ≤ b.highLimit T := by
  have hJT : b.J T ≤ T := by rw [J_eq_div]; exact Nat.div_le_self _ _
  have ht := hJ.trans hJT
  have hi : b.retained T i ≤ b.B * T :=
    (Nat.mul_le_mul_right (b.J T) (Nat.le_of_lt_succ i.isLt)).trans (Nat.div_mul_le_self _ _)
  have hB : b.B ≤ b.E * b.A := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  unfold Budget.lowLimit Budget.highLimit
  rw [mul_assoc (b.k : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  scl unfold [Budget.δ, Budget.M, Budget.C, Budget.A]
    only [b.hL0, b.hsL, b.hes, b.hE, b.hη, b.κ_le, b.hκ, b.hsL, b.hη1, hB, hi, hJT, ht]

public theorem row_ranges (b : Budget) (T : ℕ) (hJ : 1 ≤ b.J T) :
    b.highRange T ≤ b.k^2*T ∧ ∀ i, b.lowRange T i ≤ b.k^2*T := by
  have hJT : b.J T ≤ T := by rw [J_eq_div]; exact Nat.div_le_self _ _
  have hbound : b.k * b.C + 1 ≤ b.k^2 := by
    scl unfold [Budget.C] only [b.hL0, b.hk]
  have h (x : ℝ) (hx : x ≤ b.highLimit T) (e : ℕ) :
      ⌈x⌉₊ - e + b.J T ≤ b.k^2*T := by
    have hceil : ⌈x⌉₊ ≤ b.k * b.C * T := Nat.ceil_le.mpr (by
      push_cast
      exact hx)
    refine (Nat.add_le_add ((Nat.sub_le _ _).trans hceil) hJT).trans ?_
    simpa only [add_mul, one_mul] using Nat.mul_le_mul_right T hbound
  exact ⟨h _ le_rfl _, fun i => h _ (low_le_high b T hJ i) _⟩

private theorem T_lt (b : Budget) (T : ℕ) : T < b.k * (b.J T + 1) := by
  rw [J_eq_div]
  have hp : 0 < b.L^200 := by scl only [b.hL0]
  exact (Nat.lt_mul_div_succ T hp).trans_le (Nat.mul_le_mul_right _ b.hk)

/-- With only the budget inequality L^200 ≤ k, the block count is still
polynomial in k, which suffices after taking logarithms. -/
private theorem block_count (b : Budget) (T : ℕ) (hJ : 1 ≤ b.J T) :
    1 + b.d * Fintype.card (b.Block T) ≤ b.k^4 := by
  have ht : T ≤ 2 * b.k * b.J T := by
    refine (T_lt b T).le.trans ?_
    rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hq : b.B * T / b.J T ≤ b.B * (2 * b.k) := by
    apply Nat.div_le_of_le_mul
    rw [mul_comm (b.J T), mul_assoc]
    exact Nat.mul_le_mul_left _ ht
  have hB : b.B ≤ b.E * b.A := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  rw [Fintype.card_fin]
  refine (Nat.add_le_add_left (Nat.mul_le_mul_left b.d (Nat.add_le_add_right hq 1)) 1).trans ?_
  scl unfold [Budget.A] only [hB, b.hes, b.hds, b.hsL, b.hk, b.hL0]

private theorem mon_box (σ : Type) [Fintype σ] (n : ℕ) :
    (n / Fintype.card σ + 1)^Fintype.card σ ≤ Fintype.card (Mon σ n) := by
  classical
  let f (x : σ → Fin (n / Fintype.card σ + 1)) : Mon σ n :=
    ⟨Finsupp.equivFunOnFinite.symm (fun i => (x i).val), by
      rw [Finsupp.degree_eq_sum]
      have hs := Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => Nat.le_of_lt_succ (x i).isLt)
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hs
      exact hs.trans (Nat.div_mul_le_self _ _)⟩
  have hinj : Function.Injective f := by
    intro x y h
    have h' := Finsupp.equivFunOnFinite.symm.injective (congrArg Mon.val h)
    exact funext fun i => Fin.ext (congrFun h' i)
  simpa using Fintype.card_le_of_injective f hinj

/-- The same row estimate works with the side of the inner column box
(for the aspect ratio) and with T itself (for polynomial growth). -/
private theorem row_count (b : Budget) (T : ℕ) (hJ : 1 ≤ b.J T)
    (u : ℕ) (hu : b.k^2*T + 1 ≤ b.k^6*u) :
    Fintype.card (b.Row T) ≤ b.k^(4 + 6 * Fintype.card b.Axis) * u^Fintype.card b.Axis := by
  obtain ⟨hHi, hLo⟩ := row_ranges b T hJ
  have hbox (n : ℕ) (hn : n ≤ b.k^2*T) :
      Fintype.card (Mon b.Axis n) ≤ (b.k^6*u)^Fintype.card b.Axis :=
    (Mon.card_le _ _).trans (Nat.pow_le_pow_left ((Nat.add_le_add_right hn 1).trans hu) _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hbox _ (hLo i))
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma]
  refine (Nat.add_le_add (hbox _ hHi) (Nat.mul_le_mul_left _ hsum)).trans ?_
  rw [pow_add, pow_mul, mul_assoc, ← mul_pow]
  simpa only [add_mul, one_mul, mul_assoc] using
    Nat.mul_le_mul_right ((b.k^6*u)^Fintype.card b.Axis) (block_count b T hJ)

private theorem aspect_count (b : Budget) (T : ℕ) (hJ : 1 ≤ b.J T) :
    Fintype.card (b.Row T) ≤ b.k^(4 + 6 * Fintype.card b.Axis) * Fintype.card (b.Col T) := by
  let u := b.j₀ T / Fintype.card b.Axis + 1
  have hf : 0 < Fintype.card b.Axis := Fintype.card_pos
  have hj : b.j₀ T + 1 ≤ Fintype.card b.Axis * u := Nat.lt_mul_div_succ _ hf
  have hj' : b.J T + 1 ≤ 2 * (b.j₀ T + 1) := by unfold Budget.j₀; omega
  have ht : T < b.k * (2 * (Fintype.card b.Axis * u)) :=
    (T_lt b T).trans_le (Nat.mul_le_mul_left _ (hj'.trans (Nat.mul_le_mul_left 2 hj)))
  have hu : b.k^2*T + 1 ≤ b.k^6*u := by
    have hu' : 1 ≤ u := Nat.succ_pos _
    scl only [ht, b.card_bound, hu', b.hk0]
  exact (row_count b T hJ u hu).trans (Nat.mul_le_mul_left _ (mon_box b.Axis (b.j₀ T)))

private theorem aspect (b : Budget) (a : Frame b) (T : ℕ) (hJ : 1 ≤ b.J T) :
    log (Fintype.card (b.Row T)) ≤ a.P.σ.n + log (Fintype.card (b.Col T)) := by
  have hk : 0 < b.k := by scl only [b.hk0]
  have hr : 0 < Fintype.card (b.Row T) := Fintype.card_pos
  have hc : 0 < Fintype.card (b.Col T) := Fintype.card_pos
  refine (log_le_log (Nat.cast_pos.mpr hr) (Nat.cast_le.mpr (aspect_count b T hJ))).trans ?_
  rw [Nat.cast_mul, Nat.cast_pow, log_mul (by positivity) (by positivity), log_pow]
  apply add_le_add_left
  refine le_trans ?_ a.hn
  push_cast
  scl only [b.hk0, b.card_bound]

private theorem eventually_pow_le_exp (n : ℕ) :
    ∀ᶠ T : ℕ in atTop, (T : ℝ)^n ≤ exp T := by
  have h := (isLittleO_pow_exp_atTop (n := n)).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with T hT
  simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) T) n),
    abs_of_pos (exp_pos _)] using hT

public theorem dimensions (b : Budget) (a : Frame b) :
    ∀ᶠ T : ℕ in atTop, Fintype.card (b.Row T) ≤ T^(b.k^2+1) ∧
      Fintype.card (b.Col T) ≤ T^(b.k^2+1) ∧
      log (Fintype.card (b.Row T)) ≤ a.P.σ.n + log (Fintype.card (b.Col T)) ∧
      log (Fintype.card (b.FullCol T)) ≤ T := by
  filter_upwards [eventually_ge_atTop b.k, eventually_ge_atTop (b.k^(4+6*Fintype.card b.Axis)),
    eventually_pow_le_exp (b.k^2+1)] with T hk hmul hexp
  have hT : 0 < T := lt_of_lt_of_le (by scl only [b.hk0]) hk
  have hL : 1 < b.L^200 := by scl only [b.hL0]
  have hJ : 1 ≤ b.J T := by
    rw [J_eq_div, Nat.one_le_div_iff (zero_lt_one.trans hL)]
    exact b.hk.trans hk
  have hJT : b.J T + 1 ≤ T := by
    rw [J_eq_div]
    exact Nat.div_lt_self hT hL
  have hcols (n : ℕ) (hn : n ≤ b.J T) : Fintype.card (Mon b.Axis n) ≤ T^(b.k^2+1) :=
    (Mon.card_le _ _).trans ((Nat.pow_le_pow_left ((Nat.add_le_add_right hn 1).trans hJT) _).trans
      (Nat.pow_le_pow_right hT (b.card_bound.trans (Nat.le_succ _))))
  refine ⟨?_, hcols _ (Nat.div_le_self _ _), aspect b a T hJ, ?_⟩
  · have hu : b.k^2*T + 1 ≤ b.k^6*T := by scl only [hT, b.hk0]
    refine (row_count b T hJ T hu).trans ?_
    rw [pow_succ T (b.k^2), mul_comm (T^(b.k^2))]
    exact Nat.mul_le_mul hmul (Nat.pow_le_pow_right hT b.card_bound)
  · apply (log_le_iff_le_exp (Nat.cast_pos.mpr Fintype.card_pos)).mpr
    exact le_trans (by exact_mod_cast hcols _ le_rfl) hexp

end EffectiveGranville.Descent

#print axioms EffectiveGranville.Descent.row_ranges
#print axioms EffectiveGranville.Descent.dimensions
