module

public import EffectiveRoth.Interfaces
public import EffectiveRoth.Layout
public import EffectiveRoth.TaylorBounds
public import EffectiveRoth.OrderTraceCoeff
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

noncomputable section
namespace EffectiveRoth
open Polynomial (aeval)
open Real MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace RowEstimates

variable {b : Budget} {T : ℕ}

private lemma kk (b : Budget) : (0:ℝ) < b.k := by scl only [b.hk0]

private lemma kappa0 (b : Budget) : 0 ≤ b.κ := by
  unfold Budget.κ
  have := b.hη
  positivity

private lemma jrho (b : Budget) (T : ℕ) : (b.J T : ℝ) ≤ b.ρ * T :=
  Nat.floor_le (by unfold Budget.ρ; positivity)

private lemma jle (b : Budget) (T : ℕ) : (b.J T : ℝ) ≤ T := by
  refine (jrho b T).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) ?_)
  scl unfold [Budget.ρ] only [b.hL0]

private lemma rle (i : b.Block T) : (b.retained T i : ℝ) ≤ b.B * (T : ℝ) := by
  have h : b.retained T i ≤ b.B*T :=
    (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)).trans (Nat.div_mul_le_self _ _)
  exact_mod_cast h

private lemma Ble (b : Budget) : b.B ≤ b.E * b.A :=
  Nat.mul_le_mul_right _ (Nat.sub_le _ _)

private lemma low_exp_bound (i : b.Block T) : (b.lowExp T i : ℝ) ≤ b.k * (T:ℝ) := by
  have hb : b.B ≤ b.k := by
    scl unfold [Budget.A] only [Ble b, b.hes, b.hsL, b.hk, b.hL0]
  refine (Nat.cast_le.mpr (Nat.sub_le _ _)).trans ((rle i).trans ?_)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (Nat.cast_nonneg _)

private lemma high_exp_bound (b : Budget) (T : ℕ) : (b.highExp T : ℝ) ≤ b.k * (T:ℝ) := by
  refine (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
  scl only [b.hk0]

private lemma low_limit_le (i : b.Block T) : b.lowLimit T i ≤ b.highLimit T := by
  have h : (b.M:ℝ) - b.δ/2 + b.κ*(b.B + (1:ℝ)) ≤ b.C := by
    scl unfold [Budget.M, Budget.δ, Budget.κ, Budget.C, Budget.A]
      only [b.hη1, b.hη, b.hE, Ble b, b.hL0, b.hsL, b.hes]
  unfold Budget.lowLimit Budget.highLimit
  rw [mul_assoc (b.k:ℝ) (b.C:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg T))
  rw [add_mul, mul_assoc b.κ, add_mul, one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (rle i) (jle b T)) (kappa0 b))

private lemma dg_kappa (b : Budget) : (b.Dg : ℝ) ≤ b.k*b.κ := by
  have h : (b.Dg : ℝ) ≤ b.k*b.u/(b.d*b.E)+3 := by
    have hu : 0 ≤ b.u := le_trans (by norm_num) b.hu
    have hg := Nat.ceil_lt_add_one (by positivity : 0 ≤ b.k*b.u/(b.d*b.E))
    unfold Budget.Dg
    push_cast
    linarith
  refine h.trans ?_
  scl unfold [Budget.κ] only [b.hη, b.hu', b.hu, b.hd, b.hE, b.hes, b.hsL, b.hk, b.hL0]

private lemma low_fit (i : b.Block T) :
    (b.lowExp T i : ℝ)*b.Dg ≤ b.lowLimit T i := by
  have h : 0 ≤ (b.M:ℝ)-b.δ/2 := by scl unfold [Budget.M, Budget.δ] only [b.hL0]
  have he : (b.lowExp T i:ℝ) ≤ b.retained T i + (b.J T:ℝ) :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  refine (mul_le_mul he (dg_kappa b) (Nat.cast_nonneg _) (by positivity)).trans ?_
  rw [mul_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg h (Nat.cast_nonneg _)))
    (Nat.cast_nonneg _)

private lemma high_fit (b : Budget) (T : ℕ) :
    (b.highExp T : ℝ)*↑(b.k*b.M) ≤ b.highLimit T := by
  have h : (b.M:ℝ) ≤ b.C := by scl unfold [Budget.M, Budget.C] only [b.hL0]
  rw [Nat.cast_mul, mul_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
    (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.cast_nonneg _) (by positivity)

private lemma range_bound {e D n : ℕ} {x : ℝ} (hT : 1 ≤ T)
    (hf : (e:ℝ)*D ≤ x) (hn : n ≤ ⌈x⌉₊ - e*D + b.J T) :
    (e:ℝ)*D + n ≤ x + 2*T := by
  have he : e*D ≤ ⌈x⌉₊ := by exact_mod_cast hf.trans (Nat.le_ceil x)
  have h : e*D + n ≤ ⌈x⌉₊ + b.J T := by omega
  have h' : (e:ℝ)*D + n ≤ (⌈x⌉₊:ℝ) + b.J T := by exact_mod_cast h
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  linarith only [h', jle b T, ht, Nat.ceil_lt_add_one ((by positivity : (0:ℝ) ≤ e*D).trans hf)]

private lemma saving (i : b.Block T) :
    b.lowLimit T i - b.k*b.κ*↑(b.lowExp T i - b.J T) ≤
    b.k*((b.M:ℝ)-b.δ/2+4*b.κ*b.ρ)*T := by
  have h : b.retained T i + b.J T ≤ (b.lowExp T i - b.J T) + 4*b.J T := by
    unfold Budget.lowExp
    omega
  have h' : (b.retained T i:ℝ) + b.J T ≤ ↑(b.lowExp T i - b.J T) + 4*(b.J T:ℝ) :=
    by exact_mod_cast h
  have hs := mul_le_mul_of_nonneg_left
    (h'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (jrho b T) (by norm_num))))
    (mul_nonneg (Nat.cast_nonneg b.k) (kappa0 b))
  unfold Budget.lowLimit
  linarith only [hs]

private lemma degree_g (x : ℂ) : (b.gPoly x).totalDegree ≤ b.Dg := by
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  unfold Budget.codeG Budget.code
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro j _
  rw [map_mul, map_pow, map_X, map_X]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X, totalDegree_X_pow, add_comm]
  exact j.isLt

private lemma norm_code (i : b.Entry) :
    ‖(b.code i).map (Int.castRingHom ℂ)‖ ≤ (b.len i:ℝ) := by
  unfold Budget.code
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  have h : (b.len i:ℝ) = ∑ _j : Fin (b.len i), (1:ℝ) := by simp
  rw [h]
  apply Finset.sum_le_sum
  intro j _
  rw [map_mul, map_pow, map_X, map_X]
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (norm_pow_le _ _)
    (norm_nonneg _)).trans ?_)
  rw [norm_X, norm_X, one_pow, one_mul]

private lemma norm_g (t : Target b) (j : Fin b.d) :
    ‖b.gPoly (t.O.roots j)‖ ≤ exp (5*b.k*b.h) := by
  have h0 : 0 ≤ b.h := by linarith [b.hh]
  have hdk := b.hds.trans (b.hsL.trans b.hLk)
  have hd : (b.d:ℝ) ≤ b.k := by exact_mod_cast hdk
  have hk : (b.k:ℝ) ≤ exp (b.k*b.h) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) b.hh).trans
      (by linarith [add_one_le_exp ((b.k:ℝ)*b.h)])
  calc
    _ ≤ ∑ _i : Fin b.d, exp (3 * b.d * b.h) * b.Dg := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_mul_le _ _).trans ?_
      rw [MvPolynomial.norm_C]
      exact mul_le_mul (OrderTrace.root_pow t.O b.hh j i)
        (norm_code (.inr (.inl i))) (norm_nonneg _) (exp_pos _).le
    _ = b.d * (exp (3 * b.d * b.h) * b.Dg) := by simp
    _ ≤ exp (b.k*b.h) * (exp (3 * b.k * b.h) * exp (b.k*b.h)) := by
      exact mul_le_mul (hd.trans hk) (mul_le_mul (exp_le_exp.mpr (by gcongr))
        ((Nat.cast_le.mpr b.dg_le).trans hk) (Nat.cast_nonneg _) (exp_pos _).le)
        (by positivity) (exp_pos _).le
    _ = _ := by rw [← exp_add, ← exp_add]; congr 1; ring

private lemma eval_g (t : Target b) (x : ℂ) :
    eval (fun i => (t.z i : ℂ)) (b.gPoly x) = Polynomial.aeval x (powerPoly t.r.g) := by
  unfold Budget.gPoly powerPoly
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, eval_C, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, mul_comm]
  have h : eval t.z (b.codeG i) = t.r.g i := congrFun t.decode (.inr (.inl i))
  exact congrArg (· * x ^ i.val) ((map_eval (Int.castRingHom ℂ) t.z (b.codeG i)).symm.trans
    (congrArg (Int.castRingHom ℂ) h))

private lemma small_g (t : Target b) (j : Fin b.d) (hj : j.val = 0) :
    ‖eval (fun i => (t.z i : ℂ)) (b.gPoly (t.O.roots j))‖ ≤
      exp (5*b.k*b.h + b.Dg*(b.H/b.k+2) - b.κ*b.H) := by
  rw [eval_g]
  refine (t.small j hj).trans (exp_le_exp.mpr ?_)
  have hκ : b.κ ≤ b.u / b.E := by
    unfold Budget.κ Budget.u
    exact div_le_div_of_nonneg_right (by linarith [b.hη]) (Nat.cast_nonneg _)
  have hk : (0:ℝ) < b.k := by scl only [b.hk0]
  have hd : (b.d:ℝ) ≤ b.k := Nat.cast_le.mpr (b.hds.trans (b.hsL.trans b.hLk))
  have h₁ : 5 * b.d * b.h ≤ 5 * b.k * b.h := by have := b.hh; gcongr
  have h₂ : b.u/(b.d*b.E)*b.H ≤ b.Dg*(b.H/b.k+2) := by
    have hp := b.hp
    rw [show b.u/(b.d*b.E)*b.H = b.k*b.u/(b.d*b.E)*(b.H/b.k) by field_simp]
    have h : b.k*b.u/(b.d*b.E) ≤ b.Dg :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
    gcongr
    linarith
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_right hκ b.hp.le]

private lemma high_complex (z : b.Axis → ℤ) (I : b.HighRow T) (r : b.FullCol T) :
    |(b.highEntry T z I r:ℝ)| =
    ‖(translate (fun i => (z i:ℂ))
      (b.tPoly ^ b.highExp T * monomial I.val 1)).coeff r.val‖ := by
  rw [← Complex.norm_intCast]
  unfold Budget.highEntry Budget.highPoly Budget.tPoly
  change ‖(Int.castRingHom ℂ) _‖ = _
  rw [← coeff_map, map_translate, map_mul, map_pow, map_pow, map_X, map_monomial, map_one]
  rfl

private lemma high_divides (t : Target b) (I : b.HighRow T) (r : b.FullCol T) :
    b.t^(T-3*b.J T) ∣ b.highEntry T t.z I r := by
  have h := intact_dvd t.z b.tPoly (b.highExp T) (b.J T) I.val r.val r.le
  rw [show eval t.z b.tPoly = b.t by unfold Budget.tPoly Budget.t; rw [map_pow, eval_X, t.base],
    show b.highExp T - b.J T = T - 3*b.J T by unfold Budget.highExp; omega] at h
  exact h

section Taylor
variable {σ : Type} {z : σ → ℂ} {θ W N S : ℝ}
    {g : MvPolynomial σ ℂ} {D e J : ℕ} {I R : σ →₀ ℕ}

private lemma plain_eval (hz : ∀ i, ‖z i‖ ≤ θ) (hw : θ+1 ≤ exp W) (hθ : 0 ≤ θ)
    (hg : g.totalDegree ≤ D) (hn : ‖g‖ ≤ exp N) :
    ‖eval z g‖ ≤ exp (N + D*W - 0) := by
  have h1 := (le_add_of_nonneg_left hθ).trans hw
  rw [sub_zero, exp_add, exp_nat_mul]
  refine (norm_eval_le_pow h1 (fun i => (hz i).trans
    ((le_add_of_nonneg_right zero_le_one).trans hw)) g).trans ?_
  exact mul_le_mul hn (pow_le_pow_right₀ h1 hg) (by positivity) (exp_pos _).le

/-- W bounds the logarithmic label cost, N the coefficient cost, and S
the saving on each compulsory constant factor. -/
private lemma row_taylor [Fintype σ] (hz : ∀ i, ‖z i‖ ≤ θ) (hw : θ+1 ≤ exp W) (hθ : 0 ≤ θ)
    (hg : g.totalDegree ≤ D) (hn : ‖g‖ ≤ exp N) (hN : 0 ≤ N)
    (hs : ‖eval z g‖ ≤ exp (N + D*W - S)) (hR : R.degree ≤ J) :
    ‖(translate z (g ^ e * monomial I 1)).coeff R‖ ≤
      exp (((e:ℝ)*D + I.degree)*W - ↑(e-J)*S + e*(1+2*N)) := by
  refine (intact_taylor z θ hθ hz g D hg e J I R hR).trans ?_
  have h2 : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hm : max 1 ‖g‖ ≤ exp N := max_le (one_le_exp hN) hn
  calc
    _ ≤ exp 1 ^ e * exp W ^ ((e-(e-J))*D+I.degree) * exp N ^ e *
        exp (N + D*W - S) ^ (e-J) := by gcongr
    _ ≤ _ := by
      simp only [← exp_nat_mul, ← exp_add, exp_le_exp, Nat.cast_add, Nat.cast_mul,
        Nat.cast_sub (Nat.sub_le e J)]
      linarith only [mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.sub_le e J) : (↑(e-J):ℝ) ≤ e) hN]

end Taylor

private lemma target_labels (t : Target b) : ∀ i, ‖(t.z i:ℂ)‖ ≤ (b.θ:ℝ) := by
  intro i
  rw [Complex.norm_intCast]
  exact_mod_cast t.bound i

private lemma target_cost (b : Budget) : (b.θ:ℝ)+1 ≤ exp (b.H/b.k+2) := by
  rw [exp_add]
  have h2 : 2 ≤ exp 2 := by linarith [add_one_le_exp 2]
  exact (show (b.θ:ℝ)+1 ≤ exp (b.H/b.k)*2 by linarith [b.hbase_hi, b.hbase_large]).trans
    (mul_le_mul_of_nonneg_left h2 (exp_pos _).le)

private lemma helper_cost {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (b : Budget) :
    (ℓ:ℝ)^(b.k^20)+1 ≤ exp (((b.k:ℝ)^20+1)*log ℓ) := by
  have h : (2:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [add_mul, one_mul, exp_add, ← Nat.cast_pow b.k, exp_nat_mul, exp_log (by linarith)]
  have h1 : (1:ℝ) ≤ (ℓ:ℝ)^(b.k^20) := one_le_pow₀ (by linarith)
  nlinarith

private lemma size_bound {n : ℝ} (h : n ≤ b.highLimit T + 2*T) :
    n ≤ (b.k:ℝ)^2*T := by
  have hC : (b.k:ℝ)*b.C + 2 ≤ (b.k:ℝ)^2 := by
    scl unfold [Budget.C] only [b.hk, b.hL0]
  refine h.trans ?_
  unfold Budget.highLimit
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)

/-- Charge the ceiling and J to two units per T. The remaining unit
pays for the digit base overhead and the two coefficient norms. -/
private lemma target_exponent {n e a s l : ℝ}
    (hn : n ≤ b.highLimit T + 2*T) (he : e ≤ b.k*(T:ℝ))
    (hs : n - b.k*s*l ≤ b.k*a*T + 2*T) :
    n*(b.H/b.k+2) - l*(s*b.H) + e*(1+2*(5*b.k*b.h)) ≤ (a+3/b.k)*T*b.H := by
  have hk := kk b
  have hh := b.hh
  have hsmall : 2*(b.k:ℝ)^2 + b.k*(1+2*(5*b.k*b.h)) ≤ b.H/b.k := by
    scl only [b.hH, b.hk0, b.hh]
  have hrest : 2*n + e*(1+2*(5*b.k*b.h)) ≤ b.H/b.k*T := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg T))
    linarith only [size_bound hn, mul_le_mul_of_nonneg_right he
      (by positivity : 0 ≤ 1+2*(5*b.k*b.h))]
  have hmain := mul_le_mul_of_nonneg_right hs (div_nonneg b.hp.le hk.le)
  calc
    _ = (n - b.k*s*l)*(b.H/b.k) + (2*n + e*(1+2*(5*b.k*b.h))) := by field_simp; ring
    _ ≤ (b.k*a*T + 2*T)*(b.H/b.k) + b.H/b.k*T := add_le_add hmain hrest
    _ = _ := by field_simp; ring

private lemma helper_exponent {n e : ℝ} {ℓ : ℕ} (hl : b.h ≤ log ℓ)
    (hn : n ≤ b.highLimit T + 2*T) (he : e ≤ b.k*(T:ℝ)) :
    n*(((b.k:ℝ)^20+1)*log ℓ) + e*(1+2*(5*b.k*b.h)) ≤ (b.k:ℝ)^25*T*log ℓ := by
  have hh := b.hh
  have hlog := hh.trans hl
  have h' : (b.k:ℝ)^2*(((b.k:ℝ)^20+1)*log ℓ) + b.k*(1+2*(5*b.k*b.h)) ≤
      (b.k:ℝ)^25*log ℓ := by
    scl only [b.hk0, hh, hl]
  rw [mul_right_comm _ (T:ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg T))
  rw [add_mul _ _ (T:ℝ), mul_right_comm _ _ (T:ℝ), mul_right_comm (b.k:ℝ) _ (T:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_right (size_bound hn) (by positivity))
    (mul_le_mul_of_nonneg_right he (by positivity))

private lemma norm_nonneg_cost (b : Budget) : 0 ≤ 5*b.k*b.h := by
  have := b.hh
  positivity

private lemma norm_t (b : Budget) :
    ‖(b.tPoly : MvPolynomial b.Axis ℂ)‖ ≤ exp (5*b.k*b.h) := by
  unfold Budget.tPoly
  refine (norm_pow_le _ _).trans ?_
  rw [norm_X, one_pow]
  exact one_le_exp (norm_nonneg_cost b)

private lemma deg_t (b : Budget) :
    (b.tPoly : MvPolynomial b.Axis ℂ).totalDegree ≤ b.k*b.M :=
  (totalDegree_X_pow _ _).le

private lemma target_theta (b : Budget) : (0:ℝ) ≤ b.θ := (exp_pos _).le.trans b.hbase_lo

section Rows
variable {g : MvPolynomial b.Axis ℂ} {e D : ℕ} {I : b.Axis →₀ ℕ} {x : ℝ}

private lemma target_plain (t : Target b) (hT : 1 ≤ T) (r : b.FullCol T)
    (hg : g.totalDegree ≤ D) (hn : ‖g‖ ≤ exp (5*b.k*b.h))
    (he : (e:ℝ) ≤ b.k*(T:ℝ)) (hf : (e:ℝ)*D ≤ x) (hx : x ≤ b.highLimit T)
    (hi : I.degree ≤ ⌈x⌉₊ - e*D + b.J T) :
    ‖(translate (fun i => (t.z i:ℂ)) (g ^ e * monomial I 1)).coeff r.val‖ ≤
      exp (((b.C:ℝ)+3/b.k)*T*b.H) := by
  have hw := target_cost b
  have hz := target_labels t
  have hs := plain_eval hz hw (target_theta b) hg hn
  refine (row_taylor hz hw (target_theta b) hg hn (norm_nonneg_cost b) hs r.le).trans
    (exp_le_exp.mpr ?_)
  have h := (range_bound hT hf hi).trans (add_le_add hx le_rfl)
  simpa only [mul_zero, zero_mul, sub_zero] using
    (target_exponent (a := b.C) (s := 0) (l := ↑(e - b.J T)) h he
      (by simpa only [Budget.highLimit, mul_zero, zero_mul, sub_zero] using h))

private lemma helper_plain (hT : 1 ≤ T) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hl : b.h ≤ log ℓ)
    (z : b.Axis → ℤ) (hz : ∀ i, |z i| ≤ (ℓ:ℤ)^(b.k^20)) (r : b.FullCol T)
    (hg : g.totalDegree ≤ D) (hn : ‖g‖ ≤ exp (5*b.k*b.h))
    (he : (e:ℝ) ≤ b.k*(T:ℝ)) (hf : (e:ℝ)*D ≤ x) (hx : x ≤ b.highLimit T)
    (hi : I.degree ≤ ⌈x⌉₊ - e*D + b.J T) :
    ‖(translate (fun i => (z i:ℂ)) (g ^ e * monomial I 1)).coeff r.val‖ ≤
      exp ((b.k:ℝ)^25*T*log ℓ) := by
  have hz' : ∀ i, ‖(z i:ℂ)‖ ≤ (ℓ:ℝ)^(b.k^20) := by
    intro i
    rw [Complex.norm_intCast]
    exact_mod_cast hz i
  have hw := helper_cost hℓ b
  have hs := plain_eval hz' hw (by positivity) hg hn
  refine (row_taylor hz' hw (by positivity) hg hn (norm_nonneg_cost b) hs r.le).trans
    (exp_le_exp.mpr ?_)
  rw [mul_zero, sub_zero]
  exact helper_exponent hl ((range_bound hT hf hi).trans (add_le_add hx le_rfl)) he

end Rows

private lemma target_saved (t : Target b) (hT : 1 ≤ T) (j : Fin b.d) (hj : j.val = 0)
    (I : b.LowRow T) (r : b.FullCol T) :
    ‖b.lowEntry T (t.O.roots j) t.z I r‖ ≤
      exp (((b.M:ℝ)-b.δ/2+4*b.κ*b.ρ+3/b.k)*T*b.H) := by
  refine (row_taylor (I := I.2.val) (e := b.lowExp T I.1) (target_labels t)
    (target_cost b) (target_theta b) (degree_g _) (norm_g t j) (norm_nonneg_cost b)
    (small_g t j hj) r.le).trans (exp_le_exp.mpr ?_)
  have h := range_bound hT (low_fit I.1) I.2.le
  apply target_exponent (h.trans (add_le_add (low_limit_le I.1) le_rfl)) (low_exp_bound I.1)
  linarith only [h, saving I.1]

end RowEstimates

open RowEstimates

/-- Equation (9) on the full column range, together with the common high divisor. -/
public theorem target_rows {b : Budget} (t : Target b) (T : ℕ) (hT : 1 ≤ T) :
    (∀ I r, |(b.highEntry T t.z I r:ℝ)| ≤ exp (((b.C:ℝ)+3/b.k)*T*b.H)) ∧
    (∀ I r, b.t^(T-3*b.J T) ∣ b.highEntry T t.z I r) ∧
    (∀ j I r, ‖b.lowEntry T (t.O.roots j) t.z I r‖ ≤ exp (((b.C:ℝ)+3/b.k)*T*b.H)) ∧
    (∀ j : Fin b.d, j.val = 0 → ∀ I r, ‖b.lowEntry T (t.O.roots j) t.z I r‖ ≤
       exp (((b.M:ℝ)-b.δ/2+4*b.κ*b.ρ+3/b.k)*T*b.H)) := by
  refine ⟨?_, high_divides t, ?_, target_saved t hT⟩
  · intro I r
    rw [high_complex]
    exact target_plain t hT r (deg_t b) (norm_t b) (high_exp_bound b T)
      (high_fit b T) le_rfl I.le
  · intro j I r
    exact target_plain t hT r (degree_g _) (norm_g t j) (low_exp_bound I.1)
      (low_fit I.1) (low_limit_le I.1) I.2.le

/-- Raw helper bounds, before weighting, tracing, and column translation. -/
public theorem helper_rows {b : Budget} (t : Target b) (T : ℕ) (hT : 1 ≤ T)
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hl : b.h ≤ log ℓ) (z : b.Axis → ℤ)
    (hz : ∀ x, |z x| ≤ (ℓ:ℤ)^(b.k^20)) :
    (∀ I r, |(b.highEntry T z I r:ℝ)| ≤ exp ((b.k:ℝ)^25*T*log ℓ)) ∧
    (∀ j I r, ‖b.lowEntry T (t.O.roots j) z I r‖ ≤ exp ((b.k:ℝ)^25*T*log ℓ)) := by
  constructor
  · intro I r
    rw [high_complex]
    exact helper_plain hT hℓ hl z hz r (deg_t b) (norm_t b) (high_exp_bound b T)
      (high_fit b T) le_rfl I.le
  · intro j I r
    exact helper_plain hT hℓ hl z hz r (degree_g _) (norm_g t j) (low_exp_bound I.1)
      (low_fit I.1) (low_limit_le I.1) I.2.le

#print axioms target_rows
#print axioms helper_rows

end EffectiveRoth
