module

public import EffectiveRoth.Normalization
public import EffectiveRoth.Window
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-! Isolate inequalities from the definitions of the tower constants. -/

@[expose] public section
noncomputable section
namespace EffectiveRoth
open Real

structure Budget where
  d : ℕ
  m : ℕ
  s : ℕ
  E : ℕ
  L : ℕ
  k : ℕ
  X : ℕ
  h : ℝ
  H : ℝ
  hd : 3 ≤ d
  hm : 1 ≤ m
  hs : 10^10 ≤ s
  he : E = 10000 * m
  hds : d ≤ s
  hes : E ≤ s
  hL : s^10 ≤ L
  hk : L^200 ≤ k
  hkX : k ≤ X
  hh : 1 ≤ h
  hH : (k : ℝ)^100 * h ≤ H

namespace Budget
variable (b : Budget)

def M := b.L ^ 2
def A := b.s ^ 6
def C := b.L ^ 100
def B := (b.E - 4) * b.A
def η := 1 / (b.m : ℝ)
def u := 2 + b.η / 2
def κ := (2 + b.η / 3) / b.E
def δ := 1 / (b.L : ℝ)^20
def ρ := 1 / (b.L : ℝ)^200
def obs := (b.C + 1 : ℝ) * b.H
def θ := (⌈exp (b.H / b.k)⌉₊ : ℤ)
def t := b.θ ^ (b.k * b.M)
def Dg := ⌈b.k * b.u / (b.d * b.E)⌉₊ + 2
def Dy := ⌈b.k * (1 - b.u / b.d)⌉₊ + 2
def Dv := b.k * (b.M - 1) + 3
def Dmax := b.k * (b.M + 1)

theorem hE : 10000 ≤ b.E := by rw [b.he]; exact Nat.le_mul_of_pos_right _ b.hm
theorem hsL : b.s ≤ b.L := (Nat.le_self_pow (by decide : (10:ℕ) ≠ 0) b.s).trans b.hL
theorem hLk : b.L ≤ b.k := (Nat.le_self_pow (by decide : (200:ℕ) ≠ 0) b.L).trans b.hk
theorem hL0 : 10^10 ≤ b.L := b.hs.trans b.hsL
theorem hk0 : 10^10 ≤ b.k := b.hL0.trans b.hLk
theorem hp : 0 < b.H := by scl only [b.hH, b.hh, b.hk0]
theorem hη : 0 < b.η := by scl unfold [η] only [b.hm]
theorem hη1 : b.η ≤ 1 := by scl unfold [η] only [b.hm]
theorem hu : 2 ≤ b.u := by unfold u; linarith [b.hη]
theorem hu' : b.u ≤ 5/2 := by unfold u; linarith [b.hη1]
theorem hbase : 2 ≤ b.θ := by scl unfold [θ] only [b.hH, b.hh, b.hk0]
theorem hbase_lo : exp (b.H/b.k) ≤ (b.θ : ℝ) := by
  unfold θ
  rw [Int.cast_natCast]
  exact Nat.le_ceil _
theorem hbase_hi : (b.θ : ℝ) ≤ exp (b.H/b.k) + 1 := by
  unfold θ
  rw [Int.cast_natCast]
  exact (Nat.ceil_lt_add_one (exp_pos _).le).le
theorem hbase_large : 4 ≤ exp (b.H/b.k) := by scl only [b.hH, b.hh, b.hk0]
theorem log_base : log b.θ ≤ b.H/b.k + exp (-b.H/b.k) := by
  have hθ : (0:ℝ) < b.θ := (exp_pos _).trans_le b.hbase_lo
  apply (log_le_iff_le_exp hθ).mpr
  rw [exp_add, neg_div, exp_neg]
  apply b.hbase_hi.trans
  have hx := mul_le_mul_of_nonneg_left (add_one_le_exp (exp (b.H/b.k))⁻¹) (exp_pos (b.H/b.k)).le
  rwa [mul_add, mul_inv_cancel₀ (exp_pos _).ne', mul_one, add_comm] at hx
theorem log_t : log b.t ≤ b.M * b.H + 1 := by
  unfold t
  rw [Int.cast_pow, log_pow, Nat.cast_mul]
  have hk : (0:ℝ) < b.k := by scl only [b.hk0]
  have he : (b.k : ℝ)*b.M * exp (-b.H/b.k) ≤ 1 := by
    scl unfold [M] only [b.hH, b.hh, b.hk0, b.hLk]
  refine (mul_le_mul_of_nonneg_left b.log_base (by positivity : 0 ≤ (b.k : ℝ)*b.M)).trans ?_
  rw [mul_add, show (b.k : ℝ)*b.M*(b.H/b.k) = b.M*b.H by field_simp]
  exact add_le_add_right he _
theorem ht : exp (b.M * b.H) ≤ (b.t : ℝ) := by
  unfold t
  rw [Int.cast_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le b.hbase_lo _)
  rw [← exp_nat_mul, Nat.cast_mul]
  have hk : (0:ℝ) < b.k := by scl only [b.hk0]
  exact le_of_eq (congrArg exp (by field_simp))

end Budget
namespace ExceptionData
open Bounds
variable (e : ExceptionData)

theorem lower : (k e.f.natDegree e.m : ℝ)^100 * height e.f ≤ log e.q := by
  have hw := k_budget e.hd e.m_pos e.hh e.large.le
  have hq : 0 ≤ log e.q :=
    log_nonneg (by exact_mod_cast (show 1 ≤ e.q from e.pos))
  exact hw.trans (mul_le_of_le_one_left hq (exp_le_one_iff.mpr (by
    linarith [X_one e.hd e.m_pos])))

def budget : Budget where
  d := e.f.natDegree
  m := e.m
  s := s e.f.natDegree e.m
  E := E e.m
  L := L e.f.natDegree e.m
  k := k e.f.natDegree e.m
  X := X e.f.natDegree e.m
  h := height e.f
  H := log e.q
  hd := e.degree
  hm := e.m_pos
  hs := length_large e.hd e.m_pos
  he := rfl
  hds := by
    have h := length_lt e.f.natDegree e.m
    have he : 1 ≤ E e.m := by unfold E; have := e.m_pos; omega
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 10^10)).trans
      ((Nat.le_mul_of_pos_right _ he).trans h.le)
  hes := length_multiple e.hd e.m
  hL := by
    let v := s e.f.natDegree e.m
    have hv : 10 ≤ v := le_trans (by decide) (length_large e.hd e.m_pos)
    refine le_trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := v)).le _) ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((by nlinarith : v * 10 ≤ v^2).trans
      Nat.lt_two_pow_self.le)
  hk := S_le_k _ _
  hkX := (k_le_n _ _).trans (n_le_X e.hd e.m_pos)
  hh := e.hh
  hH := e.lower

end ExceptionData
end EffectiveRoth
