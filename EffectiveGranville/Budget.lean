module

public import EffectiveRoth.Normalization
public import EffectiveRoth.Window
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-! Isolate inequalities from the definitions of the tower constants. -/

@[expose] public section
noncomputable section
open EffectiveRoth
namespace EffectiveGranville.Descent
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
  u : ℝ
  gap : ℕ
  deg : ℕ
  hd : 1 ≤ d
  hu : 0 ≤ u
  hu' : u ≤ d
  hgap : gap ≤ k * L^2
  hdeg : deg ≤ s
  he2 : E^2 ≤ s
  balance : 2 * (s:ℝ)^6 * (1 + 3/(E:ℝ)) + 1 ≤ (gap:ℝ)/k + u/E * ((E-4:ℕ):ℝ) * s^6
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

def M := 2*b.L ^ 2
def A := b.s ^ 6
def C := b.L ^ 100
def B := (b.E - 4) * b.A
def η := 1 / (b.m : ℝ)
def κ := b.u / b.E
def δ := 1 / (b.L : ℝ)^20
def ρ := 1 / (b.L : ℝ)^200
def obs := (b.C + 1 : ℝ) * b.H
def θ := (⌈exp (b.H / b.k)⌉₊ : ℤ)
def cut := b.k * b.M - b.gap
def t := b.θ ^ b.cut
def Dhi := b.k*b.M+3
def Dg := ⌈b.k * b.u / (b.d * b.E)⌉₊ + 2
def Dy := ⌈b.k * (1 - b.u / b.d)⌉₊ + 2
def Dv := b.k * (b.M - 1) + 4
def Dmax := b.k * (b.M + 1)

theorem hE : 10000 ≤ b.E := by rw [b.he]; exact Nat.le_mul_of_pos_right _ b.hm
theorem hsL : b.s ≤ b.L := (Nat.le_self_pow (by decide : (10:ℕ) ≠ 0) b.s).trans b.hL
theorem hLk : b.L ≤ b.k := (Nat.le_self_pow (by decide : (200:ℕ) ≠ 0) b.L).trans b.hk
theorem hL0 : 10^10 ≤ b.L := b.hs.trans b.hsL
theorem hk0 : 10^10 ≤ b.k := b.hL0.trans b.hLk
theorem hp : 0 < b.H := by scl only [b.hH, b.hh, b.hk0]
theorem hη : 0 < b.η := by scl unfold [η] only [b.hm]
theorem hη1 : b.η ≤ 1 := by scl unfold [η] only [b.hm]
theorem hκ : 0 ≤ b.κ := by unfold κ; exact div_nonneg b.hu (by positivity)
theorem κ_le : b.κ ≤ b.s := by
  exact (div_le_self b.hu (by exact_mod_cast (show 1 ≤ b.E by have := b.hE; omega))).trans
    (b.hu'.trans (Nat.cast_le.mpr b.hds))
theorem cut_add : b.cut + b.gap = b.k * b.M :=
  Nat.sub_add_cancel (b.hgap.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide))))
theorem cut_le : b.cut ≤ b.k*b.M := Nat.sub_le _ _
theorem cut_lo : b.k*b.L^2 ≤ b.cut := by
  have ha := b.cut_add
  rw [M, ← mul_assoc, mul_comm b.k 2, mul_assoc] at ha
  have := b.hgap
  omega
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

end Budget
end EffectiveGranville.Descent
