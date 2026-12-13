module

public import EffectiveRoth.Statement
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Complex.Basic

/-! Shared interfaces for the power basis and for the digit variables. -/

@[expose] public section
noncomputable section
namespace EffectiveRoth
open Polynomial Real

def powerPoly {d : ℕ} (u : Fin d → ℤ) : Polynomial ℤ :=
  ∑ i, C (u i) * X ^ i.val

/-- An integral power basis in a fixed order of the complex embeddings. -/
structure OrderData (d : ℕ) (α h : ℝ) (c : ℤ) where
  F : Polynomial ℤ
  monic : F.Monic
  degree : F.natDegree = d
  irred : Irreducible (F.map (Int.castRingHom ℚ))
  roots : Fin d → ℂ
  distinct : Function.Injective roots
  root : ∀ j, aeval (roots j) F = 0
  first : ∀ j, j.val = 0 → roots j = c * (α : ℂ)
  bound : ∀ j, ‖roots j‖ ≤ exp (3 * h)

/-- Integral identity modulo the defining polynomial, hence at every root in any ring. -/
def OrderIdentity {d : ℕ} (F : Polynomial ℤ) (E : ℕ) (c a q N : ℤ)
    (g y : Fin d → ℤ) : Prop :=
  F ∣ C (N^E) * (C (c*a) - X * C q) - powerPoly g ^ E * powerPoly y

def OrderEstimate {d : ℕ} {α h : ℝ} {c : ℤ} (O : OrderData d α h c)
    (a q : ℤ) (E : ℕ) (η H : ℝ) : Prop :=
  let u := 2 + η / 2
  ∃ (g y : Fin d → ℤ) (N : ℤ), N ≠ 0 ∧
    |(N : ℝ)| ≤ exp (5 * d^2 * h) ∧
    OrderIdentity O.F E c a q N g y ∧
    (∀ i, |(g i : ℝ)| ≤ exp (u * H / (d * E) + log 2)) ∧
    (∀ i, |(y i : ℝ)| ≤ exp ((1 - u / d) * H + 30 * d^3 * E * h)) ∧
    (∀ j, j.val = 0 → ‖aeval (O.roots j) (powerPoly g)‖ ≤
      exp ((u / (d * E) - u / E) * H + 5 * d * h)) ∧
    (N : ℂ) = ∏ j, aeval (O.roots j) (powerPoly g)

/-- Equation (4), with the size conditions required for the signed base expansions. -/
def ShortRows (L : ℕ) (a q t : ℤ) : Prop :=
  ∃ (u : Fin (L+1) → ℤ) (v w : Matrix (Fin (L+1)) (Fin (L+1)) ℤ),
    v.det ≠ 0 ∧
    (∀ j, 0 ≤ u j ∧ u j < t) ∧
    (∀ j i, v j i = u j * a^i.val * q^(L-i.val) + t * w j i) ∧
    (∀ j i, |v j i| * q ≤ 2 * t) ∧
    (∀ j i, |w j i| ≤ 1 + q^(2*L))

def fromDigits {D : ℕ} (θ : ℤ) (z : Fin D → ℤ) : ℤ :=
  ∑ i, z i * θ ^ i.val

end EffectiveRoth
