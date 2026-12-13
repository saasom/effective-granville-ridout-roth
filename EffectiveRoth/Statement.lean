module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-! Public bounds and propositions. All logarithms are natural. -/

@[expose] public section
noncomputable section
namespace EffectiveRoth
open Real

def coeffNorm (f : Polynomial ℤ) : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|
def height (f : Polynomial ℤ) : ℝ := 1 + log (coeffNorm f)

namespace Bounds

def E (m : ℕ) : ℕ := 10^4 * m
def s (d m : ℕ) : ℕ := 2^(10^10 * d * E m)
def A (d m : ℕ) : ℕ := s d m ^ 6
def L (d m : ℕ) : ℕ := 2^(2^(s d m ^ 2))
def S (d m : ℕ) : ℕ := L d m ^ 200
def k (d m : ℕ) : ℕ := 2^⌈2 * exp (exp (exp (S d m)))⌉₊
def Q (d m : ℕ) : ℕ := k d m ^ 2
def n (d m : ℕ) : ℕ := Q d m ^ 2 * ⌈exp (k d m)⌉₊
def X (d m : ℕ) : ℕ := n d m * S d m ^ 200

end Bounds

def rothCutoff (d m : ℕ) : ℝ := exp (exp (Bounds.n d m))

def ReducedStatement : Prop :=
  ∀ (f : Polynomial ℤ), f.IsPrimitive → Irreducible f → 2 ≤ f.natDegree →
  ∀ (α : ℝ), Polynomial.aeval α f = 0 →
  ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
  ∀ (a q : ℤ), 0 < q → IsCoprime a q →
    height f * rothCutoff f.natDegree ⌈1 / ε⌉₊ < log q →
    (q : ℝ) ^ (-2 - ε) < |α - a / q|

def UnreducedWith (bound : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (f : Polynomial ℤ), 2 ≤ f.natDegree →
    Irreducible (f.map (Int.castRingHom ℚ)) →
  ∀ (α : ℝ), Polynomial.aeval α f = 0 →
  ∀ (x y : ℤ), 0 < y →
    bound f.natDegree (n + 1) (height f) < log y →
    (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - x / y|

/-- Unreduced threshold using the full reduced log-denominator cutoff, including height. -/
def UnreducedStatement : Prop :=
  UnreducedWith fun d m h => d * (h * rothCutoff d m + 3 * h)

end EffectiveRoth
