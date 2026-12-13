module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.FieldTheory.Separable

/-! Public bounds and propositions. All logarithms are natural. -/

@[expose] public section
noncomputable section
namespace EffectiveGranville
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

def granvilleCutoff (d m : ℕ) : ℝ := exp (exp (Bounds.n d m))

/-- The degree-d binary form whose affine polynomial is f. A gap of one
between d and the affine degree gives a simple factor Y. Separability over
the rationals is squarefreeness away from that point at infinity. -/
def homEval (f : Polynomial ℤ) (d : ℕ) (a q : ℤ) : ℤ :=
  ∑ i ∈ f.support, f.coeff i * a^i * q^(d-i)

/-- Logarithmic projective height of coprime integer coordinates. -/
def H (a q : ℤ) : ℝ := log (max |(a:ℝ)| |(q:ℝ)|)

/-- Product of distinct prime divisors. The empty product is one. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- Sum of the logarithms of the primes in S. -/
def logSum (S : Finset ℕ) : ℝ := ∑ l ∈ S, log l

def GranvilleStrong : Prop :=
  ∀ (f : Polynomial ℤ) (d : ℕ), f.IsPrimitive → (f.map (Int.castRingHom ℚ)).Separable →
  f.natDegree ≤ d → d ≤ f.natDegree + 1 → 2 ≤ d →
  ∀ (m : ℕ), 1 ≤ m → ∀ (a q : ℤ), IsCoprime a q → homEval f d a q ≠ 0 →
  height f * granvilleCutoff d m < H a q →
  (d:ℝ)*H a q - Real.log (rad (homEval f d a q).natAbs) < (2+1/(m:ℝ)/2)*H a q

def RidoutStatement : Prop :=
  ∀ (f : Polynomial ℤ), f.IsPrimitive → Irreducible f → 2 ≤ f.natDegree →
  ∀ (α : ℝ), Polynomial.aeval α f = 0 →
  ∀ (S : Finset ℕ), (∀ l ∈ S, l.Prime) →
  ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
  ∀ (a q : ℤ), a ≠ 0 → 0 < q → IsCoprime a q →
    (height f + logSum S) * granvilleCutoff (f.natDegree + 2) ⌈1 / ε⌉₊ < log q →
    (q : ℝ) ^ (-2 - ε) < |α - a / q| *
      ∏ l ∈ S, ((padicNorm l (a : ℚ) * padicNorm l (q : ℚ) : ℚ) : ℝ)

def RothStatement : Prop :=
  ∀ (f : Polynomial ℤ), f.IsPrimitive → Irreducible f → 2 ≤ f.natDegree →
  ∀ (α : ℝ), Polynomial.aeval α f = 0 →
  ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
  ∀ (a q : ℤ), 0 < q → IsCoprime a q →
    height f * granvilleCutoff f.natDegree ⌈1 / ε⌉₊ < log q →
    (q : ℝ) ^ (-2 - ε) < |α - a / q|

end EffectiveGranville
