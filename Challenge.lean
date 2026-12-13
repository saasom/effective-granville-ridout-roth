module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.FieldTheory.Separable

/-!
# Effective Granville, Ridout and Roth inequalities

The degree of the binary form is either the degree of its affine polynomial
or one larger. Together with separability this allows a simple root at
infinity and excludes repeated roots. The Granville inequalities apply to
reducible forms as well.

All logarithms are natural. The height multiplier uses the integer
ceiling of the reciprocal error and the degree of the form. In Ridout's
inequality the two coordinate factors raise this degree by two.
-/

@[expose] public section
noncomputable section
namespace EffectiveGranville
open Real

/-- Sum of the absolute values of the integer coefficients, taken in ℝ. -/
def coeffNorm (f : Polynomial ℤ) : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|
/-- One plus log of the coefficient norm (Real.log 0 = 0). -/
def height (f : Polynomial ℤ) : ℝ := 1 + log (coeffNorm f)

namespace Bounds

/-- 10⁴ times m, where the theorems take m = ⌈1/ε⌉₊. -/
def E (m : ℕ) : ℕ := 10^4 * m
/-- Power of two with exponent 10¹⁰ times the degree times E. -/
def s (d m : ℕ) : ℕ := 2^(10^10 * d * E m)
/-- Apply the base-two exponential twice to the square of s. -/
def L (d m : ℕ) : ℕ := 2^(2^(s d m ^ 2))
/-- The 200th power of L. -/
def S (d m : ℕ) : ℕ := L d m ^ 200
/-- Power of two with exponent the ceiling of twice the triple exponential of S. -/
def k (d m : ℕ) : ℕ := 2^⌈2 * exp (exp (exp (S d m)))⌉₊
/-- The square of k. -/
def Q (d m : ℕ) : ℕ := k d m ^ 2
/-- The square of Q times the ceiling of the natural exponential of k. -/
def n (d m : ℕ) : ℕ := Q d m ^ 2 * ⌈exp (k d m)⌉₊

end Bounds

/-- The height multiplier, given by the double natural exponential of Bounds.n. -/
def granvilleCutoff (d m : ℕ) : ℝ := exp (exp (Bounds.n d m))

/-- For d ≥ natDegree f, evaluate the degree-d homogenization at (a,q), with Y = q. -/
def homEval (f : Polynomial ℤ) (d : ℕ) (a q : ℤ) : ℤ :=
  ∑ i ∈ f.support, f.coeff i * a^i * q^(d-i)

/-- Log of the larger absolute coordinate, projective height for coprime pairs. -/
def H (a q : ℤ) : ℝ := log (max |(a:ℝ)| |(q:ℝ)|)

/-- Product of distinct prime divisors for n > 0. Empty product 1 at 1 and 0. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- Sum of logs over S, required to consist of primes in Ridout. -/
def logSum (S : Finset ℕ) : ℝ := ∑ l ∈ S, log l

/-- Granville's radical inequality above the explicit projective height cutoff. -/
public theorem effective_granville (f : Polynomial ℤ) (d : ℕ)
    (hp : f.IsPrimitive) (hs : (f.map (Int.castRingHom ℚ)).Separable)
    (hf : f.natDegree ≤ d) (hg : d ≤ f.natDegree + 1) (hd : 2 ≤ d)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) (a q : ℤ) (hc : IsCoprime a q)
    (hv : homEval f d a q ≠ 0) (hl : height f * granvilleCutoff d ⌈1 / ε⌉₊ < H a q) :
    (d : ℝ) * H a q - log (rad (homEval f d a q).natAbs) < (2 + ε) * H a q := by sorry

/-- Granville's radical inequality at every height, with an explicit additive term. -/
public theorem effective_granville_additive (f : Polynomial ℤ) (d : ℕ)
    (hp : f.IsPrimitive) (hs : (f.map (Int.castRingHom ℚ)).Separable)
    (hf : f.natDegree ≤ d) (hg : d ≤ f.natDegree + 1) (hd : 2 ≤ d)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) (a q : ℤ) (hc : IsCoprime a q)
    (hv : homEval f d a q ≠ 0) :
    (d - 2 - ε : ℝ) * H a q <
      log (rad (homEval f d a q).natAbs) + d * height f * granvilleCutoff d ⌈1 / ε⌉₊ := by sorry

/-- Ridout's inequality for reduced fractions with nonzero numerator.
Both coordinates use the ℓ-adic norm with |ℓ|_ℓ = 1/ℓ at each prime ℓ in S. -/
public theorem effective_ridout (f : Polynomial ℤ) (hp : f.IsPrimitive)
    (hi : Irreducible f) (hd : 2 ≤ f.natDegree) (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (a q : ℤ) (ha : a ≠ 0) (hq : 0 < q) (hc : IsCoprime a q)
    (hC : (height f + logSum S) * granvilleCutoff (f.natDegree + 2) ⌈1 / ε⌉₊ < log q) :
    (q : ℝ) ^ (-2 - ε) < |α - a / q| *
      ∏ l ∈ S, ((padicNorm l (a : ℚ) * padicNorm l (q : ℚ) : ℚ) : ℝ) := by sorry

/-- Roth's inequality for reduced fractions, using the original polynomial degree. -/
public theorem effective_roth (f : Polynomial ℤ) (hp : f.IsPrimitive)
    (hi : Irreducible f) (hd : 2 ≤ f.natDegree) (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) (a q : ℤ) (hq : 0 < q) (hc : IsCoprime a q)
    (hC : height f * granvilleCutoff f.natDegree ⌈1 / ε⌉₊ < log q) :
    (q : ℝ) ^ (-2 - ε) < |α - a / q| := by sorry

/-- Roth's inequality for any integer numerator and positive denominator, without
coprimality. Only the image of f over ℚ must be irreducible. The bound uses
the coefficients of f as given and reciprocal error 1/(n+1), including n = 0. -/
public theorem effective_roth_unreduced (n : ℕ) (f : Polynomial ℤ) (hd : 2 ≤ f.natDegree)
    (hi : Irreducible (f.map (Int.castRingHom ℚ))) (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (x y : ℤ) (hy : 0 < y)
    (h : (f.natDegree : ℝ) *
      (height f * granvilleCutoff f.natDegree (n + 1) + 3 * height f) < log y) :
    (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - x / y| := by sorry

end EffectiveGranville
