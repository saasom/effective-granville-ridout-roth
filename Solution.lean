module

public import EffectiveGranville.Main
public import EffectiveGranville.Charts
public import EffectiveGranville.Ridout
import EffectiveRoth.Main

/-! Radical bounds for squarefree binary forms and their applications to
reduced fractions, together with the trace descent bound for unreduced fractions. -/

namespace EffectiveGranville
open Real

/-- Granville's radical inequality above the explicit projective height cutoff. -/
public theorem effective_granville (f : Polynomial ℤ) (d : ℕ)
    (hp : f.IsPrimitive) (hs : (f.map (Int.castRingHom ℚ)).Separable)
    (hf : f.natDegree ≤ d) (hg : d ≤ f.natDegree + 1) (hd : 2 ≤ d)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) (a q : ℤ) (hc : IsCoprime a q)
    (hv : homEval f d a q ≠ 0) (hl : height f * granvilleCutoff d ⌈1 / ε⌉₊ < H a q) :
    (d : ℝ) * H a q - log (rad (homEval f d a q).natAbs) < (2 + ε) * H a q :=
  Descent.granville_cutoff Descent.strong f d hp hs hf hg hd ε hε hε' a q hc hv hl

/-- Granville's radical inequality at every height, with an explicit additive term. -/
public theorem effective_granville_additive (f : Polynomial ℤ) (d : ℕ)
    (hp : f.IsPrimitive) (hs : (f.map (Int.castRingHom ℚ)).Separable)
    (hf : f.natDegree ≤ d) (hg : d ≤ f.natDegree + 1) (hd : 2 ≤ d)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) (a q : ℤ) (hc : IsCoprime a q)
    (hv : homEval f d a q ≠ 0) :
    (d - 2 - ε : ℝ) * H a q <
      log (rad (homEval f d a q).natAbs) + d * height f * granvilleCutoff d ⌈1 / ε⌉₊ :=
  Descent.granville_additive Descent.strong f d hp hs hf hg hd ε hε hε' a q hc hv

/-- Ridout's inequality for reduced fractions with nonzero numerator.
At each prime in S the factors are the normalized norms of both coordinates. -/
public theorem effective_ridout (f : Polynomial ℤ) (hp : f.IsPrimitive)
    (hi : Irreducible f) (hd : 2 ≤ f.natDegree) (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (a q : ℤ) (ha : a ≠ 0) (hq : 0 < q) (hc : IsCoprime a q)
    (hC : (height f + logSum S) * granvilleCutoff (f.natDegree + 2) ⌈1 / ε⌉₊ < log q) :
    (q : ℝ) ^ (-2 - ε) < |α - a / q| *
      ∏ l ∈ S, ((padicNorm l (a : ℚ) * padicNorm l (q : ℚ) : ℚ) : ℝ) :=
  ridout_of_granville Descent.strong f hp hi hd α hα S hS ε hε hε' a q ha hq hc hC

/-- Roth's inequality for reduced fractions, using the original polynomial degree. -/
public theorem effective_roth (f : Polynomial ℤ) (hp : f.IsPrimitive)
    (hi : Irreducible f) (hd : 2 ≤ f.natDegree) (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) (a q : ℤ) (hq : 0 < q) (hc : IsCoprime a q)
    (hC : height f * granvilleCutoff f.natDegree ⌈1 / ε⌉₊ < log q) :
    (q : ℝ) ^ (-2 - ε) < |α - a / q| :=
  roth_of_granville Descent.strong f hp hi hd α hα ε hε hε' a q hq hc hC

/-- Roth's inequality for any integer numerator and positive denominator, without
coprimality. Only the image of f over ℚ must be irreducible. The bound uses
the coefficients of f as given and reciprocal error 1/(n+1), including n = 0. -/
public theorem effective_roth_unreduced (n : ℕ) (f : Polynomial ℤ) (hd : 2 ≤ f.natDegree)
    (hi : Irreducible (f.map (Int.castRingHom ℚ))) (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (x y : ℤ) (hy : 0 < y)
    (h : (f.natDegree : ℝ) *
      (height f * granvilleCutoff f.natDegree (n + 1) + 3 * height f) < log y) :
    (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - x / y| :=
  EffectiveRoth.effective_roth_unreduced n f hd hi α hα x y hy h

end EffectiveGranville
