module

public import EffectiveRoth.Statement
import EffectiveRoth.Assembly

/-! Effective Roth by integral trace descent and the one-target obstruction. -/

namespace EffectiveRoth
open Real

private theorem no_exception (e : ExceptionData) : False := by
  obtain ⟨t, a, ⟨l⟩⟩ := e.fixed
  exact contradict_labels l e.supports

/-- The reduced-fraction estimate with the degree and reciprocal exponent
as the only parameters of the explicit height multiplier. -/
public theorem effective_roth (f : Polynomial ℤ) (hp : f.IsPrimitive)
    (hi : Irreducible f) (hd : 2 ≤ f.natDegree) (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) (a q : ℤ) (hq : 0 < q) (hc : IsCoprime a q)
    (h : height f * rothCutoff f.natDegree ⌈1 / ε⌉₊ < log q) :
    (q : ℝ) ^ (-2 - ε) < |α - a / q| :=
  reduced_of_no_exception no_exception f hp hi hd α hα ε hε hε' a q hq hc h

/-- The unreduced estimate also applies when the integer polynomial has
content, assuming irreducibility after mapping its coefficients into ℚ. -/
public theorem effective_roth_unreduced (n : ℕ) (f : Polynomial ℤ) (hd : 2 ≤ f.natDegree)
    (hi : Irreducible (f.map (Int.castRingHom ℚ))) (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (x y : ℤ) (hy : 0 < y)
    (h : (f.natDegree : ℝ) * (height f * rothCutoff f.natDegree (n + 1) + 3 * height f) < log y) :
    (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - x / y| :=
  unreduced_of_no_exception no_exception n f hd hi α hα x y hy h

end EffectiveRoth
