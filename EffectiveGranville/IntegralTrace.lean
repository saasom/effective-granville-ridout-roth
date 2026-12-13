module

public import EffectiveRoth.Interfaces
public import EffectiveGranville.Trace
import EffectiveRoth.OrderTraceOrder
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section
open EffectiveRoth
namespace EffectiveGranville.Descent
open Polynomial Real
namespace IntegralTrace
open Matrix OrderTrace

variable {d : ℕ} {α h : ℝ} {c : ℤ} (O : OrderData d α h c)
variable {K : Type} [Field K] (x : Fin d → K)
  (hx : Function.Injective x) (hr : ∀ j, aeval (x j) O.F = 0)

include hr in
private theorem diagonalize_field (p : ℤ[X]) :
    vandermonde x * (Int.castRingHom K).mapMatrix (mult O p) =
    diagonal (fun i => aeval (x i) p) * vandermonde x := by
  ext i j
  let q := p * X ^ j.val
  have hd : O.F ∣ powerPoly (coords O q) - q :=
    divides O _ i (by rw [map_sub, eval_coords, sub_self])
  have he : aeval (x i) (powerPoly (coords O q)) = aeval (x i) q := by
    obtain ⟨a, ha⟩ := hd
    apply sub_eq_zero.mp
    rw [← map_sub, ha, map_mul, hr, zero_mul]
  unfold q at he
  rw [map_mul, map_pow, aeval_X] at he
  rw [Matrix.mul_apply, diagonal_mul, vandermonde_apply, ← he]
  simp only [powerPoly, map_sum, map_mul, map_pow, aeval_C, aeval_X]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]
  rfl

include hx hr in
private theorem cast_trace (p : ℤ[X]) :
    ((mult O p).trace : K) = ∑ j, aeval (x j) p := by
  let V := vandermonde x
  have hu : IsUnit V.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hx)
  have he := congrArg (fun A => (A * V⁻¹).trace) (diagonalize_field O x hr p)
  rw [trace_mul_cycle, nonsing_inv_mul _ hu, one_mul,
    Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one, trace_diagonal] at he
  rw [← he]
  simp [Matrix.trace]

variable {σ : Type}

/-- Trace the coefficients in the order before specializing the label variables. -/
private def traceRow (P : MvPolynomial σ ℤ[X]) : MvPolynomial σ ℤ :=
  AddMonoidAlgebra.ofCoeff <| Finsupp.mapRange (fun p => (mult O p).trace)
    (by
      apply Int.cast_injective (α := ℂ)
      simp [OrderTrace.trace_eq]) (AddMonoidAlgebra.coeff P)

include hx hr in
private theorem map_traceRow (P : MvPolynomial σ ℤ[X]) :
    MvPolynomial.map (Int.castRingHom K) (traceRow O P) =
      ∑ j, MvPolynomial.map (aeval (x j)).toRingHom P := by
  apply MvPolynomial.ext
  intro m
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
  exact cast_trace O x hx hr (P.coeff m)

private theorem evalRing_X_pow (y : K) (m : ℕ) :
    (aeval y).toRingHom ((X : ℤ[X]) ^ m) = y ^ m := by
  change aeval y ((X : ℤ[X]) ^ m) = _
  rw [map_pow, aeval_X]

private theorem map_lowPoly {b : Budget} (T : ℕ) (y : K) (I : b.LowRow T) :
    MvPolynomial.map (aeval y).toRingHom (b.lowPoly T (X : ℤ[X]) I) =
      b.lowPoly T y I := by
  have h : (aeval y : ℤ[X] →ₐ[ℤ] K).toRingHom.comp (Int.castRingHom ℤ[X]) =
      Int.castRingHom K := RingHom.ext_int _ _
  simp only [Budget.lowPoly, Budget.gPoly, map_mul, map_pow, map_sum,
    MvPolynomial.map_C, MvPolynomial.map_map, MvPolynomial.map_monomial, map_one, h,
    show (aeval y).toRingHom (X : ℤ[X]) = y from aeval_X y]

end IntegralTrace

open IntegralTrace OrderTrace

/-- The integral traces on power weights give (1) for every field of distinct roots. -/
public theorem trace_basis {b : Budget} (t : Target b) (T : ℕ) : Nonempty (TraceBasis t T) := by
  refine ⟨{
    mass := fun r => (mult t.O (X ^ r.val)).trace
    row := fun r I n => traceRow t.O
      (MvPolynomial.C (X ^ (r.val + n.val)) * b.lowPoly T X I)
    mass_eq := ?_
    row_eq := ?_
  }⟩
  · intro K _ x hx hr r
    rw [cast_trace t.O x hx hr]
    simp only [map_pow, aeval_X]
  · intro K _ x hx hr r I n z k
    change (Int.castRingHom K) _ = _
    rw [← MvPolynomial.coeff_map, MvPolynomial.map_translate, map_traceRow t.O x hx hr]
    simp only [map_sum, map_mul, map_lowPoly, MvPolynomial.map_C, evalRing_X_pow,
      MvPolynomial.translate_C,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    simp only [pow_add]
    rfl

#print axioms trace_basis

end EffectiveGranville.Descent
