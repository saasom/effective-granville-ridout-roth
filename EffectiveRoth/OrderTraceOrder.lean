module

public import EffectiveRoth.Interfaces
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

noncomputable section
namespace EffectiveRoth
open Polynomial Real Matrix

namespace OrderTrace
variable {d : ℕ} {α h : ℝ} {c : ℤ} (O : OrderData d α h c)

public theorem eval_power (x : ℂ) (v : Fin d → ℤ) :
    aeval x (powerPoly v) = ∑ i, (v i : ℂ) * x ^ i.val := by
  simp [powerPoly]

public theorem coeff_power (v : Fin d → ℤ) (i : Fin d) :
    (powerPoly v).coeff i.val = v i := by
  simp [powerPoly, finsetSum_coeff, Fin.val_inj]

private theorem low_ne (p : ℤ[X]) (hp : p.natDegree < d) (hn : p ≠ 0) (j : Fin d) :
    aeval (O.roots j) p ≠ 0 := by
  have hc : IsCoprime (O.F.map (algebraMap ℤ ℚ)) (p.map (algebraMap ℤ ℚ)) := by
    apply O.irred.coprime_iff_not_dvd.mpr
    intro hv
    have hmap : p.map (algebraMap ℤ ℚ) ≠ 0 := by
      intro he
      apply hn
      apply Polynomial.map_injective (algebraMap ℤ ℚ) (Int.cast_injective (α := ℚ))
      simpa using he
    have ht := (natDegree_le_of_dvd hv hmap).trans natDegree_map_le
    rw [O.monic.natDegree_map, O.degree] at ht
    exact hp.not_ge ht
  intro he
  obtain ⟨u,v,huv⟩ := hc
  have hz := congrArg (aeval (O.roots j)) huv
  simp only [map_add, map_mul, aeval_map_algebraMap, O.root, he, mul_zero,
    add_zero, map_one] at hz
  exact zero_ne_one hz

public theorem nonzero (v : Fin d → ℤ) (hv : v ≠ 0) (j : Fin d) :
    aeval (O.roots j) (powerPoly v) ≠ 0 := by
  apply low_ne O
  · apply lt_of_le_of_lt _ (show d - 1 < d by have := j.isLt; omega)
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · intro hz
    apply hv
    funext i
    rw [← coeff_power v i, hz]
    rfl

@[expose] public def coords (p : ℤ[X]) : Fin d → ℤ := fun i => (p %ₘ O.F).coeff i.val

private theorem rem_deg (hd : 0 < d) (p : ℤ[X]) : (p %ₘ O.F).natDegree < d := by
  have hn : O.F ≠ 1 := by
    intro he
    have he' := O.degree
    rw [he, natDegree_one] at he'
    omega
  exact (natDegree_modByMonic_lt p O.monic hn).trans_eq O.degree

public theorem eval_rem (p : ℤ[X]) (j : Fin d) :
    aeval (O.roots j) (p %ₘ O.F) = aeval (O.roots j) p := by
  have he := congrArg (aeval (O.roots j)) (modByMonic_add_div p O.F)
  simpa only [map_add, map_mul, O.root, zero_mul, add_zero] using he

public theorem eval_coords (p : ℤ[X]) (j : Fin d) :
    aeval (O.roots j) (powerPoly (coords O p)) = aeval (O.roots j) p := by
  rw [← eval_rem O p j]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun i => C ((p %ₘ O.F).coeff i) * X ^ i) d).trans
    ((p %ₘ O.F).as_sum_range_C_mul_X_pow' (rem_deg O (Nat.zero_le _ |>.trans_lt j.isLt) p)).symm

public theorem divides (p : ℤ[X]) (j : Fin d) (hj : aeval (O.roots j) p = 0) :
    O.F ∣ p := by
  have he : p %ₘ O.F = 0 := by
    by_contra hn
    exact low_ne O _ (rem_deg O (Nat.zero_le _ |>.trans_lt j.isLt) p) hn j ((eval_rem O p j).trans hj)
  refine ⟨p /ₘ O.F, ?_⟩
  simpa only [he, zero_add] using (modByMonic_add_div p O.F).symm

/-- Columns of multiplication in the integral power order. -/
@[expose] public def mult (p : ℤ[X]) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => coords O (p * X ^ j.val) i

public theorem diagonalize (p : ℤ[X]) :
    vandermonde O.roots * (Int.castRingHom ℂ).mapMatrix (mult O p) =
    diagonal (fun i => aeval (O.roots i) p) * vandermonde O.roots := by
  ext i j
  have he := eval_coords O (p * X ^ j.val) i
  rw [eval_power, map_mul, map_pow, aeval_X] at he
  rw [Matrix.mul_apply, diagonal_mul, vandermonde_apply, ← he]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]
  rfl

public theorem trace_eq (p : ℤ[X]) :
    ((mult O p).trace : ℂ) = ∑ j, aeval (O.roots j) p := by
  let V := vandermonde O.roots
  have hu : IsUnit V.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr O.distinct)
  have he := congrArg (fun A => (A * V⁻¹).trace) (diagonalize O p)
  rw [trace_mul_cycle, nonsing_inv_mul _ hu, one_mul,
    Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one, trace_diagonal] at he
  rw [← he]
  simp [Matrix.trace]

public theorem det_lower : 1 ≤ ‖(vandermonde O.roots).det‖ := by
  let G : Matrix (Fin d) (Fin d) ℤ :=
    Matrix.of fun i k => (mult O (X ^ i.val * X ^ k.val)).trace
  have hg : (Int.castRingHom ℂ).mapMatrix G =
      (vandermonde O.roots)ᵀ * vandermonde O.roots := by
    ext i k
    change ((mult O (X ^ i.val * X ^ k.val)).trace : ℂ) = _
    simp only [trace_eq, map_mul, map_pow, aeval_X, Matrix.mul_apply,
      transpose_apply, vandermonde_apply]
  have he : (G.det : ℂ) = (vandermonde O.roots).det ^ 2 := by
    change (Int.castRingHom ℂ) G.det = _
    rw [RingHom.map_det, hg, det_mul, det_transpose, sq]
  have hn : G.det ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at he
    exact (pow_ne_zero 2 (det_vandermonde_ne_zero_iff.mpr O.distinct)) he.symm
  have h1 : 1 ≤ ‖(G.det : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hn
  rw [he, norm_pow] at h1
  nlinarith [norm_nonneg (vandermonde O.roots).det]


public theorem norm_eq (p : ℤ[X]) :
    ((mult O p).det : ℂ) = ∏ j, aeval (O.roots j) p := by
  have he := congrArg Matrix.det (diagonalize O p)
  rw [det_mul, det_mul, det_diagonal, ← RingHom.map_det, mul_comm] at he
  exact mul_right_cancel₀ (det_vandermonde_ne_zero_iff.mpr O.distinct) he

public theorem quotient (p : ℤ[X]) (j₀ : Fin d) (hj₀ : j₀.val = 0) :
    ∃ v : Fin d → ℤ, ∀ j, aeval (O.roots j) p * aeval (O.roots j) (powerPoly v) =
        ((mult O p).det : ℂ) := by
  let A := mult O p
  refine ⟨fun i => A.adjugate i j₀, fun j => ?_⟩
  have he := congrArg (fun B : Matrix (Fin d) (Fin d) ℂ =>
    (B * (Int.castRingHom ℂ).mapMatrix A.adjugate) j j₀) (diagonalize O p)
  change (vandermonde O.roots * (Int.castRingHom ℂ).mapMatrix A *
    (Int.castRingHom ℂ).mapMatrix A.adjugate) j j₀ = _ at he
  rw [Matrix.mul_assoc, ← map_mul, mul_adjugate, Matrix.mul_assoc, diagonal_mul] at he
  have hd : (Int.castRingHom ℂ).mapMatrix (A.det • (1 : Matrix (Fin d) (Fin d) ℤ)) =
      (A.det : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext i k
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply]
    simp [Matrix.one_apply]
  rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, vandermonde_apply, hj₀,
    pow_zero, smul_eq_mul, mul_one] at he
  rw [eval_power]
  simpa [Matrix.mul_apply, vandermonde_apply, mul_comm] using he.symm

/-- The adjugate column realizes the product missing one embedding, simultaneously
at all embeddings. Reduce the final product modulo the monic polynomial. -/
public theorem integral_y (g : Fin d → ℤ) (hg : g ≠ 0) (a q : ℤ) (E : ℕ)
    (j₀ : Fin d) (hj₀ : j₀.val = 0) :
    ∃ (N : ℤ) (y : Fin d → ℤ), N ≠ 0 ∧
      (N : ℂ) = ∏ j, aeval (O.roots j) (powerPoly g) ∧
      OrderIdentity O.F E c a q N g y ∧
      ∀ j, aeval (O.roots j) (powerPoly y) =
        ((c : ℂ) * a - O.roots j * q) *
          (∏ k ∈ Finset.univ.erase j, aeval (O.roots k) (powerPoly g)) ^ E := by
  let p := powerPoly g
  let N := (mult O p).det
  have hn : (N : ℂ) = ∏ j, aeval (O.roots j) p := norm_eq O p
  have hnz : N ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at hn
    exact (Finset.prod_ne_zero_iff.mpr (fun j _ => nonzero O g hg j)) hn.symm
  obtain ⟨v,hv⟩ := quotient O p j₀ hj₀
  let Y := (C (c*a) - X * C q) * powerPoly v ^ E
  refine ⟨N, coords O Y, hnz, hn, ?_, ?_⟩
  · apply divides O _ j₀
    simp only [map_sub, map_mul, map_pow, eval_coords, map_intCast, eq_intCast, Y]
    rw [sub_eq_zero, ← hv j₀, mul_pow]
    unfold p
    ring
  · intro j
    have hprod : aeval (O.roots j) (powerPoly v) =
        ∏ k ∈ Finset.univ.erase j, aeval (O.roots k) p := by
      apply mul_left_cancel₀ (nonzero O g hg j)
      exact ((hv j).trans hn).trans
        (Finset.univ.mul_prod_erase (fun k => aeval (O.roots k) p) (Finset.mem_univ j)).symm
    rw [eval_coords]
    simp [Y, hprod, p]

end OrderTrace
end EffectiveRoth
