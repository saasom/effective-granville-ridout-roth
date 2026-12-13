module

public import EffectiveRoth.Interfaces
public import EffectiveGranville.Trace
public import OAI.NumberTheory.ABC.Certificate
import OAI.NumberTheory.ABC.Witt.JetBasic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A single inverse Vandermonde decoder for the target and all helpers. -/

noncomputable section
open EffectiveRoth
namespace EffectiveGranville.Descent
open Polynomial hiding C
open Real MvPolynomial OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt

namespace Decoder
open scoped Matrix

open Matrix in
/-- The transpose of Mathlib's Vandermonde has the powers as rows.
Undo its action before combining the polynomial rows. -/
private theorem unmix {d : ℕ} {K R : Type} [Field K] [CommRing R]
    (x : Fin d → K) (hx : Function.Injective x) (c : K →+* R)
    (Y : Fin d → R) (z : Fin d → K) :
    (∑ n, (∑ j, c (((vandermonde x)ᵀ)⁻¹ j n) * Y j) *
      c (∑ i, x i ^ n.val * z i)) = ∑ j, c (z j) * Y j := by
  let V := (vandermonde x)ᵀ
  have hu : IsUnit V.det := by
    rw [det_transpose]
    exact isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hx)
  have hv (j : Fin d) : (∑ n, V⁻¹ j n * ∑ i, x i ^ n.val * z i) = z j := by
    change (V⁻¹.mulVec (V.mulVec z)) j = z j
    rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_right_comm _ (Y j), ← Finset.sum_mul, ← map_mul, ← map_sum]
  rw [hv]

variable {b : Budget} {t : Target b} {a : Frame b} {p T : ℕ} [Fact p.Prime]

private def matrix (x : Fin b.d → ZMod p) (B : ZMod p)
    (U : b.Col T → b.HighRow T → WP b.Axis b.s (ZMod p))
    (Y : Fin b.d → b.Col T → b.LowRow T → WP b.Axis b.s (ZMod p)) :
    Matrix (b.Col T) (b.Row T) (WP b.Axis b.s (ZMod p)) :=
  Matrix.of fun r i => C B * Sum.elim (U r)
    (fun y => ∑ j, C (((Matrix.vandermonde x)ᵀ)⁻¹ j y.1) * Y j r y.2) i

variable (u : TraceBasis t T) (x : Fin b.d → ZMod p) (B : ZMod p)
    (U : b.Col T → b.HighRow T → WP b.Axis b.s (ZMod p))
    (Y : Fin b.d → b.Col T → b.LowRow T → WP b.Axis b.s (ZMod p))

private def act {σ A I J : Type} {s : ℕ} [Fintype I]
    (G : Matrix A I (WP σ s (ZMod p))) (L : Matrix I J ℤ) :=
  G * (L.map (Int.cast : ℤ → ZMod p)).map (C (σ := σ × Fin s))

private theorem high (w : Fin b.d → ℤ) (z : b.Axis → ℤ)
    (r : b.Col T) (k : b.FullCol T) :
    act (matrix x B U Y) (u.stack w z true) r k =
      C B * (C (u.total w : ZMod p) *
        ∑ I, U r I * C (b.highEntry T z I k : ZMod p)) := by
  classical
  rw [act, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [matrix, Matrix.of_apply, Matrix.map_apply, TraceBasis.stack,
    Sum.elim_inl, Sum.elim_inr, ite_true, Int.cast_zero, map_zero, mul_zero,
    Finset.sum_const_zero, add_zero, Int.cast_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_assoc, mul_left_comm (U r _)]

private theorem low (hx : Function.Injective x) (hr : ∀ j, Polynomial.aeval (x j) t.O.F = 0)
    (w : Fin b.d → ℤ) (z : b.Axis → ℤ) (r : b.Col T) (k : b.FullCol T) :
    act (matrix x B U Y) (u.stack w z false) r k =
      C B * ∑ j, C (polyValue w (x j)) *
        ∑ I, Y j r I * C (b.lowEntry T (x j) z I k) := by
  classical
  rw [act, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [matrix, Matrix.of_apply, Matrix.map_apply, TraceBasis.stack,
    Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ite_false, Int.cast_zero, map_zero, mul_zero,
    Finset.sum_const_zero, zero_add, mul_assoc (C B), ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [u.cast_low x hx hr, mul_assoc]
  rw [unmix x hx C (fun j => Y j r I)
    (fun j => polyValue w (x j) * b.lowEntry T (x j) z I k)]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_mul, mul_assoc, mul_comm _ (Y _ _ _)]

/-- Formula (2) on every full column. Neither the weight nor its trace
needs to be invertible here. -/
private theorem agree (hx : Function.Injective x) (hr : ∀ j, Polynomial.aeval (x j) t.O.F = 0)
    (w : Fin b.d → ℤ) (z : b.Axis → ℤ) (r : b.Col T) (k : b.FullCol T)
    {d : ℝ} {ξ : b.Axis → W p b.s (ZMod p)}
    (h : ∀ j, Jet ξ d (∑ I, U r I * C (b.highEntry T z I k : ZMod p))
      (∑ I, Y j r I * C (b.lowEntry T (x j) z I k))) :
    Jet ξ d (act (matrix x B U Y) (u.stack w z false) r k)
      (act (matrix x B U Y) (u.stack w z true) r k) := by
  rw [low u x B U Y hx hr, high, u.cast_total x hx hr, map_sum, Finset.sum_mul]
  exact (Jet.sum fun j _ => (h j).symm.mul_left _).mul_left _

/-- A common integer change of columns preserves agreement of the jets. -/
private theorem right {σ A I J K : Type} {s : ℕ} [Fintype I] [Fintype J]
    (G : Matrix A I (WP σ s (ZMod p))) (L H : Matrix I J ℤ) (M : Matrix J K ℤ)
    {d : ℝ} {ξ : σ → W p s (ZMod p)}
    (h : ∀ r k, Jet ξ d (act G L r k) (act G H r k)) (r : A) (k : K) :
    Jet ξ d (act G ((L - H) * M) r k) (act G (0 : Matrix I K ℤ) r k) := by
  let f := (C (σ := σ × Fin s)).comp (Int.castRingHom (ZMod p))
  change Jet ξ d ((G * ((L - H) * M).map f) r k) ((G * (0 : Matrix I K ℤ).map f) r k)
  rw [Matrix.map_mul, Matrix.map_sub _ (map_sub f), ← Matrix.mul_assoc, Matrix.mul_sub,
    Matrix.map_zero _ (map_zero f), Matrix.mul_zero, Matrix.zero_apply, Matrix.mul_apply]
  refine Jet.trans (g := ∑ _ : J, (0 : WP σ s (ZMod p))) ?_ (Jet.of_eq Finset.sum_const_zero)
  refine Jet.sum fun j _ => ?_
  rw [Matrix.sub_apply]
  have h' := (Jet.sub_zero_iff.mpr (h r j)).mul_right (M.map f j k)
  rw [zero_mul] at h'
  exact h'

private theorem restrict (l : Labels t a) (G : Matrix (b.Col T) (b.Row T) (WP b.Axis b.s (ZMod p)))
    (v : Fin b.d → ℤ) (alt : Bool) (r k : b.Col T) :
    act G (u.target v alt) r k =
      act G (u.stack v (l.z a.P.star) alt) r (b.restrictCol T k) := by
  rw [l.star]
  rfl

end Decoder

open Decoder

open scoped Classical in
/-- The low probe and the high probe agree at every label after decoding.
At the star the inverse target trace normalizes the restricted product to one. -/
public theorem decode {b : Budget} {t : Target b} {a : Frame b} {p : ℕ} [Fact p.Prime] [NeZero b.s]
    {T : ℕ} (l : Labels t a) (u : TraceBasis t T) (x : Fin b.d → ZMod p)
    (hx : Function.Injective x) (hr : ∀ j, Polynomial.aeval (x j) t.O.F = 0)
    (h : Paired l x T) (v : Fin b.d → ℤ) (hv : (u.total v : ZMod p) ≠ 0)
    (w : Fin a.P.σ.N → Fin b.d → ℤ)
    (M : Fin a.P.σ.N → Matrix (b.FullCol T) (b.Col T) ℤ) :
    HasCert (l.center p) (fun i alt => (u.probes l v w M i alt).map Int.cast)
      false a.P.star (b.capacity T p) (b.radius T p) := by
  classical
  obtain ⟨U, Y, hU, hY, hpair, hstar⟩ := h
  let B := (u.total v : ZMod p)⁻¹
  let G := matrix x B U Y
  have same (i : Fin a.P.σ.N) (q : Fin b.d → ℤ) (r : b.Col T) (k : b.FullCol T) :
      Jet (l.center p i) (b.radius T p) (act G (u.stack q (l.z i) false) r k)
        (act G (u.stack q (l.z i) true) r k) :=
    agree u x B U Y hx hr q (l.z i) r k (fun j => hpair j i r k)
  refine ⟨G, ?_, ?_, ?_⟩
  · intro r I
    cases I with
    | inl I => exact (hU r I).C_mul B
    | inr y => exact (Deg.sum fun j _ => (hY j r y.2).C_mul _).C_mul B
  · intro i alt r k
    change Jet _ _ (act G (u.probes l v w M i false) r k) (act G (u.probes l v w M i alt) r k)
    cases alt with
    | false => exact Jet.refl _
    | true =>
      by_cases hi : i = a.P.star
      · subst i
        rw [TraceBasis.probes, TraceBasis.probes, ite_eq_left rfl, ite_eq_left rfl,
          restrict u l, restrict u l]
        exact same a.P.star v r (b.restrictCol T k)
      · simp only [TraceBasis.probes, ite_eq_right hi, Bool.false_eq_true, ite_false, ite_true,
          TraceBasis.helper]
        exact right G _ _ (M i) (same i (w i)) r k
  · intro r k
    change Jet _ _ (act G (u.probes l v w M a.P.star false) r k)
      ((1 : Matrix (b.Col T) (b.Col T) (WP b.Axis b.s (ZMod p))) r k)
    rw [TraceBasis.probes, ite_eq_left rfl, restrict u l, Matrix.one_apply]
    refine (same a.P.star v r (b.restrictCol T k)).trans ?_
    unfold G B
    rw [high, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hv, map_one, one_mul]
    exact hstar r k

#print axioms decode

end EffectiveGranville.Descent
