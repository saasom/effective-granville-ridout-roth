module

public import EffectiveRoth.Interfaces
public import EffectiveGranville.Pair
import OAI.NumberTheory.ABC.Witt.JetInverse
import OAI.NumberTheory.Transcendence.Arith.Scl

/-! Coefficient pairing with a common normalizer for the product jets. -/

noncomputable section
open EffectiveRoth
namespace EffectiveGranville.Descent
open Polynomial hiding C monomial coeff_map map_X map_monomial
open Real MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open OAI.NumberTheory.Transcendence.PolyAction

/-- Read off a full column of one block. The row range includes the ordinary
degree of the complementary factor and the degree of the normalizer. -/
private theorem pair_block {σ : Type} [Finite σ] {s p : ℕ} [Fact p.Prime] [NeZero s]
    {d : ℝ} {J L : ℕ} {g : MvPolynomial σ (ZMod p)} {f : WP σ s (ZMod p)}
    {B V : Mixed σ s (ZMod p)} {z : σ → W p s (ZMod p)}
    (hB : B.totalDegree + J ≤ L) (hV : V.totalDegree ≤ J)
    (hrect : Rect z d J (ordShift (center z) (ordinary g * B)) (ordShift (center z) (C f)))
    (k : Mon σ J) (S : Mon σ L → ZMod p)
    (hS : ∀ I, S I = (translate (center z) (g * monomial I.val 1)).coeff k.val) :
    Jet z d (∑ I, (B * V).coeff I.val * C (S I))
      ((C f * ordShift (center z) V).coeff k.val) := by
  have hb : (B * V).totalDegree ≤ L :=
    (totalDegree_mul ..).trans ((Nat.add_le_add_left hV _).trans hB)
  have hs (I : Mon σ L) : C (σ := σ × Fin s) (S I) =
      (ordShift (center z) (ordinary g) * ordShift (center z) (monomial I.val 1)).coeff k.val := by
    rw [hS, ← coeff_ordinary, ordinary_translate, map_mul, ordinary_monomial, map_one, map_mul]
  have he := pairing_coeff (L := fun _ : Unit => L) (C ∘ center z)
    (fun _ => ordShift (center z) (ordinary g)) (fun _ => B * V)
    (fun _ => hb) k.val (fun r => C (S r.2)) (fun _ I => hs I)
  simp only [Fintype.sum_sigma, Fintype.sum_unique] at he
  rw [ordShift_C, map_mul] at hrect
  rw [he, map_mul, ← mul_assoc]
  exact hrect.mul_right _ k.val k.le

variable {b : Budget} {t : Target b} {a : Frame b} {p : ℕ} [Fact p.Prime] [NeZero b.s]

private theorem center_label (l : Labels t a) (p : ℕ) [Fact p.Prime] (i : Fin a.P.σ.N) :
    center (l.center p i) = fun y => (l.z i y : ZMod p) := by
  funext y
  rw [center, Labels.center, map_intCast, ZMod.pow_card_pow]

private theorem pairing_bound (b : Budget) (T p : ℕ) :
    b.weight T p + b.radius T p ≤ b.capacity T p := by
  unfold Budget.weight Budget.radius Budget.capacity
  rw [← add_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) P_nonneg
  rw [add_assoc]
  exact add_le_add le_rfl (by scl unfold [Budget.ρ] only [b.hL0])

/-- Normalize the common jet once at the star. All columns are paired at
each label before restricting to the target columns for the identity. -/
public theorem pairing_of_separated {b : Budget} {t : Target b} {a : Frame b} {p : ℕ}
    [Fact p.Prime] [NeZero b.s]
    (l : Labels t a) (x : Fin b.d → ZMod p) (T : ℕ) (h : Separated l x T) : Paired l x T := by
  classical
  obtain ⟨F, hF, ⟨B, hw, ht, hrect⟩, hlow⟩ := h
  choose Φ hagree henc using hlow
  choose D hw' ht' hrect' using henc
  obtain ⟨A, ha, hinv⟩ := exists_jet_inverse (isUnit_iff_ne_zero.mpr hF) (b.radius T p)
  have hn := normalizes_witt (J := b.J T) ha hinv (center (l.center p a.P.star))
  choose V hvw hvt hv using fun r : b.Col T => hn (b.restrictCol T r)
  let U (r : b.Col T) (I : b.HighRow T) := (B * V r).coeff I.val
  let Y (j : Fin b.d) (r : b.Col T) (I : b.LowRow T) := (D j I.1 * V r).coeff I.2.val
  have high (i : Fin a.P.σ.N) (r : b.Col T) (k : b.FullCol T) :
      Jet (l.center p i) (b.radius T p)
        (∑ I, U r I * C (b.highEntry T (l.z i) I k : ZMod p))
        ((C F * ordShift (center (l.center p i)) (V r)).coeff k.val) := by
    refine pair_block (L := b.highRange T) (Nat.add_le_add_right ht _)
      (hvt r) (hrect _) k (fun I => (b.highEntry T (l.z i) I k : ZMod p)) ?_
    intro I
    rw [center_label]
    unfold Budget.highEntry Budget.highPoly Budget.tPoly
    change (Int.castRingHom (ZMod p)) _ = _
    rw [← coeff_map, map_translate, map_mul, map_pow, MvPolynomial.map_map, map_monomial, map_one, RingHom.ext_int ((Int.castRingHom (ZMod p)).comp (Int.castRingHom ℤ)) (Int.castRingHom _)]
    rfl
  refine ⟨U, Y, ?_, ?_, ?_, ?_⟩
  · intro r I
    exact ((hw.mul (hvw r)) I.val).mono (pairing_bound b T p)
  · intro j r I
    exact (((hw' j I.1).mul (hvw r)) I.2.val).mono (pairing_bound b T p)
  · intro j i r k
    refine (high i r k).trans ?_
    have hsum := (Rect.C (J := b.J T) (hagree j i)).mul_right
      (ordShift (center (l.center p i)) (V r)) k.val k.le
    rw [map_sum, Finset.sum_mul, coeff_sum_apply] at hsum
    refine hsum.trans (Jet.symm ?_)
    rw [Fintype.sum_sigma]
    refine Jet.sum fun m _ => ?_
    refine pair_block (L := b.lowRange T m) (Nat.add_le_add_right (ht' j m) _)
      (hvt r) (hrect' j m _) k (fun I => b.lowEntry T (x j) (l.z i) ⟨m,I⟩ k) ?_
    intro I
    rw [center_label]
    rfl
  · intro r k
    refine (high a.P.star r (b.restrictCol T k)).trans ?_
    simpa only [coeff_monomial_apply, Budget.restrictCol, Mon.val_injective.eq_iff]
      using hv r (b.restrictCol T k).val (b.restrictCol T k).le

#print axioms pairing_of_separated

end EffectiveGranville.Descent
