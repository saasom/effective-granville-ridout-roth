module

public import EffectiveRoth.Interfaces
public import EffectiveGranville.Layout
import OAI.NumberTheory.EffectiveVojta.Obstruction.TaylorTranslation
import OAI.NumberTheory.Transcendence.Arith.Scl

/-! Truncated Taylor translation from the helper labels to the target (p. 16). -/

namespace EffectiveGranville.Descent
open Polynomial Real
open MvPolynomial OAI.NumberTheory.EffectiveVojta.Obstruction

private theorem translation_room {b : Budget} (a : Frame b) (T : ℕ) :
    b.j₀ T + a.P.prec T ≤ b.J T := by
  have hρ : 2 * exp (-10 * a.P.X) ≤ b.ρ := by
    rw [a.hX]
    scl unfold [Budget.ρ] only [b.hk, b.hkX, b.hL0]
  have hprec : (a.P.prec T : ℝ) ≤ exp (-10 * a.P.X) * T :=
    Nat.floor_le (by positivity)
  have h : 2 * a.P.prec T ≤ b.J T := by
    apply Nat.le_floor
    rw [Nat.cast_mul, Nat.cast_ofNat]
    refine (mul_le_mul_of_nonneg_left hprec (by positivity : (0 : ℝ) ≤ 2)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _)
  unfold Budget.j₀
  omega

/-- The same bounded matrix transports every integral polynomial's full helper
jet to its restricted target jet modulo the simulation prime power. -/
public theorem translation_matrix {b : Budget} {t : Target b} {a : Frame b} (l : Labels t a)
    (T : ℕ) (i : Fin a.P.σ.N) :
    ∃ M : Matrix (b.FullCol T) (b.Col T) ℤ,
      (∀ r k, |M r k| ≤ (a.P.prime i:ℤ)^(a.P.prec T)) ∧
      ∀ (F : MvPolynomial b.Axis ℤ) (k : b.Col T),
        (a.P.prime i:ℤ)^(a.P.prec T) ∣
          (∑ r : b.FullCol T, (translate (l.z i) F).coeff r.val * M r k) -
          (translate t.z F).coeff k.val := by
  have hd (x) : (a.P.prime i : ℤ) ∣ (t.z - l.z i) x := by
    rw [Pi.sub_apply, dvd_sub_comm]
    have hs := b.hs
    exact (dvd_pow_self _ (by omega : b.s ≠ 0)).trans (l.sim i x)
  obtain ⟨M, hM, hshift⟩ := Probe.shift_matrix (translation_room a T)
    (Nat.cast_pos.mpr (a.primes i).pos) hd
  refine ⟨M, hM, fun F k => ?_⟩
  have h := hshift (translate (l.z i) F) k
  rw [translate_translate, sub_add_cancel] at h
  exact h.symm.dvd

end EffectiveGranville.Descent

#print axioms EffectiveGranville.Descent.translation_matrix
