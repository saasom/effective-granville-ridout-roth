module

public import EffectiveGranville.Pairing
public import EffectiveGranville.Separation
public import EffectiveRoth.SplitPrimes
import Mathlib.RingTheory.WittVector.Compare

/-! Unbounded primes supporting simultaneous full-column pairings, with
one fixed integer excluded in addition to the arithmetic denominators. -/

open EffectiveRoth
namespace EffectiveGranville.Descent
open Filter Polynomial OAI.NumberTheory.ABC.Witt
variable {b : Budget} {t : Target b} {a : Frame b}

@[expose] public def Abundant [NeZero b.s] (l : Labels t a) : Prop :=
  ∀ B : ℤ, B ≠ 0 →
    ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, (B : ZMod p) ≠ 0 ∧
      ∃ x : Fin b.d → ZMod p, Function.Injective x ∧
        (∀ j, aeval (x j) t.O.F = 0) ∧ JointSeed l x

public theorem pairing_primes [NeZero b.s] (l : Labels t a) (hs : Abundant l)
    (T : ℕ) (hJ : 1 ≤ b.J T) (hT : b.k^2 ≤ T) (B : ℤ) (hB : B ≠ 0) :
    ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, (B : ZMod p) ≠ 0 ∧
      ∃ x : Fin b.d → ZMod p, Function.Injective x ∧
        (∀ j, aeval (x j) t.O.F = 0) ∧ Paired l x T := by
  have hθ : b.θ ≠ 0 := by have := b.hbase; omega
  have h := hs (b.θ * t.r.v.det * B) (mul_ne_zero (mul_ne_zero hθ t.det) hB)
  refine h.mono ?_
  rintro p ⟨inst,hn,x,hinj,hx,hraw⟩
  simp only [Int.cast_mul, ne_eq, mul_eq_zero, not_or] at hn
  obtain ⟨⟨hu,hv⟩,hB'⟩ := hn
  have hseed := seed_of_raw l x hraw hu hv
  exact ⟨inferInstance,hB',x,hinj,hx,
    pairing_of_separated l x T (separated_of_seed l x T hJ hT hseed)⟩

end EffectiveGranville.Descent
