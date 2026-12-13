module

public import EffectiveRoth.Pairing
public import EffectiveRoth.Separation
public import EffectiveRoth.SplitPrimes
import Mathlib.RingTheory.WittVector.Compare

/-! Unbounded primes supporting simultaneous full-column pairings, with
one fixed integer excluded in addition to the arithmetic denominators. -/

namespace EffectiveRoth
open Filter Polynomial OAI.NumberTheory.ABC.Witt
variable {b : Budget} {t : Target b} {a : Frame b}

public theorem pairing_primes [NeZero b.s] (l : Labels t a) (hs : b.Supports)
    (T : ℕ) (hJ : 1 ≤ b.J T) (hT : b.k^2 ≤ T) (B : ℤ) (hB : B ≠ 0) :
    ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, (B : ZMod p) ≠ 0 ∧
      ∃ x : Fin b.d → ZMod p, Function.Injective x ∧
        (∀ j, aeval (x j) t.O.F = 0) ∧ Paired l x T := by
  have hθ : b.θ ≠ 0 := by have := b.hbase; omega
  have h := split_primes t.O b.s (NeZero.pos _)
    (t.c * t.N * b.θ * t.r.v.det * B)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero t.hc0 t.hn) hθ) t.det) hB)
  refine (h.and_eventually (eventually_gt_atTop b.L)).mono ?_
  rintro p ⟨⟨hp,hn,r,hr,hinj⟩,hL⟩
  let : Fact p.Prime := ⟨hp⟩
  simp only [Int.cast_mul, ne_eq, mul_eq_zero, not_or] at hn
  obtain ⟨⟨⟨⟨hc,hN⟩,hu⟩,hv⟩,hB'⟩ := hn
  let π : ZMod (p^b.s) →+* W p b.s (ZMod p) :=
    ((TruncatedWittVector.zmodEquivTrunc p b.s).trans W.mathRingEquiv.symm).toRingHom
  let y := fun j => π (r j)
  let x := fun j => W.base (y j)
  have hy (j) : aeval (y j) t.O.F = 0 := by
    change aeval (π.toIntAlgHom (r j)) t.O.F = 0
    rw [aeval_algHom_apply, hr, map_zero]
  have hx (j) : aeval (x j) t.O.F = 0 := by
    change aeval (W.base.toIntAlgHom (y j)) t.O.F = 0
    rw [aeval_algHom_apply, hy, map_zero]
  have he : W.base.comp π = ZMod.castHom (dvd_pow_self p (NeZero.ne b.s)) (ZMod p) := by
    apply RingHom.ext
    intro z
    obtain ⟨u,rfl⟩ := ZMod.intCast_surjective z
    rw [map_intCast, map_intCast]
  rw [← he] at hinj
  have hraw := raw_seed l hs hL hc hN y hy
  have hseed := seed_of_raw l x hraw hu hv
  exact ⟨inferInstance,hB',x,hinj,hx,
    pairing_of_separated l x T (separated_of_seed l x T hJ hT hseed)⟩

end EffectiveRoth
