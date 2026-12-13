module

public import EffectiveGranville.StartSize
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Int.Basic
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! A common multiplier congruent to one clears all finite denominators.
Multiplying the two scalar coordinates and the order quotient by that
multiplier preserves the order identity with the original norm. -/

@[expose] public section
open EffectiveRoth
namespace EffectiveGranville.Descent
open Real

namespace Lifting

variable {b : Budget} {f : Polynomial ℤ} {a q : ℤ} {ℓ m : ℕ}

def res (m : ℕ) (x : ℤ) : ℤ := (x : ZMod m).val

theorem res_cast [NeZero m] (x : ℤ) : (res m x : ZMod m) = x := by
  rw [res, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem res_size [NeZero m] (x : ℤ) : |res m x| ≤ (m:ℤ) := by
  rw [res, abs_of_nonneg (by positivity)]
  exact_mod_cast (x : ZMod m).val_lt.le

theorem res_dvd [NeZero m] (x : ℤ) : (m:ℤ) ∣ res m x - x :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mp (res_cast x).symm

theorem scale_order {F : Polynomial ℤ} {c N : ℤ} {g y : Fin b.d → ℤ} (x : ℤ)
    (he : OrderIdentity F b.E c a q N g y) :
    OrderIdentity F b.E c (x*a) (x*q) N g (fun i => x*y i) := by
  open Polynomial in
    have hy : powerPoly (fun i => x*y i) = C x * powerPoly y := by
      simp only [powerPoly, Finset.mul_sum, map_mul, mul_assoc]
    unfold OrderIdentity
    rw [hy, mul_left_comm c x, map_mul C x, map_mul C x]
    convert dvd_mul_of_dvd_right he (C x) using 1
    ring

theorem hom_scale (hd : f.natDegree ≤ b.deg) (x : ℤ) :
    homEval f b.deg (x*a) (x*q) = x^b.deg * homEval f b.deg a q := by
  rw [homEval, homEval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hid := (Polynomial.le_natDegree_of_mem_supp i hi).trans hd
  rw [mul_pow, mul_pow, show x^b.deg = x^i * x^(b.deg-i) by
    rw [← pow_add, Nat.add_sub_of_le hid]]
  ring

theorem hom_cast {a' q' : ℤ} (ha : (a':ZMod m) = a) (hq : (q':ZMod m) = q) :
    (homEval f b.deg a' q' : ZMod m) = homEval f b.deg a q := by
  simp only [homEval, Int.cast_sum, Int.cast_mul, Int.cast_pow, ha, hq]

theorem small_inverse [NeZero m] (D : ℤ) (hu : IsUnit (D : ZMod m)) :
    ∃ x : ℤ, |x| ≤ (m:ℤ) ∧ ((D*x:ℤ) : ZMod m) = 1 := by
  let z := (D : ZMod m)⁻¹
  refine ⟨z.val, ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity)]
    exact_mod_cast z.val_lt.le
  · rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit _ hu

/-- In degree zero the form is already small and its original divisors
can be kept. Otherwise lifting each divisor by a least residue suffices. -/
theorem divisors (r : Start b f a q) (hℓ : ℓ.Prime) (hh : b.h ≤ log ℓ)
    (avoid : ¬ (ℓ:ℤ) ∣ homEval f b.deg a q) :
    ∃ D : b.Mark → ℤ, (∀ i, |D i| ≤ (ℓ:ℤ)^b.s) ∧
      (∀ i, (D i : ZMod (ℓ^b.s)) = r.facts.D i) ∧
      (∀ i, IsUnit (D i : ZMod (ℓ^b.s))) ∧
      (b.deg = 0 → ∀ i, D i = r.facts.D i) := by
  have hl := hℓ.two_le
  have : NeZero (ℓ^b.s) := ⟨by positivity⟩
  have hu : IsUnit (homEval f b.deg a q : ZMod (ℓ^b.s)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    apply IsCoprime.pow_left
    rwa [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast,
      hℓ.coprime_iff_not_dvd, ← Int.natCast_dvd]
  have hd (i) : IsUnit (r.facts.D i : ZMod (ℓ^b.s)) :=
    isUnit_of_dvd_unit (map_dvd (Int.castRingHom _) (r.good.2.2.2.1 i)) hu
  by_cases h : b.deg = 0
  · refine ⟨r.facts.D, ?_, fun _ => rfl, hd, fun _ _ => rfl⟩
    intro i
    have hs := r.value_size
    rw [h, pow_zero, mul_one] at hs
    have hv : |homEval f b.deg a q| ≤ (ℓ:ℤ) := by
      have hs' := hs.trans ((le_log_iff_exp_le (by positivity : (0:ℝ) < ℓ)).mp hh)
      rw [h]
      exact_mod_cast hs'
    have hi : |r.facts.D i| ≤ |homEval f b.deg a q| := by
      apply Int.le_of_dvd (abs_pos.mpr r.hv)
      rw [abs_dvd, ← Int.natCast_natAbs, Int.dvd_natAbs]
      exact r.good.2.2.2.1 i
    refine (hi.trans hv).trans ?_
    simpa using pow_le_pow_right₀ (by omega : 1 ≤ (ℓ:ℤ))
      (by have := b.hs; omega : 1 ≤ b.s)
  · refine ⟨fun i => res (ℓ^b.s) (r.facts.D i), ?_, fun i => res_cast _,
      fun i => by rw [res_cast]; exact hd i, fun e => (h e).elim⟩
    intro i
    rw [← Nat.cast_pow]
    exact res_size _

theorem clearing (hℓ : ℓ.Prime) {D : b.Mark → ℤ}
    (hD : ∀ i, |D i| ≤ (ℓ:ℤ)^b.s)
    (hu : ∀ i, IsUnit (D i : ZMod (ℓ^b.s))) :
    ∃ x : ℤ, (x : ZMod (ℓ^b.s)) = 1 ∧ |x| ≤ (ℓ:ℤ)^(b.s^4) ∧
      ∀ i, D i ^ multiplicity (E:=b.E) i ∣ x := by
  have hl := hℓ.two_le
  have : NeZero (ℓ^b.s) := ⟨by positivity⟩
  let P := ∏ i, D i ^ multiplicity (E:=b.E) i
  have hp : IsUnit (P : ZMod (ℓ^b.s)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    apply IsCoprime.prod_right
    exact fun i _ => ((ZMod.coe_int_isUnit_iff_isCoprime _ _).mp (hu i)).pow_right
  obtain ⟨z,hz,h⟩ := small_inverse _ hp
  rw [Nat.cast_pow] at hz
  exact ⟨P*z,h,b.clearing_size hl hD hz,
    fun i => dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _⟩

/-- Divide the newly evaluated form, then cancel the unit denominator
modulo the helper prime power to recover the old quotient. -/
theorem quotients (r : Start b f a q) (hℓ : ℓ.Prime) (hh : b.h ≤ log ℓ)
    {D : b.Mark → ℤ} (hd : ∀ i, (D i : ZMod (ℓ^b.s)) = r.facts.D i)
    (hu : ∀ i, IsUnit (D i : ZMod (ℓ^b.s)))
    (hz : b.deg = 0 → ∀ i, D i = r.facts.D i)
    {x a₀ q₀ : ℤ} (hx : ∀ i, D i ^ multiplicity (E:=b.E) i ∣ x)
    (ha : ((x*a₀:ℤ) : ZMod (ℓ^b.s)) = a) (hq : ((x*q₀:ℤ) : ZMod (ℓ^b.s)) = q)
    (ha' : |x*a₀| ≤ (ℓ:ℤ)^(b.s^6)) (hq' : |x*q₀| ≤ (ℓ:ℤ)^(b.s^6)) :
    ∃ Y : b.Mark → ℤ,
      (∀ i, homEval f b.deg (x*a₀) (x*q₀) = D i ^ multiplicity (E:=b.E) i * Y i) ∧
      (∀ i, (Y i : ZMod (ℓ^b.s)) = r.facts.Y i) ∧
      ∀ i, |Y i| ≤ (ℓ:ℤ)^(b.s^8) := by
  have hl := hℓ.two_le
  have : Nontrivial (ZMod (ℓ^b.s)) :=
    ZMod.nontrivial_iff.mpr (Nat.one_lt_pow (by have := b.hs; omega) hℓ.one_lt).ne'
  let V := homEval f b.deg (x*a₀) (x*q₀)
  have hdv (i : b.Mark) : D i ^ multiplicity (E:=b.E) i ∣ V := by
    by_cases h : b.deg = 0
    · have hV : V = homEval f b.deg a q := by
        have hz' (i) (hi : i ∈ f.support) : i = 0 :=
          Nat.eq_zero_of_le_zero ((Polynomial.le_natDegree_of_mem_supp i hi).trans
            (r.hdeg.trans_eq h))
        unfold V homEval
        apply Finset.sum_congr rfl
        intro i hi
        simp only [hz' i hi, h, Nat.sub_zero, pow_zero]
      rw [hV, hz h i, r.good.1 i]
      exact dvd_mul_right _ _
    · unfold V
      rw [hom_scale r.hdeg]
      exact dvd_mul_of_dvd_left ((hx i).trans (dvd_pow_self _ h)) _
  let Y (i : b.Mark) := V / D i ^ multiplicity (E:=b.E) i
  have he (i) : V = D i ^ multiplicity (E:=b.E) i * Y i :=
    (Int.mul_ediv_cancel' (hdv i)).symm
  refine ⟨Y,he,?_,?_⟩
  · intro i
    apply ((hu i).pow (multiplicity (E:=b.E) i)).mul_left_cancel
    have hv : (V : ZMod (ℓ^b.s)) = homEval f b.deg a q :=
      hom_cast (b:=b) ha hq
    rw [he i, r.good.1 i, Int.cast_mul, Int.cast_pow, Int.cast_mul, Int.cast_pow,
      hd i] at hv
    rw [hd i]
    exact hv
  · intro i
    have hn : D i ≠ 0 := fun h => (hu i).ne_zero (by rw [h, Int.cast_zero])
    refine le_trans (b := |V|) ?_
      (b.helper_value_size hl hh r.hdeg r.hheight ha' hq')
    rw [he i, abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs (pow_ne_zero _ hn))

end Lifting
end EffectiveGranville.Descent
