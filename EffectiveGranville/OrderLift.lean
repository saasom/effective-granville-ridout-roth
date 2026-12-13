module

public import EffectiveRoth.Interfaces
import EffectiveRoth.OrderTraceOrder
import EffectiveRoth.OrderTraceCoeff
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

noncomputable section
open EffectiveRoth
namespace EffectiveGranville.Descent
open Polynomial Real OrderTrace

namespace OrderLift
variable {d : ℕ} {α h : ℝ} {c : ℤ} (O : OrderData d α h c)

private theorem norm_unit {ℓ : ℕ} (s : ℕ) {N : ℤ} (hℓ : ℓ.Prime)
    (hN : |N| < (ℓ : ℤ)) (hN0 : N ≠ 0) :
    IsUnit (N : ZMod (ℓ^s)) := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
  apply IsCoprime.pow_left
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, hℓ.coprime_iff_not_dvd]
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hN0) (by
    rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs]
    exact hN)

variable {m : ℕ}

private theorem small_preimage [NeZero m] (D b : ℤ) (hu : IsUnit (D : ZMod m)) :
    ∃ b₀ : ℤ, |b₀| ≤ (m : ℤ) ∧ (D : ZMod m) * b₀ = (b : ZMod m) := by
  let z := (D : ZMod m)⁻¹ * b
  refine ⟨z.val, ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity)]
    exact_mod_cast z.val_lt.le
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    unfold z
    rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]

private theorem power_congr {g g₁ : Fin d → ℤ}
    (hg : ∀ i, (g₁ i : ZMod m) = g i) :
    (powerPoly g₁).map (Int.castRingHom (ZMod m)) =
      (powerPoly g).map (Int.castRingHom (ZMod m)) := by
  simp only [powerPoly, Polynomial.map_sum, Polynomial.map_mul, map_C,
    Int.coe_castRingHom, hg]

/-- Reduction commutes with each column of the multiplication matrix,
so also with the norm. -/
private theorem det_congr {p p₁ : ℤ[X]} (f : ℤ →+* ZMod m)
    (hp : p₁.map f = p.map f) :
    f (mult O p₁).det = f (mult O p).det := by
  rw [RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  change f (((p₁ * X ^ j.val) %ₘ O.F).coeff i.val) =
    f (((p * X ^ j.val) %ₘ O.F).coeff i.val)
  rw [← coeff_map, ← coeff_map, map_modByMonic f O.monic,
    map_modByMonic f O.monic, Polynomial.map_mul, Polynomial.map_mul, hp]

private theorem reduced_coprime (j₀ : Fin d) (hj₀ : j₀.val = 0) (p : ℤ[X])
    (f : ℤ →+* ZMod m) (hu : IsUnit (f (mult O p).det)) :
    IsCoprime (O.F.map f) (p.map f) := by
  obtain ⟨v, hv⟩ := quotient O p j₀ hj₀
  have hdiv : O.F ∣ C (mult O p).det - p * powerPoly v := by
    apply divides O _ j₀
    rw [map_sub, map_mul, hv]
    simp
  have hd := Polynomial.map_dvd f hdiv
  rw [Polynomial.map_sub, map_C, Polynomial.map_mul] at hd
  obtain ⟨z, hz⟩ := hd
  apply IsCoprime.of_mul_right_left (y := p.map f) (z := (powerPoly v).map f)
  apply IsCoprime.of_add_mul_left_right (z := z)
  rw [← hz, add_sub_cancel]
  exact (isCoprime_zero_left.mpr (hu.map C)).of_isCoprime_of_dvd_left (dvd_zero _)

private theorem low_rem (hd : 0 < d) (y y₁ : Fin d → ℤ) :
    (powerPoly y - powerPoly y₁) %ₘ O.F = powerPoly y - powerPoly y₁ := by
  have hlow (v : Fin d → ℤ) : (powerPoly v).natDegree < d := by
    apply lt_of_le_of_lt _ (show d - 1 < d by omega)
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  apply (modByMonic_eq_self_iff O.monic).mpr
  apply degree_lt_degree
  rw [O.degree]
  exact (natDegree_sub_le _ _).trans_lt (max_lt (hlow y) (hlow y₁))

/-- After cancellation modulo the monic polynomial the two reduced
representatives have degree below d, giving equality coefficientwise. -/
private theorem y_congr {a q a₁ q₁ N : ℤ} {g g₁ y y₁ : Fin d → ℤ} {E : ℕ}
    (f : ℤ →+* ZMod m) (ha : f a₁ = f a) (hq : f q₁ = f q)
    (hg : (powerPoly g₁).map f = (powerPoly g).map f)
    (hu : IsCoprime (O.F.map f) ((powerPoly g).map f))
    (hid : OrderIdentity O.F E c a q N g y)
    (hid₁ : OrderIdentity O.F E c a₁ q₁ N g₁ y₁) (i : Fin d) :
    f (y i) = f (y₁ i) := by
  have h₁ := Polynomial.map_dvd f hid₁
  have h₂ := Polynomial.map_dvd f hid
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_C,
    map_mul, ha, hq, hg] at h₁ h₂
  have hsub := dvd_sub h₁ h₂
  rw [sub_sub_sub_cancel_left, ← mul_sub, ← Polynomial.map_sub] at hsub
  have hdiv := hu.pow_right.dvd_of_dvd_mul_left hsub
  rw [← modByMonic_eq_zero_iff_dvd (O.monic.map f), ← map_modByMonic f O.monic,
    low_rem O (Nat.zero_le _ |>.trans_lt i.isLt), Polynomial.map_sub, sub_eq_zero] at hdiv
  simpa only [coeff_map, coeff_power] using congrArg (fun p => p.coeff i.val) hdiv

private theorem lift_identity (j₀ : Fin d) (hj₀ : j₀.val = 0)
    (g₁ : Fin d → ℤ) (D N a₀ q₀ : ℤ) (E : ℕ)
    (hnorm : (D : ℂ) = ∏ j, aeval (O.roots j) (powerPoly g₁)) (hD : D ≠ 0) :
    ∃ y₁ : Fin d → ℤ, OrderIdentity O.F E c (D^E * a₀) (D^E * q₀) N g₁ y₁ ∧
      ∀ j, aeval (O.roots j) (powerPoly y₁) =
        (N : ℂ)^E * (((c : ℂ) * a₀ - O.roots j * q₀) *
          (∏ k ∈ Finset.univ.erase j, aeval (O.roots k) (powerPoly g₁)) ^ E) := by
  have hg₁ : g₁ ≠ 0 := by
    intro he
    have he' : powerPoly g₁ = 0 := by simp [he, powerPoly]
    rw [he'] at hnorm
    apply hD
    apply Int.cast_injective (α := ℂ)
    rw [hnorm, Int.cast_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (map_zero _)
  obtain ⟨D', y₀, -, hnorm', hid, hy₀⟩ := integral_y O g₁ hg₁ a₀ q₀ E j₀ hj₀
  have hDD : D' = D := Int.cast_injective (α := ℂ) (hnorm'.trans hnorm.symm)
  subst D'
  let y₁ := coords O (C (N^E) * powerPoly y₀)
  have hy₁ (j : Fin d) : aeval (O.roots j) (powerPoly y₁) =
      (N : ℂ)^E * aeval (O.roots j) (powerPoly y₀) := by
    unfold y₁
    rw [eval_coords, map_mul]
    simp
  refine ⟨y₁, ?_, fun j => by rw [hy₁, hy₀]⟩
  obtain ⟨u, hu⟩ := hid
  have hzero := congrArg (aeval (O.roots j₀)) hu
  simp only [map_sub, map_mul, map_pow, eq_intCast, map_intCast, aeval_X, O.root,
    zero_mul, sub_eq_zero] at hzero
  apply divides O _ j₀
  simp only [map_sub, map_mul, map_pow, eq_intCast, map_intCast, aeval_X, hy₁, sub_eq_zero]
  rw [mul_left_comm _ ((N : ℂ) ^ E), ← hzero]
  ring

private theorem small_exp {ℓ s : ℕ} (hℓ : 0 < ℓ) {x : ℤ} :
    |x| ≤ (ℓ : ℤ)^s ↔ |(x : ℝ)| ≤ exp ((s : ℝ) * log ℓ) := by
  rw [exp_nat_mul, exp_log (by exact_mod_cast hℓ)]
  norm_cast

private theorem prod_bound {s : ℕ} {T : ℝ} (hh : 1 ≤ h) (hle : h ≤ T)
    (hds : d ≤ s) (g : Fin d → ℤ) (hg : ∀ i, |(g i : ℝ)| ≤ exp (s*T))
    (I : Finset (Fin d)) :
    ‖∏ j ∈ I, aeval (O.roots j) (powerPoly g)‖ ≤ exp (5*(s:ℝ)^2*T) := by
  have hd : (d : ℝ) ≤ s := by exact_mod_cast hds
  have hT : 1 ≤ T := hh.trans hle
  have hT0 : 0 ≤ T := by linarith
  have hst : (s : ℝ) ≤ s*T := le_mul_of_one_le_right (by positivity) hT
  have hsize : (d : ℝ) ≤ exp (s*T) := by linarith [add_one_le_exp (s*T)]
  have he (j : Fin d) : ‖aeval (O.roots j) (powerPoly g)‖ ≤ exp (5*s*T) := by
    rw [eval_power]
    calc
      _ ≤ ∑ i : Fin d, exp (s*T) * exp (3*d*h) := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, Complex.norm_intCast]
        exact mul_le_mul (hg i) (root_pow O hh j i) (norm_nonneg _) (exp_pos _).le
      _ = d * (exp (s*T) * exp (3*d*h)) := by simp
      _ ≤ exp (s*T) * (exp (s*T) * exp (3*s*T)) := by
        have h0 : 0 ≤ h := by linarith
        gcongr
      _ = exp (5*s*T) := by rw [← exp_add, ← exp_add]; congr 1; ring
  have hi : (I.card : ℝ) ≤ s := by
    exact_mod_cast ((Finset.card_le_univ I).trans (by simpa using hds) : I.card ≤ s)
  rw [norm_prod]
  calc
    _ ≤ ∏ _j ∈ I, exp (5*s*T) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => he j)
    _ = exp (I.card * (5*s*T)) := by rw [Finset.prod_const, exp_nat_mul]
    _ ≤ exp (s * (5*s*T)) := by gcongr
    _ = _ := by congr 1; ring

private theorem linear_bound {s : ℕ} {T : ℝ} (hh : 1 ≤ h) (hle : h ≤ T)
    (hs : 100 ≤ s) (hc : |(c : ℝ)| ≤ exp h) {a q : ℤ}
    (ha : |(a : ℝ)| ≤ exp (s*T)) (hq : |(q : ℝ)| ≤ exp (s*T)) (j : Fin d) :
    ‖(c : ℂ) * a - O.roots j * q‖ ≤ exp (5*s*T) := by
  have hs' : (100 : ℝ) ≤ s := by exact_mod_cast hs
  have hT : T ≤ s*T := le_mul_of_one_le_left (by linarith) (by linarith)
  have h2 : 2 ≤ exp T := by linarith [add_one_le_exp T]
  calc
    _ ≤ ‖(c : ℂ) * a‖ + ‖O.roots j * q‖ := norm_sub_le _ _
    _ ≤ exp (3*h) * exp (s*T) + exp (3*h) * exp (s*T) := by
      rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast, Complex.norm_intCast]
      have hc' : |(c : ℝ)| ≤ exp (3*h) := hc.trans (exp_le_exp.mpr (by linarith))
      have := O.bound j
      gcongr
    _ ≤ exp T * (exp (3*h) * exp (s*T)) := by rw [← two_mul]; gcongr
    _ ≤ _ := by rw [← exp_add, ← exp_add, exp_le_exp]; linarith

/-- Exponent budget including the inverse Vandermonde estimate. -/
private theorem exponent_bound {s d E T : ℝ} (hs : 100 ≤ s) (hd : 0 ≤ d)
    (hds : d ≤ s) (hEs : E ≤ s) (hh : 1 ≤ h) (hle : h ≤ T) :
    E*T + (5*s*T + E*(5*s^2*T)) + 4*d^2*h ≤ s^5*T := by
  have ht : 0 ≤ T := by linarith
  have hh0 : 0 ≤ h := by linarith
  have hs0 : 0 ≤ s := by linarith
  have h₂ : s ≤ s^2 := by nlinarith
  have h₃ : s^2 ≤ s^3 := by nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg s)]
  have h₄ : 100*s^3 ≤ s^4 := by
    nlinarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ s^3 by positivity)]
  have h₅ : s^4 ≤ s^5 := by
    nlinarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ s^4 by positivity)]
  calc
    _ ≤ s*T + (5*s*T + s*(5*s^2*T)) + 4*s^2*T := by gcongr
    _ = (s + (5*s + s*(5*s^2)) + 4*s^2)*T := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) ht

private theorem scalar_bound {s E ℓ : ℕ} {D a₀ : ℤ}
    (hℓ : 0 < ℓ) (hle : 1 ≤ log ℓ) (hs : 100 ≤ s) (hEs : E ≤ s)
    (hD : |(D : ℝ)| ≤ exp (5*(s:ℝ)^2*log ℓ)) (ha₀ : |(a₀ : ℝ)| ≤ exp (s*log ℓ)) :
    |D^E * a₀| ≤ (ℓ : ℤ)^(s^5) := by
  rw [small_exp hℓ, Int.cast_mul, Int.cast_pow, abs_mul, abs_pow, Nat.cast_pow]
  have ht : 0 ≤ log ℓ := by linarith
  have hb := exponent_bound (h := 1) (s := (s : ℝ)) (d := 0) (E := E)
    (by exact_mod_cast hs) le_rfl (by positivity) (by exact_mod_cast hEs) le_rfl hle
  calc
    _ ≤ exp (5*(s:ℝ)^2*log ℓ)^E * exp (s*log ℓ) := by gcongr
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_add, exp_le_exp]
      linarith [show 0 ≤ (E : ℝ) * log ℓ by positivity,
        show 0 ≤ (s : ℝ) * log ℓ by positivity]

private theorem y_bound {s E ℓ : ℕ} {N a₀ q₀ : ℤ} {g₁ y₁ : Fin d → ℤ}
    (hh : 1 ≤ h) (hℓ : 0 < ℓ) (hle : h ≤ log ℓ) (hc : |(c : ℝ)| ≤ exp h)
    (hs : 100 ≤ s) (hds : d ≤ s) (hEs : E ≤ s)
    (hN : |N| < (ℓ : ℤ))
    (ha₀ : |(a₀ : ℝ)| ≤ exp (s*log ℓ)) (hq₀ : |(q₀ : ℝ)| ≤ exp (s*log ℓ))
    (hg₁ : ∀ i, |(g₁ i : ℝ)| ≤ exp (s*log ℓ))
    (hy₁ : ∀ j, aeval (O.roots j) (powerPoly y₁) =
      (N : ℂ)^E * (((c : ℂ) * a₀ - O.roots j * q₀) *
        (∏ k ∈ Finset.univ.erase j, aeval (O.roots k) (powerPoly g₁)) ^ E)) (i : Fin d) :
    |y₁ i| ≤ (ℓ : ℤ)^(s^5) := by
  rw [small_exp hℓ, Nat.cast_pow]
  have hb := exponent_bound (s := s) (d := d) (E := E)
    (by exact_mod_cast hs) (by positivity) (by exact_mod_cast hds)
    (by exact_mod_cast hEs) hh hle
  refine (coeff_bound O hh y₁ _ ?_ i).trans (exp_le_exp.mpr hb)
  intro j
  have hn : |(N : ℝ)| ≤ exp (log ℓ) := by
    rw [exp_log (by exact_mod_cast hℓ)]
    exact_mod_cast hN.le
  rw [hy₁, norm_mul, norm_pow, Complex.norm_intCast, norm_mul, norm_pow]
  have hp := prod_bound O hh hle hds g₁ hg₁ (Finset.univ.erase j)
  have ha := linear_bound O hh hle hs hc ha₀ hq₀ j
  rw [exp_add, exp_nat_mul, exp_add, exp_nat_mul]
  gcongr

end OrderLift

open OrderLift

/-- Lift equation (3) with the original norm fixed. The determinant of the new
multiplication matrix clears the denominators in the two scalar coordinates. -/
public theorem order_lift {d : ℕ} {α h : ℝ} {c : ℤ} (O : OrderData d α h c)
    (a q N : ℤ) (g y : Fin d → ℤ) (E s ℓ : ℕ)
    (hd : 1 ≤ d) (hds : d ≤ s) (hEs : E ≤ s) (hs : 100 ≤ s)
    (hh : 1 ≤ h) (hℓ : ℓ.Prime) (hle : h ≤ log ℓ) (hc : |(c : ℝ)| ≤ exp h)
    (hN : |N| < (ℓ : ℤ)) (hN0 : N ≠ 0)
    (hnorm : (N : ℂ) = ∏ j, aeval (O.roots j) (powerPoly g))
    (hid : OrderIdentity O.F E c a q N g y) :
    ∃ (a₁ q₁ : ℤ) (g₁ y₁ : Fin d → ℤ), OrderIdentity O.F E c a₁ q₁ N g₁ y₁ ∧
      (ℓ : ℤ)^s ∣ a₁ - a ∧ (ℓ : ℤ)^s ∣ q₁ - q ∧
      (∀ i, (ℓ : ℤ)^s ∣ g₁ i - g i) ∧ (∀ i, (ℓ : ℤ)^s ∣ y₁ i - y i) ∧
      |a₁| ≤ (ℓ : ℤ)^(s^5) ∧ |q₁| ≤ (ℓ : ℤ)^(s^5) ∧
      (∀ i, |g₁ i| ≤ (ℓ : ℤ)^s) ∧ (∀ i, |y₁ i| ≤ (ℓ : ℤ)^(s^5)) := by
  let j₀ : Fin d := ⟨0, by omega⟩
  let m := ℓ^s
  have hm : 1 < m := Nat.one_lt_pow (by omega) hℓ.one_lt
  have : NeZero m := ⟨by omega⟩
  have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr hm.ne'
  let f := Int.castRingHom (ZMod m)
  have hm' : (m : ℤ) = (ℓ : ℤ)^s := Nat.cast_pow ℓ s
  have residue (x z : ℤ) (he : f x = f z) : (ℓ : ℤ)^s ∣ z - x := by
    rw [← hm']
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub x z m).mp he
  let g₁ : Fin d → ℤ := fun i => (f (g i)).val
  have hg₁ (i : Fin d) : (g₁ i : ZMod m) = g i := by
    rw [show g₁ i = ((f (g i)).val : ℤ) from rfl, Int.cast_natCast, ZMod.natCast_zmod_val]
    rfl
  have hgs (i : Fin d) : |g₁ i| ≤ (ℓ : ℤ)^s := by
    unfold g₁
    rw [← hm', abs_of_nonneg (by positivity)]
    exact_mod_cast (f (g i)).val_lt.le
  have hgp := power_congr hg₁
  have hn : (mult O (powerPoly g)).det = N :=
    Int.cast_injective (α := ℂ) ((norm_eq O _).trans hnorm.symm)
  have hu : IsUnit (f (mult O (powerPoly g)).det) := by
    rw [hn]
    exact norm_unit s hℓ hN hN0
  let D := (mult O (powerPoly g₁)).det
  have hDu : IsUnit (f D) := by
    unfold D
    rw [det_congr O f hgp]
    exact hu
  have hD0 : D ≠ 0 := fun he => hDu.ne_zero (he ▸ map_zero f)
  have hDE : IsUnit ((D^E : ℤ) : ZMod m) := by
    rw [Int.cast_pow]
    exact hDu.pow E
  obtain ⟨a₀, ha₀, ha⟩ := small_preimage (D^E) a hDE
  obtain ⟨q₀, hq₀, hq⟩ := small_preimage (D^E) q hDE
  have ha₁ : f (D^E * a₀) = f a := by rw [map_mul]; exact ha
  have hq₁ : f (D^E * q₀) = f q := by rw [map_mul]; exact hq
  have hnorm₁ : (D : ℂ) = ∏ j, aeval (O.roots j) (powerPoly g₁) := norm_eq O _
  obtain ⟨y₁, hid₁, hy₁⟩ := lift_identity O j₀ rfl g₁ D N a₀ q₀ E hnorm₁ hD0
  have hcop := reduced_coprime O j₀ rfl (powerPoly g) f hu
  have hy := y_congr O f ha₁ hq₁ hgp hcop hid hid₁
  rw [hm', small_exp hℓ.pos] at ha₀ hq₀
  have hgexp := fun i => (small_exp hℓ.pos).mp (hgs i)
  have hD : |(D : ℝ)| ≤ exp (5*(s:ℝ)^2*log ℓ) := by
    rw [← Complex.norm_intCast, hnorm₁]
    exact prod_bound O hh hle hds g₁ hgexp Finset.univ
  exact ⟨D^E * a₀, D^E * q₀, g₁, y₁, hid₁, residue _ _ ha₁.symm, residue _ _ hq₁.symm,
    fun i => residue _ _ (hg₁ i).symm, fun i => residue _ _ (hy i),
    scalar_bound hℓ.pos (hh.trans hle) hs hEs hD ha₀,
    scalar_bound hℓ.pos (hh.trans hle) hs hEs hD hq₀, hgs,
    y_bound O hh hℓ.pos hle hc hs hds hEs hN ha₀ hq₀ hgexp hy₁⟩

end EffectiveGranville.Descent
