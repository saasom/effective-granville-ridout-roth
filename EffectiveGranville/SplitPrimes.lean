module

public import EffectiveRoth.Interfaces
public import EffectiveGranville.Statement
public import Mathlib.Data.ZMod.Basic
import EffectiveGranville.ArchRoots
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Dynamics.Newton

/-! Simultaneous specialization of the target order and the affine roots.
The Schur and eventual-quotient arguments are adapted from EffectiveRoth.SplitPrimes. -/

namespace EffectiveGranville.Descent
open Polynomial Filter

noncomputable section
namespace SplitPrimes
/-! Schur's argument, applied on a progression with step divisible by the
initial value and by every prime up to the given bound. -/

private theorem schur (f : ℤ[X]) (hf : 0 < f.natDegree) (n : ℕ) :
    ∃ p : ℕ, n < p ∧ p.Prime ∧ ∃ a : ℤ, (p : ℤ) ∣ f.eval a := by
  have he : Tendsto f.eval cofinite cofinite :=
    (f.tendstoCofinite_of_natDegree_ne_zero hf.ne').tendsto_cofinite
  obtain ⟨x, hx⟩ := (he.eventually (eventually_cofinite_ne 0)).exists
  let b := f.eval x
  have hb : b ≠ 0 := hx
  let g := fun t : ℤ => x + b * n.factorial * t
  have hinj : Function.Injective g := by
    intro u v huv
    exact mul_left_cancel₀ (mul_ne_zero hb (by exact_mod_cast (Nat.factorial_pos n).ne'))
      (add_left_cancel huv)
  have ht := he.comp hinj.tendsto_cofinite
  obtain ⟨t, h₁, h₂⟩ := (ht.eventually
    ((eventually_cofinite_ne b).and (eventually_cofinite_ne (-b)))).exists
  obtain ⟨m, hm⟩ := sub_dvd_eval_sub (g t) x f
  have heq : f.eval (g t) = b * (1 + n.factorial * t * m) := by
    change f.eval (g t) - b = (g t - x) * m at hm
    rw [sub_eq_iff_eq_add.mp hm]
    unfold g
    ring
  have hq : (1 + (n.factorial : ℤ) * t * m).natAbs ≠ 1 := by
    intro h
    rcases Int.natAbs_eq (1 + (n.factorial : ℤ) * t * m) with h' | h'
    · apply h₁
      rw [h] at h'
      simpa only [Function.comp_apply, h', Int.ofNat_one, mul_one] using heq
    · apply h₂
      rw [h] at h'
      simpa only [Function.comp_apply, h', Int.ofNat_one, mul_neg, mul_one] using heq
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hq
  have hd' := Int.natCast_dvd.mpr hd
  refine ⟨p, ?_, hp, g t, heq.symm ▸ dvd_mul_of_dvd_right hd' b⟩
  by_contra! hle
  have hdvd := Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hle)
  have hone := (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd t) m)).mp hd'
  exact hp.not_dvd_one (by exact_mod_cast hone)

/-! Work in the product of the residue rings modulo eventual equality. This
allows us to clear *all* fixed denominators at once, without a discriminant
calculation. A unit in this quotient is a unit in every sufficiently late
component, which will keep distinct conjugates distinct even modulo p. -/

section Product
variable (A : ℕ → Type) [∀ n, CommRing (A n)]

private def vanishing : Ideal (∀ n, A n) where
  carrier := {x | ∀ᶠ n in atTop, x n = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro x y hx hy
    filter_upwards [hx, hy] with n h k
    exact show x n + y n = 0 by rw [h, k, add_zero]
  smul_mem' := by
    intro x y hy
    filter_upwards [hy] with n h
    exact show x n * y n = 0 by rw [h, mul_zero]

private abbrev Residue := (∀ n, A n) ⧸ vanishing A
private abbrev reduce := Ideal.Quotient.mk (vanishing A)

variable {A}

private theorem reduce_eq {x y : ∀ n, A n} :
    reduce A x = reduce A y ↔ ∀ᶠ n in atTop, x n = y n := by
  rw [Ideal.Quotient.eq]
  change (∀ᶠ n in atTop, (x - y) n = 0) ↔ _
  simp only [Pi.sub_apply, sub_eq_zero]

private theorem reduce_unit {x : ∀ n, A n} :
    IsUnit (reduce A x) ↔ ∀ᶠ n in atTop, IsUnit (x n) := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := h.exists_right_inv
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective u
    have he : reduce A (x * y) = reduce A 1 := by rw [map_mul, map_one]; exact hu
    filter_upwards [reduce_eq.mp he] with n hn
    exact isUnit_of_dvd_one ⟨y n, hn.symm⟩
  · intro h
    let y := fun n => Ring.inverse (x n)
    have he : reduce A (x * y) = reduce A 1 :=
      reduce_eq.mpr (h.mono fun _ hn => Ring.mul_inverse_cancel _ hn)
    rw [map_mul, map_one] at he
    exact isUnit_of_dvd_one ⟨_, he.symm⟩

private theorem map_int_aeval {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : R) (f : ℤ[X]) :
    aeval (φ x) f = φ (aeval x f) :=
  aeval_algHom_apply φ.toIntAlgHom x f

private theorem pi_eval (x : ∀ n, A n) (f : ℤ[X]) (n : ℕ) :
    (aeval x f) n = aeval (x n) f :=
  (map_int_aeval (Pi.evalRingHom A n) x f).symm

end Product

/-- In a rational algebra, separability makes the derivative a unit at
an approximate root whose error is nilpotent. -/
private theorem lift_root {R : Type} [CommRing R] [Algebra ℚ R]
    {f : ℚ[X]} (hf : f.Separable) (x : R) (hx : IsNilpotent (aeval x f)) :
    ∃ y : R, aeval y f = 0 := by
  obtain ⟨a, b, hab⟩ := ((separable_def f).mp hf).map (aeval x).toRingHom
  change a * aeval x f + b * aeval x (derivative f) = 1 at hab
  have hu : IsUnit (aeval x (derivative f)) := by
    apply isUnit_of_mul_isUnit_right (x := b)
    rw [eq_sub_of_add_eq' hab]
    exact ((Commute.all _ _).isNilpotent_mul_left hx).isUnit_one_sub
  obtain ⟨y, ⟨_, hy⟩, _⟩ := existsUnique_nilpotent_sub_and_aeval_eq_zero hx hu
  exact ⟨y, hy⟩

private theorem lift_field {K R : Type} [Field K] [Algebra ℚ K] [CommRing R]
    (pb : PowerBasis ℚ K) (hz : ∀ z : ℤ, z ≠ 0 → IsUnit (z : R))
    (f : ℤ[X]) (b : ℤ) (hb : b ≠ 0)
    (hf : f.map (algebraMap ℤ ℚ) = b • minpoly ℚ pb.gen)
    (x : R) (hx : IsNilpotent (aeval x f)) :
    Nonempty (K →+* R) := by
  let φ : ℚ →+* R := IsLocalization.lift (M := nonZeroDivisors ℤ) (g := Int.castRingHom R)
    (fun z => hz z (nonZeroDivisors.ne_zero z.property))
  let : Algebra ℚ R := φ.toAlgebra
  rw [← aeval_map_algebraMap ℚ x, hf, map_zsmul, zsmul_eq_mul] at hx
  obtain ⟨n, hn⟩ := hx
  rw [mul_pow, ((hz b hb).pow n).mul_right_eq_zero] at hn
  have hsep : (minpoly ℚ pb.gen).Separable := (minpoly.irreducible pb.isIntegral_gen).separable
  obtain ⟨y, hy⟩ := lift_root hsep x ⟨n, hn⟩
  exact ⟨(pb.lift y hy).toRingHom⟩

private abbrev Rings (p : ℕ → ℕ) (s n : ℕ) := ZMod (p n ^ s)

private theorem unit_int {p : ℕ → ℕ} (hp : ∀ n, n < p n) (hprime : ∀ n, (p n).Prime)
    {s : ℕ} (hs : 0 < s) (z : ℤ) (hz : z ≠ 0) :
    IsUnit (z : Residue (Rings p s)) := by
  rw [← map_intCast (reduce (Rings p s)), reduce_unit]
  filter_upwards [eventually_ge_atTop z.natAbs] with n hn
  rw [Pi.intCast_apply]
  have hu : IsUnit (z.natAbs : ZMod (p n ^ s)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow (hprime n) hs).mpr
      (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hz) (hn.trans_lt (hp n)))
  rcases Int.natAbs_eq z with h | h
  · rw [h, Int.cast_natCast]
    exact hu
  · rw [h, Int.cast_neg, Int.cast_natCast]
    exact hu.neg

private theorem nilpotent_eval (p : ℕ → ℕ) (s : ℕ) (f : ℤ[X])
    (a : ℕ → ℤ) (ha : ∀ n, (p n : ℤ) ∣ f.eval (a n)) :
    ∃ x : Residue (Rings p s), IsNilpotent (aeval x f) := by
  let t : ∀ n, Rings p s n := fun n => (a n : ZMod (p n ^ s))
  refine ⟨reduce (Rings p s) t, s, ?_⟩
  erw [map_int_aeval (reduce (Rings p s)) t f, ← map_pow]
  suffices h : aeval t f ^ s = 0 by erw [h, map_zero]
  funext n
  rw [Pi.pow_apply, pi_eval, Pi.zero_apply]
  change aeval (algebraMap ℤ (ZMod (p n ^ s)) (a n)) f ^ s = 0
  rw [aeval_algebraMap_apply_eq_algebraMap_eval, ← map_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  rw [Int.natCast_pow]
  exact pow_dvd_pow_of_dvd (ha n) s

private theorem specialize (K : Type) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {s : ℕ} (hs : 0 < s) :
    ∃ p : ℕ → ℕ, (∀ n, n < p n) ∧ (∀ n, (p n).Prime) ∧
      Nonempty (K →+* Residue (Rings p s)) := by
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ K
  let f := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ pb.gen)
  obtain ⟨b, hb, hf⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ pb.gen)
  have hb' := nonZeroDivisors.ne_zero hb
  have hdeg : 0 < f.natDegree := by
    apply lt_of_lt_of_le _ (natDegree_map_le (f := algebraMap ℤ ℚ))
    unfold f
    rw [hf, natDegree_smul _ hb']
    exact minpoly.natDegree_pos pb.isIntegral_gen
  choose p hp hprime a ha using schur f hdeg
  obtain ⟨x, hx⟩ := nilpotent_eval p s f a ha
  exact ⟨p, hp, hprime, lift_field pb (unit_int hp hprime hs) f b hb' hf x hx⟩

private theorem realize {K : Type} [Field K] {A : ℕ → Type} [∀ n, CommRing (A n)]
    (φ : K →+* Residue A) {d : ℕ} (f : ℤ[X])
    (r : Fin d → K) (hroot : ∀ i, aeval (r i) f = 0) (hinj : Function.Injective r) :
    ∀ᶠ n in atTop, ∃ t : Fin d → A n, (∀ i, aeval (t i) f = 0) ∧
      ∀ i j, i ≠ j → IsUnit (t i - t j) := by
  choose t ht using fun i => Ideal.Quotient.mk_surjective (φ (r i))
  have roots : ∀ᶠ n in atTop, ∀ i, aeval (t i n) f = 0 := by
    refine eventually_all.mpr fun i => ?_
    have he : reduce A (aeval (t i) f) = reduce A 0 := by
      erw [← map_int_aeval (reduce A) (t i) f, ht, map_int_aeval φ, hroot, map_zero, map_zero]
    simpa only [pi_eval, Pi.zero_apply] using reduce_eq.mp he
  have units : ∀ᶠ n in atTop, ∀ i j, i ≠ j → IsUnit (t i n - t j n) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hij => (hij h).elim
    have hu : IsUnit (reduce A (t i - t j)) := by
      rw [map_sub, ht, ht, ← map_sub]
      exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hinj.ne h))).map φ
    exact (reduce_unit.mp hu).mono fun _ hn _ => hn
  filter_upwards [roots, units] with n hn hu
  exact ⟨fun i => t i n, hn, hu⟩

end SplitPrimes
open SplitPrimes

private theorem affine_roots (f : ℤ[X]) (hs : (f.map (Int.castRingHom ℚ)).Separable) :
    ∃ r : Fin f.natDegree → ℂ, Function.Injective r ∧
      (∀ i, aeval (r i) f = 0) ∧ ∀ i, IsIntegral ℚ (r i) := by
  obtain ⟨s, _, hcard, hroots, _⟩ := Arch.roots_spec hs
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe s |>.trans hcard)).symm
  let r := fun i => (e i).val
  have hr (i) : aeval (r i) f = 0 := (hroots _).mp (e i).property
  refine ⟨r, Subtype.val_injective.comp e.injective, hr, fun i => ?_⟩
  apply IsAlgebraic.isIntegral
  refine ⟨_, hs.ne_zero, ?_⟩
  change aeval (r i) (f.map (algebraMap ℤ ℚ)) = 0
  rw [aeval_map_algebraMap, hr]

private theorem realize_complex {A : ℕ → Type} [∀ n, CommRing (A n)]
    {K : IntermediateField ℚ ℂ} (φ : K →+* Residue A)
    {d : ℕ} (f : ℤ[X]) (r : Fin d → ℂ) (hr : ∀ i, aeval (r i) f = 0)
    (hinj : Function.Injective r) (hmem : ∀ i, r i ∈ K) :
    ∀ᶠ n in atTop, ∃ t : Fin d → A n, (∀ i, aeval (t i) f = 0) ∧
      ∀ i j, i ≠ j → IsUnit (t i - t j) := by
  let v : Fin d → K := fun i => ⟨r i, hmem i⟩
  apply realize φ f v _ (fun _ _ h => hinj (congrArg K.val h))
  intro i
  apply K.val.injective
  change K.val.toRingHom (aeval (v i) f) = K.val.toRingHom 0
  erw [← map_int_aeval, map_zero]
  exact hr i

/-- Simultaneous splitting modulo prime powers. Within each family all root
differences are units, and the leading coefficient stays invertible. -/
public theorem split_powers {d : ℕ} {α h : ℝ} {c : ℤ}
    (O : EffectiveRoth.OrderData d α h c) (f : ℤ[X])
    (hf : (f.map (Int.castRingHom ℚ)).Separable)
    (s : ℕ) (hs : 0 < s) (B : ℤ) (hB : B ≠ 0) :
    ∃ᶠ p : ℕ in atTop, p.Prime ∧ (B : ZMod p) ≠ 0 ∧
      IsUnit (f.leadingCoeff : ZMod (p^s)) ∧
      (∃ r : Fin f.natDegree → ZMod (p^s), (∀ i, aeval (r i) f = 0) ∧
        ∀ i j, i ≠ j → IsUnit (r i - r j)) ∧
      ∃ t : Fin d → ZMod (p^s), (∀ i, aeval (t i) O.F = 0) ∧
        ∀ i j, i ≠ j → IsUnit (t i - t j) := by
  obtain ⟨r, hinj, hr, hint⟩ := affine_roots f hf
  let S := Set.range O.roots ∪ Set.range r
  let K := IntermediateField.adjoin ℚ S
  have : Finite S := ((Set.finite_range O.roots).union (Set.finite_range r)).to_subtype
  have : FiniteDimensional ℚ K := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · have hi : IsIntegral ℤ (O.roots i) := ⟨O.F, O.monic, O.root i⟩
      exact hi.tower_top
    · exact hint i
  obtain ⟨p, hp, hprime, ⟨φ⟩⟩ := specialize K hs
  have h₁ := realize_complex φ f r hr hinj fun i =>
    IntermediateField.subset_adjoin ℚ S (.inr (Set.mem_range_self i))
  have h₂ := realize_complex φ O.F O.roots O.root O.distinct fun i =>
    IntermediateField.subset_adjoin ℚ S (.inl (Set.mem_range_self i))
  have hl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
    (fun he => hf.ne_zero (by simp [he]))
  have hu := unit_int hp hprime hs _ hl
  rw [← map_intCast (reduce (Rings p s)), reduce_unit] at hu
  rw [frequently_atTop]
  intro N
  obtain ⟨n, hn, hb, hunit, h₁', h₂'⟩ := ((eventually_ge_atTop N).and
    ((eventually_ge_atTop B.natAbs).and (hu.and (h₁.and h₂)))).exists
  refine ⟨p n, hn.trans (hp n).le, hprime n, ?_, hunit, h₁', h₂'⟩
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hB) (hb.trans_lt (hp n))

end
end EffectiveGranville.Descent
