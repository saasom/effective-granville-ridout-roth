module

public import EffectiveGranville.ArchDistance
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.Linarith

/-! The minimal polynomial of the scaled root supplies the power order.
Its nonzero homogeneous value bounds the loss from truncating contact at the rank. -/

noncomputable section
namespace EffectiveGranville.Arch
open Polynomial Real Finset

variable {f g : Polynomial ℤ} {d : ℕ} {x α : ℝ} {a q : ℤ}

private theorem scaled_eval {K : Type} [Field K] [CharZero K] (hdeg : 1 ≤ f.natDegree) (z : K) :
    aeval ((f.leadingCoeff : K) * z) f.integralNormalization =
      (f.leadingCoeff : K)^(f.natDegree-1) * aeval z f :=
  integralNormalization_eval₂_leadingCoeff_mul hdeg (algebraMap ℤ K) z

private theorem scaled_root {K : Type} [Field K] [CharZero K]
    (hdeg : 1 ≤ f.natDegree) (hf : f ≠ 0) (hdvd : g ∣ f.integralNormalization)
    {z : K} (hz : aeval z g = 0) : aeval (z / (f.leadingCoeff : K)) f = 0 := by
  have hc : (f.leadingCoeff : K) ≠ 0 := Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf)
  have hn : aeval z f.integralNormalization = 0 := by
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, map_mul, hz, zero_mul]
  have he := scaled_eval hdeg (z / (f.leadingCoeff : K))
  rw [mul_div_cancel₀ _ hc, hn] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hc)

private theorem scaled_bound (hdeg : 1 ≤ f.natDegree) (hf : f ≠ 0)
    (hdvd : g ∣ f.integralNormalization) {z : ℂ} (hz : aeval z g = 0) :
    ‖z‖ ≤ exp (3 * height f) := by
  have hu := root_upper hf (scaled_root hdeg hf hdvd hz)
  rw [norm_div, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs] at hu
  have hp : 0 < |(f.leadingCoeff : ℝ)| := zero_lt_one.trans_le (EffectiveRoth.leading_one hf)
  refine ((div_le_iff₀ hp).mp hu).trans ?_
  rw [show 3 * height f = 2 * height f + height f by ring, exp_add]
  exact mul_le_mul_of_nonneg_left (leading_upper hf) (exp_pos _).le

private theorem make_order {K : ℝ} {c : ℤ} (hg : g.Monic)
    (hi : Irreducible (g.map (Int.castRingHom ℚ))) (hd : 1 ≤ g.natDegree)
    (hα : aeval ((c : ℝ)*α) g = 0) (hb : ∀ z : ℂ, aeval z g = 0 → ‖z‖ ≤ exp (3*K)) :
    Nonempty (EffectiveRoth.OrderData g.natDegree α K c) := by
  classical
  obtain ⟨s, _, hc, hr, _⟩ := roots_spec hi.separable
  have hx : (c : ℂ) * (α : ℂ) ∈ s := by
    rw [hr, ← Complex.ofReal_intCast, ← Complex.ofReal_mul]
    change aeval (algebraMap ℝ ℂ ((c : ℝ)*α)) g = 0
    rw [aeval_algebraMap_apply, hα, map_zero]
  let zero : Fin g.natDegree := ⟨0, hd⟩
  let e := (Finset.equivFinOfCardEq hc).symm
  let φ := e.trans (Equiv.swap (e zero) (⟨_,hx⟩ : s))
  refine ⟨g, hg, rfl, hi, fun j => (φ j : ℂ), ?_, ?_, ?_, ?_⟩
  · exact fun _ _ he => φ.injective (Subtype.ext he)
  · exact fun j => (hr _).mp (φ j).property
  · intro j hj
    rw [show j = zero from Fin.ext hj]
    simp [φ]
  · exact fun j => hb _ ((hr _).mp (φ j).property)

public theorem trivial_order (K : ℝ) :
    Nonempty (EffectiveRoth.OrderData 1 0 K 1) := by
  refine ⟨X, monic_X, natDegree_X, by rw [map_X]; exact irreducible_X,
    fun _ => 0, fun _ _ _ => Subsingleton.elim _ _, ?_, ?_, ?_⟩
  · intro j
    exact aeval_X _
  · simp
  · intro j
    rw [norm_zero]
    exact (exp_pos _).le

private theorem integral_lower (hdeg : 1 ≤ f.natDegree) (hf : f ≠ 0)
    (hdvd : g ∣ f.integralNormalization)
    (hq : 0 < q) (hx : aeval ((a : ℝ)/q) f ≠ 0) :
    1 ≤ (q : ℝ)^g.natDegree * |aeval ((f.leadingCoeff : ℝ) * ((a : ℝ)/q)) g| := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hc : (f.leadingCoeff : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf)
  have hn : aeval ((f.leadingCoeff : ℝ) * ((a : ℝ)/q)) g ≠ 0 := by
    intro he
    have h := scaled_root hdeg hf hdvd he
    rw [mul_div_cancel_left₀ _ hc] at h
    exact hx h
  have he := hom_eq (f := g) le_rfl (f.leadingCoeff * a) q hq
  rw [Int.cast_mul, mul_div_assoc] at he
  have hv : homEval g g.natDegree (f.leadingCoeff * a) q ≠ 0 := by
    intro h
    exact mul_ne_zero (pow_ne_zero _ hq'.ne') hn (he.symm.trans (by rw [h, Int.cast_zero]))
  have hb : 1 ≤ |(homEval g g.natDegree (f.leadingCoeff * a) q : ℝ)| := by
    exact_mod_cast Int.one_le_abs hv
  rwa [he, abs_mul, abs_of_pos (pow_pos hq' _)] at hb

private theorem scaled_upper (hdeg : 1 ≤ f.natDegree) (hf : f ≠ 0)
    (hdvd : g ∣ f.integralNormalization) (hg : g.Monic)
    (hi : Irreducible (g.map (Int.castRingHom ℚ))) (hd : g.natDegree ≤ d)
    (hα : aeval ((f.leadingCoeff : ℝ)*α) g = 0) (hx : |x| ≤ 1) :
    |aeval ((f.leadingCoeff : ℝ)*x) g| ≤
      |x - α| * exp (height f + d*(4 * height f)) := by
  obtain ⟨s, _, hc, hr, hprod⟩ := roots_spec hi.separable
  let c := (f.leadingCoeff : ℝ)
  have hh : 1 ≤ height f := EffectiveRoth.height_one hf
  have hh' : 0 ≤ height f := zero_le_one.trans hh
  have hz : ((c*α : ℝ) : ℂ) ∈ s := by
    rw [hr]
    change aeval (algebraMap ℝ ℂ (c*α)) g = 0
    rw [aeval_algebraMap_apply, hα, map_zero]
  have he : ‖((c*x : ℝ) : ℂ) - ((c*α : ℝ) : ℂ)‖ = |c| * |x-α| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul]
  have hb (z : ℂ) (hz' : z ∈ s) :
      ‖((c*x : ℝ) : ℂ) - z‖ ≤ exp (4 * height f) := by
    have hcx : ‖((c*x : ℝ) : ℂ)‖ ≤ exp (3 * height f) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans ((leading_upper hf).trans
        (exp_le_exp.mpr (by linarith)))
    have hy := scaled_bound hdeg hf hdvd ((hr _).mp hz')
    rw [show 4 * height f = 3 * height f + height f by ring]
    exact (norm_sub_le_of_le hcx hy).trans (twice_le _ _ hh)
  have hm := prod_marked (hc.le.trans hd) (by positivity : 0 ≤ 4*height f)
    (fun _ _ => norm_nonneg _) hb hz
  rw [he] at hm
  rw [hprod, hg.leadingCoeff, Int.cast_one, abs_one, one_mul]
  refine hm.trans ?_
  rw [exp_add, mul_comm |c|, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (leading_upper hf) (exp_pos _).le) (abs_nonneg _)

public theorem contact_order (hpos : 1 ≤ f.natDegree) (hdeg : f.natDegree ≤ d)
    (hf : f ≠ 0) {K : ℝ} (hK : height f ≤ K) (hα : aeval α f = 0)
    (hq : 0 < q) (hx : aeval ((a : ℝ)/q) f ≠ 0) (habs : |(a : ℝ)/q| ≤ 1)
    (hδ : 0 < |(a : ℝ)/q - α|) :
    ∃ r : ℕ, Nonempty (EffectiveRoth.OrderData r α K f.leadingCoeff) ∧
      1 ≤ r ∧ r ≤ d ∧
      -log |(a : ℝ)/q - α| ≤ r*log q + (height f + d*(4*height f)) := by
  let c := (f.leadingCoeff : ℝ)
  let g := minpoly ℤ (c*α)
  have he : aeval (c*α) f.integralNormalization = 0 := by
    rw [scaled_eval hpos, hα, mul_zero]
  have hint : IsIntegral ℤ (c*α) :=
    ⟨f.integralNormalization, monic_integralNormalization hf, he⟩
  have hm : g.Monic := minpoly.monic hint
  have hi : Irreducible (g.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
      (minpoly.irreducible hint)
  have hdvd : g ∣ f.integralNormalization := minpoly.isIntegrallyClosed_dvd hint he
  have hg : aeval (c*α) g = 0 := minpoly.aeval ℤ (c*α)
  have hd : g.natDegree ≤ d := (natDegree_le_of_dvd hdvd
    (monic_integralNormalization hf).ne_zero).trans (natDegree_integralNormalization.le.trans hdeg)
  have hr : 1 ≤ g.natDegree := minpoly.natDegree_pos hint
  refine ⟨g.natDegree, make_order hm hi hr hg ?_, hr, hd, ?_⟩
  · exact fun _ hz => (scaled_bound hpos hf hdvd hz).trans
      (exp_le_exp.mpr (by linarith))
  · have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    have hl := integral_lower hpos hf hdvd hq hx
    have hu := scaled_upper hpos hf hdvd hm hi hd hg habs
    have hb := log_nonneg (hl.trans (mul_le_mul_of_nonneg_left hu (pow_pos hq' _).le))
    rw [log_mul (pow_pos hq' _).ne' (mul_pos hδ (exp_pos _)).ne', log_pow,
      log_mul hδ.ne' (exp_pos _).ne', log_exp] at hb
    linarith

end EffectiveGranville.Arch
