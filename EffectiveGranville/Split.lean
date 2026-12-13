module

public import EffectiveGranville.Directions
import EffectiveGranville.SplitPrimes
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Splitting the binary form over truncated Witt vectors. Pairwise unit
differences allow exact polynomial division even in this nonreduced ring. -/

noncomputable section
namespace EffectiveGranville.Descent
open Polynomial Filter OAI.NumberTheory.ABC.Witt

section Factor
variable {R : Type} [CommRing R] [Nontrivial R]

private theorem scale_prod {n : ℕ} (r : Fin n → R) (q : R) (s : Finset (Fin n)) :
    (∏ i ∈ s, (X - C (r i))).scaleRoots q = ∏ i ∈ s, (X - C (r i * q)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hm : (∏ j ∈ s, (X - C (r j))).Monic :=
      monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_scaleRoots', ih, X_sub_C_scaleRoots]
    rw [(monic_X_sub_C _).leadingCoeff, hm.leadingCoeff, one_mul]
    exact one_ne_zero

/-- Homogenization via scaling the roots, with no division by the second coordinate. -/
private theorem factor_affine (f : ℤ[X]) (hl : (f.leadingCoeff : R) ≠ 0)
    (r : Fin f.natDegree → R) (hr : ∀ i, aeval (r i) f = 0)
    (hu : ∀ i j, i ≠ j → IsUnit (r i - r j)) (a q : ℤ) :
    (homEval f f.natDegree a q : R) =
      (f.leadingCoeff : R) * ∏ i, ((a : R) - r i * q) := by
  let g := f.map (algebraMap ℤ R)
  let P := ∏ i, (X - C (r i))
  have hm : P.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hd : P.natDegree = f.natDegree := by
    unfold P
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  have hv : P ∣ g := by
    apply Fintype.prod_dvd_of_coprime
    · exact fun i j h => isCoprime_X_sub_C_of_isUnit_sub (hu i j h)
    · intro i
      rw [dvd_iff_isRoot, IsRoot.def, eval_map_algebraMap, hr]
  have he : g = C (f.leadingCoeff : R) * P := by
    have he' := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le hm hv
      (hd.symm ▸ natDegree_map_le)
    rw [he', show g.leadingCoeff = (f.leadingCoeff : R) from
      leadingCoeff_map_of_leadingCoeff_ne_zero _ hl]
  have hscale : (homEval f f.natDegree a q : R) = eval (a : R) (g.scaleRoots (q : R)) := by
    change _ = eval (algebraMap ℤ R a) ((f.map (algebraMap ℤ R)).scaleRoots (algebraMap ℤ R q))
    rw [← map_scaleRoots f q _ hl, eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval]
    apply congrArg (algebraMap ℤ R)
    rw [homEval, scaleRoots, eval_finsetSum]
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_monomial, mul_right_comm]
  rw [hscale, he, mul_scaleRoots', scaleRoots_C, scale_prod, eval_mul, eval_C, eval_prod]
  · simp only [eval_sub, eval_X, eval_C]
  · rw [leadingCoeff_C, hm.leadingCoeff, mul_one]
    exact hl

private theorem homEval_succ (f : ℤ[X]) (a q : ℤ) :
    homEval f (f.natDegree + 1) a q = q * homEval f f.natDegree a q := by
  rw [homEval, homEval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h := le_natDegree_of_mem_supp i hi
  rw [show f.natDegree + 1 - i = f.natDegree - i + 1 by omega, pow_succ]
  ring

/-- The point at infinity contributes the factor Y exactly when the degree gap is one. -/
private theorem factor_form (f : ℤ[X]) (d : ℕ)
    (hdeg : f.natDegree ≤ d) (hgap : d ≤ f.natDegree + 1)
    (hl : (f.leadingCoeff : R) ≠ 0) (r : Fin f.natDegree → R)
    (hr : ∀ i, aeval (r i) f = 0) (hu : ∀ i j, i ≠ j → IsUnit (r i - r j)) :
    ∃ U V : Fin d → R,
      (∀ i j, i ≠ j → IsUnit (U i * V j - U j * V i)) ∧
      ∀ a q : ℤ, (homEval f d a q : R) =
        (f.leadingCoeff : R) * ∏ i, (U i * a + V i * q) := by
  have ha := factor_affine f hl r hr hu
  rcases (show d = f.natDegree ∨ d = f.natDegree + 1 by omega) with rfl | rfl
  · refine ⟨fun _ => 1, fun i => -r i, ?_, ?_⟩
    · intro i j hij
      simpa only [one_mul, neg_sub_neg] using hu i j hij
    · intro a q
      simpa only [one_mul, neg_mul, sub_eq_add_neg] using ha a q
  · refine ⟨Fin.cons 0 (fun _ => 1), Fin.cons 1 (fun i => -r i), ?_, ?_⟩
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (hij rfl).elim
      · simp
      · simp
      · rename_i i j
        simpa only [Fin.cons_succ, one_mul, neg_sub_neg] using
          hu i j (fun h => hij (congrArg Fin.succ h))
    · intro a q
      rw [homEval_succ, Int.cast_mul, ha, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add, one_mul, neg_mul, sub_eq_add_neg]
      rw [mul_left_comm]

end Factor

variable {p s : ℕ} [Fact p.Prime] [NeZero s]

/-- Put the leading coefficient into the first linear form. Any second
direction completes a given one to an invertible change of variables. -/
private theorem directions_of_factors (f : ℤ[X]) (d : ℕ) (hd : 3 ≤ d)
    (hl : IsUnit (f.leadingCoeff : W p s (ZMod p)))
    (U V : Fin d → W p s (ZMod p))
    (hu : ∀ i j, i ≠ j → IsUnit (U i * V j - U j * V i))
    (he : ∀ a q : ℤ, (homEval f d a q : W p s (ZMod p)) =
      (f.leadingCoeff : W p s (ZMod p)) * ∏ i, (U i * a + V i * q)) :
    Nonempty (Directions f d p s) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let w : Fin d → W p s (ZMod p) := fun i => if i₀ = i then f.leadingCoeff else 1
  have hw (i) : IsUnit (w i) := by
    unfold w
    split
    · exact hl
    · exact isUnit_one
  have hprod : ∏ i, w i = (f.leadingCoeff : W p s (ZMod p)) := by
    simp [w]
  let u := fun i => w i * U i
  let v := fun i => w i * V i
  have hdet (i j) (h : i ≠ j) : IsUnit (u i * v j - u j * v i) := by
    rw [show u i * v j - u j * v i = w i * w j * (U i * V j - U j * V i) by
      unfold u v; ring]
    exact ((hw i).mul (hw j)).mul (hu i j h)
  have : Nontrivial (Fin d) := ⟨i₀, ⟨1, by omega⟩, by simp [i₀]⟩
  choose k hk using fun i : Fin d => exists_ne i
  refine ⟨⟨u, v, fun i => u (k i), fun i => v (k i),
    fun i => !![u i, v i; u (k i), v (k i)]⁻¹, ?_, ?_, ?_⟩⟩
  · intro i
    apply Matrix.nonsing_inv_mul
    rw [Matrix.det_fin_two_of, mul_comm (v i)]
    exact hdet i (k i) (hk i).symm
  · intro i j hij
    have h := (hdet i j hij).map W.base
    rw [← map_mul, ← map_mul, ← map_sub]
    exact h.ne_zero
  · intro a q
    rw [he, ← hprod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    unfold u v
    ring

/-- The order and the binary form split simultaneously for arbitrarily large primes. -/
public theorem split_at (f : Polynomial ℤ) (d : ℕ) (hd : 3 ≤ d)
    (hdeg : f.natDegree ≤ d) (hgap : d ≤ f.natDegree + 1)
    (hs : (f.map (Int.castRingHom ℚ)).Separable) {b : Budget}
    (t : Target b) [NeZero b.s] : SplitAt f d t := by
  intro B hB
  refine (split_powers t.O f hs b.s (NeZero.pos _) B hB).mono ?_
  rintro p ⟨hp, hb, hl, ⟨r, hr, hu⟩, x, hx, hv⟩
  let : Fact p.Prime := ⟨hp⟩
  let π : ZMod (p^b.s) →+* W p b.s (ZMod p) :=
    ((TruncatedWittVector.zmodEquivTrunc p b.s).trans W.mathRingEquiv.symm).toRingHom
  have hroot (g : ℤ[X]) (z : ZMod (p^b.s)) (hz : aeval z g = 0) : aeval (π z) g = 0 := by
    change aeval (π.toIntAlgHom z) g = 0
    rw [aeval_algHom_apply, hz, map_zero]
  refine ⟨inferInstance, hb, ?_, fun j => π (x j), ?_, fun j => hroot _ _ (hx j)⟩
  · have : Nontrivial (W p b.s (ZMod p)) := W.base.domain_nontrivial
    have hl' := hl.map π
    rw [map_intCast] at hl'
    have hu' (i j) (h : i ≠ j) : IsUnit (π (r i) - π (r j)) := by
      rw [← map_sub]
      exact (hu i j h).map π
    obtain ⟨U, V, hdet, he⟩ := factor_form f d hdeg hgap hl'.ne_zero
      (fun i => π (r i)) (fun i => hroot _ _ (hr i)) hu'
    exact directions_of_factors f d hd hl' U V hdet he
  · intro i j hij
    by_contra hne
    have h := (hv i j hne).map (W.base.comp π)
    rw [map_sub] at h
    exact h.ne_zero (sub_eq_zero.mpr hij)

end EffectiveGranville.Descent
