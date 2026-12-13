module

public import EffectiveGranville.RidoutFinite
import EffectiveRoth.Liouville

/-! Homogenization and insertion of the two coordinate factors. -/

namespace EffectiveGranville.Ridout
open Polynomial Finset Real

variable {f : Polynomial ℤ} {a q : ℤ}

private theorem hom_cast (f : Polynomial ℤ) (a : ℤ) (hq : 0 < q) {d : ℕ}
    (hd : f.natDegree ≤ d) :
    (homEval f d a q : ℝ) = (q : ℝ)^d * aeval ((a : ℝ)/q) f := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [homEval, aeval_def, eval₂_eq_sum, Polynomial.sum_def, mul_sum]
  push_cast
  refine sum_congr rfl fun i hi => ?_
  have hp : (q : ℝ)^d = (q : ℝ)^(d-i) * (q : ℝ)^i := by
    rw [← pow_add, Nat.sub_add_cancel ((le_natDegree_of_mem_supp _ hi).trans hd)]
  rw [div_pow, hp]
  change _ = _ * ((f.coeff i : ℝ) * _)
  field_simp

public theorem hom_abs (f : Polynomial ℤ) (a : ℤ) (hq : 0 < q) :
    ((homEval f f.natDegree a q).natAbs : ℝ) =
      (q : ℝ)^f.natDegree * |aeval ((a : ℝ)/q) f| := by
  rw [Nat.cast_natAbs, Int.cast_abs, hom_cast f a hq le_rfl, abs_mul,
    abs_of_pos (pow_pos (by exact_mod_cast hq : 0 < (q : ℝ)) _)]

public theorem hom_ne (hd : 2 ≤ f.natDegree)
    (hi : Irreducible (f.map (Int.castRingHom ℚ))) (a : ℤ) (hq : 0 < q) :
    homEval f f.natDegree a q ≠ 0 := by
  have h := EffectiveRoth.eval_integral_lower hd hi a q hq
  rw [← hom_abs f a hq] at h
  exact fun he => by norm_num [he] at h

public theorem hom_with_axes (hf : f ≠ 0) (a : ℤ) (hq : 0 < q) :
    homEval (f * X) (f.natDegree + 2) a q = (a*q) * homEval f f.natDegree a q := by
  apply Int.cast_injective (α := ℝ)
  rw [hom_cast (f * X) a hq (by rw [natDegree_mul_X hf]; omega), Int.cast_mul,
    Int.cast_mul, hom_cast f a hq le_rfl, _root_.map_mul, aeval_X, pow_add]
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  field_simp

public theorem height_with_axes (f : Polynomial ℤ) : height (f * X) = height f := by
  let e : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  have hs : (f * X).support = f.support.map e := by
    ext i
    cases i <;> simp [e, mem_support_iff]
  rw [height, height, coeffNorm, coeffNorm, hs, sum_map]
  simp [e]

public theorem separable_with_axes (hd : 2 ≤ f.natDegree)
    (hi : Irreducible (f.map (Int.castRingHom ℚ))) :
    ((f * X).map (Int.castRingHom ℚ)).Separable := by
  rw [Polynomial.map_mul, map_X]
  refine hi.separable.mul separable_X ((hi.isCoprime_or_dvd X).resolve_right ?_)
  intro h
  have he := natDegree_le_of_dvd h X_ne_zero
  rw [natDegree_map_eq_of_injective
    (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective), natDegree_X] at he
  omega

end EffectiveGranville.Ridout
