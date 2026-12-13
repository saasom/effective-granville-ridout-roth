module

public import EffectiveGranville.Statement
import Mathlib.Data.Nat.Factorization.Basic

/-! The coordinate factors at the finite places in Ridout's inequality. -/

namespace EffectiveGranville.Ridout
open Finset Real

public theorem rad_pos (n : ℕ) : 0 < rad n :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

public theorem rad_mul_le (u v : ℕ) (hv : v ≠ 0) : rad (u * v) ≤ rad u * v := by
  calc
    _ ≤ rad (u.gcd v) * rad (u * v) := Nat.le_mul_of_pos_left _ (rad_pos _)
    _ = rad u * rad v := Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul u v id
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_ne_zero hv)
      (Nat.prod_primeFactors_dvd v))

variable {S : Finset ℕ} {a q : ℤ}

public theorem logSum_nonneg (hS : ∀ p ∈ S, p.Prime) : 0 ≤ logSum S :=
  sum_nonneg fun p hp => log_nonneg (by exact_mod_cast (hS p hp).one_le)

private theorem outside_product (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) *
      (∏ p ∈ S, p ^ n.factorization p) = n := by
  calc
    _ = ∏ p ∈ n.primeFactors ∪ S, p ^ n.factorization p := by
      rw [← prod_sdiff (f := fun p => p ^ n.factorization p)
        (subset_union_right (s₁ := n.primeFactors) (s₂ := S))]
      have hs : (n.primeFactors ∪ S) \ S = n.primeFactors \ S := by
        ext p
        simp only [mem_sdiff, mem_union]
        tauto
      rw [hs]
    _ = _ := by
      refine Eq.trans (prod_subset subset_union_left ?_).symm
        (Nat.prod_primeFactors_pow_factorization hn).symm
      intro p _ hp
      rw [n.factorization.notMem_support_iff.mp hp, pow_zero]

private theorem outside_eq (hS : ∀ p ∈ S, p.Prime) (ha : a ≠ 0) (hq : q ≠ 0) :
    |(a : ℝ)| * |(q : ℝ)| *
        (∏ p ∈ S, ((padicNorm p (a : ℚ) * padicNorm p (q : ℚ) : ℚ) : ℝ)) =
      ((∏ p ∈ (a*q).natAbs.primeFactors \ S, p ^ (a*q).natAbs.factorization p : ℕ) : ℝ) := by
  have hn := Int.natAbs_ne_zero.mpr (mul_ne_zero ha hq)
  have hp : 0 < ∏ p ∈ S, (p : ℝ) ^ (a*q).natAbs.factorization p :=
    prod_pos fun p h => pow_pos (Nat.cast_pos.mpr (hS p h).pos) _
  apply mul_right_cancel₀ hp.ne'
  rw [mul_assoc, ← prod_mul_distrib]
  have hprod : (∏ p ∈ S, ((padicNorm p (a : ℚ) * padicNorm p (q : ℚ) : ℚ) : ℝ) *
      (p : ℝ) ^ (a*q).natAbs.factorization p) = 1 := by
    apply prod_eq_one
    intro p h
    have : Fact p.Prime := ⟨hS p h⟩
    have hne : ((a*q : ℤ) : ℚ) ≠ 0 := by exact_mod_cast mul_ne_zero ha hq
    rw [← padicNorm.mul, ← Int.cast_mul, padicNorm.eq_zpow_of_nonzero hne,
        padicValRat.of_int, padicValInt, Nat.factorization_def _ (hS p h),
        zpow_neg, zpow_natCast, Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast]
    exact inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (hS p h).ne_zero))
  rw [hprod, mul_one]
  have h := congrArg (Nat.cast : ℕ → ℝ) (outside_product S hn)
  rw [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, abs_mul] at h
  simpa only [Nat.cast_prod, Nat.cast_pow] using h.symm

private theorem rad_outside_le (hS : ∀ p ∈ S, p.Prime) (n : ℕ) :
    rad n ≤ (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) * ∏ p ∈ S, p := by
  have h : n.primeFactors ⊆ (n.primeFactors \ S) ∪ S := by
    intro p hp
    by_cases h : p ∈ S <;> simp [h, hp]
  calc
    _ ≤ ∏ p ∈ (n.primeFactors \ S) ∪ S, p := by
      refine prod_le_prod_of_subset_of_one_le (f := id) h ?_
      intro p hp _
      rcases mem_union.mp hp with hp | hp
      · exact (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).one_le
      · exact (hS p hp).one_le
    _ ≤ _ := by
      rw [prod_union sdiff_disjoint]
      apply Nat.mul_le_mul_right
      apply prod_le_prod
      exact fun _ hp => Nat.le_self_pow
        (n.factorization.mem_support_iff.mp (mem_sdiff.mp hp).1) _

/-- The absolute value times the selected local norms is the integer
part supported outside S. Restoring the radical costs at most one copy
of each prime of S. -/
public theorem coordinate_bounds (hS : ∀ p ∈ S, p.Prime) (ha : a ≠ 0) (hq : 0 < q) :
    let P := ∏ p ∈ S, ((padicNorm p (a : ℚ) * padicNorm p (q : ℚ) : ℚ) : ℝ)
    1 ≤ |(a : ℝ)| * q * P ∧
      (rad (a*q).natAbs : ℝ) ≤ |(a : ℝ)| * q * P * exp (logSum S) := by
  have he := outside_eq hS ha hq.ne'
  rw [abs_of_pos (by exact_mod_cast hq : (0 : ℝ) < q)] at he
  dsimp only
  rw [he]
  constructor
  · exact_mod_cast (show 0 < ∏ p ∈ (a*q).natAbs.primeFactors \ S,
      p ^ (a*q).natAbs.factorization p from prod_pos fun _ hp =>
        pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).pos _)
  · have hs : exp (logSum S) = ((∏ p ∈ S, p : ℕ) : ℝ) := by
      rw [logSum, exp_sum, Nat.cast_prod]
      exact prod_congr rfl fun p hp => exp_log (Nat.cast_pos.mpr (hS p hp).pos)
    rw [hs]
    exact_mod_cast rad_outside_le hS (a*q).natAbs

end EffectiveGranville.Ridout
