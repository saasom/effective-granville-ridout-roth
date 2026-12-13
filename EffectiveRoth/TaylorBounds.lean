module

public import EffectiveRoth.Interfaces
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm

/-! Coefficient and degree bounds for ordinary Taylor rows. -/

namespace EffectiveRoth
open Polynomial hiding C X coeff monomial eval constantCoeff
open Real
open MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ A : Type} [CommRing A]

/-- Each factor with zero constant term consumes at least one unit of degree. -/
private lemma coeff_vanish (b q : MvPolynomial σ A) (hb : coeff 0 b = 0)
    (i : ℕ) (R : σ →₀ ℕ) (h : R.degree < i) :
    coeff R (b ^ i * q) = 0 := by
  classical
  induction i generalizing R with
  | zero => omega
  | succ i ih =>
    rw [pow_succ', mul_assoc, coeff_mul_apply]
    apply Finset.sum_eq_zero
    intro uv huv
    by_cases hu : uv.1 = 0
    · rw [hu, hb, zero_mul]
    have hpos : uv.1.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff _).mp hu
    rw [← Finset.mem_antidiagonal.mp huv, map_add] at h
    rw [ih uv.2 (by omega), mul_zero]

/-- Expand by the number of copies contributing positive degree, discarding
terms invisible at order `J`. This expansion works over both coefficient rings. -/
private lemma coeff_intact_sum (p q : MvPolynomial σ A) (e J : ℕ) (R : σ →₀ ℕ)
    (hR : R.degree ≤ J) :
    (p ^ e * q).coeff R =
      ∑ i ∈ Finset.range (e+1), if i ≤ J then
        (e.choose i : A) * (constantCoeff p ^ (e-i) *
          coeff R ((p - C (constantCoeff p)) ^ i * q)) else 0 := by
  let a := constantCoeff p
  let b := p - C a
  have hb : coeff 0 b = 0 := by
    change constantCoeff (p - C (constantCoeff p)) = 0
    simp
  change coeff R (p ^ e * q) = _
  conv_lhs => rw [show p = b + C a from (sub_add_cancel p (C a)).symm, add_pow,
    Finset.sum_mul, coeff_sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm _ (↑(e.choose i) : MvPolynomial σ A), mul_assoc, ← MvPolynomial.C_eq_coe_nat,
    coeff_C_mul_apply, mul_comm (b ^ i), mul_assoc, ← map_pow, coeff_C_mul_apply]
  split_ifs with hi
  · rfl
  · rw [coeff_vanish b q hb i R (lt_of_le_of_lt hR (lt_of_not_ge hi)), mul_zero, mul_zero]

private lemma norm_nonconstant (p : MvPolynomial σ ℂ) :
    ‖p - C (constantCoeff p)‖ ≤ ‖p‖ := by
  classical
  apply norm_le_of_coeff_le
  intro d
  rw [coeff_sub_apply, coeff_C_apply]
  split_ifs with hd
  · subst d
    rw [show coeff 0 p = constantCoeff p from rfl, sub_self, norm_zero]
    exact norm_nonneg _
  · rw [sub_zero]

/-- Retain the compulsory constant powers and charge only the remaining copies
to the full coefficient sum. -/
private lemma norm_coeff_intact (p q : MvPolynomial σ ℂ) (e J : ℕ) (R : σ →₀ ℕ)
    (hR : R.degree ≤ J) :
    ‖(p ^ e * q).coeff R‖ ≤
      (2 : ℝ)^e * (‖constantCoeff p‖^(e-J) * (‖p‖^(e-(e-J)) * ‖q‖)) := by
  have hsum : (2 : ℝ)^e = ∑ i ∈ Finset.range (e+1), (e.choose i : ℝ) := by
    exact_mod_cast (Nat.sum_range_choose e).symm
  rw [coeff_intact_sum p q e J R hR, hsum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hie : i ≤ e := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  split_ifs with hij
  · rw [norm_mul, Complex.norm_natCast, norm_mul, norm_pow]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [show e-i = (e-J) + (e-i-(e-J)) by omega, pow_add, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have ha : ‖constantCoeff p‖ ≤ ‖p‖ := norm_coeff_le 0 p
    have hb := (norm_coeff_le R ((p - C (constantCoeff p)) ^ i * q)).trans
      (norm_mul_le _ _)
    calc
      _ ≤ ‖p‖^(e-i-(e-J)) * (‖p‖^i * ‖q‖) := by
        apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha _) _ (norm_nonneg _)
          (by positivity)
        exact hb.trans (mul_le_mul_of_nonneg_right ((norm_pow_le _ _).trans
          (pow_le_pow_left₀ (norm_nonneg _) (norm_nonconstant p) _)) (norm_nonneg _))
      _ = _ := by rw [← mul_assoc, ← pow_add, show e-i-(e-J)+i = e-(e-J) by omega]
  · rw [norm_zero]
    positivity

private lemma norm_translate_bound (z : σ → ℂ) (θ : ℝ) (hθ : 0 ≤ θ)
    (hz : ∀ i, ‖z i‖ ≤ θ) (p : MvPolynomial σ ℂ) (D : ℕ) (hp : p.totalDegree ≤ D) :
    ‖translate z p‖ ≤ ‖p‖ * (θ+1)^D := by
  have h1 : 1 ≤ θ+1 := le_add_of_nonneg_left hθ
  unfold translate
  refine (norm_bind₁_le_pow h1 ?_ p).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hp) (norm_nonneg _))
  intro i
  refine (norm_add_le _ _).trans ?_
  rw [MvPolynomial.norm_C, MvPolynomial.norm_X]
  exact add_le_add_left (hz i) _

/-- Coefficient estimate for an ordinary Taylor row. -/
public theorem intact_taylor {σ : Type} [Fintype σ] (z : σ → ℂ) (θ : ℝ) (hθ : 0 ≤ θ)
    (hz : ∀ i, ‖z i‖ ≤ θ) (g : MvPolynomial σ ℂ) (D : ℕ) (hg : g.totalDegree ≤ D)
    (e J : ℕ) (I R : σ →₀ ℕ) (hR : R.degree ≤ J) :
    ‖(translate z (g ^ e * monomial I 1)).coeff R‖ ≤
      (2:ℝ)^e * (θ+1)^((e-(e-J))*D+I.degree) * (max 1 ‖g‖)^e * ‖eval z g‖^(e-J) := by
  rw [map_mul, map_pow]
  have hg' := norm_translate_bound z θ hθ hz g D hg
  have hI := norm_translate_bound z θ hθ hz (monomial I 1) I.degree
    (totalDegree_monomial_le _ _)
  rw [MvPolynomial.norm_monomial, norm_one, one_mul] at hI
  refine (norm_coeff_intact _ _ e J R hR).trans ?_
  rw [constantCoeff_translate]
  calc
    _ ≤ (2:ℝ)^e * (‖eval z g‖^(e-J) *
        ((‖g‖ * (θ+1)^D)^(e-(e-J)) * (θ+1)^I.degree)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hg' _) hI (norm_nonneg _)
        (by positivity)
    _ ≤ (2:ℝ)^e * (‖eval z g‖^(e-J) *
        (((max 1 ‖g‖)^e * ((θ+1)^D)^(e-(e-J))) * (θ+1)^I.degree)) := by
      rw [mul_pow]
      have hpow := (pow_le_pow_left₀ (norm_nonneg g) (le_max_right 1 ‖g‖) (e-(e-J))).trans
        (pow_le_pow_right₀ (le_max_left _ _) (Nat.sub_le e (e-J)))
      gcongr
    _ = _ := by rw [pow_add, pow_mul' (θ+1)]; ac_rfl

/-- A coefficient of order at most `J` retains at least `e - J` constant factors. -/
public theorem intact_dvd {σ : Type} [Fintype σ] (z : σ → ℤ) (g : MvPolynomial σ ℤ)
    (e J : ℕ) (I R : σ →₀ ℕ) (hR : R.degree ≤ J) :
    (eval z g)^(e-J) ∣ (translate z (g ^ e * monomial I 1)).coeff R := by
  rw [map_mul, map_pow, coeff_intact_sum _ _ e J R hR, constantCoeff_translate]
  apply Finset.dvd_sum
  intro i _
  split_ifs with hi
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (pow_dvd_pow _ (Nat.sub_le_sub_left hi e)) _) _
  · exact dvd_zero _

end EffectiveRoth
