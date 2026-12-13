module

public import EffectiveGranville.StartBounds
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Size estimates at a helper prime. Products range over at most s factors.
The exponents for denominator clearing and for the retained mass differ. -/

public section
namespace EffectiveGranville.Descent
open Real

namespace Budget
variable (b : Budget) {ℓ : ℕ}

theorem marks_card (I : Finset b.Mark) : I.card ≤ b.s := by
  refine (Finset.card_le_univ I).trans ?_
  rw [Fintype.card_fin]
  exact (Nat.sub_le _ _).trans b.he2

theorem mult_le (i : b.Mark) : multiplicity (E:=b.E) i ≤ b.s := by
  unfold multiplicity
  have := i.isLt
  have := b.he2
  omega

theorem prod_size (hl : 2 ≤ ℓ) {D : b.Mark → ℤ} (hd : ∀ i, |D i| ≤ (ℓ:ℤ)^b.s)
    {e : b.Mark → ℕ} {n : ℕ} (he : ∀ i, e i ≤ n) (I : Finset b.Mark) :
    |∏ i ∈ I, D i ^ e i| ≤ (((ℓ:ℤ)^b.s)^n)^b.s := by
  have hl' : 1 ≤ (ℓ:ℤ) := by omega
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _i ∈ I, ((ℓ:ℤ)^b.s)^n := by
      apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro i _
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hd i) _).trans
        (pow_le_pow_right₀ (one_le_pow₀ hl') (he i))
    _ ≤ _ := by
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ (one_le_pow₀ (one_le_pow₀ hl')) (b.marks_card I)

theorem clearing_size (hl : 2 ≤ ℓ) {D : b.Mark → ℤ} (hd : ∀ i, |D i| ≤ (ℓ:ℤ)^b.s)
    {x : ℤ} (hx : |x| ≤ (ℓ:ℤ)^b.s) :
    |(∏ i, D i ^ multiplicity (E:=b.E) i) * x| ≤ (ℓ:ℤ)^(b.s^4) := by
  rw [abs_mul]
  refine (mul_le_mul (b.prod_size hl hd b.mult_le _) hx (abs_nonneg _) (by positivity)).trans ?_
  scl only [hl,b.hs]

theorem part_size (hl : 2 ≤ ℓ) {p : Factors b.E b.A}
    (hd : ∀ i, |p.D i| ≤ (ℓ:ℤ)^b.s) (I : Finset b.Mark) :
    |∏ i ∈ I, p.part i| ≤ (ℓ:ℤ)^(b.s^9) := by
  have he (i : b.Mark) : retainedPower b.A b.E (multiplicity (E:=b.E) i) ≤ b.s^6*b.s :=
    (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (b.mult_le i)))
  refine (b.prod_size hl hd he I).trans ?_
  rw [← pow_mul, ← pow_mul]
  exact le_of_eq (congrArg (fun t : ℕ => (ℓ:ℤ)^t) (by ring))

theorem bez_size (hl : 2 ≤ ℓ) {p : Factors b.E b.A}
    (hd : ∀ i, |p.D i| ≤ (ℓ:ℤ)^b.s) (hw : ∀ i, |p.w i| ≤ (ℓ:ℤ)^b.s)
    (hz : |p.z| ≤ (ℓ:ℤ)^b.s) :
    |p.bez| ≤ (ℓ:ℤ)^(b.s^10) := by
  let t := (ℓ:ℤ)^b.s * (ℓ:ℤ)^(b.s^9)
  have hp : |p.z * p.mass| ≤ t := by
    rw [abs_mul]
    exact mul_le_mul hz (b.part_size hl hd _) (abs_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add hp ((Finset.abs_sum_le_sum_abs _ _).trans
    (show _ ≤ ∑ _i : b.Mark, t from ?_))).trans ?_)
  · apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul (hw i) (b.part_size hl hd _) (abs_nonneg _) (by positivity)
  · rw [Finset.sum_const, nsmul_eq_mul]
    scl unfold [t] only [hl,b.hs,b.marks_card Finset.univ]

theorem scaled_size (hl : 2 ≤ ℓ) {x y : ℤ}
    (hx : |x| ≤ (ℓ:ℤ)^(b.s^4)) (hy : |y| ≤ (ℓ:ℤ)^(b.s^5)) :
    |x*y| ≤ (ℓ:ℤ)^(b.s^6) := by
  rw [abs_mul]
  refine (mul_le_mul hx hy (abs_nonneg _) (by positivity)).trans ?_
  scl only [hl,b.hs]

theorem helper_value_size (hl : 2 ≤ ℓ) (hh : b.h ≤ log ℓ)
    {f : Polynomial ℤ} (hd : f.natDegree ≤ b.deg) (hf : height f ≤ b.h)
    {a q : ℤ} (ha : |a| ≤ (ℓ:ℤ)^(b.s^6)) (hq : |q| ≤ (ℓ:ℤ)^(b.s^6)) :
    |homEval f b.deg a q| ≤ (ℓ:ℤ)^(b.s^8) := by
  have he := (le_log_iff_exp_le (by positivity : (0:ℝ) < ℓ)).mp hh
  have h := hom_size hd hf (a:=a) (q:=q) (R:=(ℓ:ℝ)^(b.s^6))
    (by exact_mod_cast ha) (by exact_mod_cast hq)
  have hh' := h.trans (mul_le_mul_of_nonneg_right he (by positivity))
  apply le_trans (b := (ℓ:ℤ)*((ℓ:ℤ)^(b.s^6))^b.deg) (by exact_mod_cast hh')
  scl only [hl,b.hs,b.hdeg]

theorem helper_scalar_size (hl : 2 ≤ ℓ) {a q x y z : ℤ}
    (ha : |a| ≤ (ℓ:ℤ)^(b.s^6)) (hq : |q| ≤ (ℓ:ℤ)^(b.s^6))
    (hx : |x| ≤ (ℓ:ℤ)^b.s) (hy : |y| ≤ (ℓ:ℤ)^b.s) (hz : |z| ≤ (ℓ:ℤ)^(b.s^10)) :
    |(a*x + q*y)^(b.s^12) * z| ≤ (ℓ:ℤ)^(b.k^4) := by
  rw [abs_mul,abs_pow]
  have ht : |a*x + q*y| ≤ (ℓ:ℤ)^(b.s^7) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul ha hx (abs_nonneg _) (by positivity))
      (mul_le_mul hq hy (abs_nonneg _) (by positivity))).trans ?_
    scl only [hl,b.hs]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht _) hz
    (abs_nonneg _) (by positivity)).trans ?_
  scl only [hl,b.hs,b.hL,b.hLk]

theorem helper_high_size (hl : 2 ≤ ℓ) {θ m : ℤ} (ht : |θ| ≤ (ℓ:ℤ)^b.s)
    (hm : |m| ≤ (ℓ:ℤ)^(b.s^9)) :
    |θ^b.cut * m| ≤ (ℓ:ℤ)^(b.k^4) := by
  rw [abs_mul,abs_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht _) hm
    (abs_nonneg _) (by positivity)).trans ?_
  scl unfold [M] only [hl,b.cut_le,b.hsL,b.hLk,b.hk0,b.hk]

theorem helper_row_size (hl : 2 ≤ ℓ) (i : b.RowIx)
    {t c a q u w : ℤ} (ht : |t| ≤ (ℓ:ℤ)^(b.k^4)) (hc : |c| ≤ (ℓ:ℤ)^(b.k^4))
    (ha : |a| ≤ (ℓ:ℤ)^(b.s^6)) (hq : |q| ≤ (ℓ:ℤ)^(b.s^6))
    (hu : |u| ≤ (ℓ:ℤ)^b.s) (hw : |w| ≤ (ℓ:ℤ)^b.s) :
    |u * c * a^i.val * q^(b.L-i.val) + t * w| ≤ (ℓ:ℤ)^(b.k^10) := by
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, abs_pow]
  have h1 : 1 ≤ (ℓ:ℤ)^(b.s^6) := one_le_pow₀ (by omega)
  have hai := (pow_le_pow_left₀ (abs_nonneg _) ha i.val).trans
    (pow_le_pow_right₀ h1 (show i.val ≤ b.L by have := i.isLt; omega))
  have hqi := (pow_le_pow_left₀ (abs_nonneg _) hq (b.L-i.val)).trans
    (pow_le_pow_right₀ h1 (Nat.sub_le _ _))
  refine (add_le_add (mul_le_mul (mul_le_mul (mul_le_mul hu hc (abs_nonneg _)
    (by positivity)) hai (by positivity) (by positivity)) hqi (by positivity)
    (by positivity)) (mul_le_mul ht hw (abs_nonneg _) (by positivity))).trans ?_
  scl only [hl,b.hsL,b.hLk,b.hk0]

end Budget
end EffectiveGranville.Descent
