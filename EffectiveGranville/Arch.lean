module

public import EffectiveGranville.ArchOrder
import Mathlib.Tactic.Linarith

/-! Real contact for a squarefree binary form in the chart with positive denominator.
The selected root is scaled by the leading coefficient of the full affine polynomial. -/

noncomputable section
namespace EffectiveGranville
open Polynomial Real Arch

private theorem arch_cost {d : ℕ} (hd : 3 ≤ d) {h : ℝ} (hh : 0 ≤ h) :
    d * (sepCost d h + h) + (h + d*(4*h)) ≤ (d:ℝ)^10 * h := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ d := by linarith
  have h3 : (15:ℝ) ≤ (d:ℝ)^7 := by
    exact (by norm_num : (15:ℝ) ≤ 3^7).trans (pow_le_pow_left₀ (by norm_num) hd' _)
  have h10 : 15 * (d:ℝ)^3 ≤ (d:ℝ)^10 := by
    rw [show 10 = 7 + 3 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  unfold sepCost
  calc
    _ = (1 + 6*d + 5*(d:ℝ)^2 + 3*(d:ℝ)^3) * h := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hh
      linarith [one_le_pow₀ hd1 (n := 3), pow_le_pow_right₀ hd1 (show 1 ≤ 3 by decide),
        pow_le_pow_right₀ hd1 (show 2 ≤ 3 by decide)]

private theorem arch_truncate {H δ C : ℝ} {r : ℕ} (hH : 0 < H) (hδ : 0 ≤ δ)
    (hC : 0 ≤ C) (hb : δ ≤ r * H + C) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ r ∧ u*H ≤ δ ∧ δ ≤ u*H + C := by
  refine ⟨min (δ/H) r, le_min (div_nonneg hδ hH.le) (Nat.cast_nonneg _),
    min_le_right _ _, (le_div_iff₀ hH).mp (min_le_left _ _), ?_⟩
  rcases le_total (δ/H) (r:ℝ) with h|h
  · rw [min_eq_left h, div_mul_cancel₀ _ hH.ne']
    exact le_add_of_nonneg_right hC
  · rwa [min_eq_right h]

private theorem arch_linear {a q c : ℤ} {α u K : ℝ} (hq : 0 < (q : ℝ))
    (hc : |(c : ℝ)| ≤ exp K) (hδ : 0 < |(a : ℝ)/q - α|)
    (hu : u*log q ≤ -log |(a : ℝ)/q - α|) :
    |(c:ℝ) * a - c * α * q| ≤ exp ((1-u)*log q + K) := by
  have he : |(a : ℝ)/q - α| ≤ exp (-(u*log q)) :=
    (log_le_iff_le_exp hδ).mp (by linarith)
  rw [show (c:ℝ)*a - c*α*q = ((a:ℝ)/q - α)*q*c by field_simp, abs_mul, abs_mul,
    abs_of_pos hq]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right he hq.le) hc (abs_nonneg _)
    (mul_nonneg (exp_pos _).le hq.le)).trans ?_
  rw [show (1-u)*log q = -(u*log q) + log q by ring, exp_add, exp_add, exp_log hq]

/-- The real contact estimate, including the power order and the contact exponent
truncated at its rank. When no root is close, the order is defined by X. -/
public theorem arch_contact (f : Polynomial ℤ) (d : ℕ)
    (hs : (f.map (Int.castRingHom ℚ)).Separable)
    (hdeg : f.natDegree ≤ d) (hdeg' : d ≤ f.natDegree+1) (hd : 3 ≤ d)
    (a q : ℤ) (ha : |a| ≤ q) (hq : 0 < q) (hv : homEval f d a q ≠ 0)
    (hH : 0 < Real.log q) :
    ∃ (r : ℕ) (α : ℝ) (c : ℤ) (u : ℝ),
      Nonempty (EffectiveRoth.OrderData r α ((d:ℝ)^10 * height f) c) ∧
      1 ≤ r ∧ r ≤ d ∧ c ≠ 0 ∧ |(c:ℝ)| ≤ Real.exp ((d:ℝ)^10 * height f) ∧
      0 ≤ u ∧ u ≤ (r:ℝ) ∧
      |(c:ℝ) * a - c * α * q| ≤ Real.exp ((1-u)*Real.log q + (d:ℝ)^10 * height f) ∧
      (d:ℝ)*Real.log q - Real.log |(homEval f d a q:ℝ)| ≤
        u*Real.log q + (d:ℝ)^10 * height f := by
  let K := (d:ℝ)^10 * height f
  have hpos : 1 ≤ f.natDegree := by omega
  have hf : f ≠ 0 := by intro e; simp [e] at hpos
  have hh : 0 ≤ height f := zero_le_one.trans (EffectiveRoth.height_one hf)
  have hK : height f ≤ K := le_mul_of_one_le_left hh
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ d by omega)))
  have hK' : 0 ≤ K := hh.trans hK
  have hcost := arch_cost hd hh
  have hC : 0 ≤ height f + d*(4*height f) := by positivity
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have ha' : |(a : ℝ)| ≤ q := by exact_mod_cast ha
  have habs : |(a : ℝ)/q| ≤ 1 := by
    rw [abs_div, abs_of_pos hq']
    exact div_le_one_of_le₀ ha' hq'.le
  have he := hom_eq hdeg a q hq
  have hx : aeval ((a : ℝ)/q) f ≠ 0 := by
    intro h
    rw [h, mul_zero] at he
    exact hv (Int.cast_eq_zero.mp he)
  have hl : (d:ℝ)*log q - log |(homEval f d a q:ℝ)| = -log |aeval ((a : ℝ)/q) f| := by
    rw [he, abs_mul, abs_of_pos (pow_pos hq' _),
      log_mul (pow_pos hq' _).ne' (abs_pos.mpr hx).ne', log_pow]
    ring
  rcases contact_distance hf hs hdeg hx with hfar | ⟨α, hα, hδ, hnear, hcontact⟩
  · have hb := one_le_exp_iff.mpr hK'
    refine ⟨1, 0, 1, 0, trivial_order K, le_rfl, by omega, one_ne_zero, ?_,
      le_rfl, Nat.cast_nonneg _, ?_, ?_⟩
    · simpa only [Int.cast_one, abs_one] using hb
    · rw [Int.cast_one, one_mul, mul_zero, zero_mul, sub_zero, sub_zero, one_mul,
        exp_add, exp_log hq']
      exact ha'.trans (le_mul_of_one_le_right hq'.le hb)
    · rw [hl, zero_mul, zero_add]
      exact hfar.trans ((le_add_of_nonneg_right hC).trans hcost)
  · obtain ⟨r, horder, hr, hrd, hbound⟩ := contact_order hpos hdeg hf hK hα hq hx habs hδ
    obtain ⟨u, hu, hur, hlin, htrunc⟩ :=
      arch_truncate hH (neg_nonneg.mpr (log_nonpos hδ.le hnear)) hC hbound
    have hc := (leading_upper hf).trans (exp_le_exp.mpr hK)
    refine ⟨r, α, f.leadingCoeff, u, horder, hr, hrd, leadingCoeff_ne_zero.mpr hf,
      hc, hu, hur, arch_linear hq' hc hδ hlin, ?_⟩
    rw [hl]
    linarith only [hcost, htrunc, hcontact]

end EffectiveGranville
