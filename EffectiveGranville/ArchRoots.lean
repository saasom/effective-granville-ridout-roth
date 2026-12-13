module

public import EffectiveGranville.Statement
public import EffectiveRoth.Normalization
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith

/-! Archimedean separation via the integer resultant of a polynomial and its derivative. -/

noncomputable section
namespace EffectiveGranville.Arch
open Polynomial Real Finset

variable {f : Polynomial ℤ} {d : ℕ}

public theorem prod_bound {s : Finset ℂ} {g : ℂ → ℝ} {b : ℝ}
    (hs : s.card ≤ d) (hb : 0 ≤ b) (hg : ∀ z ∈ s, 0 ≤ g z)
    (h : ∀ z ∈ s, g z ≤ exp b) : ∏ z ∈ s, g z ≤ exp (d * b) := by
  refine (prod_le_prod₀ hg h).trans ?_
  rw [prod_const, ← exp_nat_mul, exp_le_exp]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hb

public theorem prod_marked {s : Finset ℂ} {g : ℂ → ℝ} {b : ℝ}
    (hs : s.card ≤ d) (hb : 0 ≤ b) (hg : ∀ z ∈ s, 0 ≤ g z)
    (h : ∀ z ∈ s, g z ≤ exp b) {w : ℂ} (hw : w ∈ s) :
    ∏ z ∈ s, g z ≤ g w * exp (d * b) := by
  rw [← mul_prod_erase s g hw]
  exact mul_le_mul_of_nonneg_left (prod_bound (card_erase_le.trans hs) hb
    (fun _ hz => hg _ (mem_of_mem_erase hz)) (fun _ hz => h _ (mem_of_mem_erase hz))) (hg w hw)

public theorem sep_complex (hs : (f.map (Int.castRingHom ℚ)).Separable) :
    (f.map (algebraMap ℤ ℂ)).Separable := by
  have ht := hs.map (f := algebraMap ℚ ℂ)
  rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (algebraMap ℤ ℂ)] at ht

public theorem roots_spec (hs : (f.map (Int.castRingHom ℚ)).Separable) :
    ∃ s : Finset ℂ, s.val = (f.map (algebraMap ℤ ℂ)).roots ∧ s.card = f.natDegree ∧
      (∀ z : ℂ, z ∈ s ↔ aeval z f = 0) ∧
      ∀ x : ℝ, |aeval x f| = |(f.leadingCoeff : ℝ)| * ∏ z ∈ s, ‖(x : ℂ) - z‖ := by
  let p := f.map (algebraMap ℤ ℂ)
  have hsp := sep_complex hs
  have hinj : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective
  let s : Finset ℂ := ⟨p.roots, nodup_roots hsp⟩
  refine ⟨s, rfl, ?_, ?_, ?_⟩
  · change p.roots.card = f.natDegree
    rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
    exact natDegree_map_eq_of_injective hinj _
  · intro z
    change z ∈ p.roots ↔ _
    rw [mem_roots hsp.ne_zero, IsRoot.def, eval_map_algebraMap]
  · intro x
    have he : p.eval (x : ℂ) = (↑(aeval x f) : ℂ) := by
      rw [eval_map_algebraMap]
      exact aeval_algebraMap_apply ℂ x f
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← he,
      (IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul]
    change ‖p.leadingCoeff‖ * ‖∏ z ∈ s, ((x : ℂ) - z)‖ = _
    rw [norm_prod, leadingCoeff_map_of_injective hinj]
    change ‖(f.leadingCoeff : ℂ)‖ * _ = _
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]

private theorem derivative_product {p : Polynomial ℂ} {s : Finset ℂ}
    (hs : s.val = p.roots) {z : ℂ} (hz : z ∈ s) :
    ‖p.derivative.eval z‖ = ‖p.leadingCoeff‖ * ∏ w ∈ s.erase z, ‖z - w‖ := by
  have hz' : z ∈ p.roots := hs ▸ (show z ∈ s.val from hz)
  conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots, derivative_C_mul,
    eval_mul, eval_C, eval_multiset_prod_X_sub_C_derivative hz', norm_mul]
  rw [← norm_prod, Finset.prod, erase_val, hs]

private theorem resultant_lower (hs : (f.map (Int.castRingHom ℚ)).Separable)
    {s : Finset ℂ} (he : s.val = (f.map (algebraMap ℤ ℂ)).roots) :
    1 ≤ |(f.leadingCoeff : ℝ)| ^ f.natDegree *
      ∏ z ∈ s, (|(f.leadingCoeff : ℝ)| * ∏ w ∈ s.erase z, ‖z - w‖) := by
  let p := f.map (algebraMap ℤ ℂ)
  let R := f.resultant f.derivative f.natDegree f.natDegree
  have hinj : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective
  have hn : p.natDegree = f.natDegree := natDegree_map_eq_of_injective hinj _
  have hl : ‖p.leadingCoeff‖ = |(f.leadingCoeff : ℝ)| := by
    rw [leadingCoeff_map_of_injective hinj]
    change ‖(f.leadingCoeff : ℂ)‖ = _
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hr : (R : ℂ) = p.leadingCoeff ^ f.natDegree * ∏ z ∈ s, p.derivative.eval z := by
    have hd : p.derivative.natDegree ≤ f.natDegree :=
      (natDegree_derivative_le p).trans ((Nat.sub_le _ _).trans hn.le)
    rw [Finset.prod, he, ← resultant_eq_prod_eval p p.derivative _ hd (IsAlgClosed.splits p),
      hn, derivative_map, resultant_map_map]
    rfl
  have hnorm := congrArg (fun t : ℂ => ‖t‖) hr
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow, hl,
    norm_prod] at hnorm
  have e : |(R : ℝ)| = |(f.leadingCoeff : ℝ)| ^ f.natDegree *
      ∏ z ∈ s, (|(f.leadingCoeff : ℝ)| * ∏ w ∈ s.erase z, ‖z - w‖) := by
    rw [hnorm]
    congr 1
    exact prod_congr rfl fun _ hz => (derivative_product he hz).trans (by rw [hl])
  have hc : 0 < |(f.leadingCoeff : ℝ)| := zero_lt_one.trans_le
    (EffectiveRoth.leading_one (by intro h; exact hs.ne_zero (by simp [h])))
  have hR : R ≠ 0 := by
    have hp : 0 < |(R : ℝ)| := by
      rw [e]
      refine mul_pos (pow_pos hc _) (prod_pos fun z _ => mul_pos hc (prod_pos fun w hw => ?_))
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (mem_erase.mp hw).1.symm)
    exact fun h => by simp [h] at hp
  rw [← e]
  exact_mod_cast Int.one_le_abs hR

public theorem twice_le (b h : ℝ) (hh : 1 ≤ h) :
    exp b + exp b ≤ exp (b + h) := by
  rw [exp_add, ← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp h]) (exp_pos _).le

public theorem leading_upper (hf : f ≠ 0) :
    |(f.leadingCoeff : ℝ)| ≤ exp (height f) :=
  (EffectiveRoth.coeff_le_norm f f.natDegree).trans (EffectiveRoth.norm_exp hf)

public theorem root_upper (hf : f ≠ 0) {z : ℂ} (hz : aeval z f = 0) :
    ‖z‖ ≤ exp (2 * height f) :=
  (EffectiveRoth.root_bound hf hz).trans ((by linarith :
    EffectiveRoth.coeffNorm f + 1 ≤ EffectiveRoth.coeffNorm f + 2).trans
      (EffectiveRoth.norm_plus_two hf))

/-- Cost of bounding every factor but a specified root difference in the resultant. -/
@[expose] public def sepCost (d : ℕ) (h : ℝ) : ℝ :=
  d*h + (h + d*(3*h)) + d*(h + d*(3*h))

public theorem separation (hf : f ≠ 0)
    (hs : (f.map (Int.castRingHom ℚ)).Separable) {s : Finset ℂ}
    (he : s.val = (f.map (algebraMap ℤ ℂ)).roots) (hd : s.card ≤ d)
    (hr : ∀ z : ℂ, z ∈ s ↔ aeval z f = 0) (hdeg : f.natDegree ≤ d)
    {z w : ℂ} (hz : z ∈ s) (hw : w ∈ s) (hne : z ≠ w) :
    exp (-(sepCost d (height f))) ≤ ‖z - w‖ := by
  let h := height f
  let c := |(f.leadingCoeff : ℝ)|
  let g (y : ℂ) := c * ∏ v ∈ s.erase y, ‖y - v‖
  have hh : 1 ≤ h := EffectiveRoth.height_one hf
  have hh' : 0 ≤ h := zero_le_one.trans hh
  have hc : c ≤ exp h := leading_upper hf
  have hdif (y : ℂ) (hy : y ∈ s) (v : ℂ) (hv : v ∈ s.erase y) :
      ‖y - v‖ ≤ exp (3*h) := by
    have a : ‖y‖ ≤ exp (2*h) := root_upper hf ((hr _).mp hy)
    have b : ‖v‖ ≤ exp (2*h) := root_upper hf ((hr _).mp (mem_of_mem_erase hv))
    rw [show 3*h = 2*h+h by ring]
    exact (norm_sub_le _ _).trans ((add_le_add a b).trans (twice_le _ _ hh))
  let B := h + d*(3*h)
  have hp (y : ℂ) (_ : y ∈ s) : 0 ≤ g y :=
    mul_nonneg (abs_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _)
  have hg (y : ℂ) (hy : y ∈ s) : g y ≤ exp B := by
    rw [show B = h + d*(3*h) from rfl, exp_add]
    exact mul_le_mul hc (prod_bound (card_erase_le.trans hd) (by positivity)
      (fun _ _ => norm_nonneg _) (hdif y hy)) (prod_nonneg fun _ _ => norm_nonneg _) (exp_pos _).le
  have hm : g z ≤ ‖z-w‖ * exp B := by
    have aux := prod_marked (card_erase_le.trans hd) (by positivity : 0 ≤ 3*h)
      (fun _ _ => norm_nonneg _) (hdif z hz) (mem_erase.mpr ⟨hne.symm,hw⟩)
    refine (mul_le_mul hc aux (prod_nonneg fun _ _ => norm_nonneg _) (exp_pos _).le).trans ?_
    unfold B
    rw [exp_add]
    exact le_of_eq (by ring)
  have ha : c ^ f.natDegree ≤ exp (d*h) := by
    refine (pow_le_pow_left₀ (abs_nonneg _) hc _).trans ?_
    rw [← exp_nat_mul, exp_le_exp]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdeg) hh'
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have hb : 0 ≤ B := by unfold B; positivity
  have hprod := (prod_marked hd hb hp hg hz).trans
    (mul_le_mul_of_nonneg_right hm (exp_pos _).le)
  refine (resultant_lower hs he).trans ((mul_le_mul ha hprod (prod_nonneg hp)
    (exp_pos _).le).trans ?_)
  change _ ≤ ‖z - w‖ * exp (d*h + B + d*B)
  rw [exp_add (d*h + B), exp_add (d*h) B]
  exact le_of_eq (by ring)

end EffectiveGranville.Arch
