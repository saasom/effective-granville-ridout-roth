module

public import EffectiveRoth.Interfaces
import EffectiveRoth.OrderTraceOrder
import EffectiveRoth.OrderTraceCoeff
import EffectiveGranville.OrderTraceSmall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

noncomputable section
open EffectiveRoth
namespace EffectiveGranville.Descent
open Polynomial Real Matrix EffectiveRoth.OrderTrace

namespace RealOrder
variable {d : ℕ} {α h : ℝ} {c : ℤ}

/-- Put the entire exceptional saving in one summand. Erasing an index
subtracts its *upper bound* from this sum of bounds. -/
private theorem products (G : Fin d → ℂ) (j₀ : Fin d) (s : ℝ)
    (hall : ∀ j, ‖G j‖ ≤ exp (5*d*h + s))
    (hfirst : ‖G j₀‖ ≤ exp (5*d*h + s - d*s)) :
    ‖∏ j, G j‖ ≤ exp (5*d^2*h) ∧
    ∀ j, ‖∏ k ∈ Finset.univ.erase j, G k‖ ≤
      exp (5*d^2*h - (5*d*h + s - if j = j₀ then d*s else 0)) := by
  let f := fun j => 5*d*h + s - if j = j₀ then d*s else 0
  have hp (S : Finset (Fin d)) : ‖∏ k ∈ S, G k‖ ≤ exp (∑ k ∈ S, f k) := by
    rw [norm_prod, exp_sum]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro k _
    by_cases hk : k = j₀
    · subst k
      simpa [f] using hfirst
    · simpa [f, hk] using hall k
  have he : ∑ k, f k = 5*d^2*h := by
    simp [f, Finset.sum_sub_distrib]
    ring
  constructor
  · exact (hp _).trans_eq (congrArg exp he)
  · intro j
    apply (hp _).trans_eq
    apply congrArg exp
    exact eq_sub_of_add_eq ((Finset.sum_erase_add _ f (Finset.mem_univ j)).trans he)

private theorem other_factor (O : OrderData d α h c) (a q : ℤ) (H : ℝ)
    (hh : 1 ≤ h) (hc : |(c : ℝ)| ≤ exp h) (ha : |(a : ℝ)| ≤ exp (H + 2*h))
    (hq : (q : ℝ) = exp H) (j : Fin d) :
    ‖(c : ℂ) * a - O.roots j * q‖ ≤ exp (H + 5*h) := by
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast,
    Complex.norm_intCast, hq, abs_of_pos (exp_pos _)]
  calc
    _ ≤ exp h * exp (H + 2*h) + exp (3*h) * exp H := by
      have := O.bound j
      gcongr
    _ = 2 * exp (H + 3*h) := by
      rw [← exp_add, ← exp_add, show h + (H+2*h) = H+3*h by ring, add_comm (3*h)]
      ring
    _ ≤ exp (2*h) * exp (H + 3*h) := by
      have h2 : 2 ≤ exp (2*h) := by linarith [add_one_le_exp (2*h)]
      gcongr
    _ = _ := by rw [← exp_add]; congr 1; ring


private theorem image_bound (O : OrderData d α h c) (a q : ℤ) (E : ℕ) (H u s : ℝ)
    (hh : 1 ≤ h) (hc : |(c : ℝ)| ≤ exp h) (ha : |(a : ℝ)| ≤ exp (H + 2*h))
    (hq : (q : ℝ) = exp H) 
    (hbad : |(c:ℝ)*a - c*α*q| ≤ exp ((1-u)*H+h))
    (hs : s * E = (u / d) * H)
    (hs' : d * s * E = u * H)
    (j₀ : Fin d) (hj₀ : j₀.val = 0) (j : Fin d) (z : ℂ)
    (hz : ‖z‖ ≤ exp (5*d^2*h - (5*d*h + s - if j = j₀ then d*s else 0))) :
    ‖((c : ℂ) * a - O.roots j * q) * z ^ E‖ ≤
      exp ((1 - u / d) * H + 5*h + 5*d^2*E*h) := by
  rw [norm_mul, norm_pow]
  have hdh : (0:ℝ) ≤ d*h*E := by
    have : 0 < h := lt_of_lt_of_le zero_lt_one hh
    positivity
  have hz' := pow_le_pow_left₀ (norm_nonneg _) hz E
  rw [← exp_nat_mul] at hz'
  by_cases hj : j = j₀
  · rw [ite_eq_left hj] at hz'
    have hf : ‖(c:ℂ)*a - O.roots j*q‖ ≤ exp ((1-u)*H+h) := by
      rw [O.first j (hj ▸ hj₀)]
      rw [← Real.norm_eq_abs, ← Complex.norm_real] at hbad
      push_cast at hbad
      exact hbad
    apply (mul_le_mul hf hz' (by positivity) (exp_pos _).le).trans
    rw [← exp_add, exp_le_exp]
    linarith only [hs, hs', hdh,hh]
  · rw [ite_eq_right hj] at hz'
    have hf := other_factor O a q H hh hc ha hq j
    apply (mul_le_mul hf hz' (by positivity) (exp_pos _).le).trans
    rw [← exp_add, exp_le_exp]
    linarith only [hs, hdh]

private theorem overhead {E : ℕ} (hh : 1 ≤ h) (hd : 1 ≤ d) (hE : 10000 ≤ E) :
    5*h + 5*d^2*E*h + 4*d^2*h ≤ 30*d^3*E*h := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hE' : (1:ℝ) ≤ E := by exact_mod_cast (show 1 ≤ E by omega)
  have hp : 0 < h := lt_of_lt_of_le zero_lt_one hh
  have h1 : h ≤ d^2*h := le_mul_of_one_le_left hp.le (one_le_pow₀ hd')
  have h2 : (d:ℝ)^2*h ≤ d^2*E*h := by
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hE') hp.le
  have h3 : (d:ℝ)^2*E*h ≤ d^3*E*h := by
    gcongr
    norm_num
  linarith

end RealOrder

open RealOrder

/-- The small value, its integral norm and the reduced quotient. -/
public theorem order_estimate {d : ℕ} {α h : ℝ} {c : ℤ} (O : OrderData d α h c)
    (a q : ℤ) (E : ℕ) (u H : ℝ) (hd : 1 ≤ d) (hh : 1 ≤ h)
    (hc : |(c : ℝ)| ≤ exp h) (ha : |(a : ℝ)| ≤ exp (H + 2*h))
    (hq : (q : ℝ) = exp H) (hE : 10000 ≤ E) (hu : 0 ≤ u)
    (hH : 0 < H) (hbad : |(c:ℝ)*a - c*α*q| ≤ exp ((1-u)*H+h)) :
    ∃ (g y : Fin d → ℤ) (N : ℤ), N ≠ 0 ∧
      |(N : ℝ)| ≤ exp (5 * d^2 * h) ∧ OrderIdentity O.F E c a q N g y ∧
      (∀ i, |(g i : ℝ)| ≤ exp (u * H / (d * E) + log 2)) ∧
      (∀ i, |(y i : ℝ)| ≤ exp ((1 - u / d) * H + 30 * d^3 * E * h)) ∧
      (∀ j, j.val = 0 → ‖aeval (O.roots j) (powerPoly g)‖ ≤
        exp ((u / (d * E) - u / E) * H + 5 * d * h)) ∧
      (N : ℂ) = ∏ j, aeval (O.roots j) (powerPoly g) := by
  let j₀ : Fin d := ⟨0, by omega⟩
  let s := u * H / (d * E)
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hE' : (0 : ℝ) < E := by exact_mod_cast (show 0 < E by omega)
  have hs : 0 ≤ s := by unfold s; positivity
  have hse : s * E = u / d * H := by unfold s; field_simp
  have hdse : d * s * E = u * H := by unfold s; field_simp
  obtain ⟨g,hg,hgc,hgu,hg₀⟩ := OrderTrace.small_value O hd hh s hs j₀ rfl
  obtain ⟨N,y,hn,hnprod,hident,hy⟩ := integral_y O g hg a q E j₀ rfl
  obtain ⟨hp,herase⟩ := products (fun j => aeval (O.roots j) (powerPoly g)) j₀ s hgu hg₀
  refine ⟨g,y,N,hn,?_,hident,hgc,?_,?_,hnprod⟩
  · rw [← Complex.norm_intCast, hnprod]
    exact hp
  · intro i
    have hy' (j : Fin d) : ‖aeval (O.roots j) (powerPoly y)‖ ≤
        exp ((1 - u / d) * H + 5*h + 5*d^2*E*h) := by
      rw [hy]
      exact image_bound O a q E H u s hh hc ha hq hbad
        hse hdse j₀ rfl j _ (herase j)
    apply (coeff_bound O hh y _ hy' i).trans
    apply exp_le_exp.mpr
    linarith only [overhead hh hd hE]
  · intro j hj
    have he : j = j₀ := Fin.ext hj
    rw [he]
    apply hg₀.trans_eq
    congr 1
    unfold s
    field_simp
    ring

end EffectiveGranville.Descent
