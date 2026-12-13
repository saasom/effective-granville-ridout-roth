module

public import EffectiveRoth.Interfaces
public import EffectiveGranville.Groups
import OAI.NumberTheory.ABC.Witt.JetBasic
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Amplify a single seed pair and collect terms by the retained exponent. -/

noncomputable section
open EffectiveRoth
namespace EffectiveGranville.Descent
open Polynomial Real
open OAI.NumberTheory.ABC.Witt

namespace Amplification

private theorem kappa_nonneg (b : Budget) : 0 ≤ b.κ := by
  exact b.hκ

private theorem diffCost (b : Budget) :
    (b.M : ℝ) - b.δ + b.κ * b.B ≤ b.C := by
  have hB : b.B ≤ b.E * b.A := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  scl unfold [Budget.M, Budget.δ, Budget.C, Budget.A]
    only [b.κ_le, b.hκ, b.hsL, b.hη1, b.hη, b.hE, hB, b.hL0, b.hes]

private theorem amplificationCost (b : Budget) :
    2 * b.ρ * b.C ≤ b.δ/2 := by
  scl unfold [Budget.ρ, Budget.C, Budget.δ] only [b.hL0]

/-- Charge the differences at full cost and use the upper endpoint of the
retained block for the degree estimate. -/
private theorem termCost (b : Budget) {T r t : ℕ} (hr : r ≤ T) (ht : t ≤ T - r)
    (hr' : (r : ℝ) ≤ 2 * b.ρ * T) (j : b.Block T)
    (hj : b.B * t < b.retained T j + b.J T) {P : ℝ} (hP : 0 ≤ P) :
    r * ((b.C : ℝ) * b.k * P) +
      (t * (((b.M : ℝ) - b.δ + b.κ * b.B) * b.k * P) +
        (↑(T - r - t) : ℝ) * (((b.M : ℝ) - b.δ) * b.k * P)) ≤ b.lowLimit T j * P := by
  have hm : 0 ≤ (b.M : ℝ) - b.δ := by
    scl unfold [Budget.M, Budget.δ] only [b.hL0]
  have hdiff : (r : ℝ) * b.C ≤ b.δ/2 * T := by
    calc
      _ ≤ 2 * b.ρ * T * b.C := mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg _)
      _ = 2 * b.ρ * b.C * T := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (amplificationCost b) (Nat.cast_nonneg _)
  have hblock : (b.B : ℝ) * t ≤ b.retained T j + (b.J T : ℝ) := by exact_mod_cast hj.le
  rw [Nat.cast_sub ht, Nat.cast_sub hr]
  unfold Budget.lowLimit
  calc
    _ = b.k * (r * (b.C : ℝ) + ((T : ℝ) - r) * (b.M - b.δ) +
        b.κ * (b.B * (t : ℝ))) * P := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add ?_ (mul_le_mul_of_nonneg_left hblock (kappa_nonneg b)))
        (Nat.cast_nonneg _)) hP
      linarith only [hdiff, mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hm]

variable {b : Budget} {σ ι : Type} {p T : ℕ} [Fact p.Prime]
    {z : ι → σ → W p b.s (ZMod p)} {g : WP σ b.s (ZMod p)}

/-- A polynomial representable on the common jets by a family of low blocks.
The seed power is kept arbitrary so representations can be added termwise. -/
private def Represents (b : Budget) (T : ℕ) (z : ι → σ → W p b.s (ZMod p))
    (g x : WP σ b.s (ZMod p)) : Prop :=
  let P := (p : ℝ) ^ (b.s - 1)
  ∃ Φ : b.Block T → WP σ b.s (ZMod p),
    (∀ i, Jet (z i) (b.ρ*T*P) x (∑ j, Φ j)) ∧
    (∀ j, g ^ b.retained T j ∣ Φ j) ∧
    (∀ j, Deg (wt p) (b.lowLimit T j*P) (Φ j)) ∧
    (∀ j, Deg (energy p) ((b.C : ℝ)*T*P) (Φ j))

private theorem represents_zero {x : WP σ b.s (ZMod p)}
    (hx : ∀ i, Jet (z i) (b.ρ*T*(p : ℝ)^(b.s-1)) x 0) :
    Represents b T z g x := by
  refine ⟨fun _ => 0, ?_, fun _ => dvd_zero _, fun _ => Deg.zero, fun _ => Deg.zero⟩
  simpa only [Finset.sum_const_zero] using hx

private theorem represents_sum {α : Type} {s : Finset α} {u : α → WP σ b.s (ZMod p)}
    (hu : ∀ a ∈ s, Represents b T z g (u a)) : Represents b T z g (∑ a ∈ s, u a) := by
  refine Finset.sum_induction u (Represents b T z g) ?_
    (represents_zero fun _ => Jet.refl _) hu
  rintro x y ⟨Φ, hx, dx, wx, ex⟩ ⟨Ψ, hy, dy, wy, ey⟩
  refine ⟨fun j => Φ j + Ψ j, ?_, fun j => dvd_add (dx j) (dy j),
    fun j => (wx j).add (wy j), fun j => (ex j).add (ey j)⟩
  intro i
  rw [Finset.sum_add_distrib]
  exact (hx i).add (hy i)

private theorem represents_single (j : b.Block T) {x : WP σ b.s (ZMod p)}
    (hd : g ^ b.retained T j ∣ x)
    (hw : Deg (wt p) (b.lowLimit T j * (p : ℝ)^(b.s-1)) x)
    (he : Deg (energy p) ((b.C : ℝ)*T*(p : ℝ)^(b.s-1)) x) :
    Represents b T z g x := by
  refine ⟨fun i => if i = j then x else 0, fun _ => Jet.of_eq (by simp), ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · subst i; exact hd
    · exact dvd_zero _
  · intro i
    dsimp only
    split
    · subst i; exact hw
    · exact Deg.zero
  · intro i
    dsimp only
    split
    · exact he
    · exact Deg.zero

private theorem deg_mul_nat {τ : Type} {R : Type} [CommSemiring R] {w : τ → ℝ}
    {d : ℝ} {f : MvPolynomial τ R} (h : Deg w d f) (n : ℕ) :
    Deg w d (f * (n : MvPolynomial τ R)) := by
  rw [mul_comm]
  simpa only [map_natCast] using h.C_mul (n : R)

private theorem represents_low (hJ : 1 ≤ b.J T) {f v w : WP σ b.s (ZMod p)}
    (h : b.SeedPair z f g v w) {r : ℕ} (hr : r ≤ T) (hr' : (r : ℝ) ≤ 2 * b.ρ * T) :
    Represents b T z g ((f - (v+w))^r * (v+w)^(T-r) * ↑(T.choose r)) := by
  obtain ⟨_, hdiv, hf, hv, hw, ef, ev, ew⟩ := h
  have hdiff : Deg (wt p) ((b.C : ℝ) * b.k * (p : ℝ)^(b.s-1)) (f - (v+w)) := by
    apply hf.sub
    have hmono := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (diffCost b) (Nat.cast_nonneg (α := ℝ) b.k))
      (pow_nonneg (Nat.cast_nonneg (α := ℝ) p) (b.s - 1))
    refine Deg.add (hv.mono (le_trans ?_ hmono)) (hw.mono hmono)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg (kappa_nonneg b) (Nat.cast_nonneg _)))
      (Nat.cast_nonneg _)) (by positivity)
  have hlow := add_pow w v (T-r)
  rw [add_comm w v] at hlow
  rw [hlow, Finset.mul_sum, Finset.sum_mul]
  apply represents_sum
  intro t ht
  have ht' : t ≤ T - r := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  have htT : t ≤ T := ht'.trans (Nat.sub_le _ _)
  let j : b.Block T := ⟨b.B * t / b.J T,
    Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_left b.B htT))⟩
  have hj : b.retained T j ≤ b.B * t := Nat.div_mul_le_self _ _
  have hj' : b.B * t < b.retained T j + b.J T := Nat.lt_div_mul_add hJ
  refine represents_single j ?_ ?_ ?_
  · have hw' : g ^ (b.B * t) ∣ w ^ t := by
      rw [pow_mul]
      exact pow_dvd_pow_of_dvd hdiv _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left ((pow_dvd_pow g hj).trans hw') _) _) _) _
  · exact (deg_mul_nat ((hdiff.pow r).mul (deg_mul_nat ((hw.pow t).mul
      (hv.pow (T-r-t))) _)) _).mono (termCost b hr ht' hr' j hj' (by positivity))
  · refine (deg_mul_nat (((ef.sub (ev.add ew)).pow r).mul
      (deg_mul_nat ((ew.pow t).mul (ev.pow (T-r-t))) _)) _).mono ?_
    rw [Nat.cast_sub ht', Nat.cast_sub hr]
    exact le_of_eq (by ring)

/-- The omitted binomial terms contain enough copies of the seed difference
for the whole product to vanish on the amplified jets. -/
private theorem omitted {f u : WP σ b.s (ZMod p)}
    (h : ∀ i, Jet (z i) ((p : ℝ)^(b.s-1)/2) f u)
    {r : ℕ} (hr : 2 * b.ρ * T < (r : ℝ)) :
    Represents b T z g ((f-u)^r * u^(T-r) * ↑(T.choose r)) := by
  have hρ : 0 ≤ b.ρ := by unfold Budget.ρ; positivity
  have hr0 : 0 < r := Nat.cast_pos (α := ℝ) |>.mp (lt_of_le_of_lt (by positivity) hr)
  apply represents_zero
  intro i
  have hd : Jet (z i) (b.ρ*T*(p : ℝ)^(b.s-1)) ((f-u)^r) 0 := by
    rw [Jet, sub_zero, map_pow]
    apply ((h i).high.pow hr0).mono
    linarith only [mul_le_mul_of_nonneg_right hr.le
      (pow_nonneg (Nat.cast_nonneg (α := ℝ) p) (b.s-1))]
  simpa only [zero_mul] using ((hd.mul_right (u^(T-r))).mul_right
    (T.choose r : WP σ b.s (ZMod p)))

end Amplification

open Amplification

/-- Grouped amplification for one conjugate, with all possible blocks present. -/
public theorem amplify (b : Budget) {σ ι : Type} [Fintype σ] {p : ℕ} [Fact p.Prime] [NeZero b.s]
    (T : ℕ) (hJ : 1 ≤ b.J T) (z : ι → σ → W p b.s (ZMod p))
    (f g v w : WP σ b.s (ZMod p)) (h : b.SeedPair z f g v w) :
    ∃ Φ, b.Grouped T z f g Φ := by
  change Represents b T z g (f^T)
  have hpow := add_pow (f - (v+w)) (v+w) T
  rw [sub_add_cancel] at hpow
  rw [hpow]
  apply represents_sum
  intro r hr
  rcases le_or_gt (r : ℝ) (2 * b.ρ * T) with hr' | hr'
  · exact represents_low hJ h (Nat.le_of_lt_succ (Finset.mem_range.mp hr)) hr'
  · exact omitted h.1 hr'

end EffectiveGranville.Descent

#print axioms EffectiveGranville.Descent.amplify
