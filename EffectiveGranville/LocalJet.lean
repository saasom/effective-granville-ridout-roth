module

public import EffectiveRoth.Interfaces
public import OAI.NumberTheory.ABC.Count.Pull
public import OAI.NumberTheory.ABC.Witt.Expand
import OAI.NumberTheory.ABC.Vanishing.Stability
import OAI.NumberTheory.ABC.Witt.TranslateBounds
import Mathlib.Algebra.MvPolynomial.Division

/-! Derivatives after a full change of coordinates, with arbitrary Witt-polynomial inputs. -/

noncomputable section
@[expose] public section
namespace EffectiveGranville.Descent
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial

namespace LocalJet
open OAI.NumberTheory.ABC.Vanishing

variable {p s E A : ℕ} [Fact p.Prime]

/-- The formal inputs, kept separate until after truncation. -/
inductive Axis | G | Y | Q | Δ
  deriving DecidableEq
open Axis

abbrev Step (s : ℕ) := Fin 2 × Fin s
abbrev Joint (s : ℕ) := Step s ⊕ (Axis × Fin s)

def inc (i : Fin 2) : W p s (MvPolynomial (Joint s) (ZMod p)) :=
  W.mk fun j => X (.inl (i, j))

def arg (i : Axis) : W p s (MvPolynomial (Joint s) (ZMod p)) :=
  W.mk fun j => X (.inr (i, j))

def perturb (U V : W p s (ZMod p)) : W p s (MvPolynomial (Joint s) (ZMod p)) :=
  arg Δ + (W.map C U * inc 0 + W.map C V * inc 1)

/-- Coefficient in the original increment, with the first coordinate transformed. -/
def raw (E : ℕ) (U V S T : W p s (ZMod p)) (F : WP (Fin 2) s (ZMod p))
    (β : Step s →₀ ℕ) : WP Axis s (ZMod p) :=
  coeffL β (waeval ![arg G ^ E * arg Y + perturb U V, arg Q + (W.map C S * inc 0 + W.map C T * inc 1)] F)

def deltaWeight : Axis → ℝ
  | Δ => 1
  | _ => 0

def cut (p s : ℕ) (m : Axis × Fin s →₀ ℕ) : Prop :=
  Finsupp.weight (scaledWt p deltaWeight) m ≤ (p : ℝ)^(s-1)

def inputs (E : ℕ) {σ : Type} (a q g y : W p s (WP σ s (ZMod p)))
    (U V S T : W p s (ZMod p)) : Axis → W p s (WP σ s (ZMod p))
  | G => g
  | Y => y
  | Q => W.map C S * a + W.map C T * q
  | Δ => W.map C U * a + W.map C V * q - g ^ E * y

variable {σ : Type} (a q g y : W p s (WP σ s (ZMod p)))
    (U V S T : W p s (ZMod p)) (F : WP (Fin 2) s (ZMod p)) (β : Step s →₀ ℕ)

/-- Substitution into the untruncated expression recovers the invariant derivative. -/
theorem raw_eval (E : ℕ) :
    waeval (inputs E a q g y U V S T) (raw E U V S T F β) =
    waeval ![a, q] (invDeriv p β (pull !![U,V; S,T] F)) := by
  let x := inputs E a q g y U V S T
  let h : MvPolynomial (Joint s) (ZMod p) →ₐ[ZMod p] WP (Fin 2) s (WP σ s (ZMod p)) :=
    aeval (Sum.elim X fun i => C ((x i.1).slot i.2))
  have hi (i : Fin 2) : W.map h (inc i) = wx i := by
    apply W.ext
    intro j
    rw [W.slot_map, slot_wx]
    exact aeval_X _ _
  have hx (i : Axis) : W.map h (arg i) = W.map C (x i) := by
    apply W.ext
    intro j
    rw [W.slot_map, W.slot_map]
    exact aeval_X _ _
  have hc (u : W p s (ZMod p)) :
      W.map (algebraMap (ZMod p) (WP (Fin 2) s (WP σ s (ZMod p)))) u =
      W.map C (W.map C u) := by
    apply W.ext
    intro j
    rw [W.slot_map, W.slot_map, W.slot_map]
    rfl
  rw [waeval_invDeriv, waeval_pull]
  conv_lhs => rw [raw, waeval, aeval_coeffL_coeff]
  refine congrArg (fun t : WP (Fin 2) s (WP σ s (ZMod p)) => coeff β t) ?_
  change h _ = _
  rw [Stability.algHom_binary]
  apply waeval_congr
  refine Fin.forall_fin_two.mpr ?_
  constructor
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, perturb,
      map_add, map_pow, map_mul, W.algHom_map_C, hx, hi, hc]
    simp only [x, inputs, map_add, map_sub, map_pow, map_mul]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_add, map_mul, W.algHom_map_C, hx, hi, hc]
    simp only [x, inputs, map_add, map_mul]
    ring

theorem cut_jet (E : ℕ) (z : σ → W p s (ZMod p))
    (heq : WLow (wt p) 1 (W.map (shift z) (W.map C U * a + W.map C V * q - g ^ E * y)))
    (F' : WP Axis s (ZMod p)) :
    Jet z ((p:ℝ)^(s-1)/2) (waeval (inputs E a q g y U V S T) F')
      (waeval (inputs E a q g y U V S T) (keep (cut p s) F')) := by
  have h : High (scaledWt p deltaWeight) ((p:ℝ)^(s-1))
      (F' - keep (cut p s) F') := fun m hm => lt_of_not_ge (onSupp_sub_keep _ _ m hm)
  unfold Jet
  rw [← map_sub, algHom_waeval]
  refine (h.mono (half_le_self (by positivity))).waeval_scaled ?_
  intro i
  cases i with
  | Δ =>
    exact heq
  | _ => exact WLow.any (wt_nonneg _)

/-- Assign separate degrees to the four inputs. The two terms of the first
coordinate each have degree ≤ D. -/
def costs (dg dy D : ℝ) : Axis → ℝ
  | G => dg
  | Y => dy
  | _ => D

theorem raw_deg (E : ℕ) {d dg dy D : ℝ} (hd : Deg (wt p) d F) (hD : 0 ≤ D)
    (hg : (E:ℝ) * dg + dy ≤ D) :
    Deg (scaledWt p (costs dg dy D)) (D*d) (raw E U V S T F β) := by
  let w : Joint s → ℝ := Sum.elim 0 (scaledWt p (costs dg dy D))
  have hx (i : Axis) : WDeg w (costs dg dy D i) (arg (p := p) i) :=
    fun _ => Deg.X le_rfl
  have hi (i : Fin 2) : WDeg w 0 (inc (p := p) i) :=
    fun _ => by rw [zero_mul]; exact Deg.X le_rfl
  have hu (u : W p s (ZMod p)) (i : Fin 2) : WDeg w D (W.map C u * inc i) :=
    (WDeg.map_C.mul (hi i)).mono (by simpa)
  have hw : Deg w (D*d)
      (waeval ![arg G ^ E * arg Y + perturb U V, arg Q + (W.map C S * inc 0 + W.map C T * inc 1)] F) := by
    apply (hd.scaled hD).waeval
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact (((hx G).pow E |>.mul (hx Y)).mono hg).add
        ((hx Δ).add ((hu U 0).add (hu V 1)))
    · exact (hx Q).add ((hu S 0).add (hu T 1))
  simpa only [weight_zero, sub_zero, raw] using (Deg.coeffL hw β)

theorem raw_energy (E : ℕ) {d : ℝ} (hd : Deg (energy p) d F) :
    Deg (energy p) d (raw E U V S T F β) := by
  let w : Joint s → ℝ := Sum.elim 0 (energy p)
  have hx (i : Axis) : WEnergy w (arg (p := p) i) := fun _ => Deg.X le_rfl
  have hi (i : Fin 2) : WEnergy w (inc (p := p) i) :=
    WEnergy.of_deg_zero fun _ => by rw [zero_mul]; exact Deg.X le_rfl
  have hw : Deg w d
      (waeval ![arg G ^ E * arg Y + perturb U V, arg Q + (W.map C S * inc 0 + W.map C T * inc 1)] F) := by
    apply hd.waeval_energy
    refine Fin.forall_fin_two.mpr ⟨?_, (hx Q).add ((WEnergy.map_C.mul (hi 0)).add (WEnergy.map_C.mul (hi 1)))⟩
    exact (((hx G).pow E).mul (hx Y)).add
      ((hx Δ).add ((WEnergy.map_C.mul (hi 0)).add (WEnergy.map_C.mul (hi 1))))
  simpa only [weight_zero, sub_zero, raw] using (Deg.coeffL hw β)

variable [NeZero s]

def baseWeight (i : Axis × Fin s) : ℝ := if i = (G, 0) then 1 else 0

/-- Charge both increments at rate k. Extracting β then costs k times its weight. -/
theorem raw_low {k : ℕ} (hk : s + E ≤ k+1) (he : ¬ p ∣ E)
    {b : ℝ} (hl : Low xBase b (powX p E F)) :
    Low (baseWeight + (k:ℝ) • scaledWt p deltaWeight)
      (b - k * Finsupp.weight (wt p) β) (raw E U V S T F β) := by
  let w : Joint s → ℝ := Sum.elim ((k:ℝ) • wt p)
    (baseWeight + (k:ℝ) • scaledWt p deltaWeight)
  have hw : ∀ i, 0 ≤ w i := by
    rintro (i | i)
    · exact mul_nonneg (Nat.cast_nonneg k) (wt_nonneg p i)
    · exact add_nonneg (by unfold baseWeight; split <;> norm_num)
        (mul_nonneg (Nat.cast_nonneg k) (scaledWt_nonneg p
          (v := deltaWeight) (by intro j; cases j <;> simp [deltaWeight]) i))
  have hg : Low w 1 (W.base (arg (p := p) G)) := by
    change Low w 1 (X (.inr (G, 0)) : MvPolynomial (Joint s) (ZMod p))
    exact Low.X (by simp [w, baseWeight, scaledWt, deltaWeight])
  have hi (i : Fin 2) : WLow w k (inc (p := p) i) := fun _ => Low.X le_rfl
  have hu (u : W p s (ZMod p)) (i : Fin 2) : WLow w k (W.map C u * inc i) :=
    (WLow.map_C.mul (hi i)).mono (zero_add _).symm.le
  have hδ : WLow w k (arg (p := p) Δ) := by
    intro j
    change Low w _ (X (.inr (Δ, j)) : MvPolynomial (Joint s) (ZMod p))
    exact Low.X (by simp [w, baseWeight, scaledWt, deltaWeight, wt])
  have ht : WLow w k (perturb U V) := hδ.add ((hu U 0).add (hu V 1))
  have h := Stability.translation hw hk he hl (Z := arg Y) (Y := arg Q + (W.map C S * inc 0 + W.map C T * inc 1)) hg ht
  simpa only [weight_smul, raw] using Low.coeffL h β

theorem weight_base (m : Axis × Fin s →₀ ℕ) :
    Finsupp.weight baseWeight m = (m (G, 0) : ℝ) := by
  rw [Finsupp.weight_apply]
  simp only [baseWeight, nsmul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finsupp.sum_ite_eq' m (G, 0) (fun _ n => (n:ℝ))]
  simp [Finsupp.mem_support_iff]
  intro h
  simp [h]


theorem split_off {e r : ℕ} (hp : e < p) (he : 0 < e)
    {b : ℝ} (hl : Low xBase b (powX p e F))
    (hβ : Finsupp.weight (wt p) β ≤ (p : ℝ)^(s-1) / 4)
    (hr : r * (p:ℝ)^(s-1) + (e + (s:ℝ))*2*(p:ℝ)^(s-1) ≤ b)
    {d : ℝ} (hd : Deg (wt p) d F) :
    ∃ G' : WP Axis s (ZMod p),
      keep (cut p s) (raw e U V S T F β) = X (G, 0) ^ (r * p^(s-1)) * G' ∧
      Deg (wt p) (((e:ℝ)+1)*d) G' ∧ Deg (energy p) (((s:ℝ)-1)*d) G' := by
  have ht := raw_low U V S T F β (k := e + s) (by omega)
    (Nat.not_dvd_of_pos_of_lt he hp) hl
  let H := keep (cut p s) (raw e U V S T F β)
  have hd' : Deg (scaledWt p deltaWeight) ((p:ℝ)^(s-1)) H := onSupp_keep _ _
  have h := (ht.keep (cut p s)).sub_weight (hd'.scaled (Nat.cast_nonneg (α := ℝ) (e+s)))
  rw [add_sub_cancel_right] at h
  let n := r * p^(s-1)
  have low : Low baseWeight n H := by
    refine h.mono ?_
    unfold n
    rw [Nat.cast_mul, Nat.cast_pow]
    have hP : 0 ≤ (p:ℝ)^(s-1) := by positivity
    have h' := mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg (α := ℝ) (e+s))
    push_cast at h' ⊢
    linarith only [hr,h',mul_nonneg (by positivity : 0 ≤ (e:ℝ)+s) hP]
  let u : Axis × Fin s →₀ ℕ := Finsupp.single (G, 0) n
  have hu : H.modMonomial u = 0 := by
    ext m
    change (H.modMonomial u).coeff m = 0
    by_cases hm : u ≤ m
    · exact coeff_modMonomial_of_le H hm
    refine (coeff_modMonomial_of_not_le H hm).trans ?_
    apply MvPolynomial.notMem_support_iff.mp
    intro hs
    have hn : (n:ℝ) ≤ Finsupp.weight baseWeight m := low _ hs
    rw [weight_base, Nat.cast_le] at hn
    exact hm (Finsupp.single_le_iff.mpr hn)
  have transfer {w : Axis × Fin s → ℝ} {D : ℝ} (hw : ∀ i, 0 ≤ w i)
      (hv : Deg w D H) : Deg w D (H.divMonomial u) := by
    intro m hm
    have hh : Finsupp.weight w (u+m) ≤ D := hv _ (by
      simpa only [MvPolynomial.mem_support_iff,coeff_divMonomial] using hm)
    rw [map_add] at hh
    exact (le_add_of_nonneg_left (weight_nonneg hw u)).trans hh
  refine ⟨H.divMonomial u, ?_, transfer (wt_nonneg p) ?_, transfer (energy_nonneg p)
    ((raw_energy U V S T F β e hd.to_energy).keep _)⟩
  · rw [MvPolynomial.X_pow_eq_monomial]
    simpa only [hu,add_zero] using (H.divMonomial_add_modMonomial u).symm
  · have hdeg := raw_deg U V S T F β e (dg:=1) (dy:=1) (D:=(e:ℝ)+1)
      hd (by positivity) (by simp)
    refine (hdeg.keep _).mono_weight ?_
    rintro ⟨i,j⟩
    cases i <;> simp [scaledWt, costs] <;>
      exact le_mul_of_one_le_left (wt_nonneg _ _) (by simp)
end LocalJet
end EffectiveGranville.Descent
