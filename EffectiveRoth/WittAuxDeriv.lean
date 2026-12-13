module

public import EffectiveRoth.Interfaces
public import OAI.NumberTheory.ABC.Count.Pull
public import OAI.NumberTheory.ABC.Witt.Expand
import OAI.NumberTheory.ABC.Vanishing.Stability
import OAI.NumberTheory.ABC.Witt.TranslateBounds

/-! Translated derivatives of one transformed seed, equation (8). -/

noncomputable section
namespace EffectiveRoth
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial

namespace WittAuxDeriv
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
def raw (E : ℕ) (U V : W p s (ZMod p)) (F : WP (Fin 2) s (ZMod p))
    (β : Step s →₀ ℕ) : WP Axis s (ZMod p) :=
  coeffL β (waeval ![arg G ^ E * arg Y + perturb U V, arg Q + inc 1] F)

def deltaWeight : Axis → ℝ
  | Δ => 1
  | _ => 0

def cut (p s : ℕ) (m : Axis × Fin s →₀ ℕ) : Prop :=
  Finsupp.weight (scaledWt p deltaWeight) m ≤ (p : ℝ)^(s-1)

def inputs (E : ℕ) {σ : Type} (a q g y : MvPolynomial σ (W p s (ZMod p)))
    (U V : W p s (ZMod p)) : Axis → MvPolynomial σ (W p s (ZMod p))
  | G => g
  | Y => y
  | Q => q
  | Δ => C U * a + C V * q - g ^ E * y

variable {σ : Type} (a q g y : MvPolynomial σ (W p s (ZMod p)))
    (U V : W p s (ZMod p)) (F : WP (Fin 2) s (ZMod p)) (β : Step s →₀ ℕ)

/-- Substitution into the untruncated expression recovers the invariant derivative. -/
theorem raw_eval (E : ℕ) :
    waeval (fun i => expandW (inputs E a q g y U V i)) (raw E U V F β) =
    waeval ![expandW a, expandW q] (invDeriv p β (pull !![U,V; 0,1] F)) := by
  let x := fun i => expandW (inputs E a q g y U V i)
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
    simp only [x, inputs, map_add, map_sub, map_pow, map_mul, expandW_C]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx, hi, x, inputs]

theorem cut_jet (E : ℕ) (z : σ → W p s (ZMod p))
    (heq : U * eval z a + V * eval z q = eval z g ^ E * eval z y)
    (T : WP Axis s (ZMod p)) :
    Jet z ((p:ℝ)^(s-1)/2) (waeval (fun i => expandW (inputs E a q g y U V i)) T)
      (waeval (fun i => expandW (inputs E a q g y U V i)) (keep (cut p s) T)) := by
  have h : High (scaledWt p deltaWeight) ((p:ℝ)^(s-1))
      (T - keep (cut p s) T) := fun m hm => lt_of_not_ge (onSupp_sub_keep _ _ m hm)
  unfold Jet
  rw [← map_sub, algHom_waeval]
  refine (h.mono (half_le_self (by positivity))).waeval_scaled ?_
  intro i
  cases i with
  | Δ =>
    apply WLow.expandW_shift
    simp [inputs, heq]
  | _ => exact WLow.any (wt_nonneg _)

/-- Assign separate degrees to the four inputs. The two terms of the first
coordinate each have degree ≤ D. -/
def costs (dg dy D : ℝ) : Axis → ℝ
  | G => dg
  | Y => dy
  | _ => D

theorem raw_deg (E : ℕ) {d dg dy D : ℝ} (hd : Deg (wt p) d F) (hD : 0 ≤ D)
    (hg : (E:ℝ) * dg + dy ≤ D) :
    Deg (scaledWt p (costs dg dy D)) (D*d) (raw E U V F β) := by
  let w : Joint s → ℝ := Sum.elim 0 (scaledWt p (costs dg dy D))
  have hx (i : Axis) : WDeg w (costs dg dy D i) (arg (p := p) i) :=
    fun _ => Deg.X le_rfl
  have hi (i : Fin 2) : WDeg w 0 (inc (p := p) i) :=
    fun _ => by rw [zero_mul]; exact Deg.X le_rfl
  have hu (u : W p s (ZMod p)) (i : Fin 2) : WDeg w D (W.map C u * inc i) :=
    (WDeg.map_C.mul (hi i)).mono (by simpa)
  have hw : Deg w (D*d)
      (waeval ![arg G ^ E * arg Y + perturb U V, arg Q + inc 1] F) := by
    apply (hd.scaled hD).waeval
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact (((hx G).pow E |>.mul (hx Y)).mono hg).add
        ((hx Δ).add ((hu U 0).add (hu V 1)))
    · exact (hx Q).add ((hi 1).mono hD)
  simpa only [weight_zero, sub_zero, raw] using (Deg.coeffL hw β)

theorem raw_energy (E : ℕ) {d : ℝ} (hd : Deg (energy p) d F) :
    Deg (energy p) d (raw E U V F β) := by
  let w : Joint s → ℝ := Sum.elim 0 (energy p)
  have hx (i : Axis) : WEnergy w (arg (p := p) i) := fun _ => Deg.X le_rfl
  have hi (i : Fin 2) : WEnergy w (inc (p := p) i) :=
    WEnergy.of_deg_zero fun _ => by rw [zero_mul]; exact Deg.X le_rfl
  have hw : Deg w d
      (waeval ![arg G ^ E * arg Y + perturb U V, arg Q + inc 1] F) := by
    apply hd.waeval_energy
    refine Fin.forall_fin_two.mpr ⟨?_, (hx Q).add (hi 1)⟩
    exact (((hx G).pow E).mul (hx Y)).add
      ((hx Δ).add ((WEnergy.map_C.mul (hi 0)).add (WEnergy.map_C.mul (hi 1))))
  simpa only [weight_zero, sub_zero, raw] using (Deg.coeffL hw β)

variable [NeZero s]

def baseWeight (i : Axis × Fin s) : ℝ := if i = (G, 0) then 1 else 0

/-- Charge both increments at rate k. Extracting β then costs k times its weight. -/
theorem raw_low {k : ℕ} (hk : s + E ≤ k+1) (he : ¬ p ∣ E)
    {b : ℝ} (hl : Low xBase b (powX p E F)) :
    Low (baseWeight + (k:ℝ) • scaledWt p deltaWeight)
      (b - k * Finsupp.weight (wt p) β) (raw E U V F β) := by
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
  have h := Stability.translation hw hk he hl (Z := arg Y) (Y := arg Q + inc 1) hg ht
  simpa only [weight_smul, raw] using Low.coeffL h β

theorem weight_base (m : Axis × Fin s →₀ ℕ) :
    Finsupp.weight baseWeight m = (m (G, 0) : ℝ) := by
  rw [Finsupp.weight_apply]
  simp only [baseWeight, nsmul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finsupp.sum_ite_eq' m (G, 0) (fun _ n => (n:ℝ))]
  simp [Finsupp.mem_support_iff]
  intro h
  simp [h]

theorem dvd_of_low {T : WP Axis s (ZMod p)} {n : ℕ}
    (h : Low baseWeight n T) : (X (G, 0)) ^ n ∣ T := by
  rw [as_sum T]
  apply Finset.dvd_sum
  intro m hm
  have hn : (n : ℝ) ≤ Finsupp.weight baseWeight m := h _ hm
  rw [weight_base, Nat.cast_le] at hn
  obtain ⟨u, hu⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hn)
  rw [hu, add_comm, monomial_add_single]
  exact dvd_mul_left _ _

/-- The retained discrepancy costs at most P and the derivative costs at most
P/4 before multiplication by the translation rate. -/
theorem cut_dvd (hE : 4 ≤ E) (hp : E < p) (hc : (E+s)*2 ≤ A)
    (hl : Low xBase (((E:ℝ) - 3) * A * (p:ℝ)^(s-1)) (powX p E F))
    (hβ : Finsupp.weight (wt p) β ≤ (p : ℝ)^(s-1) / 4) :
    X (G, 0) ^ (((E-4)*A) * p^(s-1)) ∣ keep (cut p s) (raw E U V F β) := by
  have ht := raw_low U V F β (k := E + s) (by omega)
    (Nat.not_dvd_of_pos_of_lt (by omega) hp) hl
  have hd : Deg (scaledWt p deltaWeight) ((p:ℝ)^(s-1))
      (keep (cut p s) (raw E U V F β)) := onSupp_keep _ _
  have h := (ht.keep _).sub_weight (hd.scaled (Nat.cast_nonneg (α := ℝ) (E+s)))
  rw [add_sub_cancel_right] at h
  apply dvd_of_low
  refine h.mono ?_
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hE, Nat.cast_pow, Nat.cast_ofNat]
  have ha : ((E+s : ℕ):ℝ) * 2 ≤ A := by exact_mod_cast hc
  let P := (p:ℝ)^(s-1)
  have hP : 0 ≤ P := by positivity
  have hb : Finsupp.weight (wt p) β ≤ P := hβ.trans (by unfold P; linarith)
  linarith only [mul_le_mul_of_nonneg_right ha hP,
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (E+s))]

omit [NeZero s] in
theorem input_degrees (E : ℕ) {D : ℝ} (ha : (a.totalDegree : ℝ) ≤ D)
    (hq : (q.totalDegree : ℝ) ≤ D) (hg : (E : ℝ) * g.totalDegree + y.totalDegree ≤ D)
    (i : Axis) :
    WDeg (wt p) (costs g.totalDegree y.totalDegree D i)
      (expandW (inputs E a q g y U V i)) := by
  cases i with
  | G => exact (Deg.total g).expandW
  | Y => exact (Deg.total y).expandW
  | Q => exact ((Deg.total q).mono hq).expandW
  | Δ =>
    simp only [inputs, map_mul, map_pow, map_add, map_sub, expandW_C]
    apply WDeg.sub
    · exact (WDeg.map_C.mul (Deg.total a).expandW |>.mono (by simpa [costs])).add
        ((WDeg.map_C.mul (Deg.total q).expandW).mono (by simpa [costs]))
    · exact (((Deg.total g).expandW.pow E).mul (Deg.total y).expandW).mono hg

end WittAuxDeriv

open Polynomial Real WittAuxDeriv

/-- Equation (8) for one transformed seed. -/
public theorem translated_derivative {p s E A : ℕ} [Fact p.Prime] [NeZero s]
    (hE : 4 ≤ E) (hp : E < p) (hc : (E+s)*2 ≤ A)
    {σ I : Type} [Fintype σ] (z : I → σ → W p s (ZMod p))
    (U V : W p s (ZMod p)) (f F : WP (Fin 2) s (ZMod p))
    (hF : f = pull !![U,V; 0,1] F)
    (hd : Deg (wt p) (2 * A * (p:ℝ)^(s-1)) F)
    (hl : Low xBase (((E:ℝ) - 3) * A * (p:ℝ)^(s-1)) (powX p E F))
    (a q g y : MvPolynomial σ (W p s (ZMod p)))
    (heq : ∀ i, U * eval (z i) a + V * eval (z i) q = eval (z i) g ^ E * eval (z i) y)
    (D : ℝ) (hD : 1 ≤ D) (ha : (a.totalDegree : ℝ) ≤ D) (hq : (q.totalDegree : ℝ) ≤ D)
    (hg : (E : ℝ) * g.totalDegree + y.totalDegree ≤ D)
    (β : Fin 2 × Fin s →₀ ℕ) (hβ : Finsupp.weight (wt p) β ≤ (p : ℝ)^(s-1) / 4) :
    ∃ φ : WP σ s (ZMod p),
      (∀ i, Jet (z i) ((p:ℝ)^(s-1)/2)
        (waeval ![expandW a, expandW q] (invDeriv p β f)) φ) ∧
      (W.base (expandW g)) ^ (((E-4)*A) * p^(s-1)) ∣ φ ∧
      Deg (wt p) (2*A*D*(p:ℝ)^(s-1)) φ ∧
      Deg (energy p) (2*A*s*(p:ℝ)^(s-1)) φ := by
  let x := fun i => expandW (inputs E a q g y U V i)
  refine ⟨waeval x (keep (cut p s) (raw E U V F β)), ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hF, ← raw_eval a q g y U V F β E]
    exact cut_jet a q g y U V E (z i) (heq i) _
  · have h := map_dvd (waeval x) (cut_dvd U V F β hE hp hc hl hβ)
    rw [map_pow, waeval_X] at h
    exact h
  · have h := raw_deg U V F β E hd (zero_le_one.trans hD) hg
    refine ((h.keep _).waeval_scaled (input_degrees a q g y U V E ha hq hg)).mono ?_
    exact le_of_eq (by ring)
  · have h := raw_energy U V F β E hd.to_energy
    refine ((h.keep _).waeval_energy (fun i => WEnergy.expandW (inputs E a q g y U V i))).mono ?_
    linarith only [show 0 ≤ 2 * (A:ℝ) * (p:ℝ)^(s-1) by positivity]

#print axioms translated_derivative

end EffectiveRoth
