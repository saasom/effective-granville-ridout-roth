module

public import EffectiveRoth.Interfaces
public import EffectiveGranville.Transfer
import OAI.NumberTheory.ABC.Witt.JetBasic
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two representatives for the target jet. The short multiplier keeps all
monomials below the base exponent of t, independently of the conjugate. -/

noncomputable section
open EffectiveRoth
namespace EffectiveGranville.Descent
open Polynomial hiding X C aeval eval map_X aeval_X aeval_C
open Real
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial

namespace Nonvanishing

private def full (b : Budget) (Q : ℝ) :=
  b.Dmax * Q + (b.k + 2 : ℝ) * (2 * b.L * Q)
private def cost (b : Budget) (Q : ℝ) :=
  0 + ((b.s : ℝ) - 1) * (2 * b.L * Q)
private def short (b : Budget) (Q : ℝ) :=
  (b.cut : ℝ) * Q + (cost b Q + (Q + 2 * b.L * Q))
private def deriv (b : Budget) (Q : ℝ) :=
  2 * b.A * ((b.k : ℝ) * (1 + 3 / (b.E : ℝ))) * Q

variable {b : Budget} {Q : ℝ}

private theorem adjusted (b : Budget) (hQ : 0 ≤ Q) :
    short b Q + Q + deriv b Q ≤ ((b.M : ℝ) - b.δ + b.κ * b.B) * b.k * Q := by
  have hret : 2 * b.A * (1 + 3 / (b.E : ℝ)) + 1 ≤ (b.gap:ℝ)/b.k + b.κ * b.B := by
    simp only [Budget.κ,Budget.B,Budget.A,Nat.cast_mul,Nat.cast_pow,← mul_assoc]
    exact b.balance
  have hk : (0:ℝ) < b.k := by scl only [b.hk0]
  have hr := mul_le_mul_of_nonneg_right hret hk.le
  rw [add_mul _ (b.κ * _), div_mul_cancel₀ _ hk.ne'] at hr
  have he : (b.cut:ℝ) + b.gap = b.k * (b.M:ℝ) := by exact_mod_cast b.cut_add
  have hscale : ((b.s : ℝ) - 1) * 2 * b.L + (2 + 2 * b.L) + b.δ * b.k ≤ b.k := by
    scl unfold [Budget.δ] only [b.hsL, b.hk, b.hL0]
  unfold short cost deriv
  linarith only [mul_le_mul_of_nonneg_right hscale hQ, mul_le_mul_of_nonneg_right hr hQ,
    congrArg (· * Q) he]

private theorem full_le (b : Budget) (hQ : 0 ≤ Q) :
    full b Q + (b.L:ℝ)^50*b.k*Q ≤ (b.C : ℝ) * b.k * Q := by
  unfold full
  simp only [← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ hQ
  scl unfold [Budget.Dmax, Budget.M, Budget.C, Budget.A] only [b.hE, b.hsL, b.hL0, b.hk]

private theorem cost_le (b : Budget) (hQ : 0 ≤ Q) :
    cost b Q + (b.L:ℝ)^50 * Q ≤ b.C * Q := by
  unfold cost
  simp only [← mul_assoc, ← add_mul, zero_add]
  apply mul_le_mul_of_nonneg_right _ hQ
  scl unfold [Budget.C, Budget.A] only [b.hsL, b.hL0]

private theorem v_le (b : Budget) (hQ : 0 ≤ Q) :
    b.Dv * Q ≤ ((b.M : ℝ) - b.δ) * b.k * Q := by
  apply mul_le_mul_of_nonneg_right _ hQ
  have h : 1 ≤ b.M := by scl unfold [Budget.M] only [b.hL0]
  unfold Budget.Dv
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h]
  scl unfold [Budget.δ] only [b.hL0, b.hk0]

private theorem tw_le (b : Budget) (hQ : 0 ≤ Q) :
    (b.Dhi : ℝ) * Q + b.Dmax * Q ≤ (b.C : ℝ) * b.k * Q := by
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ hQ
  scl unfold [Budget.Dhi, Budget.Dmax, Budget.C, Budget.M] only [b.hL0, b.hk0]

private theorem t_le_short (b : Budget) (hQ : 0 ≤ Q) :
    (b.cut : ℝ) * Q ≤ short b Q := by
  have hs : 0 ≤ (b.s : ℝ) - 1 := by scl only [b.hs]
  unfold short cost
  exact le_add_of_nonneg_right (by positivity)

private theorem zero_le_cost (b : Budget) (hQ : 0 ≤ Q) : 0 ≤ cost b Q := by
  have hs : 0 ≤ (b.s : ℝ) - 1 := by scl only [b.hs]
  unfold cost
  positivity

variable {p : ℕ} [Fact p.Prime] [NeZero b.s]

private def digits (b : Budget) (i : b.Axis) : ℝ := if i.isSome then 1 else 0

omit [NeZero b.s] in
private theorem code_digits {R : Type} [CommRing R] (i : b.Entry) :
    Deg (digits b) 1 ((b.code i).map (Int.castRingHom R)) := by
  rw [Budget.code, map_sum]
  apply Deg.sum
  intro j _
  rw [map_mul, map_pow, map_X, map_X]
  have h (x : b.Axis) : Deg (digits b) (digits b x) (X x : MvPolynomial b.Axis R) :=
    Deg.X le_rfl
  exact ((h _).mul ((h _).pow _)).mono (by simp [digits])

private theorem base_deg {w : b.Axis → ℝ} {D : ℝ}
    {f : MvPolynomial b.Axis (ZMod p)} (h : Deg w D f) :
    Deg (scaledWt p w) (D * P p b.s) (aeval (basePow p b.s) f : WP b.Axis b.s (ZMod p)) := by
  rw [mul_comm]
  refine (h.scaled P_nonneg).aeval fun i => ?_
  unfold basePow
  refine (Deg.X (w := scaledWt p w) le_rfl |>.pow _).mono ?_
  simp [scaledWt, wt, P]

private theorem code_wt (i : b.Entry) :
    Deg (wt p) (b.len i * P p b.s) (b.baseCode p (b.code i)) := by
  have h := base_deg ((deg_one_nat_iff _).mpr (code_degree (R := ZMod p) i))
  exact h.mono_weight fun j => by simp [scaledWt]

private theorem code_dig (i : b.Entry) :
    Deg (scaledWt p (digits b)) (P p b.s) (b.baseCode p (b.code i)) := by
  exact (base_deg (code_digits (R := ZMod p) i)).mono (one_mul _).le

private theorem base_energy (f : MvPolynomial b.Axis (ZMod p)) :
    Deg (energy p) 0 (aeval (basePow p b.s) f : WP b.Axis b.s (ZMod p)) := by
  refine ((Deg.total f).scaled (le_refl (0 : ℝ))).aeval (x := basePow p b.s) (v := energy p)
    (fun i => ?_) |>.mono (zero_mul _).le
  unfold basePow
  refine (Deg.X (w := energy p) le_rfl |>.pow _).mono ?_
  simp [energy]

private theorem t_deg :
    Deg (wt p) ((b.Dhi : ℝ) * P p b.s) (b.baseT p) :=
  code_wt b.hiIx

private theorem scalar_deg :
    Deg (wt p) (P p b.s) (b.baseS p) :=
  (code_wt b.scalarIx).mono (by change ((1:ℕ):ℝ) * _ ≤ _; simp)

private theorem tail_deg :
    Deg (wt p) ((b.cut : ℝ) * P p b.s) (b.tail p) :=
  (homog_basePow _).deg.pow _

omit [NeZero b.s] in
private theorem arg_eq (i : Fin 2) :
    b.seedArgs p i =
      expandW ((b.code (.inl i)).map (Int.castRingHom (W p b.s (ZMod p)))) := by
  fin_cases i <;> rfl

private def mult (r : b.RowIx) (R : WP (Fin 2) b.s (ZMod p)) :=
  b.baseCode p (b.codeU r) * waeval (b.seedArgs p) R

private theorem mult_deg (r : b.RowIx) {R : WP (Fin 2) b.s (ZMod p)}
    (h : Deg (wt p) (2 * b.L * P p b.s) R) :
    Deg (wt p) (full b (P p b.s)) (mult r R) ∧
    Deg (energy p) (cost b (P p b.s)) (mult r R) ∧
    Deg (scaledWt p (digits b)) (P p b.s + 2 * b.L * P p b.s) (mult r R) := by
  refine ⟨(code_wt _).mul ?_, (base_energy _).mul ?_, (code_dig _).mul ?_⟩
  · refine (h.scaled (show 0 ≤ (b.k : ℝ) + 2 by positivity)).waeval fun i j => ?_
    rw [arg_eq]
    have hd := (deg_one_nat_iff _).mpr (code_degree (b := b) (R := W p b.s (ZMod p)) (.inl i))
    change Deg (wt p) (((b.k : ℝ) + 2) * (p : ℝ)^j.val) _
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_add]
    exact hd.expandW j
  · refine h.to_energy.waeval_energy fun i => ?_
    rw [arg_eq]
    exact WEnergy.expandW _
  · refine h.waeval_wt fun i => ?_
    rw [arg_eq]
    exact (code_digits _).expandW_scaled

open scoped Classical

private def baseWeight (b : Budget) [NeZero b.s] (i : b.Axis × Fin b.s) : ℝ :=
  if i = (none, 0) then 1 else 0

private theorem baseWeight_eq (m : b.Axis × Fin b.s →₀ ℕ) :
    Finsupp.weight (baseWeight b) m = (m (none, 0) : ℝ) := by
  rw [Finsupp.weight_apply]
  simp only [baseWeight, nsmul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finsupp.sum_ite_eq' m (none, 0) (fun _ n => (n:ℝ))]
  simp [Finsupp.mem_support_iff]
  intro h
  simp [h]

omit [Fact p.Prime] in
private theorem slot_bound (i : b.Axis × Fin b.s) :
    wt p i ≤ (baseWeight b + (energy (σ := b.Axis) (s := b.s) p + scaledWt (s := b.s) p (digits b))) i := by
  rcases i with ⟨_ | x, j⟩
  · by_cases hj : j = 0
    · subst j
      simp [baseWeight, wt, energy, scaledWt, digits]
    · have hj' : (1 : ℝ) ≤ j.val := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (show j.val ≠ 0 from fun h => hj (Fin.ext h))
      simp [baseWeight, hj, scaledWt, digits, energy]
      exact le_mul_of_one_le_left (wt_nonneg _ _) hj'
  · simp [baseWeight, scaledWt, digits, energy_nonneg]

private def cut (b : Budget) [NeZero b.s] (p : ℕ) (m : b.Axis × Fin b.s →₀ ℕ) :=
  m (none, 0) < p^(b.s-1) * b.cut

private def upper (f : WP b.Axis b.s (ZMod p)) :=
  f.divMonomial (Finsupp.single (none,0) (p^(b.s-1) * b.cut))

private theorem upper_deg {w : b.Axis × Fin b.s → ℝ} {n : ℝ}
    {f : WP b.Axis b.s (ZMod p)} (h : Deg w n f) (hw : ∀ i, 0 ≤ w i) :
    Deg w n (upper (p:=p) f) := by
  intro m hm
  let r : b.Axis × Fin b.s →₀ ℕ := Finsupp.single (none,0) (p^(b.s-1)*b.cut)
  have h' : Finsupp.weight w (r+m) ≤ n := h (r+m) (by simpa only [MvPolynomial.mem_support_iff,upper,coeff_divMonomial,r] using hm)
  rw [map_add] at h'
  exact (le_add_of_nonneg_left (weight_nonneg hw r)).trans h'

private theorem cut_dvd (f : WP b.Axis b.s (ZMod p)) :
    b.tail p * upper (p:=p) f = f - keep (cut b p) f := by
  let n := p^(b.s-1) * b.cut
  let u : b.Axis × Fin b.s →₀ ℕ := Finsupp.single (none, 0) n
  have ht : b.tail p = monomial u 1 := by
    rw [Budget.tail, basePow, ← pow_mul,
      MvPolynomial.X_pow_eq_monomial]
  have hk : keep (cut b p) f = f.modMonomial u := by
    ext m
    rw [coeff_keep]
    have hu : u ≤ m ↔ ¬cut b p m := by
      rw [Finsupp.single_le_iff, cut, not_lt]
    split
    · exact (coeff_modMonomial_of_not_le f (mt hu.mp (not_not.mpr ‹_›))).symm
    · exact (coeff_modMonomial_of_le f (hu.mpr ‹_›)).symm
  rw [ht, hk]
  exact eq_sub_iff_add_eq.mpr (f.divMonomial_add_modMonomial u)

private theorem cut_deg {f : WP b.Axis b.s (ZMod p)}
    (he : Deg (energy p) (cost b (P p b.s)) f)
    (hd : Deg (scaledWt p (digits b)) (P p b.s + 2 * b.L * P p b.s) f) :
    Deg (wt p) (short b (P p b.s)) (keep (cut b p) f) := by
  have hb : Deg (baseWeight b) ((b.cut : ℝ) * P p b.s) (keep (cut b p) f) := by
    intro m hm
    have h : cut b p m := (mem_support_keep.mp hm).2
    rw [baseWeight_eq, mul_comm _ (P p b.s), P]
    exact_mod_cast (show m (none, 0) < p^(b.s-1) * b.cut from h).le
  exact (hb.add_weight ((he.add_weight hd).keep _)).mono_weight (slot_bound (b := b))

variable {t : Target b} {a : Frame b}

private theorem pow_jet (l : Labels t a) (n : Fin a.P.σ.N) (i : b.Axis) :
    Jet (l.center p n) (P p b.s / 2) (basePow p b.s i) (C (l.z n i : ZMod p)) := by
  have hc : center (l.center p n) i = (l.z n i : ZMod p) := by
    rw [center, Labels.center, map_intCast, ZMod.pow_card_pow]
  rw [Jet, map_sub, shift_basePow, shift_C, hc, add_sub_cancel_left]
  exact (homog_basePow i).low.high (half_lt_self P_pos)

private theorem base_jet (l : Labels t a) (n : Fin a.P.σ.N)
    (f : MvPolynomial b.Axis (ZMod p)) :
    Jet (l.center p n) (P p b.s / 2) (aeval (basePow p b.s) f)
      (C (eval (fun i => (l.z n i : ZMod p)) f)) := by
  induction f using MvPolynomial.induction_on with
  | C r => rw [aeval_C, algebraMap_eq, MvPolynomial.eval_C]
  | add f g hf hg => rw [map_add, map_add, map_add]; exact hf.add hg
  | mul_X f i hf =>
    rw [map_mul, aeval_X, map_mul, MvPolynomial.eval_X, map_mul]
    exact hf.mul (pow_jet l n i)

private theorem code_jet (l : Labels t a) (n : Fin a.P.σ.N) (i : b.Entry) :
    Jet (l.center p n) (P p b.s / 2) (b.baseCode p (b.code i))
      (C ((l.data n).val i : ZMod p)) := by
  rw [← l.decode n, ← eval_code_cast]
  exact base_jet l n _

private def rowV (c : b.RowIx → ZMod p) (r : b.RowIx) :=
  ∑ i, C (c i) * b.baseCode p (b.codeV r i)

private def rowW (c : b.RowIx → ZMod p) (r : b.RowIx) :=
  ∑ i, C (c i) * b.baseCode p (b.codeW r i)

private def elimPoly (c : b.RowIx → ZMod p) :=
  ∑ i : b.RowIx, C (c i) * (b.baseCode p b.codeA)^i.val *
    (b.baseCode p b.codeQ)^(b.L-i.val)

private theorem entry_jet (l : Labels t a) (n : Fin a.P.σ.N) (r i : b.RowIx) :
    Jet (l.center p n) (P p b.s / 2)
      (b.baseT p * b.baseCode p (b.codeW r i) +
        b.baseCode p (b.codeU r) * b.baseS p * b.baseCode p b.codeA ^ i.val *
          b.baseCode p b.codeQ ^ (b.L - i.val))
      (b.baseCode p (b.codeV r i)) := by
  have hu := code_jet (p := p) l n (.inr (.inr (.inr (.inl r))))
  have hw := code_jet (p := p) l n (.inr (.inr (.inr (.inr (.inr (.inl (r,i)))))))
  have ha := code_jet (p := p) l n (.inl 0)
  have hq := code_jet (p := p) l n (.inl 1)
  have hv := code_jet (p := p) l n (.inr (.inr (.inr (.inr (.inl (r,i))))))
  refine (((code_jet l n b.hiIx).mul hw).add (((hu.mul (code_jet l n b.scalarIx)).mul (ha.pow i.val)).mul
    (hq.pow (b.L - i.val)))).trans ((Jet.of_eq ?_).trans hv.symm)
  change C ((l.data n).high : ZMod p) * C ((l.data n).w r i : ZMod p) +
    C ((l.data n).u r : ZMod p) * C ((l.data n).scalar : ZMod p) * C ((l.data n).a : ZMod p) ^ i.val *
      C ((l.data n).q : ZMod p) ^ (b.L - i.val) = C ((l.data n).v r i : ZMod p)
  rw [(l.eqs n).2 r i, add_comm]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, map_add, map_mul, map_pow]

private theorem row_jet (l : Labels t a) (c : b.RowIx → ZMod p) (r : b.RowIx)
    (n : Fin a.P.σ.N) :
    Jet (l.center p n) (P p b.s / 2)
      (b.baseT p * rowW c r + b.baseCode p (b.codeU r) * b.baseS p * elimPoly c) (rowV c r) := by
  rw [rowW, elimPoly, rowV, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Jet.sum
  intro i _
  refine (Jet.of_eq ?_).trans ((entry_jet l n r i).mul_left (C (c i)))
  ring

private theorem choose_row (l : Labels t a) (c : b.RowIx → ZMod p) (hc : c ≠ 0)
    (hv : (t.r.v.det : ZMod p) ≠ 0) :
    ∃ r, waeval (l.center p a.P.star) (rowV c r) ≠ 0 := by
  rw [Int.cast_det] at hv
  by_contra! h
  apply hc
  apply Matrix.mulVec_injective_of_det_ne_zero hv
  rw [Matrix.mulVec_zero]
  funext r
  have he (i : b.RowIx) :
      waeval (l.center p a.P.star) (b.baseCode p (b.codeV r i)) =
        (t.r.v r i : ZMod p) := by
    have hj := (code_jet (p := p) l a.P.star
      (.inr (.inr (.inr (.inr (.inl (r,i))))))).waeval (half_pos P_pos).le
    rw [waeval_C, l.data_star] at hj
    exact hj
  specialize h r
  simp only [rowV, map_sum, map_mul, waeval_C, he, Algebra.algebraMap_self_apply] at h
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, mul_comm] using h

private theorem unit_scalar (l : Labels t a) :
    waeval (l.center p a.P.star) (b.baseS p) = 1 := by
  have he := (code_jet (p:=p) l a.P.star b.scalarIx).waeval (half_pos P_pos).le
  rw [l.data_star, waeval_C, Algebra.algebraMap_self_apply] at he
  exact he.trans (show (t.r.scalar:ZMod p) = 1 by rw [t.unit,Int.cast_one])

private theorem unit_tail (l : Labels t a) (hθ : (b.θ:ZMod p) ≠ 0) :
    waeval (l.center p a.P.star) (b.tail p) ≠ 0 := by
  unfold Budget.tail
  rw [map_pow,(pow_jet l _ _).waeval (half_pos P_pos).le, waeval_C, l.star, t.base,
    Algebra.algebraMap_self_apply]
  exact pow_ne_zero _ hθ

private theorem energy_slack (b : Budget) (hQ : 0 ≤ Q) :
    2 * b.A * b.s * Q ≤ (b.L:ℝ)^50 * Q := by
  apply mul_le_mul_of_nonneg_right _ hQ
  scl unfold [Budget.A] only [b.hsL,b.hL0]

/-- A surviving derivative can be multiplied directly by the target unit. -/
private theorem surviving (l : Labels t a) (x : Fin b.d → ZMod p)
    (hθ : (b.θ : ZMod p) ≠ 0) (φ : WP b.Axis b.s (ZMod p))
    (hne : waeval (l.center p a.P.star) φ ≠ 0)
    (hf : Transfer l φ)
    (hj : ∀ j, ∃ ψ : WP b.Axis b.s (ZMod p),
      (∀ i, Jet (l.center p i) (P p b.s / 2) φ ψ) ∧ b.baseG p (x j) ^ b.B ∣ ψ ∧
      Deg (wt p) (deriv b (P p b.s)) ψ ∧ Deg (energy p) (2 * b.A * b.s * P p b.s) ψ) :
    Seed l x := by
  obtain ⟨χ,hdiv,hjet,hd,he⟩ := hf
  refine ⟨χ,hdiv,?_,?_⟩
  · rw [(hjet _).waeval (half_pos P_pos).le, map_mul, map_mul, unit_scalar, one_mul]
    exact mul_ne_zero (unit_tail l hθ) hne
  intro j
  obtain ⟨ψ,hψ,hg,hd',he'⟩ := hj j
  have hw := ((tail_deg (b:=b) (p:=p)).mono (t_le_short b P_nonneg)).mul
    (scalar_deg (b:=b) (p:=p))
  have hwe : Deg (energy p) 0 (b.tail p * b.baseS p) := by
    have ht : Deg (energy p) 0 (b.tail p) := by
      unfold Budget.tail basePow
      exact (((Deg.X (w:=energy p) le_rfl).pow _).pow _).mono (by simp [energy])
    exact (ht.mul (base_energy _)).mono (zero_add _).le
  refine ⟨0, b.tail p * b.baseS p * ψ, ?_, dvd_mul_of_dvd_right hg _,
    hd.mono ((le_add_of_nonneg_left (by unfold full; have := P_nonneg (p:=p) (s:=b.s); positivity)).trans (full_le b P_nonneg)),
    Deg.zero, (hw.mul hd').mono (adjusted b P_nonneg),
    he.mono ((le_add_of_nonneg_left (zero_le_cost b P_nonneg)).trans (cost_le b P_nonneg)),
    Deg.zero, ((hwe.mono (zero_le_cost b P_nonneg)).mul
      (he'.mono (energy_slack b P_nonneg))).mono (cost_le b P_nonneg)⟩
  intro i
  rw [zero_add, mul_assoc]
  exact (hjet i).trans ((hψ i).mul_left _ |>.mul_left _)

variable {ι : Type} [Fintype ι]

private def lowMult (r : b.RowIx) (R : WP (Fin 2) b.s (ZMod p)) :=
  keep (cut b p) (mult r R) * b.baseS p

private def high (c : b.RowIx → ZMod p) (r : b.RowIx)
    (R : ι → WP (Fin 2) b.s (ZMod p)) (φ : ι → WP b.Axis b.s (ZMod p)) :=
  b.baseT p * rowW c r + ∑ β, upper (p:=p) (mult r (R β)) * φ β

private def low (r : b.RowIx) (R : ι → WP (Fin 2) b.s (ZMod p))
    (ψ : ι → WP b.Axis b.s (ZMod p)) :=
  -(∑ β, lowMult r (R β) * ψ β)

private theorem high_jet (l : Labels t a) (c : b.RowIx → ZMod p) (r : b.RowIx)
    (R : ι → WP (Fin 2) b.s (ZMod p)) (φ χ ψ : ι → WP b.Axis b.s (ZMod p))
    (hid : elimPoly c = ∑ β, waeval (b.seedArgs p) (R β) * φ β)
    (n : Fin a.P.σ.N)
    (hχ : ∀ β, Jet (l.center p n) (P p b.s / 2) (χ β) (b.tail p * (b.baseS p * φ β)))
    (hj : ∀ β, Jet (l.center p n) (P p b.s / 2) (φ β) (ψ β)) :
    Jet (l.center p n) (P p b.s / 2) (high c r R χ) (rowV c r + low r R ψ) := by
  have hrow := row_jet l c r n
  rw [hid, Finset.mul_sum] at hrow
  have hlow : Jet (l.center p n) (P p b.s / 2) (low r R φ) (low r R ψ) :=
    (Jet.sum fun β _ => (hj β).mul_left (lowMult r (R β))).neg
  refine Jet.trans ?_ (hrow.add hlow)
  rw [high,low,add_assoc, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Jet.add (Jet.refl _)
  apply Jet.sum
  intro β _
  refine ((hχ β).mul_left _).trans (Jet.of_eq ?_)
  rw [← mul_assoc, mul_comm _ (b.tail p), cut_dvd]
  unfold lowMult mult
  ring

private theorem high_deg (c : b.RowIx → ZMod p) (r : b.RowIx)
    (R : ι → WP (Fin 2) b.s (ZMod p)) (φ : ι → WP b.Axis b.s (ZMod p))
    (hR : ∀ β, Deg (wt p) (2 * b.L * P p b.s) (R β))
    (hd : ∀ β, Deg (wt p) ((b.L:ℝ)^50*b.k*P p b.s) (φ β))
    (he : ∀ β, Deg (energy p) ((b.L:ℝ)^50*P p b.s) (φ β)) :
    Deg (wt p) ((b.C : ℝ) * b.k * P p b.s) (high c r R φ) ∧
    Deg (energy p) (b.C * P p b.s) (high c r R φ) := by
  constructor
  · refine Deg.add ((t_deg.mul ?_).mono (tw_le b P_nonneg)) (Deg.sum fun β _ => ?_)
    · exact Deg.sum fun _ _ => (code_wt _).C_mul _
    · have hw := (mult_deg r (hR β)).1
      exact ((upper_deg hw (wt_nonneg p)).mul (hd β)).mono (full_le b P_nonneg)
  · refine Deg.add (((base_energy _).mul (Deg.sum fun _ _ =>
        (base_energy _).C_mul _)).mono ?_) (Deg.sum fun β _ => ?_)
    · have h := P_nonneg (p := p) (s := b.s)
      rw [zero_add]
      positivity
    · have hw := (mult_deg r (hR β)).2.1
      exact ((upper_deg hw (energy_nonneg p)).mul (he β)).mono (cost_le b P_nonneg)

private theorem low_deg (r : b.RowIx) (R : ι → WP (Fin 2) b.s (ZMod p))
    (ψ : ι → WP b.Axis b.s (ZMod p))
    (hR : ∀ β, Deg (wt p) (2 * b.L * P p b.s) (R β))
    (hd : ∀ β, Deg (wt p) (deriv b (P p b.s)) (ψ β))
    (he : ∀ β, Deg (energy p) (2 * b.A * b.s * P p b.s) (ψ β)) :
    Deg (wt p) (((b.M : ℝ) - b.δ + b.κ * b.B) * b.k * P p b.s) (low r R ψ) ∧
    Deg (energy p) (b.C * P p b.s) (low r R ψ) := by
  constructor
  · refine Deg.neg (Deg.sum fun β _ => ?_)
    obtain ⟨_, hE, hD⟩ := mult_deg r (hR β)
    exact (((cut_deg hE hD).mul scalar_deg).mul (hd β)).mono (adjusted b P_nonneg)
  · refine Deg.neg (Deg.sum fun β _ => ?_)
    have hw := (mult_deg r (hR β)).2.1
    exact ((((hw.keep _).mul (base_energy _)).mono (add_zero _).le).mul
      ((he β).mono (energy_slack b P_nonneg))).mono (cost_le b P_nonneg)

private theorem v_deg (c : b.RowIx → ZMod p) (r : b.RowIx) :
    Deg (wt p) (((b.M : ℝ) - b.δ) * b.k * P p b.s) (rowV c r) ∧
    Deg (energy p) (b.C * P p b.s) (rowV c r) := by
  constructor
  · refine Deg.mono ?_ (v_le b P_nonneg)
    exact Deg.sum fun _ _ => (code_wt _).C_mul _
  · refine Deg.mono ?_ (mul_nonneg (Nat.cast_nonneg _) P_nonneg)
    exact Deg.sum fun _ _ => (base_energy _).C_mul _

private theorem vanishing (l : Labels t a) (x : Fin b.d → ZMod p)
    (c : b.RowIx → ZMod p) (r : b.RowIx)
    (hne : waeval (l.center p a.P.star) (rowV c r) ≠ 0)
    (R : ι → WP (Fin 2) b.s (ZMod p)) (φ : ι → WP b.Axis b.s (ZMod p))
    (ψ : Fin b.d → ι → WP b.Axis b.s (ZMod p))
    (hz : ∀ β, waeval (l.center p a.P.star) (φ β) = 0)
    (hid : elimPoly c = ∑ β, waeval (b.seedArgs p) (R β) * φ β)
    (hR : ∀ β, Deg (wt p) (2 * b.L * P p b.s) (R β))
    (hf : ∀ β, Transfer l (φ β))
    (hj : ∀ j β, (∀ i, Jet (l.center p i) (P p b.s / 2) (φ β) (ψ j β)) ∧
      b.baseG p (x j) ^ b.B ∣ ψ j β ∧ Deg (wt p) (deriv b (P p b.s)) (ψ j β) ∧
      Deg (energy p) (2 * b.A * b.s * P p b.s) (ψ j β)) :
    Seed l x := by
  choose χ hdiv hχ hd he using hf
  refine ⟨high c r R χ, dvd_add (dvd_mul_right _ _)
    (Finset.dvd_sum fun β _ => dvd_mul_of_dvd_right (hdiv β) _), ?_, ?_⟩
  · have hs := high_jet l c r R φ χ φ hid a.P.star (fun β => hχ β _) (fun _ => Jet.refl _)
    rw [hs.waeval (half_pos P_pos).le, map_add]
    simpa only [low, map_neg, map_sum, map_mul, hz, mul_zero, Finset.sum_const_zero,
      neg_zero, add_zero] using hne
  intro j
  obtain ⟨hfw, hfe⟩ := high_deg c r R χ hR hd he
  obtain ⟨hlw, hle⟩ := low_deg r R (ψ j) hR (fun β => (hj j β).2.2.1)
    (fun β => (hj j β).2.2.2)
  refine ⟨rowV c r, low r R (ψ j),
    fun i => high_jet l c r R φ χ (ψ j) hid i (fun β => hχ β i) (fun β => (hj j β).1 i),
    ?_, hfw, (v_deg c r).1, hlw, hfe, (v_deg c r).2, hle⟩
  · exact dvd_neg.mpr (Finset.dvd_sum fun β _ => dvd_mul_of_dvd_right (hj j β).2.1 _)

end Nonvanishing

open Nonvanishing

/-- A nonzero derivative, or a short row pairing nontrivially with
the elimination coefficients, gives one common high representative. -/
public theorem seed_of_raw {b : Budget} {t : Target b} {a : Frame b} {p : ℕ}
    [Fact p.Prime] [NeZero b.s]
    (l : Labels t a) (x : Fin b.d → ZMod p) (h : JointSeed l x)
    (hθ : (b.θ : ZMod p) ≠ 0) (hv : (t.r.v.det : ZMod p) ≠ 0) : Seed l x := by
  obtain ⟨c, hc, ι, inst, R, φ, ψ, hid, hR, _, _, hf, hj⟩ := h
  by_cases hz : ∀ β, waeval (l.center p a.P.star) (φ β) = 0
  · obtain ⟨r, hr⟩ := choose_row l c hc hv
    exact vanishing l x c r hr R φ ψ hz hid hR hf hj
  · obtain ⟨β, hβ⟩ := not_forall.mp hz
    exact surviving l x hθ (φ β) hβ (hf β) fun j => ⟨ψ j β, hj j β⟩

#print axioms seed_of_raw

end EffectiveGranville.Descent
