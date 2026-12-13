module

public import EffectiveGranville.SeedCode
public import EffectiveGranville.Scale
public import EffectiveGranville.Directions
import EffectiveGranville.Patch
import OAI.NumberTheory.ABC.Count.PullBounds
import OAI.NumberTheory.ABC.Witt.Expand
import OAI.NumberTheory.ABC.Witt.TranslateBounds
import OAI.NumberTheory.ABC.Witt.Basic
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Combine the simultaneous power seed, homogeneous elimination, and
translated derivatives. Everything takes place over the prime field. -/

open EffectiveRoth
namespace EffectiveGranville.Descent
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination
open Real MvPolynomial

variable {b : Budget} {t : Target b} {a : Frame b} {p : ℕ}
  [Fact p.Prime] [NeZero b.s]

omit [NeZero b.s] in
private theorem code_deg_bound (i : Fin 2) :
    (((b.code (.inl i)).map (Int.castRingHom (W p b.s (ZMod p)))).totalDegree : ℝ) ≤
      b.k * (1+3/(b.E:ℝ)) :=
  (Nat.cast_le.mpr (code_degree _)).trans b.aq_degree

private theorem subst_bound (u : WP (Fin 2) b.s (ZMod p))
    (hu : Deg (wt p) (2*b.A*P p b.s) u) :
    Deg (wt p) (2*b.A*((b.k:ℝ)*(1+3/(b.E:ℝ)))*P p b.s) (waeval (b.seedArgs p) u) ∧
    Deg (energy p) (2*b.A*b.s*P p b.s) (waeval (b.seedArgs p) u) := by
  let D := (b.k:ℝ)*(1+3/(b.E:ℝ))
  have hw (i : Fin 2) : WDeg (wt p) D (b.seedArgs p i) := by
    have h := ((Deg.total _).mono (code_deg_bound (b := b) (p := p) i)).expandW
    fin_cases i <;> exact h
  have he (i : Fin 2) : WEnergy (energy p) (b.seedArgs p i) := by
    fin_cases i <;> exact WEnergy.expandW _
  constructor
  · have hd : Deg (scaledWt p (fun _ => D)) (D*(2*b.A*P p b.s)) u :=
      hu.scaled (by unfold D; positivity)
    exact (hd.waeval_scaled hw).mono (le_of_eq (by unfold D; ring))
  · refine (hu.to_energy.waeval_energy he).mono ?_
    linarith [show 0 ≤ 2 * (b.A:ℝ) * P p b.s from mul_nonneg (by positivity) P_nonneg]

private theorem inverse_change {R : Type} [CommRing R] {U : R} (hu : IsUnit U) (v : R) :
    ∃ c : Matrix (Fin 2) (Fin 2) R, c * !![U,v;0,1] = 1 := by
  obtain ⟨w,rfl⟩ := hu
  refine ⟨!![↑w⁻¹,-(↑w⁻¹*v);0,1], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- A single homogeneous polynomial supplies the real jets and finite transfers
for the same derivatives and the same nonzero elimination identity. -/
public theorem raw_seed {g : Polynomial ℤ} (l : Labels t a) (hs : b.Supports)
    (hcontact : Contacts l g) (r : Directions g b.deg p b.s) (hd : 0 < b.deg) (hp : b.L < p)
    (hc : (t.c : ZMod p) ≠ 0) (hn : (t.N : ZMod p) ≠ 0)
    (x : Fin b.d → W p b.s (ZMod p)) (hr : ∀ j, Polynomial.aeval (x j) t.O.F = 0) :
    JointSeed l (fun j => W.base (x j)) := by
  classical
  let U : W p b.s (ZMod p) := (t.N : W p b.s (ZMod p))^b.E * t.c
  let V (j : Fin b.d) := -((t.N : W p b.s (ZMod p))^b.E * x j)
  have hu : IsUnit U := by
    rw [W.isUnit_iff, isUnit_iff_ne_zero]
    simp [U, hc, hn]
  choose c hcinv using fun j => inverse_change hu (V j)
  have hE : 0 < b.E := lt_of_lt_of_le (by decide) b.hE
  have he : (0:ℝ) < b.E := Nat.cast_pos.mpr hE
  obtain ⟨f,hf,hdeg,hvan⟩ := auxBound (p := p) (s := b.s) (T := 2*b.A)
    (D := 2*b.A*P p b.s) (ε := 1/(b.E:ℝ)) (by push_cast; rfl)
    (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.cast_add]; exact hs.2)
    (le_trans (by decide) b.hs) (by unfold Budget.A; omega)
    (by positivity) (by scl only [b.hE]) (Sum.elim c r.inv)
  have hreal (j : Fin b.d) :
      Low xBase (((b.E:ℝ) - 3) * b.A * P p b.s) (powX p b.E (pull (c j) f)) := by
    have h : Strong p (1/b.E) (2*b.A*P p b.s) (pull (c j) f) := hvan (.inl j)
    convert h.2 b.E hE using 1
    field_simp
    ring
  have hfinite (j : Fin b.deg) :
      Strong p (1/b.E) (2*b.A*P p b.s) (pull (r.inv j) f) := hvan (.inr j)
  obtain ⟨v,hv,R,hR,heq⟩ := homogeneous_elimination hp hs.1 f hf hdeg
  let I := derivativeIndices p f
  let φ (β : I) := waeval (b.seedArgs p) (invDeriv p β.val f)
  have dφ (β : I) := subst_bound _ ((hdeg.deg.invDeriv β.val).mono
    (sub_le_self _ (weight_nonneg (wt_nonneg p) _)))
  let D := (b.k:ℝ)*(1+3/(b.E:ℝ))
  have hD : 1 ≤ D := by scl unfold [D] only [b.hk0,b.hE]
  have hem : b.E < p := (b.hes.trans b.hsL).trans_lt hp
  have heA : (b.E+b.s)*2 ≤ b.A := by scl unfold [Budget.A] only [b.hes,b.hs]
  have hgy (j : Fin b.d) :
      (b.E:ℝ) * (b.gPoly (x j)).totalDegree + (b.yPoly (x j)).totalDegree ≤ D := by
    refine le_trans ?_ b.g_degree
    exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (g_degree _))
      (by positivity)) (Nat.cast_le.mpr (y_degree _))
  have hF (j) : f = pull !![U,V j;0,1] (pull (c j) f) := by
    rw [pull_pull, hcinv, pull_one]
  have hβ (β : I) : Finsupp.weight (wt p) β.val ≤ (p:ℝ)^(b.s-1)/4 :=
    (Finset.mem_filter.mp β.property).2
  have ha : ((b.codeA.map (Int.castRingHom (W p b.s (ZMod p)))).totalDegree:ℝ) ≤ D := by
    unfold Budget.codeA
    exact code_deg_bound 0
  have hq : ((b.codeQ.map (Int.castRingHom (W p b.s (ZMod p)))).totalDegree:ℝ) ≤ D := by
    unfold Budget.codeQ
    exact code_deg_bound 1
  have hident (j : Fin b.d) (i : Fin a.P.σ.N) :
      U * eval (l.center p i) (b.codeA.map (Int.castRingHom _)) +
      V j * eval (l.center p i) (b.codeQ.map (Int.castRingHom _)) =
      eval (l.center p i) (b.gPoly (x j)) ^ b.E * eval (l.center p i) (b.yPoly (x j)) := by
    unfold Labels.center U V
    exact eval_identity l (x j) (hr j) i
  have part (j : Fin b.d) := translated_derivative (p := p) (s := b.s) (σ := b.Axis)
    (E := b.E) (A := b.A) (le_trans (by decide) b.hE) hem heA (l.center p)
    U (V j) f (pull (c j) f) (hF j) (deg_pull _ hdeg.deg) (hreal j)
  have part2 (j : Fin b.d) := part j
    (b.codeA.map (Int.castRingHom _)) (b.codeQ.map (Int.castRingHom _))
    (b.gPoly (x j)) (b.yPoly (x j))
  have part3 (j : Fin b.d) := part2 j (hident j)
  have part4 (j : Fin b.d) := part3 j D hD ha hq (hgy j)
  have ex (j : Fin b.d) (β : I) := part4 j β.val (hβ β)
  let ψ j β := Classical.choose (ex j β)
  have hψ j β := Classical.choose_spec (ex j β)
  refine ⟨v,hv,↥I,inferInstance,fun β => R β.val,φ,ψ,?_,fun β => hR β.val,
    fun β => (dφ β).1,fun β => (dφ β).2,
    fun β => Patch.transfer l hcontact r hp hd hdeg hfinite β.val (hβ β) (dφ β).1 (dφ β).2,
    fun j β => ?_⟩
  · have h := congrArg (waeval (b.seedArgs p)) heq
    rw [map_sum, map_sum, ← Finset.sum_attach (s := derivativeIndices p f)] at h
    refine Eq.trans ?_ (h.trans ?_)
    · apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, map_mul, map_pow _ _ i.val, map_pow _ _ (b.L-i.val), arg_base, arg_base]
      simp [waeval, Budget.codeA, Budget.codeQ]
    · rw [Finset.univ_eq_attach]
      exact Finset.sum_congr rfl fun i _ => map_mul _ _ _
  · obtain ⟨hjet,hd,hw,he⟩ := hψ j β
    change _ ∣ ψ j β at hd
    rw [Nat.mul_comm ((b.E-4)*b.A), pow_mul, base_frob, map_g] at hd
    exact ⟨hjet,hd,hw,he⟩

end EffectiveGranville.Descent
