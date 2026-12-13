module

public import EffectiveGranville.Cover
import OAI.NumberTheory.ABC.Witt.JetBasic
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Tactic.Linarith

/-! The complementary Bézout identity at the centers. The helper scalar
may vanish. No step cancels it, even at the level of jets. -/

noncomputable section
namespace EffectiveGranville.Descent.Patch
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count OAI.NumberTheory.ABC.Split MvPolynomial
variable {b : Budget} {t : Target b} {a : Frame b}
  {p : ℕ} [Fact p.Prime] [NeZero b.s] {f : Polynomial ℤ}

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

private def bez (b : Budget) [NeZero b.s] (p : ℕ) [Fact p.Prime] :=
  extra b p (.inl 2) * ∏ i, part b p i +
    ∑ i, extra b p (.inr (2,i)) * ∏ j ∈ Finset.univ.erase i, part b p j

private theorem part_jet (l : Labels t a) (n : Fin a.P.σ.N) (s : Finset b.Mark) :
    Jet (l.center p n) (P p b.s / 2) (∏ i ∈ s, part b p i)
      (C ((∏ i ∈ s, (l.data n).factors.part i : ℤ) : ZMod p)) := by
  rw [Int.cast_prod,map_prod]
  apply Jet.prod
  intro i _
  rw [Factors.part,Int.cast_pow,map_pow]
  exact (code_jet l n (b.extraIx (.inr (0,i)))).pow _

private theorem scalar_jet (l : Labels t a) (hc : Contacts l f) (n : Fin a.P.σ.N) :
    Jet (l.center p n) (P p b.s / 2) (b.baseS p)
      (lin b p ^ (b.s^12) * bez b p) := by
  refine (code_jet (p:=p) l n b.scalarIx).trans (Jet.symm ?_)
  change Jet _ _ _ (C ((l.data n).scalar : ZMod p))
  rw [(hc n).2.1,Int.cast_mul,Int.cast_pow,map_mul,map_pow]
  refine Jet.mul (Jet.pow ?_ _) ?_
  · rw [Values.linear,Int.cast_add,Int.cast_mul,Int.cast_mul,map_add,map_mul,map_mul]
    exact ((code_jet l n (.inl 0)).mul (code_jet l n (b.extraIx (.inl 0)))).add
      ((code_jet l n (.inl 1)).mul (code_jet l n (b.extraIx (.inl 1))))
  · rw [Factors.bez,Int.cast_add,Int.cast_mul,Int.cast_sum,map_add,map_mul,map_sum]
    refine Jet.add ((code_jet l n (b.extraIx (.inl 2))).mul (part_jet l n Finset.univ)) ?_
    apply Jet.sum
    intro i _
    rw [Int.cast_mul,map_mul]
    exact (code_jet l n (b.extraIx (.inr (2,i)))).mul (part_jet l n _)

private theorem high_jet (l : Labels t a) (hc : Contacts l f) (n : Fin a.P.σ.N) :
    Jet (l.center p n) (P p b.s / 2) (b.baseT p)
      (b.tail p * ∏ i, part b p i) := by
  refine (code_jet (p:=p) l n b.hiIx).trans (Jet.symm ?_)
  change Jet _ _ _ (C ((l.data n).high : ZMod p))
  rw [(hc n).2.2,Int.cast_mul,Int.cast_pow,map_mul,map_pow]
  exact ((pow_jet l n none).pow _).mul (part_jet l n _)

private def recombine (u : WP b.Axis b.s (ZMod p)) (G : b.Mark → WP b.Axis b.s (ZMod p)) :=
  extra b p (.inl 2) * u + ∑ i, extra b p (.inr (2,i)) * G i

private theorem combine_jet (l : Labels t a) (hc : Contacts l f) (n : Fin a.P.σ.N)
    (φ : WP b.Axis b.s (ZMod p)) (G : b.Mark → WP b.Axis b.s (ZMod p))
    (hg : ∀ i, Jet (l.center p n) (P p b.s / 2) (lin b p^(b.s^12)*φ) (part b p i * G i)) :
    Jet (l.center p n) (P p b.s / 2)
      (b.baseT p * recombine (lin b p^(b.s^12)*φ) G) (b.tail p * (b.baseS p * φ)) := by
  refine ((high_jet l hc n).mul_right _).trans ?_
  refine Jet.trans ?_ (((scalar_jet l hc n).mul_right φ).mul_left _).symm
  rw [mul_assoc]
  apply Jet.mul_left
  rw [mul_comm (lin b p ^ _) (bez b p),mul_assoc (bez b p)]
  unfold recombine bez
  rw [mul_add,add_mul,Finset.mul_sum,Finset.sum_mul]
  refine Jet.add (Jet.of_eq (by ring)) (Jet.sum fun i _ => ?_)
  have h := (hg i).symm.mul_left
    (extra b p (.inr (2,i)) * ∏ j ∈ Finset.univ.erase i, part b p j)
  refine Jet.trans (Jet.of_eq ?_) h
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  ring

private theorem patched (l : Labels t a) (hc : Contacts l f)
    (φ : WP b.Axis b.s (ZMod p))
    (hw : Deg (wt p) (2*b.A*((b.k:ℝ)*(1+3/(b.E:ℝ)))*P p b.s) φ)
    (hen : Deg (energy p) (2*b.A*b.s*P p b.s) φ)
    (h : ∀ i, Clears l i φ (((b.s^12:ℕ):ℝ)*(cost b p+cost b p)) (lin b p ^ (b.s^12))) :
    Transfer l φ := by
  unfold Clears at h
  choose G hj hg he using h
  have h0 : 2*b.A*((b.k:ℝ)*(1+3/(b.E:ℝ))) ≤ (b.L:ℝ)^20*b.k := by
    scl unfold [Budget.A] only [b.hL0,b.hsL,b.hE,b.hk0]
  have h1 : 2*b.A*(b.s:ℝ) ≤ (b.L:ℝ)^20 := by
    scl unfold [Budget.A] only [b.hL0,b.hsL]
  have h2 : cost b p + (cost b p + (((b.s^12:ℕ):ℝ)*(cost b p+cost b p) +
      (b.L:ℝ)^20*b.k*P p b.s)) ≤ (b.L:ℝ)^50*b.k*P p b.s := by
    unfold cost
    simp only [← add_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ P_nonneg
    scl unfold [Budget.Dmax,Budget.M] only [b.hL0,b.hsL,b.hk0]
  let u := lin b p ^ (b.s^12) * φ
  have hz : Bound p (cost b p) (extra b p (.inl 2)) := base_bound _
  have ht : Bound p (cost b p) (b.baseT p) := base_bound b.hiIx
  have hwi (i : b.Mark) : Bound p (cost b p) (extra b p (.inr (2,i))) := base_bound _
  have hl := (lin_bound (b:=b) (p:=p)).pow (b.s^12)
  refine ⟨b.baseT p * recombine u G, dvd_mul_right _ _, fun n =>
    combine_jet l hc n φ G (fun i => hj i n), ?_,?_⟩
  · refine (ht.1.mul (Deg.add (hz.1.mul (hl.1.mul
      (hw.mono (mul_le_mul_of_nonneg_right h0 P_nonneg)))) ?_)).mono h2
    exact Deg.sum fun i _ => (hwi i).1.mul (hg i)
  · have heu : Deg (energy p) ((b.L:ℝ)^20*P p b.s) u :=
      (hl.2.mul (hen.mono (mul_le_mul_of_nonneg_right h1 P_nonneg))).mono (zero_add _).le
    refine (ht.2.mul (Deg.add (hz.2.mul heu) (Deg.sum fun i _ =>
      (hwi i).2.mul (he i)))).mono ?_
    rw [zero_add,zero_add]
    apply mul_le_mul_of_nonneg_right _ P_nonneg
    scl only [b.hL0]

/-- A representative divisible by the high digit for every seed derivative. -/
public theorem transfer (l : Labels t a) (hc : Contacts l f)
    (r : Directions f b.deg p b.s) (hp : b.L < p) (hd : 0 < b.deg)
    {F : WP (Fin 2) b.s (ZMod p)} (hF : Homog (wt p) (2*b.A*P p b.s) F)
    (hv : ∀ j, Strong p (1/b.E) (2*b.A*P p b.s) (pull (r.inv j) F))
    (β : LocalJet.Step b.s →₀ ℕ) (hβ : Finsupp.weight (wt p) β ≤ P p b.s / 4)
    (hw : Deg (wt p) (2*b.A*((b.k:ℝ)*(1+3/(b.E:ℝ)))*P p b.s) (waeval (b.seedArgs p) (invDeriv p β F)))
    (hen : Deg (energy p) (2*b.A*b.s*P p b.s) (waeval (b.seedArgs p) (invDeriv p β F))) :
    Transfer l (waeval (b.seedArgs p) (invDeriv p β F)) :=
  patched l hc _ hw hen fun i => cover r hd (local_factor l hc r hp hF hv β hβ i)

end EffectiveGranville.Descent.Patch
