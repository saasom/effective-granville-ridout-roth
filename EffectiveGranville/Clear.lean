module

public import EffectiveGranville.LocalJet
public import EffectiveGranville.Transfer
import OAI.NumberTheory.ABC.Witt.TranslateBounds
import OAI.NumberTheory.ABC.Witt.JetBasic
import OAI.NumberTheory.ABC.Witt.Basic
import Mathlib.Tactic.Linarith

/-! Clearing a complementary product in the Witt ring.
The nilpotent error in a Teichmüller lift disappears at the length of the ring.
Scaling both inputs then costs a pure power of the complementary base slot. -/

noncomputable section
namespace EffectiveGranville.Descent.LocalJet
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count OAI.NumberTheory.ABC.Split
open MvPolynomial

variable {p s : ℕ} [Fact p.Prime] [NeZero s] {σ : Type}

private def order (p : ℕ) (β : Step s →₀ ℕ) := ∑ i ∈ β.support, p^i.2.val * β i

omit [Fact p.Prime] [NeZero s] in
private theorem order_eq (β : Step s →₀ ℕ) :
    (order p β : ℝ) = Finsupp.weight (wt p) β := by
  simp only [order,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Finsupp.weight_apply,
    Finsupp.sum,nsmul_eq_mul,wt,mul_comm]

omit [NeZero s] in
private theorem scale_deriv {f : WP (Fin 2) s (ZMod p)} {A : ℕ}
    (hf : Homog (wt p) (2*A*P p s) f) (β : Step s →₀ ℕ)
    (a q : W p s (WP σ s (ZMod p))) (h : WP σ s (ZMod p)) :
    h^(s * order p β) * waeval ![W.teich h ^ s * a, W.teich h ^ s * q] (invDeriv p β f) =
    (h ^ (p^(s-1)))^(s*(2*A)) * waeval ![a,q] (invDeriv p β f) := by
  have he : ![W.teich h ^ s * a, W.teich h ^ s * q] =
      fun i => W.teich (h^s) * ![a,q] i := by
    funext i
    rw [map_pow]
    fin_cases i <;> rfl
  rw [he,as_sum (invDeriv p β f),map_sum,map_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hn : order p β + order p m = 2*A*p^(s-1) := by
    have hx : Finsupp.weight (wt p) m = 2*A*P p s - Finsupp.weight (wt p) β :=
      hf.invDeriv β _ hm
    apply Nat.cast_injective (R:=ℝ)
    rw [Nat.cast_add,order_eq,order_eq,hx,add_sub_cancel,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_pow]
    rfl
  rw [waeval_monomial,waeval_monomial]
  simp only [W.slot_teich_mul,mul_pow,← pow_mul,Finsupp.prod,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,← mul_assoc]
  have H : ∑ i ∈ m.support, s * p ^ i.2.val * m i = s * order p m := by
    simp only [order,Finset.mul_sum,mul_assoc]
  rw [mul_right_comm _ (algebraMap _ _ _), ← pow_add,H, ← mul_add, hn]
  rw [show s*(2*A*p^(s-1)) = p^(s-1)*s*2*A by ring]

variable {D : ℝ} {a q g y h : W p s (WP σ s (ZMod p))}
private def adj (h : W p s (WP σ s (ZMod p))) :=
  ∑ i ∈ Finset.range s, W.teich (W.base h)^i * (W.teich (W.base h) - h)^(s-1-i)

private theorem clear (h : W p s (WP σ s (ZMod p))) :
    adj h * h = W.teich (W.base h) ^ s := by
  have hv := geom_sum₂_mul (W.teich (W.base h)) (W.teich (W.base h) - h) s
  rw [sub_sub_cancel,W.pow_s_eq_zero (x:=W.teich (W.base h) - h) (by simp),sub_zero] at hv
  exact hv

private theorem adj_degree (hd : 0 ≤ D) (hh : WDeg (wt p) D h) :
    WDeg (wt p) ((s:ℝ)*D) (adj h) := by
  have hx : WDeg (wt p) D (W.teich (W.base h) : W p s _) := WDeg.teich hh.slot_zero
  apply WDeg.sum
  intro i hi
  refine ((hx.pow i).mul ((hx.sub hh).pow _)).mono ?_
  rw [← add_mul,← Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by have := Finset.mem_range.mp hi; omega)) hd

private theorem base_energy (hh : WEnergy (energy p) h) : Deg (energy p) 0 (W.base h) := by
  simpa only [W.base_apply,Fin.val_zero,Nat.cast_zero,zero_mul] using hh 0

private theorem adj_energy (hh : WEnergy (energy p) h) : WEnergy (energy p) (adj h) := by
  have hx : WEnergy (energy p) (W.teich (W.base h) : W p s _) :=
    WEnergy.of_deg_zero (WDeg.teich (base_energy hh))
  exact WEnergy.sum fun _ _ => (hx.pow _).mul ((hx.sub hh).pow _)

private def scaled (h : W p s (WP σ s (ZMod p))) : W p s (WP σ s (ZMod p)) := W.teich (W.base h)^s

private theorem scaled_deg (hh : WDeg (wt p) D h) :
    WDeg (wt p) ((s:ℝ)*D) (scaled h) :=
  (WDeg.teich hh.slot_zero).pow _

private theorem scaled_energy (hh : WEnergy (energy p) h) :
    WEnergy (energy p) (scaled h) :=
  (WEnergy.of_deg_zero (WDeg.teich (base_energy hh))).pow _

variable (U V S T : W p s (ZMod p)) (e : ℕ)
private def tuple (a q g y h : W p s (WP σ s (ZMod p))) :=
  inputs e (scaled h*a) (scaled h*q) g (adj h*y) U V S T

private theorem tuple_deg (hd : 0 ≤ D)
    (ha : WDeg (wt p) D a) (hq : WDeg (wt p) D q) (hg : WDeg (wt p) D g)
    (hy : WDeg (wt p) D y) (hh : WDeg (wt p) D h) (i : Axis) :
    WDeg (wt p) (((e:ℝ)+s+1)*D) (tuple U V S T e a q g y h i) := by
  have hc (W' : W p s (ZMod p)) {z : W p s (WP σ s (ZMod p))} (hz : WDeg (wt p) D z) :
      WDeg (wt p) (((e:ℝ)+s+1)*D) (W.map C W' * (scaled h*z)) :=
    (WDeg.map_C.mul ((scaled_deg hh).mul hz)).mono (by nlinarith [(Nat.cast_nonneg (α:=ℝ) e)])
  cases i with
  | G => exact hg.mono (le_mul_of_one_le_left hd (by linarith [Nat.cast_nonneg (α:=ℝ) s,Nat.cast_nonneg (α:=ℝ) e]))
  | Y => exact ((adj_degree hd hh).mul hy).mono (by nlinarith [(Nat.cast_nonneg (α:=ℝ) e)])
  | Q => exact (hc S ha).add (hc T hq)
  | Δ =>
    exact ((hc U ha).add (hc V hq)).sub
      (((hg.pow _).mul ((adj_degree hd hh).mul hy)).mono (le_of_eq (by ring)))

private theorem tuple_energy (ha : WEnergy (energy p) a) (hq : WEnergy (energy p) q)
    (hg : WEnergy (energy p) g) (hy : WEnergy (energy p) y) (hh : WEnergy (energy p) h) (i : Axis) :
    WEnergy (energy p) (tuple U V S T e a q g y h i) := by
  have hc (W' : W p s (ZMod p)) {z : W p s (WP σ s (ZMod p))} (hz : WEnergy (energy p) z) :
      WEnergy (energy p) (W.map C W' * (scaled h*z)) :=
    WEnergy.map_C.mul ((scaled_energy hh).mul hz)
  cases i with
  | G => exact hg
  | Y => exact (adj_energy hh).mul hy
  | Q => exact (hc S ha).add (hc T hq)
  | Δ => exact ((hc U ha).add (hc V hq)).sub ((hg.pow _).mul ((adj_energy hh).mul hy))

/-- Localized at a complementary product H, write H L = G^e Y at the centers.
The output uses no inverse and remains valid at centers where H vanishes. -/
public theorem localized {A r : ℕ} (hp : e < p) (he : 0 < e)
    {f F : WP (Fin 2) s (ZMod p)}
    (hF : f = pull !![U,V;S,T] F)
    (hf : Homog (wt p) (2*A*P p s) f) (hdF : Deg (wt p) (2*A*P p s) F)
    {B : ℝ} (hl : Low xBase B (powX p e F))
    (β : Step s →₀ ℕ) (hβ : Finsupp.weight (wt p) β ≤ P p s / 4)
    (hr : r * P p s + (e + (s:ℝ))*2*P p s ≤ B)
    (hd : 0 ≤ D) (ha : WDeg (wt p) D a) (hq : WDeg (wt p) D q) (hg : WDeg (wt p) D g)
    (hy : WDeg (wt p) D y) (hh : WDeg (wt p) D h)
    (ha' : WEnergy (energy p) a) (hq' : WEnergy (energy p) q)
    (hg' : WEnergy (energy p) g) (hy' : WEnergy (energy p) y) (hh' : WEnergy (energy p) h)
    {I : Type} (z : I → σ → W p s (ZMod p))
    (heq : ∀ i, WLow (wt p) 1 (W.map (shift (z i))
      (h * (W.map C U * a + W.map C V * q) - g ^ e * y))) :
    ∃ G' : WP σ s (ZMod p),
      (∀ i, Jet (z i) (P p s / 2)
        ((W.base h ^ (p^(s-1)))^(s*(2*A)) * waeval ![a,q] (invDeriv p β f))
        ((W.base g ^ (p^(s-1)))^r * G')) ∧
      Deg (wt p) (s*P p s*D + (((e:ℝ)+s+1)*D)*(((e:ℝ)+1)*(2*A*P p s))) G' ∧
      Deg (energy p) (((s:ℝ)-1)*(2*A*P p s)) G' := by
  obtain ⟨v,hv,hdeg,hen⟩ := split_off U V S T F β hp he hl hβ hr hdF
  let Z := tuple U V S T e a q g y h
  refine ⟨W.base h^(s*order p β) * waeval Z v, ?_, ?_, ?_⟩
  · intro i
    have hΔ : WLow (wt p) 1 (W.map (shift (z i))
        (W.map C U * (scaled h*a) + W.map C V * (scaled h*q) - g ^ e * (adj h*y))) := by
      rw [show W.map C U * (scaled h*a) + W.map C V * (scaled h*q) - g ^ e * (adj h*y) =
          adj h * (h * (W.map C U * a + W.map C V * q) - g ^ e * y) by
            unfold scaled; rw [← clear]; ring, map_mul]
      exact ((WLow.any (wt_nonneg _)).mul (heq i)).mono (zero_add _).ge
    have hj := cut_jet (scaled h*a) (scaled h*q) g (adj h*y) U V S T e (z i) hΔ
      (raw e U V S T F β)
    rw [raw_eval,← hF,hv,map_mul,map_pow,waeval_X,Nat.mul_comm r,pow_mul] at hj
    rw [← scale_deriv hf β a q, mul_left_comm ((W.base g ^ _) ^ r)]
    exact hj.mul_left _
  · refine Deg.mul ((hh.slot_zero.pow _).mono ?_) ?_
    · rw [Nat.cast_mul,order_eq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hβ.trans (by have := P_nonneg (p:=p) (s:=s); linarith)) (by positivity)) hd
    · exact (hdeg.scaled (show 0 ≤ ((e:ℝ)+s+1)*D by positivity)).waeval
        (fun i => tuple_deg U V S T e hd ha hq hg hy hh i)
  · have hw : Deg (energy p) 0 (W.base h^(s*order p β)) :=
      ((base_energy hh').pow _).mono (mul_zero _).le
    exact (hw.mul (hen.waeval_energy (tuple_energy U V S T e ha' hq' hg' hy' hh'))).mono
      (zero_add _).le

end EffectiveGranville.Descent.LocalJet
