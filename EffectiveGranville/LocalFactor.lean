module

public import EffectiveGranville.Clear
public import EffectiveGranville.Directions
import OAI.NumberTheory.ABC.Count.PullBounds
import OAI.NumberTheory.ABC.Witt.Basic
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Tactic.Linarith

/-! Apply the localized Witt identity to each factor at the same split prime. -/

@[expose] public section
noncomputable section
namespace EffectiveGranville.Descent.Patch
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count OAI.NumberTheory.ABC.Split
open MvPolynomial

variable {b : Budget} {t : Target b} {a : Frame b}
variable {p : ℕ} [Fact p.Prime] [NeZero b.s] {f : Polynomial ℤ}

def base (b : Budget) [NeZero b.s] (p : ℕ) [Fact p.Prime] (i : b.Entry) :=
  b.baseCode p (b.code i)

def extra (b : Budget) [NeZero b.s] (p : ℕ) [Fact p.Prime] (i : b.Extra) :=
  base b p (b.extraIx i)

def lin (b : Budget) [NeZero b.s] (p : ℕ) [Fact p.Prime] :=
  base b p (.inl 0) * extra b p (.inl 0) + base b p (.inl 1) * extra b p (.inl 1)

def line (r : Directions f b.deg p b.s) (j : Fin b.deg) :=
  C (W.base (r.U j)) * base b p (.inl 0) + C (W.base (r.V j)) * base b p (.inl 1)

def part (b : Budget) [NeZero b.s] (p : ℕ) [Fact p.Prime] (i : b.Mark) :=
  extra b p (.inr (0,i)) ^ retainedPower b.A b.E (multiplicity (E := b.E) i)

def Clears (l : Labels t a) (i : b.Mark) (φ : WP b.Axis b.s (ZMod p))
    (d : ℝ) (u : WP b.Axis b.s (ZMod p)) : Prop :=
  ∃ G, (∀ j, Jet (l.center p j) (P p b.s / 2) (u * φ) (part b p i * G)) ∧
    Deg (wt p) (d + (b.L:ℝ)^20 * b.k * P p b.s) G ∧
    Deg (energy p) ((b.L:ℝ)^20 * P p b.s) G

private def entry (b : Budget) (p : ℕ) [Fact p.Prime] (i : b.Entry) :=
  (b.code i).map (Int.castRingHom (W p b.s (ZMod p)))

private def form (r : Directions f b.deg p b.s) (j : Fin b.deg) :=
  C (r.U j) * entry b p (.inl 0) + C (r.V j) * entry b p (.inl 1)

private def compl (r : Directions f b.deg p b.s) (j : Fin b.deg) :=
  ∏ k ∈ Finset.univ.erase j, form r k

private theorem entry_base (i : b.Entry) :
    W.base (expandW (entry b p i)) ^ (p^(b.s-1)) = base b p i := by
  have hmap : (W.base (p := p) (s := b.s) (R := ZMod p)).comp (Int.castRingHom _) =
      Int.castRingHom _ := by ext; simp
  rw [base_frob,entry,map_map,hmap]
  rfl

private theorem compl_base (r : Directions f b.deg p b.s) (j : Fin b.deg) :
    W.base (expandW (compl r j)) ^ (p^(b.s-1)) =
      ∏ k ∈ Finset.univ.erase j, line r k := by
  rw [compl,map_prod,map_prod,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro k _
  simp only [form,map_add,map_mul,expandW_C,W.base_map,add_pow_char_pow,mul_pow,
    entry_base,line]
  rw [← map_pow C,← map_pow C,ZMod.pow_card_pow,ZMod.pow_card_pow]

omit [NeZero b.s] in
private theorem entry_bound (i : b.Entry) :
    WDeg (wt p) ((b.L:ℝ)^5*b.k) (expandW (entry b p i)) := by
  apply Deg.expandW
  refine (Deg.total _).mono ((Nat.cast_le.mpr ((code_degree i).trans (b.len_le i))).trans ?_)
  scl unfold [Budget.Dmax, Budget.M] only [b.hL0,b.hk0]

private theorem compl_bound (r : Directions f b.deg p b.s) (j : Fin b.deg) :
    WDeg (wt p) ((b.L:ℝ)^5*b.k) (expandW (compl r j)) := by
  apply Deg.expandW
  apply (Deg.total _).mono
  have h (k : Fin b.deg) : (form r k).totalDegree ≤ b.Dmax := by
    apply (totalDegree_add _ _).trans
    refine max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_)
    all_goals rw [totalDegree_C,zero_add]; exact (code_degree _).trans (b.len_le _)
  have hh : (compl r j).totalDegree ≤ b.deg * b.Dmax := by
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Finset.card_erase_le.trans (by simp))
  refine (Nat.cast_le.mpr hh).trans ?_
  scl unfold [Budget.Dmax,Budget.M] only [b.hdeg,b.hsL,b.hL0,b.hk0]

private theorem discrepancy (l : Labels t a) (hc : Contacts l f)
    (r : Directions f b.deg p b.s) (j : Fin b.deg) (i : b.Mark) (n : Fin a.P.σ.N) :
    WLow (wt p) 1 (W.map (shift (l.center p n))
      (expandW (compl r j) *
        (W.map C (r.U j) * expandW (entry b p (.inl 0)) +
         W.map C (r.V j) * expandW (entry b p (.inl 1))) -
        expandW (entry b p (b.extraIx (.inr (0,i)))) ^ multiplicity (E:=b.E) i *
          expandW (entry b p (b.extraIx (.inr (1,i)))))) := by
  rw [← expandW_C, ← expandW_C, ← map_mul, ← map_mul, ← map_add,
    ← map_mul, ← map_pow, ← map_mul, ← map_sub]
  apply WLow.expandW_shift
  change eval _ (compl r j * form r j - _) = _
  rw [compl,Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  unfold Labels.center
  simp only [form,entry,map_sub,map_prod,map_add,map_mul,map_pow,
    eval_C,eval_code_cast,l.decode]
  change (∏ k, (r.U k * ((l.data n).a:W p b.s (ZMod p)) + r.V k * (l.data n).q)) -
    ((l.data n).factors.D i : W p b.s (ZMod p))^multiplicity (E:=b.E) i *
      (l.data n).factors.Y i = 0
  rw [r.factor,(hc n).1 i,Int.cast_mul,Int.cast_pow,sub_self]

omit [NeZero b.s] in
private theorem retain {e : ℕ} (he : 2 ≤ e) (he' : e ≤ b.s) {Q : ℝ} (hQ : 0 ≤ Q) :
    retainedPower b.A b.E e * Q + (e + (b.s:ℝ))*2*Q ≤
      (((e:ℝ)-1)/2 - 1/(b.E:ℝ)*e)*(2*b.A*Q) := by
  have hpos : (0:ℝ) < b.E := by scl only [b.hE]
  have h1 : 1 ≤ e := by omega
  have h2 : 2 ≤ (e:ℝ) := by exact_mod_cast he
  have h3 : 10000 ≤ (b.E:ℝ) := by exact_mod_cast b.hE
  have hc : ⌈3*(e:ℝ)*b.A/b.E⌉₊ ≤ b.A * (e-1) := by
    rw [Nat.ceil_le,Nat.cast_mul,Nat.cast_sub h1,Nat.cast_one,div_le_iff₀ hpos]
    have hh : 3*(e:ℝ) ≤ (e-1)*(b.E:ℝ) := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) b.A)]
  have hs : ((e:ℝ)+b.s)*2 ≤ (e:ℝ)*b.A/b.E := by
    rw [le_div_iff₀ hpos]
    scl unfold [Budget.A] only [he,he',b.hes,b.hs]
  rw [retainedPower,Nat.cast_sub hc,Nat.cast_mul,Nat.cast_sub h1,Nat.cast_one,
    ← add_mul,← mul_assoc _ (2*(b.A:ℝ))]
  apply mul_le_mul_of_nonneg_right _ hQ
  have h := Nat.le_ceil (3*(e:ℝ)*b.A/b.E)
  simp only [div_eq_mul_inv] at h hs ⊢
  linarith only [h,hs]

theorem local_factor (l : Labels t a) (hc : Contacts l f)
    (r : Directions f b.deg p b.s) (hp : b.L < p)
    {F : WP (Fin 2) b.s (ZMod p)} (hF : Homog (wt p) (2*b.A*P p b.s) F)
    (hv : ∀ j, Strong p (1/b.E) (2*b.A*P p b.s) (pull (r.inv j) F))
    (β : LocalJet.Step b.s →₀ ℕ) (hβ : Finsupp.weight (wt p) β ≤ P p b.s / 4)
    (i : b.Mark) (j : Fin b.deg) :
    Clears l i (waeval (b.seedArgs p) (invDeriv p β F)) 0
      ((∏ k ∈ Finset.univ.erase j, line r k) ^ (b.s*(2*b.A))) := by
  let e := multiplicity (E:=b.E) i
  have he : 2 ≤ e := by unfold e multiplicity; omega
  have he' : e ≤ b.s := by
    have := b.he2
    have := i.isLt
    unfold e multiplicity
    omega
  have he0 : 0 < e := by omega
  have hi : F = pull !![r.U j,r.V j;r.S j,r.T j] (pull (r.inv j) F) := by
    rw [pull_pull,r.change,pull_one]
  have hs := LocalJet.localized (r.U j) (r.V j) (r.S j) (r.T j) e
    ((he'.trans b.hsL).trans_lt hp) he0 hi hF (deg_pull _ hF.deg)
    ((hv j).2 e he0) β hβ (retain he he' P_nonneg)
    (by positivity : 0 ≤ (b.L:ℝ)^5*b.k)
    (entry_bound (.inl 0)) (entry_bound (.inl 1))
    (entry_bound (b.extraIx (.inr (0,i)))) (entry_bound (b.extraIx (.inr (1,i))))
    (compl_bound r j) (WEnergy.expandW _) (WEnergy.expandW _) (WEnergy.expandW _)
    (WEnergy.expandW _) (WEnergy.expandW _) (l.center p) (discrepancy l hc r j i)
  obtain ⟨G,hj,hw,hen⟩ := hs
  simp only [entry_base,compl_base] at hj
  refine ⟨G,hj,hw.mono ?_,hen.mono ?_⟩
  · rw [zero_add,mul_right_comm (b.s:ℝ),← mul_assoc _ (2*(b.A:ℝ)),
      ← mul_assoc _ (_ * (2*(b.A:ℝ))),← add_mul]
    apply mul_le_mul_of_nonneg_right _ P_nonneg
    scl unfold [Budget.A] only [he',b.hsL,b.hL0,b.hk0]
  · rw [← mul_assoc _ (2*(b.A:ℝ))]
    apply mul_le_mul_of_nonneg_right _ P_nonneg
    scl unfold [Budget.A] only [b.hsL,b.hL0]

end EffectiveGranville.Descent.Patch
