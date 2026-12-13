module

public import EffectiveGranville.LocalFactor
import OAI.NumberTheory.ABC.Witt.JetBasic
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Tactic.Linarith

/-! Projective patching by successively consuming a linear combination
of any two distinct lines. When only one line is missing we can use its
complement, with no need to divide by any polynomial. -/

noncomputable section
namespace EffectiveGranville.Descent.Patch
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
variable {b : Budget} {t : Target b} {a : Frame b} {p : ℕ} [Fact p.Prime] [NeZero b.s]
  {f : Polynomial ℤ} {l : Labels t a} {i : b.Mark} {φ : WP b.Axis b.s (ZMod p)}

@[expose] public def Bound (p : ℕ) (d : ℝ) {σ : Type} {s : ℕ} (x : WP σ s (ZMod p)) :=
  Deg (wt p) d x ∧ Deg (energy p) 0 x

section
variable {σ : Type} {s : ℕ} {x y : WP σ s (ZMod p)} {d e : ℝ}

public theorem Bound.mul (hx : Bound p d x) (hy : Bound p e y) : Bound p (d+e) (x*y) :=
  ⟨hx.1.mul hy.1,(hx.2.mul hy.2).mono (add_zero _).le⟩

public theorem Bound.pow (hx : Bound p d x) (n : ℕ) : Bound p (n*d) (x^n) :=
  ⟨hx.1.pow n,(hx.2.pow _).mono (mul_zero _).le⟩

private theorem Bound.sub (hx : Bound p d x) (hy : Bound p d y) : Bound p d (x-y) :=
  ⟨hx.1.sub hy.1,hx.2.sub hy.2⟩

private theorem Bound.scale (hx : Bound p d x) (c : ZMod p) : Bound p d (C c * x) :=
  ⟨hx.1.C_mul c,hx.2.C_mul c⟩
end

variable {d e : ℝ} {x y : WP b.Axis b.s (ZMod p)}

private theorem Clears.add (hx : Clears l i φ d x) (hy : Clears l i φ d y) :
    Clears l i φ d (x+y) := by
  obtain ⟨g,hg,dg,eg⟩ := hx
  obtain ⟨h,hh,dh,eh⟩ := hy
  refine ⟨g+h,fun n => ?_,dg.add dh,eg.add eh⟩
  rw [add_mul,mul_add]
  exact (hg n).add (hh n)

private theorem Clears.mul (hx : Clears l i φ d x) (hy : Bound p e y)
    {c : ℝ} (hc : e + d ≤ c) : Clears l i φ c (y*x) := by
  obtain ⟨g,hg,dg,eg⟩ := hx
  refine ⟨y*g,fun n => ?_,(hy.1.mul dg).mono ?_,(hy.2.mul eg).mono (zero_add _).le⟩
  · rw [mul_assoc,mul_left_comm (part _ _ _)]
    exact (hg n).mul_left _
  · rw [← add_assoc]
    exact add_le_add_left hc _

@[expose] public def cost (b : Budget) (p : ℕ) : ℝ := b.Dmax * P p b.s

public theorem base_bound (j : b.Entry) : Bound p (cost b p) (base b p j) := by
  constructor
  · have h := (deg_one_nat_iff _).mpr ((code_degree (b:=b) (R:=ZMod p) j).trans (b.len_le j))
    unfold cost
    rw [mul_comm]
    refine (h.scaled P_nonneg).aeval fun k => ?_
    unfold basePow
    refine (Deg.X (w := wt p) le_rfl |>.pow _).mono ?_
    simp [wt, P]
  · let g := (b.code j).map (Int.castRingHom (ZMod p))
    refine ((Deg.total g).scaled (le_refl (0 : ℝ))).aeval (x := basePow p b.s) (v := energy p)
      (fun k => ?_) |>.mono (zero_mul _).le
    unfold basePow
    refine (Deg.X (w := energy p) le_rfl |>.pow _).mono ?_
    simp [energy]

public theorem lin_bound : Bound p (cost b p + cost b p) (lin b p) := by
  have h (k : Fin 2) (j : Fin 3) : Bound p (cost b p + cost b p)
      (base b p (.inl k) * extra b p (.inl j)) :=
    (base_bound _).mul (base_bound _)
  exact ⟨(h 0 0).1.add (h 1 1).1,(h 0 0).2.add (h 1 1).2⟩

private theorem line_bound (r : Directions f b.deg p b.s) (k : Fin b.deg) :
    Bound p (cost b p) (line r k) := by
  have h := (base_bound (b:=b) (p:=p) (.inl 0)).scale (W.base (r.U k))
  have g := (base_bound (b:=b) (p:=p) (.inl 1)).scale (W.base (r.V k))
  exact ⟨h.1.add g.1,h.2.add g.2⟩

private theorem resolve (r : Directions f b.deg p b.s) (j k : Fin b.deg) (h : j ≠ k) :
    ∃ x y, Bound p (cost b p) x ∧ Bound p (cost b p) y ∧
      lin b p = x * line r j + y * line r k := by
  let z := W.base (r.U j) * W.base (r.V k) - W.base (r.U k) * W.base (r.V j)
  have hz : z ≠ 0 := r.indep _ _ h
  have hX : Bound p (cost b p) (extra b p (.inl 0)) := base_bound _
  have hY : Bound p (cost b p) (extra b p (.inl 1)) := base_bound _
  have hx := ((hX.scale (W.base (r.V k))).sub (hY.scale (W.base (r.U k)))).scale z⁻¹
  have hy := ((hY.scale (W.base (r.U j))).sub (hX.scale (W.base (r.V j)))).scale z⁻¹
  refine ⟨_,_,hx,hy,?_⟩
  conv_lhs => rw [← one_mul (lin b p), ← map_one (C (σ:=b.Axis × Fin b.s) (R:=ZMod p)),
    ← inv_mul_cancel₀ hz, map_mul]
  unfold lin line
  rw [show C z = C (W.base (r.U j)) * C (W.base (r.V k)) -
      C (W.base (r.U k)) * C (W.base (r.V j)) by simp [z]]
  ring

private theorem consume (r : Directions f b.deg p b.s) (hd : 0 < b.deg)
    (B : ℕ) (hB : b.deg * B < b.s^12)
    (h : ∀ j, Clears l i φ 0 ((∏ k ∈ Finset.univ.erase j, line r k)^B))
    (n : ℕ) (z : Fin b.deg → ℕ) (hz : ∀ j, z j ≤ B)
    (hzn : (∑ j, z j) + n = b.s^12) :
    Clears l i φ (n*(cost b p+cost b p) + (∑ j, z j : ℕ)*cost b p)
      (lin b p ^ n * ∏ j, line r j ^ z j) := by
  have hpos : 0 ≤ cost b p := mul_nonneg (by positivity) P_nonneg
  induction n generalizing z with
  | zero =>
    have hm := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hz j)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hm
    omega
  | succ n ih =>
    by_cases hall : ∃ j, ∀ k, k ≠ j → z k = B
    · obtain ⟨j,hj⟩ := hall
      have he : (∏ k, line r k ^ z k) =
          line r j ^ z j * (∏ k ∈ Finset.univ.erase j, line r k)^B := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),← Finset.prod_pow]
        congr 1
        exact Finset.prod_congr rfl fun k hk => by rw [hj k (Finset.mem_erase.mp hk).1]
      rw [he, ← mul_assoc]
      refine (h j).mul ((lin_bound.pow _).mul ((line_bound r j).pow _)) ?_
      simp only [add_zero]
      gcongr
      exact Finset.single_le_sum (f:=z) (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
    push Not at hall
    obtain ⟨j,_,hj⟩ := hall ⟨0,hd⟩
    obtain ⟨k,hkj,hk⟩ := hall j
    obtain ⟨x,y,hx,hy,hxy⟩ := resolve r j k (Ne.symm hkj)
    have step (m : Fin b.deg) (hm : z m ≠ B) (w : WP b.Axis b.s (ZMod p))
        (hw : Bound p (cost b p) w) :
        Clears l i φ (((n+1:ℕ):ℝ)*(cost b p+cost b p) + (∑ j, z j : ℕ)*cost b p)
          (w * (lin b p ^ n * (line r m * ∏ j, line r j ^ z j))) := by
      let z' := fun j => z j + if j = m then 1 else 0
      have hz' (j) : z' j ≤ B := by
        unfold z'
        split
        · subst j; have := hz m; omega
        · simpa using hz j
      have hsum : (∑ j, z' j) + n = b.s^12 := by
        simp only [z',Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
        omega
      have hprod : (∏ j, line r j ^ z' j) = line r m * ∏ j, line r j ^ z j := by
        simp only [z',pow_add,Finset.prod_mul_distrib]
        simp [pow_ite,mul_comm]
      rw [← hprod]
      have he : (∑ j, z' j) = (∑ j, z j)+1 := by omega
      exact (ih z' hz' hsum).mul hw (by rw [he]; push_cast; linarith)
    have hh := (step j hj x hx).add (step k hk y hy)
    rw [pow_succ,hxy]
    rw [hxy] at hh
    convert hh using 1
    ring

public theorem cover (r : Directions f b.deg p b.s) (hd : 0 < b.deg)
    (h : ∀ j, Clears l i φ 0 ((∏ k ∈ Finset.univ.erase j, line r k)^(b.s*(2*b.A)))) :
    Clears l i φ (((b.s^12:ℕ):ℝ)*(cost b p+cost b p)) (lin b p ^ (b.s^12)) := by
  have hB : b.deg * (b.s*(2*b.A)) < b.s^12 := by
    scl unfold [Budget.A] only [b.hdeg,b.hs]
  simpa only [Finset.sum_const_zero,Nat.cast_zero,zero_mul,add_zero,pow_zero,Finset.prod_const_one,mul_one] using consume r hd _ hB h (b.s^12) (fun _ => 0) (fun _ => Nat.zero_le _) (by simp)

end EffectiveGranville.Descent.Patch
