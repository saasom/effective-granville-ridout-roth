module

public import EffectiveGranville.Seed
import OAI.NumberTheory.ABC.Witt.Eval
import OAI.NumberTheory.ABC.Witt.WeightsBasic
import Mathlib.Tactic.Linarith

/-! Digit substitution commutes with changes of coefficient ring. -/

public section
open EffectiveRoth
namespace EffectiveGranville.Descent
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split

variable {b : Budget} {t : Target b} {a : Frame b}
variable {R : Type} [CommRing R]

theorem code_degree (i : b.Entry) :
    ((b.code i).map (Int.castRingHom R)).totalDegree ≤ b.len i := by
  rw [← deg_one_nat_iff, Budget.code, map_sum]
  apply Deg.sum
  intro j _
  rw [map_mul, map_pow, map_X, map_X]
  have h (x : b.Axis) : Deg 1 1 (X x : MvPolynomial b.Axis R) := Deg.X le_rfl
  refine ((h _).mul ((h _).pow _)).mono ?_
  rw [mul_one, add_comm]
  exact_mod_cast j.isLt

theorem g_degree (x : R) : (b.gPoly x).totalDegree ≤ b.Dg := by
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact code_degree _

theorem y_degree (x : R) : (b.yPoly x).totalDegree ≤ b.Dy := by
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact code_degree _

theorem eval_code_cast (z : b.Axis → ℤ) (i : b.Entry) :
    eval (fun x => (z x : R)) ((b.code i).map (Int.castRingHom R)) = (b.read z i : R) := by
  rw [eval_map]
  exact (eval₂_comp (Int.castRingHom R) z (b.code i)).symm

theorem eval_g (z : b.Axis → ℤ) (v : Values b) (hd : b.read z = v.val) (x : R) :
    eval (fun i => (z i : R)) (b.gPoly x) = Polynomial.aeval x (powerPoly v.g) := by
  simp only [Budget.gPoly, Budget.codeG, map_sum, map_mul, eval_C, eval_code_cast, hd]
  simp [powerPoly, Values.val, mul_comm]

theorem eval_y (z : b.Axis → ℤ) (v : Values b) (hd : b.read z = v.val) (x : R) :
    eval (fun i => (z i : R)) (b.yPoly x) = Polynomial.aeval x (powerPoly v.y) := by
  simp only [Budget.yPoly, Budget.codeY, map_sum, map_mul, eval_C, eval_code_cast, hd]
  simp [powerPoly, Values.val, mul_comm]

theorem eval_identity (l : Labels t a) (x : R) (hr : Polynomial.aeval x t.O.F = 0)
    (i : Fin a.P.σ.N) :
    let z := fun r => (l.z i r : R)
    ((t.N:R)^b.E * (t.c:R)) * eval z (b.codeA.map (Int.castRingHom R)) +
      (-((t.N:R)^b.E * x)) * eval z (b.codeQ.map (Int.castRingHom R)) =
      eval z (b.gPoly x) ^ b.E * eval z (b.yPoly x) := by
  have h : Polynomial.aeval x _ = 0 :=
    zero_dvd_iff.mp (hr ▸ map_dvd (Polynomial.aeval x) (l.eqs i).1)
  simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    algebraMap_int_eq, Int.coe_castRingHom, sub_eq_zero] at h
  dsimp only
  rw [eval_g _ _ (l.decode i), eval_y _ _ (l.decode i), ← h]
  rw [Budget.codeA, Budget.codeQ, eval_code_cast, eval_code_cast, l.decode]
  simp [Values.val]
  ring

theorem map_g {S : Type} [CommRing S] (f : R →+* S) (x : R) :
    (b.gPoly x).map f = b.gPoly (f x) := by
  simp [Budget.gPoly, map_map, show f.comp (Int.castRingHom R) = Int.castRingHom S by ext; simp]

variable {p s : ℕ} [Fact p.Prime] [NeZero s]

theorem base_frob {σ : Type} (g : MvPolynomial σ (W p s (ZMod p))) :
    W.base (expandW g) ^ (p^(s-1)) = aeval (basePow p s) (g.map W.base) := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    rw [expandW_C, W.base_map, map_C, aeval_C, ← map_pow, ZMod.pow_card_pow]
    rfl
  | add f g hf hg =>
    rw [map_add, map_add, map_add, map_add, add_pow_char_pow, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, mul_pow, hf, expandW_X, map_mul, map_X, map_mul, aeval_X]
    rfl

theorem arg_base [NeZero b.s] (i : Fin 2) :
    waeval (b.seedArgs p) ((X (i,0) : WP (Fin 2) b.s (ZMod p)) ^ (p ^ (b.s-1))) =
      b.baseCode p (b.code (.inl i)) := by
  have hmap : (W.base (p := p) (s := b.s) (R := ZMod p)).comp (Int.castRingHom _) =
      Int.castRingHom _ := by ext; simp
  rw [map_pow, waeval_X]
  change W.base (b.seedArgs p i) ^ _ = _
  fin_cases i <;> simp [Budget.seedArgs, base_frob, map_map, hmap, Budget.baseCode,
    Budget.codeA, Budget.codeQ]

end EffectiveGranville.Descent
