module

public import EffectiveGranville.Trace
public import EffectiveGranville.Translation

/-! The arithmetic congruence for the difference of probes, with a
different weight polynomial at every helper. -/

open EffectiveRoth
namespace EffectiveGranville.Descent
open MvPolynomial
variable {b : Budget} {t : Target b} {a : Frame b} {T : ℕ}

private theorem sum_congr_mod {ι : Type} [Fintype ι] {m : ℤ} {f g : ι → ℤ}
    (h : ∀ i, f i ≡ g i [ZMOD m]) : (∑ i, f i) ≡ (∑ i, g i) [ZMOD m] := by
  rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i _ => (h i).dvd

private theorem simulate (u : TraceBasis t T) (m : ℤ) (z : b.Axis → ℤ)
    (v w : Fin b.d → ℤ) (hw : ∀ j, v j ≡ w j [ZMOD m])
    (M : Matrix (b.FullCol T) (b.Col T) ℤ)
    (hM : ∀ (F : MvPolynomial b.Axis ℤ) (k : b.Col T), m ∣
      (∑ r : b.FullCol T, (translate z F).coeff r.val * M r k) -
      (translate t.z F).coeff k.val) (r : b.Row T) (k : b.Col T) :
    m ∣ u.helper w z M r k - (u.target v false r k - u.target v true r k) := by
  have hs (F : MvPolynomial b.Axis ℤ) :
      (translate t.z F).coeff k.val ≡
        (∑ j : b.FullCol T, (translate z F).coeff j.val * M j k) [ZMOD m] :=
    Int.modEq_iff_dvd.mpr (hM F k)
  apply Int.modEq_iff_dvd.mp
  rcases r with I | ⟨r,I⟩
  · simp only [TraceBasis.helper,TraceBasis.target,TraceBasis.stack,Matrix.submatrix_apply,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.of_apply,id_eq, Sum.elim_inl,
      Bool.false_eq_true, ite_false, ite_true, zero_sub, neg_mul, Finset.sum_neg_distrib,
      mul_assoc, ← Finset.mul_sum]
    have ht : u.total v ≡ u.total w [ZMOD m] :=
      sum_congr_mod (fun i => (hw i).mul_right (u.mass i))
    exact (ht.mul (hs (b.highPoly T I))).neg
  · simp only [TraceBasis.helper,TraceBasis.target,TraceBasis.stack,Matrix.submatrix_apply,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.of_apply,id_eq, Sum.elim_inr,
      Bool.false_eq_true, ite_false, ite_true, sub_zero, TraceBasis.low,
      Budget.restrictCol, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm (s := Finset.univ (α := b.FullCol T))]
    simp only [← Finset.mul_sum]
    exact sum_congr_mod fun i => (hw i).mul (hs (u.row r I i))

public theorem simulations (l : Labels t a) (u : TraceBasis t T) (v : Fin b.d → ℤ) :
    ∃ (w : Fin a.P.σ.N → Fin b.d → ℤ)
      (M : Fin a.P.σ.N → Matrix (b.FullCol T) (b.Col T) ℤ),
      (∀ i n, |w i n| ≤ (a.P.prime i : ℤ)^(a.P.prec T)) ∧
      (∀ i r k, |M i r k| ≤ (a.P.prime i : ℤ)^(a.P.prec T)) ∧
      ∀ i, i ≠ a.P.star → ∀ r k, (a.P.prime i : ℤ)^(a.P.prec T) ∣
        (u.probes l v w M i false r k - u.probes l v w M i true r k) -
          (u.probes l v w M a.P.star false r k - u.probes l v w M a.P.star true r k) := by
  let m (i) := (a.P.prime i : ℤ)^(a.P.prec T)
  let w (i) (n) := v n % m i
  choose M hM htrans using translation_matrix l T
  refine ⟨w,M,?_,hM,?_⟩
  · intro i n
    have hm : 0 < m i := pow_pos (Int.natCast_pos.mpr (a.primes i).pos) _
    rw [show w i n = v n % m i from rfl, abs_of_nonneg (Int.emod_nonneg _ hm.ne')]
    exact (Int.emod_lt_of_pos _ hm).le
  · intro i hi r k
    simp only [TraceBasis.probes, ite_eq_right hi, ite_true, Bool.false_eq_true,
      ite_false, Matrix.zero_apply, sub_zero]
    exact simulate u (m i) (l.z i) v (w i) (fun j => (Int.mod_modEq _ _).symm)
      (M i) (htrans i) r k

end EffectiveGranville.Descent
