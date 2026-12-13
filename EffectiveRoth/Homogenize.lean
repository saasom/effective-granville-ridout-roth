module

public import EffectiveRoth.Interfaces
public import EffectiveRoth.Derivative
import OAI.NumberTheory.ABC.Witt.TranslateBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace EffectiveRoth
open Polynomial hiding C X aeval
open Real
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination MvPolynomial

/-! Weight projection and homogenization of the elimination identity (7). -/

section Projection
variable {σ : Type} {K : Type} [CommSemiring K] {w : σ → ℝ} {e : ℝ}
  {v : MvPolynomial σ K}

private theorem keep_weight_homog (hv : Homog w e v) (t : ℝ) :
    keep (fun m => Finsupp.weight w m = t) v = if e = t then v else 0 := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_keep]
  by_cases hm : m ∈ v.support
  · rw [hv m hm]
    split <;> simp
  · have h := MvPolynomial.notMem_support_iff.mp hm
    split_ifs <;> simp [h]

/-- Project a product with a homogeneous right factor by shifting the
weight of the left factor. This also covers a negative shifted weight. -/
private theorem keep_weight_mul (u : MvPolynomial σ K) (hv : Homog w e v) (t : ℝ) :
    keep (fun m => Finsupp.weight w m = t) (u * v) =
      keep (fun m => Finsupp.weight w m = t - e) u * v := by
  classical
  apply MvPolynomial.ext
  intro m
  rw [coeff_keep, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [coeff_keep, ite_mul, zero_mul]
  by_cases h : a.2 ∈ v.support
  · simp only [← Finset.mem_antidiagonal.mp ha, map_add, hv a.2 h, eq_sub_iff_add_eq]
  · simp [MvPolynomial.notMem_support_iff.mp h]

private theorem keep_binary (z : Fin 2 → MvPolynomial σ K)
    (hz : ∀ i, Homog w e (z i)) (he : e ≠ 0) (g : MvPolynomial (Fin 2) K) (d : ℕ) :
    keep (fun m => Finsupp.weight w m = d * e) (aeval z g) =
      ∑ m ∈ g.support with m 0 + m 1 = d, C (g.coeff m) * z 0 ^ m 0 * z 1 ^ m 1 := by
  conv_lhs => rw [g.as_sum]
  rw [map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, ← mul_assoc,
    keep_weight_homog ((((hz 0).pow (m 0)).C_mul _).mul ((hz 1).pow (m 1))), ← add_mul]
  simp only [mul_left_inj' he, ← Nat.cast_add, Nat.cast_inj]

/-- After padding with the second variable, each first exponent contributes to
exactly one coefficient. On a fixed degree slice there can be no cancellation. -/
private theorem pad_binary {d L : ℕ} (hd : d ≤ L)
    (x y : MvPolynomial σ K) (g : MvPolynomial (Fin 2) K)
    (hn : ∃ m ∈ g.support, m 0 + m 1 = d) :
    ∃ l : Fin (L+1) → K, l ≠ 0 ∧
      (∑ m ∈ g.support with m 0 + m 1 = d, C (g.coeff m) * x ^ m 0 * y ^ m 1) *
        y ^ (L-d) = ∑ i : Fin (L+1), C (l i) * x ^ i.val * y ^ (L-i.val) := by
  let S := g.support.filter fun m => m 0 + m 1 = d
  let a (j : ℕ) := ∑ m ∈ S with m 0 = j, g.coeff m
  have hb : ∀ m ∈ S, m 0 ∈ Finset.range (L+1) := by
    intro m hm
    have hm' := (Finset.mem_filter.mp hm).2
    rw [Finset.mem_range]
    omega
  refine ⟨fun i => a i.val, ?_, ?_⟩
  · obtain ⟨m, hm, heq⟩ := hn
    have hs : m ∈ S := Finset.mem_filter.mpr ⟨hm, heq⟩
    intro h
    have hzero : a (m 0) = 0 := congrFun h ⟨m 0, Finset.mem_range.mp (hb m hs)⟩
    unfold a at hzero
    have hmem : m ∈ S.filter (fun n => n 0 = m 0) := Finset.mem_filter.mpr ⟨hs, rfl⟩
    rw [Finset.sum_eq_single_of_mem m hmem] at hzero
    · exact MvPolynomial.mem_support_iff.mp hm hzero
    · intro n hn hne
      obtain ⟨hn', h0⟩ := Finset.mem_filter.mp hn
      have hn'' := (Finset.mem_filter.mp hn').2
      exact (hne (Finsupp.ext (Fin.forall_fin_two.mpr ⟨h0, by omega⟩))).elim
  · rw [Fin.sum_univ_eq_sum_range (fun j => C (a j) * x ^ j * y ^ (L-j)),
      Finset.sum_mul, ← Finset.sum_fiberwise_of_maps_to (g := fun m => m 0) hb]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold a
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨hm', hj⟩ := Finset.mem_filter.mp hm
    have hm'' := (Finset.mem_filter.mp hm').2
    rw [hj, mul_assoc _ (y ^ m 1), ← pow_add, show m 1 + (L-d) = L-j by omega]

end Projection

/-- Projection shifts each multiplier by the weight of its own derivative.
The degree allowance then increases only by the cost of the padding factor. -/
private theorem project_and_pad {p s : ℕ} [Fact p.Prime]
    {f g u : WP (Fin 2) s (ZMod p)} {D B b : ℝ}
    (hd : Homog (wt p) D f) (h : IdealRep p f B g) (t : ℝ) (hu : Deg (wt p) b u) :
    IdealRep p f (B + b) (keep (fun m => Finsupp.weight (wt p) m = t) g * u) := by
  obtain ⟨R, hR, rfl⟩ := h
  refine ⟨fun m => keep (fun n =>
      Finsupp.weight (wt p) n = t - (D - Finsupp.weight (wt p) m)) (R m) * u,
    fun m => ((hR m).keep _).mul hu, ?_⟩
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [keep_weight_mul _ (hd.invDeriv m), mul_right_comm]

/-- Equation (7) with a uniform binary form of degree L over the prime field. -/
public theorem homogeneous_elimination {p s A L : ℕ} [Fact p.Prime] [NeZero s]
    (hp : L < p) (hL : (2*(8*A+1))^(4^(s-1)) ≤ L)
    (f : WP (Fin 2) s (ZMod p)) (hf : f ≠ 0)
    (hd : Homog (wt p) (2 * A * (p : ℝ) ^ (s - 1)) f) :
    ∃ l : Fin (L+1) → ZMod p, l ≠ 0 ∧
      IdealRep p f (2 * L * (p : ℝ) ^ (s - 1))
        (∑ i : Fin (L+1), C (l i) * (X (0, 0) ^ (p^(s-1))) ^ i.val *
           (X (1, 0) ^ (p^(s-1))) ^ (L-i.val)) := by
  obtain ⟨g, hg, hdeg, hrep⟩ := eliminate hp hL f hf hd.deg
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hg
  let d := m 0 + m 1
  have hdl : d ≤ L := by
    have h : Finsupp.degree m ≤ L := (MvPolynomial.le_totalDegree hm).trans hdeg
    rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h
  let z : Fin 2 → WP (Fin 2) s (ZMod p) := fun i => X (i, 0) ^ (p^(s-1))
  have hz : ∀ i, Homog (wt p) ((p : ℝ) ^ (s-1)) (z i) := by
    intro i
    have hx : Homog (wt p) 1 (X (i, 0) : WP (Fin 2) s (ZMod p)) :=
      Homog.X (by simp [wt])
    simpa only [Nat.cast_pow, mul_one] using hx.pow (p^(s-1))
  obtain ⟨l, hl, heq⟩ := pad_binary hdl (z 0) (z 1) g ⟨m, hm, rfl⟩
  refine ⟨l, hl, ?_⟩
  have hpad : Deg (wt p) ((p : ℝ) ^ (s-1) * L) (z 1 ^ (L-d)) := by
    refine (((hz 1).pow (L-d)).deg).mono ?_
    rw [mul_comm]
    gcongr
    exact Nat.sub_le _ _
  have h := project_and_pad hd hrep (d * (p : ℝ) ^ (s-1)) hpad
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  rw [keep_binary z hz (by positivity) g d, heq,
    show (p : ℝ) ^ (s-1) * L + (p : ℝ) ^ (s-1) * L = 2 * L * (p : ℝ) ^ (s-1) by ring] at h
  exact h

end EffectiveRoth
