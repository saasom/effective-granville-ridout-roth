module

public import EffectiveRoth.Interfaces
public import OAI.NumberTheory.ABC.Split.Encode
import OAI.NumberTheory.ABC.Residual.HassePower
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Product jets for one group in the separation step. -/

noncomputable section
namespace EffectiveRoth
open Polynomial hiding aeval C
open Real
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial

section Degree

variable {σ K : Type*} [CommRing K] [IsDomain K]

/-- At the sum of two attained weight bounds the top parts multiply without
any contribution from lower terms. Hence division subtracts the exact bound. -/
private theorem deg_mul_iff_of_top {w : σ → ℝ} {a D : ℝ} {g : MvPolynomial σ K}
    (hg : Deg w a g) (htop : ∃ i ∈ g.support, Finsupp.weight w i = a)
    (r : MvPolynomial σ K) : Deg w D (g * r) ↔ Deg w (D - a) r := by
  classical
  refine ⟨fun h => ?_, fun hr => (hg.mul hr).mono (add_sub_cancel a D).le⟩
  by_cases hr : r = 0
  · rw [hr]
    exact Deg.zero
  obtain ⟨i, hi, hiw⟩ := htop
  obtain ⟨j, hj, hjw⟩ := r.support.exists_max_image (Finsupp.weight w)
    (MvPolynomial.support_nonempty.mpr hr)
  let b := Finsupp.weight w j
  let G := keep (fun m => Finsupp.weight w m = a) g
  let R := keep (fun m => Finsupp.weight w m = b) r
  have hG : G ≠ 0 := MvPolynomial.support_nonempty.mp
    ⟨i, mem_support_keep.mpr ⟨hi, hiw⟩⟩
  have hR : R ≠ 0 := MvPolynomial.support_nonempty.mp
    ⟨j, mem_support_keep.mpr ⟨hj, rfl⟩⟩
  obtain ⟨k, hk⟩ := MvPolynomial.support_nonempty.mpr (mul_ne_zero hG hR)
  have hG' : Homog w a G := onSupp_keep _ _
  have hR' : Homog w b R := onSupp_keep _ _
  have hkw := hG'.mul hR' k hk
  have hcoeff : (G * R).coeff k = (g * r).coeff k := by
    rw [coeff_mul_apply, coeff_mul_apply]
    refine Finset.sum_congr rfl ?_
    rintro ⟨u, v⟩ huv
    change G.coeff u * R.coeff v = g.coeff u * r.coeff v
    simp only [G, R, coeff_keep]
    by_cases hu : u ∈ g.support
    · by_cases hv : v ∈ r.support
      · rw [← Finset.mem_antidiagonal.mp huv, map_add] at hkw
        have hvw : Finsupp.weight w v ≤ b := hjw v hv
        rw [ite_eq_left (by linarith [hg u hu]), ite_eq_left (by linarith [hg u hu])]
      · simp [MvPolynomial.notMem_support_iff.mp hv]
    · simp [MvPolynomial.notMem_support_iff.mp hu]
  have hk' : k ∈ (g * r).support := MvPolynomial.mem_support_iff.mpr
    (fun heq => MvPolynomial.mem_support_iff.mp hk (hcoeff.trans heq))
  have hab : a + b ≤ D := hkw ▸ h k hk'
  intro m hm
  exact (hjw m hm).trans (le_sub_iff_add_le'.mpr hab)

/-- The total degree of every nonzero polynomial power, including exponent zero. -/
public theorem totalDegree_pow_eq {g : MvPolynomial σ K} (hg : g ≠ 0) (m : ℕ) :
    (g ^ m).totalDegree = m * g.totalDegree := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero m hg) hg, ih, Nat.succ_mul]

end Degree

section Base

variable {σ K : Type*} [CommRing K] {s p : ℕ} [NeZero s] [Fact p.Prime]

/-- Substitution on base slots is ordinary exponent expansion followed by
an injective renaming. Each resulting term has energy zero. -/
private theorem basePow_top {g : MvPolynomial σ K} (hg : g ≠ 0) :
    let f : WP σ s K := aeval (basePow p s) g
    Deg (wt p) (g.totalDegree * P p s) f ∧ Homog (energy p) 0 f ∧
      ∃ i ∈ f.support, Finsupp.weight (wt p) i = g.totalDegree * P p s := by
  classical
  let slot : σ → σ × Fin s := fun i => (i, 0)
  have hinj : Function.Injective slot := fun _ _ h => congrArg Prod.fst h
  let q := MvPolynomial.expand (p ^ (s - 1)) g
  have hq : q ≠ 0 := (MvPolynomial.expand_ne_zero (pow_pos (Fact.out : p.Prime).pos _)).mpr hg
  have heq : aeval (basePow p s) g = rename slot q := by
    unfold q
    rw [rename_eq_aeval, aeval_expand]
    rfl
  have htd : (q.totalDegree : ℝ) = g.totalDegree * P p s := by
    simp only [q, totalDegree_expand, Nat.cast_mul, Nat.cast_pow, P]
  have hw : wt p ∘ slot = (1 : σ → ℝ) := by ext; simp [slot, wt]
  have he : energy p ∘ slot = (0 : σ → ℝ) := by ext; simp [slot, energy]
  dsimp only
  rw [heq, ← htd]
  simp only [Deg, Homog, OnSupp, support_rename_of_injective hinj,
    Finset.forall_mem_image, weight_mapDomain, hw, he, weight_zero, implies_true, true_and]
  refine ⟨Deg.total q, ?_⟩
  obtain ⟨n, hn, hn'⟩ := Finset.exists_mem_eq_sup _ (MvPolynomial.support_nonempty.mpr hq)
    (fun n => Finsupp.degree n)
  refine ⟨Finsupp.mapDomain slot n, Finset.mem_image_of_mem _ hn, ?_⟩
  rw [weight_mapDomain, hw, weight_one]
  exact congrArg Nat.cast hn'.symm

variable [IsDomain K]

/-- Exact division by a nonzero polynomial on base powers subtracts its
ordinary degree times the base exponent from the Witt weight bound. -/
public theorem deg_wt_mul_basePow_iff {g : MvPolynomial σ K} (hg : g ≠ 0)
    (r : WP σ s K) (D : ℝ) :
    Deg (wt p) D (aeval (basePow p s) g * r) ↔
      Deg (wt p) (D - g.totalDegree * P p s) r := by
  obtain ⟨hw, _, ht⟩ := basePow_top (p := p) (s := s) hg
  exact deg_mul_iff_of_top hw ht r

/-- Exact division by a nonzero polynomial on base powers preserves energy. -/
public theorem deg_energy_mul_basePow_iff {g : MvPolynomial σ K} (hg : g ≠ 0)
    (r : WP σ s K) (E : ℝ) :
    Deg (energy p) E (aeval (basePow p s) g * r) ↔ Deg (energy p) E r := by
  obtain ⟨_, he, i, hi, _⟩ := basePow_top (p := p) (s := s) hg
  simpa only [sub_zero] using
    (deg_mul_iff_of_top (D := E) he.deg ⟨i, hi, he i hi⟩ r)

end Base

/-- Separate one product-jet group. Up to Taylor order `2 * J`, at least
`m - 2 * J` copies of the prescribed factor survive. The ordinary degree
budget below is for the complementary polynomial in `Encoded`. -/
public theorem encoded_power {σ : Type} [Fintype σ] {s p : ℕ} [NeZero s] [Fact p.Prime]
    (g : MvPolynomial σ (ZMod p)) (hg : g ≠ 0) (m J : ℕ) (d D E wd : ℝ)
    (f : WP σ s (ZMod p)) (hdiv : aeval (basePow p s) g ^ m ∣ f)
    (hdeg : Deg (wt p) (D * P p s) f) (hen : Deg (energy p) E f)
    (hd : d < P p s * (J + 1)) (hw : E + Fintype.card σ * P p s + P p s * (2 * J) ≤ wd) :
    Encoded p d J (g^(m-2*J)) wd (⌈D⌉₊ - (m-2*J)*g.totalDegree) (C f) := by
  rw [← map_pow] at hdiv
  obtain ⟨r, rfl⟩ := hdiv
  have hM := (deg_wt_mul_basePow_iff (pow_ne_zero m hg) r _).mp hdeg
  rw [← sub_mul] at hM
  have hE := (deg_energy_mul_basePow_iff (pow_ne_zero m hg) r _).mp hen
  let e := m - 2 * J
  have he : e ≤ m := Nat.sub_le _ _
  have hsplit : g ^ e * g ^ (m - e) = g ^ m := by rw [← pow_add, Nat.add_sub_cancel' he]
  rw [← hsplit]
  refine encoded_residual hd hM hE ?_ hw ?_
  · have hsum : (g ^ (m - e)).totalDegree + e * g.totalDegree = (g ^ m).totalDegree := by
      rw [totalDegree_pow_eq hg, totalDegree_pow_eq hg, ← add_mul, Nat.sub_add_cancel he]
    rw [← Nat.ceil_sub_natCast, ← hsum, Nat.cast_add]
    refine le_trans ?_ (Nat.le_ceil _)
    linarith only
  · intro q k hk
    rw [hsplit]
    simpa only [Finset.prod_singleton] using
      OAI.NumberTheory.ABC.Residual.dvd_hasse_prod_pow_mul {()} (fun _ => g) (fun _ => m) q k hk

end EffectiveRoth
