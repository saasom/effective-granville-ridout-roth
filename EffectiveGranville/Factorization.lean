module

public import EffectiveGranville.Finite
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Group the primes of a nonzero value by multiplicity. Large valuations
are compressed into powers of the group of multiplicity E. -/

noncomputable section
namespace EffectiveGranville.Descent
open Finset Real

variable {E A : ℕ}

/-- Cost of the ceiling, with denominators cleared. -/
private theorem retention (hE : 10000 ≤ E) (A e : ℕ) (he : 2 ≤ e) :
    (A : ℝ) * E * (e - (1 : ℝ)) - 3 * e * A - E ≤
      (retainedPower A E e : ℝ) * E := by
  have h : 0 < (E : ℝ) := by exact_mod_cast (show 0 < E by omega)
  let x : ℝ := 3 * e * A / E
  have hx : 0 ≤ x := by unfold x; positivity
  have hc := (Nat.ceil_lt_add_one hx).le
  have hc' : (⌈x⌉₊ : ℝ) * E ≤ 3 * e * A + (E : ℝ) := by
    calc
      _ ≤ (x + 1) * E := mul_le_mul_of_nonneg_right hc h.le
      _ = _ := by unfold x; rw [add_mul, div_mul_cancel₀ _ h.ne', one_mul]
  have hb : A * (e - 1) ≤ retainedPower A E e + ⌈x⌉₊ := by
    change A * (e - 1) ≤ A * (e - 1) - ⌈x⌉₊ + ⌈x⌉₊
    omega
  have hb' := (Nat.cast_le (α := ℝ)).mpr hb
  rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ e by omega), Nat.cast_one, Nat.cast_add] at hb'
  linarith only [hc', mul_le_mul_of_nonneg_right hb' h.le]

/-- A grouping loss of at most 3/E leaves room for the ceiling loss. -/
private theorem retained_lower (hE : 10000 ≤ E) (hA : E ≤ A) (t e c : ℕ)
    (ht : 2 ≤ t) (he : 2 ≤ e) (hct : c * e ≤ t)
    (hloss : (E : ℝ) * ((t - (1 : ℝ)) - c * (e - (1 : ℝ))) ≤ 3 * (t - (1 : ℝ))) :
    (A : ℝ) * (1 - 10 / (E : ℝ)) * (t - (1 : ℝ)) ≤
      (c : ℝ) * retainedPower A E e := by
  have h : 0 < (E : ℝ) := by exact_mod_cast (show 0 < E by omega)
  have ht' : 2 ≤ (t : ℝ) := by exact_mod_cast ht
  have he' : 2 ≤ (e : ℝ) := by exact_mod_cast he
  have hct' : (c : ℝ) * e ≤ t := by exact_mod_cast hct
  have hc : (c : ℝ) ≤ (t : ℝ) - 1 := by
    linarith only [ht', hct', mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α := ℝ) c)]
  have hcE : (c : ℝ) * E ≤ ((t : ℝ) - 1) * A :=
    mul_le_mul hc (by exact_mod_cast hA) h.le (by linarith only [ht'])
  have hce : (c : ℝ) * e ≤ 2 * ((t : ℝ) - 1) := by linarith only [ht', hct']
  have hret := mul_le_mul_of_nonneg_left (retention hE A e he) (Nat.cast_nonneg (α := ℝ) c)
  field_simp
  linarith only [hret, hcE, mul_le_mul_of_nonneg_right hloss (Nat.cast_nonneg (α := ℝ) A),
    mul_le_mul_of_nonneg_right hce (Nat.cast_nonneg (α := ℝ) A)]

private theorem compress (hE : 10000 ≤ E) (hA : E ≤ A) (t : ℕ) :
    ∃ (i : Marks E) (c : ℕ), c * multiplicity (E := E) i ≤ t ∧
      (A : ℝ) * (1 - 10 / (E : ℝ)) * (t - (1 : ℝ)) ≤
        (c : ℝ) * retainedPower A E (multiplicity (E := E) i) := by
  have hE2 : E ≤ E ^ 2 := by nlinarith
  suffices ∃ e c : ℕ, 2 ≤ e ∧ e ≤ E ^ 2 ∧ c * e ≤ t ∧
      (A : ℝ) * (1 - 10 / (E : ℝ)) * (t - (1 : ℝ)) ≤
        (c : ℝ) * retainedPower A E e by
    obtain ⟨e, c, he, hle, hct, hb⟩ := this
    refine ⟨⟨e - 2, by omega⟩, c, ?_⟩
    simpa only [multiplicity, Nat.sub_add_cancel he] using And.intro hct hb
  by_cases ht : 2 ≤ t
  · by_cases hs : t < E ^ 2
    · refine ⟨t, 1, ht, hs.le, by simp, retained_lower hE hA t t 1 ht ht (by simp) ?_⟩
      have : 2 ≤ (t : ℝ) := by exact_mod_cast ht
      rw [Nat.cast_one, one_mul, sub_self, mul_zero]
      linarith
    · have hct := Nat.div_mul_le_self t E
      refine ⟨E, t / E, by omega, hE2, hct,
        retained_lower hE hA t E (t / E) ht (by omega) hct ?_⟩
      have hmod := Nat.mod_lt t (show 0 < E by omega)
      have hrem : t ≤ E + E * (t / E) := by
        have := Nat.mod_add_div t E
        omega
      have hrem' : (t : ℝ) ≤ E + (E : ℝ) * ↑(t / E) := by exact_mod_cast hrem
      have hs' : (E : ℝ) ^ 2 ≤ t := by exact_mod_cast le_of_not_gt hs
      have hct' : (↑(t / E) : ℝ) * E ≤ t := by exact_mod_cast hct
      have hE' : 10000 ≤ (E : ℝ) := by exact_mod_cast hE
      linarith only [mul_le_mul_of_nonneg_left hrem' (Nat.cast_nonneg (α := ℝ) E),
        hs', hct', hE', Nat.cast_nonneg (α := ℝ) t]
  · refine ⟨2, 0, le_rfl, by omega, by simp, ?_⟩
    rw [Nat.cast_zero, zero_mul]
    have hE' : 10 ≤ (E : ℝ) := by exact_mod_cast (show 10 ≤ E by omega)
    have ht' : (t : ℝ) ≤ 1 := by exact_mod_cast (show t ≤ 1 by omega)
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Nat.cast_nonneg A)
        (sub_nonneg.mpr (div_le_one_of_le₀ hE' (Nat.cast_nonneg E)))) (sub_nonpos.mpr ht')

private theorem log_prime_product (n : ℕ) (f : ℕ → ℕ) :
    log ((∏ p ∈ n.primeFactors, (p : ℤ) ^ f p : ℤ) : ℝ) =
      ∑ p ∈ n.primeFactors, (f p : ℝ) * log p := by
  simp only [Int.cast_prod, Int.cast_pow, Int.cast_natCast]
  rw [log_prod]
  · simp only [log_pow]
  · intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)

private theorem log_bounds {n : ℕ} (hn : n ≠ 0) (u : ℕ → ℕ)
    (hu : ∀ p, u p ≤ A * n.factorization p)
    (hl : ∀ p, (A : ℝ) * (1 - 10 / (E : ℝ)) * (n.factorization p - (1 : ℝ)) ≤ u p) :
    let M := ∏ p ∈ n.primeFactors, (p : ℤ) ^ u p
    log (M : ℝ) ≤ A * log n ∧
      A * (1 - 10 / (E : ℝ)) * (log n - log (rad n)) ≤ log (M : ℝ) := by
  have hlog : log (n : ℝ) =
      ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p := by
    rw [← log_prime_product n n.factorization]
    have hn' : (n : ℤ) = ∏ p ∈ n.primeFactors, (p : ℤ) ^ n.factorization p := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
    rw [← hn', Int.cast_natCast]
  have hrad : log (rad n) = ∑ p ∈ n.primeFactors, log p := by
    rw [rad, Nat.cast_prod, log_prod]
    exact fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hpos (p : ℕ) (hp : p ∈ n.primeFactors) : 0 ≤ log p :=
    log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
  dsimp only
  rw [log_prime_product, hlog, hrad, ← sum_sub_distrib, mul_sum, mul_sum]
  constructor
  · refine sum_le_sum fun p hp => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu p) (hpos p hp)
  · refine sum_le_sum fun p hp => ?_
    rw [← sub_one_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hl p) (hpos p hp)

/-- A prime occurs only in its assigned group. Taking the product of all
retained parts thus gives the prime-by-prime retained valuations. -/
private theorem group_primes (hE : 10000 ≤ E) (hA : E ≤ A) {n : ℕ} (hn : n ≠ 0) :
    ∃ D : Marks E → ℤ, (∀ i, 0 < D i) ∧
      (∀ i, D i ^ multiplicity (E := E) i ∣ (n : ℤ)) ∧
      (∀ i j, i ≠ j → IsCoprime (D i) (D j)) ∧
      let M := ∏ i, D i ^ retainedPower A E (multiplicity (E := E) i)
      log (M : ℝ) ≤ A * log n ∧
        A * (1 - 10 / (E : ℝ)) * (log n - log (rad n)) ≤ log (M : ℝ) := by
  choose g c hc hl using fun p => compress hE hA (n.factorization p)
  let S := fun i => n.primeFactors.filter (fun p => g p = i)
  let D := fun i => ∏ p ∈ S i, (p : ℤ) ^ c p
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro i
    refine prod_pos fun p hp => pow_pos ?_ _
    exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
  · intro i
    have hn' : (n : ℤ) = ∏ p ∈ n.primeFactors, (p : ℤ) ^ n.factorization p := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
    unfold D
    rw [← prod_pow, hn']
    refine dvd_trans ?_ (prod_dvd_prod_of_subset (S i) n.primeFactors _ (filter_subset _ _))
    refine prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    rw [← pow_mul, ← (mem_filter.mp hp).2]
    exact pow_dvd_pow _ (hc p)
  · intro i j hij
    refine IsCoprime.prod_left fun p hp => IsCoprime.prod_right fun q hq => ?_
    obtain ⟨hp', hpi⟩ := mem_filter.mp hp
    obtain ⟨hq', hqj⟩ := mem_filter.mp hq
    have hpq : p ≠ q := fun h => hij (hpi.symm.trans ((congrArg g h).trans hqj))
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp')
      (Nat.prime_of_mem_primeFactors hq')).mpr hpq).isCoprime.pow
  · let b := fun i => retainedPower A E (multiplicity (E := E) i)
    let u := fun p => c p * b (g p)
    have hm : (∏ i, D i ^ b i) = ∏ p ∈ n.primeFactors, (p : ℤ) ^ u p := by
      rw [← prod_fiberwise n.primeFactors g (fun p => (p : ℤ) ^ u p)]
      refine prod_congr rfl fun i _ => ?_
      unfold D
      rw [← prod_pow]
      refine prod_congr rfl fun p hp => ?_
      rw [← pow_mul, show u p = c p * b i by unfold u; rw [(mem_filter.mp hp).2]]
    have hu (p : ℕ) : u p ≤ A * n.factorization p := by
      have hb : b (g p) ≤ A * multiplicity (E := E) (g p) :=
        (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      calc
        u p ≤ c p * (A * multiplicity (E := E) (g p)) := Nat.mul_le_mul_left _ hb
        _ = A * (c p * multiplicity (E := E) (g p)) := mul_left_comm _ _ _
        _ ≤ A * n.factorization p := Nat.mul_le_mul_left _ (hc p)
    have hl' (p : ℕ) :
        (A : ℝ) * (1 - 10 / (E : ℝ)) * (n.factorization p - (1 : ℝ)) ≤ u p := by
      rw [show u p = c p * b (g p) from rfl, Nat.cast_mul]
      exact hl p
    dsimp only
    rw [hm]
    exact log_bounds hn u hu hl'

private theorem small_inverse {a b : ℤ} (ha : 0 < a) (h : IsCoprime b a) :
    ∃ w : ℤ, 0 ≤ w ∧ w < a ∧ a ∣ 1 - w * b := by
  obtain ⟨x, y, hxy⟩ := h
  refine ⟨x % a, Int.emod_nonneg _ ha.ne', Int.emod_lt_of_pos _ ha, y + x / a * b, ?_⟩
  linarith only [hxy, congrArg (fun t => t * b) (Int.emod_add_mul_ediv x a)]

/-- Invert each complementary product modulo the omitted part. Subtract
the resulting sum from one and absorb the multiple of the full product. -/
private theorem bounded_bezout (P : Marks E → ℤ) (hp : ∀ i, 0 < P i)
    (hc : ∀ i j, i ≠ j → IsCoprime (P i) (P j)) :
    ∃ (w : Marks E → ℤ) (z : ℤ),
      z * (∏ i, P i) + ∑ i, w i * ∏ j ∈ univ.erase i, P j = 1 ∧
      (∀ i, |w i| ≤ ∏ j, P j) ∧ |z| ≤ E ^ 2 + (1 : ℤ) := by
  let B := fun i => ∏ j ∈ univ.erase i, P j
  let M := ∏ i, P i
  have hm : 0 < M := prod_pos fun i _ => hp i
  have hi (i : Marks E) : IsCoprime (B i) (P i) :=
    IsCoprime.prod_left fun j hj => hc j i (mem_erase.mp hj).1
  choose w hw0 hw hw_dvd using fun i => small_inverse (hp i) (hi i)
  let S := ∑ i, w i * B i
  have hd : M ∣ 1 - S := by
    refine Fintype.prod_dvd_of_coprime (fun i j hij => hc i j hij) fun i => ?_
    unfold S
    rw [← add_sum_erase _ _ (mem_univ i), ← sub_sub]
    refine dvd_sub (hw_dvd i) (dvd_sum fun j hj => dvd_mul_of_dvd_right ?_ _)
    exact dvd_prod_of_mem P (mem_erase.mpr ⟨(mem_erase.mp hj).1.symm, mem_univ _⟩)
  obtain ⟨z, hz⟩ := hd
  refine ⟨w, z, ?_, ?_, ?_⟩
  · change z * M + S = 1
    linarith only [hz]
  · intro i
    rw [abs_of_nonneg (hw0 i)]
    exact (hw i).le.trans (Int.le_of_dvd hm (dvd_prod_of_mem P (mem_univ i)))
  · have hb (i) : 0 < B i := prod_pos fun j _ => hp j
    have hs0 : 0 ≤ S := sum_nonneg fun i _ => mul_nonneg (hw0 i) (hb i).le
    have hs : S ≤ (E : ℤ)^2 * M := by
      calc
        S ≤ ∑ _i : Marks E, M := by
          refine sum_le_sum fun i _ => ?_
          exact (mul_le_mul_of_nonneg_right (hw i).le (hb i).le).trans_eq
            (mul_prod_erase _ _ (mem_univ i))
        _ = ((E ^ 2 - 1 : ℕ) : ℤ) * M := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (E ^ 2) 1) hm.le
    have hm1 : 1 ≤ M := by omega
    have hn := mul_nonneg (sq_nonneg (E : ℤ)) hm.le
    rw [abs_le]
    constructor
    · apply (mul_le_mul_iff_of_pos_right hm).mp
      linarith only [hz, hs, hm1]
    · apply (mul_le_mul_iff_of_pos_right hm).mp
      linarith only [hz, hs0, hm1, hn]

/-- Group the entire value by its prime valuations, retaining the excess
over its radical up to the prescribed relative loss. -/
public theorem exists_factors (E A : ℕ) (hE : 10000 ≤ E) (hA : E ≤ A) (v : ℤ) (hv : v ≠ 0) :
    ∃ r : Factors E A, r.Good v := by
  obtain ⟨D, hD, hd, hc, hu, hl⟩ := group_primes hE hA (Int.natAbs_ne_zero.mpr hv)
  have hd' (i : Marks E) : D i ^ multiplicity (E := E) i ∣ v :=
    dvd_trans (hd i) Int.natAbs_dvd_self
  choose Y hY using hd'
  let P := fun i => D i ^ retainedPower A E (multiplicity (E := E) i)
  have hp (i) : 0 < P i := pow_pos (hD i) _
  obtain ⟨w, z, hbez, hw, hz⟩ :=
    bounded_bezout P hp (fun i j hij => (hc i j hij).pow)
  have habs : (v.natAbs : ℝ) = |(v : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [habs] at hu hl
  refine ⟨⟨D, Y, w, z⟩, hY, hbez, ?_, ?_, ?_, hw, hz,
    prod_pos (fun i _ => hp i), hu, hl⟩
  · intro i
    exact Int.add_one_le_of_lt (hD i)
  · intro i
    have hi : D i ^ multiplicity (E := E) i ∣ v := ⟨Y i, hY i⟩
    exact dvd_trans (dvd_pow_self (D i) (by unfold multiplicity; omega)) hi
  · intro i
    have hdY : Y i ∣ v := hY i ▸ dvd_mul_left _ _
    exact Int.le_of_dvd (abs_pos.mpr hv) ((abs_dvd _ _).mpr ((dvd_abs _ _).mpr hdY))

end EffectiveGranville.Descent
