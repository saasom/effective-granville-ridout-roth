module

public import EffectiveRoth.Window
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-! A family of helper primes avoiding the prescribed nonzero form value. -/

namespace EffectiveGranville.Descent
open Real Finset EffectiveRoth.Bounds

-- The Bertrand construction of EffectiveRoth.Window, with room for twice the family.
private theorem bertrand_log (x : ℝ) (hx : 0 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < log p ∧ log p ≤ x + 2 := by
  obtain ⟨p, hp, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈exp x⌉₊
    (Nat.ceil_pos.mpr (exp_pos _)).ne'
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  refine ⟨p, hp, (lt_log_iff_exp_lt hp').mpr ((Nat.le_ceil _).trans_lt (by exact_mod_cast hl)),
    (log_le_iff_le_exp hp').mpr ?_⟩
  have h2 : 4 ≤ exp 2 := by
    rw [show (2:ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [exp_one_gt_d9]
  rw [exp_add]
  have hp2 : (p:ℝ) ≤ 2 * ⌈exp x⌉₊ := by exact_mod_cast hu
  nlinarith [Nat.ceil_lt_add_one (exp_pos x).le, one_le_exp hx]

private theorem double_family (x : ℝ) (hx : 1 ≤ x) (Y : ℝ) (hY : exp (1600 * x) ≤ Y)
    (N : ℕ) (hN : N = ⌈exp (1000 * x)⌉₊) :
    ∃ p : Fin (2*N) → ℕ, (∀ i, (p i).Prime) ∧ Function.Injective p ∧
      (∀ i, Y ≤ log (p i)) ∧ (∀ i, log (p i) ≤ exp x * Y) := by
  have hy := (exp_pos _).trans_le hY
  choose p hp hl hu using fun i : Fin (2*N) =>
    bertrand_log (Y + 2 * i.val) (by positivity)
  have hmono : StrictMono p := by
    intro i j hij
    have hv : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have hlt : log (p i) < log (p j) := by linarith [hu i, hl j]
    by_contra! hge
    exact hlt.not_ge (log_le_log (Nat.cast_pos.mpr (hp j).pos) (by exact_mod_cast hge))
  refine ⟨p, hp, hmono.injective, fun i => ?_, fun i => ?_⟩
  · linarith [hl i, Nat.cast_nonneg (α := ℝ) i.val]
  · have hv : (i.val : ℝ) + 1 ≤ 2 * (N:ℝ) := by exact_mod_cast i.isLt
    have hn : (N : ℝ) < exp (1000*x)+1 := hN ▸ Nat.ceil_lt_add_one (exp_pos _).le
    have h4 : 8 ≤ exp (600*x) := by linarith [add_one_le_exp (600*x)]
    have hs : exp (1000*x) * exp (600*x) ≤ Y := by
      rw [← exp_add, show 1000*x+600*x = 1600*x by ring]
      exact hY
    have h1 : 1 ≤ exp (1000*x) := one_le_exp (by linarith)
    have h2 : 2 ≤ exp x := by linarith [add_one_le_exp x]
    nlinarith [hu i]

private theorem count_divisors (v : ℤ) (hv : v ≠ 0) (Y : ℝ) (s : Finset ℕ)
    (hp : ∀ p ∈ s, p.Prime) (hl : ∀ p ∈ s, Y ≤ log p)
    (hd : ∀ p ∈ s, (p:ℤ) ∣ v) :
    (s.card:ℝ) * Y ≤ log |(v:ℝ)| := by
  have hsub : s ⊆ v.natAbs.primeFactors := fun p h =>
    Nat.mem_primeFactors.mpr ⟨hp p h, Int.natCast_dvd.mp (hd p h), Int.natAbs_ne_zero.mpr hv⟩
  have hdvd : (∏ p ∈ s, p) ∣ v.natAbs :=
    (prod_dvd_prod_of_subset _ _ (fun p => p) hsub).trans (Nat.prod_primeFactors_dvd _)
  have hpos : 0 < ∏ p ∈ s, p := prod_pos fun p h => (hp p h).pos
  calc
    _ = ∑ _p ∈ s, Y := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ s, log p := sum_le_sum hl
    _ = log ((∏ p ∈ s, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, log_prod (fun p h => Nat.cast_ne_zero.mpr (hp p h).ne_zero)]
    _ ≤ log (v.natAbs : ℝ) := log_le_log (Nat.cast_pos.mpr hpos)
      (Nat.cast_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hv) hdvd))
    _ = _ := by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private theorem avoiding (x : ℝ) (hx : 1 ≤ x) (Y : ℝ) (hY : exp (1600*x) ≤ Y)
    (N : ℕ) (hN : N = ⌈exp (1000*x)⌉₊)
    (v : ℤ) (hv : v ≠ 0) (hsize : log |(v:ℝ)| < N*Y) :
    ∃ p : Fin N → ℕ, (∀ i, (p i).Prime) ∧ Function.Injective p ∧
      (∀ i, Y ≤ log (p i)) ∧ (∀ i, log (p i) ≤ exp x * Y) ∧
      (∀ i, ¬ (p i : ℤ) ∣ v) := by
  obtain ⟨p,hp,hi,hl,hu⟩ := double_family x hx Y hY N hN
  let s := univ.image p
  have hall (q : ℕ) (hq : q ∈ s) : q.Prime ∧ Y ≤ log q ∧ log q ≤ exp x * Y := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact ⟨hp i, hl i, hu i⟩
  let bad := fun q : ℕ => (q:ℤ) ∣ v
  have hcount := count_divisors v hv Y (s.filter bad)
    (fun q h => (hall q (mem_filter.mp h).1).1)
    (fun q h => (hall q (mem_filter.mp h).1).2.1)
    (fun _ h => (mem_filter.mp h).2)
  have hlt : (s.filter bad).card < N :=
    Nat.cast_lt.mp (lt_of_mul_lt_mul_right (hcount.trans_lt hsize) ((exp_pos _).le.trans hY))
  let t := s.filter (fun q => ¬ bad q)
  have ht : N ≤ t.card := by
    have hcard : (s.filter bad).card + t.card = 2*N := by
      rw [show (s.filter bad).card + t.card = s.card from card_filter_add_card_filter_not bad,
        show s = univ.image p from rfl, card_image_of_injective _ hi, card_univ, Fintype.card_fin]
    omega
  let e := (Fin.castLEEmb ht).trans t.equivFin.symm.toEmbedding
  have hm (i) := mem_filter.mp (show (e i).val ∈ t from (e i).property)
  refine ⟨fun i => (e i).val, fun i => (hall _ (hm i).1).1,
    Subtype.val_injective.comp e.injective, fun i => (hall _ (hm i).1).2.1,
    fun i => (hall _ (hm i).1).2.2, fun i => (hm i).2⟩

public theorem helpers_avoiding {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    {H : ℝ} (hH : EffectiveRoth.rothCutoff d m ≤ H)
    (v : ℤ) (hv : v ≠ 0) (hsize : log |(v:ℝ)| ≤ ((X d m:ℝ)+1)*H) :
    ∃ p : Fin (scale hd hm).N → ℕ, (∀ i, (p i).Prime) ∧ Function.Injective p ∧
      (∀ i, exp (-400 * (X d m : ℝ)) * H ≤ log (p i)) ∧
      (∀ i, log (p i) ≤ exp (-399 * (X d m : ℝ)) * H) ∧
      (∀ i, ¬ (p i : ℤ) ∣ v) := by
  have hl := window_lower hd hm (le_refl (1:ℝ)) (by rwa [one_mul] :
    1 * EffectiveRoth.rothCutoff d m ≤ H)
  rw [mul_one] at hl
  have hn : (scale hd hm).N = ⌈exp (1000 * (X d m : ℝ))⌉₊ := by
    unfold OAI.NumberTheory.ABC.Scale.N
    rw [mul_assoc, scale_X]
  have hbig : log |(v:ℝ)| < (scale hd hm).N * (exp (-400 * (X d m:ℝ)) * H) := by
    have hpos : 0 < H := (exp_pos _).trans_le hH
    apply hsize.trans_lt
    rw [← mul_assoc, hn]
    apply mul_lt_mul_of_pos_right _ hpos
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (exp_pos _).le)
    rw [← exp_add]
    exact lt_of_lt_of_le (by linarith [X_one hd hm]) (add_one_le_exp _)
  have h := avoiding _ (X_one hd hm) _ hl _ hn v hv hbig
  rw [← mul_assoc, ← exp_add, show (X d m : ℝ) + -400 * X d m = -399 * X d m by ring] at h
  exact h

end EffectiveGranville.Descent
