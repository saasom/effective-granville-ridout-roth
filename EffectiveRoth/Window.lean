module

public import EffectiveRoth.Parameters
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-! Quantitative window and the fixed auxiliary primes, chosen before T. -/

public section
namespace EffectiveRoth.Bounds
open Real

theorem exp_big {x : ℝ} (hx : 10^6 ≤ x) : 2000 * x^2 ≤ exp x := by
  have h := pow_div_factorial_le_exp x (by linarith) 3
  norm_num [Nat.factorial] at h
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg x)]

theorem pow_mono_exp (x : ℝ) (hx : 0 ≤ x) (r : ℕ) :
    x ^ r ≤ exp (r * x) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ hx ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) _

variable {d m : ℕ}

theorem S_large (hd : 2 ≤ d) (hm : 1 ≤ m) : 10^10 ≤ S d m :=
  (length_large hd hm).trans (length_le_S d m)

theorem S_pow_k (hd : 2 ≤ d) (hm : 1 ≤ m) (t : ℕ) (ht : t ≤ 1000) : S d m ^ t ≤ k d m := by
  have h : (10:ℝ)^6 ≤ S d m := by exact_mod_cast (le_trans (by decide) (S_large hd hm) : 10^6 ≤ S d m)
  have he := exp_big h
  have ht' : (t : ℝ) ≤ 1000 := by exact_mod_cast ht
  have h' : (t : ℝ) * S d m ≤ exp (S d m) := by nlinarith
  have h'' : exp (S d m) ≤ exp (exp (S d m)) :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  have hw := (pow_mono_exp (S d m) (by positivity) t).trans
    ((exp_le_exp.mpr (h'.trans h'')).trans
      (exp3_le_k d m))
  exact_mod_cast hw

theorem n_le_X (hd : 2 ≤ d) (hm : 1 ≤ m) : n d m ≤ X d m :=
  Nat.le_mul_of_pos_right _ (pow_pos (le_trans (by decide : 1 ≤ 10^10) (S_large hd hm)) _)

theorem X_le_sq (hd : 2 ≤ d) (hm : 1 ≤ m) : X d m ≤ n d m ^ 2 := by
  rw [sq]
  exact Nat.mul_le_mul_left (n d m) ((S_pow_k hd hm 200 (by decide)).trans (k_le_n d m))

theorem X_exp (hd : 2 ≤ d) (hm : 1 ≤ m) : 2000 * (X d m : ℝ) ≤ exp (n d m) := by
  have hn : (10:ℝ)^6 ≤ n d m := by
    exact_mod_cast (le_trans (by decide) (n_large hd hm) : 10^6 ≤ n d m)
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast X_le_sq hd hm :
    (X d m : ℝ) ≤ (n d m : ℝ)^2) (by norm_num : (0:ℝ) ≤ 2000)).trans (exp_big hn)

theorem X_one (hd : 2 ≤ d) (hm : 1 ≤ m) : 1 ≤ (X d m : ℝ) := by
  exact_mod_cast (le_trans (by decide) ((n_large hd hm).trans (n_le_X hd hm)) : 1 ≤ X d m)

theorem window_lower (hd : 2 ≤ d) (hm : 1 ≤ m) {h H : ℝ} (hh : 1 ≤ h)
    (hH : h * rothCutoff d m ≤ H) :
    exp (1600 * (X d m : ℝ)) * h ≤ exp (-400 * (X d m : ℝ)) * H := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hH (exp_pos _).le)
  unfold rothCutoff
  rw [mul_comm h, ← mul_assoc, ← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [X_exp hd hm]))
    (zero_le_one.trans hh)

theorem k_budget (hd : 2 ≤ d) (hm : 1 ≤ m) {h H : ℝ} (hh : 1 ≤ h)
    (hH : h * rothCutoff d m ≤ H) :
    (k d m : ℝ)^100 * h ≤ exp (-400 * (X d m : ℝ)) * H := by
  refine le_trans ?_ (window_lower hd hm hh hH)
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hh)
  refine (pow_mono_exp _ (Nat.cast_nonneg _) 100).trans (exp_le_exp.mpr ?_)
  have hk : (k d m : ℝ) ≤ X d m := by exact_mod_cast (k_le_n d m).trans (n_le_X hd hm)
  push_cast
  linarith [X_one hd hm]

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

theorem prime_family (x : ℝ) (hx : 1 ≤ x) (Y : ℝ) (hY : exp (1600 * x) ≤ Y)
    (N : ℕ) (hN : N = ⌈exp (1000 * x)⌉₊) :
    ∃ p : Fin N → ℕ, (∀ i, (p i).Prime) ∧ Function.Injective p ∧
      (∀ i, Y ≤ log (p i)) ∧ (∀ i, log (p i) ≤ exp x * Y) := by
  have hy := (exp_pos _).trans_le hY
  choose p hp hl hu using fun i : Fin N =>
    bertrand_log (Y + 2 * i.val) (by positivity)
  have hmono : StrictMono p := by
    intro i j hij
    have hv : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have hlt : log (p i) < log (p j) := by linarith [hu i, hl j]
    by_contra! hge
    exact hlt.not_ge (log_le_log (Nat.cast_pos.mpr (hp j).pos) (by exact_mod_cast hge))
  refine ⟨p, hp, hmono.injective, fun i => ?_, fun i => ?_⟩
  · linarith [hl i, Nat.cast_nonneg (α := ℝ) i.val]
  · have hv : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
    have hn : (N : ℝ) < exp (1000*x)+1 := hN ▸ Nat.ceil_lt_add_one (exp_pos _).le
    have h4 : 4 ≤ exp (600*x) := by linarith [add_one_le_exp (600*x)]
    have hs : exp (1000*x) * exp (600*x) ≤ Y := by
      rw [← exp_add, show 1000*x+600*x = 1600*x by ring]
      exact hY
    have h1 : 1 ≤ exp (1000*x) := one_le_exp (by linarith)
    have h2 : 2 ≤ exp x := by linarith [add_one_le_exp x]
    nlinarith [hu i]

theorem helpers (hd : 2 ≤ d) (hm : 1 ≤ m) {H : ℝ} (hH : rothCutoff d m ≤ H) :
    ∃ p : Fin (scale hd hm).N → ℕ, (∀ i, (p i).Prime) ∧ Function.Injective p ∧
      (∀ i, exp (-400 * (X d m : ℝ)) * H ≤ log (p i)) ∧
      (∀ i, log (p i) ≤ exp (-399 * (X d m : ℝ)) * H) := by
  have hl := window_lower hd hm (le_refl (1:ℝ)) (by rwa [one_mul] : 1 * rothCutoff d m ≤ H)
  rw [mul_one] at hl
  have hn : (scale hd hm).N = ⌈exp (1000 * (X d m : ℝ))⌉₊ := by
    unfold OAI.NumberTheory.ABC.Scale.N
    rw [mul_assoc, scale_X]
  have h := prime_family _ (X_one hd hm) _ hl _ hn
  rw [← mul_assoc, ← exp_add, show (X d m : ℝ) + -400 * X d m = -399 * X d m by ring] at h
  exact h

end EffectiveRoth.Bounds
