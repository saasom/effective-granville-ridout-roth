module

public import EffectiveRoth.Statement
public import OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Comparing the rescaled integer parameters with the one-target obstruction. -/

@[expose] public section
noncomputable section
namespace EffectiveRoth.Bounds

open Real OAI.NumberTheory.ABC OAI.NumberTheory.EffectiveVojta.Obstruction

variable {d m : ℕ}

theorem length_lt (d m : ℕ) : 10^10 * d * E m < s d m := Nat.lt_two_pow_self

theorem length_large (hd : 2 ≤ d) (hm : 1 ≤ m) : 10^10 ≤ s d m := by
  refine le_trans ?_ (length_lt d m).le
  unfold E
  exact le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < d))
    (Nat.le_mul_of_pos_right _ (by omega))

theorem length_multiple (hd : 2 ≤ d) (m : ℕ) : 10000 * m ≤ s d m := by
  exact (Nat.le_mul_of_pos_left (E m) (by positivity : 0 < 10^10 * d)).trans
    (length_lt d m).le

theorem length_le_L (d m : ℕ) : s d m ≤ L d m := by
  have h : s d m ≤ s d m ^ 2 := Nat.le_self_pow (by decide) _
  exact h.trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)

theorem length_le_S (d m : ℕ) : s d m ≤ S d m :=
  (length_le_L d m).trans (Nat.le_self_pow (by decide) _)

theorem exp3_le_k (d m : ℕ) : exp (exp (exp (S d m))) ≤ k d m := by
  let x := exp (exp (exp (S d m)))
  change x ≤ ((2 ^ ⌈2 * x⌉₊ : ℕ) : ℝ)
  rw [Nat.cast_pow, Nat.cast_ofNat, ← exp_log (by norm_num : (0:ℝ) < 2),
      ← exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2)]
  refine le_trans ?_ (show exp x ≤ _ from exp_le_exp.mpr ?_)
  · exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp x)
  have hx : 0 ≤ x := (exp_pos _).le
  have h2 : (1:ℝ) / 2 ≤ log 2 := by linarith [log_two_gt_d9]
  calc
    x = 2 * x * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul (Nat.le_ceil _) h2 (by norm_num) (by positivity)

theorem S_le_k (d m : ℕ) : S d m ≤ k d m := by
  have he : ∀ x : ℝ, x ≤ exp x := fun x =>
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp x)
  exact Nat.cast_le.mp ((he _).trans ((he _).trans ((he _).trans (exp3_le_k d m))))

theorem Q_dyadic (d m : ℕ) : ∃ l : ℕ, Q d m = 2^l :=
  ⟨⌈2 * exp (exp (exp (S d m)))⌉₊ * 2, (pow_mul _ _ _).symm⟩

theorem Q_two (hd : 2 ≤ d) (hm : 1 ≤ m) : 2 ≤ Q d m :=
  le_trans (by decide : 2 ≤ 10^10) ((length_large hd hm).trans ((length_le_S d m).trans
    ((S_le_k d m).trans (Nat.le_self_pow (by decide) _))))

theorem exp_k_le_n (d m : ℕ) : exp (k d m) ≤ n d m := by
  have h : 0 < Q d m := by unfold Q k; positivity
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (pow_pos h 2)))

theorem k_le_n (d m : ℕ) : k d m ≤ n d m :=
  Nat.cast_le.mp ((le_add_of_nonneg_right zero_le_one).trans
    ((add_one_le_exp _).trans (exp_k_le_n d m)))

theorem n_mult (d m : ℕ) : Q d m ^ 2 ∣ n d m := dvd_mul_right _ _

theorem n_large (hd : 2 ≤ d) (hm : 1 ≤ m) : 10^10 ≤ n d m :=
  (length_large hd hm).trans ((length_le_S d m).trans ((S_le_k d m).trans (k_le_n d m)))

theorem cutoff_lower (hd : 2 ≤ d) (m : ℕ) : 10000 * (m : ℝ) ≤ rothCutoff d m := by
  have h := (length_multiple hd m).trans ((length_le_S d m).trans
    ((S_le_k d m).trans (k_le_n d m)))
  have he : ∀ x : ℝ, x ≤ exp x := fun x =>
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp x)
  exact le_trans (by exact_mod_cast h : 10000 * (m : ℝ) ≤ n d m) ((he _).trans (he _))

def scale (hd : 2 ≤ d) (hm : 1 ≤ m) : Scale where
  S := S d m
  hS := by exact_mod_cast (length_large hd hm).trans (length_le_S d m)
  n := n d m
  hn := le_trans (by decide) (n_large hd hm)

theorem scale_X (hd : 2 ≤ d) (hm : 1 ≤ m) :
    (scale hd hm).n * (scale hd hm).B = (X d m : ℝ) := by
  simp only [scale, Scale.B, X, Nat.cast_mul, Nat.cast_pow]

theorem scale_N_pos (σ : Scale) : 0 < σ.N :=
  Nat.ceil_pos.mpr (exp_pos _)

/-- Every index gets its own prime. At the star this prime can be ignored. -/
def parameters (hd : 2 ≤ d) (hm : 1 ≤ m) (H : ℝ) (hH : rothCutoff d m ≤ H)
    (p : Fin (scale hd hm).N → ℕ) (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (hlo : ∀ i, exp (-400 * (X d m : ℝ)) * H ≤ log (p i))
    (hhi : ∀ i, log (p i) ≤ exp (-399 * (X d m : ℝ)) * H) : ProbeParameters where
  σ := scale hd hm
  s := s d m
  s_lo := le_trans (by decide) (length_large hd hm)
  s_hi := Nat.cast_le.mpr (length_le_S d m)
  K := k d m
  K_lo := exp3_le_k d m
  n_lo := exp_k_le_n d m
  H := H
  H_lo := hH
  star := ⟨0, scale_N_pos _⟩
  prime := p
  prime_prime i _ := hp i
  prime_distinct _ _ _ _ hij := hi.ne hij
  prime_lo i _ := by rw [scale_X]; exact hlo i
  prime_hi i _ := by rw [scale_X]; exact hhi i

end EffectiveRoth.Bounds
