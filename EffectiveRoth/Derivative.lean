module

public import OAI.NumberTheory.EffectiveVojta.Jacobian.DerivativeIdealDescent
import OAI.NumberTheory.ABC.Witt.WeightsBasic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Zero
open OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination MvPolynomial
namespace EffectiveRoth

public theorem riseEstimate (a i : ℕ) :
    2 * ((rise 2)^[i] a + 1) ≤ (2 * (a+1))^(4^i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', pow_succ 4, pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 4)
    generalize (rise 2)^[i] a = t
    change 2 * (6 * (((t+1)*t+1)*((t+1)*t)) + 1) ≤ (2*(t+1))^4
    ring_nf
    omega

public theorem eliminate {p s A L : ℕ} [Fact p.Prime] [NeZero s]
    {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
    (hp : L < p) (hL : (2*(8*A+1))^(4^(s-1)) ≤ L)
    (f : WP (Fin 2) s K) (hf : f ≠ 0)
    (hd : Deg (wt p) (2 * A * (p : ℝ) ^ (s - 1)) f) :
    ∃ g : MvPolynomial (Fin 2) K, g ≠ 0 ∧ g.totalDegree ≤ L ∧
      IdealRep p f ((p : ℝ) ^ (s - 1) * L)
        (aeval (fun i => X (i, 0) ^ p ^ (s - 1)) g) := by
  have hr : (rise (Fintype.card (Fin 2)))^[s-1] (8*A) ≤ L := by
    rw [Fintype.card_fin]
    have := (riseEstimate (8*A) (s-1)).trans hL
    omega
  have hc : DerivativeCertificate p f 0 ((↑(8*A : ℕ) : ℝ) * (p:ℝ)^(s-1))
      ((p:ℝ)^(s-1)) (f^4) := by
    refine ((DerivativeCertificate.initial (by positivity) hd).pow 4).mono ?_ ?_
    · push_cast
      exact le_of_eq (by ring)
    · exact le_of_eq (by push_cast; ring)
  obtain ⟨g, hg, hdeg, R, hR, heq⟩ :=
    OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination.project (s-1) (8*A)
      (Nat.sub_lt (NeZero.pos s) (by decide)) (Nat.zero_add _) (hr.trans_lt hp)
      (pow_ne_zero _ hf) hc
  exact ⟨g, hg, hdeg.trans hr, R, fun i => (hR i).mono (by gcongr), heq⟩

public theorem fits (s : ℕ) (hs : 10 ≤ s) :
    (2*(8*s^6+1))^(4^(s-1)) ≤ 2^(2^(s^2)) := by
  have hbase : 2*(8*s^6+1) ≤ 2^(5+6*s) := by
    rw [pow_add, Nat.mul_comm 6 s, pow_mul]
    have := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := s)).le 6
    have : 0 < s^6 := pow_pos (by omega) _
    norm_num
    omega
  have hexp : 4^(s-1) ≤ 2^(2*s) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le s 1)
  have hsq : 5+6*s+2*s ≤ s^2 := by
    have h := Nat.mul_le_mul_right s hs
    rw [sq]
    omega
  refine le_trans (Nat.pow_le_pow_left hbase _) ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine le_trans (Nat.mul_le_mul (Nat.lt_two_pow_self (n := 5+6*s)).le hexp) ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) hsq

end EffectiveRoth
