module

public import EffectiveGranville.Pair
public import EffectiveGranville.Nonvanishing
public import EffectiveGranville.Amplify
import OAI.NumberTheory.ABC.Witt.WeightsSubst
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Tactic.Linarith

/-! Exact leading digit, amplification and separation on product jets. -/

open EffectiveRoth
namespace EffectiveGranville.Descent
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
variable {b : Budget} {t : Target b} {a : Frame b} {p : ℕ}

public theorem degree_g_eq {K : Type} [Field K] (b : Budget) (x : K) :
    (b.gPoly x).totalDegree = b.Dg := by
  classical
  let j₀ : Fin b.d := ⟨0, by have := b.hd; omega⟩
  let i₀ : b.Entry := .inr (.inl j₀)
  let k₀ : Fin (b.len i₀) := ⟨b.len i₀ - 1, Nat.sub_lt (b.len_pos _) Nat.one_pos⟩
  let X₀ : MvPolynomial Unit K := X ()
  let φ : b.Axis → MvPolynomial Unit K :=
    fun u => if u = none ∨ u = some ⟨i₀,k₀⟩ then X₀ else 0
  have hs (i : b.Axis) : Deg 1 ((1 : b.Axis → ℝ) i) (φ i) := by
    unfold φ
    split
    · exact Deg.X le_rfl
    · exact Deg.zero
  have h := (Deg.total (b.gPoly x)).aeval hs
  have hcode (i : b.Entry) :
      aeval φ ((b.code i).map (Int.castRingHom K)) = if i = i₀ then X₀^b.Dg else 0 := by
    simp only [Budget.code, map_sum, map_mul, map_pow, map_X, aeval_X]
    by_cases hi : i = i₀
    · subst i
      rw [ite_eq_left rfl, Finset.sum_eq_single k₀]
      · have hk : k₀.val+1 = b.Dg := Nat.sub_add_cancel (b.len_pos i₀)
        rw [show φ (some ⟨i₀,k₀⟩) = X₀ by simp [φ], show φ none = X₀ by simp [φ],
          ← pow_succ', hk]
      · intro k _ hk
        simp [φ,hk]
      · simp
    · rw [ite_eq_right hi]
      exact Finset.sum_eq_zero fun k _ => by simp [φ,hi]
  have he : aeval φ (b.gPoly x) = X₀^b.Dg := by
    rw [Budget.gPoly, map_sum, Finset.sum_eq_single j₀]
    · rw [map_mul, Budget.codeG, hcode]; simp [i₀,j₀]
    · intro j _ hj
      rw [map_mul, Budget.codeG, hcode]; simp [i₀,hj]
    · simp
  rw [he, deg_one_nat_iff, show X₀ = X () from rfl, totalDegree_X_pow] at h
  exact le_antisymm (g_degree x) h

public theorem degree_t_eq {K : Type} [Field K] (b : Budget) :
    (b.tPoly (R:=K)).totalDegree = b.Dhi := by
  classical
  let i₀ : b.Entry := b.hiIx
  let k₀ : Fin (b.len i₀) := ⟨b.len i₀ - 1, Nat.sub_lt (b.len_pos _) Nat.one_pos⟩
  let X₀ : MvPolynomial Unit K := X ()
  let φ : b.Axis → MvPolynomial Unit K :=
    fun u => if u = none ∨ u = some ⟨i₀,k₀⟩ then X₀ else 0
  have hs (i : b.Axis) : Deg 1 ((1 : b.Axis → ℝ) i) (φ i) := by
    unfold φ
    split
    · exact Deg.X le_rfl
    · exact Deg.zero
  have h := (Deg.total (b.tPoly (R:=K))).aeval hs
  have hcode (i : b.Entry) :
      aeval φ ((b.code i).map (Int.castRingHom K)) = if i = i₀ then X₀^b.Dhi else 0 := by
    simp only [Budget.code, map_sum, map_mul, map_pow, map_X, aeval_X]
    by_cases hi : i = i₀
    · subst i
      rw [ite_eq_left rfl, Finset.sum_eq_single k₀]
      · have hk : k₀.val+1 = b.Dhi := Nat.sub_add_cancel (b.len_pos i₀)
        rw [show φ (some ⟨i₀,k₀⟩) = X₀ by simp [φ], show φ none = X₀ by simp [φ],
          ← pow_succ', hk]
      · intro k _ hk
        simp [φ,hk]
      · simp
    · rw [ite_eq_right hi]
      exact Finset.sum_eq_zero fun k _ => by simp [φ,hi]
  have he : aeval φ (b.tPoly (R:=K)) = X₀^b.Dhi :=
    (hcode i₀).trans (ite_eq_left rfl)
  rw [he, deg_one_nat_iff, show X₀ = X () from rfl, totalDegree_X_pow] at h
  exact le_antisymm (code_degree b.hiIx) h

variable [Fact p.Prime] [NeZero b.s]

public theorem separated_of_seed (l : Labels t a) (x : Fin b.d → ZMod p)
    (T : ℕ) (hJ : 1 ≤ b.J T) (hT : b.k^2 ≤ T) (h : Seed l x) : Separated l x T := by
  obtain ⟨f,ht,hf,hseed⟩ := h
  have hp : 0 < P p b.s := P_pos
  have hd : b.radius T p < P p b.s * (b.J T + 1) := by
    unfold Budget.radius Budget.J
    rw [mul_comm (P p b.s)]
    exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hp
  have hw : b.C*(T:ℝ)*P p b.s + Fintype.card b.Axis * P p b.s + P p b.s * (2 * b.J T) ≤
      b.weight T p := by
    have h1 : (Fintype.card b.Axis : ℝ) ≤ T := by exact_mod_cast b.card_bound.trans hT
    have h2 : (b.J T : ℝ) ≤ b.ρ*T := Nat.floor_le (by unfold Budget.ρ; positivity)
    have h3 : b.ρ ≤ 1/2 := by scl unfold [Budget.ρ] only [b.hL0]
    have ht' : (0:ℝ) ≤ T := Nat.cast_nonneg _
    have hj : 2 * (b.J T:ℝ) ≤ T := by nlinarith
    unfold Budget.weight
    linarith [mul_le_mul_of_nonneg_right h1 hp.le, mul_le_mul_of_nonneg_left hj hp.le]
  refine ⟨f^T, by rw [map_pow]; exact pow_ne_zero _ hf, ?_, ?_⟩
  · obtain ⟨v,w,_,_,hdeg,_,_,hen,_⟩ := hseed ⟨0, by have := b.hd; omega⟩
    have hn : (b.tPoly (R := ZMod p)) ≠ 0 := by
      intro hz
      have he := degree_t_eq (K:=ZMod p) b
      rw [hz,totalDegree_zero,Budget.Dhi] at he
      omega
    have h := encoded_power _ hn T _ _ (b.highLimit T) _ _ (f^T) (pow_dvd_pow_of_dvd ht T)
      ((hdeg.pow T).mono (le_of_eq (by unfold Budget.highLimit P; ring)))
      ((hen.pow T).mono (le_of_eq (by unfold P; ring))) hd hw
    rw [degree_t_eq] at h
    exact h
  · intro j
    obtain ⟨v,w,hvw⟩ := hseed j
    obtain ⟨Φ,hjet,hdiv,hdeg,hen⟩ := amplify b T hJ (l.center p) f _ v w hvw
    refine ⟨Φ,hjet,fun m => ?_⟩
    have hn : b.gPoly (x j) ≠ 0 := by
      intro he
      have hg := degree_g_eq b (x j)
      rw [he, totalDegree_zero] at hg
      exact b.dg_pos.ne hg
    have h := encoded_power _ hn _ _ _ _ _ _ (Φ m) (hdiv m) (hdeg m) (hen m) hd hw
    rw [degree_g_eq] at h
    exact h

end EffectiveGranville.Descent
