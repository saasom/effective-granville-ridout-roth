module

public import OAI.NumberTheory.ABC.Count.Main
import OAI.NumberTheory.ABC.Vanishing.Stability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count
namespace EffectiveRoth

/-- Equation (5) via the stronger all-powers auxiliary theorem, with explicit
numeric side conditions. Use inverse changes for the matrices in pull. -/
public theorem power_seed {p s E A d : ℕ} [Fact p.Prime] [NeZero s]
    {K : Type} [Field K] [CharP K p] (hs : 2 ≤ s) (hA : s ^ 6 ≤ 2*A)
    (hE : 0 < E) (hσ : 1/(E:ℝ) ≤ 1/100)
    (hscale : 12 + 8 * (d : ℝ) ≤ (1 / (E : ℝ)) * Real.log s)
    (c : Fin d → Matrix (Fin 2) (Fin 2) (W p s K)) :
    ∃ f : WP (Fin 2) s K, f ≠ 0 ∧ Homog (wt p) (2 * A * (p:ℝ)^(s-1)) f ∧
      ∀ i, Low (xWt p) ((1/2 - 1/(E:ℝ)/4) * (2 * A * (p:ℝ)^(s-1))) (pull (c i) f) ∧
        Low xBase (((E:ℝ) - 3) * A * (p:ℝ)^(s-1)) (powX p E (pull (c i) f)) := by
  have he : (E : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hE)
  obtain ⟨f, hf, hg, hb⟩ := auxBound (p := p) (s := s) (T := 2*A)
    (D := 2 * A * (p:ℝ)^(s-1)) (by push_cast; rfl)
    (by rw [Fintype.card_fin]; exact hscale) hs hA (by positivity) hσ c
  refine ⟨f,hf,hg,fun i => ⟨(hb i).1, ?_⟩⟩
  have h := (hb i).2 E hE
  convert h using 1
  field_simp
  ring

end EffectiveRoth
