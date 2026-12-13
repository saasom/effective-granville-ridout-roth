module

public import EffectiveGranville.Contacts
public import EffectiveGranville.Transfer
public import Mathlib.RingTheory.WittVector.Compare

/-! The linear factors in a split reduction, with one invertible change per factor. -/

@[expose] public section
noncomputable section
namespace EffectiveGranville.Descent
open OAI.NumberTheory.ABC.Witt Polynomial Filter

structure Directions (f : Polynomial ℤ) (d p s : ℕ) [Fact p.Prime] [NeZero s] where
  U : Fin d → W p s (ZMod p)
  V : Fin d → W p s (ZMod p)
  S : Fin d → W p s (ZMod p)
  T : Fin d → W p s (ZMod p)
  inv : Fin d → Matrix (Fin 2) (Fin 2) (W p s (ZMod p))
  change : ∀ i, inv i * !![U i,V i;S i,T i] = 1
  indep : ∀ i j, i ≠ j →
    W.base (U i) * W.base (V j) - W.base (U j) * W.base (V i) ≠ 0
  factor : ∀ a q : ℤ, ∏ i, (U i * (a:W p s (ZMod p)) + V i * q) = (homEval f d a q : W p s (ZMod p))

def SplitAt (f : Polynomial ℤ) (d : ℕ) {b : Budget} (t : Target b) [NeZero b.s] : Prop :=
  ∀ B : ℤ, B ≠ 0 → ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, (B : ZMod p) ≠ 0 ∧
    Nonempty (Directions f d p b.s) ∧
    ∃ y : Fin b.d → W p b.s (ZMod p), Function.Injective (fun j => W.base (y j)) ∧
      ∀ j, aeval (y j) t.O.F = 0
end EffectiveGranville.Descent
