module

public import EffectiveGranville.Seed
public import EffectiveRoth.ProductJets
public import OAI.NumberTheory.ABC.Split.Pairing

/-! The common decoder requirement before taking traces. -/

@[expose] public section
noncomputable section
open EffectiveRoth
namespace EffectiveGranville.Descent
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split

namespace Budget
variable (b : Budget)
def radius (T p : ℕ) := b.ρ*T*P p b.s
def weight (T p : ℕ) := ((b.C:ℝ)+2)*T*P p b.s
def capacity (T p : ℕ) := ((b.C:ℝ)+4)*T*P p b.s
end Budget

variable {b : Budget} {t : Target b} {a : Frame b} {p : ℕ}
  [Fact p.Prime] [NeZero b.s]

def Separated (l : Labels t a) (x : Fin b.d → ZMod p) (T : ℕ) : Prop :=
  ∃ F : WP b.Axis b.s (ZMod p), waeval (l.center p a.P.star) F ≠ 0 ∧
    Encoded p (b.radius T p) (b.J T) (b.tPoly ^ b.highExp T) (b.weight T p)
      (⌈b.highLimit T⌉₊ - b.highExp T * b.Dhi) (C F) ∧
    ∀ j : Fin b.d, ∃ Φ : b.Block T → WP b.Axis b.s (ZMod p),
      (∀ i, Jet (l.center p i) (b.radius T p) F (∑ m, Φ m)) ∧
      ∀ m, Encoded p (b.radius T p) (b.J T) (b.gPoly (x j) ^ b.lowExp T m)
        (b.weight T p) (⌈b.lowLimit T m⌉₊ - b.lowExp T m * b.Dg) (C (Φ m))

open scoped Classical in
def Paired (l : Labels t a) (x : Fin b.d → ZMod p) (T : ℕ) : Prop :=
  ∃ (U : b.Col T → b.HighRow T → WP b.Axis b.s (ZMod p))
    (Y : Fin b.d → b.Col T → b.LowRow T → WP b.Axis b.s (ZMod p)),
    (∀ r I, Deg (wt p) (b.capacity T p) (U r I)) ∧
    (∀ j r I, Deg (wt p) (b.capacity T p) (Y j r I)) ∧
    (∀ j i r k, Jet (l.center p i) (b.radius T p)
      (∑ I, U r I * C (b.highEntry T (l.z i) I k : ZMod p))
      (∑ I, Y j r I * C (b.lowEntry T (x j) (l.z i) I k))) ∧
    (∀ r k, Jet (l.center p a.P.star) (b.radius T p)
      (∑ I, U r I * C (b.highEntry T (l.z a.P.star) I (b.restrictCol T k) : ZMod p))
      (if r = k then 1 else 0))

end EffectiveGranville.Descent
