module

public import EffectiveGranville.SeedCode

/-! Simultaneous finite and real jet representatives. The integer scalar
is carried on its own digit so it costs just one ordinary degree. -/

@[expose] public section
noncomputable section
namespace EffectiveGranville.Descent
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
variable {b : Budget} {t : Target b} {a : Frame b}
variable {p : ℕ} [Fact p.Prime] [NeZero b.s]

def Budget.baseS (b : Budget) [NeZero b.s] (p : ℕ) [Fact p.Prime] :=
  b.baseCode p (b.code b.scalarIx)

def Budget.tail (b : Budget) [NeZero b.s] (p : ℕ) [Fact p.Prime] :=
  (basePow p b.s none : WP b.Axis b.s (ZMod p)) ^ b.cut

def Transfer (l : Labels t a) (φ : WP b.Axis b.s (ZMod p)) : Prop :=
  ∃ χ, b.baseT p ∣ χ ∧
    (∀ i, Jet (l.center p i) (P p b.s / 2) χ (b.tail p * (b.baseS p * φ))) ∧
    Deg (wt p) ((b.L:ℝ)^50 * b.k * P p b.s) χ ∧
    Deg (energy p) ((b.L:ℝ)^50 * P p b.s) χ

def JointSeed (l : Labels t a) (x : Fin b.d → ZMod p) : Prop :=
  let Q := P p b.s
  let D := (b.k:ℝ)*(1+3/(b.E:ℝ))
  ∃ (c : b.RowIx → ZMod p), c ≠ 0 ∧
    ∃ (ι : Type) (_ : Fintype ι) (R : ι → WP (Fin 2) b.s (ZMod p))
      (φ : ι → WP b.Axis b.s (ZMod p))
      (ψ : Fin b.d → ι → WP b.Axis b.s (ZMod p)),
    (∑ i : b.RowIx, C (c i) * (b.baseCode p b.codeA)^i.val *
      (b.baseCode p b.codeQ)^(b.L-i.val)) =
      ∑ β, waeval (b.seedArgs p) (R β) * φ β ∧
    (∀ β, Deg (wt p) (2*b.L*Q) (R β)) ∧
    (∀ β, Deg (wt p) (2*b.A*D*Q) (φ β)) ∧
    (∀ β, Deg (energy p) (2*b.A*b.s*Q) (φ β)) ∧
    (∀ β, Transfer l (φ β)) ∧
    (∀ j β, (∀ i, Jet (l.center p i) (Q/2) (φ β) (ψ j β)) ∧
      b.baseG p (x j)^b.B ∣ ψ j β ∧
      Deg (wt p) (2*b.A*D*Q) (ψ j β) ∧ Deg (energy p) (2*b.A*b.s*Q) (ψ j β))

end EffectiveGranville.Descent
