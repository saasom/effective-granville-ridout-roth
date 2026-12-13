module

public import EffectiveGranville.Layout
public import EffectiveRoth.WittAuxDeriv
public import EffectiveRoth.Homogenize
public import EffectiveRoth.Auxiliary

/-! Data for the short-row nonvanishing argument. -/

@[expose] public section
noncomputable section
open EffectiveRoth
namespace EffectiveGranville.Descent
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
variable {b : Budget} {t : Target b} {a : Frame b}
variable {p : ℕ} [Fact p.Prime] [NeZero b.s]

def Labels.center (l : Labels t a) (p : ℕ) [Fact p.Prime] (i : Fin a.P.σ.N) :
    b.Axis → W p b.s (ZMod p) := fun x => l.z i x

def Budget.baseCode (b : Budget) [NeZero b.s] (p : ℕ) [Fact p.Prime]
    (f : MvPolynomial b.Axis ℤ) : WP b.Axis b.s (ZMod p) :=
  aeval (basePow p b.s) (f.map (Int.castRingHom (ZMod p)))

def Budget.seedArgs (b : Budget) (p : ℕ) [Fact p.Prime] :
    Fin 2 → W p b.s (WP b.Axis b.s (ZMod p)) :=
  ![expandW (b.codeA.map (Int.castRingHom _)), expandW (b.codeQ.map (Int.castRingHom _))]

def Budget.baseG (b : Budget) [NeZero b.s] (p : ℕ) [Fact p.Prime]
    (x : ZMod p) : WP b.Axis b.s (ZMod p) := aeval (basePow p b.s) (b.gPoly x)

def Budget.baseT (b : Budget) [NeZero b.s] (p : ℕ) [Fact p.Prime] :
    WP b.Axis b.s (ZMod p) := aeval (basePow p b.s) (b.tPoly (R := ZMod p))

def RawSeed (l : Labels t a) (x : Fin b.d → ZMod p) : Prop :=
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
    (∀ j β, (∀ i, Jet (l.center p i) (Q/2) (φ β) (ψ j β)) ∧
      b.baseG p (x j)^b.B ∣ ψ j β ∧
      Deg (wt p) (2*b.A*D*Q) (ψ j β) ∧ Deg (energy p) (2*b.A*b.s*Q) (ψ j β))

def Seed (l : Labels t a) (x : Fin b.d → ZMod p) : Prop :=
  ∃ f : WP b.Axis b.s (ZMod p), b.baseT p ∣ f ∧ waeval (l.center p a.P.star) f ≠ 0 ∧
    ∀ j : Fin b.d, ∃ v w, b.SeedPair (l.center p) f (b.baseG p (x j)) v w

end EffectiveGranville.Descent
