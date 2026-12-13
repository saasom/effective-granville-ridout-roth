module

public import EffectiveGranville.Groups
public import EffectiveGranville.Labels
public import OAI.NumberTheory.Transcendence.PolyAction.Defs
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse
public import OAI.NumberTheory.ABC.Split.Encode

/-! Prime-independent row and column ranges, and univariate-in-the-order
coefficient polynomials for each block. -/

@[expose] public section
noncomputable section
open EffectiveRoth
namespace EffectiveGranville.Descent.Budget
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
variable (b : Budget)

def highExp (T : ℕ) := T - 2*b.J T
def lowExp (T : ℕ) (i : b.Block T) := b.retained T i - 2*b.J T
def highRange (T : ℕ) := (⌈b.highLimit T⌉₊ - b.highExp T * b.Dhi) + b.J T
def lowRange (T : ℕ) (i : b.Block T) :=
  (⌈b.lowLimit T i⌉₊ - b.lowExp T i * b.Dg) + b.J T

abbrev HighRow (T : ℕ) := Mon b.Axis (b.highRange T)
abbrev LowRow (T : ℕ) := (i : b.Block T) × Mon b.Axis (b.lowRange T i)
abbrev Row (T : ℕ) := b.HighRow T ⊕ (Fin b.d × b.LowRow T)
abbrev Col (T : ℕ) := Mon b.Axis (b.j₀ T)
abbrev FullCol (T : ℕ) := Mon b.Axis (b.J T)

def restrictCol (T : ℕ) (r : b.Col T) : b.FullCol T :=
  ⟨r.val, r.le.trans (Nat.div_le_self _ _)⟩

def codeA := b.code (.inl 0)
def codeQ := b.code (.inl 1)
def codeG (j : Fin b.d) := b.code (.inr (.inl j))
def codeY (j : Fin b.d) := b.code (.inr (.inr (.inl j)))
def codeU (j : b.RowIx) := b.code (.inr (.inr (.inr (.inl j))))
def codeV (j i : b.RowIx) := b.code (.inr (.inr (.inr (.inr (.inl (j,i))))))
def codeW (j i : b.RowIx) := b.code (.inr (.inr (.inr (.inr (.inr (.inl (j,i)))))))

variable {R : Type} [CommRing R]

def tPoly : MvPolynomial b.Axis R := (b.code b.hiIx).map (Int.castRingHom R)
def gPoly (x : R) : MvPolynomial b.Axis R :=
  ∑ j : Fin b.d, MvPolynomial.C (x ^ j.val) * (b.codeG j).map (Int.castRingHom R)
def yPoly (x : R) : MvPolynomial b.Axis R :=
  ∑ j : Fin b.d, MvPolynomial.C (x ^ j.val) * (b.codeY j).map (Int.castRingHom R)

def highPoly (T : ℕ) (I : b.HighRow T) : MvPolynomial b.Axis ℤ :=
  b.tPoly ^ b.highExp T * monomial I.val 1
def lowPoly (T : ℕ) (x : R) (I : b.LowRow T) : MvPolynomial b.Axis R :=
  b.gPoly x ^ b.lowExp T I.1 * monomial I.2.val 1

def highEntry (T : ℕ) (z : b.Axis → ℤ) (I : b.HighRow T) (r : b.FullCol T) :=
  (translate z (b.highPoly T I)).coeff r.val
def lowEntry (T : ℕ) (x : R) (z : b.Axis → ℤ) (I : b.LowRow T) (r : b.FullCol T) :=
  (translate (fun i => (z i : R)) (b.lowPoly T x I)).coeff r.val

end EffectiveGranville.Descent.Budget
