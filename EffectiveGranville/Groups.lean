module

public import EffectiveGranville.Budget
public import OAI.NumberTheory.ABC.Witt.Defs

/-! The low blocks are indexed independently of the certificate prime. -/

@[expose] public section
noncomputable section
open EffectiveRoth
namespace EffectiveGranville.Descent.Budget
open OAI.NumberTheory.ABC.Witt

variable (b : Budget)

def J (T : ℕ) := ⌊b.ρ * T⌋₊
def j₀ (T : ℕ) := b.J T / 2
abbrev Block (T : ℕ) := Fin (b.B*T / b.J T + 1)
def retained (T : ℕ) (i : b.Block T) := i.val * b.J T
def lowLimit (T : ℕ) (i : b.Block T) : ℝ :=
  b.k * (((b.M:ℝ) - b.δ/2)*T + b.κ*((b.retained T i:ℝ) + b.J T))
def highLimit (T : ℕ) : ℝ := (b.k:ℝ) * b.C * T

variable {σ ι : Type} {p : ℕ} [Fact p.Prime]

def SeedPair (z : ι → σ → W p b.s (ZMod p))
    (f g v w : WP σ b.s (ZMod p)) : Prop :=
  let P := (p:ℝ)^(b.s-1)
  (∀ i, Jet (z i) (P/2) f (v+w)) ∧
  g ^ b.B ∣ w ∧
  Deg (wt p) ((b.C:ℝ)*b.k*P) f ∧
  Deg (wt p) (((b.M:ℝ)-b.δ)*b.k*P) v ∧
  Deg (wt p) (((b.M:ℝ)-b.δ+b.κ*b.B)*b.k*P) w ∧
  Deg (energy p) ((b.C:ℝ)*P) f ∧
  Deg (energy p) ((b.C:ℝ)*P) v ∧
  Deg (energy p) ((b.C:ℝ)*P) w

def Grouped (T : ℕ) (z : ι → σ → W p b.s (ZMod p))
    (f g : WP σ b.s (ZMod p)) (Φ : b.Block T → WP σ b.s (ZMod p)) : Prop :=
  let P := (p:ℝ)^(b.s-1)
  (∀ i, Jet (z i) (b.ρ*T*P) (f^T) (∑ j, Φ j)) ∧
  (∀ j, g ^ b.retained T j ∣ Φ j) ∧
  (∀ j, Deg (wt p) (b.lowLimit T j*P) (Φ j)) ∧
  (∀ j, Deg (energy p) ((b.C:ℝ)*T*P) (Φ j))

end EffectiveGranville.Descent.Budget
