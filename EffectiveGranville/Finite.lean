module

public import EffectiveGranville.Statement
public import EffectiveGranville.Digits

/-! Integer factors collecting the primes with the same retained exponent. -/

@[expose] public section
noncomputable section
namespace EffectiveGranville.Descent
open Real

abbrev Marks (E : ℕ) := Fin (E^2-1)
def multiplicity {E : ℕ} (i : Marks E) := i.val+2
def retainedPower (A E e : ℕ) := A*(e-1) - ⌈3*(e:ℝ)*A/E⌉₊

structure Factors (E A : ℕ) where
  D : Marks E → ℤ
  Y : Marks E → ℤ
  w : Marks E → ℤ
  z : ℤ

namespace Factors
variable {E A : ℕ} (r : Factors E A)
def part (i : Marks E) := r.D i ^ retainedPower A E (multiplicity (E:=E) i)
def mass := ∏ i, r.part i
def bez := r.z * r.mass + ∑ i, r.w i * ∏ j ∈ Finset.univ.erase i, r.part j
def Good (v : ℤ) : Prop :=
  (∀ i, v = r.D i ^ multiplicity (E:=E) i * r.Y i) ∧ r.bez = 1 ∧
  (∀ i, 1 ≤ r.D i) ∧ (∀ i, r.D i ∣ v) ∧ (∀ i, |r.Y i| ≤ |v|) ∧
  (∀ i, |r.w i| ≤ r.mass) ∧ |r.z| ≤ E^2 + (1 : ℤ) ∧ 0 < r.mass ∧
  log (r.mass:ℝ) ≤ A * log |(v:ℝ)| ∧
  A * (1 - 10/(E:ℝ)) * (log |(v:ℝ)| - log (rad v.natAbs)) ≤ log (r.mass:ℝ)
end Factors
end EffectiveGranville.Descent
