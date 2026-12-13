module

public import EffectiveGranville.Finite
public import EffectiveGranville.Labels

/-! Arithmetic data needed by the scalar complementary product argument. -/

@[expose] public section
noncomputable section
namespace EffectiveGranville.Descent
open Real
variable {b : Budget}

def Values.factors (r : Values b) : Factors b.E b.A where
  D i := r.extra (.inr (0,i))
  Y i := r.extra (.inr (1,i))
  w i := r.extra (.inr (2,i))
  z := r.extra (.inl 2)

def Values.linear (r : Values b) := r.a * r.extra (.inl 0) + r.q * r.extra (.inl 1)

def Values.Contact (r : Values b) (f : Polynomial ℤ) (θ : ℤ) : Prop :=
  (∀ i, homEval f b.deg r.a r.q =
    r.factors.D i ^ multiplicity (E:=b.E) i * r.factors.Y i) ∧
  r.scalar = r.linear ^ (b.s^12) * r.factors.bez ∧
  r.high = θ^b.cut * r.factors.mass

def Contacts {t : Target b} {a : Frame b} (l : Labels t a) (f : Polynomial ℤ) : Prop :=
  ∀ i, (l.data i).Contact f (l.z i none)

structure Start (b : Budget) (f : Polynomial ℤ) (a q : ℤ) where
  α : ℝ
  c : ℤ
  O : EffectiveRoth.OrderData b.d α b.h c
  hc : |(c:ℝ)| ≤ exp b.h
  hc0 : c ≠ 0
  ha : |a| ≤ q
  hq : (q:ℝ) = exp b.H
  hcop : IsCoprime a q
  hbad : |(c:ℝ)*a - c*α*q| ≤ exp ((1-b.u)*b.H+b.h)
  hheight : height f ≤ b.h
  hdeg : f.natDegree ≤ b.deg
  hv : homEval f b.deg a q ≠ 0
  facts : Factors b.E b.A
  good : facts.Good (homEval f b.deg a q)
  gap : b.gap = ⌊b.k * log (facts.mass:ℝ) / b.H⌋₊

end EffectiveGranville.Descent
