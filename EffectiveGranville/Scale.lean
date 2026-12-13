module
public import EffectiveGranville.Contacts

/-! The cost of all real and finite directions in the auxiliary theorem. -/

@[expose] public section
namespace EffectiveGranville.Descent
open Real
def Budget.Supports (b : Budget) : Prop :=
  (2*(8*b.A+1))^(4^(b.s-1)) ≤ b.L ∧
  12 + 8 * ((b.d : ℝ) + b.deg) ≤ 1 / (b.E : ℝ) * log b.s

def Normalized : Prop :=
  ∀ (f : Polynomial ℤ) (d : ℕ), f.IsPrimitive → (f.map (Int.castRingHom ℚ)).Separable →
  f.natDegree ≤ d → d ≤ f.natDegree + 1 → 3 ≤ d →
  ∀ (m : ℕ), 1 ≤ m → ∀ (a q : ℤ), |a| ≤ q → 0 < q → IsCoprime a q → homEval f d a q ≠ 0 →
  height f * granvilleCutoff d m < log q →
  (d:ℝ)*log q - Real.log (rad (homEval f d a q).natAbs) < (2+1/(m:ℝ)/2)*log q

def Ready : Prop :=
  ∀ (b : Budget) (f : Polynomial ℤ) (a q : ℤ), b.Supports → 3 ≤ b.deg →
  (f.map (Int.castRingHom ℚ)).Separable → b.deg ≤ f.natDegree + 1 →
  Start b f a q → ∀ (fr : Frame b), (∀ i, ¬ (fr.P.prime i : ℤ) ∣ homEval f b.deg a q) → False
end EffectiveGranville.Descent
