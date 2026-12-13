module

public import EffectiveGranville.Pair

/-! Interface between the integral trace and the two probe alternatives. -/

@[expose] public section
noncomputable section
open EffectiveRoth
namespace EffectiveGranville.Descent
open MvPolynomial
variable {b : Budget} {t : Target b} {a : Frame b} {T : ℕ}

def polyValue {d : ℕ} {K : Type} [CommRing K] (v : Fin d → ℤ) (x : K) :=
  Polynomial.aeval x (powerPoly v)

structure TraceBasis (t : Target b) (T : ℕ) where
  mass : Fin b.d → ℤ
  row : Fin b.d → b.LowRow T → Fin b.d → MvPolynomial b.Axis ℤ
  mass_eq : ∀ {K : Type} [Field K] (x : Fin b.d → K),
    Function.Injective x → (∀ i, Polynomial.aeval (x i) t.O.F = 0) →
    ∀ r, (mass r : K) = ∑ j, x j ^ r.val
  row_eq : ∀ {K : Type} [Field K] (x : Fin b.d → K),
    Function.Injective x → (∀ i, Polynomial.aeval (x i) t.O.F = 0) →
    ∀ r I n z (k : b.FullCol T),
      (((translate z (row r I n)).coeff k.val : ℤ) : K) =
        ∑ j, x j ^ r.val * x j ^ n.val * b.lowEntry T (x j) z I k

namespace TraceBasis
variable (u : TraceBasis t T)

def total (v : Fin b.d → ℤ) : ℤ := ∑ n, v n * u.mass n
def low (v : Fin b.d → ℤ) (z : b.Axis → ℤ) (r : Fin b.d)
    (I : b.LowRow T) (k : b.FullCol T) : ℤ :=
  ∑ n, v n * (translate z (u.row r I n)).coeff k.val

def stack (v : Fin b.d → ℤ) (z : b.Axis → ℤ) (alt : Bool) :
    Matrix (b.Row T) (b.FullCol T) ℤ :=
  Matrix.of fun i k => Sum.elim
    (fun I => if alt then u.total v * b.highEntry T z I k else 0)
    (fun y => if alt then 0 else u.low v z y.1 y.2 k) i

def target (v : Fin b.d → ℤ) (alt : Bool) : Matrix (b.Row T) (b.Col T) ℤ :=
  (u.stack v t.z alt).submatrix id (b.restrictCol T)

def helper (v : Fin b.d → ℤ) (z : b.Axis → ℤ)
    (M : Matrix (b.FullCol T) (b.Col T) ℤ) : Matrix (b.Row T) (b.Col T) ℤ :=
  (u.stack v z false - u.stack v z true) * M

def probes (l : Labels t a) (v : Fin b.d → ℤ)
    (w : Fin a.P.σ.N → Fin b.d → ℤ)
    (M : Fin a.P.σ.N → Matrix (b.FullCol T) (b.Col T) ℤ)
    (i : Fin a.P.σ.N) (alt : Bool) : Matrix (b.Row T) (b.Col T) ℤ :=
  if i = a.P.star then u.target v alt else if alt then 0 else u.helper (w i) (l.z i) (M i)

variable {K : Type} [Field K] (x : Fin b.d → K) (hx : Function.Injective x)
  (hr : ∀ j, Polynomial.aeval (x j) t.O.F = 0)
include hx hr

theorem cast_total (v : Fin b.d → ℤ) :
    (u.total v : K) = ∑ j, polyValue v (x j) := by
  simp only [total, Int.cast_sum, Int.cast_mul, u.mass_eq x hx hr, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [polyValue,powerPoly]

theorem cast_low (v : Fin b.d → ℤ) (z : b.Axis → ℤ) (r : Fin b.d)
    (I : b.LowRow T) (k : b.FullCol T) :
    (u.low v z r I k : K) =
      ∑ j, x j ^ r.val * polyValue v (x j) * b.lowEntry T (x j) z I k := by
  simp only [low, Int.cast_sum, Int.cast_mul, u.row_eq x hx hr, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [polyValue,powerPoly,map_sum,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,
    algebraMap_int_eq,Int.coe_castRingHom,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

end TraceBasis
end EffectiveGranville.Descent
