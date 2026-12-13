module

public import EffectiveGranville.Lengths
public import EffectiveRoth.ShortRowsDigits
public import Mathlib.Algebra.MvPolynomial.Eval
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Tactic.Linarith

/-! Shared label axes for the target and every helper. All digits are
independent variables, even when the corresponding target digit is zero. -/

@[expose] public section
noncomputable section
open EffectiveRoth
namespace EffectiveGranville.Descent
open Real

namespace Budget
variable (b : Budget)

abbrev RowIx := Fin (b.L+1)
abbrev Mark := Fin (b.E^2-1)
abbrev Extra := Fin 3 ⊕ (Fin 3 × b.Mark)
abbrev More := Unit ⊕ Unit ⊕ b.Extra
abbrev Entry := Fin 2 ⊕ Fin b.d ⊕ Fin b.d ⊕ b.RowIx ⊕
  (b.RowIx × b.RowIx) ⊕ (b.RowIx × b.RowIx) ⊕ b.More

def len : b.Entry → ℕ :=
  Sum.elim (fun _ => b.k+2) <| Sum.elim (fun _ => b.Dg) <|
    Sum.elim (fun _ => b.Dy) <| Sum.elim (fun _ => b.Dmax) <|
      Sum.elim (fun _ => b.Dv) <| Sum.elim (fun _ => b.Dmax) <|
        Sum.elim (fun _ => b.Dhi) (Sum.elim (fun _ => 1) (fun _ => b.Dmax))

def more (i : b.More) : b.Entry :=
  .inr (.inr (.inr (.inr (.inr (.inr i)))))
def hiIx := b.more (.inl ())
def scalarIx := b.more (.inr (.inl ()))
def extraIx (i : b.Extra) := b.more (.inr (.inr i))
theorem hi_le : b.Dhi ≤ b.Dmax := by
  unfold Dhi Dmax
  rw [mul_add, mul_one]
  have := b.hk0
  omega

abbrev Axis := Option ((i : b.Entry) × Fin (b.len i))

theorem len_pos (i : b.Entry) : 0 < b.len i := by
  rcases i with i | i | i | i | i | i | i | i | i
  · change 0 < b.k+2; omega
  · exact b.dg_pos
  · exact b.dy_pos
  · exact b.dmax_pos
  · exact b.dv_pos
  · exact b.dmax_pos
  · change 0 < b.Dhi; unfold Dhi; omega
  · exact Nat.one_pos
  · exact b.dmax_pos

theorem len_le (i : b.Entry) : b.len i ≤ b.Dmax := by
  rcases i with i | i | i | i | i | i | i | i | i
  · exact b.k_le_max
  · exact b.dg_le.trans ((Nat.le_add_right _ _).trans b.k_le_max)
  · exact b.dy_le.trans b.k_le_max
  · exact le_rfl
  · exact b.dv_le
  · exact le_rfl
  · exact b.hi_le
  · exact b.dmax_pos
  · exact le_rfl

theorem card_bound : Fintype.card b.Axis ≤ b.k^2 := by
  rw [Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => b.len_le i)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  refine le_trans (Nat.add_le_add_right h 1) ?_
  simp only [Entry, RowIx, More, Extra, Mark, Fintype.card_unit, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  scl unfold [Dmax,M] only [b.hds, b.he2, Nat.sub_le (b.E^2) 1, b.hsL, b.hk, b.hL0]

def code (i : b.Entry) : MvPolynomial b.Axis ℤ :=
  ∑ j : Fin (b.len i), MvPolynomial.X (some ⟨i,j⟩) * MvPolynomial.X none ^ j.val

def read (z : b.Axis → ℤ) (i : b.Entry) := MvPolynomial.eval z (b.code i)

theorem read_eq (z : b.Axis → ℤ) (i : b.Entry) :
    b.read z i = fromDigits (z none) (fun j : Fin (b.len i) => z (some ⟨i,j⟩)) := by
  simp [read, code, fromDigits]

theorem encode (v : b.Entry → ℤ) (hv : ∀ i, |v i| < b.θ^(b.len i)) :
    ∃ z : b.Axis → ℤ, z none = b.θ ∧ b.read z = v ∧ ∀ x, |z x| ≤ b.θ := by
  choose d hd hsize using fun i => signed_digits _ _ _ b.hbase (hv i)
  let z : b.Axis → ℤ := fun x => x.elim b.θ (fun a => d a.1 a.2)
  refine ⟨z, rfl, funext fun i => ?_, ?_⟩
  · rw [read_eq]; exact hd i
  · rintro (_ | ⟨i,j⟩)
    · change |b.θ| ≤ b.θ
      rw [abs_of_nonneg (by linarith [b.hbase] : 0 ≤ b.θ)]
    · exact (hsize i j).le

theorem encode_helper (z : b.Axis → ℤ) (v : b.Entry → ℤ) (m θ : ℤ)
    (hm : 1 ≤ m) (hθ : |θ| ≤ m) (hc : m ∣ θ - z none)
    (hv : ∀ i, m ∣ v i - b.read z i) :
    ∃ w : b.Axis → ℤ, w none = θ ∧ b.read w = v ∧ (∀ x, m ∣ w x - z x) ∧
      ∀ i j, |w (some ⟨i,j⟩)| ≤ |v i| + b.len i * m^(b.len i) := by
  simp only [read_eq] at hv
  choose d hd hr hsize using fun i => lift_digits _ _ _ _ _ _ (b.len_pos i) hm hθ hc (hv i)
  let w : b.Axis → ℤ := fun x => x.elim θ (fun a => d a.1 a.2)
  refine ⟨w, rfl, funext fun i => ?_, ?_, hsize⟩
  · rw [read_eq]; exact hd i
  · rintro (_ | ⟨i,j⟩)
    · exact hc
    · exact hr i j

end Budget

structure Values (b : Budget) where
  high : ℤ
  scalar : ℤ
  extra : b.Extra → ℤ
  a : ℤ
  q : ℤ
  g : Fin b.d → ℤ
  y : Fin b.d → ℤ
  u : b.RowIx → ℤ
  v : Matrix b.RowIx b.RowIx ℤ
  w : Matrix b.RowIx b.RowIx ℤ

namespace Values
variable {b : Budget} (r : Values b)

def val : b.Entry → ℤ :=
  Sum.elim (fun i => if i = 0 then r.a else r.q) <|
    Sum.elim r.g <| Sum.elim r.y <| Sum.elim r.u <|
      Sum.elim (fun x => r.v x.1 x.2) <| Sum.elim (fun x => r.w x.1 x.2) <|
        Sum.elim (fun _ => r.high) (Sum.elim (fun _ => r.scalar) r.extra)

def Equations (F : Polynomial ℤ) (c N : ℤ) : Prop :=
  OrderIdentity F b.E c r.a r.q N r.g r.y ∧
  ∀ j i, r.v j i = r.u j * r.scalar * r.a^i.val * r.q^(b.L-i.val) + r.high * r.w j i

end Values
end EffectiveGranville.Descent
