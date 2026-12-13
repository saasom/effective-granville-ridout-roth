module

public import EffectiveGranville.StartCore
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Recompute the two scalar entries and every short row at a lifted
pair, and encode the resulting values without changing the digit residues. -/

public section
namespace EffectiveGranville.Descent.Lifting.Core

variable {b : Budget} {f : Polynomial ℤ} {t : Target b} {ℓ : ℕ}

theorem helper (c : Core t f ℓ) (hl : 2 ≤ ℓ) (ht : t.r.Contact f (t.z none)) :
    ∃ z : b.Axis → ℤ, ∃ v : Values b, v.Equations t.O.F t.c t.N ∧
      v.Contact f (z none) ∧ b.read z = v.val ∧
      (∀ x, (ℓ:ℤ)^b.s ∣ z x - t.z x) ∧ ∀ x, |z x| ≤ (ℓ:ℤ)^(b.k^20) := by
  let m := ℓ^b.s
  have : NeZero (ℓ^b.s) := ⟨by positivity⟩
  have hm : 1 ≤ (ℓ:ℤ)^b.s := one_le_pow₀ (by omega)
  let θ := res m (t.z none)
  let x := res m (t.r.extra (.inl 0))
  let y := res m (t.r.extra (.inl 1))
  let high := θ^b.cut * c.p.mass
  let scalar := (c.A*x + c.Q*y)^(b.s^12) * c.p.bez
  let u := fun j => res m (t.r.u j)
  let w := fun j i => res m (t.r.w j i)
  let v : Matrix b.RowIx b.RowIx ℤ := Matrix.of fun j i =>
    u j * scalar * c.A^i.val * c.Q^(b.L-i.val) + high * w j i
  let R : Values b := ⟨high,scalar,pack b x y c.p,c.A,c.Q,c.g,c.y,u,v,Matrix.of w⟩
  have hres (n : ℤ) : (res m n : ZMod m) = n := res_cast _
  have hmod (n : ℤ) : |res m n| ≤ (ℓ:ℤ)^b.s := res_le (b:=b) hl _
  have hhigh : (high : ZMod m) = t.r.high := by
    rw [ht.2.2]
    simp only [high, θ, Int.cast_mul, Int.cast_pow, hres, c.mass_cast]
  have hscalar : (scalar : ZMod m) = t.r.scalar := by
    rw [ht.2.1]
    simp only [scalar, x, y, Values.linear, Int.cast_mul, Int.cast_add, Int.cast_pow,
      hres, c.a_cast, c.q_cast, c.bez_cast]
  have hvc (j i) : (v j i : ZMod m) = t.r.v j i := by
    rw [t.eqs.2]
    simp only [v, Matrix.of_apply, u, w, Int.cast_mul, Int.cast_add, Int.cast_pow,
      hres, c.a_cast, c.q_cast, hscalar, hhigh]
  have hcon : ∀ i, (ℓ:ℤ)^b.s ∣ R.val i - b.read t.z i := by
    rw [t.decode]
    intro i
    apply dvd_of_cast (b:=b)
    rcases i with i | i | i | i | ⟨j,i⟩ | ⟨j,i⟩ | i | i | i
    · change ((if i = 0 then c.A else c.Q : ℤ) : ZMod m) =
        ((if i = 0 then t.r.a else t.r.q : ℤ) : ZMod m)
      split
      · exact c.a_cast
      · exact c.q_cast
    · exact c.g_cast i
    · exact c.y_cast i
    · exact hres _
    · exact hvc j i
    · exact hres _
    · exact hhigh
    · exact hscalar
    · exact c.extra_cast i
  have hθ : (ℓ:ℤ)^b.s ∣ θ - t.z none := dvd_of_cast (b:=b) (hres _)
  obtain ⟨z,hz,hr,hs,hsize⟩ := b.encode_helper t.z R.val _ θ hm (hmod _) hθ hcon
  refine ⟨z, R, ⟨c.eq,fun _ _ => rfl⟩, ?_, hr, hs, ?_⟩
  · rw [hz]
    exact ⟨c.contact,rfl,rfl⟩
  have hm' : (ℓ:ℤ)^b.s ≤ (ℓ:ℤ)^(b.k^10) := by
    scl only [hl,b.hsL,b.hLk,b.hk0]
  have h₆ : (ℓ:ℤ)^(b.s^6) ≤ (ℓ:ℤ)^(b.k^10) := by
    scl only [hl,b.hsL,b.hLk,b.hk0]
  have h₈ : (ℓ:ℤ)^(b.s^8) ≤ (ℓ:ℤ)^(b.k^10) := by
    scl only [hl,b.hsL,b.hLk,b.hk0]
  have h₄ : (ℓ:ℤ)^(b.k^4) ≤ (ℓ:ℤ)^(b.k^10) := by
    scl only [hl,b.hk0]
  have hh : |high| ≤ (ℓ:ℤ)^(b.k^4) :=
    b.helper_high_size hl (hmod _) (b.part_size hl c.D_le _)
  have hsc : |scalar| ≤ (ℓ:ℤ)^(b.k^4) :=
    b.helper_scalar_size hl c.a_le c.q_le (hmod _) (hmod _)
      (b.bez_size hl c.D_le c.w_le c.z_le)
  have hv : ∀ i, |R.val i| ≤ (ℓ:ℤ)^(b.k^10) := by
    rintro (i | i | i | i | ⟨j,i⟩ | ⟨j,i⟩ | i | i | i)
    · change |if i = 0 then c.A else c.Q| ≤ _
      split
      · exact c.a_le.trans h₆
      · exact c.q_le.trans h₆
    · exact (c.g_le i).trans hm'
    · exact (c.y_le i).trans h₆
    · exact (hmod _).trans hm'
    · exact b.helper_row_size hl i hh hsc c.a_le c.q_le (hmod _) (hmod _)
    · exact (hmod _).trans hm'
    · exact hh.trans h₄
    · exact hsc.trans h₄
    · exact pack_bound (b:=b) (p:=c.p) ((hmod _).trans hm') ((hmod _).trans hm')
        (c.z_le.trans hm') (fun j => (c.D_le j).trans hm') (fun j => (c.Y_le j).trans h₈)
        (fun j => (c.w_le j).trans hm') i
  rintro (_ | ⟨i,j⟩)
  · rw [hz]
    exact (hmod _).trans (by scl only [hl,b.hsL,b.hLk,b.hk0])
  · exact (hsize i j).trans ((add_le_add_left (hv i) _).trans (b.full_cost ℓ hl i))

end EffectiveGranville.Descent.Lifting.Core
