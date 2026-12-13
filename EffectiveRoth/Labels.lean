module

public import EffectiveRoth.Helpers
public import EffectiveRoth.Bridge
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Tactic.Linarith

/-! Fixed integer inputs of the one-target obstruction. -/

@[expose] public section
noncomputable section
namespace EffectiveRoth
open Real OAI.NumberTheory.EffectiveVojta.Obstruction

structure Frame (b : Budget) where
  P : ProbeParameters
  hs : P.s = b.s
  hK : P.K = b.k
  hX : P.X = b.X
  hH : P.H = b.obs
  hS : P.σ.S = (b.L : ℝ)^200
  hn : exp (b.k:ℝ) ≤ P.σ.n
  dyadic : ∃ r : ℕ, b.k^2 = 2^r
  mult : (b.k^2)^2 ∣ P.σ.n
  lo : ∀ i, (b.k:ℝ)^100 * b.h ≤ log (P.prime i)
  hi : ∀ i, log (P.prime i) ≤ exp (-399*(b.X:ℝ))*b.obs
  primes : ∀ i, (P.prime i).Prime

theorem ExceptionData.frame (e : ExceptionData) : Nonempty (Frame e.budget) := by
  have hc : rothCutoff e.f.natDegree e.m ≤ e.budget.obs :=
    (le_mul_of_one_le_left (cutoff_pos _ _).le e.hh).trans (e.large.le.trans e.budget.obs_ge)
  obtain ⟨p,hp,inj,hlo,hhi⟩ := Bounds.helpers e.hd e.m_pos hc
  let P := Bounds.parameters e.hd e.m_pos _ hc p hp inj hlo hhi
  refine ⟨⟨P,rfl,rfl,?_,rfl,?_,Bounds.exp_k_le_n _ _,Bounds.Q_dyadic _ _,
    Bounds.n_mult _ _,?_,hhi,hp⟩⟩
  · exact Bounds.scale_X e.hd e.m_pos
  · exact Nat.cast_pow _ _
  · intro i
    exact (Bounds.k_budget e.hd e.m_pos e.hh
      (e.large.le.trans e.budget.obs_ge)).trans (hlo i)

structure Labels {b : Budget} (t : Target b) (a : Frame b) where
  z : Fin a.P.σ.N → b.Axis → ℤ
  data : Fin a.P.σ.N → Values b
  star : z a.P.star = t.z
  data_star : data a.P.star = t.r
  eqs : ∀ i, (data i).Equations t.O.F t.c t.N (z i none)
  decode : ∀ i, b.read (z i) = (data i).val
  sim : ∀ i x, (a.P.prime i:ℤ)^b.s ∣ z i x - t.z x
  tiny : ∀ i, i ≠ a.P.star → ∀ x, |z i x| ≤ (a.P.prime i:ℤ)^(b.k^20)

namespace Labels
variable {b : Budget} {t : Target b} {a : Frame b}

theorem exists_labels (t : Target b) (a : Frame b) : Nonempty (Labels t a) := by
  choose w r he hd hs ht using fun i => t.helper (a.P.prime i) (a.primes i) (a.lo i)
  refine ⟨⟨fun i => if i = a.P.star then t.z else w i,
    fun i => if i = a.P.star then t.r else r i,
    ite_eq_left rfl, ite_eq_left rfl, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    split
    · rw [t.base]; exact t.eqs
    · exact he i
  · intro i
    split
    · exact t.decode
    · exact hd i
  · intro i x
    split
    · simp
    · exact hs i x
  · intro i hi x
    rw [ite_eq_right hi]
    exact ht i x

def inputs (l : Labels t a) : Inputs a.P where
  Axis := b.Axis
  axisDec := Classical.typeDecidableEq _
  Q := b.k^2
  two_le_Q := by scl only [b.hk0]
  power_two := a.dyadic
  card_le_Q := b.card_bound
  n_mult := a.mult
  z := l.z
  small x := by rw [l.star,a.hH,a.hK]; exact b.small_label _ (t.bound _)
  tiny i hi x := by
    rw [a.hX, a.hH]
    exact b.tiny_label _ (a.primes i).two_le (a.hi i) _ (l.tiny i hi x)
  sim i _ x := by rw [a.hs, l.star]; exact l.sim i x

end Labels

theorem ExceptionData.fixed (e : ExceptionData) :
    ∃ (t : Target e.budget) (a : Frame e.budget), Nonempty (Labels t a) := by
  obtain ⟨t⟩ := e.target
  obtain ⟨a⟩ := e.frame
  exact ⟨t,a,Labels.exists_labels t a⟩

end EffectiveRoth
