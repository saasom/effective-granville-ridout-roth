module

public import EffectiveGranville.Helpers
public import EffectiveRoth.Bridge
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Tactic.Linarith

/-! Fixed integer inputs of the one-target obstruction. -/

@[expose] public section
noncomputable section
open EffectiveRoth
namespace EffectiveGranville.Descent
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

structure Labels {b : Budget} (t : Target b) (a : Frame b) where
  z : Fin a.P.σ.N → b.Axis → ℤ
  data : Fin a.P.σ.N → Values b
  star : z a.P.star = t.z
  data_star : data a.P.star = t.r
  eqs : ∀ i, (data i).Equations t.O.F t.c t.N
  decode : ∀ i, b.read (z i) = (data i).val
  sim : ∀ i x, (a.P.prime i:ℤ)^b.s ∣ z i x - t.z x
  tiny : ∀ i, i ≠ a.P.star → ∀ x, |z i x| ≤ (a.P.prime i:ℤ)^(b.k^20)

namespace Labels
variable {b : Budget} {t : Target b} {a : Frame b}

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

end EffectiveGranville.Descent
