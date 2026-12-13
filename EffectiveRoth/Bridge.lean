module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.CertifiedProbes
import OAI.NumberTheory.EffectiveVojta.Obstruction.NetworkExistence
import OAI.NumberTheory.EffectiveVojta.Obstruction.ObstructionOfNetworks
import OAI.NumberTheory.ABC.Witt.WeightsBasic

/- A fixed input admitting probes at unbounded T would contradict
the one-target obstruction. Monotonicity aligns the certificate degree
and radius with the obstruction parameters. -/
open OAI.NumberTheory.EffectiveVojta.Obstruction OAI.NumberTheory.ABC Filter
namespace EffectiveRoth

public theorem impossible (P : ProbeParameters) (w : Inputs P) (g : ℕ)
    (c radius : ℝ) (hc : c ≤ P.σ.Cstar) (hr : P.σ.rho ≤ radius)
    (families : ∃ᶠ T : ℕ in atTop, ∃ d : Probes P T,
      Fintype.card d.Row ≤ T ^ g ∧ Fintype.card d.Col ≤ T ^ g ∧
      ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
        HasCert (fun i x => (w.z i x : Witt.W p P.s (ZMod p)))
          (fun i a => (d.probe i a).map Int.cast) false P.star
          (c * T * (p : ℝ) ^ (P.s - 1)) (radius * T * (p : ℝ) ^ (P.s - 1))) :
    False := by
  apply probe_obstruction_of_networks PrimeTransport.networks_exist P w
  refine ⟨g, families.mono ?_⟩
  rintro T ⟨d,rows,cols,primes⟩
  refine ⟨d,rows,cols,primes.mono ?_⟩
  rintro p ⟨inst,G,deg,eqv,id⟩
  have hm : ∀ x y : ℝ, x ≤ y →
      x * T * (p : ℝ) ^ (P.s - 1) ≤ y * T * (p : ℝ) ^ (P.s - 1) :=
    fun _ _ h => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
      (pow_nonneg (Nat.cast_nonneg _) _)
  exact ⟨inst, G, fun i j => (deg i j).mono (hm _ _ hc),
    fun i a j k => Witt.High.mono (eqv i a j k) (hm _ _ hr),
    fun j k => Witt.High.mono (id j k) (hm _ _ hr)⟩

end EffectiveRoth
