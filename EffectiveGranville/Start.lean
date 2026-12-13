module

public import EffectiveGranville.StartHelper

/-! Fixed arithmetic labels for the target and the entire helper frame. -/

public section
namespace EffectiveGranville.Descent

/-- The star carries the original short rows. Every helper realizes the
same contact identities, with all digits congruent at the required precision. -/
theorem start_labels {b : Budget} {f : Polynomial ℤ} {a q : ℤ} (r : Start b f a q)
    (fr : Frame b) (avoid : ∀ i, ¬ (fr.P.prime i : ℤ) ∣ homEval f b.deg a q) :
    ∃ (t : Target b) (l : Labels t fr), Contacts l f := by
  obtain ⟨t,ta,tq,tf,ht⟩ := r.target
  have helper (i : Fin fr.P.σ.N) :
      ∃ z : b.Axis → ℤ, ∃ v : Values b, v.Equations t.O.F t.c t.N ∧
        v.Contact f (z none) ∧ b.read z = v.val ∧
        (∀ x, (fr.P.prime i:ℤ)^b.s ∣ z x - t.z x) ∧
        ∀ x, |z x| ≤ (fr.P.prime i:ℤ)^(b.k^20) := by
    obtain ⟨c⟩ := Lifting.core_exists r t ta tq tf (fr.primes i) (fr.lo i) (avoid i)
    exact c.helper (fr.primes i).two_le ht
  choose w v he hc hd hs hb using helper
  let z := fun i => if i = fr.P.star then t.z else w i
  let data := fun i => if i = fr.P.star then t.r else v i
  have eqs (i) : (data i).Equations t.O.F t.c t.N := by
    unfold data
    split
    · exact t.eqs
    · exact he i
  have decode (i) : b.read (z i) = (data i).val := by
    unfold data z
    split
    · exact t.decode
    · exact hd i
  have sim (i x) : (fr.P.prime i:ℤ)^b.s ∣ z i x - t.z x := by
    unfold z
    split
    · simp
    · exact hs i x
  have tiny (i) (hi : i ≠ fr.P.star) (x) : |z i x| ≤ (fr.P.prime i:ℤ)^(b.k^20) := by
    rw [show z i = w i from ite_eq_right hi]
    exact hb i x
  let l : Labels t fr :=
    ⟨z,data,ite_eq_left rfl,ite_eq_left rfl,eqs,decode,sim,tiny⟩
  refine ⟨t,l,fun i => ?_⟩
  change (data i).Contact f (z i none)
  unfold data z
  split
  · exact ht
  · exact hc i

end EffectiveGranville.Descent
