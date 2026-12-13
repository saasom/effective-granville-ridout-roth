module

public import EffectiveGranville.Statement
import EffectiveGranville.Raw
import EffectiveGranville.Assembly
import EffectiveGranville.Charts
import EffectiveGranville.Reduction
import EffectiveGranville.Start
import EffectiveGranville.Split

/-! Simultaneous split primes supply the joint seeds needed for the probe contradiction. -/

namespace EffectiveGranville.Descent
open Filter Polynomial OAI.NumberTheory.ABC.Witt

private theorem abundant {b : Budget} {t : Target b} {a : Frame b} [NeZero b.s]
    {f : Polynomial ℤ} (l : Labels t a) (hs : b.Supports) (hd : 0 < b.deg)
    (hc : Contacts l f) (h : SplitAt f b.deg t) : Abundant l := by
  intro B hB
  have primes := h (t.c * t.N * B) (mul_ne_zero (mul_ne_zero t.hc0 t.hn) hB)
  refine (primes.and_eventually (eventually_gt_atTop b.L)).mono ?_
  rintro p ⟨⟨inst,hn,⟨r⟩,y,hinj,hy⟩,hp⟩
  simp only [Int.cast_mul, ne_eq, mul_eq_zero, not_or] at hn
  obtain ⟨⟨hct,hN⟩,hB'⟩ := hn
  refine ⟨inst,hB',fun j => W.base (y j),hinj,?_,raw_seed l hs hc r hd hp hct hN y hy⟩
  intro j
  change aeval (W.base.toIntAlgHom (y j)) t.O.F = 0
  rw [aeval_algHom_apply, hy, map_zero]

/-- The strong radical inequality for primitive squarefree binary forms. -/
public theorem strong : GranvilleStrong := by
  apply granville_of_normalized
  apply normalized_of_ready
  intro b f a q hs hd hsep hgap start fr avoid
  let : NeZero b.s := ⟨(lt_of_lt_of_le (by decide) b.hs).ne'⟩
  obtain ⟨t,l,hc⟩ := start_labels start fr avoid
  have h := split_at f b.deg hd start.hdeg hgap hsep t
  exact contradict_labels l (abundant l hs (lt_of_lt_of_le (by decide) hd) hc h)

end EffectiveGranville.Descent
