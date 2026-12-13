module

public import EffectiveGranville.Scale
import EffectiveGranville.Arch
import EffectiveGranville.Factorization
import EffectiveGranville.ReductionBounds
import EffectiveGranville.ReductionWindow
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! From a normalized violation of Granville's inequality to the data of the
coordinate descent, with the real order and the finite factors chosen independently. -/

namespace EffectiveGranville.Descent
open Real EffectiveRoth.Bounds

private theorem log_value {f : Polynomial ℤ} {d : ℕ} {a q : ℤ}
    (hf : f ≠ 0) (hd : f.natDegree ≤ d) (ha : |a| ≤ q) (hq : 0 < q)
    (hv : homEval f d a q ≠ 0) (hh : height f ≤ log q) :
    log |(homEval f d a q : ℝ)| ≤ ((d:ℝ)+1)*log q := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have ha' : |(a:ℝ)| ≤ q := by exact_mod_cast ha
  have hc : coeffNorm f ≤ (q:ℝ) := by
    rw [← exp_log hq']
    exact (EffectiveRoth.norm_exp hf).trans (exp_le_exp.mpr hh)
  apply (log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr hv))).mpr
  rw [add_mul, one_mul, exp_add, exp_nat_mul, exp_log hq', mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (pow_nonneg hq'.le _))
  rw [homEval, Int.cast_sum, coeffNorm, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hid := (Polynomial.le_natDegree_of_mem_supp i hi).trans hd
  simp only [Int.cast_mul, Int.cast_pow, abs_mul, abs_pow, abs_of_pos hq', mul_assoc]
  calc
    _ ≤ |(f.coeff i:ℝ)| * ((q:ℝ)^i * (q:ℝ)^(d-i)) := by gcongr
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hid]

/-- Descent on the chart with positive denominator and numerator of no larger modulus. -/
public theorem normalized_of_ready (h : Ready) : Normalized := by
  intro f d _ hsep hdeg hdeg' hd m hm a q ha hq hcop hv hlarge
  by_contra! hbad
  have hd2 : 2 ≤ d := by omega
  have hf : f ≠ 0 := by
    intro e
    simp [e, homEval] at hv
  have hh : 1 ≤ height f := EffectiveRoth.height_one hf
  have hlarge' : height f * EffectiveRoth.rothCutoff d m ≤ log q := hlarge.le
  have hcut := (le_mul_of_one_le_left (EffectiveRoth.cutoff_pos d m).le hh).trans hlarge'
  have hpos : 0 < log q := (EffectiveRoth.cutoff_pos d m).trans_le hcut
  have hheight : height f ≤ log q :=
    (le_mul_of_one_le_right (zero_le_one.trans hh) (one_le_exp (exp_pos _).le)).trans hlarge'
  have hval := log_value hf hdeg ha hq hv hheight
  obtain ⟨r,α,c,u,⟨O⟩,hr,hrd,hc0,hc,hu,hur,hlin,harch⟩ :=
    arch_contact f d hsep hdeg hdeg' hd a q ha hq hv hpos
  have hK : height f ≤ (d:ℝ)^10 * height f :=
    le_mul_of_one_le_left (zero_le_one.trans hh)
      (one_le_pow₀ (by exact_mod_cast (show 1 ≤ d by omega)))
  have hw := order_window hd2 hm hh hlarge'
  have hH : (k d m:ℝ)^100 * ((d:ℝ)^10 * height f) ≤ log q :=
    hw.trans (mul_le_of_le_one_left hpos.le (exp_le_one_iff.mpr (by
      linarith only [X_one hd2 hm])))
  have hds := degree_le_length d hm
  have hes : E m ≤ s d m := length_multiple hd2 m
  have hsk := (length_le_S d m).trans (S_le_k _ _)
  have hkX := (k_le_n d m).trans (n_le_X hd2 hm)
  have hE : 10000 ≤ E m := Nat.le_mul_of_pos_right _ hm
  have hA : E m ≤ (s d m)^6 := hes.trans (Nat.le_self_pow (by decide) _)
  obtain ⟨facts,good⟩ := exists_factors _ _ hE hA _ hv
  obtain ⟨hmass,hgain⟩ := good.2.2.2.2.2.2.2.2
  let b : Budget := {
    d := r
    m := m
    s := s d m
    E := E m
    L := L d m
    k := k d m
    X := X d m
    h := (d:ℝ)^10 * height f
    H := log q
    u := u
    gap := ⌊k d m * log (facts.mass:ℝ) / log q⌋₊
    deg := d
    hd := hr
    hu := hu
    hu' := hur
    hgap := reduction_gap (length_large hd2 hm) hds (length_power hd2 hm) hpos hval hmass
    hdeg := hds
    he2 := square_le_length hd2 m
    balance := reduction_balance hm rfl hes hsk (hh.trans hK) hH hu harch hbad hgain
    hm := hm
    hs := length_large hd2 hm
    he := rfl
    hds := hrd.trans hds
    hes := hes
    hL := length_power hd2 hm
    hk := S_le_k _ _
    hkX := hkX
    hh := hh.trans hK
    hH := hH }
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  let start : Start b f a q :=
    ⟨α,c,O,hc,hc0,ha,(exp_log hq').symm,hcop,hlin,hK,hdeg,hv,facts,good,rfl⟩
  have hobs : log q ≤ b.obs := b.obs_ge
  have hsize : log |(homEval f d a q : ℝ)| ≤ ((X d m:ℝ)+1)*b.obs := by
    have hdX : (d:ℝ) ≤ X d m := Nat.cast_le.mpr (hds.trans (hsk.trans hkX))
    exact hval.trans (mul_le_mul (add_le_add_left hdX _) hobs hpos.le (by positivity))
  have hc' := hcut.trans hobs
  obtain ⟨p,hp,inj,hlo,hhi,avoid⟩ := helpers_avoiding hd2 hm hc' _ hv hsize
  let P := parameters hd2 hm _ hc' p hp inj hlo hhi
  let fr : Frame b :=
    ⟨P,rfl,rfl,scale_X hd2 hm,rfl,Nat.cast_pow _ _,exp_k_le_n _ _,Q_dyadic _ _,
      n_mult _ _,fun i => (order_window hd2 hm hh (hlarge'.trans hobs)).trans (hlo i),
      hhi,hp⟩
  exact h b f a q (supports_of_rank hd2 hm hrd) hd hsep hdeg' start fr avoid

end EffectiveGranville.Descent
