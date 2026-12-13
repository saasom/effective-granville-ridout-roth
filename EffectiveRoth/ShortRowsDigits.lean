module

public import EffectiveRoth.Interfaces

/-! Short rows (4), signed digits and congruent lifts. Keep the power vector itself as the first row. Each error from
rounding a multiplier can then be eliminated by an exact row operation. -/

namespace EffectiveRoth
open Polynomial Real

private def powerEntry (L : ℕ) (a q : ℤ) (i : ℕ) : ℤ := a^i * q^(L-i)

/-- Shifting the numerator by a multiple of `q^k` preserves all earlier
residues modulo the common denominator `q^(L+1)`. -/
private theorem earlier_entries (L i k : ℕ) (a q : ℤ) (hik : i < k) (hk : k ≤ L) :
    q^(L+1) ∣ q^k * powerEntry L a q i := by
  refine ⟨a^i * q^(k-i-1), ?_⟩
  unfold powerEntry
  rw [mul_left_comm, ← pow_add, mul_left_comm, ← pow_add,
    show k + (L-i) = L+1 + (k-i-1) by omega]

/-- Choose the numerator one base-`q` digit at a time. At the pivot use
Bézout to obtain exactly `q^L`. Thereafter take remainders modulo `q^L`. -/
private theorem triangular_residues (L j : ℕ) (a q : ℤ) (hq : 0 < q)
    (hcop : IsCoprime a q) (k : ℕ) (hjk : j ≤ k) (hk : k ≤ L+1) :
    ∃ m : ℤ, (k = j → m = 0) ∧ ∀ i : ℕ, i < k → ∃ w : ℤ,
      let y := m * powerEntry L a q i + q^(L+1) * w
      |y| ≤ q^L ∧ (i < j → y = 0) ∧ (i = j → y = q^L) := by
  have hp : 0 < q^L := pow_pos hq _
  induction k, hjk using Nat.le_induction with
  | base =>
    refine ⟨0, fun _ => rfl, fun i hi => ⟨0, ?_⟩⟩
    simp [hp.le, hi.ne]
  | succ k hjk ih =>
    obtain ⟨m, hm, hprev⟩ := ih (by omega)
    obtain ⟨b, c, hbc⟩ := hcop.pow_left (m := k)
    let x := m * powerEntry L a q k
    let d : ℤ := if k = j then 1 else -(x / q^L)
    refine ⟨m + d * b * q^k, fun h => by omega, ?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hik | rfl
    · obtain ⟨w, hw⟩ := hprev i hik
      obtain ⟨r, hr⟩ := earlier_entries L i k a q hik (by omega)
      refine ⟨w - d * b * r, ?_⟩
      dsimp only
      rw [add_mul, mul_assoc (d*b), hr,
        show m * powerEntry L a q i + d * b * (q^(L+1) * r) + q^(L+1) * (w - d * b * r)
          = m * powerEntry L a q i + q^(L+1) * w by ring]
      exact hw
    · refine ⟨d * c, ?_⟩
      have hpow : q^i * powerEntry L a q i = a^i * q^L := by
        unfold powerEntry
        rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (by omega : i ≤ L)]
      have heq : (m + d * b * q^i) * powerEntry L a q i + q^(L+1) * (d*c)
          = x + d * q^L := by
        rw [add_mul, mul_assoc (d*b), hpow, pow_succ]
        calc
          _ = x + d * q^L * (b * a^i + c * q) := by dsimp [x]; ring
          _ = _ := by rw [hbc, mul_one]
      dsimp only
      rw [heq]
      by_cases h : i = j
      · have hx : x = 0 := by simp [x, hm h]
        simp [d, h, hx, abs_of_pos hp]
      · have hx : x + d * q^L = x % q^L := by
          simp only [d, h, ↓reduceIte, neg_mul]
          have := Int.ediv_mul_add_emod x (q^L)
          omega
        rw [hx, abs_of_nonneg (Int.emod_nonneg _ hp.ne')]
        exact ⟨(Int.emod_lt_of_pos _ hp).le, fun hl => by omega, fun he => (h he).elim⟩

private theorem powerEntry_bound (L : ℕ) (a q : ℤ) (hq : 1 ≤ q) (ha : |a| ≤ q^2)
    (i : Fin (L+1)) : |powerEntry L a q i.val| ≤ q^(2*L) := by
  unfold powerEntry
  rw [abs_mul, abs_pow, abs_pow, abs_of_pos (show 0 < q by omega)]
  calc
    _ ≤ (q^2)^i.val * q^(L-i.val) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ha _) (by positivity)
    _ = q^(2*i.val+(L-i.val)) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := pow_le_pow_right₀ hq (by omega)

/-- For `u = ⌊tm/Q⌋`, the remainder `c` is the coefficient of the first
row to be added back after scaling the rounded row by `Q`. -/
private theorem rounding_bounds {m Q t x w u c q B : ℤ}
    (hq : 1 ≤ q) (hQ : 0 < Q) (ht : 0 < t) (hm : 0 ≤ m) (hm' : m < Q)
    (hc : 0 ≤ c) (hc' : c < Q) (he : Q * u + c = t * m)
    (hx : |x| ≤ B) (hxt : |x| * q ≤ t) (hy : |m*x + Q*w| * q ≤ Q) :
    Q * (u*x + t*w) + c * x = t * (m*x + Q*w) ∧
      |u*x + t*w| * q ≤ 2 * t ∧ |w| ≤ 1 + B := by
  have hid : Q * (u*x + t*w) + c * x = t * (m*x + Q*w) := by
    calc
      _ = (Q*u+c)*x + t*Q*w := by ring
      _ = _ := by rw [he]; ring
  refine ⟨hid, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hQ
    calc
      _ = |t * (m*x + Q*w) - c*x| * q := by
        rw [← hid, add_sub_cancel_right, abs_mul, abs_of_pos hQ, mul_assoc]
      _ ≤ (|t * (m*x + Q*w)| + |c*x|) * q :=
        mul_le_mul_of_nonneg_right (abs_sub _ _) (by omega)
      _ = t * (|m*x + Q*w| * q) + c * (|x| * q) := by
        rw [abs_mul, abs_mul, abs_of_pos ht, abs_of_nonneg hc]; ring
      _ ≤ t * Q + Q * t := add_le_add (mul_le_mul_of_nonneg_left hy ht.le)
        (mul_le_mul hc'.le hxt (by positivity) hQ.le)
      _ = Q * (2 * t) := by ring
  · apply le_of_mul_le_mul_left _ hQ
    calc
      _ = |m*x + Q*w - m*x| := by rw [add_sub_cancel_left, abs_mul, abs_of_pos hQ]
      _ ≤ |m*x + Q*w| + |m*x| := abs_sub _ _
      _ ≤ Q + Q * B := by
        rw [abs_mul m, abs_of_nonneg hm]
        exact add_le_add ((le_mul_of_one_le_right (abs_nonneg _) hq).trans hy)
          (mul_le_mul hm'.le hx (abs_nonneg _) hQ.le)
      _ = Q * (1 + B) := by ring

/-- The data for one row, including a scale `s` and a correction `c` for the
triangularity proof. The first row needs no correction. -/
private theorem rounded_row (L : ℕ) (a q t : ℤ) (hq : 2 ≤ q) (ht : 2 ≤ t)
    (ha : |a| ≤ q^2) (hcop : IsCoprime a q) (hsize : q^(2*L) * q ≤ t)
    (j : Fin (L+1)) :
    ∃ u s c : ℤ, (0 ≤ u ∧ u < t) ∧ (j = 0 → s = 1 ∧ c = 0) ∧
      ∀ i : Fin (L+1), ∃ w : ℤ,
        let x := powerEntry L a q i.val
        let v := u * x + t * w
        |v| * q ≤ 2*t ∧ |w| ≤ 1 + q^(2*L) ∧ (j = 0 → v = x) ∧
          (i < j → s * v + c * x = 0) ∧ (i = j → s * v + c * x ≠ 0) := by
  have hq₀ : 0 < q := by omega
  have ht₀ : 0 < t := by omega
  have hx (i : Fin (L+1)) := powerEntry_bound L a q (by omega) ha i
  have hxt (i : Fin (L+1)) : |powerEntry L a q i.val| * q ≤ t :=
    (mul_le_mul_of_nonneg_right (hx i) hq₀.le).trans hsize
  by_cases hj : j = 0
  · subst j
    refine ⟨1, 1, 0, by omega, by simp, fun i => ⟨0, ?_⟩⟩
    dsimp only
    simp only [one_mul, mul_zero, add_zero, abs_zero, zero_mul]
    refine ⟨(hxt i).trans (by omega), by positivity, fun _ => trivial,
      fun h => (Fin.not_lt_zero _ h).elim, ?_⟩
    rintro rfl
    simp [powerEntry, hq₀.ne']
  let Q := q^(L+1)
  have hQ : 0 < Q := pow_pos hq₀ _
  obtain ⟨n, _, hn⟩ := triangular_residues L j.val a q hq₀ hcop (L+1) (by omega) le_rfl
  let m := n % Q
  have hm : 0 ≤ m := Int.emod_nonneg _ hQ.ne'
  have hm' : m < Q := Int.emod_lt_of_pos _ hQ
  let u := t * m / Q
  let c := t * m % Q
  have he : Q * u + c = t * m := Int.mul_ediv_add_emod _ _
  refine ⟨u, Q, c, ⟨Int.ediv_nonneg (mul_nonneg ht₀.le hm) hQ.le,
    Int.ediv_lt_of_lt_mul hQ (mul_lt_mul_of_pos_left hm' ht₀)⟩,
    fun h => (hj h).elim, ?_⟩
  intro i
  let x := powerEntry L a q i.val
  obtain ⟨b, hb, hl, hd⟩ := hn i.val i.isLt
  let w := b + n / Q * x
  have hn' : m + Q * (n / Q) = n := Int.emod_add_mul_ediv _ _
  have hy : m*x + Q*w = n*x + Q*b := by
    calc
      _ = (m + Q * (n / Q))*x + Q*b := by dsimp [w]; ring
      _ = _ := by rw [hn']
  have hbound : |m*x + Q*w| * q ≤ Q := by
    rw [hy]
    exact (mul_le_mul_of_nonneg_right hb hq₀.le).trans_eq (pow_succ q L).symm
  obtain ⟨htri, hv, hw⟩ := rounding_bounds (by omega : 1 ≤ q) hQ ht₀ hm hm'
    (Int.emod_nonneg _ hQ.ne') (Int.emod_lt_of_pos _ hQ) he (hx i) (hxt i) hbound
  rw [hy] at htri
  refine ⟨w, hv, hw, fun h => (hj h).elim, ?_, ?_⟩
  · intro hij
    exact htri.trans (by rw [show n*x + Q*b = 0 from hl hij, mul_zero])
  · intro hij
    rw [htri, show n*x + Q*b = q^L from hd (congrArg Fin.val hij)]
    exact mul_ne_zero ht₀.ne' (pow_ne_zero _ hq₀.ne')

/-- Independent short rows satisfying (4). The bound on `t` allows the
power vector itself as row zero, so no inverse estimate is needed. -/
public theorem short_rows (L : ℕ) (a q t : ℤ) (hL : 10 ≤ L) (hq : 2 ≤ q)
    (ha : |a| ≤ q^2) (hcop : IsCoprime a q) (ht : q^(L^2) ≤ t) : ShortRows L a q t := by
  have hq₁ : 1 ≤ q := by omega
  have hsize : q^(2*L) * q ≤ t := by
    rw [← pow_succ]
    exact (pow_le_pow_right₀ hq₁ (by nlinarith : 2 * L + 1 ≤ L^2)).trans ht
  have ht₂ : 2 ≤ t := hq.trans
    ((le_mul_of_one_le_left (by omega) (one_le_pow₀ hq₁)).trans hsize)
  choose u s c hu hsc hrow using rounded_row L a q t hq ht₂ ha hcop hsize
  choose w hvBound hwBound hfirst hl hd using hrow
  let x (i : Fin (L+1)) := powerEntry L a q i.val
  let v := Matrix.of fun j i => u j * x i + t * w j i
  refine ⟨u, v, Matrix.of w, ?_, hu, fun j _ => by rw [mul_assoc (u j)]; rfl,
    hvBound, hwBound⟩
  let B := Matrix.of fun j i => s j * v j i
  let A := Matrix.of fun j i => s j * v j i + c j * x i
  have htri : A.IsUpperTriangular := fun j i hij => hl j i hij
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i i rfl
  obtain ⟨hs₀, hc₀⟩ := hsc 0 rfl
  have hB (i) : B 0 i = x i := by
    change s 0 * v 0 i = x i
    rw [hs₀, one_mul]
    exact hfirst 0 i rfl
  have he : A.det = B.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 hc₀ fun j i => by rw [hB]; rfl
  intro hv
  apply hdet
  rw [he, show B.det = (∏ j, s j) * v.det from Matrix.det_mul_column s v, hv, mul_zero]

private theorem digits_cons {D : ℕ} (θ d : ℤ) (z : Fin D → ℤ) :
    fromDigits θ (Fin.cons d z) = d + θ * fromDigits θ z := by
  unfold fromDigits
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ, Fin.val_succ, pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem unsigned_digits (D : ℕ) (θ x : ℤ) (hθ : 2 ≤ θ) (hx₀ : 0 ≤ x)
    (hx : x < θ^D) : ∃ z : Fin D → ℤ, fromDigits θ z = x ∧ ∀ i, |z i| < θ := by
  induction D generalizing x with
  | zero =>
    rw [pow_zero] at hx
    exact ⟨0, by simp [fromDigits, show x = 0 by omega], fun i => i.elim0⟩
  | succ D ih =>
    have hpos : 0 < θ := by omega
    rw [pow_succ] at hx
    obtain ⟨z, hz, hb⟩ := ih (x / θ) (Int.ediv_nonneg hx₀ hpos.le)
      (Int.ediv_lt_of_lt_mul hpos hx)
    refine ⟨Fin.cons (x % θ) z, ?_, ?_⟩
    · rw [digits_cons, hz, Int.emod_add_mul_ediv]
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero, abs_of_nonneg (Int.emod_nonneg x hpos.ne')]
        exact Int.emod_lt_of_pos x hpos
      | succ i => simpa only [Fin.cons_succ] using hb i

/-- A fixed-length base expansion with signed digits, including the empty expansion. -/
public theorem signed_digits (D : ℕ) (θ x : ℤ) (hθ : 2 ≤ θ) (hx : |x| < θ^D) :
    ∃ z : Fin D → ℤ, fromDigits θ z = x ∧ ∀ i, |z i| < θ := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx
    exact unsigned_digits D θ x hθ h hx
  · rw [abs_of_nonpos h] at hx
    obtain ⟨z, hz, hb⟩ := unsigned_digits D θ (-x) hθ (neg_nonneg.mpr h) hx
    refine ⟨fun i => -z i, ?_, fun i => by simpa only [abs_neg] using hb i⟩
    unfold fromDigits at hz ⊢
    rw [show x = - -x by simp, ← hz, ← Finset.sum_neg_distrib]
    simp only [neg_mul]

/-- Reduce the higher digits modulo `m` and use the units digit to make the
value exact. No invertibility or positivity of the new base is required. -/
public theorem lift_digits (D : ℕ) (θ θ₁ m x : ℤ) (z : Fin D → ℤ) (hD : 0 < D)
    (hm : 1 ≤ m) (hb : |θ₁| ≤ m) (hc : m ∣ θ₁ - θ) (hx : m ∣ x - fromDigits θ z) :
    ∃ w : Fin D → ℤ, fromDigits θ₁ w = x ∧ (∀ i, m ∣ w i - z i) ∧
      ∀ i, |w i| ≤ |x| + D * m^D := by
  cases D with
  | zero => omega
  | succ D =>
    have hm₀ : 0 < m := by omega
    let r : Fin (D+1) → ℤ := fun i => z i % m
    have hr (i) : |r i| ≤ m := by
      dsimp [r]
      rw [abs_of_nonneg (Int.emod_nonneg _ hm₀.ne')]
      exact (Int.emod_lt_of_pos _ hm₀).le
    have hcong : m ∣ fromDigits θ z - fromDigits θ₁ r := by
      unfold fromDigits
      rw [← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro i _
      apply Int.modEq_iff_dvd.mp
      exact (Int.mod_modEq (z i) m).mul ((Int.modEq_iff_dvd.mpr hc).symm.pow _)
    let s := ∑ i : Fin D, r i.succ * θ₁ ^ i.succ.val
    have hsplit : fromDigits θ₁ r = r 0 + s := by
      unfold fromDigits
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, s]
    have hs : |s| ≤ (D : ℤ) * m^(D+1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _i : Fin D, m^(D+1) := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul, abs_pow]
          calc
            _ ≤ m * m^i.succ.val :=
              mul_le_mul (hr _) (pow_le_pow_left₀ (abs_nonneg _) hb _)
                (by positivity) hm₀.le
            _ = m^(i.succ.val+1) := (pow_succ' _ _).symm
            _ ≤ _ := pow_le_pow_right₀ hm i.succ.isLt
        _ = _ := by simp
    refine ⟨Fin.cons (x - s) (fun i => r i.succ), ?_, ?_, ?_⟩
    · unfold fromDigits
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ]
      exact sub_add_cancel x s
    · intro i
      have hri := Int.modEq_iff_dvd.mp (Int.mod_modEq (z i) m).symm
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        rw [hsplit] at hcong
        change m ∣ r 0 - z 0 at hri
        convert dvd_add (dvd_add hx hcong) hri using 1
        ring
      | succ i => exact hri
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        refine (abs_sub x s).trans (add_le_add_right (hs.trans ?_) _)
        exact mul_le_mul_of_nonneg_right (by norm_cast; omega) (by positivity)
      | succ i =>
        rw [Fin.cons_succ]
        calc
          _ ≤ m := hr _
          _ = m^1 := (pow_one _).symm
          _ ≤ m^(D+1) := pow_le_pow_right₀ hm (by omega)
          _ ≤ ↑(D+1) * m^(D+1) :=
            le_mul_of_one_le_left (by positivity) (by norm_cast)
          _ ≤ _ := le_add_of_nonneg_left (abs_nonneg _)

end EffectiveRoth

#print axioms EffectiveRoth.short_rows
#print axioms EffectiveRoth.signed_digits
#print axioms EffectiveRoth.lift_digits
