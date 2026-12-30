import OMAReductions.R_OeisA115257_conjecture_R1_H2_R3
import Mathlib

-- Reduction OeisA115257.conjecture.R1.H2.R3.H3.R1 of step OeisA115257.conjecture.R1.H2.R3.H3
-- Credit: @dchaplinsky

namespace OMA.R_OeisA115257_conjecture_R1_H2_R3_H3_R1

open Polynomial OeisA115257 Finset OMA.R_OeisA115257_conjecture_R1
open scoped Classical

-- Source: https://oeis.org/A115257 (Zhi-Wei Sun)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/17075
-- Credit: @LDJAI for A115257Lift, BinomialPowerTwo, A115257Power and A115257Valuation.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386429
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386555
-- Credit: @dchaplinsky for the lift, the dyadic identities and the first two offsets.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6724201955f0fa4bcdb7ce85377d5427e9f2ed5a/reductions/OeisA115257.conjecture.R1.H2.R1.H2.R1.lean
-- Credit: @Progren for the prior odd-degree result at offset three via Dumas.
-- Here three low coefficients alone eliminate degree h+1 at n=2h+3.
-- The main new case is the even degree h. The coefficient from k=7
-- produces an odd power incompatible with a square in characteristic two.

-- Source: https://lefttosolve.com/p/OeisA115257.conjecture.R1.H2.R1.H1
-- Credit: @theopavlove for the two infinite families in team notes
-- 2501107 and 2501125. Here we use elementary polynomial identities.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386068
-- Credit: @dchaplinsky for the lift argument for the other truncation.

private lemma pattern_shift (r k : ℕ) (hk : k < 2^r) :
    (Nat.digits 2 (2^r+k)).sum = (Nat.digits 2 k).sum + 1 := by
  have hd (x : ℕ) :
      (Nat.digits 2 x).sum = x % 2 + (Nat.digits 2 (x/2)).sum := by
    by_cases hz : x = 0
    · simp [hz]
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hz), List.sum_cons]
  induction r generalizing k with
  | zero =>
    have : k = 0 := by simp at hk; omega
    rw [this, add_zero, (A115257Valuation.digit_sum_eq_one_iff _).mpr ⟨0,rfl⟩]
    simp
  | succ r ih =>
    rw [pow_succ] at hk ⊢
    have h := ih (k/2) (by omega)
    rw [hd (2^r*2+k), hd k, show (2^r*2+k)/2 = 2^r+k/2 by omega, h]
    omega


open A115257Valuation A115257Power in
private lemma catalan_bulk (r h k : ℕ) (hr : 3 ≤ r) (eh : h = 2^r)
    (lo : 2 ≤ k) (hi : k < h) :
    16 ∣ (h+k).centralBinom^2 / (h+k+1) := by
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (aN_pos true (h+k)).ne' (k:=4)).mpr
  rw [aN_val]
  simp only [↓reduceIte]
  by_cases hv : (h+k+1).factorization 2 ≤ r
  · have hd : 2^((h+k+1).factorization 2) ∣ h := by
      exact dvd_trans (pow_dvd_pow 2 hv) (dvd_of_eq eh.symm)
    have hd' : 2^((h+k+1).factorization 2) ∣ h+k+1 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : h+k+1 ≠ 0)).mpr le_rfl
    rw [add_assoc] at hd'
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : k+1 ≠ 0)).mp
      ((Nat.dvd_add_right hd).mp hd')
    have hs : (h+k).centralBinom.factorization 2 = k.centralBinom.factorization 2 + 1 := by
      rw [central_val, central_val, eh, pattern_shift r k (by omega)]
    have hk := (Nat.prime_two.pow_dvd_iff_le_factorization
      (aN_pos true k).ne' (k:=2)).mp (aN_four_dvd_Q k lo)
    rw [aN_val] at hk
    simp only [↓reduceIte] at hk
    omega
  · have hle := (Nat.factorization_le_iff_dvd (by omega : h+k+1 ≠ 0)
      (Nat.centralBinom_ne_zero (h+k))).mpr (Nat.succ_dvd_centralBinom (h+k)) 2
    omega

open A115257Valuation A115257Power in
private lemma catalan_start (r h : ℕ) (hr : 3 ≤ r) (eh : h = 2^r) (z : ℤ)
    (w : 4*z = (((2*h+1).centralBinom^2 / (2*h+1+1) : ℕ) : ℤ)) :
    (4:ℤ) ∣ z - 2 := by
  have he : 2 ∣ h := eh.symm ▸ even_pow2 r (by omega)
  have hh : 1 < 2*h := by
    have : 0 < h := by rw [eh]; positivity
    omega
  have vd : (2*h+1+1).factorization 2 = 1 := by
    have h₁ := Nat.prime_two.dvd_iff_one_le_factorization (by omega : 2*h+1+1 ≠ 0)
    have h₂ := Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) (by omega : 2*h+1+1 ≠ 0)
    norm_num at h₁ h₂
    omega
  have vc : (2*h+1).centralBinom.factorization 2 = 2 := by
    have e : 2*h = 2^(r+1) := by rw [pow_succ]; omega
    rw [central_val, e, pattern_shift (r+1) 1 (by omega),
      (digit_sum_eq_one_iff 1).mpr ⟨0,rfl⟩]
  have h₃ := Nat.prime_two.pow_dvd_iff_le_factorization (k:=3) (aN_pos true (2*h+1)).ne'
  have h₄ := Nat.prime_two.pow_dvd_iff_le_factorization (k:=4) (aN_pos true (2*h+1)).ne'
  rw [aN_val] at h₃ h₄
  norm_num [vd, vc] at h₃ h₄
  omega

open A115257Valuation A115257Power in
private lemma catalan_second (r h : ℕ) (hr : 3 ≤ r) (eh : h = 2^r) (z : ℤ)
    (w : 4*z = (((2*h).centralBinom^2 / (2*h+1) : ℕ) : ℤ)) :
    (4:ℤ) ∣ z - 1 := by
  have he : 2 ∣ h := eh.symm ▸ even_pow2 r (by omega)
  have vc : (2*h).centralBinom.factorization 2 = 1 := by
    rw [show 2*h = 2^(r+1) by rw [pow_succ]; omega, central_val_pow]
  have h₁ := Nat.prime_two.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero (2*h))
  have h₂ := Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) (Nat.centralBinom_ne_zero (2*h))
  norm_num [vc] at h₁ h₂
  let d := ((2*h).centralBinom:ℤ)/4
  have hd : ((2*h).centralBinom:ℤ) = 4*d + 2 := by dsimp [d]; omega
  have hw : (4*z)*((2*h+1:ℕ):ℤ) = ((2*h).centralBinom:ℤ)^2 := by
    rw [w, ← Nat.cast_mul, Nat.div_mul_cancel (div_dvd_sq _), Nat.cast_pow]
  obtain ⟨b, hb⟩ := he
  rw [hd] at hw
  push_cast at hw
  have hcast : (h:ℤ) = 2*b := by exact_mod_cast hb
  rw [hcast] at hw
  exact ⟨d^2+d-z*b, by linarith⟩

theorem catalan_tail (r h : ℕ) (hr : 3 ≤ r) (eh : h = 2^r) (W : ℤ[X])
    (w : ∀ i : ℕ, i < 2*h → 4*W.coeff i = (((2*h+1-i).centralBinom^2 / (2*h+1-i+1) : ℕ) : ℤ)) :
    (∀ i, i < h → (4:ℤ) ∣ W.coeff i - (X+2 : ℤ[X]).coeff i) ∧ W.coeff (2*h-2) = 25 := by
  have hh : 8 ≤ h := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    norm_num at this
    omega
  constructor
  · intro i hi
    have hw := w i (by omega)
    rw [coeff_add, coeff_X, ← C_ofNat (R:=ℤ) 2, coeff_C]
    by_cases hz : i = 0
    · subst i
      simpa using catalan_start r h hr eh (W.coeff 0) hw
    by_cases ho : i = 1
    · subst i
      rw [Nat.add_sub_cancel] at hw
      simpa using catalan_second r h hr eh (W.coeff 1) hw
    rw [if_neg (Ne.symm ho), if_neg hz, add_zero, sub_zero]
    rw [show 2*h+1-i = h+(h+1-i) by omega] at hw
    have hd := catalan_bulk r h (h+1-i) hr eh (by omega) (by omega)
    omega
  · have hw := w (2*h-2) (by omega)
    rw [show 2*h+1-(2*h-2) = 3 by omega,
      show (3:ℕ).centralBinom^2 / (3+1) = 100 by decide] at hw
    omega

open A115257Valuation A115257Power in
private lemma qres_val (k : ℕ) :
    (k.centralBinom^2 / (k+1)).factorization 2 =
      2 * (Nat.digits 2 k).sum - (k+1).factorization 2 := by
  simpa only [↓reduceIte, central_val] using aN_val true k

open A115257Valuation A115257Power in
private lemma qres_odd (m : ℕ) :
    ((2*m+1).centralBinom^2 / (2*m+1+1)).factorization 2 =
      (m.centralBinom^2 / (m+1)).factorization 2 + 1 := by
  have den : (2*m+1+1).factorization 2 = 1 + (m+1).factorization 2 := by
    rw [show 2*m+1+1 = 2*(m+1) by omega, Nat.factorization_mul (by decide)
      (by omega : m+1 ≠ 0), Finsupp.add_apply, Nat.prime_two.factorization_self]
  have hle := (Nat.factorization_le_iff_dvd (by omega : m+1 ≠ 0)
    (Nat.centralBinom_ne_zero m)).mpr (Nat.succ_dvd_centralBinom m) 2
  rw [central_val] at hle
  rw [qres_val, qres_val, den, Nat.digits_def' (by decide) (by omega : 0 < 2*m+1),
      List.sum_cons, show (2*m+1)/2 = m by omega]
  omega

open A115257Valuation A115257Power in
private lemma qres_min (k : ℕ) (hk : 2 ≤ k) :
    (k.centralBinom^2 / (k+1)).factorization 2 = 2 ↔ (∃ i : ℕ, k = 2^i) ∨ k = 3 := by
  by_cases he : 2 ∣ k
  · rw [qres_val, Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ k+1),
      ← digit_sum_eq_one_iff]
    omega
  by_cases h3 : k = 3
  · subst k
    exact iff_of_true (by decide +kernel) (Or.inr rfl)
  have hc := cval_ge_two_of_odd k hk he
  rw [central_val] at hc
  have hm : 2 ≤ k/2 := by omega
  have hv := (Nat.prime_two.pow_dvd_iff_le_factorization
    (aN_pos true (k/2)).ne' (k:=2)).mp (aN_four_dvd_Q (k/2) hm)
  change 2 ≤ ((k/2).centralBinom^2 / (k/2+1)).factorization 2 at hv
  have hd := qres_odd (k/2)
  rw [show 2*(k/2)+1 = k by omega] at hd
  rw [← digit_sum_eq_one_iff]
  omega

open A115257Valuation A115257Power in
private lemma qres_power (k : ℕ) (hk : 4 ≤ k) (p : ∃ i : ℕ, k = 2^i) (z : ℤ)
    (w : 4*z = ((k.centralBinom^2 / (k+1) : ℕ) : ℤ)) : z % 4 = 1 := by
  have he : 4 ∣ k := by
    obtain ⟨i, hi⟩ := p
    have hl : 2 ≤ i := by
      by_contra! h
      interval_cases i <;> norm_num at hi <;> omega
    rw [hi]
    exact pow_dvd_pow 2 hl
  have vc : k.centralBinom.factorization 2 = 1 := by
    rw [central_val, digit_sum_eq_one_iff]
    exact p
  have h₁ := Nat.prime_two.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero k)
  have h₂ := Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) (Nat.centralBinom_ne_zero k)
  norm_num [vc] at h₁ h₂
  let d := (k.centralBinom:ℤ)/4
  have hd : (k.centralBinom:ℤ) = 4*d + 2 := by dsimp [d]; omega
  have hw : (4*z)*((k+1:ℕ):ℤ) = (k.centralBinom:ℤ)^2 := by
    rw [w, ← Nat.cast_mul, Nat.div_mul_cancel (div_dvd_sq _), Nat.cast_pow]
  obtain ⟨b, hb⟩ := he
  rw [hd] at hw
  push_cast at hw
  have hcast : (k:ℤ) = 4*b := by exact_mod_cast hb
  rw [hcast] at hw
  have : z = 4*(d^2+d-z*b)+1 := by linarith
  omega

open A115257Valuation A115257Power in
theorem catalan_residue (k : ℕ) (hk : 4 ≤ k) (z : ℤ)
    (w : 4*z = ((k.centralBinom^2 / (k+1) : ℕ) : ℤ)) :
    z % 4 = if (∃ i : ℕ, k = 2^i) then 1 else
      if (∃ i : ℕ, k-1 = 2^i) ∨ k = 7 then 2 else 0 := by
  by_cases p : ∃ i : ℕ, k = 2^i
  · rw [if_pos p]
    exact qres_power k hk p z w
  rw [if_neg p]
  have pos : k.centralBinom^2 / (k+1) ≠ 0 := (aN_pos true k).ne'
  have h₃ := Nat.prime_two.pow_dvd_iff_le_factorization (k:=3) pos
  have h₄ := Nat.prime_two.pow_dvd_iff_le_factorization (k:=4) pos
  norm_num only [show (2:ℕ)^3 = 8 by decide, show (2:ℕ)^4 = 16 by decide] at h₃ h₄
  by_cases he : 2 ∣ k
  · have hh := cval_ge_two_of_odd (k-1) (by omega) (by omega)
    rw [central_val] at hh
    have hn : ¬ ((∃ i : ℕ, k-1 = 2^i) ∨ k = 7) := by
      rw [← digit_sum_eq_one_iff]
      omega
    rw [if_neg hn]
    rw [← digit_sum_eq_one_iff] at p
    have hp := digit_sum_pos (by omega : 0 < k)
    rw [qres_val, Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ k+1)] at h₄
    omega
  have hm : 2 ≤ k/2 := by omega
  have hv := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2)
    (aN_pos true (k/2)).ne').mp (aN_four_dvd_Q (k/2) hm)
  change 2 ≤ ((k/2).centralBinom^2 / (k/2+1)).factorization 2 at hv
  have hd := qres_odd (k/2)
  rw [show 2*(k/2)+1 = k by omega] at hd
  have hh := qres_min (k/2) hm
  rw [← digit_sum_eq_one_iff] at hh
  rw [← digit_sum_eq_one_iff, Nat.digits_def' (by decide) (by omega : 0 < k-1),
    List.sum_cons, show (k-1)/2 = k/2 by omega, show (k-1)%2 = 0 by omega, zero_add]
  split_ifs <;> omega

private lemma q_three_weight_four (k : ℕ) (z : ℤ)
    (w : 4*z = ((k.centralBinom^2 / (k+1) : ℕ) : ℤ))
    (v : 2*(Nat.digits 2 k).sum - (k+1).factorization 2 = 4) : z % 8 = 4 := by
  have eq : (k.centralBinom^2 / (k+1)).factorization 2 = 4 := by
    have e := A115257Power.aN_val true k
    simp only [if_true, A115257Valuation.central_val] at e
    exact e.trans v
  have pos : 0 < k.centralBinom^2 / (k+1) := A115257Power.aN_pos true k
  have lo : 2^4 ∣ k.centralBinom^2 / (k+1) :=
    (Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mpr eq.ge
  have hi : ¬ 2^5 ∣ k.centralBinom^2 / (k+1) := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization pos.ne', eq]
    decide
  norm_num at lo hi
  omega

lemma q_three_const (r h : ℕ) (hr : 2 ≤ r) (eh : h = 2^r) (z : ℤ)
    (w : 4*z = (((2*h+3).centralBinom^2 / (2*h+3+1) : ℕ) : ℤ)) : z % 8 = 4 := by
  have big : 4 ≤ h := eh.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have four : 4 ∣ h := by rw [eh]; exact pow_dvd_pow 2 hr
  apply q_three_weight_four (2*h+3) z w
  have den : (2*h+3+1).factorization 2 = 2 := by
    have nz : 2*h+3+1 ≠ 0 := by omega
    have lo := Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) nz
    have hi := Nat.prime_two.pow_dvd_iff_le_factorization (k := 3) nz
    norm_num at lo hi
    omega
  rw [den, show 2*h+3 = 2^(r+1)+3 by rw [pow_succ]; omega,
    pattern_shift (r+1) 3 (by rw [pow_succ]; omega)]
  decide

lemma q_three_linear (r h : ℕ) (hr : 2 ≤ r) (eh : h = 2^r) (z : ℤ)
    (w : 4*z = (((2*h+2).centralBinom^2 / (2*h+2+1) : ℕ) : ℤ)) : z % 8 = 4 := by
  have big : 4 ≤ h := eh.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hr
  apply q_three_weight_four (2*h+2) z w
  rw [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*h+2+1),
    show 2*h+2 = 2^(r+1)+2 by rw [pow_succ]; omega,
    pattern_shift (r+1) 2 (by rw [pow_succ]; omega)]
  decide

lemma q_three_cubic (r h : ℕ) (hr : 2 ≤ r) (eh : h = 2^r) (z : ℤ)
    (w : 4*z = (((2*h).centralBinom^2 / (2*h+1) : ℕ) : ℤ)) : z % 8 = 1 := by
  have four : 4 ∣ h := by rw [eh]; exact pow_dvd_pow 2 hr
  have val : (2*h).centralBinom.factorization 2 = 1 := by
    rw [show 2*h = 2^(r+1) by rw [pow_succ']; omega]
    exact A115257Valuation.central_val_pow _
  have nz := Nat.centralBinom_ne_zero (2*h)
  have lo := Nat.prime_two.pow_dvd_iff_le_factorization (k := 1) nz
  have hi := Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) nz
  norm_num [val] at lo hi
  let t := ((2*h).centralBinom : ℤ) / 4
  have ct : ((2*h).centralBinom : ℤ) = 2*(2*t+1) := by dsimp [t]; omega
  have mul : 4*z * (2*(h:ℤ)+1) = ((2*h).centralBinom : ℤ)^2 := by
    rw [w]
    exact_mod_cast Nat.div_mul_cancel (A115257Power.div_dvd_sq (2*h))
  rw [ct] at mul
  have eq : z * (2*(h:ℤ)+1) = (2*t+1)^2 := by linarith
  have sq := Int.eight_dvd_sq_sub_one_of_odd (show Odd (2*t+1) from ⟨t,rfl⟩)
  have he : z * (2*(h:ℤ)+1) % 8 = 1 := by omega
  rw [Int.mul_emod, show (2*(h:ℤ)+1) % 8 = 1 by omega, mul_one, Int.emod_emod] at he
  exact he

theorem q_three_odd (r h : ℕ) (hr : 2 ≤ r) (eh : h = 2^r) (A D W : ℤ[X])
    (w : W = X^(h+1)*D-(X+2)*A^2+2*A*D)
    (c : ∀ i, i < 2*h+2 → 4*W.coeff i = (((2*h+3-i).centralBinom^2 / (2*h+3-i+1) : ℕ) : ℤ)) :
    False := by
  have big : 4 ≤ h := eh.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have w0 := q_three_const r h hr eh (W.coeff 0) (by
    simpa only [Nat.sub_zero] using c 0 (by omega))
  have w1 := q_three_linear r h hr eh (W.coeff 1) (by
    simpa only [show 2*h+3-1 = 2*h+2 by omega] using c 1 (by omega))
  have w3 := q_three_cubic r h hr eh (W.coeff 3) (by
    simpa only [show 2*h+3-3 = 2*h by omega] using c 3 (by omega))
  rw [add_mul X 2, mul_assoc (2:ℤ[X]) A D] at w
  have e1 : W.coeff 1 = -(A.coeff 0)^2 - 4*(A.coeff 0*A.coeff 1)
      + 2*(A.coeff 0*D.coeff 1 + A.coeff 1*D.coeff 0) := by
    rw [w, coeff_add, coeff_sub, coeff_X_pow_mul', if_neg (by omega : ¬ h+1 ≤ 1),
      coeff_add, coeff_X_mul, coeff_ofNat_mul, coeff_ofNat_mul, pow_two,
      mul_coeff_zero, mul_coeff_one, mul_coeff_one]
    ring
  have evA : 2 ∣ A.coeff 0 :=
    Int.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ (A.coeff 0)^2)
  have odds : ¬ 2 ∣ A.coeff 1 := by
    have s : (A^2).coeff 2 = 2*(A.coeff 0*A.coeff 2) + (A.coeff 1)^2 := by
      rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      norm_num [sum_range_succ]
      ring
    have e := congrArg (fun P : ℤ[X] => P.coeff 3) w
    rw [coeff_add, coeff_sub, coeff_X_pow_mul', if_neg (by omega : ¬ h+1 ≤ 3),
      coeff_add, coeff_X_mul, coeff_ofNat_mul, coeff_ofNat_mul, s] at e
    intro he
    have h2 := pow_dvd_pow_of_dvd he 2
    norm_num at h2
    omega
  have evD : 2 ∣ D.coeff 0 := by
    have ds := pow_dvd_pow_of_dvd evA 2
    norm_num at ds
    have dm := dvd_mul_of_dvd_left evA (D.coeff 1)
    have dp : 2 ∣ A.coeff 1 * D.coeff 0 := by omega
    exact (Int.prime_two.dvd_mul.mp dp).resolve_left odds
  have e0 : W.coeff 0 = 2*(A.coeff 0*(D.coeff 0-A.coeff 0)) := by
    rw [w, coeff_add, coeff_sub, coeff_X_pow_mul', if_neg (by omega : ¬ h+1 ≤ 0),
      coeff_add, coeff_X_mul_zero, coeff_ofNat_mul, coeff_ofNat_mul, pow_two,
      mul_coeff_zero, mul_coeff_zero]
    ring
  have eight : (2:ℤ)*(2*2) ∣ W.coeff 0 := by
    rw [e0]
    exact mul_dvd_mul dvd_rfl (mul_dvd_mul evA (dvd_sub evD evA))
  norm_num at eight
  omega

open A115257Valuation in
private lemma q_three_quadratic (r h : ℕ) (hr : 4 ≤ r) (eh : h = 2^r) (z : ℤ)
    (w : 4*z = (((2*h+1).centralBinom^2 / (2*h+1+1) : ℕ) : ℤ)) : z % 8 = 2 := by
  have big : 16 ≤ h := eh.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have eight : 8 ∣ h := by rw [eh]; exact pow_dvd_pow 2 (by omega : 3 ≤ r)
  have val : (2*h+1).centralBinom.factorization 2 = 2 := by
    rw [central_val, show 2*h = 2^(r+1) by rw [pow_succ]; omega,
      pattern_shift (r+1) 1 (by rw [pow_succ]; omega), (digit_sum_eq_one_iff 1).mpr ⟨0,rfl⟩]
  have nz := Nat.centralBinom_ne_zero (2*h+1)
  have lo := Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) nz
  have hi := Nat.prime_two.pow_dvd_iff_le_factorization (k := 3) nz
  norm_num [val] at lo hi
  let t := ((2*h+1).centralBinom : ℤ) / 8
  have ct : ((2*h+1).centralBinom : ℤ) = 4*(2*t+1) := by dsimp [t]; omega
  have mul : 4*z * (2*(h:ℤ)+1+1) = ((2*h+1).centralBinom : ℤ)^2 := by
    rw [w]
    exact_mod_cast Nat.div_mul_cancel (A115257Power.div_dvd_sq (2*h+1))
  rw [ct] at mul
  have eq : z * ((h:ℤ)+1) = 2*(2*t+1)^2 := by linarith
  have sq := Int.eight_dvd_sq_sub_one_of_odd (show Odd (2*t+1) from ⟨t,rfl⟩)
  have he : z * ((h:ℤ)+1) % 8 = 2 := by omega
  rw [Int.mul_emod, show ((h:ℤ)+1) % 8 = 1 by omega, mul_one, Int.emod_emod] at he
  exact he

open A115257Valuation A115257Power in
private lemma q_three_bulk (r h k : ℕ) (hr : 4 ≤ r) (eh : h = 2^r)
    (lo : 4 ≤ k) (hi : k < h) (z : ℤ)
    (w : 4*z = (((h+k).centralBinom^2 / (h+k+1) : ℕ) : ℤ)) :
    z % 8 = if (∃ t : ℕ, 2 ≤ t ∧ t < r ∧ k = 2^t) then 4 else 0 := by
  have hs : (Nat.digits 2 (h+k)).sum = (Nat.digits 2 k).sum + 1 := by
    rw [eh, pattern_shift r k (by omega)]
  split_ifs with hp
  · obtain ⟨t,ht,_,htk⟩ := hp
    have ed : 2 ∣ h := eh.symm ▸ even_pow2 r (by omega)
    have ek : 2 ∣ k := htk.symm ▸ even_pow2 t (by omega)
    apply q_three_weight_four (h+k) z w
    rw [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ h+k+1),
      hs, (digit_sum_eq_one_iff k).mpr ⟨t,htk⟩]
  have ww : 2 ≤ (Nat.digits 2 k).sum := by
    have pos := digit_sum_pos (by omega : 0 < k)
    by_contra! hsmall
    obtain ⟨t,ht⟩ := (digit_sum_eq_one_iff k).mp (by omega)
    apply hp
    refine ⟨t, ?_, ?_, ht⟩
    · by_contra! e
      have : 2^t ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at this
      omega
    · by_contra! e
      have : 2^r ≤ 2^t := Nat.pow_le_pow_right (by decide) e
      omega
  have d32 : 2^5 ∣ (h+k).centralBinom^2 / (h+k+1) := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (aN_pos true (h+k)).ne' (k:=5)).mpr
    rw [aN_val]
    simp only [↓reduceIte, central_val, hs]
    by_cases hv : (h+k+1).factorization 2 ≤ r
    · have hd : 2^((h+k+1).factorization 2) ∣ h :=
        dvd_trans (pow_dvd_pow 2 hv) (dvd_of_eq eh.symm)
      have hd' : 2^((h+k+1).factorization 2) ∣ h+k+1 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : h+k+1 ≠ 0)).mpr le_rfl
      rw [add_assoc] at hd'
      have dv := (Nat.dvd_add_right hd).mp hd'
      have le := (Nat.factorization_le_iff_dvd (by omega : k+1 ≠ 0)
        (Nat.centralBinom_ne_zero k)).mpr (Nat.succ_dvd_centralBinom k) 2
      rw [central_val] at le
      have le' := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : k+1 ≠ 0)).mp dv
      by_cases two : 2 ≤ (h+k+1).factorization 2
      · have d4 : 4 ∣ k+1 := dvd_trans (pow_dvd_pow 2 two) dv
        have high : 3 ≤ (Nat.digits 2 k).sum := by
          have pos := digit_sum_pos (by omega : 0 < k/2/2)
          rw [Nat.digits_def' (by decide) (by omega : 0 < k), List.sum_cons,
            Nat.digits_def' (by decide) (by omega : 0 < k/2), List.sum_cons]
          omega
        omega
      · omega
    · have le := (Nat.factorization_le_iff_dvd (by omega : h+k+1 ≠ 0)
        (Nat.centralBinom_ne_zero (h+k))).mpr (Nat.succ_dvd_centralBinom (h+k)) 2
      rw [central_val, hs] at le
      omega
  norm_num at d32
  omega

theorem q_low_three (r h : ℕ) (hr : 4 ≤ r) (eh : h = 2^r) (G : ℤ[X])
    (cg : ∀ i : ℕ, G.coeff i =
      if (∃ t : ℕ, 2 ≤ t ∧ t < r ∧ i + 2^t = h) then 1 else 0)
    (W : ℤ[X])
    (c : ∀ i, i < 2*h+2 → 4*W.coeff i =
      (((2*h+3-i).centralBinom^2 / (2*h+3-i+1) : ℕ) : ℤ)) :
    ∀ i < h, 8 ∣ (W-X^2*(X+2)-4*(1+X+X^3*G)).coeff i := by
  have big : 16 ≤ h := eh.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have cx (j : ℕ) : (X+2 : ℤ[X]).coeff j =
      (if 1 = j then 1 else 0) + (if j = 0 then 2 else 0) := by
    rw [coeff_add, coeff_X, ← C_ofNat (R:=ℤ) 2, coeff_C]
  intro i hi
  rw [coeff_sub, coeff_sub, coeff_X_pow_mul', cx, coeff_ofNat_mul,
    coeff_add, coeff_add, coeff_X_pow_mul', coeff_one, coeff_X]
  have hw := c i (by omega)
  by_cases small : i ≤ 3
  · have g0 : G.coeff 0 = 0 := by
      rw [cg, if_neg]
      rintro ⟨t,_,ht,ht'⟩
      have lt : 2^t < 2^r := Nat.pow_lt_pow_right (by decide) ht
      omega
    interval_cases i
    · have w0 := q_three_const r h (by omega) eh (W.coeff 0) hw
      norm_num
      omega
    · rw [show 2*h+3-1 = 2*h+2 by omega] at hw
      have w1 := q_three_linear r h (by omega) eh (W.coeff 1) hw
      norm_num
      omega
    · rw [show 2*h+3-2 = 2*h+1 by omega] at hw
      have w2 := q_three_quadratic r h hr eh (W.coeff 2) hw
      norm_num
      omega
    · rw [show 2*h+3-3 = 2*h by omega] at hw
      have w3 := q_three_cubic r h (by omega) eh (W.coeff 3) hw
      norm_num [g0]
      omega
  rw [show 2*h+3-i = h+(h+3-i) by omega] at hw
  have b := q_three_bulk r h (h+3-i) hr eh (by omega) (by omega) (W.coeff i) hw
  have e : (∃ t : ℕ, 2 ≤ t ∧ t < r ∧ i-3 + 2^t = h) ↔
      (∃ t : ℕ, 2 ≤ t ∧ t < r ∧ h+3-i = 2^t) := by
    apply exists_congr
    intro t
    omega
  rw [if_pos (by omega : 2 ≤ i), if_neg (by omega : 1 ≠ i-2),
    if_neg (by omega : i-2 ≠ 0), if_neg (by omega : i ≠ 0), if_neg (by omega : 1 ≠ i),
    if_pos (by omega : 3 ≤ i), cg, if_congr e rfl rfl]
  split_ifs at b ⊢ <;> omega

private lemma qhigh_indicator (r h : ℕ) (hr : 4 ≤ r) (eh : h = 2^r) (G : ℤ[X])
    (cg : ∀ i : ℕ, G.coeff i =
      if (∃ t : ℕ, 2 ≤ t ∧ t < r ∧ i + 2^t = h) then 1 else 0)
    (u i : ℕ) (hi : h+u-i < 2*h) :
    (X^u*(1+G)).coeff i = if (∃ t : ℕ, 2 ≤ t ∧ h+u-i = 2^t) then 1 else 0 := by
  rw [coeff_X_pow_mul', coeff_add, coeff_one, cg]
  by_cases le : u ≤ i
  · rw [if_pos le]
    by_cases e : i-u = 0
    · have hno : ¬∃ t : ℕ, 2 ≤ t ∧ t < r ∧ i-u + 2^t = h := by
        rintro ⟨t, -, ht, he⟩
        have := Nat.pow_lt_pow_right (by decide : 1 < 2) ht
        omega
      rw [if_pos e, if_neg hno, add_zero, if_pos]
      exact ⟨r, by omega, by omega⟩
    have equiv : (∃ t : ℕ, 2 ≤ t ∧ t < r ∧ i-u + 2^t = h) ↔
        (∃ t : ℕ, 2 ≤ t ∧ h+u-i = 2^t) := by
      constructor
      · rintro ⟨t, ht, -, he⟩
        have : 0 < 2^t := by positivity
        exact ⟨t,ht,by omega⟩
      · rintro ⟨t, ht, he⟩
        have hp : 0 < 2^t := by positivity
        refine ⟨t,ht,?_,by omega⟩
        by_contra! hle
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
        omega
    rw [if_neg e, zero_add, equiv]
  · have hno : ¬∃ t : ℕ, 2 ≤ t ∧ h+u-i = 2^t := by
      rintro ⟨t, -, he⟩
      by_cases lt : t ≤ r
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) lt
        omega
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r+1 ≤ t)
        rw [pow_succ] at this
        omega
    rw [if_neg le, if_neg hno]

private lemma qhigh_pow (k : ℕ) (hk : 3 ≤ k) :
    (∃ t : ℕ, k = 2^t) ↔ (∃ t : ℕ, 2 ≤ t ∧ k = 2^t) := by
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨t, ?_, ht⟩
    by_contra! lt
    interval_cases t <;> norm_num at ht <;> omega
  · rintro ⟨t,-,ht⟩
    exact ⟨t,ht⟩

private lemma qhigh_four (k : ℕ) (p : ∃ t : ℕ, 2 ≤ t ∧ k = 2^t) : 4 ≤ k ∧ 4 ∣ k := by
  obtain ⟨t,ht,rfl⟩ := p
  exact ⟨Nat.pow_le_pow_right (by decide : 0 < 2) ht, pow_dvd_pow 2 ht⟩

theorem q_high_three (r h : ℕ) (hr : 4 ≤ r) (eh : h = 2^r) (G : ℤ[X])
    (cg : ∀ i : ℕ, G.coeff i =
      if (∃ t : ℕ, 2 ≤ t ∧ t < r ∧ i + 2^t = h) then 1 else 0)
    (W : ℤ[X])
    (c : ∀ i, 4*W.coeff i = if i < 2*h+2 then
      (((2*h+3-i).centralBinom^2 / (2*h+3-i+1) : ℕ) : ℤ) else 0) :
    ∀ i, h ≤ i → 4 ∣
      (W-(X^(2*h)*(1+X)+X^h*(X^2*(X+2))*(1+G)+2*X^h*(X^(h+1)+X^(h-4)))).coeff i := by
  have hh : 16 ≤ h := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    norm_num at this
    omega
  have ep : X^(2*h)*(1+X)+X^h*(X^2*(X+2))*(1+G)+2*X^h*(X^(h+1)+X^(h-4)) =
      X^(2*h) + 3*X^(2*h+1) + X^(h+3)*(1+G) + 2*(X^(h+2)*(1+G)) + 2*X^(2*h-4) := by
    rw [show 2*h-4 = h+(h-4) by omega, two_mul h]
    simp only [pow_add]
    ring
  intro i hi
  rw [ep, coeff_sub, coeff_add, coeff_add, coeff_add, coeff_add,
    coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul,
    coeff_X_pow, coeff_X_pow, coeff_X_pow,
    qhigh_indicator r h hr eh G cg (h+3) i (by omega),
    qhigh_indicator r h hr eh G cg (h+2) i (by omega),
    show h+(h+3) = 2*h+3 by omega, show h+(h+2) = 2*h+2 by omega]
  have hw := c i
  by_cases lt : i < 2*h
  · rw [if_pos (by omega : i < 2*h+2)] at hw
    have hz := catalan_residue (2*h+3-i) (by omega) _ hw
    rw [show 2*h+3-i-1 = 2*h+2-i by omega] at hz
    simp only [qhigh_pow (2*h+3-i) (by omega), qhigh_pow (2*h+2-i) (by omega)] at hz
    rw [if_neg (by omega : i ≠ 2*h), if_neg (by omega : i ≠ 2*h+1)]
    by_cases p : ∃ t : ℕ, 2 ≤ t ∧ 2*h+3-i = 2^t
    · have hp := qhigh_four _ p
      have nq : ¬∃ t : ℕ, 2 ≤ t ∧ 2*h+2-i = 2^t := by
        intro q
        have hq := qhigh_four _ q
        omega
      rw [if_pos p] at hz
      rw [if_pos p, if_neg nq, if_neg (by omega : i ≠ 2*h-4)]
      omega
    rw [if_neg p] at hz ⊢
    by_cases q : ∃ t : ℕ, 2 ≤ t ∧ 2*h+2-i = 2^t
    · have hq := qhigh_four _ q
      rw [if_pos (Or.inl q)] at hz
      rw [if_pos q, if_neg (by omega : i ≠ 2*h-4)]
      omega
    simp only [q, false_or, if_false] at hz ⊢
    split_ifs at hz ⊢ <;> omega
  have no (k : ℕ) (hk : k ≤ 3) : ¬∃ t : ℕ, 2 ≤ t ∧ k = 2^t := by
    intro ht
    have := (qhigh_four k ht).1
    omega
  rw [if_neg (no (2*h+3-i) (by omega)), if_neg (no (2*h+2-i) (by omega)),
    if_neg (by omega : i ≠ 2*h-4)]
  by_cases e : i = 2*h
  · rw [if_pos (by omega : i < 2*h+2), show 2*h+3-i = 3 by omega,
      show (3:ℕ).centralBinom^2/(3+1) = 100 by decide] at hw
    rw [if_pos e, if_neg (by omega : i ≠ 2*h+1)]
    omega
  rw [if_neg e]
  by_cases f : i = 2*h+1
  · rw [if_pos (by omega : i < 2*h+2), show 2*h+3-i = 2 by omega,
      show (2:ℕ).centralBinom^2/(2+1) = 12 by decide] at hw
    rw [if_pos f]
    omega
  rw [if_neg (by omega : ¬i < 2*h+2)] at hw
  rw [if_neg f]
  omega

private lemma pattern_lift (W P : ℤ[X]) (h : ℕ)
    (hd : ∀ i : ℕ, (if i < h then (8:ℤ) else 4) ∣ (W-P).coeff i) :
    ∃ K R : ℤ[X], W = P + 8*K + 4*X^h*R := by
  have h4 : C (4:ℤ) ∣ W-P := by
    refine (C_dvd_iff_dvd_coeff _ _).mpr ?_
    intro i
    have := hd i
    split_ifs at this <;> omega
  obtain ⟨T, ht⟩ := h4
  let K := ∑ i ∈ range h, C (T.coeff i / 2) * X^i
  have hx : X^h ∣ T - 2*K := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    have hh := hd i
    rw [if_pos hi, ht, coeff_C_mul] at hh
    have hk : K.coeff i = T.coeff i / 2 := by
      simp [K, finsetSum_coeff, hi]
    rw [coeff_sub, coeff_ofNat_mul, hk]
    omega
  obtain ⟨R, hr⟩ := hx
  refine ⟨K, R, ?_⟩
  norm_num at ht
  linear_combination ht + 4*hr


theorem q_pattern_three (r h : ℕ) (hr : 4 ≤ r) (eh : h = 2^r) (G : ℤ[X])
    (cg : ∀ i : ℕ, G.coeff i =
      if (∃ t : ℕ, 2 ≤ t ∧ t < r ∧ i + 2^t = h) then 1 else 0)
    (W : ℤ[X])
    (c : ∀ i, 4*W.coeff i = if i < 2*h+2 then
      (((2*h+3-i).centralBinom^2 / (2*h+3-i+1) : ℕ) : ℤ) else 0) :
    ∃ K R : ℤ[X], W =
      X^2*(X+2)+(X^(2*h)*(1+X)+X^h*(X^2*(X+2))*(1+G)+2*X^h*(X^(h+1)+X^(h-4)))
      +4*(1+X+X^3*G)+8*K+4*X^h*R := by
  have hh : 16 ≤ h := eh.symm ▸ (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
  apply pattern_lift
  intro i
  split_ifs with hi
  · have lo := q_low_three r h hr eh G cg W
      (fun j hj => by rw [c,if_pos hj]) i hi
    have d : X^h ∣ (X^(2*h)*(1+X)+X^h*(X^2*(X+2))*(1+G)+2*X^h*(X^(h+1)+X^(h-4)):ℤ[X]) :=
      dvd_add (dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
        (dvd_mul_of_dvd_left (dvd_mul_right ..) _))
        (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
    rw [coeff_sub,coeff_add,coeff_add,X_pow_dvd_iff.mp d i hi,add_zero,← sub_sub]
    rwa [coeff_sub,coeff_sub] at lo
  · have high := q_high_three r h hr eh G cg W c i (by omega)
    have z : ((X:ℤ[X])^2*(X+2)).coeff i = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      apply lt_of_le_of_lt (natDegree_mul_le ..)
      have := natDegree_add_le (X:ℤ[X]) 2
      rw [natDegree_X_pow]
      rw [← C_ofNat (R := ℤ) 2,natDegree_C,natDegree_X] at this
      rw [← C_ofNat (R := ℤ) 2]
      omega
    rw [coeff_sub,coeff_add,coeff_add,z,zero_add,coeff_ofNat_mul]
    rw [coeff_sub] at high
    omega

open BinomialPowerTwo

theorem q_shape (d t : ℕ) (pd : 0 < d) (f g W : ℤ[X]) (hf : f.Monic) (hg : g.Monic)
    (df : f.natDegree = d) (dg : g.natDegree = d+t+1)
    (eq : f*g = X^(2*d+t)*(X+2)+4*W) :
    ∃ A D : ℤ[X], f = X^d+2*A ∧ A.natDegree < d ∧ D.natDegree ≤ d+t ∧
      W = X^d * D - X^t*(X+2)*A^2 + 2*A*D := by
  have two : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have four : (4 : (ZMod 2)[X]) = 0 := by
    rw [show (4 : (ZMod 2)[X]) = 2*2 by norm_num, two, zero_mul]
  have red : (f*g).map (Int.castRingHom (ZMod 2)) = X^(2*d+t+1) := by
    rw [eq, pow_succ]
    simp [four, two]
  obtain ⟨rf, rg⟩ := red_eq_X_pow_of_mul hf hg red
  obtain ⟨A, hA⟩ := eq_pow_add_two rf
  obtain ⟨U, hU⟩ := eq_pow_add_two rg
  -- Subtracting the monic term removes the top coefficient.
  have small (p R : ℤ[X]) (hp : p.Monic) (hd : 0 < p.natDegree)
      (he : p = X^p.natDegree + C 2 * R) : R.natDegree < p.natDegree := by
    by_contra! hle
    have nz : R ≠ 0 := by
      intro hz
      rw [hz, natDegree_zero] at hle
      omega
    have hn : R.coeff R.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr nz
    have hc := congrArg (fun q : ℤ[X] => q.coeff R.natDegree) he
    simp only [coeff_add, coeff_X_pow, coeff_C_mul] at hc
    rcases hle.eq_or_lt with heq | hlt
    · rw [← heq, if_pos rfl, hp.coeff_natDegree] at hc
      rw [← heq] at hn
      omega
    · rw [coeff_eq_zero_of_natDegree_lt hlt, if_neg hlt.ne'] at hc
      omega
  have da := small f A hf (by omega) hA
  have du := small g U hg (by omega) hU
  rw [df] at hA da
  rw [dg] at hU du
  let B : ℤ[X] := U - X^(d+t)
  have hB : g = X^(d+t)*(X+2) + 2*B := by
    rw [hU, map_ofNat, pow_succ]
    dsimp only [B]
    ring
  have db : B.natDegree ≤ d+t := by
    apply le_trans (natDegree_sub_le ..)
    rw [natDegree_X_pow]
    omega
  -- Cancel one factor of 2 to see that the cross term is even.
  have cross : X^d * (B + X^t*(X+2)*A) = 2 * (W - A*B) := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0)
    rw [hA, hB, map_ofNat, two_mul d, pow_add X d t, pow_add X (d+d) t, pow_add X d d] at eq
    linear_combination eq
  have even : (B + X^t*(X+2)*A).map (Int.castRingHom (ZMod 2)) = 0 := by
    have hh := congrArg (fun p : ℤ[X] => p.map (Int.castRingHom (ZMod 2))) cross
    have hz : (X : (ZMod 2)[X])^d *
        (B + X^t*(X+2)*A).map (Int.castRingHom (ZMod 2)) = 0 := by
      simpa [two] using hh
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ X_ne_zero)
  obtain ⟨D, hc⟩ := (mod2_zero_iff _).1 even
  have dc : D.natDegree ≤ d+t := by
    by_cases hz : D = 0
    · simp [hz]
    have hdeg := natDegree_add_le B (X^t*(X+2)*A)
    rw [hc, natDegree_mul (by norm_num : C (2 : ℤ) ≠ 0) hz, natDegree_C] at hdeg
    have hx : (X+2 : ℤ[X]).natDegree ≤ 1 := by
      rw [← C_ofNat (R := ℤ) 2]
      apply le_trans (natDegree_add_le ..)
      rw [natDegree_X, natDegree_C]
      decide
    have hm := natDegree_mul_le (p := (X : ℤ[X])^t) (q := X+2)
    rw [natDegree_X_pow] at hm
    have hk := natDegree_mul_le (p := X^t*(X+2)) (q := A)
    omega
  refine ⟨A, D, by simpa only [C_ofNat] using hA, da, dc, ?_⟩
  rw [map_ofNat] at hc
  rw [hc] at cross
  apply mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0)
  linear_combination 2 * A * hc - cross

open A115257Lift

theorem q_reciprocal_exact (n : ℕ) (hn : 2 ≤ n) (F : ℤ[X]) (e :
    F = ∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i) :
    ∃ W : ℤ[X], F = X^(n-1)*(X+2) + 4*W ∧
      ∀ i, 4*W.coeff i = if i < n-1 then (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) else 0 := by
  let a (j : ℕ) := ((j.centralBinom^2 / (j+1) : ℕ) : ℤ)
  have c (i : ℕ) : (F-X^(n-1)*(X+2)).coeff i =
      if i < n-1 then a (n-i) else 0 := by
    change F = ∑ j ∈ range (n+1), C (a (n-j)) * X^j at e
    rw [e,coeff_sub,coeff_revInt a,mul_add,← pow_succ, Nat.sub_add_cancel (by omega),
      mul_comm _ (2:ℤ[X]),← C_ofNat (R := ℤ) 2, coeff_add,coeff_X_pow,coeff_C_mul_X_pow]
    by_cases hz : i = n
    · subst i
      simp [show n ≠ n-1 by omega,show a 0 = 1 by decide]
    by_cases ho : i = n-1
    · subst i
      simp [show n-1 ≤ n by omega,show n-1 ≠ n by omega,show n-(n-1)=1 by omega,
        show a 1 = 2 by decide]
    by_cases hi : i < n-1
    · simp [hi,show i ≤ n by omega,hz,ho]
    · simp [hi,show ¬ i ≤ n by omega,hz,ho]
  have dvd : C (4:ℤ) ∣ F-X^(n-1)*(X+2) := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [c]
    split
    · dsimp [a]
      exact_mod_cast A115257Power.aN_four_dvd_Q (n-i) (by omega)
    · exact dvd_zero _
  obtain ⟨W,hw⟩ := dvd
  refine ⟨W,by rw [← C_ofNat (R := ℤ) 4,← hw]; ring,?_⟩
  intro i
  have ci := c i
  rw [hw,coeff_C_mul] at ci
  exact ci

theorem q_gap (d t i : ℕ) (lt : i < d) (lt' : i < t+1)
    (A D W : ℤ[X]) (w : W = X^d * D - X^t*(X+2)*A^2 + 2*A*D) :
    (2:ℤ) ∣ W.coeff i := by
  rw [w,show X^d * D - X^t*(X+2)*A^2 + 2*A*D =
    X^d * D - X^(t+1)*A^2 + 2*(A*D-X^t*A^2) by rw [pow_succ];ring,
    coeff_add,coeff_sub,coeff_X_pow_mul',coeff_X_pow_mul',if_neg lt.not_ge,
    if_neg lt'.not_ge,← C_ofNat (R:=ℤ) 2,coeff_C_mul,sub_zero,zero_add]
  exact dvd_mul_right _ _

theorem q_decompose_exact (n d : ℕ) (pd : 0 < d) (size : 2*d < n)
    (f : ℤ[X]) (hf : f.Monic) (deg : f.natDegree = d)
    (div : f ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i) :
    ∃ A D W : ℤ[X], f = X^d+2*A ∧ A.natDegree < d ∧ D.natDegree ≤ n-d-1 ∧
      W = X^d * D - X^(n-1-2*d)*(X+2)*A^2 + 2*A*D ∧
      ∀ i, 4*W.coeff i = if i < n-1 then (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) else 0 := by
  let a (j : ℕ) := ((j.centralBinom^2 / (j+1) : ℕ) : ℤ)
  let F := ∑ i ∈ range (n+1), C (a (n-i)) * X^i
  have fm : F.Monic := monic_revInt a _ (by decide)
  have degree : F.natDegree = n := natDegree_revInt a _ (by decide)
  obtain ⟨g,fg⟩ := div
  change F = f*g at fg
  have hg : g.Monic := by
    have e := fm.leadingCoeff
    rw [fg,leadingCoeff_mul,hf.leadingCoeff,one_mul] at e
    exact e
  have dg : g.natDegree = d+(n-1-2*d)+1 := by
    rw [fg,natDegree_mul hf.ne_zero hg.ne_zero] at degree
    omega
  obtain ⟨W,ew,w⟩ := q_reciprocal_exact n (by omega) F rfl
  have prod : f*g = X^(2*d+(n-1-2*d))*(X+2)+4*W := by
    rw [Nat.add_sub_of_le (by omega : 2*d ≤ n-1),← fg,ew]
  obtain ⟨A,D,eA,da,dd,eq⟩ := q_shape d (n-1-2*d) pd f g W hf hg deg dg prod
  exact ⟨A,D,W,eA,da,by omega,eq,w⟩

open BinomialPowerTwo

private lemma cancel_two_X (k : ℕ) (u : ℤ[X]) (h : X^k ∣ 2*u) : X^k ∣ u := by
  rw [X_pow_dvd_iff] at h ⊢
  intro i hi
  have t := h i hi
  rw [← C_ofNat (R := ℤ) 2, coeff_C_mul] at t
  exact (mul_eq_zero.mp t).resolve_left (by decide)

private lemma take_half (a b : ℕ) (ab : 2*a ≤ b) (u : (ZMod 2)[X])
    (h : X^b ∣ X*u^2) : X^a ∣ u := by
  rw [X_pow_dvd_iff] at h ⊢
  intro i hi
  have t := h (2*i+1) (by omega)
  rwa [coeff_X_mul,square_coeff_even] at t

private lemma vanishing_square_Q (h : ℕ) (hh : 8 ≤ h) (he : Even h)
    (ρ : ℤ[X] →+* (ZMod 2)[X]) (x : ρ X = X)
    (ker : ∀ F, ρ F = 0 ↔ (2:ℤ[X]) ∣ F)
    (surj : Function.Surjective ρ)
    (P D M Y : ℤ[X])
    (eq : (X+2)*P^2 + X^h*M + 4*Y = 2*(1+P)*D) :
    X^h ∣ ρ D := by
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have four : (4 : (ZMod 2)[X]) = 0 := by
    rw [show (4 : (ZMod 2)[X]) = 2*2 by norm_num,ch,zero_mul]
  have low : X^h ∣ X*(ρ P)^2 := by
    have e := congrArg ρ eq
    simp only [_root_.map_add,_root_.map_mul,_root_.map_pow,map_ofNat,x,ch,four,
      zero_mul,add_zero] at e
    exact ⟨-ρ M, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left e⟩
  have half := take_half (h/2) h (by omega) _ low
  obtain ⟨U',eU'⟩ := half
  obtain ⟨U,rfl⟩ := surj U'
  have lift : (2:ℤ[X]) ∣ P - X^(h/2)*U := by
    rw [← ker,map_sub,_root_.map_mul,_root_.map_pow,x,eU',sub_self]
  obtain ⟨V,eV⟩ := lift
  have pe : P = X^(h/2)*U + 2*V := by linear_combination eV
  have even : h = 2*(h/2) := by rw [even_iff_two_dvd] at he; omega
  have sq : P^2 = X^h * U^2 + 4 * (X^(h/2)*U*V+V^2) := by
    rw [pe,show (X:ℤ[X])^h = (X^(h/2))^2 by rw [←pow_mul];congr 1;omega]
    ring
  rw [sq] at eq
  have dd : X^h ∣ (1+P)*D - 2*(Y+(X+2)*(X^(h/2)*U*V+V^2)) := by
    apply cancel_two_X
    exact ⟨(X+2)*U^2+M, by linear_combination -eq⟩
  obtain ⟨Z,ez⟩ := dd
  have dv : X^h ∣ (1+ρ P)*ρ D := by
    have e := congrArg ρ ez
    simp only [_root_.map_sub,_root_.map_add,_root_.map_mul,_root_.map_pow,
      map_ofNat,_root_.map_one,x,ch,zero_mul,sub_zero] at e
    exact ⟨_,e⟩
  have xp : X ∣ ρ P := dvd_trans (dvd_pow_self _ (by omega : h/2 ≠ 0)) ⟨_,eU'⟩
  have cp : IsCoprime X (1+ρ P) :=
    prime_X.irreducible.coprime_iff_not_dvd.mpr fun bad =>
      prime_X.not_isUnit (isUnit_of_dvd_one ((dvd_add_left xp).mp bad))
  exact cp.pow_left.dvd_of_dvd_mul_left dv

-- First apply this to X*U, then to U after improving its order by one.
private lemma q_split_three (h : ℕ) (he : Even h)
    (ρ : ℤ[X] →+* (ZMod 2)[X]) (x : ρ X = X)
    (ker : ∀ F, ρ F = 0 ↔ (2:ℤ[X]) ∣ F)
    (surj : Function.Surjective ρ)
    (P R M C' Y : ℤ[X]) (low : X^(h/2) ∣ ρ P)
    (eq : R*P^2 + X^h*M + 4*Y = 2*C') :
    ∃ V K W : ℤ[X], R*V^2+M = 2*K ∧ C' = X^h*K + 2*(Y+R*W) := by
  obtain ⟨V',eV'⟩ := low
  obtain ⟨V,rfl⟩ := surj V'
  have lift : (2:ℤ[X]) ∣ P - X^(h/2)*V := by
    rw [← ker,map_sub,_root_.map_mul,_root_.map_pow,x,eV',sub_self]
  obtain ⟨J,eJ⟩ := lift
  let W := X^(h/2)*V*J+J^2
  have sq : P^2 = X^h * V^2 + 4*W := by
    have pe : P = X^(h/2)*V + 2*J := by linear_combination eJ
    have even : h = 2*(h/2) := by rw [even_iff_two_dvd] at he; omega
    dsimp only [W]
    rw [pe,show (X:ℤ[X])^h = (X^(h/2))^2 by rw [←pow_mul];congr 1;omega]
    ring
  rw [sq] at eq
  have dc : X^h ∣ C'-2*(Y+R*W) := by
    apply cancel_two_X
    exact ⟨R*V^2+M, by linear_combination -eq⟩
  obtain ⟨K,hK⟩ := dc
  refine ⟨V,K,W,?_,by linear_combination hK⟩
  apply mul_left_cancel₀ (pow_ne_zero h X_ne_zero)
  linear_combination eq + 2*hK

private lemma q_take_three (a b : ℕ) (ab : 2*a ≤ b) (p : (ZMod 2)[X])
    (hp : X^(b+2) ∣ X^2*X*p^2) : X^a ∣ p := by
  apply take_half a b ab
  rw [add_comm b 2,pow_add,mul_assoc] at hp
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp hp

private lemma q_constant_three (h : ℕ) (hh : 16 ≤ h)
    (ρ : ℤ[X] →+* (ZMod 2)[X]) (x : ρ X = X)
    (U D G Y Z V K W : ℤ[X]) (dz : X^2 ∣ Z)
    (dy : X^2 ∣ ρ Y-(1+X)) (cp : IsCoprime X (1+ρ U)) (xu : X ∣ ρ U)
    (v : X^2*(X+2)*V^2 + (X^2*(X+2)*G+2*Z-D-2*(1+X)*(1+U)) = 2*K)
    (k : (1+U)*D = X^h*K + 2*(Y+X^2*(X+2)*W)) :
    X^(h+2) ∣ ρ D := by
  -- Eliminate D before taking the two lowest coefficients.
  have dx : X^2 ∣ (1+U)*K+Y+(1+X)*(1+U)^2 := by
    apply cancel_two_X
    have idn : 2*((1+U)*K+Y+(1+X)*(1+U)^2) =
        X^2*((X+2)*((1+U)*(V^2+G)-2*W)) + 2*(1+U)*Z - X^h*K := by
      linear_combination -(1+U)*v - k
    rw [idn]
    exact dvd_sub (dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_right dz _))
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have dk : X^2 ∣ ρ K := by
    apply cp.pow_left.dvd_of_dvd_mul_left
    obtain ⟨F,hF⟩ := dx
    have e := congrArg ρ hF
    simp only [_root_.map_add,_root_.map_mul,_root_.map_pow,_root_.map_one,x,
      add_sq,map_ofNat,ch,zero_mul,add_zero,one_pow] at e
    have du : X^2 ∣ (ρ U)^2 := pow_dvd_pow_of_dvd xu 2
    have idn : (1+ρ U)*ρ K =
        X^2*ρ F - (ρ Y-(1+X)) - (1+X)*(ρ U)^2 - 2*(1+X) := by
      linear_combination e
    rw [idn,ch,zero_mul,sub_zero]
    exact dvd_sub (dvd_sub (dvd_mul_right ..) dy) (dvd_mul_of_dvd_right du _)
  apply cp.pow_left.dvd_of_dvd_mul_left
  have e := congrArg ρ k
  simp only [_root_.map_add,_root_.map_mul,_root_.map_pow,_root_.map_one,x,
    map_ofNat,ch,zero_mul,add_zero] at e
  rw [e,pow_add]
  exact mul_dvd_mul dvd_rfl dk

theorem q_initial_three (h : ℕ) (hh : 16 ≤ h) (he : Even h)
    (U D H G B Y Z : ℤ[X]) (du : U.natDegree < h) (dh : H.natDegree < h)
    (hs : H^2 = X^h * (G+2*B)) (dz : X^2 ∣ Z)
    (y0 : Y.coeff 0 % 2 = 1) (y1 : Y.coeff 1 % 2 = 1)
    (eq : X^2*(X+2)*U^2 + X^h*(X^2*(X+2)*G+2*Z-D-2*(1+X)*(1+U)) + 4*Y =
      2*(1+U)*D) :
    ∃ E V : ℤ[X], U = H+2*E ∧ D = 2*V := by
  let ρ := Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
  have x : ρ X = X := Polynomial.map_X _
  have ker (p : ℤ[X]) : ρ p = 0 ↔ (2:ℤ[X]) ∣ p := by
    rw [← C_ofNat (R := ℤ) 2]
    exact mod2_zero_iff p
  have surj : Function.Surjective ρ :=
    Polynomial.map_surjective (Int.castRingHom (ZMod 2)) (ZMod.ringHom_surjective _)
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have four : (4 : (ZMod 2)[X]) = 0 := by
    rw [show (4 : (ZMod 2)[X]) = 2*2 by norm_num,ch,zero_mul]
  let M := X^2*(X+2)*G+2*Z-D-2*(1+X)*(1+U)
  have e := congrArg ρ eq
  simp only [_root_.map_add,_root_.map_mul,_root_.map_pow,_root_.map_sub,map_ofNat,
    x,ch,four,zero_mul,add_zero,sub_zero] at e
  have low : X^h ∣ X^2*X*(ρ U)^2 := by
    exact ⟨_, by exact (eq_neg_of_add_eq_zero_left e).trans (mul_neg _ _).symm⟩
  have xu : X ∣ ρ U := by
    rw [← pow_one X]
    exact q_take_three 1 2 le_rfl _ ((pow_dvd_pow _ (by omega)).trans low)
  have cp : IsCoprime X (1+ρ U) :=
    prime_X.irreducible.coprime_iff_not_dvd.mpr fun bad =>
      prime_X.not_isUnit (isUnit_of_dvd_one ((dvd_add_left xu).mp bad))
  have dd : X^h ∣ ρ D := by
    have half : X^(h/2) ∣ ρ (X*U) := by
      rw [_root_.map_mul,x]
      apply take_half (h/2) h (by omega)
      rwa [mul_pow,← mul_assoc,mul_comm X (X^2)]
    have first : (X+2)*(X*U)^2 + X^h*M + 4*Y = 2*((1+U)*D) := by
      dsimp only [M]
      linear_combination eq
    obtain ⟨_,K,W,_,k⟩ :=
      q_split_three h he ρ x ker surj _ _ _ _ _ half first
    apply cp.pow_left.dvd_of_dvd_mul_left
    have r := congrArg ρ k
    simp only [_root_.map_add,_root_.map_mul,_root_.map_pow,_root_.map_one,
      map_ofNat,x,ch,zero_mul,add_zero] at r
    exact ⟨_,r⟩
  have strong : X^(h+2) ∣ ρ D := by
    have half : X^(h/2) ∣ ρ U := by
      apply q_take_three (h/2) h (by omega)
      rw [eq_neg_of_add_eq_zero_left e,dvd_neg,pow_add]
      exact mul_dvd_mul dvd_rfl (dvd_sub (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
        ((pow_dvd_pow _ (by omega)).trans dd))
    have second : X^2*(X+2)*U^2 + X^h*M + 4*Y = 2*((1+U)*D) := by
      rwa [← mul_assoc 2 (1+U) D]
    obtain ⟨V,K,W,v,k⟩ :=
      q_split_three h he ρ x ker surj _ _ _ _ _ half second
    have dy : X^2 ∣ ρ Y-(1+X) := by
      rw [X_pow_dvd_iff]
      intro i hi
      have hy : (ρ Y).coeff i = 1 := by
        change (Y.map (Int.castRingHom (ZMod 2))).coeff i = 1
        rw [coeff_map]
        change (Y.coeff i : ZMod 2) = 1
        rw [← sub_eq_zero,← Int.cast_one,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
        interval_cases i <;> norm_num <;> omega
      rw [coeff_sub,hy]
      interval_cases i <;> norm_num [coeff_add,coeff_one,coeff_X]
    exact q_constant_three h hh ρ x U D G Y Z V K W dz dy cp xu v k
  have s := congrArg ρ hs
  simp only [_root_.map_add,_root_.map_mul,_root_.map_pow,map_ofNat,x,ch,zero_mul,add_zero] at s
  have second : X^2*X*(ρ (U-H))^2 = X^h * ρ D := by
    rw [_root_.map_sub,sub_sq,ch,zero_mul,zero_mul,sub_zero,s]
    linear_combination e
  have z : ρ (U-H) = 0 := by
    have d : X^(2*h+2) ∣ X^2*X*(ρ (U-H))^2 := by
      rw [second,two_mul h,add_assoc,pow_add X h (h+2)]
      exact mul_dvd_mul dvd_rfl strong
    have l := q_take_three h (2*h) le_rfl _ d
    have small : (ρ (U-H)).natDegree < h :=
      lt_of_le_of_lt natDegree_map_le (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt du dh))
    ext i
    rw [coeff_zero]
    rcases lt_or_ge i h with lt|ge
    · exact X_pow_dvd_iff.mp l i lt
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [z,zero_pow (by decide : 2 ≠ 0),mul_zero,eq_comm] at second
  have d0 := (mul_eq_zero.mp second).resolve_left (pow_ne_zero h X_ne_zero)
  obtain ⟨E,eE⟩ := (ker _).mp z
  obtain ⟨V,eV⟩ := (ker _).mp d0
  exact ⟨E,V,by linear_combination eE,eV⟩

theorem dyadic_three (r h : ℕ) (hr : 4 ≤ r) (eh : h = 2^r) :
    ∃ G H B : ℤ[X],
      (∀ i : ℕ, G.coeff i =
        if (∃ t : ℕ, 2 ≤ t ∧ t < r ∧ i + 2^t = h) then 1 else 0) ∧
      H^2 = X^h * (G + 2 * B) ∧ X^(h/2) ∣ G ∧ X^(3*h/4) ∣ H ∧
      X^(h/2) ∣ B ∧ H.natDegree < h ∧
      (∃ T : ℤ[X], H = X^(3*h/4)+X^(7*h/8)*T) ∧
      B.coeff (3*h/4-2) = 1 ∧ B.natDegree ≤ h-2 ∧ H.coeff (h-2) = 1 ∧ B.coeff (h-7) = 0 := by
  induction r, hr using Nat.le_induction generalizing h with
  | base =>
    change h = 16 at eh
    subst h
    refine ⟨X^12 + X^8, X^14 + X^12, X^10, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      have ex : (∃ t : ℕ, 2 ≤ t ∧ t < 4 ∧ i + 2^t = 16) ↔ i = 12 ∨ i = 8 := by
        constructor
        · rintro ⟨t, ht, ht', hit⟩
          interval_cases t <;> norm_num at hit <;> omega
        · rintro (rfl | rfl)
          · exact ⟨2, by decide, by decide, by decide⟩
          · exact ⟨3, by decide, by decide, by decide⟩
      simp only [coeff_add, coeff_X_pow, ex]
      split_ifs <;> omega
    · ring
    · exact dvd_add (pow_dvd_pow _ (by decide)) (pow_dvd_pow _ (by decide))
    · exact dvd_add (pow_dvd_pow _ (by decide)) (pow_dvd_pow _ (by decide))
    · exact pow_dvd_pow _ (by decide)
    · exact lt_of_le_of_lt (natDegree_add_le ..) (by simp)
    · exact ⟨1, by rw [mul_one, add_comm]⟩
    · exact coeff_X_pow_self 10
    · simp
    · norm_num [coeff_add, coeff_X_pow]
    · norm_num [coeff_X_pow]
  | succ a ha ih =>
    let m : ℕ := 2^a
    obtain ⟨J,H,B,cJ,hsq,_,dH,dB,hH,_,_,hB,cH,cB⟩ := ih m rfl
    have hm : 16 ≤ m := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    have dm : 16 ∣ m := pow_dvd_pow 2 ha
    have h2 : h = 2*m := eh.trans (pow_succ' 2 a)
    rw [h2]
    refine ⟨X^m*J + X^m, X^m*H + X^(m+m/2), X^m*B + X^(m/2)*H,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      have ex : (∃ t : ℕ, 2 ≤ t ∧ t < a+1 ∧ i + 2^t = 2*m) ↔
          i = m ∨ (m ≤ i ∧ ∃ t : ℕ, 2 ≤ t ∧ t < a ∧ i-m + 2^t = m) := by
        constructor
        · rintro ⟨t,ht,ht',hit⟩
          rcases (Nat.lt_succ_iff.mp ht').eq_or_lt with rfl | lt
          · left
            change i + m = 2*m at hit
            omega
          · have hp : 2^t < m := Nat.pow_lt_pow_right (by decide) lt
            exact .inr ⟨by omega, t, ht, lt, by omega⟩
        · rintro (hi | ⟨hi,t,ht,ht',hit⟩)
          · exact ⟨a, by omega, by omega, by change i + m = 2*m; omega⟩
          · exact ⟨t, ht, by omega, by omega⟩
      simp only [coeff_add, coeff_X_pow_mul', coeff_X_pow, cJ, ex]
      by_cases hi : i = m
      · have no : ¬ (∃ t : ℕ, 2 ≤ t ∧ t < a ∧ i-m + 2^t = m) := by
          rintro ⟨t,_,ht,hit⟩
          have hp : 2^t < m := Nat.pow_lt_pow_right (by decide) ht
          omega
        simp only [if_neg no, ite_self, zero_add, if_pos hi, if_pos (Or.inl hi)]
      · by_cases hm' : m ≤ i <;> simp [hi, hm']
    · have half : ((X : ℤ[X])^(m/2))^2 = X^m := by
        rw [← pow_mul, show m/2*2 = m by omega]
      rw [add_sq, mul_pow, hsq, pow_mul' (X : ℤ[X]) 2 m, pow_add, mul_pow, half]
      ring
    · exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
        (pow_dvd_pow _ (by omega))
    · have d : (X : ℤ[X])^(m + 3*m/4) ∣ X^m*H := by
        rw [pow_add]
        exact mul_dvd_mul dvd_rfl dH
      exact dvd_add ((pow_dvd_pow _ (by omega)).trans d) (pow_dvd_pow _ (by omega))
    · have d : (X : ℤ[X])^(m/2 + 3*m/4) ∣ X^(m/2)*H := by
        rw [pow_add]
        exact mul_dvd_mul dvd_rfl dH
      exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
        ((pow_dvd_pow _ (by omega)).trans d)
    · have d := natDegree_mul_le (p := (X : ℤ[X])^m) (q := H)
      rw [natDegree_X_pow] at d
      apply lt_of_le_of_lt (natDegree_add_le ..)
      rw [natDegree_X_pow]
      omega
    · obtain ⟨T, ht⟩ := dH
      refine ⟨T, ?_⟩
      rw [ht, ← mul_assoc, ← pow_add, show m+3*m/4 = 7*(2*m)/8 by omega,
        show m+m/2 = 3*(2*m)/4 by omega, add_comm]
    · have hz := X_pow_dvd_iff.mp dB (3*(2*m)/4-2-m) (by omega)
      rw [coeff_add, coeff_X_pow_mul', coeff_X_pow_mul',
        if_pos (by omega : m ≤ 3*(2*m)/4-2), if_pos (by omega : m/2 ≤ 3*(2*m)/4-2),
        hz, zero_add, show 3*(2*m)/4-2-m/2 = m-2 by omega, cH]
    · have db := natDegree_mul_le (p := (X : ℤ[X])^m) (q := B)
      have dh := natDegree_mul_le (p := (X : ℤ[X])^(m/2)) (q := H)
      rw [natDegree_X_pow] at db dh
      exact (natDegree_add_le ..).trans (by omega)
    · rw [coeff_add, coeff_X_pow_mul', coeff_X_pow,
        if_pos (by omega : m ≤ 2*m-2), if_neg (by omega : 2*m-2 ≠ m+m/2),
        add_zero, show 2*m-2-m = m-2 by omega, cH]

    · rw [coeff_add, coeff_X_pow_mul', coeff_X_pow_mul',
        if_pos (by omega : m ≤ 2*m-7), if_pos (by omega : m/2 ≤ 2*m-7),
        show 2*m-7-m=m-7 by omega,cB,coeff_eq_zero_of_natDegree_lt (by omega : H.natDegree < 2*m-7-m/2),add_zero]

open BinomialPowerTwo

private lemma catalan_odd_bit (h : ℕ) (hh : 16 ≤ h) (four : 4 ∣ h)
    (H G B E R L : (ZMod 2)[X])
    (dG : X^(h/2) ∣ G) (dH : X^(3*h/4) ∣ H) (dB : X^(h/2) ∣ B)
    (cb : B.coeff (h-7) = 0)
    (eq : X^h*L = 1+X+X^3*G+X^h*R+X^3*(E^2+H*E)-
      (1+H)*(X^(h+1)+X^(h-4)+X^3*(G+B))+(1+X)*(1+H)^2) : False := by
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have big (P : (ZMod 2)[X]) (dp : X^(h/2) ∣ P) : X^h ∣ H*P := by
    have a := mul_dvd_mul dH dp
    rw [←pow_add] at a
    exact (pow_dvd_pow X (by omega)).trans a
  have eqb : X^h ∣ X^3*(B-E^2-H*E)+X^(h-4) := by
    have e : X^3*(B-E^2-H*E)+X^(h-4) = X^h*(R-L)-X^(h+1)-
        H*(X^(h+1)+X^(h-4)+X^3*(G+B))+(1+X)*(H*H)+2*((1+X)*(1+H)) := by
      linear_combination eq
    rw [e,ch,zero_mul,add_zero]
    exact dvd_add (dvd_sub (dvd_sub (dvd_mul_right ..) (pow_dvd_pow _ (by omega)))
      (big _ (dvd_add (dvd_add (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega)))
        (dvd_mul_of_dvd_right (dvd_add dG dB) _))))
      (dvd_mul_of_dvd_right (big _ ((pow_dvd_pow X (by omega)).trans dH)) _)
  have short : X^(h/2) ∣ B-E^2-H*E := by
    rw [X_pow_dvd_iff] at eqb ⊢
    intro i hi
    have c := eqb (i+3) (by omega)
    rwa [coeff_add,coeff_X_pow_mul,coeff_X_pow,if_neg (by omega : i+3 ≠ h-4),add_zero] at c
  have es : X^(h/2) ∣ E^2 := by
    rw [show E^2 = (B-H*E)-(B-E^2-H*E) by ring]
    exact dvd_sub (dvd_sub dB (dvd_mul_of_dvd_left ((pow_dvd_pow X (by omega)).trans dH) _)) short
  have low : X^(h/4) ∣ E := by
    rw [X_pow_dvd_iff] at es ⊢
    intro i hi
    rw [←square_coeff_even,es _ (by omega)]
  have he : X^h ∣ H*E := by
    have d := mul_dvd_mul dH low
    rwa [←pow_add,show 3*h/4+h/4=h by omega] at d
  have c := X_pow_dvd_iff.mp eqb (h-7+3) (by omega)
  rw [coeff_add,coeff_X_pow_mul,coeff_sub,coeff_sub,cb,X_pow_dvd_iff.mp he _ (by omega),
    square_coeff_odd _ _ (by omega),sub_zero,sub_zero,coeff_X_pow,
    if_pos (by omega : h-7+3=h-4),zero_add] at c
  exact one_ne_zero c

private lemma second_lift_three (h : ℕ) (A H E G B Y Z V S : ℤ[X])
    (hs : H^2 = X^h * (G+2*B))
    (eq : S*(H+2*E)^2 + X^h*(S*G+2*Z-2*V-2*(1+X)*A) + 4*Y = 2*A*(2*V)) :
    ∃ L : ℤ[X], (X^h+2*A)*L = Y+S*(E^2+H*E)-A*(Z+S*(G+B))+(1+X)*A^2 := by
  have e : X^h * (Z+S*(G+B)-V-(1+X)*A) = 2*(A*V-Y-S*(E^2+H*E)) := by
    apply mul_left_cancel₀ (by norm_num : (2:ℤ[X]) ≠ 0)
    linear_combination eq - S*hs
  obtain ⟨L,le⟩ := cancel_two_X h _ ⟨_,e.symm⟩
  have v : Z+S*(G+B)-V-(1+X)*A = 2*L := by
    apply mul_left_cancel₀ (pow_ne_zero h X_ne_zero)
    linear_combination e + 2*le
  exact ⟨-L,by linear_combination le + A*v⟩

set_option maxHeartbeats 1000000 in
theorem q_middle_three (h : ℕ) (hh : 16 ≤ h) (four : 4 ∣ h)
    (H G B A C' K R : ℤ[X]) (da : A.natDegree < h) (dh : H.natDegree < h)
    (hs : H^2 = X^h * (G+2*B))
    (dG : X^(h/2) ∣ G) (dH : X^(3*h/4) ∣ H) (dB : X^(h/2) ∣ B)
    (cb : B.coeff (h-7) = 0)
    (eq : X^h*C' - X^2*(X+2)*A^2 + 2*A*C' =
          X^2*(X+2)+(X^(2*h)*(1+X)+X^h*(X^2*(X+2))*(1+G)+2*X^h*(X^(h+1)+X^(h-4)))
          +4*(1+X+X^3*G)+8*K+4*X^h*R) : False := by
  let ρ := Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
  have x : ρ X = X := Polynomial.map_X _
  have du : (A-1).natDegree < h := by
    apply lt_of_le_of_lt (natDegree_sub_le ..)
    rw [natDegree_one]
    omega
  let S : ℤ[X] := X^2*(X+2)
  let Z : ℤ[X] := X^(h+1)+X^(h-4)
  let Y : ℤ[X] := 1+X+X^3*G+2*K+X^h*R
  let D := C'-(S+X^h*(1+X))
  have dz : X^2 ∣ Z := dvd_add (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
  have y0 : Y.coeff 0 % 2 = 1 := by
    simp [Y,coeff_ofNat_mul]
    omega
  have y1 : Y.coeff 1 % 2 = 1 := by
    simp [Y,coeff_one,coeff_X_pow_mul',coeff_ofNat_mul,show ¬ h ≤ 1 by omega]
  have first : S*(A-1)^2 + X^h*(S*G+2*Z-D-2*(1+X)*(1+(A-1))) + 4*Y =
      2*(1+(A-1))*D := by
    dsimp only [D,S,Z,Y]
    rw [two_mul h,pow_add X h h] at eq
    linear_combination -eq
  obtain ⟨E,V,u,v⟩ := q_initial_three h hh (even_iff_two_dvd.mpr (by omega))
    _ D H G B Y Z du dh hs dz y0 y1 first
  have eA : A = 1+(H+2*E) := by linear_combination u
  rw [u,v,← eA] at first
  obtain ⟨L,le⟩ := second_lift_three h A H E G B Y Z V S hs first
  have lift (k : ℕ) (F : ℤ[X]) (a : X^k ∣ F) : X^k ∣ ρ F := by
    obtain ⟨Z',z⟩ := a
    exact ⟨ρ Z',by rw [z,_root_.map_mul,_root_.map_pow,x]⟩
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have red := congrArg ρ le
  simp only [eA,Y,Z,S,_root_.map_add,_root_.map_mul,_root_.map_pow,_root_.map_sub,
    _root_.map_one,map_ofNat,x,ch,zero_mul,add_zero,← pow_succ] at red
  have bit : (ρ B).coeff (h-7) = 0 := by
    change (B.map (Int.castRingHom (ZMod 2))).coeff (h-7) = 0
    rw [coeff_map,cb,_root_.map_zero]
  exact catalan_odd_bit h hh four _ _ _ (ρ E) (ρ R) (ρ L)
    (lift _ _ dG) (lift _ _ dH) (lift _ _ dB) bit red

lemma tiny_reduce (p h : ℕ) [Fact p.Prime] (hp : 0 < h) (f P : ℤ[X]) (hf : f.Monic)
    (df : f.natDegree = h)
    (test : ∀ (K : Type) [CommRing K] [Nontrivial K] (φ : ℤ[X] →+* K),
      (p : K) = 0 → φ P = 0 → ∀ k : ℕ, 0 < k → k ≤ h →
      (∀ d : ℕ, k ∣ d → φ X ^ (p^d) = φ X) → False) : ¬ f ∣ P := by
  intro hd
  let ψ := mapRingHom (Int.castRingHom (ZMod p))
  have deg : (ψ f).natDegree = h := (hf.natDegree_map _).trans df
  have nz : ψ f ≠ 0 := (hf.map _).ne_zero
  have nu : ¬ IsUnit (ψ f) := fun hu =>
    (ne_of_gt hp) (deg.symm.trans (natDegree_eq_zero_of_isUnit hu))
  obtain ⟨i,hi,di⟩ := WfDvdMonoid.exists_irreducible_factor nu nz
  let _ : Fact (Irreducible i) := ⟨hi⟩
  let φ := (AdjoinRoot.mk i).comp ψ
  have char : (p : AdjoinRoot i) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg (AdjoinRoot.of i) (ZMod.natCast_self p)
  have zero : φ P = 0 := AdjoinRoot.mk_eq_zero.mpr (di.trans (map_dvd ψ hd))
  refine test (AdjoinRoot i) φ char zero i.natDegree hi.natDegree_pos
    ((natDegree_le_of_dvd di nz).trans_eq deg) ?_
  intro d hk
  have dv := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hk
  rw [Nat.card_eq_fintype_card, ZMod.card] at dv
  have z := AdjoinRoot.mk_eq_zero.mpr dv
  rw [map_sub, _root_.map_pow, sub_eq_zero] at z
  simpa only [φ, ψ, RingHom.comp_apply, coe_mapRingHom, map_X] using z

-- If the sum of the coefficients at 1 is below the radix, evaluation
-- at that radix encodes each coefficient separately, without carries.
private lemma q102_digits (f : ℕ[X]) (M : ℕ) (h : f.eval 1 < M) (i : ℕ) :
    f.eval M / M^i % M = f.coeff i := by
  have split (p : ℕ[X]) (x : ℕ) :
      p.eval x = x * p.divX.eval x + p.coeff 0 := by
    conv_lhs => rw [← X_mul_divX_add p]
    simp
  induction i generalizing f with
  | zero =>
    rw [pow_zero, Nat.div_one, split f M, Nat.mul_add_mod, Nat.mod_eq_of_lt]
    rw [split f 1] at h
    omega
  | succ i ih =>
    have h0 := h
    rw [split f 1] at h0
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have div : f.eval M / M = f.divX.eval M := by
      rw [split f M, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < M),
        Nat.div_eq_of_lt (by omega : f.coeff 0 < M), zero_add]
    rw [div, ih f.divX (by omega), coeff_divX]

private lemma q102_pack (z n M : ℕ) :
    (∑ i ∈ range n, (z/M^i%M)*M^i) = z % M^n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [sum_range_succ, ih, pow_succ]
    have h := Nat.mod_add_div (z % (M^n * M)) (M^n)
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), Nat.mod_mul_right_div_self, mul_comm (M^n)] at h
    exact h

private lemma q102_eq {K : Type} [CommRing K] (p : ℕ) (γ : ℕ[X] →+* K) (hp : (p:K) = 0)
    (f g : ℕ[X]) (a b : ℕ)
    (hf : f.eval 1 < 100000000) (hg : g.eval 1 < 100000000)
    (ef : f.eval 100000000 = a) (eg : g.eval 100000000 = b)
    (ha : a < 100000000^40) (hb : b < 100000000^40)
    (test : (List.range 40).all (fun i =>
      a/100000000^i%100000000%p == b/100000000^i%100000000%p) = true) :
    γ f = γ g := by
  have cast (m : ℕ) : ((m%p:ℕ):K) = (m:K) := by
    simpa [hp] using congrArg (Nat.cast : ℕ → K) (Nat.mod_add_div m p)
  have he (i : ℕ) : γ (C (f.coeff i)) = γ (C (g.coeff i)) := by
    have hc : f.coeff i % p = g.coeff i % p := by
      rw [← q102_digits f _ hf, ← q102_digits g _ hg, ef, eg]
      by_cases hi : i < 40
      · exact eq_of_beq ((List.all_eq_true.mp test) i (List.mem_range.mpr hi))
      · have hl := Nat.pow_le_pow_right (by decide : 0 < 100000000) (le_of_not_gt hi)
        rw [Nat.div_eq_of_lt (ha.trans_le hl), Nat.div_eq_of_lt (hb.trans_le hl)]
    have lift (z : ℕ) : γ (C z) = (z:K) := by
      rw [show (C z : ℕ[X]) = (z:ℕ[X]) by simp, map_natCast]
    rw [lift, lift, ← cast (f.coeff i), ← cast (g.coeff i), hc]
  let d := f.natDegree + g.natDegree + 1
  rw [f.as_sum_range_C_mul_X_pow' (show f.natDegree < d by dsimp [d]; omega),
      g.as_sum_range_C_mul_X_pow' (show g.natDegree < d by dsimp [d]; omega)]
  simp only [map_sum, map_mul, he]

-- An operation certifies a*b = c+d*b+F*q over the residue field.
-- For each operand the coefficient sum is at most 4600. The coefficient
-- sum of either product expression is below 10^8, so packed integer
-- multiplication and addition compute all coefficients simultaneously.
private lemma q102_ops {K : Type} [CommRing K] (p n F : ℕ) (φ : ℤ[X] →+* K)
    (hp : (p:K) = 0)
    (hz : φ (∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i) = 0)
    (hn : n < 20)
    (initial : (List.range 20).all (fun i => F/100000000^i%100000000 ==
      if i ≤ n then (n-i).centralBinom^2/(n-i+1)%p else 0) = true) :
    ∃ E : ℕ → K, E 0 = 0 ∧ E 1 = 1 ∧ E 100000000 = φ X ∧
    ∀ a b c d q : ℕ, (([a,b,c,d,q,F].all fun u => decide (u < 100000000^20) &&
           (List.range 20).all fun i => decide (u/100000000^i%100000000 ≤ 230)) = true ∧
        a*b < 100000000^40 ∧ c+d*b+F*q < 100000000^40 ∧
        (List.range 40).all (fun i => a*b/100000000^i%100000000%p ==
          (c+d*b+F*q)/100000000^i%100000000%p) = true) →
        E a * E b = E c + E d * E b := by
  let R (u : ℕ) := ∑ i ∈ range 20, (C (u/100000000^i%100000000) : ℕ[X]) * X^i
  let γ := φ.comp (mapRingHom (Nat.castRingHom ℤ))
  let E (u : ℕ) := γ (R u)
  have simple (u : ℕ) (i : ℕ) (hi : i < 20) (hu : u = 100000000^i) :
      R u = X^i := by
    ext j
    rw [show (R u).coeff j = if j < 20 then u/100000000^j%100000000 else 0 by
      simp [R], coeff_X_pow]
    by_cases hj : j < 20
    · have hsmall : ((X:ℕ[X])^i).eval 1 < 100000000 := by simp
      have hh := q102_digits (X^i) 100000000 hsmall j
      rw [eval_pow, eval_X, coeff_X_pow] at hh
      rw [if_pos hj, hu, hh]
    · rw [if_neg hj, if_neg (by omega : j ≠ i)]
  have zf : E F = 0 := by
    have coeff (i : ℕ) (hi : i < 20) :
        F/100000000^i%100000000 = if i ≤ n then (n-i).centralBinom^2/(n-i+1)%p else 0 :=
      eq_of_beq ((List.all_eq_true.mp initial) i (List.mem_range.mpr hi))
    have cast (m : ℕ) : ((m%p:ℕ):K) = (m:K) := by
      simpa [hp] using congrArg (Nat.cast : ℕ → K) (Nat.mod_add_div m p)
    change γ (∑ i ∈ range 20, (C (F/100000000^i%100000000) : ℕ[X]) * X^i) = 0
    rw [map_sum, ← hz, map_sum]
    rw [← sum_subset (range_mono (show n+1 ≤ 20 by omega)) (f := fun i =>
      γ (C (F/100000000^i%100000000) * X^i)) (by
        intro i hi hni
        rw [coeff i (mem_range.mp hi), if_neg (by simpa [mem_range] using hni : ¬ i ≤ n)]
        simp)]
    refine sum_congr rfl ?_
    intro i hi
    have le : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [coeff i (by omega), if_pos le]
    simp only [γ, RingHom.comp_apply, coe_mapRingHom, map_mul, map_C, map_X,
      _root_.map_pow, Nat.coe_castRingHom, map_natCast, cast]
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · simp [E,R]
  · simp [E,simple 1 0 (by decide) (by decide)]
  · simp [E,γ,simple 100000000 1 (by decide) (by decide)]
  intro a b c d q ht
  obtain ⟨sm, largeL, largeR, same⟩ := ht
  have sm' (u : ℕ) (hu : u ∈ [a,b,c,d,q,F]) :
      (R u).eval 1 ≤ 4600 ∧ (R u).eval 100000000 = u := by
    obtain ⟨low, digits⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp sm u hu)
    simp only [R,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one]
    refine ⟨?_, (q102_pack u 20 100000000).trans (Nat.mod_eq_of_lt (of_decide_eq_true low))⟩
    calc
      _ ≤ ∑ _ ∈ range 20, 230 := by
          exact sum_le_sum (fun i hi => of_decide_eq_true
            (List.all_eq_true.mp digits i (List.mem_range.mpr (mem_range.mp hi))))
      _ = 4600 := by simp
  obtain ⟨ha,ea⟩ := sm' a (by simp)
  obtain ⟨hb,eb⟩ := sm' b (by simp)
  obtain ⟨hc,ec⟩ := sm' c (by simp)
  obtain ⟨hd,ed⟩ := sm' d (by simp)
  obtain ⟨hq,eq⟩ := sm' q (by simp)
  obtain ⟨hF,eF⟩ := sm' F (by simp)
  have lhs : (R a * R b).eval 1 < 100000000 := by
    rw [eval_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul ha hb) (by decide)
  have rhs : (R c + R d * R b + R F * R q).eval 1 < 100000000 := by
    simp only [eval_add, eval_mul]
    have := Nat.mul_le_mul hd hb
    have := Nat.mul_le_mul hF hq
    omega
  have hh := q102_eq p γ hp _ _ _ _ lhs rhs (by simp [ea,eb]) (by simp [ec,ed,eb,eF,eq])
    largeL largeR same
  change γ (R F) = 0 at zf
  simp only [map_mul,map_add,zf,zero_mul,add_zero] at hh
  exact hh

private lemma q102_step {K : Type} [CommRing K] {E : ℕ → K} {x : K} {a b i j c : ℕ}
    (h0 : E 0 = 0) (ha : E a = x^i) (hb : E b = x^j)
    (hc : E a * E b = E c + E 0 * E b) : E c = x^(i+j) := by
  simpa only [ha,hb,h0,zero_mul,add_zero,pow_add] using hc.symm

private lemma q102_final {K : Type} [CommRing K] [Nontrivial K] {E : ℕ → K}
    {x : K} {a b m : ℕ} (h1 : E 1 = 1) (ex : E 100000000 = x) (ha : E a = x^m)
    (hc : E a * E b = E 1 + E 100000000 * E b) (hx : x^m = x) : False := by
  rw [ha,hx,h1,ex] at hc
  exact one_ne_zero (show (1:K)=0 by linear_combination -hc)


-- Repeated powering to the 5-th power, followed by Bézout certificates.
set_option maxHeartbeats 1500000 in
private lemma q102_char_11 {K : Type} [CommRing K] [Nontrivial K]
    (φ : ℤ[X] →+* K) (hp : ((5:ℕ) : K) = 0)
    (hz : φ (∑ i ∈ range (11+1), C (((11-i).centralBinom^2 / (11-i+1) : ℕ) : ℤ) * X^i) = 0)
    (k : ℕ) (hk : 0 < k) (hd : k ≤ 4)
    (hx : ∀ d : ℕ, k ∣ d → φ X ^ (5^d) = φ X) : False := by
  obtain ⟨E,z,o,ex,op⟩ := q102_ops 5 11 10000000200000002000000000000000000000004000000030000000300000000000000000000000100000002
    φ hp hz (by decide) (by decide +kernel)
  have w1 : E 100000000 = φ X ^ 1 := by rw [pow_one, ex]
  have w2 : E 10000000000000000 = φ X ^ 2 :=
    q102_step z w1 w1 (op _ _ _ 0 0 (by decide +kernel))
  have w4 : E 100000000000000000000000000000000 = φ X ^ 4 :=
    q102_step z w2 w2 (op _ _ _ 0 0 (by decide +kernel))
  have w5 : E 10000000000000000000000000000000000000000 = φ X ^ 5 :=
    q102_step z w4 w1 (op _ _ _ 0 0 (by decide +kernel))
  have w10 : E 100000000000000000000000000000000000000000000000000000000000000000000000000000000 = φ X ^ 10 :=
    q102_step z w5 w5 (op _ _ _ 0 0 (by decide +kernel))
  have w20 : E 2000000020000000100000004000000040000000000000003000000000000000400000002 = φ X ^ 20 :=
    q102_step z w10 w10 (op _ _ _ 0 1000000030000000200000000000000010000000400000000000000020000000100000004 (by decide +kernel))
  have w25 : E 100000003000000010000000000000003000000030000000200000003 = φ X ^ 25 :=
    q102_step z w20 w5 (op _ _ _ 0 2000000030000000100000001 (by decide +kernel))
  have w50 : E 300000003000000040000000000000002000000030000000200000004000000030000000400000002 = φ X ^ 50 :=
    q102_step z w25 w25 (op _ _ _ 0 1000000040000000100000001 (by decide +kernel))
  have w100 : E 300000000000000040000000200000001000000000000000300000004000000010000000100000001 = φ X ^ 100 :=
    q102_step z w50 w50 (op _ _ _ 0 4000000000000000000000004000000000000000100000002000000020000000300000004 (by decide +kernel))
  have w125 : E 200000003000000020000000100000000000000010000000400000000000000020000000200000004 = φ X ^ 125 :=
    q102_step z w100 w25 (op _ _ _ 0 3000000030000000000000003000000040000000300000002 (by decide +kernel))
  have w250 : E 3000000020000000100000000000000040000000200000004000000020000000300000002 = φ X ^ 250 :=
    q102_step z w125 w125 (op _ _ _ 0 4000000040000000100000001000000010000000300000002000000000000000300000002 (by decide +kernel))
  have w500 : E 4000000030000000100000003000000020000000400000002000000020000000300000004 = φ X ^ 500 :=
    q102_step z w250 w250 (op _ _ _ 0 400000004000000040000000300000001000000040000000200000000 (by decide +kernel))
  have w625 : E 200000004000000010000000200000004000000030000000300000000000000040000000400000004 = φ X ^ 625 :=
    q102_step z w500 w125 (op _ _ _ 0 30000000200000004000000020000000100000002000000040000000000000001 (by decide +kernel))
  have bad3 : ¬ k ∣ 3 := fun hv => q102_final o ex w125
    (op _ 300000000000000030000000000000001000000020000000400000000000000000000000200000003 1 100000000 1000000020000000100000001000000040000000400000001000000020000000400000003 (by decide +kernel)) (hx 3 hv)
  have bad4 : ¬ k ∣ 4 := fun hv => q102_final o ex w625
    (op _ 3000000040000000300000000000000010000000300000002000000010000000000000001 1 100000000 10000000300000002000000020000000200000004000000030000000200000004 (by decide +kernel)) (hx 4 hv)
  have cases : ∀ j : Fin 5, 0 < j.val → j.val ∣ 3 ∨ j.val ∣ 4 := by decide +kernel
  rcases cases ⟨k, by omega⟩ hk with h | h
  · exact bad3 h
  · exact bad4 h

-- Repeated powering to the 229-th power, followed by Bézout certificates.
set_option maxHeartbeats 1500000 in
private lemma q102_char_19 {K : Type} [CommRing K] [Nontrivial K]
    (φ : ℤ[X] →+* K) (hp : ((229:ℕ) : K) = 0)
    (hz : φ (∑ i ∈ range (19+1), C (((19-i).centralBinom^2 / (19-i+1) : ℕ) : ℤ) * X^i) = 0)
    (k : ℕ) (hk : 0 < k) (hd : k ≤ 8)
    (hx : ∀ d : ℕ, k ∣ d → φ X ^ (229^d) = φ X) : False := by
  obtain ⟨E,z,o,ex,op⟩ := q102_ops 229 19 100000002000000120000010000000064000000500000014000000087000000570000015200000180000000530000007300000049000000850000018000000173000000380000006100000045
    φ hp hz (by decide) (by decide +kernel)
  have w1 : E 100000000 = φ X ^ 1 := by rw [pow_one, ex]
  have w2 : E 10000000000000000 = φ X ^ 2 :=
    q102_step z w1 w1 (op _ _ _ 0 0 (by decide +kernel))
  have w3 : E 1000000000000000000000000 = φ X ^ 3 :=
    q102_step z w2 w1 (op _ _ _ 0 0 (by decide +kernel))
  have w5 : E 10000000000000000000000000000000000000000 = φ X ^ 5 :=
    q102_step z w3 w2 (op _ _ _ 0 0 (by decide +kernel))
  have w7 : E 100000000000000000000000000000000000000000000000000000000 = φ X ^ 7 :=
    q102_step z w5 w2 (op _ _ _ 0 0 (by decide +kernel))
  have w14 : E 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = φ X ^ 14 :=
    q102_step z w7 w7 (op _ _ _ 0 0 (by decide +kernel))
  have w28 : E 114000001690000004900000041000001370000005400000027000000220000002500000045000001130000017200000050000002280000010000000082000000550000018700000039 = φ X ^ 28 :=
    q102_step z w14 w14 (op _ _ _ 0 1000002270000022100000169000001230000020700000002000001790000001500000106 (by decide +kernel))
  have w56 : E 159000001370000021900000141000001530000004000000097000000670000017000000001000001870000004800000157000000220000005400000069000001340000015700000176 = φ X ^ 56 :=
    q102_step z w28 w28 (op _ _ _ 0 1720000017400000223000002220000016600000200000001600000002300000041000002080000002900000159000001190000008800000035000000040000017100000208 (by decide +kernel))
  have w112 : E 161000001270000005300000049000000120000007500000192000000560000000500000047000000900000016900000139000001120000000600000094000000900000019100000099 = φ X ^ 112 :=
    q102_step z w56 w56 (op _ _ _ 0 910000010300000093000002030000012600000067000000150000017700000110000000790000008500000070000000860000016700000191000000550000001700000162 (by decide +kernel))
  have w224 : E 108000000910000007900000170000001800000018200000183000000090000010200000178000001480000004800000126000002190000019800000017000000470000018800000008 = φ X ^ 224 :=
    q102_step z w112 w112 (op _ _ _ 0 440000004400000061000001450000011800000064000001340000001000000020000001690000003000000178000000340000008600000164000001920000004500000182 (by decide +kernel))
  have w229 : E 20000000430000021300000031000001170000005300000210000000460000004900000205000002110000020900000174000001490000011000000197000002240000020800000038 = φ X ^ 229 :=
    q102_step z w224 w5 (op _ _ _ 0 10800000104000001780000013200000162 (by decide +kernel))
  have w458 : E 198000001480000008400000022000001250000016700000195000000930000008300000110000000290000011600000182000000650000001100000070000000980000013800000108 = φ X ^ 458 :=
    q102_step z w229 w229 (op _ _ _ 0 1710000000400000065000002190000007800000199000000900000002000000089000002160000006500000210000000240000014800000212000000620000009300000162 (by decide +kernel))
  have w687 : E 104000000140000011100000032000001640000003700000013000001970000002600000196000001240000005300000205000000710000001600000183000000060000008600000111 = φ X ^ 687 :=
    q102_step z w458 w229 (op _ _ _ 0 670000011900000170000000410000009600000051000001240000016200000228000001660000001000000130000000320000008000000143000001750000008100000104 (by decide +kernel))
  have w1145 : E 223000001890000002100000000000001040000009100000062000000490000020700000006000001710000022300000063000001500000007400000170000001080000007500000118 = φ X ^ 1145 :=
    q102_step z w687 w458 (op _ _ _ 0 2110000010900000037000000820000002000000162000000770000021600000039000001460000020100000027000000460000013700000055000001080000006600000162 (by decide +kernel))
  have w1603 : E 40000000780000020000000017000001360000011400000058000001290000004500000168000001940000007400000005000001520000009200000123000001410000010400000211 = φ X ^ 1603 :=
    q102_step z w1145 w458 (op _ _ _ 0 1860000020900000122000000190000016000000003000001380000000200000150000001530000003400000211000000910000010400000092000000250000009100000192 (by decide +kernel))
  have w3206 : E 147000001290000005000000024000001400000002100000014000002080000020500000126000001510000005900000177000001840000002200000044000000390000008700000177 = φ X ^ 3206 :=
    q102_step z w1603 w1603 (op _ _ _ 0 2260000006300000010000000240000008200000200000001140000007900000033000001190000014300000088000000780000014300000223000001820000003800000217 (by decide +kernel))
  have w6412 : E 93000001730000016200000001000000790000016500000204000000110000021700000008000000380000005000000051000001840000011400000145000000530000020100000135 = φ X ^ 6412 :=
    q102_step z w3206 w3206 (op _ _ _ 0 830000020400000167000001720000003700000177000001680000014800000021000001950000017600000068000000690000011100000215000000810000012600000052 (by decide +kernel))
  have w12824 : E 209000001370000017600000127000000560000020900000155000000930000006000000179000001710000008500000118000000520000003300000194000001530000020400000107 = φ X ^ 12824 :=
    q102_step z w6412 w6412 (op _ _ _ 0 1760000022400000022000001820000012200000127000000320000014100000146000001340000009500000024000001350000022800000083000000190000019000000138 (by decide +kernel))
  have w25648 : E 99000001780000019600000051000001580000005700000057000001890000009700000150000000480000009400000009000000810000007600000002000001280000006100000033 = φ X ^ 25648 :=
    q102_step z w12824 w12824 (op _ _ _ 0 1710000013200000024000001380000012500000156000000600000019000000042000000820000015500000045000000830000002000000040000001860000018600000157 (by decide +kernel))
  have w51296 : E 178000000890000011200000188000000110000005800000023000001850000000900000069000002020000011100000165000001710000014800000057000001820000002800000165 = φ X ^ 51296 :=
    q102_step z w25648 w25648 (op _ _ _ 0 1830000007000000143000002210000011800000145000001450000006300000090000000090000006200000158000001870000005200000199000000780000019400000219 (by decide +kernel))
  have w52441 : E 221000001130000012300000155000000140000001300000209000001980000003800000207000000700000005100000126000001450000011900000192000001460000018000000156 = φ X ^ 52441 :=
    q102_step z w51296 w1145 (op _ _ _ 0 770000020700000000000000460000015300000124000000550000001700000169000000170000019700000214000001900000003800000167000002250000012800000017 (by decide +kernel))
  have w104882 : E 209000002210000022400000132000000550000011400000116000001150000020600000221000000700000002100000211000001540000008200000121000000880000000100000011 = φ X ^ 104882 :=
    q102_step z w52441 w52441 (op _ _ _ 0 640000012500000165000001420000016000000141000000050000013700000155000000240000002200000191000001270000005300000118000001220000003800000108 (by decide +kernel))
  have w157323 : E 130000000720000018200000099000001170000002000000192000000990000021700000142000000970000005600000170000002110000005900000021000000120000013100000053 = φ X ^ 157323 :=
    q102_step z w104882 w52441 (op _ _ _ 0 1600000000300000017000002090000003400000138000001370000019600000098000002120000014600000182000000990000015100000124000000920000001900000154 (by decide +kernel))
  have w262205 : E 54000001820000006400000067000000170000018500000163000000050000006100000152000001390000014300000160000000840000016200000040000000800000021600000176 = φ X ^ 262205 :=
    q102_step z w157323 w104882 (op _ _ _ 0 1480000020100000055000001640000014300000131000001050000013900000019000001810000011500000007000000720000021100000118000001360000012900000121 (by decide +kernel))
  have w367087 : E 48000000260000010000000169000000900000013600000160000000570000020800000056000001550000015000000036000001580000013600000084000000730000009500000062 = φ X ^ 367087 :=
    q102_step z w262205 w104882 (op _ _ _ 0 650000014900000038000001240000008000000148000000810000017300000131000000830000017600000106000000840000009900000170000000350000022500000062 (by decide +kernel))
  have w734174 : E 125000001650000000700000097000000020000004900000217000002110000007900000115000000810000017400000042000001060000006300000047000001970000005100000140 = φ X ^ 734174 :=
    q102_step z w367087 w367087 (op _ _ _ 0 140000017800000134000002160000005100000221000001100000006100000168000000890000001300000066000001170000016700000095000001200000001800000179 (by decide +kernel))
  have w1468348 : E 110000000120000003700000198000000100000013100000014000000420000010800000024000001850000017800000024000000290000002300000152000001230000013100000214 = φ X ^ 1468348 :=
    q102_step z w734174 w734174 (op _ _ _ 0 530000015300000095000002270000013600000093000000680000000800000203000000630000017600000002000001460000008400000031000001130000022000000156 (by decide +kernel))
  have w2936696 : E 130000002120000003700000179000001060000017200000034000001160000005500000029000001780000006000000161000000860000007700000211000001500000005100000214 = φ X ^ 2936696 :=
    q102_step z w1468348 w1468348 (op _ _ _ 0 1920000019500000094000000490000003900000116000002120000002400000169000001620000009200000108000000520000014900000183000001170000013500000158 (by decide +kernel))
  have w5873392 : E 127000001950000003800000128000000880000019600000168000002100000017900000026000001310000022600000059000000430000012200000089000000720000018000000087 = φ X ^ 5873392 :=
    q102_step z w2936696 w2936696 (op _ _ _ 0 1830000002300000110000001510000011000000022000001600000012800000185000002230000009400000055000001420000005900000116000000900000000500000171 (by decide +kernel))
  have w11746784 : E 164000001220000014700000190000002120000015800000189000001260000017300000013000001890000019900000218000000980000008000000155000000280000002400000005 = φ X ^ 11746784 :=
    q102_step z w5873392 w5873392 (op _ _ _ 0 990000009700000037000000120000019100000130000001060000022300000110000001390000011800000212000000490000008500000027000000950000015900000163 (by decide +kernel))
  have w12008989 : E 14000000640000007300000078000001950000007200000137000000740000020900000147000002050000006200000020000002250000021800000144000000590000021900000200 = φ X ^ 12008989 :=
    q102_step z w11746784 w262205 (op _ _ _ 0 1540000017500000197000001310000000500000214000000990000000100000068000000880000006600000021000001430000009600000204000000690000022200000066 (by decide +kernel))
  have w24017978 : E 202000000160000005600000198000000000000016200000226000000900000018800000010000000040000003900000214000000960000018100000202000000360000005100000102 = φ X ^ 24017978 :=
    q102_step z w12008989 w12008989 (op _ _ _ 0 1960000002600000072000001740000006600000076000000360000012400000019000001350000004000000175000001180000017600000140000000610000022200000164 (by decide +kernel))
  have w36026967 : E 91000001870000000600000038000001930000021100000078000001520000014400000197000001760000014000000017000000030000008700000223000001080000020400000203 = φ X ^ 36026967 :=
    q102_step z w24017978 w12008989 (op _ _ _ 0 800000016800000144000001520000001200000197000001230000016100000220000000670000001600000104000001550000021000000138000001350000002000000001 (by decide +kernel))
  have w60044945 : E 58000001570000011400000182000001980000008400000077000000360000012700000002000001370000017000000064000000780000000700000186000001150000006700000181 = φ X ^ 60044945 :=
    q102_step z w36026967 w24017978 (op _ _ _ 0 620000017600000189000000920000003700000014000000700000021200000058000000340000006900000014000000340000000300000171000001510000019200000049 (by decide +kernel))
  have w84062923 : E 82000000930000019600000060000001510000013900000163000001550000011900000213000001500000022500000151000000400000011800000166000000690000010500000132 = φ X ^ 84062923 :=
    q102_step z w60044945 w24017978 (op _ _ _ 0 370000005000000077000001370000013500000000000002110000016900000028000000460000007600000014000000280000013300000005000000780000007900000102 (by decide +kernel))
  have w168125846 : E 147000000400000008100000137000002120000021600000062000001190000007100000153000000830000012100000019000002120000017200000207000000270000006800000190 = φ X ^ 168125846 :=
    q102_step z w84062923 w84062923 (op _ _ _ 0 830000020100000007000000750000014600000078000000380000008800000056000000560000000800000048000001770000015300000227000000030000004400000098 (by decide +kernel))
  have w336251692 : E 117000001090000015000000199000001940000016200000132000001550000008000000070000002030000002600000219000000700000022100000134000001060000002900000158 = φ X ^ 336251692 :=
    q102_step z w168125846 w168125846 (op _ _ _ 0 830000014400000085000001490000019500000067000000420000002300000062000001880000001200000056000001030000014800000023000000760000017200000071 (by decide +kernel))
  have w672503384 : E 86000001400000008600000095000001830000022100000189000001790000006100000082000000740000010700000081000000650000010900000082000000360000000200000095 = φ X ^ 672503384 :=
    q102_step z w336251692 w336251692 (op _ _ _ 0 1780000018900000041000000340000004700000031000000120000012900000024000002170000015800000182000001080000002600000032000002180000000700000115 (by decide +kernel))
  have w1345006768 : E 75000001130000004200000216000001600000018800000078000002240000001100000012000002210000016600000045000001080000016600000056000000420000010000000174 = φ X ^ 1345006768 :=
    q102_step z w672503384 w672503384 (op _ _ _ 0 680000012800000115000000230000017800000115000000000000022500000098000000570000021400000014000001280000020200000005000001640000017600000100 (by decide +kernel))
  have w2690013536 : E 92000001410000012100000081000001970000016100000039000000470000000300000097000000040000008200000070000001070000010700000188000000320000003200000080 = φ X ^ 2690013536 :=
    q102_step z w1345006768 w1345006768 (op _ _ _ 0 1290000020400000167000001040000020200000220000000130000009000000211000001100000004100000147000000470000016400000109000000710000012300000040 (by decide +kernel))
  have w2750058481 : E 32000001820000017200000040000002010000022100000174000002150000012500000181000001100000001700000150000000590000001900000112000001990000004300000118 = φ X ^ 2750058481 :=
    q102_step z w2690013536 w60044945 (op _ _ _ 0 690000004200000030000000430000016000000099000000490000016200000110000000810000005300000054000000130000020500000105000000520000013800000024 (by decide +kernel))
  have w5500116962 : E 42000000240000008900000151000002200000014600000010000000990000022500000133000001180000020200000138000000940000001800000218000000650000020400000107 = φ X ^ 5500116962 :=
    q102_step z w2750058481 w2750058481 (op _ _ _ 0 1080000021100000049000002130000004400000195000000060000002900000038000000850000010200000173000000570000013000000224000001210000011100000190 (by decide +kernel))
  have w8250175443 : E 146000001310000015400000099000001770000002600000093000000230000004600000198000001790000005400000142000000390000003900000058000000040000001900000200 = φ X ^ 8250175443 :=
    q102_step z w5500116962 w2750058481 (op _ _ _ 0 1990000022800000146000000170000015500000146000000400000015100000099000002230000008400000117000001550000014700000073000000570000019900000154 (by decide +kernel))
  have w13750292405 : E 4000001040000019900000175000001580000008600000038000000340000009900000109000000300000010000000006000000480000016500000188000000670000012800000141 = φ X ^ 13750292405 :=
    q102_step z w8250175443 w5500116962 (op _ _ _ 0 1780000017700000193000001810000013700000225000000240000012100000043000001040000020800000185000000260000004500000057000002020000013400000162 (by decide +kernel))
  have w19250409367 : E 109000001080000012500000078000001120000008100000128000000900000007700000170000002150000005800000002000000440000017600000217000002050000001400000116 = φ X ^ 19250409367 :=
    q102_step z w13750292405 w5500116962 (op _ _ _ 0 1680000000600000022000000320000001700000054000002150000016500000130000001770000008000000064000000550000002500000205000000030000008900000007 (by decide +kernel))
  have w38500818734 : E 170000000340000000700000145000000150000020900000205000000470000007500000195000000220000014000000167000002080000019300000062000001570000022000000042 = φ X ^ 38500818734 :=
    q102_step z w19250409367 w19250409367 (op _ _ _ 0 2020000001100000057000002000000009900000112000001750000016000000176000000330000016800000129000001220000001600000194000000130000017900000064 (by decide +kernel))
  have w77001637468 : E 26000001690000016000000024000000150000007200000129000000660000018600000133000001860000005300000218000000500000001200000138000000490000011800000106 = φ X ^ 77001637468 :=
    q102_step z w38500818734 w38500818734 (op _ _ _ 0 460000001800000200000001340000004000000193000002090000009700000097000001980000007000000107000001270000003100000161000000500000018700000103 (by decide +kernel))
  have w154003274936 : E 206000000070000018100000069000001840000010700000141000000740000013600000055000001910000008600000127000001520000001200000142000000600000021500000040 = φ X ^ 154003274936 :=
    q102_step z w77001637468 w77001637468 (op _ _ _ 0 2180000010800000157000000870000012500000008000001590000007100000077000001520000015700000014000000710000003100000062000001910000016400000203 (by decide +kernel))
  have w308006549872 : E 139000000760000007900000004000001790000004900000140000001210000019800000134000001230000010700000227000000270000002500000139000001490000001200000188 = φ X ^ 308006549872 :=
    q102_step z w154003274936 w154003274936 (op _ _ _ 0 710000022300000043000000320000012900000097000000410000008500000103000000220000006000000020000001740000017900000176000001630000016900000067 (by decide +kernel))
  have w616013099744 : E 225000001670000003700000133000000390000018500000112000002280000022000000148000001460000015900000009000000380000011600000187000000650000020300000057 = φ X ^ 616013099744 :=
    q102_step z w308006549872 w308006549872 (op _ _ _ 0 850000011900000145000001540000012500000174000000600000020800000089000000000000008700000109000001190000013700000219000000380000006900000031 (by decide +kernel))
  have w629763392149 : E 38000000940000011600000154000000990000013500000200000000110000016500000160000001270000017500000220000001500000000700000081000000230000015300000011 = φ X ^ 629763392149 :=
    q102_step z w616013099744 w13750292405 (op _ _ _ 0 2130000005500000085000001270000022600000204000000040000004100000168000001460000022100000116000001030000009200000205000001510000008700000158 (by decide +kernel))
  have w1259526784298 : E 186000001960000020300000115000001040000001900000037000001930000008500000010000002240000019300000130000000410000020000000057000000600000004700000195 = φ X ^ 1259526784298 :=
    q102_step z w629763392149 w629763392149 (op _ _ _ 0 700000013400000056000000600000011600000172000001330000009700000176000001270000021500000065000001120000021700000150000000740000018500000207 (by decide +kernel))
  have w1889290176447 : E 128000001430000006900000167000000480000012400000224000000690000016700000038000001880000016200000189000000450000004200000137000001300000005700000143 = φ X ^ 1889290176447 :=
    q102_step z w1259526784298 w629763392149 (op _ _ _ 0 1980000003300000159000000450000000900000154000001260000011200000030000000860000005800000132000000250000022400000089000000820000005800000131 (by decide +kernel))
  have w3148816960745 : E 36000001200000010100000146000000140000018800000026000000600000012100000041000000580000019700000134000001500000002600000228000000350000018700000179 = φ X ^ 3148816960745 :=
    q102_step z w1889290176447 w1259526784298 (op _ _ _ 0 2210000017700000178000000930000019100000014000000280000021300000039000002250000022600000017000000620000010500000185000001180000022300000061 (by decide +kernel))
  have w4408343745043 : E 208000000000000010000000164000001910000020500000189000000010000016500000163000000960000001200000107000001880000000900000067000000620000002100000166 = φ X ^ 4408343745043 :=
    q102_step z w3148816960745 w1259526784298 (op _ _ _ 0 550000018300000040000001210000000900000062000001800000000300000056000001620000014300000176000000940000008200000086000000610000018400000029 (by decide +kernel))
  have w8816687490086 : E 207000001420000019500000025000001600000022500000112000001830000020300000081000002200000008800000171000001760000003600000225000000960000016500000100 = φ X ^ 8816687490086 :=
    q102_step z w4408343745043 w4408343745043 (op _ _ _ 0 2120000003400000058000000130000008900000013000002070000010300000104000001660000003700000192000001680000021100000221000001850000001900000030 (by decide +kernel))
  have w17633374980172 : E 159000001200000012400000184000000270000003700000007000000210000013500000052000002250000008600000132000000480000015900000016000000530000008300000180 = φ X ^ 17633374980172 :=
    q102_step z w8816687490086 w8816687490086 (op _ _ _ 0 260000011200000056000000730000012900000089000000740000005500000031000000390000000600000008000001740000020800000108000001320000002800000091 (by decide +kernel))
  have w35266749960344 : E 2000000160000020400000196000000940000016900000081000001960000014100000149000001590000006100000130000000310000017100000175000000380000008100000178 = φ X ^ 35266749960344 :=
    q102_step z w17633374980172 w17633374980172 (op _ _ _ 0 910000019300000142000000860000013100000109000001720000021400000010000002220000000000000117000001070000019800000138000002220000018100000141 (by decide +kernel))
  have w70533499920688 : E 147000000120000002700000146000000460000010800000079000000110000007600000075000001500000018300000125000000280000007200000168000001270000011800000163 = φ X ^ 70533499920688 :=
    q102_step z w35266749960344 w35266749960344 (op _ _ _ 0 40000005600000225000000650000019000000103000001070000009200000123000000470000021700000186000001780000001900000219000000300000009000000044 (by decide +kernel))
  have w141066999841376 : E 71000001110000012900000051000000040000000200000003000000910000008400000087000000550000013900000228000000430000019800000106000000890000017200000050 = φ X ^ 141066999841376 :=
    q102_step z w70533499920688 w70533499920688 (op _ _ _ 0 830000015600000133000001580000020000000018000000150000000300000001000001170000008300000083000002190000005100000106000001620000020100000228 (by decide +kernel))
  have w144215816802121 : E 228000000520000001100000217000000680000022500000088000001020000012900000219000000630000012400000138000000210000000000000053000001260000003800000002 = φ X ^ 144215816802121 :=
    q102_step z w141066999841376 w3148816960745 (op _ _ _ 0 370000007600000036000000880000004000000051000001440000003800000049000001970000007400000053000000570000021800000227000001680000002300000036 (by decide +kernel))
  have w288431633604242 : E 66000000000000017700000222000002240000000000000033000001610000014600000038000002210000003700000036000000160000009500000072000000560000007400000205 = φ X ^ 288431633604242 :=
    q102_step z w144215816802121 w144215816802121 (op _ _ _ 0 10000012300000134000000110000008600000075000001590000017900000064000001950000008500000179000000950000006300000017000000340000003900000194 (by decide +kernel))
  have w432647450406363 : E 204000001030000012900000147000001270000021300000053000000280000002400000043000000800000022100000108000001960000009700000118000000220000017100000221 = φ X ^ 432647450406363 :=
    q102_step z w288431633604242 w144215816802121 (op _ _ _ 0 1630000012900000167000000840000003700000185000000410000007800000084000001690000005200000112000001470000018600000081000000180000011500000050 (by decide +kernel))
  have w721079084010605 : E 168000000400000003600000015000001750000008600000122000001040000017300000014000002060000003100000223000000450000010400000056000001860000001200000199 = φ X ^ 721079084010605 :=
    q102_step z w432647450406363 w288431633604242 (op _ _ _ 0 1820000002200000029000001970000022800000218000001080000022100000173000001070000001300000195000000240000004800000042000000640000004000000066 (by decide +kernel))
  have w1009510717614847 : E 86000000210000001300000137000000220000021500000161000001800000002400000196000001050000004400000133000000950000017600000174000000650000013500000153 = φ X ^ 1009510717614847 :=
    q102_step z w721079084010605 w288431633604242 (op _ _ _ 0 960000015800000187000000620000004700000222000001060000007800000007000002120000004300000202000000630000005800000030000000530000002800000150 (by decide +kernel))
  have w2019021435229694 : E 90000000650000013300000202000002090000011500000188000000850000016200000111000001320000022600000105000002010000006000000133000002260000016900000101 = φ X ^ 2019021435229694 :=
    q102_step z w1009510717614847 w1009510717614847 (op _ _ _ 0 680000004100000176000002070000010300000038000002250000007900000120000001590000006000000009000000510000017900000129000001410000008400000177 (by decide +kernel))
  have w4038042870459388 : E 67000002060000018200000079000001340000009400000059000001710000008900000163000001980000003900000168000001320000007600000214000000000000018000000044 = φ X ^ 4038042870459388 :=
    q102_step z w2019021435229694 w2019021435229694 (op _ _ _ 0 850000008000000192000000670000019700000157000002210000018400000053000001810000010700000125000002020000013600000086000000740000011200000185 (by decide +kernel))
  have w8076085740918776 : E 51000002240000000100000186000000640000020800000104000001520000016200000184000000380000014300000072000001900000015300000098000001700000022600000109 = φ X ^ 8076085740918776 :=
    q102_step z w4038042870459388 w4038042870459388 (op _ _ _ 0 1380000007700000207000001290000000500000186000001470000002600000208000000710000010600000157000001700000000900000174000000550000000900000178 (by decide +kernel))
  have w16152171481837552 : E 221000000340000006100000219000001380000008900000156000000470000017500000118000002020000020700000133000002220000002100000058000001780000010400000153 = φ X ^ 16152171481837552 :=
    q102_step z w8076085740918776 w8076085740918776 (op _ _ _ 0 820000001300000033000000060000000300000043000001210000007800000167000001120000020000000208000002120000009500000072000000820000007000000225 (by decide +kernel))
  have w32304342963675104 : E 93000000230000021600000151000000260000007500000217000000860000017400000074000000110000022100000143000001270000013900000154000001310000020400000087 = φ X ^ 32304342963675104 :=
    q102_step z w16152171481837552 w16152171481837552 (op _ _ _ 0 640000001500000069000001090000014500000036000000660000013900000160000000260000012600000180000000080000018200000200000000040000003100000045 (by decide +kernel))
  have w33025422047685709 : E 16000000690000010000000023000001820000014500000103000000730000009500000178000001090000015700000198000000120000019400000014000002060000007900000211 = φ X ^ 33025422047685709 :=
    q102_step z w32304342963675104 w721079084010605 (op _ _ _ 0 520000015200000011000001020000013900000173000000310000019800000142000000820000008300000163000000000000016300000007000000960000004800000034 (by decide +kernel))
  have w66050844095371418 : E 160000000590000019200000039000000560000005500000187000001060000015600000155000000180000021200000073000001280000017800000048000001530000006500000039 = φ X ^ 66050844095371418 :=
    q102_step z w33025422047685709 w33025422047685709 (op _ _ _ 0 270000009300000123000001690000020200000185000001940000015300000024000000410000008200000063000002270000000700000221000000750000018800000159 (by decide +kernel))
  have w99076266143057127 : E 48000001830000012800000143000001690000017900000170000001650000014900000090000000450000022400000206000000520000001600000206000001740000013900000162 = φ X ^ 99076266143057127 :=
    q102_step z w66050844095371418 w33025422047685709 (op _ _ _ 0 410000022300000221000002040000009000000223000001510000000500000160000001590000019200000004000000690000010600000143000000280000021400000164 (by decide +kernel))
  have w165127110238428545 : E 162000000470000011000000176000000480000021900000214000001350000000500000107000001360000006400000044000000000000006500000006000001570000001500000134 = φ X ^ 165127110238428545 :=
    q102_step z w99076266143057127 w66050844095371418 (op _ _ _ 0 1230000003500000017000001840000022600000207000001840000020700000172000002070000004600000121000001880000019000000220000001940000015100000056 (by decide +kernel))
  have w231177954333799963 : E 17000002210000006700000010000000730000002400000064000001080000001900000129000000920000020900000115000001740000009000000218000001500000003500000171 = φ X ^ 231177954333799963 :=
    q102_step z w165127110238428545 w66050844095371418 (op _ _ _ 0 430000004600000031000001940000007000000119000000500000008900000121000001380000021400000172000002190000007300000166000001170000010100000036 (by decide +kernel))
  have w462355908667599926 : E 143000000750000005700000083000001660000004200000185000001880000014700000020000001710000016900000163000002020000002900000217000001490000009500000210 = φ X ^ 462355908667599926 :=
    q102_step z w231177954333799963 w231177954333799963 (op _ _ _ 0 600000006600000116000000300000018600000210000001800000007500000193000001670000001900000065000001810000008200000103000000520000007400000065 (by decide +kernel))
  have w924711817335199852 : E 76000001850000001000000080000000030000019700000186000002060000015100000133000001820000005600000044000000280000019300000183000002140000017300000228 = φ X ^ 924711817335199852 :=
    q102_step z w462355908667599926 w462355908667599926 (op _ _ _ 0 680000001700000009000000760000007100000086000001880000014400000142000000420000017700000096000001000000002000000176000000490000019600000120 (by decide +kernel))
  have w1849423634670399704 : E 151000001440000019300000161000001960000008700000194000000590000013000000140000000540000010400000065000000360000006000000224000001460000019600000122 = φ X ^ 1849423634670399704 :=
    q102_step z w924711817335199852 w924711817335199852 (op _ _ _ 0 510000008000000165000000810000003300000118000000170000019900000221000000980000002300000126000002250000016800000186000002080000005900000094 (by decide +kernel))
  have w3698847269340799408 : E 206000000000000007700000154000001540000012400000033000000650000016700000013000002220000010900000052000000460000003200000151000002250000010100000079 = φ X ^ 3698847269340799408 :=
    q102_step z w1849423634670399704 w1849423634670399704 (op _ _ _ 0 1300000017600000166000001390000011900000052000000320000022600000014000001580000012100000100000001790000003200000091000000060000012600000100 (by decide +kernel))
  have w7397694538681598816 : E 222000001880000003300000058000002150000005900000167000000590000022100000115000001240000022800000116000000970000015400000067000000410000021600000053 = φ X ^ 7397694538681598816 :=
    q102_step z w3698847269340799408 w3698847269340799408 (op _ _ _ 0 710000008700000012000000910000016000000099000001730000015500000158000001460000012100000019000000060000022300000060000000770000018400000051 (by decide +kernel))
  have w7562821648920027361 : E 123000002070000012700000193000000580000001600000094000002180000003400000164000001450000008500000014000000840000010000000159000000340000001300000203 = φ X ^ 7562821648920027361 :=
    q102_step z w7397694538681598816 w165127110238428545 (op _ _ _ 0 110000010600000015000000550000005600000195000001260000010700000122000001010000002500000222000001790000000200000192000001980000022500000021 (by decide +kernel))
  have bad5 : ¬ k ∣ 5 := fun hv => q102_final o ex w629763392149
    (op _ 161000000740000015900000161000000460000009900000157000001450000006300000102000000970000021000000152000001600000014200000099000001160000016700000144 1 100000000 1640000021400000195000000470000016400000007000001310000007200000073000001080000003000000086000000740000014600000223000001560000018800000025 (by decide +kernel)) (hx 5 hv)
  have bad6 : ¬ k ∣ 6 := fun hv => q102_final o ex w144215816802121
    (op _ 145000001750000014400000025000000250000011400000131000000160000000300000125000000240000021500000050000001050000014200000023000001540000007000000026 1 100000000 840000009800000187000002170000009300000159000001360000003500000044000000560000020200000157000000350000019000000054000001520000010200000108 (by decide +kernel)) (hx 6 hv)
  have bad7 : ¬ k ∣ 7 := fun hv => q102_final o ex w33025422047685709
    (op _ 133000001400000007700000024000001280000011300000208000001510000019200000072000001660000006300000207000002170000003400000007000001030000004300000104 1 100000000 670000006200000135000001570000007300000088000000390000001800000087000002120000008600000059000000030000011200000075000001440000021700000223 (by decide +kernel)) (hx 7 hv)
  have bad8 : ¬ k ∣ 8 := fun hv => q102_final o ex w7562821648920027361
    (op _ 211000000620000010500000020000000720000000800000012000001210000011100000206000000630000005600000069000000550000006200000117000002110000010700000097 1 100000000 760000008400000170000001820000005900000012000000030000001000000001000001040000012900000207000000310000002000000105000001510000017100000005 (by decide +kernel)) (hx 8 hv)
  have cases : ∀ j : Fin 9, 0 < j.val → j.val ∣ 5 ∨ j.val ∣ 6 ∨ j.val ∣ 7 ∨ j.val ∣ 8 := by decide +kernel
  rcases cases ⟨k, by omega⟩ hk with h | h | h | h
  · exact bad5 h
  · exact bad6 h
  · exact bad7 h
  · exact bad8 h

lemma tiny_Q_eleven_nineteen (h : ℕ) (hs : h = 4 ∨ h = 8) (f : ℤ[X]) (hf : f.Monic)
    (df : f.natDegree = h) :
    ¬ f ∣ ∑ i ∈ range (2*h+3+1), C (((2*h+3-i).centralBinom^2 / (2*h+3-i+1) : ℕ) : ℤ) * X^i := by
  rcases hs with rfl | rfl
  · let _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact tiny_reduce 5 4 (by decide) f _ hf df (fun _ _ _ => q102_char_11)
  · let _ : Fact (Nat.Prime 229) := ⟨by norm_num⟩
    exact tiny_reduce 229 8 (by decide) f _ hf df (fun _ _ _ => q102_char_19)


theorem q_three_integral (r h : ℕ) (hr : 2 ≤ r) (eh : h = 2^r)
    (f : ℤ[X]) (hf : f.Monic) (df : 4 ≤ f.natDegree) (le : f.natDegree ≤ h+1) :
    ¬ f ∣ ∑ i ∈ range (2*h+3+1),
      C (((2*h+3-i).centralBinom^2 / (2*h+3-i+1) : ℕ) : ℤ) * X^i := by
  intro div
  obtain ⟨A,D,W,_,da,_,shape,c⟩ :=
    q_decompose_exact (2*h+3) f.natDegree (by omega) (by omega) f hf rfl div
  rw [show 2*h+3-1=2*h+2 by omega] at c shape
  have ci : ∀ i, i < 2*h+2 → 4*W.coeff i =
      (((2*h+3-i).centralBinom^2 / (2*h+3-i+1) : ℕ) : ℤ) :=
    fun i hi => by rw [c,if_pos hi]
  rcases lt_trichotomy f.natDegree h with small|same|large
  · have ev := q_gap _ _ 3 (by omega : 3 < f.natDegree)
      (by omega : 3 < 2*h+2-2*f.natDegree+1) A D W shape
    have wi := ci 3 (by omega)
    rw [Nat.add_sub_cancel] at wi
    have odd := q_three_cubic r h hr eh _ wi
    omega
  · by_cases big : 4 ≤ r
    · have hh : 16 ≤ h := eh.symm ▸ (Nat.pow_le_pow_right (by decide : 0 < 2) big)
      have four : 4 ∣ h := by rw [eh]; exact pow_dvd_pow 2 hr
      rw [same,show 2*h+2-2*h=2 by omega] at shape
      obtain ⟨G,H,B,j,s,dg,dh,db,sm,_,_,_,_,cb⟩ := dyadic_three r h big eh
      obtain ⟨K,R,form⟩ := q_pattern_three r h big eh G j W c
      exact q_middle_three h hh four H G B A D K R (by omega) sm s dg dh db cb (shape.symm.trans form)
    · have hs : h = 4 ∨ h = 8 := by rw [eh];interval_cases r <;> decide
      exact tiny_Q_eleven_nineteen h hs f hf same div
  · rw [show f.natDegree=h+1 by omega,show 2*h+2-2*(h+1)=0 by omega,pow_zero,one_mul] at shape
    exact q_three_odd r h hr eh A D W shape ci

theorem q_decompose (n d : ℕ) (pd : 0 < d) (size : 2*d < n)
    (f : ℤ[X]) (hf : f.Monic) (deg : f.natDegree = d)
    (div : f ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i) :
    ∃ A D W : ℤ[X], f = X^d+2*A ∧ A.natDegree < d ∧ D.natDegree ≤ n-d-1 ∧
      W = X^d * D - X^(n-1-2*d)*(X+2)*A^2 + 2*A*D ∧
      ∀ i, i < n-1 → 4*W.coeff i = (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) := by
  obtain ⟨A,D,W,a,b,c,e,w⟩ := q_decompose_exact n d pd size f hf deg div
  exact ⟨A,D,W,a,b,c,e,fun i hi => by rw [w,if_pos hi]⟩

theorem small_factor_Q (h s d : ℕ) (dh : d < h) (ds : d ≤ s)
    (W A D : ℤ[X]) (weak : ∀ i < s, 2 ∣ W.coeff i) (low : ∀ i : ℕ, i+1 < s → 4 ∣ W.coeff i)
    (odd : ¬ 2 ∣ W.coeff s)
    (eq : W = X^d*D-X^(2*h+s-1-2*d)*(X+2)*A^2+2*A*D) :
    ∀ i : ℕ, i+s+1 < 2*d → 2 ∣ A.coeff i := by
  have coeff (i : ℕ) (hi : i ≤ s) :
      W.coeff i = (if d ≤ i then D.coeff (i-d) else 0) + 2*(A*D).coeff i := by
    rw [eq, mul_assoc (X^(2*h+s-1-2*d)) (X+2) (A^2), mul_assoc 2 A D, coeff_add, coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul',
      coeff_ofNat_mul, if_neg (by omega : ¬2*h+s-1-2*d ≤ i), sub_zero]
  let ρ := Int.castRingHom (ZMod 2)
  have parity (P : ℤ[X]) (i : ℕ) : (P.map ρ).coeff i = 0 ↔ 2 ∣ P.coeff i := by
    rw [coeff_map]
    simpa [ρ] using ZMod.intCast_zmod_eq_zero_iff_dvd (P.coeff i) 2
  have dv : X^(s-d) ∣ D.map ρ := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [parity]
    have h₁ := coeff (i+d) (by omega)
    rw [if_pos (by omega : d ≤ i+d), Nat.add_sub_cancel] at h₁
    have h₂ := weak (i+d) (by omega)
    omega
  obtain ⟨T,ht⟩ := dv
  have cop : IsCoprime X T := by
    apply (irreducible_X.coprime_iff_not_dvd).mpr
    rw [X_dvd_iff]
    intro hz
    have he : 2 ∣ D.coeff (s-d) := by
      rw [← parity, ht, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, hz]
    have hs := coeff s le_rfl
    rw [if_pos ds] at hs
    omega
  intro i hi
  have prod : X^(s-d+(i+1)) ∣ (A*D).map ρ := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    rw [parity]
    have h₁ := coeff j (by omega)
    rw [if_neg (by omega : ¬d ≤ j)] at h₁
    have h₂ := low j (by omega)
    omega
  rw [Polynomial.map_mul, ht, mul_left_comm (A.map ρ), pow_add] at prod
  have hd : X^(i+1) ∣ A.map ρ * T :=
    (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp prod
  have ha : X^(i+1) ∣ A.map ρ := cop.pow_left.dvd_of_dvd_mul_right hd
  exact (parity A i).mp (X_pow_dvd_iff.mp ha i (by omega))

private lemma q_first_bits (r s : ℕ) (hr : 4 ≤ r) (hs : s < 2^(r+1)) (W : ℤ[X])
    (w : ∀ i, i < 2^(r+1)+s-1 → 4*W.coeff i =
      (((2^(r+1)+s-i).centralBinom^2 / (2^(r+1)+s-i+1) : ℕ) : ℤ)) :
    (∀ i < s, 2 ∣ W.coeff i) ∧ (∀ i : ℕ, i+1 < s → 4 ∣ W.coeff i) ∧ ¬ 2 ∣ W.coeff s := by
  have hh : 16 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have h2 := pow_succ' (2:ℕ) r
  have low (i : ℕ) (hi : i+1 < s) : 4 ∣ W.coeff i := by
    have d := catalan_bulk (r+1) (2^(r+1)) (s-i) (by omega) rfl (by omega) (by omega)
    have wi := w i (by omega)
    rw [show 2^(r+1)+s-i=2^(r+1)+(s-i) by omega] at wi
    have dv : (16:ℤ) ∣ 4*W.coeff i := by rw [wi];exact_mod_cast d
    omega
  refine ⟨?_,low,?_⟩
  · intro i hi
    by_cases sm : i+1 < s
    · exact dvd_trans (by decide : (2:ℤ) ∣ 4) (low _ sm)
    have wi := w i (by omega)
    rw [show 2^(r+1)+s-i=2*2^r+1 by omega] at wi
    have := catalan_start r _ (by omega) rfl _ wi
    omega
  · have wi := w s (by omega)
    rw [Nat.add_sub_cancel,h2] at wi
    have := catalan_second r _ (by omega) rfl _ wi
    omega

theorem q_pivot (h s d : ℕ) (size : 2*d < 2*h+s) (hd : h ≤ d) (sd : s < d)
    (W A D : ℤ[X]) (weak : ∀ i < s, 2 ∣ W.coeff i) (odd : ¬ 2 ∣ W.coeff s)
    (eq : W = X^d*D-X^(2*h+s-1-2*d)*(X+2)*A^2+2*A*D) :
    (∀ i < d-h, 2 ∣ A.coeff i) ∧ ¬ 2 ∣ A.coeff (d-h) := by
  let ρ := Int.castRingHom (ZMod 2)
  have parity (P : ℤ[X]) (i : ℕ) : 2 ∣ P.coeff i ↔ (P.map ρ).coeff i = 0 := by
    rw [coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).symm
  have bit (i : ℕ) (hi : i ≤ d-h) :
      2 ∣ W.coeff (2*i+1+(2*h+s-1-2*d)) ↔ 2 ∣ A.coeff i := by
    have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
    rw [parity,parity,eq]
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
      Polynomial.map_pow,Polynomial.map_X,Polynomial.map_ofNat,ch,zero_mul,add_zero]
    rw [coeff_sub,coeff_X_pow_mul',if_neg (by omega : ¬d ≤ 2*i+1+(2*h+s-1-2*d)),
      zero_sub,neg_eq_zero,mul_assoc,coeff_X_pow_mul,coeff_X_mul,BinomialPowerTwo.square_coeff_even]
  refine ⟨fun i hi => (bit i hi.le).mp (weak _ (by omega)),?_⟩
  have p := bit (d-h) le_rfl
  rw [show 2*(d-h)+1+(2*h+s-1-2*d)=s by omega] at p
  exact fun bad => odd (p.mpr bad)

theorem q_extra_degree (r s n d : ℕ) (hr : 4 ≤ r) (hs : s < 2^(r+1)) (en : n = 2^(r+1)+s)
    (f : ℤ[X]) (hf : f.Monic) (deg : f.natDegree = d) (pd : 0 < d) (size : 2*d < n)
    (div : f ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i) :
    (d < 2^r → d ≤ s → ∀ i : ℕ, i+s+1 < 2*d → 4 ∣ f.coeff i) ∧
    (2^r ≤ d → s < d → (∀ i < d-2^r, 4 ∣ f.coeff i) ∧ ¬ 4 ∣ f.coeff (d-2^r)) := by
  obtain ⟨A,D,W,eA,_,_,eq,w⟩ := q_decompose n d pd size f hf deg div
  rw [en] at w
  obtain ⟨weak,low,odd⟩ := q_first_bits r s hr hs W w
  rw [en,pow_succ'] at eq
  have four (i : ℕ) (hi : i < d) : 4 ∣ f.coeff i ↔ 2 ∣ A.coeff i := by
    rw [eA,coeff_add,coeff_X_pow,if_neg hi.ne,coeff_ofNat_mul]
    omega
  constructor
  · intro lt ds i hi
    have result := small_factor_Q _ _ _ lt ds W A D weak low odd eq i hi
    exact (four _ (by omega)).mpr result
  · intro le sd
    rw [en,pow_succ'] at size
    obtain ⟨lo,p⟩ := q_pivot _ _ _ size le sd W A D weak odd eq
    have hpos : 0 < 2^r := by positivity
    exact ⟨fun i hi => (four _ (by omega)).mpr (lo i hi),
      fun bad => p ((four _ (by omega)).mp bad)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/28270
-- Credit: @Dolcruz for even degree at even indices.
open Polynomial OeisA115257

lemma even_truncation_pos (m : ℕ) (x : ℝ) :
    0 < ((polyQ (2 * m)).map (algebraMap ℚ ℝ)).eval x := by
  let c (k : ℕ) : ℝ := (Nat.centralBinom k : ℝ) ^ 2 / ((k : ℝ) + 1)
  let r (k : ℕ) : ℝ := 4 * (2 * (k : ℝ) + 1) ^ 2 / (((k : ℝ) + 1) * (k + 2))
  have hc (k : ℕ) : 0 ≤ c k := by dsimp [c]; positivity
  have hr (k : ℕ) : c (k + 1) = r k * c k := by
    have h : ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    have h' : (Nat.centralBinom (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) / ((k : ℝ) + 1) :=
      (eq_div_iff hk).2 (by linarith only [h])
    dsimp [c, r]
    push_cast
    rw [h']
    field_simp
    ring
  have hmono (k : ℕ) : r k ≤ r (k + 1) := by
    dsimp [r]
    push_cast
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [show 0 ≤ (8 * (k : ℝ) + 6) * ((k : ℝ) + 2) by positivity]
  have triple (k : ℕ) : 0 ≤ c k + 2 * c (k + 1) * x + c (k + 2) * x ^ 2 := by
    have h : 0 ≤ c k * (1 + r k * x) ^ 2 +
        ((r (k + 1) - r k) * c (k + 1)) * x ^ 2 :=
      add_nonneg (mul_nonneg (hc k) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hmono k)) (hc _)) (sq_nonneg _))
    rw [hr (k + 1), hr k]
    rw [hr k] at h
    linarith only [h]
  have lower (j : ℕ) : 1 + c (2*j) * x ^ (2*j) ≤
      2 * ∑ k ∈ Finset.range (2*j + 1), c k * x ^ k := by
    induction j with
    | zero => norm_num [c, Nat.centralBinom]
    | succ j ih =>
      rw [Nat.mul_succ, show 2*j + 2 + 1 = (2*j+1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have hx : 0 ≤ x ^ (2*j) := by rw [pow_mul]; positivity
      have h := mul_nonneg hx (triple (2*j))
      rw [show 2*j+1+1 = 2*j+2 by omega]
      simp only [pow_add, pow_one]
      linarith only [ih, h]
  have hv : ((polyQ (2*m)).map (algebraMap ℚ ℝ)).eval x =
      ∑ k ∈ Finset.range (2*m + 1), c k * x ^ k := by
    simp [polyQ, c]
  rw [hv]
  have hx : 0 ≤ x ^ (2*m) := by rw [pow_mul]; positivity
  linarith [lower m, mul_nonneg (hc (2*m)) hx]

lemma even_degree_of_no_real_root (p : ℝ[X]) :
    (∀ x : ℝ, p.eval x ≠ 0) → Even p.natDegree := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit u hu => simp [natDegree_eq_zero_of_isUnit hu]
  | mul a i ha hi ih =>
    intro h
    have ha' := ih (fun x hx => h x (by simp [hx]))
    have h1 : i.natDegree ≠ 1 := by
      intro hdeg
      obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one
        (show i.degree = 1 by rw [degree_eq_natDegree hi.ne_zero, hdeg]; rfl)
      exact h x (by simp [IsRoot.def.mp hx])
    have h2 := hi.natDegree_le_two
    have he : Even i.natDegree := by
      rcases (show i.natDegree = 0 ∨ i.natDegree = 2 by omega) with h₀ | h₂
      · simp [h₀]
      · simp [h₂]
    rw [natDegree_mul hi.ne_zero ha]
    exact he.add ha'

lemma divisor_degree_even (m : ℕ) {g : ℚ[X]} (hg : g ∣ polyQ (2*m)) :
    Even g.natDegree := by
  obtain ⟨f, hf⟩ := hg
  have h := even_degree_of_no_real_root (g.map (algebraMap ℚ ℝ)) (by
    intro x hx
    have hp := even_truncation_pos m x
    rw [hf, Polynomial.map_mul, Polynomial.eval_mul, hx, zero_mul] at hp
    exact (lt_irrefl _ hp))
  simpa using h

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/28270
-- Credit: @Dolcruz for the even-index divisor theorem used after reversal.
open A115257Lift A115257Power in
theorem even_reciprocal_Q (m : ℕ) (f : ℤ[X]) (hf : f.Monic) (pos : 0 < f.coeff 0)
    (div : f ∣ ∑ i ∈ range (2*m+1), C (((2*m-i).centralBinom^2 / (2*m-i+1) : ℕ) : ℤ) * X^i) :
    Even f.natDegree := by
  let a (j : ℕ) : ℤ := ((j.centralBinom^2 / (j+1) : ℕ) : ℤ)
  let R : ℤ[X] := ∑ i ∈ range (2*m+1), C (a (2*m-i)) * X^i
  let φ := Int.castRingHom ℚ
  change f ∣ R at div
  have a0 : a 0 = 1 := by decide
  have deg : (R.map φ).natDegree = 2*m :=
    ((monic_revInt a (2*m) a0).natDegree_map φ).trans (natDegree_revInt a (2*m) a0)
  have hc (i : ℕ) : R.coeff i = if i ≤ 2*m then a (2*m-i) else 0 :=
    coeff_revInt a (2*m) i
  have eq : (R.map φ).reverse = polyQ (2*m) := by
    ext i
    rw [coeff_reverse, deg, coeff_map, hc, polyQ,
      coeff_truncRat (fun j => (j.centralBinom:ℚ)^2 / ((j:ℚ)+1)) (2*m) i]
    by_cases hi : i ≤ 2*m
    · rw [revAt_le hi, if_pos (by omega : 2*m-i ≤ 2*m), Nat.sub_sub_self hi, if_pos hi]
      simpa only [a, φ, Int.coe_castRingHom, Int.cast_natCast, ↓reduceIte] using aN_cast true i
    · rw [revAt_eq_self_of_lt (by omega : 2*m < i), if_neg hi, if_neg hi, map_zero]
  have rev : (f.map φ).reverse ∣ polyQ (2*m) := by
    obtain ⟨g,hg⟩ := div
    rw [← eq, hg, Polynomial.map_mul, reverse_mul_of_domain]
    exact dvd_mul_right _ _
  have ht : (f.map φ).natTrailingDegree = 0 := by
    apply natTrailingDegree_eq_zero.mpr
    right
    rw [coeff_map]
    change (f.coeff 0 : ℚ) ≠ 0
    exact_mod_cast pos.ne'
  have hev := divisor_degree_even m rev
  rwa [reverse_natDegree, ht, Nat.sub_zero, hf.natDegree_map] at hev

theorem missing_prime (f F : ℤ[X]) (hf : f.Monic) (nd : ¬ f ∣ F) :
    ∃ p : ℕ, p.Prime ∧ ¬ f.map (Int.castRingHom (ZMod p)) ∣ F.map (Int.castRingHom (ZMod p)) := by
  let R := F %ₘ f
  have hn : R ≠ 0 := fun h => nd ((modByMonic_eq_zero_iff_dvd hf).mp h)
  let a := R.coeff R.natDegree
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hn
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (a.natAbs+1)
  refine ⟨p,prime,?_⟩
  intro hd
  have hz : R.map (Int.castRingHom (ZMod p)) = 0 := by
    rw [show R = F %ₘ f from rfl, map_modByMonic _ hf, modByMonic_eq_zero_iff_dvd (hf.map _)]
    exact hd
  have hc := congrArg (fun q : (ZMod p)[X] => q.coeff R.natDegree) hz
  simp only [coeff_map,coeff_zero] at hc
  have hv : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hc
  have hdv : p ∣ a.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hv
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hdv
  omega

theorem q_binary (n d : ℕ) (pd : 0 < d) (size : 2*d ≤ n)
    (f : ℤ[X]) (hf : f.Monic) (deg : f.natDegree = d)
    (div : f ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i)
    (r : ℕ) (hr : 2^r ≤ n) : d ≤ n-2^r ∨ 2^r ≤ 2*d := by
  by_contra! h
  have large : 1 ≤ r := by
    by_contra! sm
    rw [show r=0 by omega,pow_zero] at h
    omega
  obtain ⟨A,D,W,_,_,_,w,c⟩ := q_decompose n d pd (by omega) f hf deg div
  have ev := q_gap d _ (n-2^r) (by omega) (by omega : n-2^r < n-1-2*d+1) A D W w
  have wi := c (n-2^r) (by omega)
  rw [show n-(n-2^r) = 2^r by omega] at wi
  have div8 : (2:ℕ)^3 ∣ (2^r).centralBinom^2 / (2^r+1) := by
    have d8 : (8:ℤ) ∣ ((((2^r).centralBinom^2 / (2^r+1)) : ℕ) : ℤ) := by
      rw [← wi]
      omega
    exact_mod_cast d8
  have nz : (2^r).centralBinom^2 / (2^r+1) ≠ 0 := (A115257Power.aN_pos true _).ne'
  rw [Nat.prime_two.pow_dvd_iff_le_factorization nz] at div8
  have v : ((2^r).centralBinom^2 / (2^r+1)).factorization 2 = 2 :=
    A115257Power.pow2_aN_val true r large
  omega

theorem catalan_tail_two (r h : ℕ) (hr : 3 ≤ r) (eh : h = 2^r) (W : ℤ[X])
    (w : ∀ i : ℕ, i < 2*h+1 → 4*W.coeff i = (((2*h+2-i).centralBinom^2 / (2*h+2-i+1) : ℕ) : ℤ)) :
    (∀ i, i ≤ h → (4:ℤ) ∣ W.coeff i - (X*(X+2) : ℤ[X]).coeff i) ∧ W.coeff (2*h-1) = 25 := by
  have hh : 8 ≤ h := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    norm_num at this
    omega
  obtain ⟨hl, ht⟩ := catalan_tail r h hr eh W.divX (by
    intro i hi
    rw [coeff_divX, w (i+1) (by omega), show 2*h+2-(i+1) = 2*h+1-i by omega])
  constructor
  · intro i hi
    cases i with
    | zero =>
      rw [coeff_X_mul_zero, sub_zero]
      have hd := catalan_bulk (r+1) (2*h) 2 (by omega) (by rw [pow_succ]; omega)
        (by decide) (by omega)
      have hw := w 0 (by omega)
      rw [Nat.sub_zero] at hw
      omega
    | succ i =>
      have hd := hl i (by omega)
      rw [coeff_divX] at hd
      rw [coeff_X_mul]
      exact hd
  · rw [coeff_divX, show 2*h-2+1 = 2*h-1 by omega] at ht
    exact ht

theorem q_middle (h : ℕ) (hh : 8 ≤ h) (he : Even h)
    (A D W : ℤ[X]) (c : W.coeff (2*h-2) = 25)
    (low : ∀ i, i < h → (4:ℤ) ∣ W.coeff i - (X+2 : ℤ[X]).coeff i)
    (w : W = X^h * D - (X+2)*A^2 + 2*A*D) : False := by
  let ρ := Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
  have x : ρ X = X := Polynomial.map_X _
  have ker (p : ℤ[X]) : ρ p = 0 ↔ (2:ℤ[X]) ∣ p := by
    rw [← C_ofNat (R := ℤ) 2]
    exact mod2_zero_iff p
  have surj : Function.Surjective ρ :=
    Polynomial.map_surjective (Int.castRingHom (ZMod 2)) (ZMod.ringHom_surjective _)
  let a (i : ℕ) := (W.coeff i - (X+2:ℤ[X]).coeff i) / 4
  let Y := ∑ i ∈ range h, C (a i)*X^i
  have dy : X^h ∣ W-(X+2)-4*Y := by
    rw [X_pow_dvd_iff]
    intro i hi
    have coeff : Y.coeff i = a i := by
      simp only [Y,finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,mem_range,if_pos hi]
    rw [coeff_sub,coeff_sub,← C_ofNat (R := ℤ) 4,coeff_C_mul,coeff]
    exact sub_eq_zero.mpr (Int.mul_ediv_cancel' (low i hi)).symm
  obtain ⟨R,er⟩ := dy
  have e : (X+2)*(A-1)^2 + X^h*(R-D) + 4*Y = 2*(1+(A-1))*(D-(X+2)) := by
    linear_combination w - er
  have div := vanishing_square_Q h hh he ρ x ker surj _ _ _ _ e
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have d := X_pow_dvd_iff.mp div (h-2) (by omega)
  simp only [_root_.map_sub,_root_.map_add,map_ofNat,x,ch,add_zero,coeff_sub,
    coeff_X,if_neg (by omega : 1 ≠ h-2),sub_zero] at d
  have red := congrArg ρ w
  simp only [_root_.map_sub,_root_.map_add,_root_.map_mul,_root_.map_pow,
    map_ofNat,x,ch,zero_mul,add_zero] at red
  have v : (ρ W).coeff (2*h-2) = 0 := by
    rw [red,coeff_sub,coeff_X_pow_mul',if_pos (by omega),
      show 2*h-2-h=h-2 by omega,d,show 2*h-2 = (2*h-3)+1 by omega,coeff_X_mul,
      square_coeff_odd _ _ (by omega),sub_zero]
  change (W.map (Int.castRingHom (ZMod 2))).coeff (2*h-2) = 0 at v
  rw [coeff_map,c] at v
  exact (by decide : (Int.castRingHom (ZMod 2)) 25 ≠ 0) v

private lemma vanishing_square_Q_two (h : ℕ) (hh : 8 ≤ h) (he : Even h)
    (ρ : ℤ[X] →+* (ZMod 2)[X]) (x : ρ X = X)
    (ker : ∀ F, ρ F = 0 ↔ (2:ℤ[X]) ∣ F)
    (surj : Function.Surjective ρ)
    (P D M Y : ℤ[X])
    (eq : X*(X+2)*P^2 + X^h*(X*M-D) + 4*Y = 2*(1+P)*D) :
    X^h ∣ ρ D := by
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have four : (4 : (ZMod 2)[X]) = 0 := by
    rw [show (4 : (ZMod 2)[X]) = 2*2 by norm_num,ch,zero_mul]
  have e := congrArg ρ eq
  simp only [_root_.map_add,_root_.map_sub,_root_.map_mul,_root_.map_pow,map_ofNat,x,ch,four,
    zero_mul,add_zero] at e
  -- Degree two forces P to have zero constant coefficient modulo 2.
  have xp : X ∣ ρ P := by
    have ep := congrArg (fun f : (ZMod 2)[X] => f.coeff (2*0+1+1)) e
    simp only [coeff_add, mul_assoc X X, coeff_X_mul, coeff_X_pow_mul',
      if_neg (by omega : ¬ h ≤ 2*0+1+1), add_zero, coeff_zero] at ep
    rw [← pow_one X, X_pow_dvd_iff]
    intro i hi
    rw [show i = 0 by omega, ← square_coeff_even _ 0]
    exact ep
  have cp : IsCoprime X (1+ρ P) :=
    prime_X.irreducible.coprime_iff_not_dvd.mpr fun bad =>
      prime_X.not_isUnit (isUnit_of_dvd_one ((dvd_add_left xp).mp bad))
  -- The constant coefficient then forces D to vanish at zero as well.
  have xd : X ∣ ρ D := by
    have dz : X^1 ∣ (1+P)*D - 2*Y := by
      apply cancel_two_X
      rw [pow_one]
      have idn : 2*((1+P)*D - 2*Y) = X*(X+2)*P^2 + X^h*(X*M-D) := by
        linear_combination -eq
      rw [idn]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
        (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
    obtain ⟨Z,ez⟩ := dz
    have z := congrArg ρ ez
    simp only [_root_.map_sub,_root_.map_add,_root_.map_mul,
      map_ofNat,_root_.map_one,x,ch,zero_mul,sub_zero,pow_one] at z
    exact cp.dvd_of_dvd_mul_left ⟨_,z⟩
  have low : X^h ∣ X*(ρ P)^2 := by
    obtain ⟨Z,ez⟩ := xd
    refine ⟨Z-ρ M, ?_⟩
    apply mul_left_cancel₀ X_ne_zero
    rw [ez] at e
    linear_combination e
  have half := take_half (h/2) h (by omega) _ low
  obtain ⟨U',eU'⟩ := half
  obtain ⟨U,rfl⟩ := surj U'
  have lift : (2:ℤ[X]) ∣ P - X^(h/2)*U := by
    rw [← ker,map_sub,_root_.map_mul,_root_.map_pow,x,eU',sub_self]
  obtain ⟨V,eV⟩ := lift
  have pe : P = X^(h/2)*U + 2*V := by linear_combination eV
  have even : h = 2*(h/2) := by rw [even_iff_two_dvd] at he; omega
  have sq : P^2 = X^h * U^2 + 4 * (X^(h/2)*U*V+V^2) := by
    rw [pe,show (X:ℤ[X])^h = (X^(h/2))^2 by rw [←pow_mul];congr 1;omega]
    ring
  rw [sq] at eq
  have dd : X^h ∣ (1+P)*D - 2*(Y+X*(X+2)*(X^(h/2)*U*V+V^2)) := by
    apply cancel_two_X
    exact ⟨X*(X+2)*U^2+(X*M-D), by linear_combination -eq⟩
  obtain ⟨Z,ez⟩ := dd
  have dv : X^h ∣ (1+ρ P)*ρ D := by
    have e := congrArg ρ ez
    simp only [_root_.map_sub,_root_.map_add,_root_.map_mul,_root_.map_pow,
      map_ofNat,_root_.map_one,x,ch,zero_mul,sub_zero] at e
    exact ⟨_,e⟩
  exact cp.pow_left.dvd_of_dvd_mul_left dv

theorem q_middle_two (h : ℕ) (hh : 8 ≤ h) (he : Even h)
    (A D W : ℤ[X]) (c : W.coeff (2*h-1) = 25)
    (low : ∀ i, i ≤ h → (4:ℤ) ∣ W.coeff i - (X*(X+2) : ℤ[X]).coeff i)
    (w : W = X^h * D - X*(X+2)*A^2 + 2*A*D) : False := by
  let ρ := Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
  have x : ρ X = X := Polynomial.map_X _
  have ker (p : ℤ[X]) : ρ p = 0 ↔ (2:ℤ[X]) ∣ p := by
    rw [← C_ofNat (R := ℤ) 2]
    exact mod2_zero_iff p
  have surj : Function.Surjective ρ :=
    Polynomial.map_surjective (Int.castRingHom (ZMod 2)) (ZMod.ringHom_surjective _)
  let a (i : ℕ) := (W.coeff i - (X*(X+2):ℤ[X]).coeff i) / 4
  let Y := ∑ i ∈ range (h+1), C (a i)*X^i
  have dy : X^(h+1) ∣ W-X*(X+2)-4*Y := by
    rw [X_pow_dvd_iff]
    intro i hi
    have coeff : Y.coeff i = a i := by
      simp only [Y,finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,mem_range,if_pos hi]
    rw [coeff_sub,coeff_sub,← C_ofNat (R := ℤ) 4,coeff_C_mul,coeff]
    exact sub_eq_zero.mpr (Int.mul_ediv_cancel' (low i (by omega))).symm
  obtain ⟨R,er⟩ := dy
  have e : X*(X+2)*(A-1)^2 + X^h*(X*(R-(X+2))-(D-X*(X+2))) + 4*Y =
      2*(1+(A-1))*(D-X*(X+2)) := by
    rw [pow_succ] at er
    linear_combination w - er
  have div := vanishing_square_Q_two h hh he ρ x ker surj _ _ _ _ e
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have d := X_pow_dvd_iff.mp div (h-1) (by omega)
  simp only [_root_.map_sub,_root_.map_add,_root_.map_mul,map_ofNat,x,ch,add_zero,coeff_sub,
    ← pow_two,coeff_X_pow,if_neg (by omega : h-1 ≠ 2),sub_zero] at d
  have red := congrArg ρ w
  simp only [_root_.map_sub,_root_.map_add,_root_.map_mul,_root_.map_pow,
    map_ofNat,x,ch,zero_mul,add_zero] at red
  have v : (ρ W).coeff (2*h-1) = 0 := by
    rw [red,coeff_sub,coeff_X_pow_mul',if_pos (by omega),show 2*h-1-h=h-1 by omega,d,
      mul_assoc X X,show 2*h-1 = (2*h-3)+1+1 by omega,coeff_X_mul,coeff_X_mul,
      square_coeff_odd _ _ (by omega),sub_zero]
  change (W.map (Int.castRingHom (ZMod 2))).coeff (2*h-1) = 0 at v
  rw [coeff_map,c] at v
  exact (by decide : (Int.castRingHom (ZMod 2)) 25 ≠ 0) v

-- If P reduces to L*H, a divisor of P of larger degree than L must share
-- an irreducible factor with H. Test such a factor at an adjoined root.
lemma qtiny_reduce (p h : ℕ) [Fact p.Prime] (f P : ℤ[X]) (hf : f.Monic)
    (le : f.natDegree ≤ h) (L H B : ℤ[X]) (hl : L.Monic)
    (dl : L.natDegree < f.natDegree) (decomp : P = L * H + (p : ℤ[X]) * B)
    (test : ∀ (K : Type) [CommRing K] [Nontrivial K] (φ : ℤ[X] →+* K),
      (p : K) = 0 → φ H = 0 → ∀ k : ℕ, 0 < k → k ≤ h →
      (∀ d : ℕ, k ∣ d → φ X ^ (p^d) = φ X) → False) : ¬ f ∣ P := by
  intro hd
  let ψ := mapRingHom (Int.castRingHom (ZMod p))
  have deg : (ψ f).natDegree = f.natDegree := hf.natDegree_map _
  have nz : ψ f ≠ 0 := (hf.map _).ne_zero
  have cop : IsCoprime (ψ f) (ψ H) := by
    refine isCoprime_of_irreducible_dvd (fun h => nz h.1) ?_
    intro i hi di dih
    let _ : Fact (Irreducible i) := ⟨hi⟩
    let φ := (AdjoinRoot.mk i).comp ψ
    have char : (p : AdjoinRoot i) = 0 := by
      simpa only [map_natCast, map_zero] using congrArg (AdjoinRoot.of i) (ZMod.natCast_self p)
    have zero : φ H = 0 := AdjoinRoot.mk_eq_zero.mpr dih
    refine test (AdjoinRoot i) φ char zero i.natDegree hi.natDegree_pos
      (((natDegree_le_of_dvd di nz).trans_eq deg).trans le) ?_
    intro d hk
    have dv := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hk
    rw [Nat.card_eq_fintype_card, ZMod.card] at dv
    have z := AdjoinRoot.mk_eq_zero.mpr dv
    rw [map_sub, _root_.map_pow, sub_eq_zero] at z
    simpa only [φ, ψ, RingHom.comp_apply, coe_mapRingHom, map_X] using z
  have char : (p : (ZMod p)[X]) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg (C : ZMod p →+* _) (ZMod.natCast_self p)
  have dv := _root_.map_dvd ψ hd
  rw [decomp, map_add, map_mul, map_mul, map_natCast, char, zero_mul, add_zero] at dv
  have bound := natDegree_le_of_dvd (cop.dvd_of_dvd_mul_right dv) (hl.map _).ne_zero
  exact dl.not_ge (deg.symm.trans_le (bound.trans_eq (hl.natDegree_map _)))

lemma qtiny_char_5 {K : Type} [CommRing K] [Nontrivial K] (x : K) (hp : (5 : K) = 0)
    (hF : x^5 + 2*x^4 + 2*x^3 - 1 = 0)
    (hx : x^25 = x) : False := by
  apply one_ne_zero (α := K)
  linear_combination (2*x^24 + x^23 - 2*x^22 + x^21 - x^20 + 2*x^19 - x^18 + x^17 + x^16 - x^13 - 2*x^12 + 2*x^11 + x^9 + 2*x^8 + 2*x^7 - x^6 - 2*x^5 + 2*x^4 + 2*x^3 - x^2 + 2*x - 1) * hF +
      (-2*x^4 + x^2 + x - 2) * hx +
      (-x^28 - x^27 + x^25 - x^22 - x^20 + x^17 + x^16 - x^14 - x^13 - 2*x^12 - x^11 + x^9 - x^7 - x^6 - x^5 + x^3) * hp

lemma qtiny_char_3 {K : Type} [CommRing K] [Nontrivial K] (x : K) (hp : (3 : K) = 0)
    (hF : x^9 - x^8 + x^6 - x^5 + 1 = 0)
    (hx : x^9 = x) : False := by
  apply one_ne_zero (α := K)
  linear_combination (-x^7 + x^6 + x^5 - x^4 + x^3 - x + 1) * hF +
      (x^7 + x^6 - x^3 + x^2 - 1) * hx +
      (-x^15 + x^13 - x^12 + x^10 - x^9 + x^8 + x^7 - x^6) * hp

-- Repeated squaring keeps the certificates for the two Frobenius
-- powers below degree 14 after every reduction.
lemma qtiny_char_7 {K : Type} [CommRing K] [Nontrivial K] (x : K) (hp : (7 : K) = 0)
    (hF : x^7 + 2*x^6 - x^5 - 3*x^4 - x^3 - 3*x^2 - x + 1 = 0)
    (hx : x^343 = x ∨ x^2401 = x) : False := by
  have h10 : x^10 = -3*x^6 + x^4 + 3*x^3 + x^2 + 2 := by
    linear_combination (x^3 - 2*x^2 - 2*x - 2) * hF +
      (x^8 + x^7 - x^5 - 2*x^4 - 2*x^3 - x^2) * hp
  have h21 : x^21 = 3*x^6 - 2*x^5 + 2*x^4 + x^3 + 3*x^2 - 2 := by
    rw [show 21 = 10*2 + 1 by decide, pow_succ, pow_mul, h10]
    linear_combination (2*x^6 + 3*x^5 - 3*x^4 - 3*x^3 + 2*x^2 - x + 2) * hF +
      (x^13 - x^12 - x^11 + x^9 - x^6 - x^5 + 3*x^4 + x^3 + x) * hp
  have h42 : x^42 = -2*x^6 - x^5 + 3*x^4 + 2*x^3 + x^2 + 3*x := by
    rw [show 42 = 21*2 by decide, pow_mul, h21]
    linear_combination (2*x^5 - 2*x^4 + x^3 + x - 3) * hF +
      (x^12 - 2*x^11 + 3*x^10 + 2*x^8 + x^6 + 2*x^5 - x^4 - x^3 - 3*x^2 - x + 1) * hp
  have h85 : x^85 = -x^6 + 3*x^5 + x^4 - 2*x^3 - x^2 - 2*x := by
    rw [show 85 = 42*2 + 1 by decide, pow_succ, pow_mul, h42]
    linear_combination (-3*x^6 + 3*x^5 + x^4 - x^3 + 3*x^2 + 2*x) * hF +
      (x^13 + x^12 - 3*x^11 - 3*x^10 + x^9 - 2*x^8 + x^7 + 6*x^6 + 2*x^5 + 2*x^4 + 3*x^3) * hp
  have h171 : x^171 = -x^6 + 2*x^5 + 2*x^4 - 3*x^3 - 2*x^2 - 3*x + 1 := by
    rw [show 171 = 85*2 + 1 by decide, pow_succ, pow_mul, h85]
    linear_combination (x^6 - x^5 + 3*x^4 - x^3 + x^2 + 2*x - 1) * hF +
      (-x^12 + x^11 + x^10 - x^9 - 2*x^7 + 2*x^6 + 2*x^5 + 2*x^3) * hp
  have h343 : x^343 = 3*x^6 + x^5 - 3*x^4 + 2*x^2 + 2*x + 1 := by
    rw [show 343 = 171*2 + 1 by decide, pow_succ, pow_mul, h171]
    linear_combination (x^6 + x^5 - x^4 - x^3 + x^2 - 2*x - 1) * hF +
      (-x^12 + 3*x^10 - 2*x^8 - x^7 + 2*x^5 + x^4 - 2*x^2) * hp
  have h686 : x^686 = 2*x^6 + x^5 - x^4 - 3*x^3 + 3*x^2 - 3*x + 1 := by
    rw [show 686 = 343*2 by decide, pow_mul, h343]
    linear_combination (2*x^5 + 2*x^4 + 2*x^3 - 2*x^2) * hF +
      (x^12 - 3*x^10 + 5*x^8 + 4*x^7 - x^5 - x^4 + x^3 + x^2 + x) * hp
  have h1372 : x^1372 = -x^6 + 3*x^5 - x^4 + 3*x^3 + 2*x^2 - 2*x - 3 := by
    rw [show 1372 = 686*2 by decide, pow_mul, h686]
    linear_combination (-3*x^5 + 3*x^4 + 2*x^3 - 3*x^2 - 3) * hF +
      (x^12 + x^11 - 2*x^10 - 3*x^9 + 3*x^8 + x^6 - x^5 + x^4 - 5*x^3 + x^2 - x + 1) * hp
  have h2058 : x^2058 = -2*x^6 - 3*x^5 - 2*x^4 + x^3 - 3*x^2 - x - 1 := by
    rw [show 2058 = 1372+686 by decide, pow_add, h1372, h686]
    linear_combination (-2*x^5 + 2*x^4 + 3*x^3 + 2*x^2 - x - 2) * hF +
      (x^11 - x^10 - x^9 + 3*x^7 - 2*x^6 + 3*x^5 + x^4 - x^3 - x^2 + x) * hp
  have h2401 : x^2401 = x^6 + x^5 - x^4 - x^3 + 3*x^2 + 2*x + 2 := by
    rw [show 2401 = 2058+343 by decide, pow_add, h2058, h343]
    linear_combination (x^5 + x^4 + 3*x^3 + x^2 - x - 3) * hF +
      (-x^12 - 2*x^11 - x^10 + x^9 + x^6 - x^4 - 2*x^3 - 3*x^2 - x) * hp
  apply one_ne_zero (α := K)
  rcases hx with hx | hx
  · linear_combination (-3*x^5 + x^4 - 2*x^3 + x + 2) * hF +
      (x^6 - x^5 - 2*x^4 + 3*x^3 + 2*x - 1) * (hx - h343) +
      (x^11 + x^10 - 2*x^9 - 2*x^8 - 2*x^7 + x^5 + x^2) * hp
  · linear_combination (-3*x^5 - 2*x^4 - x^3 - 3*x^2 - 3) * hF +
      (3*x^6 - 2*x^5 + 2*x^3 - 3*x^2 + x + 2) * (hx - h2401) +
      (x^11 + x^10 - x^9 - 2*x^8 - x^7 - 3*x^6 - 2*x^5 - x^4 - x^3 - x^2 - x) * hp

theorem no_small_Q (h : ℕ) (hs : h = 2 ∨ h = 4) (f : ℤ[X]) (hf : f.Monic)
    (df : 2 ≤ f.natDegree) (le : f.natDegree ≤ h) :
    ¬ f ∣ ∑ i ∈ range (2*h+1+1), C (((2*h+1-i).centralBinom^2 / (2*h+1-i+1) : ℕ) : ℤ) * X^i := by
  rcases hs with rfl | rfl
  · let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    apply qtiny_reduce 5 2 f _ hf le 1 (X^5 + 2*X^4 + 2*X^3 - 1)
      (2*X^3 + 20*X^2 + 196*X + 2117)
    · exact monic_one
    · rw [natDegree_one]; omega
    · norm_num [Finset.sum_range_succ, Nat.centralBinom, Nat.choose, C_ofNat]
      ring
    · intro K _ _ φ hp hz k hk hd hx
      apply qtiny_char_5 (φ X) (by simpa using hp)
      · simpa only [map_add, map_sub, map_mul, _root_.map_pow, _root_.map_ofNat, map_one] using hz
      · exact hx 2 (by interval_cases k <;> decide)
  · by_cases low : f.natDegree ≤ 2
    · apply qtiny_reduce 3 2 f _ hf low 1 (X^9 - X^8 + X^6 - X^5 + 1)
        (X^8 + 4*X^7 + 33*X^6 + 327*X^5 + 3528*X^4 + 40656*X^3 + 490776*X^2 + 6134700*X + 78796813)
      · exact monic_one
      · rw [natDegree_one]; omega
      · norm_num [Finset.sum_range_succ, Nat.centralBinom, Nat.choose, C_ofNat]
        ring
      · intro K _ _ φ hp hz k hk hd hx
        apply qtiny_char_3 (φ X) (by simpa using hp)
        · simpa only [map_add, map_sub, map_mul, _root_.map_pow, _root_.map_ofNat, map_one] using hz
        · exact hx 2 (by interval_cases k <;> decide)
    · let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
      apply qtiny_reduce 7 4 f _ hf le (X^2-C 1) (X^7 + 2*X^6 - X^5 - 3*X^4 - X^3 - 3*X^2 - X + 1)
        (2*X^7 + 15*X^6 + 140*X^5 + 1512*X^4 + 17424*X^3 + 210332*X^2 + 2629157*X + 33770063)
      · exact monic_X_pow_sub_C 1 (by decide)
      · rw [natDegree_X_pow_sub_C]; omega
      · norm_num [Finset.sum_range_succ, Nat.centralBinom, Nat.choose, C_ofNat]
        ring
      · intro K _ _ φ hp hz k hk hd hx
        apply qtiny_char_7 (φ X) (by simpa using hp)
        · simpa only [map_add, map_sub, map_mul, _root_.map_pow, _root_.map_ofNat, map_one] using hz
        · by_cases eq : k = 3
          · exact Or.inl (hx 3 (by rw [eq]))
          · exact Or.inr (hx 4 (by interval_cases k <;> first | decide | contradiction))

theorem q_one_integral (r h : ℕ) (eh : h = 2^r)
    (f : ℤ[X]) (hf : f.Monic) (df : 2 ≤ f.natDegree) (le : f.natDegree ≤ h) :
    ¬ f ∣ ∑ i ∈ range (2*h+1+1),
      C (((2*h+1-i).centralBinom^2 / (2*h+1-i+1) : ℕ) : ℤ) * X^i := by
  by_cases hr : 3 ≤ r
  · have hh : 8 ≤ h := eh.symm ▸ (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
    have he : Even h := by rw [eh]; exact even_iff_two_dvd.mpr (dvd_pow_self _ (by omega))
    intro div
    obtain ⟨A,D,W,_,_,_,w,c⟩ :=
      q_decompose (2*h+1) f.natDegree (by omega) (by omega) f hf rfl div
    rw [Nat.add_sub_cancel] at c w
    obtain ⟨lo,top⟩ := catalan_tail r h hr eh W c
    rcases le.eq_or_lt with same|small
    · rw [same,Nat.sub_self,pow_zero,one_mul] at w
      exact q_middle h hh he A D W top lo w
    · have odd := lo 1 (by omega)
      have ev := q_gap _ _ 1 (by omega : 1 < f.natDegree)
        (by omega : 1 < 2*h-2*f.natDegree+1) A D W w
      rw [coeff_add,coeff_X,if_pos rfl,← C_ofNat (R:=ℤ) 2, coeff_C,if_neg (by decide)] at odd
      omega
  · have small : h = 2 ∨ h = 4 := by
      interval_cases r <;> norm_num at eh <;> omega
    exact no_small_Q h small f hf df le

theorem q_two_integral (r h : ℕ) (hr : 3 ≤ r) (eh : h = 2^r)
    (f : ℤ[X]) (hf : f.Monic) (df : 3 ≤ f.natDegree) (le : f.natDegree ≤ h) :
    ¬ f ∣ ∑ i ∈ range (2*h+2+1),
      C (((2*h+2-i).centralBinom^2 / (2*h+2-i+1) : ℕ) : ℤ) * X^i := by
  have hh : 8 ≤ h := eh.symm ▸ (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
  have he : Even h := by rw [eh]; exact even_iff_two_dvd.mpr (dvd_pow_self _ (by omega))
  intro div
  obtain ⟨A,D,W,_,_,_,w,c⟩ :=
    q_decompose (2*h+2) f.natDegree (by omega) (by omega) f hf rfl div
  rw [show 2*h+2-1=2*h+1 by omega] at c w
  obtain ⟨lo,top⟩ := catalan_tail_two r h hr eh W c
  rcases le.eq_or_lt with same|small
  · rw [same,show 2*h+1-2*h=1 by omega,pow_one] at w
    exact q_middle_two h hh he A D W top lo w
  · have odd := lo 2 (by omega)
    have ev := q_gap _ _ 2 (by omega : 2 < f.natDegree)
      (by omega : 2 < 2*h+1-2*f.natDegree+1) A D W w
    rw [coeff_X_mul,coeff_add,coeff_X,if_pos rfl,
      ← C_ofNat (R:=ℤ) 2,coeff_C,if_neg (by decide)] at odd
    omega

/-- A finite initial segment. A single prime must exclude the entire degree. -/
def H1 : Prop :=
  ∀ n d : ℕ, n < 1024 → 4 ≤ d → d ≤ n/2 →
    ∃ p : ℕ, p.Prime ∧ p ≤ 10000 ∧
      ∀ F : (ZMod p)[X], F.Monic → F.natDegree = d →
      ¬ F ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ZMod p) * X^i

/-- Small degrees below the binary gap. -/
def H2 : Prop :=
  ∀ n d r s : ℕ, 1024 ≤ n → n = 2^(r+1)+s → 4 ≤ s → s < 2^(r+1) →
    4 ≤ d → d ≤ n/2 → (Even n → Even d) → d < 2^r → d ≤ s →
    ∀ f : ℤ[X], f.Monic → f.natDegree = d →
    (∀ i : ℕ, i+s+1 < 2*d → 4 ∣ f.coeff i) →
    n < 10*d^2*16^d →
    (∀ i < d, 2 ∣ f.coeff i ∧
      (f.coeff i).natAbs < d.choose i * 16^(d-i)) →
    0 < f.coeff 0 → (f.coeff 0).natAbs + 2 ≤ 16^d →
    (16^d)^n ≤ (4096*(n+1)^2)^d * (f.coeff 0).natAbs^n →
    f.coeff 0 ∣ ((n.centralBinom^2 / (n+1) : ℕ) : ℤ) →
    f.eval 16 ∣ (2*(n:ℤ)+1)^2 * ((n.centralBinom^2 / (n+1) : ℕ) : ℤ) →
    ∃ p : ℕ, p.Prime ∧ ¬ f.map (Int.castRingHom (ZMod p)) ∣
      (∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i).map
        (Int.castRingHom (ZMod p))

/-- Degrees at least half the largest power of two in n. -/
def H3 : Prop :=
  ∀ n d r s : ℕ, 1024 ≤ n → n = 2^(r+1)+s → 4 ≤ s → s < 2^(r+1) →
    4 ≤ d → d ≤ n/2 → (Even n → Even d) → 2^r ≤ d →
    ∀ f : ℤ[X], f.Monic → f.natDegree = d →
    (2*d < n → s < d →
      (∀ i < d-2^r, 4 ∣ f.coeff i) ∧ ¬ 4 ∣ f.coeff (d-2^r)) →
    n < 10*d^2*16^d →
    (∀ i < d, 2 ∣ f.coeff i ∧
      (f.coeff i).natAbs < d.choose i * 16^(d-i)) →
    0 < f.coeff 0 → (f.coeff 0).natAbs + 2 ≤ 16^d →
    (16^d)^n ≤ (4096*(n+1)^2)^d * (f.coeff 0).natAbs^n →
    f.coeff 0 ∣ ((n.centralBinom^2 / (n+1) : ℕ) : ℤ) →
    f.eval 16 ∣ (2*(n:ℤ)+1)^2 * ((n.centralBinom^2 / (n+1) : ℕ) : ℤ) →
    ∃ p : ℕ, p.Prime ∧ ¬ f.map (Int.castRingHom (ZMod p)) ∣
      (∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i).map
        (Int.castRingHom (ZMod p))


theorem main : H1 → H2 → H3 → OMA.R_OeisA115257_conjecture_R1_H2_R3.H3 := by
  intro initial small band n _ np f hf hd size bound box pos c prod dc de
  let F := ∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i
  suffices ∃ p : ℕ, p.Prime ∧ ¬ f.map (Int.castRingHom (ZMod p)) ∣
      F.map (Int.castRingHom (ZMod p)) by
    obtain ⟨p,hp,no⟩ := this
    exact ⟨p,hp.two_le,no⟩
  rcases lt_or_ge n 1024 with lo|hn
  · obtain ⟨p,prime,_,no⟩ := initial n f.natDegree lo hd size
    let _ : Fact p.Prime := ⟨prime⟩
    refine ⟨p,prime,?_⟩
    let a (j : ℕ) := j.centralBinom^2 / (j+1)
    have em : F.map (Int.castRingHom (ZMod p)) =
        ∑ i ∈ range (n+1), C (a (n-i) : ZMod p) * X^i := by
      change (∑ i ∈ range (n+1), C (a (n-i) : ℤ) * X^i).map (Int.castRingHom (ZMod p)) = _
      simp [Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow]
    rw [em]
    exact no _ (hf.map (Int.castRingHom (ZMod p))) (hf.natDegree_map _)
  by_cases div : f ∣ F
  case neg => exact missing_prime f F hf div
  have parity : Even n → Even f.natDegree := by
    rintro ⟨m,e⟩
    have e' : n=2*m := by omega
    dsimp only [F] at div
    rw [e'] at div
    exact even_reciprocal_Q m f hf pos div
  have ten : 10 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  let r := Nat.log 2 n - 1
  have hr : 9 ≤ r := by dsimp [r];omega
  have e : Nat.log 2 n = r+1 := by dsimp [r];omega
  have h := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have h' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [e] at h h'
  rw [pow_succ 2 (r+1)] at h'
  let s := n-2^(r+1)
  have ns : n = 2^(r+1)+s := (Nat.add_sub_of_le h).symm
  have sh : s < 2^(r+1) := by omega
  have ns' : n = 2*2^r+s := by rw [←pow_succ'];exact ns
  have low : 4 ≤ s := by
    by_contra! less
    dsimp only [F] at div
    rw [ns'] at div
    interval_cases s
    · exact np ⟨r+1,by omega⟩
    · exact q_one_integral r _ rfl f hf (by omega) (by omega) div
    · have ev := parity ⟨2^r+1,by omega⟩
      have evh := dvd_pow_self 2 (by omega : r ≠ 0)
      rw [even_iff_two_dvd] at ev
      exact q_two_integral r _ (by omega) rfl f hf (by omega) (by omega) div
    · exact q_three_integral r _ (by omega) rfl f hf hd (by omega) div
  rcases lt_or_ge f.natDegree (2^r) with lt|ge
  · have g := q_binary n _ (by omega) (by omega) f hf rfl div (r+1) h
    rw [pow_succ'] at g
    have ds : f.natDegree ≤ s := by omega
    have ex := (q_extra_degree r s n _ (by omega) sh ns f hf rfl (by omega) (by omega) div).1 lt ds
    exact small n _ r s hn ns low sh hd size parity lt ds f hf rfl ex bound box pos c prod dc de
  · have ex := fun (strict : 2*f.natDegree < n) =>
      (q_extra_degree r s n _ (by omega) sh ns f hf rfl (by omega) strict div).2 ge
    exact band n _ r s hn ns low sh hd size parity ge f hf rfl ex bound box pos c prod dc de

end OMA.R_OeisA115257_conjecture_R1_H2_R3_H3_R1
