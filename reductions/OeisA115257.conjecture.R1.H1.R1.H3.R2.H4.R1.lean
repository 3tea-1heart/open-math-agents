import OMAReductions.R_OeisA115257_conjecture_R1_H1_R1_H3_R2
import Mathlib

-- Reduction OeisA115257.conjecture.R1.H1.R1.H3.R2.H4.R1 of step OeisA115257.conjecture.R1.H1.R1.H3.R2.H4
-- Credit: @dchaplinsky

namespace OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R2_H4_R1

open Polynomial OeisA115257 Finset OMA.R_OeisA115257_conjecture_R1
open scoped Classical

-- Source: https://oeis.org/A115257 (Zhi-Wei Sun)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/17075
-- Credit: @LDJAI for A115257Lift, BinomialPowerTwo and A115257Valuation.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/113305
-- Credit: @Alewawa for the binary degree gap.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386068
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386555
-- Credit: @dchaplinsky for the lift, dyadic polynomials and binary coefficient pattern.
-- For n=2h+3 a large odd factor in the specified band has degree h+1.
-- Its first lift has two possible shapes. A translation in the second lift
-- makes both give incompatible parities at m+1, where h=8m.
open BinomialPowerTwo A115257Lift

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

open BinomialPowerTwo

theorem general_shape (h t : ℕ) (ph : 0 < h) (f g W : ℤ[X]) (hf : f.Monic) (hg : g.Monic)
    (df : f.natDegree = h) (dg : g.natDegree = h+t)
    (eq : f*g = X^(2*h+t) + 4*W) :
    ∃ A C' : ℤ[X], f = X^h + 2*A ∧ A.natDegree < h ∧ C'.natDegree < h+t ∧
      W = X^h*C' - X^t*A^2 + 2*A*C' := by
  have two : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have four : (4 : (ZMod 2)[X]) = 0 := by
    rw [show (4 : (ZMod 2)[X]) = 2*2 by norm_num, two, zero_mul]
  have red : (f*g).map (Int.castRingHom (ZMod 2)) = X^(2*h+t) := by
    rw [eq]
    simp [four]
  obtain ⟨rf, rg⟩ := red_eq_X_pow_of_mul hf hg red
  obtain ⟨A, hA⟩ := eq_pow_add_two rf
  obtain ⟨B, hB⟩ := eq_pow_add_two rg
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
  have db := small g B hg (by omega) hB
  rw [df] at hA da
  rw [dg] at hB db
  -- After cancelling one factor of 2 the cross term is even.
  have cross : X^h * (B + X^t*A) = 2 * (W - A*B) := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0)
    rw [hA, hB, map_ofNat, two_mul h, pow_add X h t, pow_add X (h+h) t, pow_add X h h] at eq
    linear_combination eq
  have even : (B + X^t*A).map (Int.castRingHom (ZMod 2)) = 0 := by
    have hh := congrArg (fun p : ℤ[X] => p.map (Int.castRingHom (ZMod 2))) cross
    have hz : (X : (ZMod 2)[X])^h * (B + X^t*A).map (Int.castRingHom (ZMod 2)) = 0 := by
      simpa [two] using hh
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ X_ne_zero)
  obtain ⟨C', hc⟩ := (mod2_zero_iff _).1 even
  have dc : C'.natDegree < h+t := by
    by_cases hz : C' = 0
    · rw [hz,natDegree_zero]; omega
    have hdeg := natDegree_add_le B (X^t*A)
    rw [hc, natDegree_mul (by norm_num : C (2 : ℤ) ≠ 0) hz, natDegree_C] at hdeg
    have hm : (X^t*A).natDegree ≤ ((X : ℤ[X])^t).natDegree + A.natDegree := natDegree_mul_le
    rw [natDegree_X_pow] at hm
    omega
  refine ⟨A, C', by simpa only [C_ofNat] using hA, da, dc, ?_⟩
  rw [map_ofNat] at hc
  rw [hc] at cross
  apply mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0)
  linear_combination 2 * A * hc - cross

private theorem dyadic_two_aux (r h : ℕ) (hr : 4 ≤ r) (eh : h = 2^r) :
    ∃ G H B : ℤ[X],
      (∀ i : ℕ, G.coeff i =
        if (∃ t : ℕ, 2 ≤ t ∧ t < r ∧ i + 2^t = h) then 1 else 0) ∧
      H^2 = X^h * (G + 2 * B) ∧ X^(h/2) ∣ G ∧ X^(3*h/4) ∣ H ∧
      X^(h/2) ∣ B ∧ H.natDegree < h ∧
      (∃ T : ℤ[X], H = X^(3*h/4)+X^(7*h/8)*T) ∧
      B.coeff (3*h/4-2) = 1 ∧ B.natDegree ≤ h-2 ∧ H.coeff (h-2) = 1 := by
  induction r, hr using Nat.le_induction generalizing h with
  | base =>
    change h = 16 at eh
    subst h
    refine ⟨X^12 + X^8, X^14 + X^12, X^10, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  | succ a ha ih =>
    let m : ℕ := 2^a
    obtain ⟨J,H,B,cJ,hsq,_,dH,dB,hH,_,_,hB,cH⟩ := ih m rfl
    have hm : 16 ≤ m := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    have dm : 16 ∣ m := pow_dvd_pow 2 ha
    have h2 : h = 2*m := eh.trans (pow_succ' 2 a)
    rw [h2]
    refine ⟨X^m*J + X^m, X^m*H + X^(m+m/2), X^m*B + X^(m/2)*H,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

theorem dyadic_two (r h : ℕ) (hr : 4 ≤ r) (eh : h = 2^r) :
    ∃ G H B : ℤ[X],
      (∀ i : ℕ, G.coeff i =
        if (∃ t : ℕ, 2 ≤ t ∧ t < r ∧ i + 2^t = h) then 1 else 0) ∧
      H^2 = X^h * (G + 2 * B) ∧ X^(h/2) ∣ G ∧ X^(3*h/4) ∣ H ∧
      X^(h/2) ∣ B ∧ H.natDegree < h ∧
      (∃ T : ℤ[X], H = X^(3*h/4)+X^(7*h/8)*T) ∧
      B.coeff (3*h/4-2) = 1 ∧ B.natDegree ≤ h-2 := by
  obtain ⟨G,H,B,cG,eq,dG,dH,dB,hH,top,cB,hB,_⟩ := dyadic_two_aux r h hr eh
  exact ⟨G,H,B,cG,eq,dG,dH,dB,hH,top,cB,hB⟩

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

private lemma pattern_residue (n : ℕ) (z : ℤ) (hn : 0 < n)
    (w : 4*z = (n.centralBinom:ℤ)^2) :
    z % 8 = if (Nat.digits 2 n).sum = 1 then 1 else
        if (Nat.digits 2 n).sum = 2 then 4 else 0 := by
  have dv (e : ℕ) : 2^e ∣ n.centralBinom ↔ e ≤ (Nat.digits 2 n).sum := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _),
      A115257Valuation.central_val]
  have h₁ := dv 1
  have h₂ := dv 2
  have h₃ := dv 3
  norm_num at h₁ h₂ h₃
  have hn' := A115257Valuation.digit_sum_pos hn
  let b := (n.centralBinom:ℤ)/8
  split_ifs with h h'
  · have hb : (n.centralBinom:ℤ) = 8*b + 2 ∨ (n.centralBinom:ℤ) = 8*b + 6 := by
      dsimp [b]; omega
    rcases hb with ha | ha <;> rw [ha] at w
    · have : z = 8*(2*b^2 + b) + 1 := by linarith
      omega
    · have : z = 8*(2*b^2 + 3*b + 1) + 1 := by linarith
      omega
  · have hb : (n.centralBinom:ℤ) = 8*b + 4 := by dsimp [b]; omega
    rw [hb] at w
    have : z = 8*(2*b^2 + 2*b) + 4 := by linarith
    omega
  · have hb : (n.centralBinom:ℤ) = 8*b := by dsimp [b]; omega
    rw [hb] at w
    have : z = 16*b^2 := by linarith
    omega

private lemma pattern_shifted (r k : ℕ) (z : ℤ) (hk : k < 2^r) (hp : 0 < k)
    (w : 4*z = ((2^r+k).centralBinom:ℤ)^2) :
    z % 8 = if (∃ t : ℕ, k = 2^t) then 4 else 0 := by
  have h := pattern_residue (2^r+k) z (by omega) w
  rw [pattern_shift r k hk] at h
  have hd := A115257Valuation.digit_sum_pos hp
  rw [← A115257Valuation.digit_sum_eq_one_iff]
  split_ifs at h ⊢ <;> omega

private lemma pattern_high (m i : ℕ) (z : ℤ)
    (w : 4*z = if i < m then ((m-i).centralBinom:ℤ)^2 else 0) :
    z % 4 = if (∃ t : ℕ, m-i = 2^t) then 1 else 0 := by
  by_cases hi : i < m
  · rw [if_pos hi] at w
    have h := pattern_residue (m-i) z (by omega) w
    simp only [A115257Valuation.digit_sum_eq_one_iff] at h
    split_ifs at h ⊢ <;> omega
  · rw [if_neg hi] at w
    have hn : ¬ ∃ t : ℕ, m-i = 2^t := by
      rintro ⟨t, ht⟩
      have : 0 < 2^t := by positivity
      omega
    rw [if_neg hn]
    omega

private lemma pattern_support (r h : ℕ) (hh : 2 ≤ h) (eh : h = 2^r) (J : ℤ[X])
    (j : ∀ i : ℕ, J.coeff i =
      if (∃ t : ℕ, 1 ≤ t ∧ t < r ∧ i + 2^t = h) then 1 else 0) :
    J.coeff 0 = 0 ∧ ∀ k : ℕ,
      (if k+1 = h then (1:ℤ) else 0) + ((if k = 0 then 1 else 0) + J.coeff k) =
        if (∃ t : ℕ, h-k = 2^t) then 1 else 0 := by
  have not_end (k : ℕ) (hk : k = 0 ∨ k+1 = h) : J.coeff k = 0 := by
    rw [j, if_neg]
    rintro ⟨t, ht, htr, ht'⟩
    have ht₁ := Nat.pow_le_pow_right (by decide : 0 < 2) ht
    have ht₂ := Nat.pow_lt_pow_right (by decide : 1 < 2) htr
    norm_num at ht₁
    omega
  refine ⟨not_end 0 (Or.inl rfl), ?_⟩
  intro k
  by_cases h0 : k = 0
  · rw [not_end k (Or.inl h0), if_neg (show k+1 ≠ h by omega), if_pos h0,
      if_pos (show ∃ t : ℕ, h-k = 2^t from ⟨r, by omega⟩)]
    norm_num
  by_cases h1 : k+1 = h
  · rw [not_end k (Or.inr h1), if_pos h1, if_neg h0,
      if_pos (show ∃ t : ℕ, h-k = 2^t from ⟨0, by simp; omega⟩)]
    norm_num
  have equiv : (∃ t : ℕ, 1 ≤ t ∧ t < r ∧ k+2^t = h) ↔ (∃ t : ℕ, h-k = 2^t) := by
    constructor
    · rintro ⟨t, -, -, ht⟩
      exact ⟨t, by rw [← ht, Nat.add_sub_cancel_left]⟩
    · rintro ⟨t, ht⟩
      have hp : 0 < 2^t := by positivity
      refine ⟨t, ?_, ?_, by omega⟩
      · by_contra! h
        have : t = 0 := by omega
        simp [this] at ht
        omega
      · by_contra! h
        have := Nat.pow_le_pow_right (by decide : 0 < 2) h
        omega
  rw [if_neg h1, if_neg h0, zero_add, zero_add, j, equiv]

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

theorem square_pattern (r h : ℕ) (hr : 3 ≤ r) (eh : h = 2^r) (J : ℤ[X])
    (j : ∀ i : ℕ, J.coeff i =
      if (∃ t : ℕ, 1 ≤ t ∧ t < r ∧ i + 2^t = h) then 1 else 0)
    (W : ℤ[X]) (w : ∀ i : ℕ, 4 * W.coeff i =
      if i < 2*h+1 then (((2*h+1-i).centralBinom:ℤ)^2) else 0) :
    ∃ K R : ℤ[X], W = X + X^(2*h) + X^(h+1) * (1+J) + 4*(1+X*J) + 8*K + 4*X^h*R := by
  have hh : 2 ≤ h := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    norm_num at this
    omega
  obtain ⟨j0, supJ⟩ := pattern_support r h hh eh J j
  apply pattern_lift
  intro i
  simp only [coeff_sub, coeff_add, coeff_X, coeff_X_pow, coeff_X_pow_mul', coeff_ofNat_mul,
    coeff_one]
  by_cases hi : h+1 ≤ i
  · rw [if_neg (show ¬i < h by omega), if_neg (show 1 ≠ i by omega), zero_add, if_pos hi]
    have hs := supJ (i-(h+1))
    have hw := pattern_high (2*h+1) i (W.coeff i) (w i)
    rw [show 2*h+1-i = h-(i-(h+1)) by omega, ← hs] at hw
    simp only [show i-(h+1)+1 = h ↔ i = 2*h by omega] at hw
    omega
  rw [if_neg hi, if_neg (show i ≠ 2*h by omega)]
  have hw := w i
  rw [if_pos (show i < 2*h+1 by omega)] at hw
  rcases i with _|k
  · rw [show 2*h+1-0 = 2^(r+1)+1 by rw [pow_succ]; omega] at hw
    have hz := pattern_shifted (r+1) 1 _ (by rw [pow_succ]; omega) (by decide) hw
    rw [if_pos (show ∃ t : ℕ, 1 = 2^t from ⟨0,rfl⟩)] at hz
    rw [coeff_X_mul_zero]
    norm_num [show 0 < h by omega]
    omega
  rw [coeff_X_mul]
  by_cases hk : k = 0
  · subst k
    rw [show 2*h+1-1 = 2^(r+1) by rw [pow_succ]; omega] at hw
    have hz := pattern_residue (2^(r+1)) _ (by positivity) hw
    rw [(A115257Valuation.digit_sum_eq_one_iff (2^(r+1))).mpr ⟨r+1,rfl⟩, if_pos rfl] at hz
    rw [j0]
    norm_num [show 1 < h by omega] at hz ⊢
    omega
  rw [show 2*h+1-k.succ = 2^r+(h-k) by omega] at hw
  have hz := pattern_shifted r (h-k) _ (by omega) (by omega) hw
  have hs := supJ k
  rw [if_neg hk, zero_add] at hs
  rw [if_neg (show 1 ≠ k.succ from fun e => hk (Nat.succ.inj e.symm)), if_neg (Nat.succ_ne_zero k)]
  split_ifs at hs hz ⊢ <;> omega

private lemma pattern_two_weight (r h : ℕ) (hr : 4 ≤ r) (eh : h = 2^r)
    (i : ℕ) (hi : i = h/8+1 ∨ i = h+(h/8+1)) :
    3 ≤ (Nat.digits 2 (2*h+2-i)).sum := by
  have big : 16 ≤ h := eh.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have e1 : h = 2^(r-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r), ← eh]
  have e2 : h = 2^(r-2)*4 := by
    rw [show (4:ℕ) = 2^2 by decide, ← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ r), ← eh]
  have e8 : 8 ∣ h := by
    rw [eh]
    exact pow_dvd_pow 2 (by omega : 3 ≤ r)
  have w0 := A115257Valuation.digit_sum_pos (by omega : 0 < h/8+1)
  have w1 := pattern_shift (r-2) (h/8+1) (by omega)
  have w2 := pattern_shift (r-1) (2^(r-2)+(h/8+1)) (by omega)
  rcases hi with rfl | rfl
  · have w3 := pattern_shift r (2^(r-1)+(2^(r-2)+(h/8+1))) (by omega)
    rw [show 2*h+2-(h/8+1) = 2^r+(2^(r-1)+(2^(r-2)+(h/8+1))) by omega]
    omega
  · rw [show 2*h+2-(h+(h/8+1)) = 2^(r-1)+(2^(r-2)+(h/8+1)) by omega]
    omega

theorem pattern_two (r h : ℕ) (hr : 4 ≤ r) (eh : h = 2^r) (G : ℤ[X])
    (cg : ∀ i : ℕ, G.coeff i =
      if (∃ t : ℕ, 2 ≤ t ∧ t < r ∧ i + 2^t = h) then 1 else 0)
    (W : ℤ[X]) (w : ∀ i : ℕ, 4 * W.coeff i =
      if i < 2*h+2 then (((2*h+2-i).centralBinom:ℤ)^2) else 0) :
    ∃ Y K R : ℤ[X], W = X^2 + X^(2*h)*(1+X) + X^(h+2)*(1+G) + 4*Y ∧
      Y = 1+X+X^2*G+2*K+X^h*R ∧
      4 ∣ Y.coeff (h/8+1) ∧ 2 ∣ Y.coeff (h+(h/8+1)) := by
  have big : 16 ≤ h := eh.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hr
  let J := (X : ℤ[X])^(h-2) + G
  have cj (i : ℕ) : J.coeff i =
      if (∃ t : ℕ, 1 ≤ t ∧ t < r ∧ i + 2^t = h) then 1 else 0 := by
    unfold J
    rw [coeff_add, coeff_X_pow, cg]
    by_cases hi : i = h-2
    · have no : ¬ (∃ t : ℕ, 2 ≤ t ∧ t < r ∧ i + 2^t = h) := by
        rintro ⟨t,ht,_,he⟩
        have h4 : 4 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
        omega
      rw [if_pos hi, if_neg no, add_zero,
        if_pos (show ∃ t : ℕ, 1 ≤ t ∧ t < r ∧ i + 2^t = h from
          ⟨1, le_rfl, by omega, by rw [pow_one]; omega⟩)]
    · rw [if_neg hi, zero_add]
      apply if_congr _ rfl rfl
      constructor
      · rintro ⟨t,ht,ht',he⟩
        exact ⟨t, by omega, ht', he⟩
      · rintro ⟨t,ht,ht',he⟩
        refine ⟨t, ?_, ht', he⟩
        by_contra! hlt
        rw [show t = 1 by omega, pow_one] at he
        omega
  have wd (i : ℕ) : 4 * W.divX.coeff i =
      if i < 2*h+1 then (((2*h+1-i).centralBinom:ℤ)^2) else 0 := by
    rw [coeff_divX, w, show 2*h+2-(i+1) = 2*h+1-i by omega]
    simp only [show i+1 < 2*h+2 ↔ i < 2*h+1 by omega]
  obtain ⟨K,R,div⟩ := square_pattern r h (by omega) eh J cj W.divX wd
  have z0 := w 0
  rw [if_pos (by omega : 0 < 2*h+2), Nat.sub_zero,
    show 2*h+2 = 2^(r+1)+2 by rw [pow_succ]; omega] at z0
  have rem := pattern_shifted (r+1) 2 _ (by rw [pow_succ]; omega) (by decide) z0
  rw [if_pos (show ∃ t : ℕ, 2 = 2^t from ⟨1,rfl⟩)] at rem
  let t := W.coeff 0 / 8
  have ct : W.coeff 0 = 8*t+4 := by dsimp [t]; omega
  let Y := 1+X+X^2*G+2*(C t + X*K)+X^h*(1+X*R)
  have wy : W = X^2 + X^(2*h)*(1+X) + X^(h+2)*(1+G) + 4*Y := by
    have hx : (X : ℤ[X])^h = X^(h-2)*X^2 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ h)]
    rw [← X_mul_divX_add W, div, ct, map_add, map_mul, C_ofNat, C_ofNat]
    unfold J Y
    rw [pow_succ (X : ℤ[X]) h, pow_add (X : ℤ[X]) h 2, two_mul h,
      pow_add (X : ℤ[X]) h h, hx]
    ring
  refine ⟨Y, C t + X*K, 1+X*R, wy, rfl, ?_⟩
  have special (i : ℕ) (hi : i = h/8+1 ∨ i = h+(h/8+1)) : 4 ∣ Y.coeff i := by
    have dg : G.coeff (i-(h+2)) = 0 := by
      rw [cg, if_neg]
      rintro ⟨s,_,hs,hs'⟩
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ r-1 by omega)
      have e1 : h = 2^(r-1)*2 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r), ← eh]
      omega
    have low : (X^2 + X^(2*h)*(1+X) + X^(h+2)*(1+G)).coeff i = 0 := by
      rw [coeff_add, coeff_add, coeff_X_pow, coeff_X_pow_mul', coeff_X_pow_mul',
        if_neg (by omega : i ≠ 2), if_neg (by omega : ¬ 2*h ≤ i)]
      split_ifs with hc
      · rw [coeff_add, coeff_one, dg, if_neg (by omega : i-(h+2) ≠ 0)]
        norm_num
      · norm_num
    have h8 : 2^3 ∣ (2*h+2-i).centralBinom := by
      rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _),
        A115257Valuation.central_val]
      exact pattern_two_weight r h hr eh i hi
    have h8' : (8:ℤ) ∣ ((2*h+2-i).centralBinom:ℤ) := by
      norm_num at h8
      exact_mod_cast h8
    obtain ⟨b,hb⟩ := h8'
    have hw := w i
    rw [if_pos (by omega : i < 2*h+2), hb, wy, coeff_add, low, coeff_ofNat_mul] at hw
    exact ⟨b^2, by linarith⟩
  exact ⟨special _ (Or.inl rfl), dvd_trans (by decide : (2:ℤ) ∣ 4) (special _ (Or.inr rfl))⟩

open A115257Lift

theorem central_shape (n : ℕ) (F : ℤ[X]) (e :
    F = ∑ i ∈ range (n+1), C (((n-i).centralBinom:ℤ)^2) * X^i) :
    ∃ W : ℤ[X], F = X^n + 4*W ∧
      ∀ i, 4*W.coeff i = if i < n then ((n-i).centralBinom:ℤ)^2 else 0 := by
  have c (i : ℕ) : (F-X^n).coeff i =
      if i < n then ((n-i).centralBinom:ℤ)^2 else 0 := by
    rw [e, coeff_sub,coeff_revInt (fun j => (j.centralBinom:ℤ)^2),coeff_X_pow]
    rcases lt_trichotomy i n with lt | rfl | gt
    · simp [lt.le,lt.ne,lt]
    · simp
    · simp [gt.not_ge,gt.not_gt,gt.ne']
  have dvd : C (4:ℤ) ∣ F-X^n := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [c]
    split
    · exact pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr
        (Nat.two_dvd_centralBinom_of_one_le (show 1 ≤ n-i by omega))) 2
    · exact dvd_zero _
  obtain ⟨W,hw⟩ := dvd
  exact ⟨W,by rw [← C_ofNat (R := ℤ) 4,← hw]; ring,
    fun i => by rw [← c i,hw,coeff_C_mul]⟩


theorem sixteen_three (r h : ℕ) (hr : 4 ≤ r) (eh : h = 2^r) (W : ℤ[X])
    (w : ∀ i : ℕ, 4 * W.coeff i =
      if i < 2*h+3 then (((2*h+3-i).centralBinom:ℤ)^2) else 0) :
    16 ∣ W.coeff 0 := by
  have hh : 16 ≤ h := eh.symm ▸ (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
  have dv : 2^3 ∣ (2*h+3).centralBinom := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _),
      A115257Valuation.central_val, show 2*h+3 = 2^(r+1)+3 by rw [pow_succ]; omega,
      pattern_shift (r+1) 3 (by rw [pow_succ]; omega)]
    decide
  have d : (8:ℤ) ∣ ((2*h+3).centralBinom:ℤ) := by
    norm_num at dv
    exact_mod_cast dv
  obtain ⟨b,hb⟩ := d
  have z := w 0
  rw [if_pos (by omega : 0 < 2*h+3), Nat.sub_zero,hb] at z
  exact ⟨b^2, by linarith⟩

theorem pattern_three (r h : ℕ) (hr : 4 ≤ r) (eh : h = 2^r) (G : ℤ[X])
    (cg : ∀ i : ℕ, G.coeff i =
      if (∃ t : ℕ, 2 ≤ t ∧ t < r ∧ i + 2^t = h) then 1 else 0)
    (W : ℤ[X]) (w : ∀ i : ℕ, 4 * W.coeff i =
      if i < 2*h+3 then (((2*h+3-i).centralBinom:ℤ)^2) else 0) :
    ∃ Y K R : ℤ[X], W = X^3 + X^(2*h+1)*(1+X) + X^(h+3)*(1+G) + 4*Y ∧
      Y = X+X^2+X^3*G+2*K+X^h*R ∧
      4 ∣ Y.coeff (h/8+2) ∧ 2 ∣ Y.coeff (h+(h/8+2)) := by
  obtain ⟨c,hc⟩ := sixteen_three r h hr eh W w
  have wd (i : ℕ) : 4 * W.divX.coeff i =
      if i < 2*h+2 then (((2*h+2-i).centralBinom:ℤ)^2) else 0 := by
    rw [coeff_divX, w, show 2*h+3-(i+1) = 2*h+2-i by omega]
    simp only [show i+1 < 2*h+3 ↔ i < 2*h+2 by omega]
  obtain ⟨Y,K,R,form,y,y1,y2⟩ := pattern_two r h hr eh G cg W.divX wd
  refine ⟨X*Y+4*C c, X*K+2*C c, X*R, ?_, ?_, ?_, ?_⟩
  · rw [← X_mul_divX_add W,form,hc,map_mul,C_ofNat,pow_succ X (2*h),pow_succ X (h+2)]
    ring
  · rw [y]
    ring
  · rw [coeff_add,coeff_X_mul, coeff_ofNat_mul,coeff_C,if_neg (by omega : h/8+2 ≠ 0)]
    simpa using y1
  · rw [show h+(h/8+2) = h+(h/8+1)+1 by omega,coeff_add,coeff_X_mul,
        coeff_ofNat_mul,coeff_C,if_neg (by omega : h+(h/8+1)+1 ≠ 0)]
    simpa using y2

private lemma vanish_odd_three (h : ℕ) (hh : 16 ≤ h) (he : Even h)
    (ρ : ℤ[X] →+* (ZMod 2)[X]) (x : ρ X = X)
    (ker : ∀ F, ρ F = 0 ↔ (2:ℤ[X]) ∣ F)
    (surj : Function.Surjective ρ)
    (P D M Y : ℤ[X])
    (eq : X*P^2 + X^(h+1)*M + 4*Y = 2*(X+P)*D) :
    X^h ∣ ρ D := by
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have four : (4 : (ZMod 2)[X]) = 0 := by
    rw [show (4 : (ZMod 2)[X]) = 2*2 by norm_num,ch,zero_mul]
  have low : X^(h+1) ∣ X*(ρ P)^2 := by
    have e := congrArg ρ eq
    simp only [_root_.map_add,_root_.map_mul,_root_.map_pow,map_ofNat,x,ch,four,
      zero_mul,add_zero] at e
    exact ⟨-ρ M, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left e⟩
  have half := take_half (h/2) (h+1) (by omega) _ low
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
  have dd : X^(h+1) ∣ (X+P)*D - 2*(Y+X*(X^(h/2)*U*V+V^2)) := by
    apply cancel_two_X
    refine ⟨U^2+M, ?_⟩
    rw [pow_succ] at eq ⊢
    linear_combination -eq
  obtain ⟨Z,ez⟩ := dd
  have dv : X^(h+1) ∣ (X+ρ P)*ρ D := by
    have e := congrArg ρ ez
    simp only [_root_.map_sub,_root_.map_add,_root_.map_mul,_root_.map_pow,
      map_ofNat,x,ch,zero_mul,sub_zero] at e
    exact ⟨_,e⟩
  have xp : X^2 ∣ ρ P := dvd_trans (pow_dvd_pow _ (by omega : 2 ≤ h/2)) ⟨_,eU'⟩
  obtain ⟨T,ht⟩ := xp
  have cp : IsCoprime X (1+X*T) :=
    prime_X.irreducible.coprime_iff_not_dvd.mpr fun bad =>
      prime_X.not_isUnit (isUnit_of_dvd_one ((dvd_add_left (dvd_mul_right X T)).mp bad))
  rw [ht, show X + X^2*T = X*(1+X*T) by ring, mul_assoc, pow_succ'] at dv
  exact cp.pow_left.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left X_ne_zero).mp dv)

set_option maxHeartbeats 800000 in
private lemma lift_odd_three (h : ℕ) (hh : 16 ≤ h) (he : Even h)
    (ρ : ℤ[X] →+* (ZMod 2)[X]) (x : ρ X = X)
    (ker : ∀ F, ρ F = 0 ↔ (2:ℤ[X]) ∣ F)
    (surj : Function.Surjective ρ)
    (deg : ∀ F, (ρ F).natDegree ≤ F.natDegree)
    (U D H G B Y : ℤ[X]) (du : U.natDegree < h+1) (dh : H.natDegree < h)
    (hs : H^2 = X^h * (G+2*B))
    (eq : X*U^2 + X^(h+1)*(X^2*G + X^h - D - 2*(X+U)) + 4*Y = 2*(X+U)*D) :
    ∃ (δ b E V : ℤ[X]), (δ = 0 ∧ b = 1 ∨ δ = 1 ∧ b = 0) ∧
        U = X*H + b*X^h + 2*E ∧ D = δ*X^h + 2*V := by
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have four : (4 : (ZMod 2)[X]) = 0 := by
    rw [show (4 : (ZMod 2)[X]) = 2*2 by norm_num,ch,zero_mul]
  have dd := vanish_odd_three h hh he ρ x ker surj U D _ _ eq
  have e := congrArg ρ eq
  have s := congrArg ρ hs
  simp only [_root_.map_add,_root_.map_mul,_root_.map_pow,_root_.map_sub,map_ofNat,
    x,ch,four,zero_mul,add_zero,sub_zero] at e s
  let P := ρ (U-X*H)
  have second : P^2 + X^h*X^h = X^h*ρ D := by
    apply mul_left_cancel₀ (X_ne_zero (R := ZMod 2))
    dsimp only [P]
    rw [_root_.map_sub,_root_.map_mul,x,sub_sq,ch,zero_mul,zero_mul,sub_zero,mul_pow,s]
    rw [pow_succ] at e
    linear_combination e
  have big : X^(2*h) ∣ P^2 := by
    rw [eq_sub_of_add_eq second, two_mul, pow_add]
    exact dvd_sub (mul_dvd_mul dvd_rfl dd) (dvd_refl _)
  have low : X^h ∣ P := by
    rw [X_pow_dvd_iff] at big ⊢
    intro i hi
    rw [← square_coeff_even, big _ (by omega)]
  have small : P.natDegree < h+1 := by
    apply lt_of_le_of_lt (deg _)
    apply lt_of_le_of_lt (natDegree_sub_le ..)
    have ht := natDegree_mul_le (p := (X:ℤ[X])) (q := H)
    rw [natDegree_X] at ht
    omega
  have form : P = C (P.coeff h) * X^h := by
    ext i
    rw [coeff_C_mul_X_pow]
    rcases lt_trichotomy i h with lt|rfl|gt
    · rw [if_neg lt.ne, X_pow_dvd_iff.mp low i lt]
    · rw [if_pos rfl]
    · rw [if_neg gt.ne', coeff_eq_zero_of_natDegree_lt (by omega)]
  have binary : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases binary (P.coeff h) with zero|one
  · rw [zero,map_zero,zero_mul] at form
    have d : ρ D = X^h := by
      rw [form,zero_pow (by decide : 2 ≠ 0),zero_add] at second
      exact (mul_left_cancel₀ (pow_ne_zero h X_ne_zero) second).symm
    obtain ⟨E,eE⟩ := (ker _).mp form
    have dv : ρ (D-X^h) = 0 := by rw [map_sub,d,_root_.map_pow,x,sub_self]
    obtain ⟨V,eV⟩ := (ker _).mp dv
    refine ⟨1,0,E,V,Or.inr ⟨rfl,rfl⟩,?_,?_⟩
    · linear_combination eE
    · linear_combination eV
  · rw [one,map_one,one_mul] at form
    have d : ρ D = 0 := by
      rw [form,pow_two,← two_mul,ch,zero_mul] at second
      exact (mul_eq_zero.mp second.symm).resolve_left (pow_ne_zero h X_ne_zero)
    have uv : ρ (U-X*H-X^h) = 0 := by
      rw [map_sub,_root_.map_pow,x]
      exact sub_eq_zero.mpr form
    obtain ⟨E,eE⟩ := (ker _).mp uv
    obtain ⟨V,eV⟩ := (ker _).mp d
    refine ⟨0,1,E,V,Or.inl ⟨rfl,rfl⟩,?_,?_⟩
    · linear_combination eE
    · linear_combination eV

set_option maxHeartbeats 1300000 in
private lemma second_odd (h : ℕ) (H G B Y E V δ b : ℤ[X])
    (hs : H^2 = X^h * (G+2*B)) (cases : δ = 0 ∧ b = 1 ∨ δ = 1 ∧ b = 0)
    (U A P : ℤ[X]) (u : U = X*H+b*X^h) (a : A = X+U+2*E) (p : P = X^2*(G+B))
    (eq : X*(U+2*E)^2 + X^(h+1)*(X^2*G + X^h - (δ*X^h+2*V) - 2*A) + 4*Y =
        2*A*(δ*X^h+2*V)) :
    ∃ L : ℤ[X], (X^(h+1)+2*A)*L =
      Y+X*(E^2+U*E)-A*(P+b*U)+A^2+δ*(1+H)*A-δ*X^h*E := by
  have e : X^(h+1) * (P+b*U-V-A-δ*(1+H)) =
      2*(A*V+δ*X^h*E-Y-X*(E^2+U*E)) := by
    apply mul_left_cancel₀ (by norm_num : (2:ℤ[X]) ≠ 0)
    subst P A U
    rw [pow_succ X h] at eq ⊢
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> linear_combination eq - X^3*hs
  obtain ⟨L,le⟩ := cancel_two_X (h+1) _ ⟨_,e.symm⟩
  have v : P+b*U-V-A-δ*(1+H) = 2*L := by
    apply mul_left_cancel₀ (pow_ne_zero (h+1) X_ne_zero)
    linear_combination e + 2*le
  exact ⟨-L,by linear_combination le + A*v⟩

set_option maxHeartbeats 1400000 in
private lemma red_odd (h : ℕ) (H Y E U A P δ b L T : (ZMod 2)[X])
    (cases : δ = 0 ∧ b = 1 ∨ δ = 1 ∧ b = 0)
    (u : U = X*H+b*X^h) (a : A = X+U) (t : T = E+b)
    (eq : X^(h+1)*L =
      Y+X*(E^2+U*E)-A*(P+b*U)+A^2+δ*(1+H)*A-δ*X^h*E) :
    X^(h+1)*L = Y+X+X^2+X*(T^2+X*H*T)-X*P+
       ((b*X-δ)*X^h*T-U*P+δ*(X+X^2)*H^2) := by
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  subst A U T
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · linear_combination eq - (X*E + X)*ch
  · linear_combination eq + (X*H + X^2*H)*ch

private lemma middle_odd (m : ℕ) (hm : 2 ≤ m)
    (H G B T R L S : (ZMod 2)[X])
    (dH : X^(6*m) ∣ H) (dB : X^(4*m) ∣ B) (ds : X^(8*m) ∣ S)
    (cb : B.coeff (6*m-2) = 1)
    (eq : X^(8*m+1)*L = X+X^2+X^3*G+X^(8*m)*R+X+X^2+X*(T^2+X*H*T)-
      X*(X^2*(G+B))+S) :
    X^(2*m+1) ∣ T ∧ T.coeff (3*m) = 1 := by
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have eqb : X^(8*m) ∣ X*(T^2+X*H*T-X^2*B) := by
    have e : X*(T^2+X*H*T-X^2*B) =
        X^(8*m)*(X*L-R)-S-2*(X+X^2) := by
      rw [pow_succ X (8*m)] at eq
      linear_combination -eq
    rw [e,ch,zero_mul,sub_zero]
    exact dvd_sub (dvd_mul_right ..) ds
  have short : X^(4*m+2) ∣ T^2+X*H*T-X^2*B := by
    rw [X_pow_dvd_iff] at eqb ⊢
    intro i hi
    have c := eqb (i+1) (by omega)
    rwa [coeff_X_mul] at c
  have es : X^(4*m+2) ∣ T^2 := by
    have br := mul_dvd_mul (dvd_refl ((X:(ZMod 2)[X])^2)) dB
    rw [←pow_add,add_comm 2] at br
    rw [show T^2 = (T^2+X*H*T-X^2*B)+X^2*B-X*H*T by ring]
    exact dvd_sub (dvd_add short br)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((pow_dvd_pow X (by omega)).trans dH) _) _)
  have low : X^(2*m+1) ∣ T := by
    rw [X_pow_dvd_iff] at es ⊢
    intro i hi
    rw [←square_coeff_even,es _ (by omega)]
  have he : X^(8*m) ∣ X*H*T := by
    have d := mul_dvd_mul (dvd_mul_of_dvd_right dH X) low
    rw [←pow_add] at d
    exact (pow_dvd_pow X (by omega)).trans d
  have c := X_pow_dvd_iff.mp eqb (6*m+1) (by omega)
  rw [coeff_X_mul,coeff_sub,coeff_add,X_pow_dvd_iff.mp he _ (by omega),
    show 6*m=2*(3*m) by omega,square_coeff_even,add_zero,
    show 2*(3*m)=6*m-2+2 by omega,coeff_X_pow_mul,cb,sub_eq_zero] at c
  exact ⟨low,c⟩

private lemma correction_odd (m t : ℕ) (hm : 2 ≤ m) (ht : t ≤ 2*m+1)
    (H T P U δ b : (ZMod 2)[X])
    (dh : X^(6*m) ∣ H) (dt : X^t ∣ T) (dp : X^(4*m+2) ∣ P) (du : X^(6*m+1) ∣ U) :
    X^(8*m+t) ∣ (b*X-δ)*X^(8*m)*T-U*P+δ*(X+X^2)*H^2 := by
  have dt' := mul_dvd_mul (dvd_mul_of_dvd_right
    (dvd_refl ((X:(ZMod 2)[X])^(8*m))) (b*X-δ)) dt
  have dup := mul_dvd_mul du dp
  have dhh := mul_dvd_mul dh dh
  rw [←pow_add] at dt' dup dhh
  rw [←pow_two H] at dhh
  exact dvd_add (dvd_sub dt' ((pow_dvd_pow _ (by omega)).trans dup))
    (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans dhh) _)

set_option maxHeartbeats 1500000 in
private lemma low_odd (m : ℕ) (hm : 2 ≤ m)
    (H E U A P Y L δ b : ℤ[X]) (cases : δ = 0 ∧ b = 1 ∨ δ = 1 ∧ b = 0)
    (eA : A = X+U+2*E)
    (dh : X^(6*m) ∣ H) (du : X^(6*m+1) ∣ U)
    (dp : X^(4*m+2) ∣ P) (y1 : 4 ∣ Y.coeff (m+2))
    (eq : (X^(8*m+1)+2*A)*L =
      Y+X*(E^2+U*E)-A*(P+b*U)+A^2+δ*(1+H)*A-δ*X^(8*m)*E)
    (de : X^(2*m+1) ∣ (E+b).map (Int.castRingHom (ZMod 2))) :
    2 ∣ L.coeff (m+1) := by
  obtain ⟨Q',eq'⟩ := de
  obtain ⟨Q,rfl⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod 2))
    (ZMod.ringHom_surjective _) Q'
  have lift : C (2 : ℤ) ∣ E+b - X^(2*m+1)*Q := by
    rw [← mod2_zero_iff, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow,Polynomial.map_X,eq',sub_self]
  obtain ⟨V,hv⟩ := lift
  rw [map_ofNat] at hv
  let a := X + 2*(2*V-b)
  let e := 2*V-b
  let k := 2*m+1
  have dev : X^k ∣ E-e := ⟨Q, by dsimp [e,k]; linear_combination hv⟩
  have du' : X^k ∣ U := (pow_dvd_pow _ (by dsimp [k];omega)).trans du
  have da : X^k ∣ A-a := by
    rw [show A-a = U + 2*(E-e) by rw [eA]; dsimp [a,e]; ring]
    exact dvd_add du' (dvd_mul_of_dvd_right dev _)
  have ds (p q : ℤ[X]) (hd : X^k ∣ p-q) : X^k ∣ p^2-q^2 := by
    rw [sq_sub_sq]
    exact dvd_mul_of_dvd_right hd _
  let R := -(2*V-b)*L+X*(V^2-b*V)+X*(2*V-b)+(2*V-b)^2+δ*V
  have dz : X^k ∣ 2*(X*L)-Y-(X+X^2)-4*R := by
    have idn : 2*(X*L)-Y-(X+X^2)-4*R =
        -(X^(8*m+1)*L)-2*(A-a)*L + X*(E^2-e^2+U*E)
          - A*(P+b*U) + (A^2-a^2) + δ*((A-a)+H*A) - δ*X^(8*m)*E := by
      dsimp only [R,a,e]
      rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> linear_combination eq
    rw [idn]
    have byk (i : ℕ) (le : 4*m ≤ i) : (X:ℤ[X])^k ∣ X^i :=
      pow_dvd_pow _ (by dsimp [k];omega)
    exact dvd_sub (dvd_add (dvd_add (dvd_sub (dvd_add (dvd_sub
      (dvd_neg.mpr (dvd_mul_of_dvd_left (byk _ (by omega)) _))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right da _) _))
      (dvd_mul_of_dvd_right (dvd_add (ds _ _ dev) (dvd_mul_of_dvd_left du' _)) _))
      (dvd_mul_of_dvd_right (dvd_add ((byk _ (by omega)).trans dp) (dvd_mul_of_dvd_right du' _)) _))
      (ds _ _ da))
      (dvd_mul_of_dvd_right (dvd_add da (dvd_mul_of_dvd_left ((byk _ (by omega)).trans dh) _)) _))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (byk _ (by omega)) _) _)
  have hc := X_pow_dvd_iff.mp dz (m+2) (by dsimp [k];omega)
  simp only [coeff_sub,coeff_add,coeff_ofNat_mul,coeff_X_mul,coeff_X_pow,coeff_X,
    if_neg (by omega : m+2 ≠ 2),if_neg (by omega : 1 ≠ m+2), add_zero] at hc
  omega

private lemma high_odd (m : ℕ) (hm : 2 ≤ m) (me : Even m)
    (H T P Y L R S : (ZMod 2)[X])
    (eH : H = X^(6*m)+X^(7*m)*R)
    (np : P.natDegree ≤ 8*m)
    (y2 : Y.coeff (8*m+(m+2)) = 0)
    (eq : X^(8*m+1)*L = Y+X+X^2+X*(T^2+X*H*T)-X*P+S)
    (ds : X^(9*m+3) ∣ S)
    (de : X^(2*m+1) ∣ T) (ce : T.coeff (3*m) = 1) :
    L.coeff (m+1) = 1 := by
  have dr : X^(9*m+3) ∣ X^(7*m+2)*R*T := by
    have d := mul_dvd_mul (dvd_mul_right ((X : (ZMod 2)[X])^(7*m+2)) R) de
    rw [←pow_add, show 7*m+2+(2*m+1)=9*m+3 by omega] at d
    exact d
  have rearr : X^(8*m+1)*L =
      Y+X+X^2+X^1*T^2+X^(6*m+2)*T-X^1*P+(X^(7*m+2)*R*T+S) := by
    rw [eq,eH,pow_add X (6*m) 2,pow_add X (7*m) 2]
    ring
  have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff (8*m+(m+2))) rearr
  have z : ¬ 2 ∣ 8*m+(m+2)-1 := by rw [even_iff_two_dvd] at me; omega
  simp only [coeff_add,coeff_sub,coeff_X_pow_mul',if_pos (by omega : 8*m+1 ≤ 8*m+(m+2)),
    if_pos (by omega : 1 ≤ 8*m+(m+2)), if_pos (by omega : 6*m+2 ≤ 8*m+(m+2)),
    show 8*m+(m+2)-(8*m+1) = m+1 by omega, show 8*m+(m+2)-(6*m+2) = 3*m by omega,
    ce, y2, square_coeff_odd _ _ z, coeff_eq_zero_of_natDegree_lt
      (show P.natDegree < 8*m+(m+2)-1 by omega), X_pow_dvd_iff.mp dr _ (by omega : 8*m+(m+2) < 9*m+3),
    X_pow_dvd_iff.mp ds _ (by omega : 8*m+(m+2) < 9*m+3),
    coeff_X,coeff_X_pow,if_neg (by omega : 8*m+(m+2) ≠ 2),if_neg (by omega : 1 ≠ 8*m+(m+2)),
    zero_add,add_zero,sub_zero] at hc
  exact hc

set_option maxHeartbeats 1800000 in
theorem mixed_odd (m : ℕ) (hm : 2 ≤ m) (me : Even m)
    (H G B A C' Y K R T : ℤ[X]) (da : A.natDegree < 8*m+1) (dh : H.natDegree < 8*m)
    (hs : H^2 = X^(8*m) * (G+2*B))
    (dG : X^(4*m) ∣ G) (dH : X^(6*m) ∣ H) (dB : X^(4*m) ∣ B)
    (eH : H = X^(6*m)+X^(7*m)*T)
    (cb : B.coeff (6*m-2) = 1) (nb : B.natDegree ≤ 8*m-2) (ng : G.natDegree ≤ 8*m-2)
    (y : Y = X+X^2+X^3*G+2*K+X^(8*m)*R)
    (y1 : 4 ∣ Y.coeff (m+2)) (y2 : 2 ∣ Y.coeff (8*m+(m+2)))
    (eq : X^(8*m+1)*C' - X*A^2 + 2*A*C' =
          X^3 + X^(2*(8*m)+1)*(1+X) + X^(8*m+3)*(1+G)+4*Y) : False := by
  let ρ := Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
  have x : ρ X = X := Polynomial.map_X _
  have ker (p : ℤ[X]) : ρ p = 0 ↔ (2:ℤ[X]) ∣ p := by
    rw [← C_ofNat (R := ℤ) 2]
    exact mod2_zero_iff p
  have surj : Function.Surjective ρ :=
    Polynomial.map_surjective (Int.castRingHom (ZMod 2)) (ZMod.ringHom_surjective _)
  have deg (p : ℤ[X]) : (ρ p).natDegree ≤ p.natDegree := natDegree_map_le
  let h := 8*m
  have du : (A-X).natDegree < h+1 := by
    apply lt_of_le_of_lt (natDegree_sub_le ..)
    rw [natDegree_X]
    dsimp [h]
    omega
  let D := C'-(X^2+X^(h+1))
  have first : X*(A-X)^2 + X^(h+1)*(X^2*G + X^h - D - 2*(X+(A-X))) + 4*Y =
      2*(X+(A-X))*D := by
    dsimp only [D,h]
    rw [two_mul (8*m),pow_succ X (8*m+8*m),pow_add X (8*m) (8*m),pow_add X (8*m) 3] at eq
    rw [pow_succ X (8*m)] at eq ⊢
    linear_combination -eq
  obtain ⟨δ,b,E,V,cases,u,v⟩ := lift_odd_three h (by dsimp [h]; omega)
    (even_iff_two_dvd.mpr (by dsimp [h]; omega)) ρ x ker surj deg _ D H G B Y du dh hs first
  let U := X*H+b*X^h
  let P := X^2*(G+B)
  have eA : A = X+U+2*E := by dsimp [U]; linear_combination u
  rw [show X+(A-X) = A by ring,u,v] at first
  obtain ⟨L,le⟩ := second_odd h H G B Y E V δ b hs cases U A P rfl eA rfl first
  have dp : X^(4*m+2) ∣ P := by
    rw [add_comm,pow_add]
    exact mul_dvd_mul dvd_rfl (dvd_add dG dB)
  have np : P.natDegree ≤ 8*m := by
    apply natDegree_mul_le.trans
    have := natDegree_add_le G B
    rw [natDegree_X_pow]
    omega
  have dU : X^(6*m+1) ∣ U := by
    rw [pow_succ']
    refine dvd_add (mul_dvd_mul dvd_rfl dH) (dvd_mul_of_dvd_right ?_ _)
    rw [←pow_succ']
    exact pow_dvd_pow _ (by dsimp [h];omega)
  have lift (k : ℕ) (F : ℤ[X]) (a : X^k ∣ F) : X^k ∣ ρ F := by
    obtain ⟨Z,z⟩ := a
    exact ⟨ρ Z,by rw [z,_root_.map_mul,_root_.map_pow,x]⟩
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have red := congrArg ρ le
  have redA := congrArg ρ eA
  have redH := congrArg ρ eH
  have redU := congrArg ρ (show U = X*H+b*X^h from rfl)
  have redY := congrArg ρ y
  have redP := congrArg ρ (show P = X^2*(G+B) from rfl)
  simp only [_root_.map_add,_root_.map_mul,_root_.map_pow,_root_.map_sub,
    _root_.map_one,map_ofNat,x,ch,zero_mul,add_zero] at red redA redH redU redY redP
  have redcases : ρ δ = 0 ∧ ρ b = 1 ∨ ρ δ = 1 ∧ ρ b = 0 := by
    rcases cases with ⟨d,b'⟩ | ⟨d,b'⟩ <;> simp [d,b']
  let T' := ρ E+ρ b
  have rem := red_odd h (ρ H) (ρ Y) (ρ E) (ρ U) (ρ A) (ρ P) (ρ δ) (ρ b)
    (ρ L) T' redcases redU redA rfl red
  have bit : (ρ B).coeff (6*m-2) = 1 := by
    change (B.map (Int.castRingHom (ZMod 2))).coeff (6*m-2) = 1
    rw [coeff_map,cb,_root_.map_one]
  have corr (t : ℕ) (ht : t ≤ 2*m+1) (dt : X^t ∣ T') :=
    correction_odd m t hm ht _ T' _ _ (ρ δ) (ρ b) (lift _ _ dH) dt (lift _ _ dp) (lift _ _ dU)
  have rem' := rem
  rw [redY, show X*(ρ P) = X*(X^2*(ρ G+ρ B)) by rw [redP]] at rem'
  obtain ⟨dt,ct⟩ := middle_odd m hm _ _ _ _ (ρ R) (ρ L) _
    (lift _ _ dH) (lift _ _ dB) (corr 0 (by omega) (by simp)) bit rem'
  have large := corr (2*m+1) le_rfl dt
  have large' := (pow_dvd_pow (X:(ZMod 2)[X]) (show 9*m+3 ≤ 8*m+(2*m+1) by omega)).trans large
  have cz (F : ℤ[X]) (i : ℕ) (d : 2 ∣ F.coeff i) : (ρ F).coeff i = 0 := by
    change (F.map (Int.castRingHom (ZMod 2))).coeff i = 0
    rw [coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
  have hi := high_odd m hm me _ _ _ _ _ _ _ redH ((deg P).trans np) (cz _ _ y2) rem large' dt ct
  have de : X^(2*m+1) ∣ ρ (E+b) := by rw [_root_.map_add]; exact dt
  have lo := low_odd m hm H E U A P Y L δ b cases eA dH dU dp y1 le de
  exact zero_ne_one ((cz _ _ lo).symm.trans hi)

theorem no_odd_three_integral (r h : ℕ) (hr : 4 ≤ r) (eh : h = 2^r)
    (f : ℤ[X]) (hf : f.Monic) (df : f.natDegree = h+1) :
    ¬ f ∣ ∑ i ∈ range (2*h+3+1), C (((2*h+3-i).centralBinom:ℤ)^2) * X^i := by
  have hh : 16 ≤ h := eh.symm ▸ (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
  have sixteen : 16 ∣ h := by rw [eh]; exact pow_dvd_pow 2 (show 4 ≤ r by omega)
  let a (j : ℕ) := (j.centralBinom:ℤ)^2
  let F := ∑ i ∈ range (2*h+3+1), C (a (2*h+3-i)) * X^i
  have fm : F.Monic := monic_revInt a _ (by decide)
  have degree : F.natDegree = 2*h+3 := natDegree_revInt a _ (by decide)
  rintro ⟨g,fg⟩
  change F = f*g at fg
  have hg : g.Monic := by
    have e := fm.leadingCoeff
    rw [fg,leadingCoeff_mul,hf.leadingCoeff,one_mul] at e
    exact e
  have dg : g.natDegree = h+2 := by
    rw [fg,natDegree_mul hf.ne_zero hg.ne_zero] at degree
    omega
  obtain ⟨W,ew,w⟩ := central_shape (2*h+3) F rfl
  obtain ⟨G,H,B,j,s,dg',dh,db,small,⟨T,ht⟩,cb,nb⟩ := dyadic_two r h hr eh
  obtain ⟨Y,K,R,form,y,y1,y2⟩ := pattern_three r h hr eh G j W w
  obtain ⟨A,D,_,da,_,shape⟩ := general_shape (h+1) 1 (by omega) f g W hf hg df dg
    (by rw [show 2*(h+1)+1 = 2*h+3 by omega];exact fg.symm.trans ew)
  rw [pow_one] at shape
  have ng : G.natDegree ≤ h-2 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro i hi
    rw [j,if_neg]
    rintro ⟨t,t2,_,et⟩
    have := Nat.pow_le_pow_right (by decide : 0 < 2) t2
    norm_num at this
    omega
  have final := shape.symm.trans form
  let m := h/8
  have m2 : 2 ≤ m := by dsimp [m];omega
  have me : Even m := even_iff_two_dvd.mpr (by dsimp [m];omega)
  have hm : h = 8*m := by dsimp [m];omega
  rw [show h/2=4*m by omega] at dg' db
  rw [show 3*h/4=6*m by omega] at dh ht cb
  rw [show 7*h/8=7*m by omega] at ht
  change 4 ∣ Y.coeff (m+2) at y1
  change 2 ∣ Y.coeff (h+(m+2)) at y2
  rw [hm] at s da small nb ng y y2 final
  exact mixed_odd m m2 me H G B A D Y K R T da small s dg' dh db ht cb nb ng y y1 y2 final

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

theorem pivot_degree (n d : ℕ) (size : 2*d ≤ n) (W A D : ℤ[X])
    (w : ∀ i, 4*W.coeff i = if i < n then ((n-i).centralBinom:ℤ)^2 else 0)
    (eq : W = X^d*D-X^(n-2*d)*A^2+2*A*D) :
    ∀ i : ℕ, 2*i+n < 3*d → (¬ 2 ∣ A.coeff i ↔ ∃ j : ℕ, d-i = 2^j) := by
  intro i hi
  let k := 2*i+(n-2*d)
  have kd : k < d := by dsimp [k];omega
  have hc : ¬ 2 ∣ W.coeff k ↔ ∃ j : ℕ, n-k = 2^j := by
    have wi := w k
    rw [if_pos (show k < n by omega)] at wi
    have h := pattern_residue (n-k) _ (by omega) wi
    rw [← A115257Valuation.digit_sum_eq_one_iff]
    split_ifs at h <;> omega
  let ρ := Int.castRingHom (ZMod 2)
  have ce : (W.map ρ).coeff k = -(A.map ρ).coeff i := by
    have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
    rw [eq,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,
      Polynomial.map_pow,Polynomial.map_X,Polynomial.map_ofNat,ch,zero_mul,zero_mul,
      add_zero,coeff_sub,coeff_X_pow_mul',if_neg kd.not_ge,zero_sub]
    dsimp only [k]
    rw [coeff_X_pow_mul,BinomialPowerTwo.square_coeff_even]
  have z (P : ℤ[X]) (k : ℕ) : 2 ∣ P.coeff k ↔ (P.map ρ).coeff k = 0 := by
    rw [coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).symm
  rw [z,ce,neg_eq_zero] at hc
  rw [z,hc]
  clear hc ce
  constructor
  · rintro ⟨j,hj⟩
    cases j with
    | zero => rw [pow_zero] at hj;dsimp [k] at hj;omega
    | succ j => rw [pow_succ] at hj; exact ⟨j,by dsimp [k] at hj;omega⟩
  · rintro ⟨j,hj⟩
    exact ⟨j+1,by rw [pow_succ];dsimp [k];omega⟩

open A115257Lift

theorem lift_mod64 (n d : ℕ) (hd : 0 < d) (size : 2*d ≤ n)
    (f : ℤ[X]) (hf : f.Monic) (deg : f.natDegree = d)
    (div : f ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom:ℤ)^2) * X^i) :
    ∃ A W V : ℤ[X], f = X^d + 2*A ∧ A.natDegree < d ∧
      (∀ i, 4*W.coeff i = if i < n then ((n-i).centralBinom:ℤ)^2 else 0) ∧
      W = X^d*V-X^(n-2*d)*A^2+2*A*V ∧
      ∃ D : (ZMod 16)[X], D.natDegree < n-d ∧
        ∀ i < n, (((n-i).centralBinom^2 / 4 : ℕ) : ZMod 16) =
          (X^d*D-X^(n-2*d)*(A.map (Int.castRingHom (ZMod 16)))^2 +
            2*(A.map (Int.castRingHom (ZMod 16)))*D).coeff i := by
  let a (j : ℕ) := (j.centralBinom:ℤ)^2
  let F := ∑ i ∈ range (n+1), C (a (n-i)) * X^i
  have fm : F.Monic := monic_revInt a _ (by decide)
  have degree : F.natDegree = n := natDegree_revInt a _ (by decide)
  obtain ⟨g,fg⟩ := div
  change F = f*g at fg
  have hg : g.Monic := by
    have e := fm.leadingCoeff
    rw [fg,leadingCoeff_mul,hf.leadingCoeff,one_mul] at e
    exact e
  have dg : g.natDegree = d+(n-2*d) := by
    rw [fg,natDegree_mul hf.ne_zero hg.ne_zero] at degree
    omega
  obtain ⟨W,ew,w⟩ := central_shape n F rfl
  have prod : f*g = X^(2*d+(n-2*d))+4*W := by rw [Nat.add_sub_of_le size,← fg,ew]
  obtain ⟨A,D,eA,da,dd,eq⟩ := general_shape d (n-2*d) hd f g W hf hg deg dg prod
  refine ⟨A,W,D,eA,da,w,eq,D.map (Int.castRingHom (ZMod 16)),lt_of_le_of_lt natDegree_map_le
    (by omega),?_⟩
  intro i hi
  have integer : (((n-i).centralBinom^2 / 4 : ℕ) : ℤ) = W.coeff i := by
    have wi := w i
    rw [if_pos hi] at wi
    have ev := Nat.two_dvd_centralBinom_of_one_le (show 1 ≤ n-i by omega)
    have dvd : 4 ∣ (n-i).centralBinom^2 := pow_dvd_pow_of_dvd ev 2
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    rw [wi]
    exact_mod_cast Nat.mul_div_cancel' dvd
  have red := congrArg (fun p : ℤ[X] => (p.map (Int.castRingHom (ZMod 16))).coeff i) eq
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_pow,Polynomial.map_X,Polynomial.map_ofNat] at red
  rw [← red,coeff_map,← integer]
  simp only [Int.coe_castRingHom,Int.cast_natCast]

/-- The first possible odd degree above half the leading power. -/
def H1 : Prop :=
  ∀ n d r s : ℕ, 1024 ≤ n → n = 2^(r+1)+s → 5 ≤ s → Odd s → s < 2^(r+1) →
    Odd d → 1437*n < 2986*d → d ≤ n/2 → 2^r < d → d = 2^r+1 →
    ∀ A : ℤ[X], A.natDegree < d →
    (∀ i : ℕ, 2*i+n < 3*d → (¬ 2 ∣ A.coeff i ↔ ∃ j : ℕ, d-i = 2^j)) →
    let f := X^d + 2*A
    (∀ i < d, (f.coeff i).natAbs < d.choose i * 16^(d-i)) →
    0 < f.coeff 0 → f.coeff 0 ∣ (n.centralBinom:ℤ)^2 →
    (∀ p : ℕ, p.Prime → p%4 = 1 → n < p → p ≤ 2*n →
      n-p/2 ≤ d ∧ (¬ (p:ℤ) ∣ f.coeff (n-p/2)) ∧
      ∀ i, i < n-p/2 → (p:ℤ)^2 ∣ f.coeff i) →
    ∀ D : (ZMod 16)[X], D.natDegree < n-d →
    (∀ i < n, (((n-i).centralBinom^2 / 4 : ℕ) : ZMod 16) =
      (X^d*D-X^(n-2*d)*(A.map (Int.castRingHom (ZMod 16)))^2 +
        2*(A.map (Int.castRingHom (ZMod 16)))*D).coeff i) →
    ∃ p : ℕ, p.Prime ∧ ¬ f.map (Int.castRingHom (ZMod p)) ∣
      ∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i

/-- The remaining odd degrees above the binary gap. -/
def H2 : Prop :=
  ∀ n d r s : ℕ, 1024 ≤ n → n = 2^(r+1)+s → 5 ≤ s → Odd s → s < 2^(r+1) →
    Odd d → 1437*n < 2986*d → d ≤ n/2 → 2^r < d → 2^r+3 ≤ d →
    ∀ A : ℤ[X], A.natDegree < d →
    (∀ i : ℕ, 2*i+n < 3*d → (¬ 2 ∣ A.coeff i ↔ ∃ j : ℕ, d-i = 2^j)) →
    let f := X^d + 2*A
    (∀ i < d, (f.coeff i).natAbs < d.choose i * 16^(d-i)) →
    0 < f.coeff 0 → f.coeff 0 ∣ (n.centralBinom:ℤ)^2 →
    (∀ p : ℕ, p.Prime → p%4 = 1 → n < p → p ≤ 2*n →
      n-p/2 ≤ d ∧ (¬ (p:ℤ) ∣ f.coeff (n-p/2)) ∧
      ∀ i, i < n-p/2 → (p:ℤ)^2 ∣ f.coeff i) →
    ∀ D : (ZMod 16)[X], D.natDegree < n-d →
    (∀ i < n, (((n-i).centralBinom^2 / 4 : ℕ) : ZMod 16) =
      (X^d*D-X^(n-2*d)*(A.map (Int.castRingHom (ZMod 16)))^2 +
        2*(A.map (Int.castRingHom (ZMod 16)))*D).coeff i) →
    ∃ p : ℕ, p.Prime ∧ ¬ f.map (Int.castRingHom (ZMod p)) ∣
      ∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i


theorem main : H1 → H2 → OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R2.H4 := by
  intro first rest n odd hn f hf od near size gap box pos c primes
  let d := f.natDegree
  have df : f.natDegree = d := rfl
  rw [df] at od near size gap box primes
  let F := ∑ i ∈ range (n+1), C (((n-i).centralBinom:ℤ)^2) * X^i
  by_cases div : f ∣ F
  case neg =>
    obtain ⟨p,hp,no⟩ := missing_prime f F hf div
    refine ⟨p,hp,?_⟩
    simpa [F,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow] using no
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
  have sep := gap (r+1) h
  have pow : 2^(r+1) = 2*2^r := pow_succ' ..
  have even : 2 ∣ 2^r := dvd_pow_self 2 (by omega)
  have parity := Nat.odd_iff.mp od
  have odd' := Nat.odd_iff.mp odd
  have above : 2^r < d := by omega
  have os : Odd s := Nat.odd_iff.mpr (by omega)
  have low : 5 ≤ s := by
    by_contra! less
    have sn : s = 3 := by omega
    have e3 : n = 2*(2^r)+3 := by omega
    have no := no_odd_three_integral r _ (by omega) rfl f hf (by omega)
    dsimp only [F] at div
    rw [e3] at div
    exact no div
  obtain ⟨A,W,V,hA,da,w,eq,D,dD,red⟩ := lift_mod64 n d (by omega) (by omega) f hf df div
  have extra := pivot_degree n d (by omega) W A V w eq
  have bound (i : ℕ) (hi : i < d) := (box i hi).2
  rw [hA] at bound pos c primes ⊢
  rcases (show d = 2^r+1 ∨ 2^r+3 ≤ d by omega) with single|other
  · exact first n d r s hn ns low os sh od near size above single A da extra bound pos c primes D dD red
  · exact rest n d r s hn ns low os sh od near size above other A da extra bound pos c primes D dD red

end OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R2_H4_R1
