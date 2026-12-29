import OMAReductions.R_OeisA115257_conjecture_R1_H1_R1_H2_R2
import Mathlib

-- Reduction OeisA115257.conjecture.R1.H1.R1.H2.R2.H2.R1 of step OeisA115257.conjecture.R1.H1.R1.H2.R2.H2
-- Credit: @dchaplinsky

namespace OMA.R_OeisA115257_conjecture_R1_H1_R1_H2_R2_H2_R1

open Polynomial OeisA115257 Finset OMA.R_OeisA115257_conjecture_R1
open OMA.R_OeisA115257_conjecture_R1_H1_R1_H2_R2
open scoped Classical

-- Source: https://oeis.org/A115257 (Zhi-Wei Sun)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/17075
-- Credit: @LDJAI for A115257Lift, BinomialPowerTwo and A115257Valuation.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/113305
-- Credit: @Alewawa for the binary degree gap.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386068
-- Credit: @dchaplinsky for the lift and the binary coefficient pattern.
-- Offset two requires a further lift. The two comparisons in
-- final_contradiction_two recover opposite parities for the same coefficient.
open BinomialPowerTwo A115257Lift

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

open BinomialPowerTwo

private lemma cancel_two_X (k : ℕ) (u : ℤ[X]) (h : X^k ∣ 2*u) : X^k ∣ u := by
  rw [X_pow_dvd_iff] at h ⊢
  intro i hi
  have t := h i hi
  rw [← C_ofNat (R := ℤ) 2, coeff_C_mul] at t
  exact (mul_eq_zero.mp t).resolve_left (by decide)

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

private lemma vanishing_two (h : ℕ) (hh : 8 ≤ h) (he : Even h)
    (ρ : ℤ[X] →+* (ZMod 2)[X]) (x : ρ X = X)
    (ker : ∀ F, ρ F = 0 ↔ (2:ℤ[X]) ∣ F)
    (surj : Function.Surjective ρ)
    (P D M Y : ℤ[X])
    (eq : X^2*P^2 + X^h*M + 4*Y = 2*(1+P)*D) :
    X^h ∣ ρ D := by
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have four : (4 : (ZMod 2)[X]) = 0 := by
    rw [show (4 : (ZMod 2)[X]) = 2*2 by norm_num,ch,zero_mul]
  have low : X^h ∣ X^2*(ρ P)^2 := by
    have e := congrArg ρ eq
    simp only [_root_.map_add,_root_.map_mul,_root_.map_pow,map_ofNat,x,ch,four,
      zero_mul,add_zero] at e
    exact ⟨-ρ M, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left e⟩
  have half : X^(h/2-1) ∣ ρ P := by
    rw [X_pow_dvd_iff] at low ⊢
    intro i hi
    have t := low (2*i+2) (by omega)
    rw [coeff_X_pow_mul,square_coeff_even] at t
    exact t
  obtain ⟨U',eU'⟩ := half
  obtain ⟨U,rfl⟩ := surj U'
  have lift : (2:ℤ[X]) ∣ P - X^(h/2-1)*U := by
    rw [← ker,map_sub,_root_.map_mul,_root_.map_pow,x,eU',sub_self]
  obtain ⟨V,eV⟩ := lift
  have pe : P = X^(h/2-1)*U + 2*V := by linear_combination eV
  have even : h = 2*(h/2) := by rw [even_iff_two_dvd] at he; omega
  have sq : X^2*P^2 = X^h * U^2 + 4 * X^2 * (X^(h/2-1)*U*V+V^2) := by
    rw [pe,show (X:ℤ[X])^h = X^2*(X^(h/2-1))^2 by rw [←pow_mul,←pow_add];congr 1;omega]
    ring
  rw [sq] at eq
  have dd : X^h ∣ (1+P)*D - 2*(Y+X^2*(X^(h/2-1)*U*V+V^2)) := by
    apply cancel_two_X
    exact ⟨U^2+M, by linear_combination -eq⟩
  obtain ⟨Z,ez⟩ := dd
  have dv : X^h ∣ (1+ρ P)*ρ D := by
    have e := congrArg ρ ez
    simp only [_root_.map_sub,_root_.map_add,_root_.map_mul,_root_.map_pow,
      map_ofNat,_root_.map_one,x,ch,zero_mul,sub_zero] at e
    exact ⟨_,e⟩
  have xp : X ∣ ρ P := dvd_trans (dvd_pow_self _ (by omega : h/2-1 ≠ 0)) ⟨_,eU'⟩
  have cp : IsCoprime X (1+ρ P) :=
    prime_X.irreducible.coprime_iff_not_dvd.mpr fun bad =>
      prime_X.not_isUnit (isUnit_of_dvd_one ((dvd_add_left xp).mp bad))
  exact cp.pow_left.dvd_of_dvd_mul_left dv

set_option maxHeartbeats 800000 in
private lemma lift_two (h : ℕ) (hh : 8 ≤ h) (he : Even h)
    (ρ : ℤ[X] →+* (ZMod 2)[X]) (x : ρ X = X)
    (ker : ∀ F, ρ F = 0 ↔ (2:ℤ[X]) ∣ F)
    (surj : Function.Surjective ρ)
    (deg : ∀ F, (ρ F).natDegree ≤ F.natDegree)
    (U D H G B Y K R : ℤ[X]) (du : U.natDegree < h) (dh : H.natDegree < h)
    (hs : H^2 = X^h * (G+2*B))
    (y : Y = 1+X+X^2*G+2*K+X^h*R)
    (eq : X^2*U^2 + X^h*(X^2*G-D-2*(1+X)*(1+U)) + 4*Y = 2*(1+U)*D) :
    ∃ E V : ℤ[X], U = H+2*E ∧ D = 2*V := by
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have four : (4 : (ZMod 2)[X]) = 0 := by
    rw [show (4 : (ZMod 2)[X]) = 2*2 by norm_num,ch,zero_mul]
  have low := vanishing_two h hh he ρ x ker surj U D _ _ eq
  have e := congrArg ρ eq
  have s := congrArg ρ hs
  simp only [_root_.map_add,_root_.map_mul,_root_.map_pow,_root_.map_sub,map_ofNat,
    _root_.map_one,x,ch,four,zero_mul,add_zero,sub_zero] at e s
  have second : X^2*(ρ (U-H))^2 = X^h * ρ D := by
    rw [_root_.map_sub,sub_sq, ch,zero_mul,zero_mul,sub_zero,s]
    linear_combination e
  have lowU : X^(h-1) ∣ ρ (U-H) := by
    have d : X^(2*h) ∣ X^2*(ρ (U-H))^2 := by
      rw [second,two_mul,pow_add]
      exact mul_dvd_mul (dvd_refl _) low
    rw [X_pow_dvd_iff] at d ⊢
    intro i hi
    have t := d (2*i+2) (by omega)
    rwa [coeff_X_pow_mul,square_coeff_even] at t
  obtain ⟨Z',eZ'⟩ := lowU
  obtain ⟨Z,rfl⟩ := surj Z'
  have zz : (X:ℤ[X])^2*(X^(h-1))^2 = X^h*X^h := by
    rw [←pow_mul,←pow_add,←pow_add];congr 1;omega
  have dZ : ρ D = X^h*(ρ Z)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero h X_ne_zero)
    have z := congrArg ρ zz
    simp only [_root_.map_mul,_root_.map_pow,x] at z
    rw [← second,eZ',mul_pow,←mul_assoc,z,mul_assoc]
  have lU : (2:ℤ[X]) ∣ U-H-X^(h-1)*Z := by
    rw [← ker,map_sub,eZ',_root_.map_mul,_root_.map_pow,x,sub_self]
  have lD : (2:ℤ[X]) ∣ D-X^h*Z^2 := by
    rw [← ker,map_sub,dZ,_root_.map_mul,_root_.map_pow,_root_.map_pow,x,sub_self]
  obtain ⟨E,eE⟩ := lU
  obtain ⟨V,eV⟩ := lD
  have u : U = H+X^(h-1)*Z+2*E := by linear_combination eE
  have d : D = X^h*Z^2+2*V := by linear_combination eV
  have cc : (X:ℤ[X])^2*X^(h-1) = X^h*X := by
    rw [← pow_add,← pow_succ];congr 1;omega
  have sq : X^2*U^2 = X^h*(X^2*(G+2*B)+X^h*Z^2+2*X*H*Z) +
      4*X^2*((H+X^(h-1)*Z)*E+E^2) := by
    rw [u]
    linear_combination X^2*hs + Z^2*zz + 2*H*Z*cc
  rw [sq,d] at eq
  let M := X^2*(G+B)-V-(1+X)*(1+U)+X*H*Z-(1+U)*Z^2
  let N := (1+U)*V-Y-X^2*((H+X^(h-1)*Z)*E+E^2)
  have lift : X^h*M = 2*N := by
    apply mul_left_cancel₀ (by norm_num : (2:ℤ[X]) ≠ 0)
    dsimp only [M,N]
    linear_combination eq
  have m : ρ M = 0 := by
    have e' := congrArg ρ lift
    rw [_root_.map_mul,_root_.map_pow,x,_root_.map_mul,map_ofNat,ch,zero_mul] at e'
    exact (mul_eq_zero.mp e').resolve_left (pow_ne_zero h X_ne_zero)
  have n : (ρ N).coeff 0 = 0 := by
    obtain ⟨W,w⟩ := cancel_two_X h N ⟨M,lift.symm⟩
    rw [w,_root_.map_mul,_root_.map_pow,x,coeff_X_pow_mul',if_neg (by omega)]
  have uh : (ρ U).coeff 0 = 0 := by
    have t := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) s
    rw [coeff_zero_eq_eval_zero,eval_pow,coeff_zero_eq_eval_zero,eval_mul,eval_pow,eval_X,
      zero_pow (by omega : h ≠ 0),zero_mul,pow_eq_zero_iff (by decide : 2 ≠ 0),
      ← coeff_zero_eq_eval_zero] at t
    rw [u,_root_.map_add,_root_.map_add,_root_.map_mul,_root_.map_pow,x,
      _root_.map_mul,map_ofNat,ch,zero_mul, add_zero,coeff_add,t,coeff_X_pow_mul',
      if_neg (by omega : ¬ h-1 ≤ 0),zero_add]
  have z0 : (ρ Z).coeff 0 = 0 := by
    have c := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) m
    rw [coeff_zero_eq_eval_zero] at uh ⊢
    simp only [N,M,y,_root_.map_add,_root_.map_sub,_root_.map_mul,_root_.map_pow,
      _root_.map_one,map_ofNat,ch,x,coeff_zero_eq_eval_zero,eval_add,eval_sub,eval_mul,
      eval_pow,eval_one,eval_zero,eval_X,uh,zero_pow (by omega : h ≠ 0),
      zero_pow (by decide : 2 ≠ 0),zero_mul,one_mul,add_zero,sub_zero] at c n
    apply (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
    have ch₀ : (2 : ZMod 2) = 0 := by decide
    linear_combination -c - n - ch₀
  have zero : ρ (U-H) = 0 := by
    have small : (ρ (U-H)).natDegree < h :=
      lt_of_le_of_lt (deg _) (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt du dh))
    ext i
    rw [coeff_zero]
    rcases lt_or_ge i h with lt|ge
    · rw [eZ',coeff_X_pow_mul',show i-(h-1) = 0 by omega,z0,ite_self]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [zero,zero_pow (by decide : 2 ≠ 0),mul_zero,eq_comm] at second
  have d0 := (mul_eq_zero.mp second).resolve_left (pow_ne_zero h X_ne_zero)
  obtain ⟨E',eE'⟩ := (ker _).mp zero
  obtain ⟨V',eV'⟩ := (ker _).mp d0
  exact ⟨E',V',by linear_combination eE',eV'⟩

private lemma middle_bit (m : ℕ) (hm : 2 ≤ m)
    (H G B E R L : (ZMod 2)[X])
    (dG : X^(4*m) ∣ G) (dH : X^(6*m) ∣ H) (dB : X^(4*m) ∣ B)
    (cb : B.coeff (6*m-2) = 1)
    (eq : X^(8*m)*L = 1+X+X^2*G+X^(8*m)*R+X^2*(E^2+H*E)-
      (1+H)*(X^2*(G+B))+(1+X)*(1+H)^2) :
    X^(2*m) ∣ E ∧ E.coeff (3*m-1) = 1 := by
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have hh (P : (ZMod 2)[X]) (dp : X^(4*m) ∣ P) : X^(8*m) ∣ H*P := by
    have a := mul_dvd_mul dH dp
    rw [←pow_add] at a
    exact (pow_dvd_pow X (by omega)).trans a
  have eqb : X^(8*m) ∣ X^2*(B-E^2-H*E) := by
    have e : X^2*(B-E^2-H*E) = X^(8*m)*(R-L)-X^2*(H*(G+B)) +
        (1+X)*(H*H) + 2*((1+X)*(1+H)) := by
      linear_combination eq
    rw [e,ch,zero_mul,add_zero]
    exact dvd_add (dvd_sub (dvd_mul_right ..)
      (dvd_mul_of_dvd_right (hh _ (dvd_add dG dB)) _))
      (dvd_mul_of_dvd_right (hh _ ((pow_dvd_pow X (by omega)).trans dH)) _)
  have short : X^(4*m) ∣ B-E^2-H*E := by
    rw [X_pow_dvd_iff] at eqb ⊢
    intro i hi
    have c := eqb (i+2) (by omega)
    rwa [coeff_X_pow_mul] at c
  have es : X^(4*m) ∣ E^2 := by
    rw [show E^2 = (B-H*E)-(B-E^2-H*E) by ring]
    exact dvd_sub (dvd_sub dB (dvd_mul_of_dvd_left ((pow_dvd_pow X (by omega)).trans dH) _)) short
  have low : X^(2*m) ∣ E := by
    rw [X_pow_dvd_iff] at es ⊢
    intro i hi
    rw [←square_coeff_even,es _ (by omega)]
  have he : X^(8*m) ∣ H*E := by
    have d := mul_dvd_mul dH low
    rwa [←pow_add,show 6*m+2*m=8*m by omega] at d
  have c := X_pow_dvd_iff.mp eqb (6*m-2+2) (by omega)
  rw [coeff_X_pow_mul,coeff_sub,coeff_sub,cb,X_pow_dvd_iff.mp he _ (by omega),
    show 6*m-2=2*(3*m-1) by omega,square_coeff_even,sub_zero,sub_eq_zero] at c
  exact ⟨low,c.symm⟩

private lemma second_lift_two (h : ℕ) (A H E G B Y V : ℤ[X])
    (hs : H^2 = X^h * (G+2*B))
    (eq : X^2*(H+2*E)^2 + X^h*(X^2*G-2*V-2*(1+X)*A) + 4*Y = 2*A*(2*V)) :
    ∃ L : ℤ[X], (X^h+2*A)*L = Y+X^2*(E^2+H*E)-A*(X^2*(G+B))+(1+X)*A^2 := by
  have e : X^h * (X^2*(G+B)-V-(1+X)*A) = 2*(A*V-Y-X^2*(E^2+H*E)) := by
    apply mul_left_cancel₀ (by norm_num : (2:ℤ[X]) ≠ 0)
    linear_combination eq - X^2*hs
  obtain ⟨L,le⟩ := cancel_two_X h _ ⟨_,e.symm⟩
  have v : X^2*(G+B)-V-(1+X)*A = 2*L := by
    apply mul_left_cancel₀ (pow_ne_zero h X_ne_zero)
    linear_combination e + 2*le
  exact ⟨-L,by linear_combination le + A*v⟩

open BinomialPowerTwo

-- Modulo two, only the leading monomial of H can contribute to
-- the coefficient of degree 9m+1 in the product X²HE.
private lemma high_comparison_two (m : ℕ) (hm : 2 ≤ m) (me : Even m)
    (H E P Y L T : (ZMod 2)[X])
    (eH : H = X^(6*m)+X^(7*m)*T)
    (dp : X^(4*m+2) ∣ P) (np : P.natDegree ≤ 8*m)
    (y2 : Y.coeff (8*m+(m+1)) = 0)
    (eq : X^(8*m)*L = Y+X^2*(E^2+H*E)-(1+H)*P+(1+X)*(1+H)^2)
    (de : X^(2*m) ∣ E) (ce : E.coeff (3*m-1) = 1) :
    L.coeff (m+1) = 1 := by
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have dh : X^(6*m) ∣ H := by
    rw [eH]
    exact dvd_add dvd_rfl (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
  let R := X^(7*m+2)*T*E - H*P + (1+X)*H^2
  have dr : X^(9*m+2) ∣ R := by
    have dte := mul_dvd_mul (dvd_mul_right ((X : (ZMod 2)[X])^(7*m+2)) T) de
    have dhp := mul_dvd_mul dh dp
    have dhh := mul_dvd_mul dh dh
    rw [← pow_add] at dte dhp dhh
    rw [← pow_two H] at dhh
    exact dvd_add (dvd_sub ((pow_dvd_pow _ (by omega)).trans dte)
      ((pow_dvd_pow _ (by omega)).trans dhp))
      (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans dhh) _)
  have rearr : X^(8*m)*L =
      Y+X^2*E^2-P+(1+X)+X^(6*m+2)*E+R := by
    rw [eq, add_sq, ch, zero_mul, zero_mul, add_zero]
    dsimp only [R]
    rw [eH,pow_add X (6*m) 2,pow_add X (7*m) 2]
    ring
  have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff (8*m+(m+1))) rearr
  have z : ¬ 2 ∣ 8*m+(m+1)-2 := by rw [even_iff_two_dvd] at me; omega
  simp only [coeff_add,coeff_sub,coeff_X_pow_mul',if_pos (by omega : 8*m ≤ 8*m+(m+1)),
    if_pos (by omega : 2 ≤ 8*m+(m+1)), if_pos (by omega : 6*m+2 ≤ 8*m+(m+1)),
    show 8*m+(m+1)-8*m = m+1 by omega, show 8*m+(m+1)-(6*m+2) = 3*m-1 by omega,
    ce, y2, square_coeff_odd _ _ z, coeff_eq_zero_of_natDegree_lt
      (show P.natDegree < 8*m+(m+1) by omega), X_pow_dvd_iff.mp dr _ (by omega : 8*m+(m+1) < 9*m+2),
    coeff_X,coeff_one,if_neg (by omega : 8*m+(m+1) ≠ 0),if_neg (by omega : 1 ≠ 8*m+(m+1)),
    zero_add,add_zero,sub_zero] at hc
  exact hc

-- In the low coefficients E is even, so A is one modulo four.
private lemma low_comparison_two (m : ℕ) (hm : 2 ≤ m)
    (A H E P Y L T : ℤ[X]) (eA : A = 1+(H+2*E))
    (eH : H = X^(6*m)+X^(7*m)*T)
    (dp : X^(4*m+2) ∣ P) (y1 : 4 ∣ Y.coeff (m+1))
    (eq : (X^(8*m)+2*A)*L = Y+X^2*(E^2+H*E)-A*P+(1+X)*A^2)
    (de : X^(2*m) ∣ E.map (Int.castRingHom (ZMod 2))) :
    2 ∣ L.coeff (m+1) := by
  obtain ⟨Q',eq'⟩ := de
  obtain ⟨Q,rfl⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod 2))
    (ZMod.ringHom_surjective _) Q'
  have lift : C (2 : ℤ) ∣ E - X^(2*m)*Q := by
    rw [← mod2_zero_iff, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow,Polynomial.map_X,eq',sub_self]
  obtain ⟨V,hv⟩ := lift
  rw [map_ofNat] at hv
  have dev : X^(2*m) ∣ E-2*V := ⟨Q, by linear_combination hv⟩
  have dh : X^(2*m) ∣ H := by
    rw [eH]
    exact dvd_add (pow_dvd_pow _ (by omega)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
  have da : X^(2*m) ∣ A-(1+4*V) := by
    rw [show A-(1+4*V) = H + 2*(E-2*V) by rw [eA]; ring]
    exact dvd_add dh (dvd_mul_of_dvd_right dev _)
  have ds (p q : ℤ[X]) (hd : X^(2*m) ∣ p-q) : X^(2*m) ∣ p^2-q^2 := by
    rw [sq_sub_sq]
    exact dvd_mul_of_dvd_right hd _
  let R := -2*V*L + X^2*V^2 + (1+X)*(2*V+4*V^2)
  have dz : X^(2*m) ∣ 2*L-Y-(1+X)-4*R := by
    have idn : 2*L-Y-(1+X)-4*R =
        -(X^(8*m)*L)-2*(A-(1+4*V))*L + X^2*(E^2-(2*V)^2+H*E)
          - A*P + (1+X)*(A^2-(1+4*V)^2) := by
      dsimp only [R]
      linear_combination eq
    rw [idn]
    exact dvd_add (dvd_sub (dvd_add (dvd_sub
      (dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right da _) _))
      (dvd_mul_of_dvd_right (dvd_add (ds _ _ dev) (dvd_mul_of_dvd_left dh _)) _))
      (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans dp) _))
      (dvd_mul_of_dvd_right (ds _ _ da) _)
  have hc := X_pow_dvd_iff.mp dz (m+1) (by omega)
  simp only [coeff_sub,coeff_add,coeff_ofNat_mul,coeff_one,coeff_X,
    if_neg (by omega : m+1 ≠ 0),if_neg (by omega : 1 ≠ m+1), add_zero] at hc
  omega

theorem final_contradiction_two (m : ℕ) (hm : 2 ≤ m) (me : Even m)
    (A H E P Y L T : ℤ[X]) (eA : A = 1+(H+2*E))
    (eH : H = X^(6*m)+X^(7*m)*T)
    (dp : X^(4*m+2) ∣ P) (np : P.natDegree ≤ 8*m)
    (y1 : 4 ∣ Y.coeff (m+1)) (y2 : 2 ∣ Y.coeff (8*m+(m+1)))
    (eq : (X^(8*m)+2*A)*L = Y+X^2*(E^2+H*E)-A*P+(1+X)*A^2)
    (de : X^(2*m) ∣ E.map (Int.castRingHom (ZMod 2)))
    (ce : (E.map (Int.castRingHom (ZMod 2))).coeff (3*m-1) = 1) :
    False := by
  have lo := low_comparison_two m hm A H E P Y L T eA eH dp y1 eq de
  let ρ := Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
  have x : ρ X = X := Polynomial.map_X _
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have dpr : X^(4*m+2) ∣ ρ P := by
    obtain ⟨R,hr⟩ := dp
    exact ⟨ρ R, by rw [hr,_root_.map_mul,_root_.map_pow,x]⟩
  have npr : (ρ P).natDegree ≤ 8*m := natDegree_map_le.trans np
  have cz (F : ℤ[X]) (i : ℕ) (h : 2 ∣ F.coeff i) : (ρ F).coeff i = 0 := by
    change (F.map (Int.castRingHom (ZMod 2))).coeff i = 0
    rw [coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  have red := congrArg ρ eq
  have redA := congrArg ρ eA
  have redH := congrArg ρ eH
  simp only [_root_.map_add,_root_.map_mul,_root_.map_pow,_root_.map_sub,
    _root_.map_one,map_ofNat,x,ch,zero_mul,add_zero] at red redA redH
  rw [redA] at red
  have hi := high_comparison_two m hm me (ρ H) (ρ E) (ρ P) (ρ Y) (ρ L) (ρ T)
    redH dpr npr (cz _ _ y2) red de ce
  exact zero_ne_one ((cz _ _ lo).symm.trans hi)

set_option maxHeartbeats 1000000 in
theorem mixed_two (m : ℕ) (hm : 2 ≤ m) (me : Even m)
    (H G B A C' Y K R T : ℤ[X]) (da : A.natDegree < 8*m) (dh : H.natDegree < 8*m)
    (hs : H^2 = X^(8*m) * (G+2*B))
    (dG : X^(4*m) ∣ G) (dH : X^(6*m) ∣ H) (dB : X^(4*m) ∣ B)
    (eH : H = X^(6*m)+X^(7*m)*T)
    (cb : B.coeff (6*m-2) = 1) (nb : B.natDegree ≤ 8*m-2) (ng : G.natDegree ≤ 8*m-2)
    (y : Y = 1+X+X^2*G+2*K+X^(8*m)*R)
    (y1 : 4 ∣ Y.coeff (m+1)) (y2 : 2 ∣ Y.coeff (8*m+(m+1)))
    (eq : X^(8*m)*C' - X^2*A^2 + 2*A*C' =
          X^2 + X^(2*(8*m))*(1+X) + X^(8*m+2)*(1+G)+4*Y) : False := by
  let ρ := Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
  have x : ρ X = X := Polynomial.map_X _
  have ker (p : ℤ[X]) : ρ p = 0 ↔ (2:ℤ[X]) ∣ p := by
    rw [← C_ofNat (R := ℤ) 2]
    exact mod2_zero_iff p
  have surj : Function.Surjective ρ :=
    Polynomial.map_surjective (Int.castRingHom (ZMod 2)) (ZMod.ringHom_surjective _)
  have deg (p : ℤ[X]) : (ρ p).natDegree ≤ p.natDegree := natDegree_map_le
  have du : (A-1).natDegree < 8*m := by
    apply lt_of_le_of_lt (natDegree_sub_le ..)
    rw [natDegree_one]
    omega
  let D := C'-(X^2+X^(8*m)*(1+X))
  have first : X^2*(A-1)^2 + X^(8*m)*(X^2*G-D-2*(1+X)*(1+(A-1))) + 4*Y =
      2*(1+(A-1))*D := by
    dsimp only [D]
    rw [two_mul (8*m),pow_add X (8*m) (8*m),pow_add X (8*m) 2] at eq
    linear_combination -eq
  obtain ⟨E,V,u,v⟩ := lift_two (8*m) (by omega) (even_iff_two_dvd.mpr (by omega))
    ρ x ker surj deg _ D H G B Y K R du dh hs y first
  have eA : A = 1+(H+2*E) := by linear_combination u
  rw [u,v,← eA] at first
  obtain ⟨L,le⟩ := second_lift_two (8*m) A H E G B Y V hs first
  have lift (k : ℕ) (F : ℤ[X]) (a : X^k ∣ F) : X^k ∣ ρ F := by
    obtain ⟨Z,z⟩ := a
    exact ⟨ρ Z,by rw [z,_root_.map_mul,_root_.map_pow,x]⟩
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have red := congrArg ρ le
  simp only [eA,y,_root_.map_add,_root_.map_mul,_root_.map_pow,_root_.map_sub,
    _root_.map_one,map_ofNat,x,ch,zero_mul,add_zero] at red
  have bit : (ρ B).coeff (6*m-2) = 1 := by
    change (B.map (Int.castRingHom (ZMod 2))).coeff (6*m-2) = 1
    rw [coeff_map,cb,_root_.map_one]
  obtain ⟨de,ce⟩ := middle_bit m hm _ _ _ (ρ E) (ρ R) (ρ L)
    (lift _ _ dG) (lift _ _ dH) (lift _ _ dB) bit red
  have dp : X^(4*m+2) ∣ (X:ℤ[X])^2*(G+B) := by
    rw [add_comm,pow_add]
    exact mul_dvd_mul dvd_rfl (dvd_add dG dB)
  have np : ((X:ℤ[X])^2*(G+B)).natDegree ≤ 8*m := by
    apply natDegree_mul_le.trans
    have := natDegree_add_le G B
    rw [natDegree_X_pow]
    omega
  exact final_contradiction_two m hm me A H E _ Y L T eA eH dp np y1 y2 le de ce

theorem no_middle_two_integral (r h : ℕ) (hr : 4 ≤ r) (eh : h = 2^r)
    (f : ℤ[X]) (hf : f.Monic) (df : f.natDegree = h) :
    ¬ f ∣ ∑ i ∈ range (2*h+2+1), C (((2*h+2-i).centralBinom:ℤ)^2) * X^i := by
  have hh : 16 ≤ h := eh.symm ▸ (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
  have sixteen : 16 ∣ h := by rw [eh]; exact pow_dvd_pow 2 (show 4 ≤ r by omega)
  let a (j : ℕ) := (j.centralBinom:ℤ)^2
  let F := ∑ i ∈ range (2*h+2+1), C (a (2*h+2-i)) * X^i
  have fm : F.Monic := monic_revInt a _ (by decide)
  have degree : F.natDegree = 2*h+2 := natDegree_revInt a _ (by decide)
  rintro ⟨g,fg⟩
  change F = f*g at fg
  have hg : g.Monic := by
    have e := fm.leadingCoeff
    rw [fg,leadingCoeff_mul,hf.leadingCoeff,one_mul] at e
    exact e
  have dg : g.natDegree = h+2 := by
    rw [fg,natDegree_mul hf.ne_zero hg.ne_zero] at degree
    omega
  obtain ⟨W,ew,w⟩ := central_shape (2*h+2) F rfl
  obtain ⟨G,H,B,j,s,dg',dh,db,small,⟨T,ht⟩,cb,nb⟩ := dyadic_two r h hr eh
  obtain ⟨Y,K,R,form,y,y1,y2⟩ := pattern_two r h hr eh G j W w
  obtain ⟨A,D,_,da,_,shape⟩ := general_shape h 2 (by omega) f g W hf hg df dg (fg.symm.trans ew)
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
  change 4 ∣ Y.coeff (m+1) at y1
  change 2 ∣ Y.coeff (h+(m+1)) at y2
  rw [hm] at s da small nb ng y y2 final
  exact mixed_two m m2 me H G B A D Y K R T da small s dg' dh db ht cb nb ng y y1 y2 final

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

theorem small_factor_two (h s d : ℕ) (dh : d < h) (ds : d ≤ s)
    (W A D : ℤ[X]) (low : ∀ i < s, 4 ∣ W.coeff i)
    (odd : ¬ 2 ∣ W.coeff s)
    (eq : W = X^d*D-X^(2*h+s-2*d)*A^2+2*A*D) :
    ∀ i : ℕ, i+s < 2*d → 2 ∣ A.coeff i := by
  have coeff (i : ℕ) (hi : i ≤ s) :
      W.coeff i = (if d ≤ i then D.coeff (i-d) else 0) + 2*(A*D).coeff i := by
    rw [eq, mul_assoc 2 A D, coeff_add, coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul',
      coeff_ofNat_mul, if_neg (by omega : ¬2*h+s-2*d ≤ i), sub_zero]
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
    have h₂ := low (i+d) (by omega)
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

private lemma first_binary (r s : ℕ) (bound : s < 2^(r+1)) (W : ℤ[X])
    (w : ∀ i, 4*W.coeff i =
      if i < 2^(r+1)+s then ((2^(r+1)+s-i).centralBinom:ℤ)^2 else 0) :
    (∀ i < s, 4 ∣ W.coeff i) ∧ ¬ 2 ∣ W.coeff s := by
  have hp : 0 < 2^(r+1) := by positivity
  constructor
  · intro i hi
    have wi := w i
    rw [if_pos (by omega : i < 2^(r+1)+s),
       show 2^(r+1)+s-i = 2^(r+1)+(s-i) by omega] at wi
    have h := pattern_shifted (r+1) (s-i) _ (by omega) (by omega) wi
    split at h <;> omega
  · have wi := w s
    rw [if_pos (by omega : s < 2^(r+1)+s),Nat.add_sub_cancel] at wi
    have h := pattern_residue _ _ hp wi
    rw [(A115257Valuation.digit_sum_eq_one_iff _).mpr ⟨r+1,rfl⟩, if_pos rfl] at h
    omega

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

theorem degree_candidate (d : ℕ) (A : ℤ[X]) (da : A.natDegree < d) :
    (X^d+2*A).Monic ∧ (X^d+2*A).natDegree = d := by
  have sm : (2*A).natDegree < d := by
    refine lt_of_le_of_lt (natDegree_mul_le ..) ?_
    rw [← C_ofNat (R := ℤ) 2,natDegree_C,zero_add]
    exact da
  have lt : (2*A).natDegree < (X^d:ℤ[X]).natDegree := by rwa [natDegree_X_pow]
  exact ⟨(monic_X_pow d).add_of_left (degree_lt_degree lt),
    (natDegree_add_eq_left_of_natDegree_lt lt).trans (natDegree_X_pow d)⟩

/-- Below half the leading power, additional coefficients vanish modulo four. -/
def H1 : Prop :=
  ∀ n d r s : ℕ, 1024 ≤ n → n = 2^(r+1)+s → 3 ≤ s → s < 2^(r+1) →
    Even d → 4 ≤ d → d ≤ n/2 → d < 2^r → d ≤ s →
    ∀ A : ℤ[X], A.natDegree < d →
    (∀ i : ℕ, i+s < 2*d → 2 ∣ A.coeff i) →
    let f := X^d + 2*A
    (∀ i < d, (f.coeff i).natAbs < d.choose i * 16^(d-i)) →
    0 < f.coeff 0 → f.coeff 0 ∣ (n.centralBinom:ℤ)^2 →
    ∀ D : (ZMod 16)[X], D.natDegree < n-d →
    (∀ i < n, (((n-i).centralBinom^2 / 4 : ℕ) : ZMod 16) =
      (X^d*D-X^(n-2*d)*(A.map (Int.castRingHom (ZMod 16)))^2 +
        2*(A.map (Int.castRingHom (ZMod 16)))*D).coeff i) →
    ∃ p : ℕ, p.Prime ∧ ¬ f.map (Int.castRingHom (ZMod p)) ∣
      ∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i

/-- Above the gap, the low coefficients modulo four encode powers of two. -/
def H2 : Prop :=
  ∀ n d r s : ℕ, 1024 ≤ n → n = 2^(r+1)+s → 3 ≤ s → s < 2^(r+1) →
    Even d → 4 ≤ d → d ≤ n/2 → 2^r ≤ d →
    ∀ A : ℤ[X], A.natDegree < d →
    (∀ i : ℕ, 2*i+n < 3*d → (¬ 2 ∣ A.coeff i ↔ ∃ j : ℕ, d-i = 2^j)) →
    let f := X^d + 2*A
    (∀ i < d, (f.coeff i).natAbs < d.choose i * 16^(d-i)) →
    0 < f.coeff 0 → f.coeff 0 ∣ (n.centralBinom:ℤ)^2 →
    ∀ D : (ZMod 16)[X], D.natDegree < n-d →
    (∀ i < n, (((n-i).centralBinom^2 / 4 : ℕ) : ZMod 16) =
      (X^d*D-X^(n-2*d)*(A.map (Int.castRingHom (ZMod 16)))^2 +
        2*(A.map (Int.castRingHom (ZMod 16)))*D).coeff i) →
    ∃ p : ℕ, p.Prime ∧ ¬ f.map (Int.castRingHom (ZMod p)) ∣
      ∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i


theorem main : H1 → H2 → OMA.R_OeisA115257_conjecture_R1_H1_R1_H2_R2.H2 := by
  intro small band n d hn np np1 even hd size gap A da f box pos c _ _ _
  let F := ∑ i ∈ range (n+1), C (((n-i).centralBinom:ℤ)^2) * X^i
  obtain ⟨hf,df⟩ := degree_candidate d A da
  change f.Monic at hf
  change f.natDegree = d at df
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
  have low : 3 ≤ s := by
    by_contra! less
    have se : s = 2 := by
      interval_cases s
      · exact (np ⟨r+1,by omega⟩).elim
      · exact (np1 ⟨r+1,by omega⟩).elim
      · rfl
    have e2 : n = 2*(2^r)+2 := ns.trans (by rw [se,pow_succ'])
    have split := gap (r+1) h
    rw [pow_succ'] at split
    have ev : Even (2^r) := even_iff_two_dvd.mpr (dvd_pow_self _ (by omega))
    have same : d = 2^r := by
      rw [even_iff_two_dvd] at ev even
      omega
    have no := no_middle_two_integral r _ (by omega) rfl f hf (df.trans same)
    dsimp only [F] at div
    rw [e2] at div
    exact no div
  obtain ⟨B,W,V,hB,db,w,eq,D,dD,red⟩ := lift_mod64 n d (by omega) (by omega) f hf df div
  rw [hB] at box pos c ⊢
  rcases lt_or_ge d (2^r) with lt|ge
  · have ds : d ≤ s := by
      have split := gap (r+1) h
      rw [pow_succ'] at split
      rw [pow_succ'] at ns
      omega
    have ws : ∀ i, 4*W.coeff i = if i < 2^(r+1)+s then ((2^(r+1)+s-i).centralBinom:ℤ)^2 else 0 := by
      rwa [← ns]
    obtain ⟨early,pivot⟩ := first_binary r s sh W ws
    rw [ns,pow_succ'] at eq
    have extra := small_factor_two (2^r) s d lt ds W B V early pivot eq
    exact small n d r s hn ns low sh even hd size lt ds B db extra box pos c D dD red
  · have extra := pivot_degree n d (by omega) W B V w eq
    exact band n d r s hn ns low sh even hd size ge B db extra box pos c D dD red

end OMA.R_OeisA115257_conjecture_R1_H1_R1_H2_R2_H2_R1
