import OMAReductions.R_OeisA115257_conjecture_R1_H2_R1
import Mathlib

-- Reduction OeisA115257.conjecture.R1.H2.R1.H1.R2 of step OeisA115257.conjecture.R1.H2.R1.H1
-- Credit: @dchaplinsky

namespace OMA.R_OeisA115257_conjecture_R1_H2_R1_H1_R2

open Polynomial OeisA115257 Finset OMA.R_OeisA115257_conjecture_R1
open scoped Classical

-- Source: https://oeis.org/A115257 (Zhi-Wei Sun)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/17075
-- Credit: @LDJAI for A115257Lift, BinomialPowerTwo, A115257Power,
-- A115257Valuation and odd_no_root in the root reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/28270
-- Credit: @Dolcruz for the separation into even and odd factor degrees.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385702
-- Credit: @dchaplinsky for the simultaneous estimates and the integral coefficient box.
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

open A115257Lift

theorem q_reciprocal (n : ℕ) (hn : 2 ≤ n) (F : ℤ[X]) (e :
    F = ∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i) :
    ∃ W : ℤ[X], F = X^(n-1)*(X+2) + 4*W ∧
      ∀ i, i < n-1 → 4*W.coeff i = (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) := by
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
  intro i hi
  have ci := c i
  rw [hw,coeff_C_mul,if_pos hi] at ci
  exact ci

theorem q_gap (d t i : ℕ) (lt : i < d) (lt' : i < t+1)
    (A D W : ℤ[X]) (w : W = X^d * D - X^t*(X+2)*A^2 + 2*A*D) :
    (2:ℤ) ∣ W.coeff i := by
  rw [w,show X^d * D - X^t*(X+2)*A^2 + 2*A*D =
    X^d * D - X^(t+1)*A^2 + 2*(A*D-X^t*A^2) by rw [pow_succ];ring,
    coeff_add,coeff_sub,coeff_X_pow_mul',coeff_X_pow_mul',if_neg lt.not_ge,
    if_neg lt'.not_ge,← C_ofNat (R:=ℤ) 2,coeff_C_mul,sub_zero,zero_add]
  exact dvd_mul_right _ _

theorem q_decompose (n d : ℕ) (pd : 0 < d) (size : 2*d < n)
    (f : ℤ[X]) (hf : f.Monic) (deg : f.natDegree = d)
    (div : f ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i) :
    ∃ A D W : ℤ[X], f = X^d+2*A ∧ A.natDegree < d ∧ D.natDegree ≤ n-d-1 ∧
      W = X^d * D - X^(n-1-2*d)*(X+2)*A^2 + 2*A*D ∧
      ∀ i, i < n-1 → 4*W.coeff i = (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) := by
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
  obtain ⟨W,ew,w⟩ := q_reciprocal n (by omega) F rfl
  have prod : f*g = X^(2*d+(n-1-2*d))*(X+2)+4*W := by
    rw [Nat.add_sub_of_le (by omega : 2*d ≤ n-1),← fg,ew]
  obtain ⟨A,D,eA,da,dd,eq⟩ := q_shape d (n-1-2*d) pd f g W hf hg deg dg prod
  exact ⟨A,D,W,eA,da,by omega,eq,w⟩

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

open A115257Lift
private lemma central_nat_div (q : Bool) (k : ℕ) :
    k.centralBinom^2 / (if q then k+1 else 1) =
      k.centralBinom * (if q then catalan k else k.centralBinom) := by
  cases q
  · simp [pow_two]
  · simp only [if_true]
    apply Nat.div_eq_of_eq_mul_left (by omega)
    rw [mul_assoc,mul_comm (catalan k),succ_mul_catalan_eq_centralBinom,pow_two]

private lemma family_data (q : Bool) (a : ℕ → ℤ)
    (ea : ∀ j, a j = ((j.centralBinom^2 / (if q then j+1 else 1) : ℕ) : ℤ)) :
    a 0 = 1 ∧ (∀ j, 0 < a j) ∧ (∀ j, 0 < j → 2 ∣ a j) ∧
    ∀ n : ℕ, (if q then polyQ n else polyP n) =
      ∑ k ∈ range (n+1), C (a k : ℚ) * X^k := by
  refine ⟨by rw [ea]; cases q <;> decide, ?_, ?_, ?_⟩
  · intro j
    rw [ea,central_nat_div]
    have hc := Nat.centralBinom_pos j
    have hc' : 0 < catalan j := by
      by_contra! h
      rw [← succ_mul_catalan_eq_centralBinom,show catalan j = 0 by omega,mul_zero] at hc
      omega
    split <;> positivity
  · intro j hj
    rw [ea,central_nat_div]
    exact_mod_cast dvd_mul_of_dvd_left (Nat.two_dvd_centralBinom_of_one_le hj)
      (if q then catalan j else j.centralBinom)
  · intro n
    cases q
    · simp [polyP,ea,pow_two]
    · simp only [if_true,polyQ]
      apply sum_congr rfl
      intro k _
      apply congrArg (fun x : ℚ => C x * X^k)
      rw [ea,central_nat_div]
      simp only [if_true]
      push_cast
      have cat : ((k:ℚ)+1) * (catalan k : ℚ) = k.centralBinom := by
        exact_mod_cast succ_mul_catalan_eq_centralBinom k
      apply (div_eq_iff (by positivity : 0 < (k:ℚ)+1).ne').mpr
      rw [mul_assoc,mul_comm (catalan k:ℚ),cat,pow_two]

theorem degree_family (q : Bool) (n : ℕ) :
    (if q then polyQ n else polyP n).natDegree = n := by
  let a (j : ℕ) := ((j.centralBinom^2 / (if q then j+1 else 1) : ℕ) : ℤ)
  obtain ⟨_,pa,_,formula⟩ := family_data q a (fun _ => rfl)
  rw [formula]
  exact natDegree_truncRat (fun j => (a j:ℚ)) n (by exact_mod_cast (pa n).ne')

theorem reverse_factor (p : ℤ[X]) (hp : p.Monic) (v g : ℚ[X])
    (hv : v.reverse = p.map (Int.castRingHom ℚ)) (h0 : v.coeff 0 ≠ 0) (hd : g ∣ v) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree = g.natDegree ∧ f ∣ p := by
  obtain ⟨d,rfl⟩ := hd
  have g0 : g.coeff 0 ≠ 0 := by
    intro e
    apply h0
    change constantCoeff (g*d) = 0
    rw [_root_.map_mul]
    change g.coeff 0 * d.coeff 0 = 0
    rw [e,zero_mul]
  have deg : g.reverse.natDegree = g.natDegree := by
    rw [reverse_natDegree,natTrailingDegree_eq_zero.mpr (Or.inr g0),Nat.sub_zero]
  rw [reverse_mul_of_domain] at hv
  have div : g.reverse ∣ p.map (algebraMap ℤ ℚ) := dvd_of_mul_right_eq _ hv
  have nz : g.reverse.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_dvd_ne_zero (hp.map _).ne_zero div)
  obtain ⟨f,eq⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hp div
  have mon : f.Monic := by
    apply monic_of_injective (IsFractionRing.injective ℤ ℚ)
    have e := congrArg leadingCoeff eq
    rw [leadingCoeff_mul,leadingCoeff_C] at e
    exact mul_right_cancel₀ nz (e.trans (one_mul _).symm)
  refine ⟨f,mon,?_,?_⟩
  · have size := congrArg natDegree eq
    rw [natDegree_mul_C nz,mon.natDegree_map,deg] at size
    exact size
  · apply hp.dvd_of_fraction_map_dvd_fraction_map (K := ℚ) mon
    exact dvd_trans (dvd_of_mul_right_eq _ eq) div

theorem q_integral_lift (n : ℕ) (g : ℚ[X]) (div : g ∣ polyQ n) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree = g.natDegree ∧
      f ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i := by
  let a (j : ℕ) := ((j.centralBinom^2 / (j+1) : ℕ) : ℤ)
  let F := ∑ i ∈ range (n+1), C (a (n-i)) * X^i
  obtain ⟨a0,pa,_,formula⟩ := family_data true a (fun _ => rfl)
  have mv : (polyQ n).coeff 0 ≠ 0 := by
    have e : polyQ n = _ := formula n
    rw [e,coeff_truncRat]
    simp [a0]
  have e : (polyQ n).reverse = F.map (Int.castRingHom ℚ) := by
    have e : polyQ n = _ := formula n
    rw [e]
    exact reverse_trunc_eq a n (pa n).ne'
  exact reverse_factor F (monic_revInt a n a0) (polyQ n) g e mv div

theorem q_plus_one (r : ℕ) : Irreducible (polyQ (2^(r+1)+1)) := by
  let n := 2^(r+1)+1
  have en : n = 2*2^r+1 := by dsimp [n]; rw [pow_succ']
  change Irreducible (polyQ n)
  have size : (polyQ n).natDegree = n := degree_family true n
  have bound : 3 ≤ n := by
    have : 0 < 2^r := by positivity
    omega
  have nz : polyQ n ≠ 0 := by
    intro e
    rw [e,natDegree_zero] at size
    omega
  have nu : ¬ IsUnit (polyQ n) := fun hu => by
    have := natDegree_eq_zero_of_isUnit hu
    omega
  rw [irreducible_iff_lt_natDegree_lt nz nu]
  intro g hg hd div
  obtain ⟨pos,low⟩ := Finset.mem_Ioc.mp hd
  rw [size] at low
  by_cases lin : g.natDegree = 1
  · have one : g.degree = 1 := by rw [degree_eq_natDegree hg.ne_zero,lin];rfl
    obtain ⟨z,hz⟩ := exists_root_of_degree_eq_one one
    obtain ⟨w,ew⟩ := div
    have odd : Odd n := ⟨2^r,en⟩
    have stop : (polyQ n).eval z ≠ 0 := odd_no_root true n bound odd z
    exact stop (by rw [ew,eval_mul,hz.eq_zero,zero_mul])
  obtain ⟨f,hf,deg,df⟩ := q_integral_lift n g div
  rw [en] at df
  exact q_one_integral r (2^r) rfl f hf (by omega) (by omega) df

theorem q_plus_two_large (r : ℕ) (hr : 3 ≤ r) (g : ℚ[X])
    (dg : 3 ≤ g.natDegree) (ev : Even g.natDegree)
    (sg : g.natDegree ≤ (polyQ (2^(r+1)+2)).natDegree / 2) :
    ¬ g ∣ polyQ (2^(r+1)+2) := by
  rw [show (polyQ _).natDegree = 2^(r+1)+2 from degree_family true _,
    pow_succ' 2 r] at sg
  have he : Even (2^r) := even_iff_two_dvd.mpr (dvd_pow_self _ (by omega))
  intro div
  obtain ⟨f,hf,deg,df⟩ := q_integral_lift _ g div
  rw [pow_succ' 2 r] at df
  rw [even_iff_two_dvd] at ev he
  exact q_two_integral r (2^r) hr rfl f hf (by omega) (by omega) df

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

theorem q_plus_one_all (r : ℕ) : Irreducible (polyQ (2^r+1)) := by
  cases r with
  | succ k => exact q_plus_one k
  | zero =>
    change Irreducible (polyQ 2)
    have deg : (polyQ 2).natDegree = 2 := degree_family true _
    have nz : polyQ 2 ≠ 0 := by
      intro e
      rw [e,natDegree_zero] at deg
      omega
    have nu : ¬ IsUnit (polyQ 2) := fun hu => by
      have := natDegree_eq_zero_of_isUnit hu
      omega
    rw [irreducible_iff_lt_natDegree_lt nz nu]
    intro g hg hd div
    obtain ⟨pos,low⟩ := Finset.mem_Ioc.mp hd
    have one : g.degree = 1 := by
      rw [degree_eq_natDegree hg.ne_zero,show g.natDegree = 1 by omega]
      rfl
    obtain ⟨z,hz⟩ := exists_root_of_degree_eq_one one
    obtain ⟨w,ew⟩ := div
    have bad : (polyQ 2).eval z = 0 := by rw [ew,eval_mul,hz.eq_zero,zero_mul]
    norm_num [polyQ,Finset.sum_range_succ,Nat.centralBinom,Nat.choose] at bad
    nlinarith [sq_nonneg (12*z+1)]

theorem pos_reversed (a : ℕ → ℤ) (ha : ∀ j, 0 < a j) (n : ℕ) (f : ℤ[X]) (hf : f.Monic)
    (hd : 0 < f.natDegree) (div : f ∣ ∑ i ∈ range (n+1), C (a (n-i)) * X^i) :
    0 < f.coeff 0 := by
  by_contra! h
  let p := f.map (algebraMap ℤ ℝ)
  have low : p.eval 0 ≤ 0 := by
    rw [← coeff_zero_eq_eval_zero]
    unfold p
    rw [coeff_map]
    exact Int.cast_nonpos.mpr h
  have deg : 0 < p.degree := by
    unfold p
    rw [hf.degree_map]
    exact natDegree_pos_iff_degree_pos.mp hd
  have lim := p.tendsto_atTop_of_leadingCoeff_nonneg deg
    (by rw [show p.leadingCoeff = 1 from (hf.map _).leadingCoeff]; exact zero_le_one)
  obtain ⟨x,hx,high⟩ := ((Filter.eventually_ge_atTop (0:ℝ)).and
    (lim.eventually (Filter.eventually_ge_atTop 0))).exists
  obtain ⟨y,hy,zero⟩ := intermediate_value_Icc hx p.continuous.continuousOn
    (show (0:ℝ) ∈ Set.Icc (p.eval 0) (p.eval x) from ⟨low,high⟩)
  have root : aeval y f = 0 := (eval_map_algebraMap f y).symm.trans zero
  have pos : 0 < aeval y (∑ i ∈ range (n+1), C (a (n-i)) * X^i) := by
    rw [_root_.map_sum]
    simp_rw [_root_.map_mul,aeval_C,_root_.map_pow,aeval_X]
    refine sum_pos' ?_ ⟨0,mem_range.mpr (by omega),?_⟩
    · intro i _
      exact mul_nonneg (Int.cast_pos.mpr (ha _)).le (pow_nonneg hy.1 _)
    · rw [pow_zero,mul_one]
      exact Int.cast_pos.mpr (ha _)
  obtain ⟨g,eq⟩ := div
  rw [eq,_root_.map_mul,root,zero_mul] at pos
  exact lt_irrefl _ pos

theorem reversed_even (a : ℕ → ℤ) (ha : a 0 = 1) (ev : ∀ j, 0 < j → 2 ∣ a j)
    (n : ℕ) (f : ℤ[X]) (hf : f.Monic)
    (div : f ∣ ∑ i ∈ range (n+1), C (a (n-i)) * X^i) :
    f.map (Int.castRingHom (ZMod 2)) = X^f.natDegree := by
  let φ := Int.castRingHom (ZMod 2)
  have reduce : (∑ i ∈ range (n+1), C (a (n-i)) * X^i).map φ = X^n := by
    rw [Polynomial.map_sum, sum_eq_single_of_mem n (mem_range.mpr (by omega))]
    · simp [ha]
    · intro i hi ne
      have lt := mem_range.mp hi
      obtain ⟨k, hk⟩ := ev (n-i) (by omega)
      have two : φ 2 = 0 := by decide
      rw [Polynomial.map_mul, map_C, hk, _root_.map_mul, two, zero_mul, C_0, zero_mul]
  have dvd := Polynomial.map_dvd φ div
  rw [reduce] at dvd
  obtain ⟨j, _, hj⟩ := (dvd_prime_pow prime_X n).mp dvd
  have eq := eq_of_monic_of_associated (hf.map φ) (monic_X_pow j) hj
  have deg := congrArg natDegree eq
  rw [hf.natDegree_map, natDegree_X_pow] at deg
  rw [deg]
  exact eq


theorem coeff_box (p : ℂ[X]) (hp : p.Monic) (hr : ∀ z : ℂ, p.eval z = 0 → ‖z‖ < 16)
    (i : ℕ) (hi : i < p.natDegree) :
    ‖p.coeff i‖ < (p.natDegree.choose i : ℝ) * 16^(p.natDegree-i) := by
  have split := IsAlgClosed.splits p
  have ne : p.roots ≠ 0 := by
    intro empty
    have degree := split.natDegree_eq_card_roots
    rw [empty, Multiset.card_zero] at degree
    omega
  obtain ⟨z, hz, bound⟩ := Multiset.exists_max_image (fun x : ℂ => ‖x‖) ne
  have small := hr z ((mem_roots hp.ne_zero).mp hz)
  have est : ‖p.coeff i‖ ≤ ‖z‖^(p.natDegree-i) * (p.natDegree.choose i : ℝ) := by
    simpa using coeff_le_of_roots_le (f := RingHom.id ℂ) (B := ‖z‖) i hp
      (by simpa using split) (by simpa using bound)
  have pos : 0 < (p.natDegree.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi.le
  rw [mul_comm (p.natDegree.choose i : ℝ)]
  exact est.trans_lt (mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ small (norm_nonneg _) (Nat.sub_ne_zero_of_lt hi)) pos)

private lemma radius_telescope {K : Type} [CommRing K] (n : ℕ) (c : ℕ → K) (R z : K) :
    c 0 = (1-R*z) * (∑ j ∈ range (n+1), c j * z^j) +
      (∑ j ∈ range n, (R*c j-c (j+1))*z^(j+1)) + R*c n*z^(n+1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ _ (n+1),sum_range_succ (fun j => (R*c j-c (j+1))*z^(j+1)) n]
    linear_combination ih

-- Choose R from the finite set of ratios to retain strictness at 1/16.
private lemma radius_bound (n : ℕ) (c : ℕ → ℝ) (hc : ∀ j, 0 < c j)
    (hr : ∀ j, c (j+1) < 16*c j) (z : ℂ)
    (h : ∑ j ∈ range (n+1), (c j:ℂ)*z^j = 0) : ‖z⁻¹‖ < 16 := by
  let V := (range (n+1)).image (fun j => c (j+1)/c j)
  have hv : V.Nonempty := ⟨_,mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩⟩
  let R := V.max' hv
  have pos : 0 < R ∧ R < 16 := by
    have mem : R ∈ V := max'_mem _ _
    obtain ⟨j,_,e⟩ := mem_image.mp mem
    rw [← e]
    exact ⟨div_pos (hc _) (hc _),(div_lt_iff₀ (hc _)).mpr (hr _)⟩
  have step (j : ℕ) (hj : j ∈ range n) : 0 ≤ R*c j-c (j+1) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (hc j)).mp
    exact le_max' V _ (mem_image.mpr ⟨j,mem_range.mpr ((mem_range.mp hj).trans (by omega)),rfl⟩)
  have eq := radius_telescope n (fun j => (c j:ℂ)) R z
  rw [h,mul_zero,zero_add] at eq
  have tri := ((congrArg norm eq).le.trans (norm_add_le _ _)).trans
    (add_le_add (norm_sum_le _ _) le_rfl)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hc 0)] at tri
  have le : c 0 ≤ (∑ j ∈ range n, (R*c j-c (j+1))*‖z‖^(j+1)) + R*c n*‖z‖^(n+1) := by
    refine tri.trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
    · apply sum_congr rfl
      intro j hj
      rw [norm_mul,norm_pow,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (step j hj)]
    · rw [norm_mul,norm_pow,← Complex.ofReal_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos (mul_pos pos.1 (hc n))]
  by_contra! big
  have nz : z ≠ 0 := by intro e; norm_num [e] at big
  rw [norm_inv,← one_div,le_div_iff₀ (norm_pos_iff.mpr nz)] at big
  have gap := sub_pos.mpr ((mul_lt_mul_of_pos_right pos.2 (norm_pos_iff.mpr nz)).trans_le big)
  have sumpos : 0 < ∑ j ∈ range (n+1), c j * ‖z‖^j :=
    sum_pos (fun j _ => mul_pos (hc j) (pow_pos (norm_pos_iff.mpr nz) j))
      ⟨0, mem_range.mpr (by omega)⟩
  linarith only [radius_telescope n c R ‖z‖,le,mul_pos gap sumpos]

private lemma radius_ratio (j : ℕ) :
    ((j+1).centralBinom:ℝ)^2 < 16*(j.centralBinom:ℝ)^2 := by
  have pos : 0 < (j.centralBinom:ℝ) := by exact_mod_cast Nat.centralBinom_pos j
  have rec' : ((j:ℝ)+1) * ((j+1).centralBinom:ℝ) =
      2 * (2*(j:ℝ)+1) * (j.centralBinom:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ j
  rw [show 16*(j.centralBinom:ℝ)^2 = (4*(j.centralBinom:ℝ))^2 by ring]
  gcongr
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (j:ℝ)+1)
  linarith only [rec',pos]

theorem inverse_small (n : ℕ) (q : Bool) (z : ℂ)
    (h : ((if q then polyQ n else polyP n).map (algebraMap ℚ ℂ)).eval z = 0) :
    ‖z⁻¹‖ < 16 := by
  let c (j : ℕ) : ℝ := if q then (j.centralBinom:ℝ)^2/((j:ℝ)+1) else (j.centralBinom:ℝ)^2
  have pos (j : ℕ) : 0 < c j := by
    have hj : 0 < (j.centralBinom:ℝ) := by exact_mod_cast Nat.centralBinom_pos j
    unfold c
    split <;> positivity
  have ratio (j : ℕ) : c (j+1) < 16*c j := by
    unfold c
    split
    · calc
        _ ≤ ((j+1).centralBinom:ℝ)^2/((j:ℝ)+1) := by
          apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          push_cast
          linarith
        _ < _ := by
          rw [← mul_div_assoc]
          exact div_lt_div_of_pos_right (radius_ratio j) (by positivity)
    · exact radius_ratio j
  apply radius_bound n c pos ratio z
  let a (j : ℕ) : ℚ := if q then (j.centralBinom:ℚ)^2/((j:ℚ)+1) else (j.centralBinom:ℚ)^2
  have p : (if q then polyQ n else polyP n) =
      ∑ j ∈ range (n+1), C (a j) * X^j := by cases q <;> rfl
  rw [p,eval_map_algebraMap,_root_.map_sum] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro j _
  rw [_root_.map_mul,aeval_C,_root_.map_pow,aeval_X]
  cases q <;> simp [a,c]

private lemma rev_root (p f : ℤ[X]) (v : ℚ[X]) (hp : p.coeff 0 ≠ 0)
    (hv : v.reverse = p.map (Int.castRingHom ℚ)) (div : f ∣ p) (z : ℂ)
    (h : (f.map (algebraMap ℤ ℂ)).eval z = 0) :
    z ≠ 0 ∧ (v.map (algebraMap ℚ ℂ)).eval z⁻¹ = 0 := by
  obtain ⟨w, hw⟩ := div
  have e : (p.map (algebraMap ℤ ℂ)).eval z = 0 := by
    rw [hw,Polynomial.map_mul,eval_mul,h,zero_mul]
  have nz : z ≠ 0 := by
    rintro rfl
    rw [← coeff_zero_eq_eval_zero, coeff_map] at e
    exact hp (by simpa using e)
  have e' : v.reverse.eval₂ (algebraMap ℚ ℂ) z = 0 := by
    rw [← eval_map,hv,Polynomial.map_map]
    rw [show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℂ by ext; simp]
    exact e
  let _ : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero nz)
  refine ⟨nz,?_⟩
  rw [eval_map,← eval₂_reverse_eq_zero_iff,invOf_eq_inv,inv_inv]
  exact e'

private lemma all_even (f : ℤ[X]) (h : f.map (Int.castRingHom (ZMod 2)) = X^f.natDegree)
    (i : ℕ) (hi : i < f.natDegree) : 2 ∣ f.coeff i := by
  have e := congrArg (fun p : (ZMod 2)[X] => p.coeff i) h
  simp only [coeff_map, coeff_X_pow, if_neg hi.ne,Int.coe_castRingHom] at e
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e

theorem bounded_candidate (n : ℕ) (g : ℚ[X]) (hd : 0 < g.natDegree) (div : g ∣ polyQ n) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree = g.natDegree ∧
      (∀ i < f.natDegree, 2 ∣ f.coeff i ∧
        (f.coeff i).natAbs < f.natDegree.choose i * 16^(f.natDegree-i)) ∧
      0 < f.coeff 0 ∧
      f ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i := by
  let a (j : ℕ) := ((j.centralBinom^2 / (j+1) : ℕ) : ℤ)
  let p := ∑ i ∈ range (n+1), C (a (n-i)) * X^i
  obtain ⟨a0,pa,ev,formula⟩ := family_data true a (fun _ => rfl)
  have mv : (polyQ n).coeff 0 ≠ 0 := by
    have e : polyQ n = _ := formula n
    rw [e,coeff_truncRat]
    simp [a0]
  have mp : p.coeff 0 ≠ 0 := by
    dsimp only [p]
    rw [coeff_revInt]
    simpa using (pa n).ne'
  have e : (polyQ n).reverse = p.map (Int.castRingHom ℚ) := by
    have e : polyQ n = _ := formula n
    rw [e]
    exact reverse_trunc_eq a n (pa n).ne'
  obtain ⟨f,hf,deg,df⟩ := reverse_factor p (monic_revInt a n a0) (polyQ n) g e mv div
  have pos := pos_reversed a pa n f hf (by omega) df
  have even := all_even f (reversed_even a a0 ev n f hf df)
  refine ⟨f,hf,deg,?_,pos,df⟩
  let F := f.map (algebraMap ℤ ℂ)
  have root (z : ℂ) (h : F.eval z = 0) : ‖z‖ < 16 := by
    have hz := (rev_root p f _ mp e df z h).2
    simpa only [inv_inv] using inverse_small n true z⁻¹ hz
  have degF : F.natDegree = f.natDegree := hf.natDegree_map _
  intro i hi
  refine ⟨even i hi,?_⟩
  have b := coeff_box F (hf.map _) root i (degF.symm ▸ hi)
  have eq : ‖F.coeff i‖ = ((f.coeff i).natAbs:ℝ) := by
    dsimp only [F]
    rw [coeff_map]
    simp
  rw [eq,degF] at b
  exact_mod_cast b

theorem endpoint_Q (n : ℕ) :
    (∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i).eval 16 =
      (2*(n:ℤ)+1)^2 * ((n.centralBinom^2 / (n+1) : ℕ) : ℤ) := by
  let a (j : ℕ) : ℤ := ((j.centralBinom^2 / (j+1) : ℕ) : ℤ)
  have clear (j : ℕ) : ((j:ℤ)+1) * a j = (j.centralBinom:ℤ)^2 := by
    have d : j+1 ∣ j.centralBinom^2 :=
      dvd_pow (Nat.succ_dvd_centralBinom j) (by decide : 2 ≠ 0)
    unfold a
    exact_mod_cast Nat.mul_div_cancel' d
  change (∑ i ∈ range (n+1), C (a (n-i)) * X^i).eval 16 = (2*(n:ℤ)+1)^2 * a n
  induction n with
  | zero => simp
  | succ n ih =>
    have peel : (∑ i ∈ range (n+1+1), C (a (n+1-i)) * X^i) =
        (∑ i ∈ range (n+1), C (a (n-i)) * X^i) * X + C (a (n+1)) := by
      rw [sum_range_succ',sum_mul]
      simp only [Nat.succ_sub_succ_eq_sub,pow_succ,mul_assoc,Nat.sub_zero,pow_zero,mul_one]
    rw [peel,eval_add,eval_mul,eval_C,eval_X,ih,Nat.cast_succ]
    have rec' : ((n:ℤ)+1) * ((n+1).centralBinom:ℤ) =
        2 * (2*(n:ℤ)+1) * (n.centralBinom:ℤ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have sqrec := congrArg (fun z : ℤ => z^2) rec'
    have next := clear (n+1)
    rw [Nat.cast_succ] at next
    apply mul_left_cancel₀ (by positivity : (n:ℤ)+1 ≠ 0)
    linear_combination -4 * sqrec - 4*((n:ℤ)+1)^2 * next + 16*(2*(n:ℤ)+1)^2 * clear n

/-- Initial tests outside powers of two and their immediate successors. -/
def H1 : Prop :=
  ∀ n d : ℕ, n < 1024 → (¬ ∃ j : ℕ, n = 2^j) → (¬ ∃ j : ℕ, n = 2^j+1) →
    Even d → 2 ≤ d → d ≤ n/2 →
    ∃ p : ℕ, p.Prime ∧ p ≤ 10000 ∧
      ∀ F : (ZMod p)[X], F.Monic → F.natDegree = d →
      ¬ F ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ZMod p) * X^i

/-- At larger indices two past a power of two only the quadratic
branch remains. All candidates satisfy the binary degree gap and
two tests on values of the integral reciprocal factor. -/
def H2 : Prop :=
  ∀ n : ℕ, 1024 ≤ n → (¬ ∃ j : ℕ, n = 2^j) → (¬ ∃ j : ℕ, n = 2^j+1) →
    ∀ f : ℤ[X], f.Monic → Even f.natDegree → 2 ≤ f.natDegree → f.natDegree ≤ n / 2 →
    (∀ r : ℕ, 2^r ≤ n → f.natDegree ≤ n-2^r ∨ 2^r ≤ 2*f.natDegree) →
    (∀ r : ℕ, n = 2^r+2 → f.natDegree = 2) →
    (∀ i < f.natDegree, 2 ∣ f.coeff i ∧
      (f.coeff i).natAbs < f.natDegree.choose i * 16^(f.natDegree-i)) →
    0 < f.coeff 0 →
    f.coeff 0 ∣ ((n.centralBinom^2 / (n+1) : ℕ) : ℤ) →
    f.eval 16 ∣ (2*(n:ℤ)+1)^2 * ((n.centralBinom^2 / (n+1) : ℕ) : ℤ) →
    ∃ p : ℕ, p.Prime ∧ ¬ f.map (Int.castRingHom (ZMod p)) ∣
      ∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ZMod p) * X^i

theorem main : H1 → H2 → OMA.R_OeisA115257_conjecture_R1_H2_R1.H1 := by
  intro small large n _ hp g hg dg sg ev div
  have off : ¬ ∃ j : ℕ, n=2^j+1 := by
    rintro ⟨j,e⟩
    have ir : Irreducible (polyQ n) := by rw [e];exact q_plus_one_all j
    exact (irreducible_iff_lt_natDegree_lt ir.ne_zero ir.not_isUnit).mp ir
      g hg (Finset.mem_Ioc.mpr ⟨by omega,sg⟩) div
  obtain ⟨f,hf,deg,box,pos,df⟩ := bounded_candidate n g (by omega) div
  have size : f.natDegree ≤ n / 2 := by
    rw [deg,← degree_family true n]
    exact sg
  have gap := q_binary n f.natDegree (by omega) (by omega) f hf rfl df
  have even : Even f.natDegree := by rw [deg]; exact ev
  let a (q : Bool) (j : ℕ) := j.centralBinom^2 / (if q then j+1 else 1)
  let R (p : ℕ) (q : Bool) (m : ℕ) := ∑ i ∈ range (m+1), C (a q (m-i) : ZMod p) * X^i
  let A := ∑ i ∈ range (n+1), C (a true (n-i) : ℤ) * X^i
  change f ∣ A at df
  have md (p : ℕ) : f.map (Int.castRingHom (ZMod p)) ∣ R p true n := by
    have e : R p true n = A.map (Int.castRingHom (ZMod p)) := by
      simp [R,A,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow]
    obtain ⟨w,ew⟩ := df
    exact ⟨w.map _,by rw [e,ew,Polynomial.map_mul]⟩
  rcases lt_or_ge n 1024 with low|high
  · obtain ⟨p,prime,_,no⟩ := small n f.natDegree low hp off even (by omega) size
    let _ : Fact p.Prime := ⟨prime⟩
    exact no _ (hf.map _) (hf.natDegree_map _) (md p)
  have two (j : ℕ) (e : n = 2^j+2) : f.natDegree = 2 := by
    rw [deg]
    by_contra! diff
    cases j with
    | zero => rw [e,pow_zero] at high;omega
    | succ r =>
      have hr : 3 ≤ r := by
        by_contra! lt
        interval_cases r <;> norm_num at e <;> omega
      rw [e] at sg div
      exact q_plus_two_large r hr g (by omega) ev sg div
  have atzero : f.coeff 0 ∣ (a true n : ℤ) := by
    have at0 : f.coeff 0 ∣ A.coeff 0 := by
      obtain ⟨w,ew⟩ := df
      rw [ew,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,eval_mul]
      exact dvd_mul_right _ _
    dsimp only [A] at at0
    rw [coeff_revInt (fun i => (a true i:ℤ))] at at0
    simpa using at0
  have at16 : f.eval 16 ∣ (2*(n:ℤ)+1)^2 * (a true n : ℤ) := by
    rw [show (2*(n:ℤ)+1)^2 * (a true n : ℤ) = A.eval 16 from (endpoint_Q n).symm]
    obtain ⟨w,ew⟩ := df
    rw [ew,eval_mul]
    exact dvd_mul_right _ _
  obtain ⟨p,_,no⟩ := large n high hp off f hf even (by omega) size gap two box pos atzero at16
  exact no (md p)

end OMA.R_OeisA115257_conjecture_R1_H2_R1_H1_R2
