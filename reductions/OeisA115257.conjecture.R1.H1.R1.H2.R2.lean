import OMAReductions.R_OeisA115257_conjecture_R1_H1_R1
import Mathlib

-- Reduction OeisA115257.conjecture.R1.H1.R1.H2.R2 of step OeisA115257.conjecture.R1.H1.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_OeisA115257_conjecture_R1_H1_R1_H2_R2

open Polynomial OeisA115257 Finset OMA.R_OeisA115257_conjecture_R1
open scoped Classical

-- Source: https://oeis.org/A115257 (Zhi-Wei Sun)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/17075
-- Credit: @LDJAI for A115257Lift, BinomialPowerTwo, A115257Valuation
-- and odd_no_root in the root reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/113305
-- Credit: @Alewawa for the binary degree gap.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385948
-- Credit: @dchaplinsky for the simultaneous estimates and the integral coefficient box.
-- The main new result is plus_one_irreducible. The power plus one case
-- forces the middle degree. A mixed term of odd exponent is incompatible
-- with a square in characteristic two after lifting twice.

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

lemma tiny_5 {K : Type} [CommRing K] [Nontrivial K] (x : K) (hp : (17 : K) = 0)
    (hf : x^5 + 4*x^4 + 36*x^3 + 400*x^2 + 4900*x + 63504 = 0)
    (hx : x^289 = x) : False := by
  have hF : x^5 + 4*x^4 + 2*x^3 - 8*x^2 + 4*x - 8 = 0 := by
    linear_combination hf + (-2*x^3 - 24*x^2 - 288*x - 3736) * hp
  have h9 : x^9 = 2*x^4 - 5*x^3 + 3*x^2 - 7*x + 3 := by
    linear_combination (x^4 - 4*x^3 - 3*x^2 - 6*x - 6) * hF +
      (x^7 + 2*x^6 + 2*x^4 - 3*x^3 - 3*x^2 - x - 3) * hp
  have h18 : x^18 = 2*x^4 - 8*x^3 + 5*x^2 - x - 8 := by
    rw [show 18 = 9*2 by decide, pow_mul, h9]
    linear_combination (4*x^3 - 2*x^2 + 3*x) * hF +
      (-2*x^7 + 2*x^6 - 2*x^5 + 3*x^4 + 2*x^2 - x + 1) * hp
  have h36 : x^36 = 6*x^4 + 3*x^3 - x^2 - x := by
    rw [show 36 = 18*2 by decide, pow_mul, h18]
    linear_combination (4*x^3 + 3*x^2 - 4*x - 8) * hF +
      (-3*x^7 + 4*x^6 - 2*x^5 + 3*x^4 + 7*x^3 - 6*x^2 + x) * hp
  have h72 : x^72 = x^4 + 5*x^3 - x^2 - 6*x - 5 := by
    rw [show 72 = 36*2 by decide, pow_mul, h36]
    linear_combination (2*x^3 - 6*x^2 - 7) * hF +
      (2*x^8 + 2*x^7 + x^6 + x^5 - 2*x^4 + 3*x^3 - 6*x^2 + 2*x - 3) * hp
  have h144 : x^144 = 3*x^4 + x^3 - 6*x^2 + 7*x - 2 := by
    rw [show 144 = 72*2 by decide, pow_mul, h72]
    linear_combination (x^3 + 6*x^2 - 3*x + 3) * hF +
      (-x^5 - 2*x^4 - 5*x^3 + 8*x^2 + x + 3) * hp
  have h289 : x^289 = -2*x^4 + 7*x^3 + 5*x^2 + 2*x + 8 := by
    rw [show 289 = 144*2 + 1 by decide, pow_succ, pow_mul, h144]
    linear_combination (-8*x^4 + 4*x^3 - x^2 - 4*x + 1) * hF +
      (x^9 + 2*x^8 - 2*x^7 - 2*x^6 + 7*x^5 - 10*x^4 + 4*x^3 - x^2 - 2*x) * hp
  apply one_ne_zero (α := K)
  linear_combination (7*x^3 - 3*x^2 + 4*x - 5) * hF +
      (-5*x^4 - 5*x^3 + 7*x^2 + x - 7) * (hx - h289) +
      (-x^8 + 4*x^6 + 2*x^5 - 3*x^4 + 11*x^3 - 6*x^2 + 3*x + 1) * hp

lemma tiny_9 {K : Type} [CommRing K] [Nontrivial K] (x : K) (hp : (3 : K) = 0)
    (hf : x^9 + 4*x^8 + 36*x^7 + 400*x^6 + 4900*x^5 + 63504*x^4 + 853776*x^3 + 11778624*x^2 + 165636900*x + 2363904400 = 0)
    (hx : x^27 = x ∨ x^81 = x) : False := by
  have hF : x^9 + x^8 + x^6 + x^5 + 1 = 0 := by
    linear_combination hf + (-x^8 - 12*x^7 - 133*x^6 - 1633*x^5 - 21168*x^4 - 284592*x^3 - 3926208*x^2 - 55212300*x - 787968133) * hp
  have h27 : x^27 = x^7 + x^6 - x^5 + x^4 := by
    linear_combination (x^18 - x^17 + x^16 + x^15 - x^14 + x^13 + x^9 - x^7 - x^6 + x^5 - x^4) * hF +
      (-x^24 - x^21 - x^18 + x^12) * hp
  have h81 : x^81 = -x^7 - x^5 - x^3 + x - 1 := by
    rw [show 81 = 27*3 by decide, pow_mul, h27]
    linear_combination (x^12 - x^11 + x^10 - x^9 + x^8 - x^7 + x^3 - x + 1) * hF +
      (x^20 - x^18 + 2*x^17 - x^15 + 2*x^14 - x^13 - x^8 + x^7) * hp
  apply one_ne_zero (α := K)
  rcases hx with hx | hx
  · linear_combination (x^6 + x^5 - x^4 - x^3 + 1) * hF +
      (-x^8 - x^7 + x^5 - x^4 - x^3 - x^2) * (hx - h27) +
      (x^10 - x^5) * hp
  · linear_combination (-x^4 - x^2 - x) * hF +
      (-x^6 - x^5 + x^3 - x^2 - x - 1) * (hx - h81) +
      (x^10 - x^5) * hp

theorem no_small_middle (h : ℕ) (hs : h = 2 ∨ h = 4) (f : ℤ[X]) (hf : f.Monic)
    (df : f.natDegree = h) :
    ¬ f ∣ ∑ i ∈ range (2*h+1+1), C (((2*h+1-i).centralBinom:ℤ)^2) * X^i := by
  rcases hs with rfl | rfl
  · let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    apply tiny_reduce 17 2 (by decide) f _ hf df
    intro K _ _ φ hp hz k hk hd hx
    apply tiny_5 (φ X) (by simpa using hp)
    · norm_num [Finset.sum_range_succ, Nat.centralBinom, Nat.choose, C_ofNat, _root_.map_ofNat] at hz
      convert hz using 1
      ring
    · have h2 := hx 2 (by interval_cases k <;> decide)
      exact h2
  · apply tiny_reduce 3 4 (by decide) f _ hf df
    intro K _ _ φ hp hz k hk hd hx
    apply tiny_9 (φ X) (by simpa using hp)
    · norm_num [Finset.sum_range_succ, Nat.centralBinom, Nat.choose, C_ofNat, _root_.map_ofNat] at hz
      convert hz using 1
      ring
    · by_cases eq : k = 3
      · exact Or.inl (hx 3 (by rw [eq]))
      · exact Or.inr (hx 4 (by interval_cases k <;> first | decide | contradiction))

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

theorem dyadic_cross (r h : ℕ) (hr : 3 ≤ r) (eh : h = 2^r) :
    ∃ J H B : ℤ[X],
      (∀ i : ℕ, J.coeff i =
        if (∃ t : ℕ, 1 ≤ t ∧ t < r ∧ i + 2^t = h) then 1 else 0) ∧
      H^2 = X^h * (J + 2 * B) ∧ X^(h/2) ∣ J ∧ X^(3*h/4) ∣ H ∧
      X^(h/2) ∣ B ∧ B.coeff (h-3) = 1 ∧ H.natDegree < h := by
  induction r, hr using Nat.le_induction generalizing h with
  | base =>
    change h = 8 at eh
    subst h
    refine ⟨X^6 + X^4, X^7 + X^6, X^5, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      have ex : (∃ t : ℕ, 1 ≤ t ∧ t < 3 ∧ i + 2^t = 8) ↔ i = 6 ∨ i = 4 := by
        constructor
        · rintro ⟨t, ht, ht', hit⟩
          interval_cases t <;> norm_num at hit <;> omega
        · rintro (rfl | rfl)
          · exact ⟨1, by decide, by decide, by decide⟩
          · exact ⟨2, by decide, by decide, by decide⟩
      simp only [coeff_add, coeff_X_pow, ex]
      split_ifs <;> omega
    · ring
    · exact dvd_add (pow_dvd_pow _ (by decide)) (pow_dvd_pow _ (by decide))
    · exact dvd_add (pow_dvd_pow _ (by decide)) (pow_dvd_pow _ (by decide))
    · exact pow_dvd_pow _ (by decide)
    · exact coeff_X_pow_self 5
    · exact lt_of_le_of_lt (natDegree_add_le ..) (by simp)
  | succ a ha ih =>
    let m : ℕ := 2^a
    obtain ⟨J,H,B,cJ,hsq,_,dH,_,cB,hH⟩ := ih m rfl
    have hm : 8 ≤ m := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    have even : 2 ∣ m := dvd_pow_self 2 (by omega : a ≠ 0)
    have h2 : h = 2*m := eh.trans (pow_succ' 2 a)
    rw [h2]
    refine ⟨X^m*J + X^m, X^m*H + X^(m+m/2), X^m*B + X^(m/2)*H,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      have ex : (∃ t : ℕ, 1 ≤ t ∧ t < a+1 ∧ i + 2^t = 2*m) ↔
          i = m ∨ (m ≤ i ∧ ∃ t : ℕ, 1 ≤ t ∧ t < a ∧ i-m + 2^t = m) := by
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
      · have no : ¬ (∃ t : ℕ, 1 ≤ t ∧ t < a ∧ i-m + 2^t = m) := by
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
    · have cz : H.coeff (2*m-3-m/2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [coeff_add, coeff_X_pow_mul', coeff_X_pow_mul',
        if_pos (by omega : m ≤ 2*m-3), if_pos (by omega : m/2 ≤ 2*m-3),
        show 2*m-3-m = m-3 by omega, cB, cz, add_zero]
    · have d := natDegree_mul_le (p := (X : ℤ[X])^m) (q := H)
      rw [natDegree_X_pow] at d
      apply lt_of_le_of_lt (natDegree_add_le ..)
      rw [natDegree_X_pow]
      omega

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

private lemma vanishing_square (h : ℕ) (hh : 8 ≤ h) (he : Even h)
    (ρ : ℤ[X] →+* (ZMod 2)[X]) (x : ρ X = X)
    (ker : ∀ F, ρ F = 0 ↔ (2:ℤ[X]) ∣ F)
    (surj : Function.Surjective ρ)
    (P D M Y : ℤ[X])
    (eq : X*P^2 + X^h*M + 4*Y = 2*(1+P)*D) :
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
  have dd : X^h ∣ (1+P)*D - 2*(Y+X*(X^(h/2)*U*V+V^2)) := by
    apply cancel_two_X
    exact ⟨X*U^2+M, by linear_combination -eq⟩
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

private lemma lift_cross (h : ℕ) (hh : 8 ≤ h) (he : Even h)
    (ρ : ℤ[X] →+* (ZMod 2)[X]) (x : ρ X = X)
    (ker : ∀ F, ρ F = 0 ↔ (2:ℤ[X]) ∣ F)
    (surj : Function.Surjective ρ)
    (deg : ∀ F, (ρ F).natDegree ≤ F.natDegree)
    (P D H J B Y : ℤ[X]) (dp : P.natDegree < h) (dh : H.natDegree < h)
    (hs : H^2 = X^h * (J+2*B))
    (eq : X*P^2 + X^h*(X*J-D-2*(1+P)) + 4*Y = 2*(1+P)*D) :
    ∃ E V : ℤ[X], P = H+2*E ∧ D = 2*V := by
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have four : (4 : (ZMod 2)[X]) = 0 := by
    rw [show (4 : (ZMod 2)[X]) = 2*2 by norm_num,ch,zero_mul]
  have low := vanishing_square h hh he ρ x ker surj P D _ _ eq
  have e := congrArg ρ eq
  have s := congrArg ρ hs
  simp only [_root_.map_add,_root_.map_mul,_root_.map_pow,_root_.map_sub,map_ofNat,
    x,ch,four,zero_mul,add_zero,sub_zero] at e s
  have second : X*(ρ (P-H))^2 = X^h * ρ D := by
    rw [_root_.map_sub,sub_sq, ch,zero_mul,zero_mul,sub_zero,s]
    linear_combination e
  have z : ρ (P-H) = 0 := by
    have d : X^(2*h) ∣ X*(ρ (P-H))^2 := by
      rw [second,two_mul,pow_add]
      exact mul_dvd_mul (dvd_refl _) low
    have l := take_half h (2*h) le_rfl _ d
    have small : (ρ (P-H)).natDegree < h :=
      lt_of_le_of_lt (deg _) (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt dp dh))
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

theorem odd_cross (h : ℕ) (hh : 8 ≤ h) (four : 4 ∣ h)
    (H B E : (ZMod 2)[X]) (dH : X^(3*h/4) ∣ H) (dB : X^(h/2) ∣ B)
    (cb : B.coeff (h-3) = 1)
    (eq : X^h ∣ X*(B-E^2-H*E)) : False := by
  have sm : X^(h/2) ∣ X*E^2 := by
    have d := (pow_dvd_pow X (show h/2 ≤ h by omega)).trans eq
    have he := dvd_mul_of_dvd_left ((pow_dvd_pow X (show h/2 ≤ 3*h/4 by omega)).trans dH) E
    rw [show X*E^2 = X*(B-H*E)-X*(B-E^2-H*E) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_sub dB he) _) d
  have dE := take_half (h/4) (h/2) (by omega) _ sm
  have dHE : X^h ∣ H*E := by
    have u := mul_dvd_mul dH dE
    rwa [← pow_add,show 3*h/4+h/4=h by omega] at u
  have co := X_pow_dvd_iff.mp eq (h-3+1) (by omega)
  rw [coeff_X_mul, coeff_sub,coeff_sub,cb, X_pow_dvd_iff.mp dHE _ (by omega),
    square_coeff_odd E _ (by omega),sub_zero,sub_zero] at co
  exact one_ne_zero co

private lemma residue_cross (h : ℕ) (hh : 8 ≤ h) (four : 4 ∣ h)
    (H J B E V R : (ZMod 2)[X])
    (dJ : X^(h/2) ∣ J) (dH : X^(3*h/4) ∣ H) (dB : X^(h/2) ∣ B)
    (cb : B.coeff (h-3) = 1)
    (lv : X*J+X*B-V-(1+H) = 0)
    (uv : X^h ∣ (1+H)*V - (1+X*J+X^h*R) - X*(E^2+H*E)) : False := by
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have ve : V = X*J+X*B-(1+H) := by linear_combination -lv
  have mulhi (M : (ZMod 2)[X]) (dm : X^(h/2) ∣ M) : X^h ∣ H*M := by
    have u := mul_dvd_mul dH dm
    rw [← pow_add] at u
    exact (pow_dvd_pow X (by omega)).trans u
  have h2 := mulhi H ((pow_dvd_pow X (by omega)).trans dH)
  apply odd_cross h hh four H B E dH dB cb
  have idn : X*(B-E^2-H*E) =
      ((1+H)*V - (1+X*J+X^h*R) - X*(E^2+H*E)) -
      X*(H*J+H*B) + H*H + X^h*R + 2*(1+H) := by
    rw [ve]
    ring
  rw [idn,ch,zero_mul,add_zero]
  exact dvd_add (dvd_add (dvd_sub uv
    (dvd_mul_of_dvd_right (dvd_add (mulhi J dJ) (mulhi B dB)) _)) h2) (dvd_mul_right _ _)

set_option maxHeartbeats 800000 in
theorem mixed_obstruction (h : ℕ) (hh : 8 ≤ h) (four : 4 ∣ h)
    (H J B A D K R : ℤ[X]) (da : A.natDegree < h) (dh : H.natDegree < h)
    (hs : H^2 = X^h * (J+2*B))
    (dJ : X^(h/2) ∣ J) (dH : X^(3*h/4) ∣ H) (dB : X^(h/2) ∣ B)
    (cb : B.coeff (h-3) = 1)
    (eq : X^h*D - X*A^2 + 2*A*D =
      X + X^(2*h) + X^(h+1) * (1+J) + 4*(1+X*J) + 8*K + 4*X^h*R) : False := by
  let ρ := Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
  have x : ρ X = X := Polynomial.map_X _
  have ker (p : ℤ[X]) : ρ p = 0 ↔ (2:ℤ[X]) ∣ p := by
    rw [← C_ofNat (R := ℤ) 2]
    exact mod2_zero_iff p
  have surj : Function.Surjective ρ :=
    Polynomial.map_surjective (Int.castRingHom (ZMod 2)) (ZMod.ringHom_surjective _)
  have deg (p : ℤ[X]) : (ρ p).natDegree ≤ p.natDegree := natDegree_map_le
  have dp : (A-1).natDegree < h := by
    apply lt_of_le_of_lt (natDegree_sub_le ..)
    rw [natDegree_one]
    omega
  have he : Even h := (even_iff_two_dvd.mpr (by omega))
  let Y := 1+X*J+2*K+X^h*R
  have first : X*(A-1)^2 + X^h*(X*J-(D-(X+X^h))-2*(1+(A-1))) + 4*Y =
      2*(1+(A-1))*(D-(X+X^h)) := by
    dsimp only [Y]
    rw [two_mul h,pow_add X h h,pow_succ X h] at eq
    linear_combination -eq
  obtain ⟨E,V,pe,dv⟩ :=
    lift_cross h hh he ρ x ker surj deg _ _ H J B Y dp dh hs first
  rw [pe,dv] at first
  have e : X^h * (X*J+X*B-V-(1+(H+2*E))) =
      2*((1+(H+2*E))*V-Y-X*(E^2+H*E)) := by
    apply mul_left_cancel₀ (by norm_num : (2:ℤ[X]) ≠ 0)
    linear_combination first - X*hs
  have high := cancel_two_X h ((1+(H+2*E))*V-Y-X*(E^2+H*E)) ⟨_,e.symm⟩
  have lift (k : ℕ) (F : ℤ[X]) (a : X^k ∣ F) : X^k ∣ ρ F := by
    obtain ⟨Z,z⟩ := a
    exact ⟨ρ Z,by rw [z,_root_.map_mul,_root_.map_pow,x]⟩
  have lv := congrArg ρ e
  have uv := lift h _ high
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  simp only [Y,_root_.map_add,_root_.map_mul,_root_.map_pow,_root_.map_sub,
    _root_.map_one,map_ofNat,x,ch,zero_mul,add_zero] at lv uv
  have top := (mul_eq_zero.mp lv).resolve_left (pow_ne_zero h X_ne_zero)
  have low : (ρ B).coeff (h-3) = 1 := by
    change (B.map (Int.castRingHom (ZMod 2))).coeff (h-3) = 1
    rw [coeff_map,cb,_root_.map_one]
  exact residue_cross h hh four _ _ _ (ρ E) (ρ V) (ρ R)
    (lift _ _ dJ) (lift _ _ dH) (lift _ _ dB) low top uv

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

theorem no_middle_integral (r h : ℕ) (hr : 3 ≤ r) (eh : h = 2^r)
    (f : ℤ[X]) (hf : f.Monic) (df : f.natDegree = h) :
    ¬ f ∣ ∑ i ∈ range (2*h+1+1), C (((2*h+1-i).centralBinom:ℤ)^2) * X^i := by
  have hh : 8 ≤ h := eh.symm ▸ (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
  have four : 4 ∣ h := by rw [eh]; exact pow_dvd_pow 2 (show 2 ≤ r by omega)
  let a (j : ℕ) := (j.centralBinom:ℤ)^2
  let F := ∑ i ∈ range (2*h+1+1), C (a (2*h+1-i)) * X^i
  have fm : F.Monic := monic_revInt a _ (by decide)
  have degree : F.natDegree = 2*h+1 := natDegree_revInt a _ (by decide)
  rintro ⟨g,fg⟩
  change F = f*g at fg
  have hg : g.Monic := by
    have e := fm.leadingCoeff
    rw [fg,leadingCoeff_mul,hf.leadingCoeff,one_mul] at e
    exact e
  have dg : g.natDegree = h+1 := by
    rw [fg,natDegree_mul hf.ne_zero hg.ne_zero] at degree
    omega
  obtain ⟨W,ew,w⟩ := central_shape (2*h+1) F rfl
  obtain ⟨J,H,B,j,s,dj,dh,db,cb,small⟩ := dyadic_cross r h hr eh
  obtain ⟨K,R,form⟩ := square_pattern r h hr eh J j W w
  obtain ⟨A,D,_,da,_,shape⟩ := general_shape h 1 (by omega) f g W hf hg df dg (fg.symm.trans ew)
  exact mixed_obstruction h hh four H J B A D K R da small s dj dh db cb (by rw [pow_one] at shape; exact shape.symm.trans form)

theorem no_middle (r h : ℕ) (hr : 1 ≤ r) (eh : h = 2^r)
    (g : ℚ[X]) (dg : g.natDegree = h) : ¬ g ∣ polyP (2*h+1) := by
  let a (j : ℕ) := (j.centralBinom:ℤ)^2
  let n := 2*h+1
  let F := ∑ i ∈ range (n+1), C (a (n-i)) * X^i
  have form : polyP n = ∑ j ∈ range (n+1), C (a j:ℚ) * X^j := by simp [a,polyP]
  have e : (polyP n).reverse = F.map (Int.castRingHom ℚ) := by
    rw [form]
    exact reverse_trunc_eq a n (by have := Nat.centralBinom_pos n; dsimp [a]; positivity)
  have mv : (polyP n).coeff 0 ≠ 0 := by
    rw [form,coeff_truncRat]
    simp [a]
  intro div
  obtain ⟨f,hf,deg,df⟩ := reverse_factor F (monic_revInt a n (by decide))
    (polyP n) g e mv div
  by_cases large : 3 ≤ r
  · exact no_middle_integral r h large eh f hf (deg.trans dg) df
  have hs : h = 2 ∨ h = 4 := by rw [eh];interval_cases r <;> decide
  exact no_small_middle h hs f hf (deg.trans dg) df

theorem degree_P (n : ℕ) : (polyP n).natDegree = n := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    have e := coeff_family false n i
    rw [if_neg hi.not_ge] at e
    exact e
  · exact le_natDegree_of_ne_zero (show (polyP n).coeff n ≠ 0 from coeff_top false n)

theorem plus_one_irreducible (r : ℕ) :
    Irreducible (polyP (2^(r+1)+1)) := by
  let n := 2^(r+1)+1
  have en : n = 2*2^r+1 := by dsimp [n]; rw [pow_succ']
  change Irreducible (polyP n)
  have size := degree_P n
  have bound : 3 ≤ n := by
    have : 0 < 2^r := by positivity
    omega
  have nz : polyP n ≠ 0 := by
    intro e
    rw [e,natDegree_zero] at size
    omega
  have nu : ¬ IsUnit (polyP n) := fun hu => by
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
    have stop : (polyP n).eval z ≠ 0 := odd_no_root false n bound odd z
    exact stop (by rw [ew,eval_mul,hz.eq_zero,zero_mul])
  have e : 2^(r+1) = 2*2^r := pow_succ' _ _
  by_cases gap : 2*g.natDegree < 2^(r+1)
  · exact OMA.R_OeisA115257_conjecture_R1_H1_R1.polyP_factor_degree_gap (r+1) n (by omega) (by omega) gap div
  rw [en] at div
  have hr : 1 ≤ r := by
    by_contra! h
    rw [show r = 0 by omega,pow_zero] at en
    omega
  exact no_middle r (2^r) hr rfl g (by omega) div

theorem necessary_mod32 (n d : ℕ) (hd : 0 < d) (size : 2*d ≤ n)
    (f : ℤ[X]) (hf : f.Monic) (deg : f.natDegree = d)
    (div : f ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom:ℤ)^2) * X^i) :
    ∃ A : ℤ[X], f = X^d + 2*A ∧ A.natDegree < d ∧
      ∃ D : (ZMod 8)[X], D.natDegree < n-d ∧
        ∀ i < n, (((n-i).centralBinom^2 / 4 : ℕ) : ZMod 8) =
          (X^d*D-X^(n-2*d)*(A.map (Int.castRingHom (ZMod 8)))^2 +
            2*(A.map (Int.castRingHom (ZMod 8)))*D).coeff i := by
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
  refine ⟨A,eA,da,D.map (Int.castRingHom (ZMod 8)),lt_of_le_of_lt natDegree_map_le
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
  have red := congrArg (fun p : ℤ[X] => (p.map (Int.castRingHom (ZMod 8))).coeff i) eq
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_pow,Polynomial.map_X,Polynomial.map_ofNat] at red
  rw [← red,coeff_map,← integer]
  simp only [Int.coe_castRingHom,Int.cast_natCast]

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

theorem bounded_candidate_P (n : ℕ) (g : ℚ[X]) (hd : 0 < g.natDegree) (div : g ∣ polyP n) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree = g.natDegree ∧
      (∀ i < f.natDegree, 2 ∣ f.coeff i ∧
        (f.coeff i).natAbs < f.natDegree.choose i * 16^(f.natDegree-i)) ∧
      0 < f.coeff 0 ∧
      f ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom:ℤ)^2) * X^i := by
  let a (j : ℕ) := ((j.centralBinom:ℤ)^2)
  let p := ∑ i ∈ range (n+1), C (a (n-i)) * X^i
  obtain ⟨a0,pa,ev,formula⟩ := family_data false a (by simp [a])
  have mv : (polyP n).coeff 0 ≠ 0 := by
    have e : polyP n = _ := formula n
    rw [e,coeff_truncRat]
    simp [a0]
  have mp : p.coeff 0 ≠ 0 := by
    dsimp only [p]
    rw [coeff_revInt]
    simpa using (pa n).ne'
  have e : (polyP n).reverse = p.map (Int.castRingHom ℚ) := by
    have e : polyP n = _ := formula n
    rw [e]
    exact reverse_trunc_eq a n (pa n).ne'
  obtain ⟨f,hf,deg,df⟩ := reverse_factor p (monic_revInt a n a0) (polyP n) g e mv div
  have pos := pos_reversed a pa n f hf (by omega) df
  have even := all_even f (reversed_even a a0 ev n f hf df)
  refine ⟨f,hf,deg,?_,pos,df⟩
  let F := f.map (algebraMap ℤ ℂ)
  have root (z : ℂ) (h : F.eval z = 0) : ‖z‖ < 16 := by
    have hz := (rev_root p f _ mp e df z h).2
    simpa only [inv_inv] using inverse_small n false z⁻¹ hz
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

/-- Initial tests outside the two binary families. -/
def H1 : Prop :=
  ∀ n d : ℕ, n < 1024 → (¬ ∃ j : ℕ, n = 2^j) → (¬ ∃ j : ℕ, n = 2^j+1) →
    Even d → 4 ≤ d → d ≤ n/2 →
    ∃ p : ℕ, p.Prime ∧ p ≤ 10000 ∧
      ∀ F : (ZMod p)[X], F.Monic → F.natDegree = d →
      ¬ F ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i

/-- Larger indices outside the two binary families. The factor and
the polynomial D must pass a simultaneous lift test modulo 32. -/
def H2 : Prop :=
  ∀ n d : ℕ, 1024 ≤ n → (¬ ∃ j : ℕ, n = 2^j) → (¬ ∃ j : ℕ, n = 2^j+1) →
    Even d → 4 ≤ d → d ≤ n/2 →
    (∀ r : ℕ, 2^r ≤ n → d ≤ n - 2^r ∨ 2^r ≤ 2*d) →
    ∀ A : ℤ[X], A.natDegree < d →
    let f := X^d + 2*A
    (∀ i < d, (f.coeff i).natAbs < d.choose i * 16^(d-i)) →
    0 < f.coeff 0 → f.coeff 0 ∣ (n.centralBinom:ℤ)^2 →
    ∀ D : (ZMod 8)[X], D.natDegree < n-d →
    (∀ i < n, (((n-i).centralBinom^2 / 4 : ℕ) : ZMod 8) =
      (X^d*D-X^(n-2*d)*(A.map (Int.castRingHom (ZMod 8)))^2 +
        2*(A.map (Int.castRingHom (ZMod 8)))*D).coeff i) →
    ∃ p : ℕ, p.Prime ∧ ¬ f.map (Int.castRingHom (ZMod p)) ∣
      ∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i

theorem main : H1 → H2 → OMA.R_OeisA115257_conjecture_R1_H1_R1.H2 := by
  intro small large n _ non g hg dg sg ev gap div
  have size := sg
  rw [degree_P] at size
  have off : ¬ ∃ j : ℕ, n = 2^j+1 := by
    rintro ⟨j,e⟩
    cases j with
    | zero => rw [e,pow_zero] at size;omega
    | succ r =>
      have ir : Irreducible (polyP n) := by rw [e];exact plus_one_irreducible r
      exact (irreducible_iff_lt_natDegree_lt ir.ne_zero ir.not_isUnit).mp ir
        g hg (Finset.mem_Ioc.mpr ⟨by omega,sg⟩) div
  obtain ⟨f,hf,deg,box,pos,df⟩ := bounded_candidate_P n g (by omega) div
  rw [deg] at box
  let F := ∑ i ∈ range (n+1), C (((n-i).centralBinom:ℤ)^2) * X^i
  have md (p : ℕ) : f.map (Int.castRingHom (ZMod p)) ∣
      ∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i := by
    have e : (∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i) =
        F.map (Int.castRingHom (ZMod p)) := by
      simp [F,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow]
    obtain ⟨w,ew⟩ := df
    change F = _ at ew
    exact ⟨w.map _,by rw [e,ew,Polynomial.map_mul]⟩
  rcases lt_or_ge n 1024 with low|high
  · obtain ⟨p,prime,_,no⟩ := small n g.natDegree low non off ev dg size
    let _ : Fact p.Prime := ⟨prime⟩
    exact no _ (hf.map _) ((hf.natDegree_map _).trans deg) (md p)
  have atzero : f.coeff 0 ∣ (n.centralBinom:ℤ)^2 := by
    have at0 : f.coeff 0 ∣ F.coeff 0 := by
      obtain ⟨w,ew⟩ := df
      change F = _ at ew
      rw [ew,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,eval_mul]
      exact dvd_mul_right _ _
    dsimp only [F] at at0
    rw [coeff_revInt (fun j => (j.centralBinom:ℤ)^2)] at at0
    simpa using at0
  obtain ⟨A,ea,da,D,dd,check⟩ := necessary_mod32 n _ (by omega) (by omega) f hf deg df
  rw [ea] at box pos atzero md
  obtain ⟨p,_,no⟩ := large n _ high non off ev dg size gap A da
    (fun i hi => (box i hi).2) pos atzero D dd check
  exact no (md p)

end OMA.R_OeisA115257_conjecture_R1_H1_R1_H2_R2
