import OMAStatements.S_oeis_a158119
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# The continued fraction for A158119 in characteristic two

Modulo two, the second numerator vanishes. The finite denominator and the
full series therefore agree through the required degree, as do their inverses.
The first level gives F = 1 + X/F. Squaring in characteristic two doubles
the indices, so F² = F + X determines the support by repeated halving.

Source: https://oeis.org/A158119. Credit: @Solitude1312
-/

open PowerSeries OMA.S_oeis_a158119



-- The identity U - V = -U * (A - B) * V transfers the divisibility to the inverses.
private lemma inverse_congruence {R : Type*} [CommRing R] {A B U V D : R}
    (hU : U * A = 1) (hV : V * B = 1) (hd : D ∣ A - B) : D ∣ U - V := by
  obtain ⟨H, hH⟩ := hd
  refine ⟨-(U * H * V), ?_⟩
  linear_combination V * hU - U * hV - (U * V) * hH

private lemma initial : a 0 = 1 := by rw [a]; simp

private abbrev φ := Int.castRingHom (ZMod 2)
private noncomputable def F := (PowerSeries.mk a).map φ

private lemma f0 : F.constantCoeff=1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [F,coeff_map,initial,φ]

private lemma shifted (n : ℕ) : F.coeff (n+1) = (F.invOfUnit 1).coeff n := by
  let P : PowerSeries ℤ := PowerSeries.mk fun k => if _h : k<n+1 then a k else 0
  let T := convergent P 1 2 (n+1)
  have hcP : P.constantCoeff=1 := by simp [P,initial]
  have hcT : T.constantCoeff=1 := by simp [T, convergent, hcP]
  have recval : a (n + 1) = (T.invOfUnit 1).coeff n := by
    conv_lhs => rw [a]
    simp [P, T, convergent, coeff_succ_X_mul]
  have hT : T.map φ = P.map φ := by
    simp only [T, convergent, map_sub, map_mul, map_C,
      show φ (((2 : ℕ) : ℤ)^2) = 0 by decide, map_zero, zero_mul, sub_zero]
  have hdiv : (X : PowerSeries (ZMod 2))^(n+1) ∣ F-P.map φ := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    simp [F,P,coeff_map,show k ≤ n by omega]
  rw [← hT] at hdiv
  have hU := invOfUnit_mul F 1 (by simpa using f0)
  have hV := map_mul_eq_one (PowerSeries.map φ) (invOfUnit_mul T 1 (by simpa using hcT))
  have hi := X_pow_dvd_iff.mp (inverse_congruence hU hV hdiv) n (by omega)
  rw [map_sub,sub_eq_zero] at hi
  change ((PowerSeries.mk a).map φ).coeff (n+1) = _
  rw [coeff_map,coeff_mk,recval,← coeff_map,hi]

private lemma quadratic : F^2 = F + X := by
  have h : F = 1 + X * F.invOfUnit 1 := by
    ext n
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff, f0]
    | succ n => simpa [coeff_one] using shifted n
  rw [pow_two]
  calc
    F * F = (1 + X * F.invOfUnit 1) * F := congrArg (· * F) h
    _ = F + X := by rw [add_mul, one_mul, mul_assoc, invOfUnit_mul F 1 (by simpa using f0), mul_one]

-- Frobenius doubles each exponent. Away from the initial X, this
-- reduces the support question to a smaller coefficient.
lemma dyadic {B : PowerSeries (ZMod 2)} (h : B = X + B^2) (n : ℕ) (hn : 0 < n) :
    coeff n B = 1 ↔ ∃ k : ℕ, n = 2^k := by
  have sqB : B^2 = expand 2 (by decide) B := by
    simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := B) 2 (by decide)).symm
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [h,map_add,sqB,coeff_expand,coeff_X]
    by_cases e : n = 1
    · subst n; exact iff_of_true (by norm_num) ⟨0,rfl⟩
    rw [if_neg e,zero_add]
    constructor
    · intro q
      split at q
      · obtain ⟨j,hj⟩ := (ih (n/2) (by omega) (by omega)).mp q
        exact ⟨j+1,by rw [pow_succ,← hj]; omega⟩
      · exact (zero_ne_one q).elim
    · rintro ⟨_|j,rfl⟩
      · exact (e rfl).elim
      · rw [if_pos (dvd_pow_self 2 (Nat.succ_ne_zero j))]
        apply (ih _ (by omega) (by omega)).mpr
        exact ⟨j,by rw [pow_succ,Nat.mul_div_cancel _ (by decide)]⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a158119.main := by
  intro n
  by_cases e : n = 0
  · simp [e,initial]
  have eq : F = X+F^2 := by
    have two : (2:PowerSeries (ZMod 2)) = 0 := by
      rw [← map_ofNat C 2,show (2:ZMod 2)=0 by decide,map_zero]
    linear_combination -quadratic-X*two
  rw [or_iff_right e,← ZMod.intCast_eq_one_iff_odd]
  simpa [F,coeff_map,φ] using dyadic eq n (by omega)
