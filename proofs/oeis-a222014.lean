import OMAStatements.S_oeis_a222014
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

import Mathlib.RingTheory.PowerSeries.Inverse
open PowerSeries

abbrev F₂ := PowerSeries (ZMod 2)
noncomputable abbrev red := PowerSeries.map (Int.castRingHom (ZMod 2))

-- Frobenius doubles each exponent. Away from the initial X, this
-- reduces the support question to a smaller coefficient.
lemma dyadic {B : F₂} (h : B = X + B^2) (n : ℕ) (hn : 0 < n) :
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
open OMA.S_oeis_a222014 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a222014.main := by
  rintro A ⟨T,m,s⟩ n
  let B := red A
  -- Only k=0,1 survive modulo two. Every denominator is a unit.
  have z (k) (hk : 2 ≤ k) : red (T k) = 0 := by
    have h := congrArg red (m k)
    rw [map_mul,map_mul,map_mul,map_natCast,
      show (k.factorial:F₂) = 0 by
        rw [← map_natCast (C (R:=ZMod 2)),(ZMod.natCast_eq_zero_iff _ _).mpr
          (Nat.dvd_factorial (by decide) hk),map_zero],zero_mul,zero_mul] at h
    exact (IsUnit.mul_left_eq_zero (isUnit_iff_constantCoeff.mpr
      (by simp [map_prod]))).mp h
  have t : red (T 0) = 1 := by simpa using congrArg red (m 0)
  have u : red (T 1)*(1+X*B) = X*B := by simpa [B,red] using congrArg red (m 1)
  have v : B = 1 + red (T 1) := by
    ext i
    have a : coeff i B = ∑ j ∈ range (i+1), coeff i (red (T j)) := by
      simp [B,red,coeff_map,s i,map_sum]
    rw [a]
    cases i with
    | zero =>
      have w := congrArg constantCoeff u
      simp at w
      rw [sum_range_one,t,map_add,coeff_zero_eq_constantCoeff_apply (φ:=red (T 1)),w,add_zero]
    | succ i =>
      rw [sum_range_succ',sum_range_succ',sum_eq_zero (fun j _ => by
        rw [z (j+2) (by omega),map_zero])]
      simp [t,add_comm]
  have two : (2:F₂) = 0 := by
    rw [← map_ofNat (C (R:=ZMod 2)),show (2:ZMod 2) = 0 by decide,map_zero]
  have b : X*B = X+(X*B)^2 := by
    linear_combination X*(1+X*B)*v + X*u + (X^2*B-X^2*B^2)*two
  have eq := dyadic b (n+1) (by omega)
  rw [coeff_succ_X_mul] at eq
  change ((↑(coeff n A) : ZMod 2) = 1 ↔ _) at eq
  rw [ZMod.intCast_eq_one_iff_odd,Int.odd_iff] at eq
  rw [eq]
  exact exists_congr fun k => by have := Nat.two_pow_pos k; omega
