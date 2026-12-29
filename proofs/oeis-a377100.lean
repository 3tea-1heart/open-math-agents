import OMAStatements.S_oeis_a377100
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination

open OMA.S_oeis_a377100 PowerSeries

abbrev R := PowerSeries (ZMod 3)

theorem OMA.solution : type_of% @OMA.S_oeis_a377100.main := by
  rintro A ⟨z,o,h⟩
  let f := Int.castRingHom (ZMod 3)
  let B := PowerSeries.map f A
  have e (m) (p : m≠0) : psSubPow A m=expand m p A := by
    ext; simp [psSubPow,coeff_expand]
  rw [e 2 two_ne_zero,e 3 three_ne_zero] at h
  have a := congrArg (PowerSeries.map f) h
  simp only [map_add,map_mul,map_pow,map_expand] at a
  have tri : expand 3 three_ne_zero B = B^3 := by
    simpa [PowerSeries.expand] using MvPowerSeries.map_frobenius_expand (f:=B) 3 (by decide)
  rw [tri] at a
  have u : coeff 1 B=1 := by simp [B,coeff_map,o]
  obtain ⟨b,p⟩ : X ∣ B := X_dvd_iff.mpr (by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [B,coeff_map,z])
  have b0 : constantCoeff b=1 := by
    rw [p,coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply] at u; exact u
  have bn : b ≠ 0 := fun g => by simp [g] at b0
  let c := expand 2 two_ne_zero b
  have q : b^2=(1-X*b)*c := by
    change B * expand 2 two_ne_zero B = B^3+B^2*expand 2 two_ne_zero B at a
    rw [p,map_mul,expand_X] at a
    apply mul_left_cancel₀ (show (X:R)^3*b ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) bn)
    unfold c
    linear_combination -a
  -- After removing the initial X, the error is multiplied by a unit
  -- when both its argument and its order are doubled.
  let T := (1-X)*b-1
  let U := (1-X)*b+1+X*(1-X)*c
  have unit : IsUnit U := by
    apply isUnit_iff_constantCoeff.mpr
    simpa [U,b0] using (by decide : IsUnit ((1:ZMod 3)+1))
  have r : T*U=expand 2 two_ne_zero T := by
    have t : (3:R) = 0 := by
      rw [← map_ofNat (C (R:=ZMod 3)),show (3:ZMod 3)=0 by decide,map_zero]
    unfold T U
    rw [map_sub,map_mul,map_sub,expand_X,map_one]
    unfold c at *
    linear_combination (1-X)^2*q+X*(X-1)*expand 2 two_ne_zero b*t
  have div (k : ℕ) : X^(k+1) ∣ T := by
    induction k with
    | zero => rw [pow_one]; exact X_dvd_iff.mpr (by simp [T,b0])
    | succ k ih =>
      have d := map_dvd (expand 2 two_ne_zero (R:=ZMod 3)) ih
      rw [map_pow,expand_X,← pow_mul,← r] at d
      rw [← unit.dvd_mul_right]
      exact (pow_dvd_pow X (by omega : k.succ+1≤2*(k+1))).trans d
  have g : (1-X)*b=1 := sub_eq_zero.mp (show T=0 by
    ext i; rw [map_zero]; exact X_pow_dvd_iff.mp (div i) i (by omega))
  have all (i : ℕ) : coeff i b=1 := by
    induction i with
    | zero => simpa [coeff_zero_eq_constantCoeff_apply] using b0
    | succ i ih =>
      have l := congrArg (coeff (i+1)) g
      rw [sub_mul,one_mul,map_sub,coeff_succ_X_mul,coeff_one,if_neg (by omega),sub_eq_zero] at l
      exact l.trans ih
  rintro (_|i) hi
  · omega
  change coeff (i+1) A ≡ 1 [ZMOD ((3:ℕ):ℤ)]
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_one]
  change coeff (i+1) B=1
  rw [p,coeff_succ_X_mul,all]
