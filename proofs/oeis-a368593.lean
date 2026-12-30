import OMAStatements.S_oeis_a368593
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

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

open OMA.S_oeis_a368593
open scoped PowerSeries

-- A² − A(−X)² is a multiple of four, which is enough for both
-- equations after canceling their common factor two.
theorem OMA.solution : type_of% @OMA.S_oeis_a368593.main := by
  rintro A ⟨S,_,d,e⟩ n
  let U := mk fun i => if Even i then 0 else coeff i A
  have g : negArg A = A-2*U := by
    ext i
    rw [negArg,coeff_mk,two_mul,map_sub,map_add]
    simp only [U,coeff_mk]
    split_ifs with h
    · simp [h.neg_one_pow]
    · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]; ring
  let W := U*(A-U)
  have r : A^2-negArg A^2 = 4*W := by rw [g]; unfold W; ring
  have two : (2 : ℤ⟦X⟧) ≠ 0 := by
    intro h; have q := congrArg constantCoeff h; norm_num [map_ofNat] at q
  have s : S^2 = A^4-2*W*(A^2+negArg A^2) := by
    apply mul_left_cancel₀ two
    linear_combination d - (A^2+negArg A^2)*r
  have a : A=1+2*X*W+X*S := by
    apply mul_left_cancel₀ two
    linear_combination e + X*r
  have z : (2:F₂) = 0 := by
    rw [← map_ofNat (C (R:=ZMod 2)),show (2:ZMod 2) = 0 by decide,map_zero]
  have b := congrArg red s
  have c := congrArg red a
  simp only [map_pow,map_add,map_sub,map_mul,map_ofNat,map_one,z,zero_mul,sub_zero,
    add_zero,show red X = X by simp [red]] at b c
  have h : red S = red A^2 := by
    apply sub_eq_zero.mp
    apply (pow_eq_zero_iff (n:=2) two_ne_zero).mp
    linear_combination b+(red A^4-red S*red A^2)*z
  have k : X*red A = X+(X*red A)^2 := by rw [h] at c; linear_combination X*c
  have t := dyadic k (n+1) (by omega)
  rw [coeff_succ_X_mul,red,coeff_map] at t
  change (((coeff n A:ℤ):ZMod 2)=1) ↔ _ at t
  rw [show (1:ZMod 2) = ((1:ℤ):ZMod 2) by simp,ZMod.intCast_eq_intCast_iff'] at t
  norm_num at t
  rw [t]
  exact exists_congr fun i => by have := Nat.one_le_two_pow (n:=i); omega
