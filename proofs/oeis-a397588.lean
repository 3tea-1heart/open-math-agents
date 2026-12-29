import OMAStatements.S_oeis_a397588
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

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

theorem OMA.solution : type_of% @OMA.S_oeis_a397588.main := by
  intro A _ e n hn
  apply dyadic (B := red A) _ n hn
  have two : (2:F₂) = 0 := by
    rw [← map_ofNat (C (R:=ZMod 2)),show (2:ZMod 2) = 0 by decide,map_zero]
  have d (S : PowerSeries ℤ) : red (derivative ℤ S) = derivative (ZMod 2) (red S) := by
    ext i; simp [red,coeff_map,coeff_derivative]
  have t := congrArg red e
  rw [map_add,d,map_mul,map_pow,show red X = X by simp [red],Derivation.leibniz,derivative_X,
    derivative_pow] at t
  simpa [two,smul_eq_mul] using t
