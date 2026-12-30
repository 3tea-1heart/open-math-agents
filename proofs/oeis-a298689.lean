import OMAStatements.S_oeis_a298689
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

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

-- Source: https://oeis.org/A298689 (Paul D. Hanna)
-- Credit: @Volkopat (statement #22014, proof #31477)
-- Credit: @kernl (#119361) and @Carson1903 (batch #175047)
-- Credit: @StarrySky123123 (general dilation orbit and consecutive factors)
open OMA.S_oeis_a298689 Finset
/-- Two consecutive factors divide every square-row binomial coefficient. -/
theorem consecutive (n : ℕ) (hn : 2 ≤ n) : n * (n + 1) ∣ Nat.choose (n ^ 2) n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show (2+j)^2 = (1+j)*(2+j)+(2+j) by ring, Nat.choose_mul_add (by omega),
    show (1+j)*(2+j)+(2+j)-1 = (2+j)*(1+j)+(1+j) by rw [mul_comm (1+j)]; omega,
    show 2+j-1 = 1+j by omega, Nat.choose_mul_add (by omega),
    show 1+j+1 = 2+j by omega, ← mul_assoc]
  exact dvd_mul_right ..

theorem OMA.solution : type_of% @OMA.S_oeis_a298689.main := by
  intro A R ⟨hinv, h⟩ m hm
  let B := red A
  let T := red R
  have inv : B * T = 1 := by rw [← map_mul, hinv, map_one]
  have reduce : B = 1 + X * T := by
    ext n
    rw [coeff_map, h n, map_sum]
    cases n with
    | zero => simp
    | succ n =>
      rw [← sum_subset (range_mono (by omega : 2 ≤ n + 1 + 1)) (by
        intro k _ hk
        have hk' : 2 ≤ k := Nat.le_of_not_gt (mt mem_range.mpr hk)
        have dv := (Nat.even_mul_succ_self k).two_dvd.trans (consecutive k hk')
        rw [map_mul, map_natCast, (ZMod.natCast_eq_zero_iff _ 2).mpr dv, zero_mul])]
      rw [sum_range_succ, sum_range_one, map_add, coeff_succ_X_mul]
      simp [T, red]

  have two : (2:F₂) = 0 := by
    rw [← map_ofNat (C (R:=ZMod 2)),show (2:ZMod 2) = 0 by decide,map_zero]
  rw [← ZMod.intCast_eq_one_iff_odd]
  refine dyadic (B:=B) ?_ m hm
  linear_combination -B*reduce - X*inv - X*two
