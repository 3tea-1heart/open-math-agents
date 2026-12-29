import OMAStatements.S_oeis_a107099
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Data.ZMod.Basic
-- Source: https://oeis.org/A107099 (Paul D. Hanna)
-- Credit: @Volkopat (statement #19288 and first LTS proof #24988)
-- Credit: @algiadev8 (site receipt 11049) and @PhantasticUniverse (batch #187015)
-- Credit: @StarrySky123123 (general support theorem for self-compositions)
-- Source: https://github.com/the-omega-institute/trureturing/pull/19258 (earlier related work)
open OMA.S_oeis_a107099 PowerSeries Finset

-- In characteristic three each allowed power just dilates the
-- support. At a forbidden degree only the two linear terms remain.
theorem OMA.solution : type_of% @OMA.S_oeis_a107099.main := by
  rintro A ⟨z,l,c⟩ n hn
  let f := Int.castRingHom (ZMod 3)
  let F := PowerSeries.map f A
  have a : coeff 0 F = 0 := by simp [F,z]
  have b : coeff 1 F = 1 := by simp [F,l]
  change coeff n A ≡ 0 [ZMOD ((3:ℕ):ℤ)]
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_zero]
  change coeff n F = 0
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n = 0
    · subst n; exact a
    have p : n ≠ 1 := fun h => hn ⟨0,h⟩
    have q : n ≠ 3 := fun h => hn ⟨1,h⟩
    have d := congrArg (coeff n) c
    rw [psComp,coeff_mk,map_add,coeff_X,if_neg p,show (4:PowerSeries ℤ) = C 4 from rfl,
      coeff_C_mul,coeff_X_pow,if_neg q,mul_zero,add_zero] at d
    have s : ∑ i ∈ range (n+1), coeff i F * coeff n (F ^ i) = 0 := by
      simpa only [F,← map_pow,coeff_map,map_sum,map_mul,map_zero] using congrArg f d
    rw [sum_range_succ,sum_eq_single 1] at s
    · have u : coeff n (F^n) = 1 := by
        have h := eq_shift_mul_X_add_const F
        rw [← coeff_zero_eq_constantCoeff,a,map_zero,add_zero] at h
        rw [h,mul_pow,coeff_mul_X_pow',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff,
          map_pow,constantCoeff_mk,zero_add,b,one_pow]
      apply (show IsUnit (2:ZMod 3) by decide).mul_left_cancel
      simpa only [b,pow_one,one_mul,u,mul_one,two_mul,mul_zero] using s
    · intro i hi h
      rw [mem_range] at hi
      by_cases g : ∃ k : ℕ, i = 3^k
      · obtain ⟨k,rfl⟩ := g
        have z' : 0 < 3^k := Nat.pow_pos (by decide)
        have u : F^(3^k) = PowerSeries.map (iterateFrobenius _ 3 k)
            (expand (3^k) z'.ne' F) :=
          (MvPowerSeries.map_iterateFrobenius_expand 3 (by decide) F k).symm
        rw [u,coeff_map _ n,coeff_expand]
        split_ifs with t
        · have small : n / 3^k < n := Nat.div_lt_self (by omega) (by omega)
          rw [ih _ small ?_,map_zero,mul_zero]
          rintro ⟨m,b'⟩
          exact hn ⟨k+m,by rw [pow_add,← b',Nat.mul_div_cancel' t]⟩
        rw [map_zero,mul_zero]
      rw [ih i hi g,zero_mul]
    simp; omega
