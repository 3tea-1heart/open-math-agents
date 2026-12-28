import OMAStatements.S_oeis_a396807
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_oeis_a396807 PowerSeries Finset

abbrev R := PowerSeries (ZMod 10)
noncomputable abbrev red := PowerSeries.map (Int.castRingHom (ZMod 10))

lemma compose (A G : PowerSeries ℤ) (z : constantCoeff (red G) = 0) :
    red (psComp A G) = subst (red G) (red A) := by
  ext n
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' z),
    finsum_eq_sum_of_support_subset _ (s := range (n+1))]
  · simp only [psComp,red,coeff_map,coeff_mk,map_sum,map_mul,← map_pow,smul_eq_mul]
  · intro k h
    apply mem_range.mpr
    by_contra! e
    have v := pow_dvd_pow_of_dvd (X_dvd_iff.mpr z) k
    exact h (by dsimp only; rw [X_pow_dvd_iff.mp v n (by omega),smul_zero])

-- The error for the kth iterate is measured after clearing 1-kX.
-- Substitution preserves its order. The defining product raises it.
noncomputable def err (k : ℕ) (Y : R) := (1-(k:R)*X)*Y-X

theorem OMA.solution : type_of% @OMA.S_oeis_a396807.main := by
  rintro A ⟨z,a⟩
  let B := red A
  let F (k) := red (psIter A k)
  have bz : constantCoeff B = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply];simp [B,red,coeff_map,z]
  have f0 : F 0 = X := by simp [F,psIter,red]
  have step (k) (hk : constantCoeff (F k) = 0) : F (k+1) = subst (F k) B :=
    compose A (psIter A k) hk
  have zero (k) : constantCoeff (F k) = 0 := by
    induction k with
    | zero => rw [f0,constantCoeff_X]
    | succ k ih => rw [step k ih];exact constantCoeff_subst_eq_zero ih _ bz
  have alg : B = X + F 5 * F 6 := by simpa [B,F,red] using congrArg red a
  have carry (n : ℕ) (h : X^n ∣ err 1 B) (k) : X^n ∣ err k (F k) := by
    induction k with
    | zero => simp [f0,err]
    | succ k ih =>
      have t : HasSubst (F k) := HasSubst.of_constantCoeff_zero' (zero k)
      have m : (F k)^n ∣ (1-F k)*F (k+1)-F k := by
        have l := map_dvd (substAlgHom (R:=ZMod 10) t) h
        rw [err,Nat.cast_one,one_mul,map_pow,map_sub,map_mul,map_sub,map_one,
          substAlgHom_X,coe_substAlgHom] at l
        rw [step k (zero k)]
        exact l
      have w := (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (zero k)) n).trans m
      rw [show err (k+1) (F (k+1)) =
          (1-(k:R)*X)*((1-F k)*F (k+1)-F k) + (1+F (k+1))*err k (F k) by
        unfold err; push_cast; ring]
      exact dvd_add (dvd_mul_of_dvd_right w _) (dvd_mul_of_dvd_right ih _)
  have all (n : ℕ) : X^n ∣ err 1 B := by
    induction n with
    | zero => simp
    | succ n ih =>
      have id : (1-5*X)*(1-6*X) = (1-X:R) := by
        have ten : (10:R) = 0 := by
          rw [← map_ofNat (C (R:=ZMod 10)),show (10:ZMod 10)=0 by decide,map_zero]
        linear_combination (3*X^2-X)*ten
      have e : err 1 B = ((1-6*X)*F 6) * err 5 (F 5) + X * err 6 (F 6) := by
        norm_num [err,alg]
        linear_combination -F 5 * F 6 * id
      rw [e,pow_succ']
      exact dvd_add (mul_dvd_mul (dvd_mul_of_dvd_right (X_dvd_iff.mpr (zero 6)) _) (carry n ih 5))
        (mul_dvd_mul (dvd_refl _) (carry n ih 6))
  have geom (k j : ℕ) : coeff (j+1) (F k) = (k:ZMod 10)^j := by
    have s (i : ℕ) : coeff (i+1) (F k) - k * coeff i (F k) =
        if i+1 = 1 then 1 else 0 := by
      have v := X_pow_dvd_iff.mp (carry (i+2) (all _) k) (i+1) (by omega)
      rw [err,map_sub,sub_eq_zero,sub_mul,one_mul,mul_assoc,map_sub,← map_natCast
        (C (R:=ZMod 10)),coeff_C_mul,coeff_succ_X_mul,coeff_X] at v
      exact v
    induction j with
    | zero => simpa [coeff_zero_eq_constantCoeff_apply,zero] using s 0
    | succ j ih =>
      have t := s (j+1)
      rw [if_neg (by omega),sub_eq_zero,ih,← pow_succ'] at t
      exact t
  have it (k n : ℕ) (hn : 1 ≤ n) :
      coeff n (psIter A k) ≡ (k:ℤ)^(n-1) [ZMOD ((10:ℕ):ℤ)] := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa [F,red,coeff_map] using geom k j
  refine ⟨?_,it⟩
  intro n hn
  have u : F 1 = B := by rw [show 1=0+1 by rfl,step 0 (zero 0),f0];simp
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change coeff j.succ A ≡ 1 [ZMOD ((10:ℕ):ℤ)]
  rw [← ZMod.intCast_eq_intCast_iff]
  have q := geom 1 j
  rw [u] at q
  simpa [B,red,coeff_map] using q
