import OMAStatements.S_oeis_a268301
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.LinearCombination
open OMA.S_oeis_a268301 PowerSeries Finset

-- In characteristic two, b=X+b² propagates a nonzero coefficient
-- precisely along the doubling chain starting at 1.
lemma chain {b : PowerSeries (ZMod 2)} (h : b=X+b^2) (n : ℕ) (l : 0<n) :
    coeff n b=1 ↔ ∃ k : ℕ, n=2^k := by
  have s : b^2=expand 2 (by decide) b := by
    simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f:=b) 2 (by decide)).symm
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [h,map_add,coeff_X,s,coeff_expand]
    by_cases t : n=1
    · subst n; simp; exact ⟨0,rfl⟩
    rw [if_neg t,zero_add]
    constructor
    · split
      · intro e
        obtain ⟨k,q⟩ := (ih (n/2) (by omega) (by omega)).mp e
        exact ⟨k+1,by rw [pow_succ]; omega⟩
      simp
    rintro ⟨_|k,u⟩
    · exact (t u).elim
    rw [pow_succ] at u
    rw [if_pos (by omega)]
    exact (ih (n/2) (by omega) (by omega)).mpr ⟨k,by omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a268301.main := by
  intro B z eq
  let f := map (Int.castRingHom (ZMod 4))
  have g : (4:PowerSeries (ZMod 4)) = 0 := by
    rw [← map_ofNat (C (R:=ZMod 4)),show (4:ZMod 4)=0 by decide,map_zero]
  have inv : f (Ring.inverse B)*f B=1 := by
    rw [← map_mul,mul_comm,Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr
      (by rw [z]; exact isUnit_one)),map_one]
  -- All factors past the first reduce to 1 modulo four.
  have q : 2*(1-f (Ring.inverse B)-X*f B)=0 := by
    ext r
    have t := congrArg (Int.castRingHom (ZMod 4)) (eq r)
    rw [← coeff_map,map_prod,prod_eq_single_of_mem 1 (by simp)] at t
    · have e : 2*(1-f (Ring.inverse B)-X*f B) =
          1+(1-2*X*f B)*(1-2*f (Ring.inverse B)) := by
        linear_combination -X*f (Ring.inverse B)*f B*g
      simp only [map_mul,map_sub,map_one,map_pow,map_ofNat,map_X,g,show 2*1-1=1 by rfl,
        Nat.sub_self,pow_zero,pow_one,zero_mul,sub_zero,one_mul,mul_one] at t
      rw [e,map_add,coeff_one,← t,map_zero]
      split <;> simp
    intro n hn u
    have := (mem_Icc.mp hn).1
    have a : (2:PowerSeries (ZMod 4))^(2*n-1)=0 := by
      rw [show 2*n-1=2+(2*n-3) by omega,pow_add,show (2:PowerSeries (ZMod 4))^2=4 by norm_num,g,zero_mul]
    simp [map_ofNat,g,zero_pow (show n≠0 by omega),a]
  let p := map (Int.castRingHom (ZMod 2))
  have cancel (v : PowerSeries ℤ) (h : f (2*v) = 0) : p v = 0 := by
    ext i
    have d := congrArg (coeff i) h
    rw [coeff_map,map_zero] at d
    have u := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp d
    rw [← map_ofNat (C (R:=ℤ)),coeff_C_mul] at u
    rw [map_zero,coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by omega)
  have e : p B = 1+X*(p B)^2 := by
    have d := cancel (B-(1+X*B^2)) (by
      have hx : f X=X := map_X _
      simp only [hx,map_mul,map_sub,map_ofNat,map_add,map_one,map_X,map_pow]
      linear_combination f B*q + 2*inv)
    simpa [p,sub_eq_zero] using d
  intro n
  rw [← ZMod.intCast_eq_one_iff_odd,show ((coeff n B:ℤ):ZMod 2)=coeff n (p B) from rfl]
  have v : X*p B = X+(X*p B)^2 := by
    linear_combination X*e
  rw [← coeff_succ_X_mul,chain v _ (by omega)]
  exact exists_congr fun k => by have := Nat.one_le_pow k 2 (by decide); omega
