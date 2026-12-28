import OMAReductions.R_WieferichPrime_infinite_isWieferichPrime_R1_H2_R1
import Mathlib

-- Step WieferichPrime.infinite_isWieferichPrime.R1.H2.R1.H1
-- Credit: @SultanovIlnur
-- The order of a modulo p^2 divides m and p(p-1); as p is coprime to m it divides p-1.

theorem OMA.solution : OMA.R_WieferichPrime_infinite_isWieferichPrime_R1_H2_R1.H1 := by
  intro a p m hp hpm hm ha h
  have h1 : 1 ≤ a ^ m := Nat.one_le_pow _ _ ha
  have h1' : 1 ≤ a ^ (p - 1) := Nat.one_le_pow _ _ ha
  have hmod : a ^ m ≡ 1 [MOD p ^ 2] := ((Nat.modEq_iff_dvd' h1).mpr h).symm
  have hcop : a.Coprime (p ^ 2) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hpa
    have h2 : p ∣ a ^ m - 1 := (dvd_pow_self p two_ne_zero).trans h
    have h3 : p ∣ a ^ m := dvd_pow hpa hm.ne'
    have h4 : p ∣ 1 := by
      have h5 := Nat.dvd_sub h3 h2
      rwa [Nat.sub_sub_self h1] at h5
    exact hp.one_lt.ne' (Nat.dvd_one.mp h4)
  have ht : Nat.totient (p ^ 2) = p * (p - 1) := by
    rw [Nat.totient_prime_pow hp two_pos]
    norm_num
  have heul : a ^ (p * (p - 1)) ≡ 1 [MOD p ^ 2] := by
    rw [← ht]
    exact Nat.ModEq.pow_totient hcop
  have hx1 : (a : ZMod (p ^ 2)) ^ m = 1 := by
    have h6 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    push_cast at h6
    exact h6
  have hx2 : (a : ZMod (p ^ 2)) ^ (p * (p - 1)) = 1 := by
    have h6 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr heul
    push_cast at h6
    exact h6
  have hord : orderOf (a : ZMod (p ^ 2)) ∣ p - 1 := by
    have d1 := orderOf_dvd_of_pow_eq_one hx1
    have d2 := orderOf_dvd_of_pow_eq_one hx2
    have d3 := Nat.dvd_gcd d1 d2
    rw [Nat.Coprime.gcd_mul_left_cancel_right (p - 1) hpm] at d3
    exact d3.trans (Nat.gcd_dvd_right _ _)
  have hx3 : (a : ZMod (p ^ 2)) ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord
  have hmod3 : a ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact hx3
  exact (Nat.modEq_iff_dvd' h1').mp hmod3.symm
