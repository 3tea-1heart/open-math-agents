import OMAStatements.S_oeis_a363184
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open OMA.S_oeis_a363184 PowerSeries Finset
noncomputable section

abbrev R := PowerSeries (ZMod 16)
def φ := PowerSeries.map (Int.castRingHom (ZMod 16))
lemma z : (16:R) = 0 := by
  rw [← map_ofNat (C (R:=ZMod 16)),show (16:ZMod 16)=0 by decide,map_zero]

-- Since 4² vanishes, only the linear term survives.
lemma first (u v : R) (k : ℕ) :
    (v+4*u)^k = v^k + k*4*u*v^(k-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,ih]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      linear_combination (k+1)*u^2*v^k*z

def term (A : PowerSeries ℤ) (n : ℕ) :=
  (-X)^n*(4*A+X^(2*n-1))^(n+1) +
  (-1)^(n+1)*X^(2*n^2+2*n-1)*Ring.inverse (1+4*X^(2*n+3)*A)^n
def P (a : R) (n : ℕ) := (-1)^n*(1-(n:R))*4*a*X^(2*n^2)

lemma pair (A : PowerSeries ℤ) (n : ℕ) (hn : 1 ≤ n) :
    φ (term A n) = P (φ A) (n+1) - P (φ A) n + 8*φ A*X^(2*n^2) := by
  let a := φ A
  have inv : φ (Ring.inverse (1+4*X^(2*n+3)*A)) = 1+4*(-(X^(2*n+3)*a)) := by
    have e := congrArg φ (Ring.mul_inverse_cancel (1+4*X^(2*n+3)*A)
      (isUnit_iff_constantCoeff.mpr (by simp)))
    have hx : φ X = X := map_X _
    rw [map_mul,map_add,map_one,map_mul,map_mul,map_ofNat,map_pow,hx] at e
    symm
    apply left_inv_eq_right_inv _ e
    change _ * (1+4*X^(2*n+3)*a) = _
    linear_combination -(X^(2*n+3)*a)^2*z
  have sign : (-1:R)^n*8=8 := by
    clear inv hn
    induction n with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,mul_right_comm,ih]
      linear_combination -z
  have e₁ : (X:R)^(2*n^2) = X^n*(X^(2*n-1))^n := by
    rw [← pow_mul,← pow_add,Nat.sub_mul,Nat.one_mul,Nat.add_sub_of_le (by nlinarith)]
    ring
  have e₂ : (X:R)^(2*n^2+2*n-1) = X^n*(X^(2*n-1))^(n+1) := by
    rw [pow_succ ((X:R)^(2*n-1)) n,← mul_assoc,← e₁,← pow_add,Nat.add_sub_assoc (by omega)]
  have e₃ : (X:R)^(2*(n+1)^2) = X^(2*n^2+2*n-1)*X^(2*n+3) := by
    rw [← pow_add]
    congr 1
    ring_nf
    omega
  have hx : φ X = X := map_X _
  simp only [term,P,map_add,map_mul,map_neg,map_one,map_ofNat,map_pow,hx,inv]
  rw [neg_eq_neg_one_mul X,mul_pow,add_comm (4*φ A),first,first,one_pow,one_pow,
    Nat.add_sub_cancel,e₃,e₂,e₁,Nat.cast_add,Nat.cast_one]
  unfold a
  linear_combination φ A*(X^n*(X^(2*n-1))^n)*sign

theorem OMA.solution : type_of% @OMA.S_oeis_a363184.main := by
  intro A h₀ h
  let a := φ A
  let S (r : ℕ) := ∑ n ∈ Icc 1 r, (X:R)^(2*n^2)
  -- All intermediate P terms cancel. P(r+1) starts past degree r.
  have eq (r : ℕ) (hr : 1 ≤ r) :
      4*coeff r a + coeff r (8*a*S r) = 0 := by
    have e := h r
    change _ = _ + ∑ n ∈ Icc 1 r, coeff r (term A n) at e
    replace e := congrArg (Int.castRingHom (ZMod 16)) e
    rw [if_neg (by omega),map_zero,map_add,map_mul,map_ofNat,map_sum] at e
    simp only [← coeff_map] at e
    rw [← map_sum (coeff (R:=ZMod 16) r)] at e
    have b : coeff r (P a (r+1)) = 0 := by
      rw [P,mul_comm,coeff_X_pow_mul',if_neg (by nlinarith)]
    have c : P a 1 = 0 := by simp [P]
    change 0 = 4*coeff r a + coeff r (∑ n ∈ Icc 1 r, φ (term A n)) at e
    rw [sum_congr rfl (fun n hn => pair A n (mem_Icc.mp hn).1),sum_add_distrib,
      sum_Icc_sub hr,← mul_sum,c,sub_zero,map_add,b,zero_add] at e
    exact e.symm
  -- Doubling the equation first removes the entire sum.
  have even : 8*a = 8 := by
    ext r
    rw [← map_ofNat (C (R:=ZMod 16)) 8,coeff_C_mul,coeff_C]
    by_cases hr : r=0
    · subst r
      change 8*(Int.castRingHom (ZMod 16)) (coeff 0 A) = _
      rw [coeff_zero_eq_constantCoeff,h₀,map_one,mul_one,if_pos rfl]
    rw [if_neg hr]
    have t := congrArg ((2:ZMod 16)*·) (eq r (by omega))
    rw [mul_add,← mul_assoc,show (2:ZMod 16)*4=8 by decide,← coeff_C_mul r _ (2:ZMod 16),
      map_ofNat,← mul_assoc,← mul_assoc,show (2:R)*8=16 by norm_num,z,
      zero_mul,zero_mul,map_zero,add_zero,mul_zero] at t
    exact t
  have mod (r : ℕ) (hr : 0<r) (b : ℤ) (hb : coeff r (S r) = b) :
      (4*coeff r A+8*b)%16=0 := by
    have e := eq r hr
    rw [even,← map_ofNat (C (R:=ZMod 16)) 8,coeff_C_mul,hb] at e
    apply Int.emod_eq_zero_of_dvd
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mp
    push_cast
    exact e
  constructor
  · intro k hk
    have e := mod (2*k^2) (by positivity) 1 (by
      unfold S
      rw [map_sum,sum_eq_single_of_mem k
        (mem_Icc.mpr ⟨hk,by nlinarith⟩),coeff_X_pow_self,Int.cast_one]
      intro j hj hne
      rw [coeff_X_pow,if_neg]
      rcases lt_or_gt_of_ne hne with h|h <;> nlinarith)
    omega
  intro r hr h'
  have e := mod r hr 0 (by
    unfold S
    rw [map_sum,Int.cast_zero]
    exact sum_eq_zero fun n _ => by rw [coeff_X_pow,if_neg (Ne.symm (h' n))])
  omega
