import OMAStatements.S_oeis_a249833
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Choose.Cast

open OMA.S_oeis_a249833 PowerSeries
open scoped PowerSeries
noncomputable section

-- As in the earlier solution, use the exponential generating function
-- of a row and differentiate after the change of variable y = log B.
def T (n : ℕ) : ℚ⟦X⟧ := mk fun k => (R n k:ℚ)/k.factorial
def H := 1+X*exp ℚ

lemma step (n) : T (n+1) = derivative ℚ (H*T n) := by
  ext q
  have p : coeff q (T n*exp ℚ) =
      (∑ k ∈ Finset.range (q+1), (q.choose k:ℚ)*R n k)/q.factorial := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,div_eq_mul_inv,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [T,coeff_mk,coeff_exp,Nat.cast_choose ℚ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    simp only [Algebra.algebraMap_self,RingHom.id_apply]
    field_simp
  rw [coeff_derivative,H,add_mul,one_mul,map_add,mul_assoc,coeff_succ_X_mul,
    mul_comm (exp ℚ),p,T,T,coeff_mk,coeff_mk,R,Nat.factorial_succ]
  push_cast
  field_simp

theorem OMA.solution : type_of% @OMA.S_oeis_a249833.main := by
  intro B z e n
  let L := logOf B
  have l : constantCoeff L=0 := constantCoeff_logOf z
  have s := HasSubst.of_constantCoeff_zero' l
  have cc (f : ℚ⟦X⟧) : constantCoeff (subst L f : ℚ⟦X⟧)=constantCoeff f := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_subst' s,finsum_eq_single _ 0] <;> simp_all
  have c := PowerSeries.mul_inv_cancel B (by simp [z])
  have d : derivative ℚ L*B=derivative ℚ B := by
    have t : HasSubst (B-1) := HasSubst.of_constantCoeff_zero' (by simp [z])
    have r : derivative ℚ (log ℚ)*(1+X)=1 := by
      rw [deriv_log,mul_add,mul_one]; ext i; cases i <;> simp [coeff_succ_mul_X,pow_succ]
    have m := congrArg (substAlgHom t) r
    rw [map_mul,map_add,map_one,substAlgHom_X,coe_substAlgHom t,show 1+(B-1)=B by ring] at m
    rw [show L = _ from logOf_eq B,derivative_subst t,map_sub,derivative_one,sub_zero]
    linear_combination derivative ℚ B*m
  have b : subst L (exp ℚ) = B := by
    apply mul_right_cancel₀ (right_ne_zero_of_mul_eq_one c)
    rw [c]
    apply derivative.ext
    · rw [Derivation.leibniz,derivative_inv',derivative_subst s,derivative_exp,← d,
        derivative_one,smul_eq_mul,smul_eq_mul]
      linear_combination (-subst L (exp ℚ)*B⁻¹*derivative ℚ L)*c
    · simp [cc,constantCoeff_inv,z]
  have h : subst L H = derivative ℚ L := by
    apply mul_right_cancel₀ (left_ne_zero_of_mul_eq_one c)
    rw [d,e,H,← coe_substAlgHom s,map_add,map_mul,map_one,substAlgHom_X,coe_substAlgHom,b]
    unfold L; ring
  have key (i) : (derivative ℚ)^[i+1] B = subst L (H*T i) := by
    induction i with
    | zero =>
      rw [Function.iterate_one,subst_mul s,h,show T 0=exp ℚ by ext; simp [T,R,coeff_exp],b,d]
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih,derivative_subst s,← step,subst_mul s,h,mul_comm]
  have y := congrArg constantCoeff (key n)
  rw [constantCoeff_iterate_derivative,cc,map_mul,H,map_add,map_mul,constantCoeff_X,
    zero_mul,add_zero,map_one,one_mul,← coeff_zero_eq_constantCoeff_apply,T,coeff_mk] at y
  simpa [mul_comm] using y.symm
