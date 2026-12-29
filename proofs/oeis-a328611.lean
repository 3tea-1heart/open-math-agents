import OMAStatements.S_oeis_a328611
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

open Polynomial
noncomputable section

-- Work directly over ℚ. These are the two coordinates of (X+t)^n
-- in the basis 1,t with t² = t+1.
def pair : ℕ → ℚ[X] × ℚ[X]
  | 0 => (1,0)
  | n+1 => let (u,v) := pair n; (X*u+v,u+(X+1)*v)
def U (n) := (pair n).1
def V (n) := (pair n).2
def P (n) := U n - V n
def D : ℚ[X] := X^2+(X-1)
lemma u (n) : U (n+1) = X*U n+V n := rfl
lemma v (n) : V (n+1) = U n+(X+1)*V n := rfl

lemma product (n k : ℕ) :
    U (n+k) = U n*U k + V n*V k ∧
    V (n+k) = U n*V k + V n*U k + V n*V k := by
  induction k with
  | zero => simp [U,V,pair]
  | succ k ih =>
    rw [← Nat.add_assoc,u (n+k),v (n+k),ih.1,ih.2,u k,v k]
    constructor <;> ring

lemma degrees (n : ℕ) : (U (n+1)).natDegree = n+1 ∧ (V (n+1)).natDegree ≤ n := by
  induction n with
  | zero => simp [U,V,pair]
  | succ n ih =>
    have nz : U (n+1) ≠ 0 := by intro h; simpa [h] using ih.1
    rw [u (n+1),v (n+1)]
    constructor
    · rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_mul nz,ih.1]
      rw [natDegree_X_mul nz,ih.1]; omega
    · apply natDegree_add_le_of_degree_le ih.1.le
      refine natDegree_mul_le.trans ?_
      have e : (X+1 : ℚ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1:ℚ)
      omega

lemma dif (n : ℕ) :
    (U (n+1)).derivative = C (n+1:ℚ)*U n ∧
    (V (n+1)).derivative = C (n+1:ℚ)*V n := by
  induction n with
  | zero => simp [U,V,pair]
  | succ n ih =>
    rw [u (n+1),v (n+1)]
    simp only [derivative_add,derivative_mul,derivative_X,derivative_one,ih.1,ih.2]
    simp only [u n,v n,Nat.cast_succ,map_add,map_one]
    constructor <;> ring

lemma recP (n : ℕ) : P (n+2) + D*P n = (2*X+1)*P (n+1) := by
  unfold P D
  rw [u (n+1),v (n+1),u n,v n]; ring

lemma cop (n : ℕ) : IsCoprime (P (n+1)) D := by
  induction n with
  | zero =>
    refine ⟨-(X+2),1,?_⟩
    simp [D,P,U,V,pair]; ring
  | succ n ih =>
    apply IsCoprime.of_add_mul_left_left (z := P n)
    rw [recP]
    refine IsCoprime.mul_left ?_ ih
    refine ⟨C ((5:ℚ)⁻¹)*(2*X+1),-4*C ((5:ℚ)⁻¹),?_⟩
    unfold D
    have e : (5:ℚ[X])*C ((5:ℚ)⁻¹) = 1 := by
      rw [← map_ofNat (C (R:=ℚ)),← map_mul]; norm_num
    linear_combination e

lemma mon : D.Monic := by
  apply monic_X_pow_add
  rw [← map_one (C (R:=ℚ)),degree_X_sub_C]
  decide

-- The monic denominator is already in lowest terms at every step.
lemma reduced (r : RatFunc ℚ) (p q : ℚ[X]) (m : q.Monic) (c : IsCoprime p q)
    (h : r = algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) :
    r.num = p ∧ r.denom = q := by
  have e := (RatFunc.num_mul_eq_mul_denom_iff m.ne_zero).mpr h
  have d : r.denom = q := by
    apply eq_of_monic_of_associated r.monic_denom m
    apply associated_of_dvd_dvd
    · exact (RatFunc.isCoprime_num_denom r).symm.dvd_of_dvd_mul_left ⟨p,by rw [e,mul_comm]⟩
    · exact c.symm.dvd_of_dvd_mul_left ⟨r.num,by rw [← e,mul_comm]⟩
  rw [d] at e
  exact ⟨mul_right_cancel₀ m.ne_zero e,d⟩

open OMA.S_oeis_a328611 hiding derivative
def R (n : ℕ) := OMA.S_oeis_a328611.derivative^[n] f
abbrev L := algebraMap ℚ[X] (RatFunc ℚ)
lemma form (n : ℕ) : ∃ a : ℚ, a ≠ 0 ∧ (R n).num = C a * P (n+1) ∧
    (R n).denom = D^(n+1) := by
  have conclude (i : ℕ) (a : ℚ) (ha : a ≠ 0)
      (h : R i = L (C a*P (i+1)) / L (D^(i+1))) :
      (R i).num = C a*P (i+1) ∧ (R i).denom = D^(i+1) := by
    refine reduced _ _ _ (mon.pow _) (IsCoprime.mul_left ?_ (cop i)).pow_right h
    exact ⟨C a⁻¹,0,by rw [← map_mul,inv_mul_cancel₀ ha,map_one,zero_mul,add_zero]⟩
  induction n with
  | zero =>
    refine ⟨1,one_ne_zero,conclude 0 1 one_ne_zero ?_⟩
    have b : P 1 = -(1-X) := by simp [P,U,V,pair] <;> ring
    have d : D = -(1-X-X^2) := by unfold D; ring
    simp only [R,Function.iterate_zero_apply,f,L,Nat.zero_add,map_one,one_mul,pow_one,b,d,map_neg,neg_div_neg_eq]
  | succ n ih =>
    obtain ⟨a,ha,b,d⟩ := ih
    have g : -(a*(n+1)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero ha (by positivity))
    refine ⟨_,g,conclude _ _ g ?_⟩
    rw [show R (n+1) = OMA.S_oeis_a328611.derivative (R n) from Function.iterate_succ_apply' _ _ _]
    unfold OMA.S_oeis_a328611.derivative
    rw [b,d]
    have der : (P (n+1)).derivative = C (n+1:ℚ)*P n := by
      rw [P,derivative_sub,(dif n).1,(dif n).2,P,mul_sub]
    have dD : D.derivative = 2*X+1 := by simp [D,derivative_pow,map_ofNat] <;> ring
    have num : (C a*P (n+1)).derivative * D^(n+1) - C a*P (n+1)*(D^(n+1)).derivative =
        C (-(a*(n+1)))*P (n+2)*D^n := by
      rw [derivative_C_mul,der,derivative_pow_succ,dD,map_neg,map_mul,pow_succ]
      linear_combination C a * C (n+1:ℚ) * D^n * recP n
    rw [num,div_eq_div_iff (pow_ne_zero _ (RatFunc.algebraMap_ne_zero (pow_ne_zero _ mon.ne_zero)))
      (RatFunc.algebraMap_ne_zero (pow_ne_zero _ mon.ne_zero))]
    simp only [L,map_mul,map_pow]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a328611.main := by
  intro k hk
  obtain _ | j := k
  · omega
  let k := j+1
  obtain ⟨hu,hv⟩ := degrees j
  obtain ⟨a,ha,h,_⟩ := form (2*k-1)
  have factor : P (2*k-1+1) = U k * (U k - C 2*V k) := by
    rw [show 2*k-1+1 = k+k by omega,P,(product k k).1,(product k k).2,map_ofNat]
    ring
  refine ⟨C (((2*k-1).factorial:ℚ)⁻¹)* (C a*U k),U k-C 2*V k,?_,?_,?_⟩
  · unfold row
    rw [show OMA.S_oeis_a328611.derivative^[2*k-1] f = R (2*k-1) from rfl,h,factor,mul_assoc,mul_assoc]
  · rw [natDegree_C_mul (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))),
        natDegree_C_mul ha]
    exact hu
  · rw [natDegree_sub_eq_left_of_natDegree_lt,hu]
    exact (natDegree_C_mul_le 2 _).trans_lt (by unfold k;omega)
