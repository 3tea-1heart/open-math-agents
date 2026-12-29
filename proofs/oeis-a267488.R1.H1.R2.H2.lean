/- Complete standalone proof of the seven-adic branch of OEIS A267488, 2026-12-29.
    Original target: oeis-a267488.R1.H1.R2.H2. No external submissions. -/
import OMAReductions.R_oeis_a267488_R1_H1_R2
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! Source module AlternatingVandermonde -/
section SourceModule0
open Polynomial
open scoped BigOperators
namespace PadeAux

/-- Signed binomial transform of a shifted row; a rational-analysis-free identity
    used in the integral-free Padé remainder proof. -/
theorem alternating_vandermonde (r A s : ℕ) :
    (∑ h ∈ Finset.range (r+1), (-1:ℤ)^h*(r.choose h:ℤ)*((A+h).choose s:ℤ)) =
    if r ≤ s then (-1:ℤ)^r*(A.choose (s-r):ℤ) else 0 := by
  let Xz : ℤ[X] := X
  have hbase : -(1+Xz)+1= -Xz := by ring
  have hsum :
      C ((-1:ℤ)^r) * (Xz^r * (1+Xz)^A) =
      ∑ h ∈ Finset.range (r+1), C ((-1:ℤ)^h*(r.choose h:ℤ)) * (1+Xz)^(A+h) := by
    calc
      C ((-1:ℤ)^r) * (Xz^r * (1+Xz)^A) =
          (-(1+Xz)+1)^r * (1+Xz)^A := by
        rw [hbase,neg_pow Xz,C_pow,map_neg,map_one,mul_assoc]
      _ = (∑ h∈Finset.range (r+1), (-(1+Xz))^h * 1^(r-h) * (r.choose h:ℤ[X])) * (1+Xz)^A := by
        rw [add_pow]
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro h hh
        rw [neg_pow,one_pow,mul_one,C_mul,C_pow,map_neg,map_one,map_natCast,pow_add]
        ring
  have hc := congrArg (fun p:ℤ[X] => p.coeff s) hsum
  dsimp [Xz] at hc
  rw [coeff_C_mul,coeff_X_pow_mul',finsetSum_coeff] at hc
  simp only [coeff_C_mul,coeff_one_add_X_pow] at hc
  by_cases h:r ≤ s
  · simpa [h] using hc.symm
  · simpa [h] using hc.symm

end PadeAux

end SourceModule0

/-! Source module PadeCoefficients -/
section SourceModule1

open scoped BigOperators
namespace PadeAux

theorem coeff_factorial_identity (A r h s : ℕ) (hh : h≤r) :
    r.factorial*(r+s+1).factorial*A.factorial*
      (A+2*r+1).choose (r-h)*(A+h).choose h*(A+r+h+1).choose (r+s+1) =
    (A+2*r+1).factorial*s.factorial*r.choose h*(A+h).choose s := by
  by_cases hs:s≤A+h
  · have h1 := Nat.choose_mul_factorial_mul_factorial (show r-h≤A+2*r+1 by omega)
    rw [show A+2*r+1-(r-h)=A+r+h+1 by omega] at h1
    have h2 := Nat.choose_mul_factorial_mul_factorial (show h≤A+h by omega)
    rw [show A+h-h=A by omega] at h2
    have h3 := Nat.choose_mul_factorial_mul_factorial (show r+s+1≤A+r+h+1 by omega)
    rw [show A+r+h+1-(r+s+1)=A+h-s by omega] at h3
    have h4 := Nat.choose_mul_factorial_mul_factorial hh
    have h5 := Nat.choose_mul_factorial_mul_factorial hs
    apply Nat.mul_right_cancel (m := (r-h).factorial*h.factorial*(A+h-s).factorial) (by positivity)
    calc
      _ = r.factorial*((A+h).choose h*h.factorial*A.factorial)*
            ((A+2*r+1).choose (r-h)*(r-h).factorial)*
            ((A+r+h+1).choose (r+s+1)*(r+s+1).factorial*(A+h-s).factorial) := by ring
      _ = r.factorial*(A+h).factorial*
            ((A+2*r+1).choose (r-h)*(r-h).factorial*(A+r+h+1).factorial) := by
        rw [h2,h3]
        ring
      _ = r.factorial*(A+h).factorial*(A+2*r+1).factorial := by rw [h1]
      _ = (r.choose h*h.factorial*(r-h).factorial)*
            ((A+h).choose s*s.factorial*(A+h-s).factorial)*(A+2*r+1).factorial := by
        rw [h4,h5]
      _ = _ := by ring
  · rw [Nat.choose_eq_zero_of_lt (show A+h<s by omega),
        Nat.choose_eq_zero_of_lt (show A+r+h+1<r+s+1 by omega)]
    ring

def padeCoeff (A r s : ℕ) : ℤ :=
    ∑ h∈Finset.range (r+1), (-1:ℤ)^h*((A+2*r+1).choose (r-h):ℤ)*
      ((A+h).choose h:ℤ)*((A+r+h+1).choose (r+s+1):ℤ)

theorem pade_coeff_scaled (A r s : ℕ) :
    (r.factorial:ℤ)*((r+s+1).factorial:ℤ)*(A.factorial:ℤ)*padeCoeff A r s =
      ((A+2*r+1).factorial:ℤ)*(s.factorial:ℤ)*
      (if r ≤ s then (-1:ℤ)^r*(A.choose (s-r):ℤ) else 0) := by
  unfold padeCoeff
  rw [← alternating_vandermonde r A s, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  have H := coeff_factorial_identity A r h s (by simpa using (Finset.mem_range.mp hh))
  have H' : (r.factorial:ℤ)*((r+s+1).factorial:ℤ)*(A.factorial:ℤ)*
    ((A+2*r+1).choose (r-h):ℤ)*((A+h).choose h:ℤ)*((A+r+h+1).choose (r+s+1):ℤ) =
    ((A+2*r+1).factorial:ℤ)*(s.factorial:ℤ)*(r.choose h:ℤ)*((A+h).choose s:ℤ) := by
    exact_mod_cast H
  calc
    _ = (-1:ℤ)^h * ((r.factorial:ℤ)*((r+s+1).factorial:ℤ)*(A.factorial:ℤ)*
        ((A+2*r+1).choose (r-h):ℤ)*((A+h).choose h:ℤ)*((A+r+h+1).choose (r+s+1):ℤ)) := by ring
    _ = (-1:ℤ)^h * (((A+2*r+1).factorial:ℤ)*(s.factorial:ℤ)*(r.choose h:ℤ)*((A+h).choose s:ℤ)) := by rw [H']
    _ = _ := by ring

theorem pade_coeff_vanish (A r s : ℕ) (hs:s<r) : padeCoeff A r s=0 := by
  have H := pade_coeff_scaled A r s
  rw [if_neg (by omega : ¬r ≤ s),mul_zero] at H
  have hf : (r.factorial:ℤ)*((r+s+1).factorial:ℤ)*(A.factorial:ℤ) ≠ 0 := by positivity
  exact (mul_eq_zero.mp H).resolve_left hf

end PadeAux

namespace PadeAux

theorem coeff_tail_factorial_identity (A r l : ℕ) (hl:l≤A) :
    r.factorial*(r+(r+l)+1).factorial*A.factorial*
    (A+2*r+1).choose (A-l)*(r+l).choose r =
    (A+2*r+1).factorial*(r+l).factorial*A.choose l := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show A-l≤A+2*r+1 by omega)
  rw [show A+2*r+1-(A-l)=r+(r+l)+1 by omega] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (show r≤r+l by omega)
  rw [show r+l-r=l by omega] at h2
  have h3 := Nat.choose_mul_factorial_mul_factorial hl
  apply Nat.mul_right_cancel (m := (A-l).factorial*l.factorial) (by positivity)
  calc
    _ = ((A+2*r+1).choose (A-l)*(A-l).factorial*(r+(r+l)+1).factorial)*
        ((r+l).choose r*r.factorial*l.factorial)*A.factorial := by ring
    _ = (A+2*r+1).factorial*(r+l).factorial*A.factorial := by rw [h1,h2]
    _ = (A+2*r+1).factorial*(r+l).factorial*(A.choose l*l.factorial*(A-l).factorial) := by rw [h3]
    _ = _ := by ring

theorem pade_coeff_tail (A r l:ℕ) (hl:l≤A) :
    padeCoeff A r (r+l) = (-1:ℤ)^r*((A+2*r+1).choose (A-l):ℤ)*((r+l).choose r:ℤ) := by
  have H := pade_coeff_scaled A r (r+l)
  rw [if_pos (by omega : r≤r+l),show r+l-r=l by omega] at H
  have T := coeff_tail_factorial_identity A r l hl
  have T' : (r.factorial:ℤ)*((r+(r+l)+1).factorial:ℤ)*(A.factorial:ℤ)*
      ((A+2*r+1).choose (A-l):ℤ)*((r+l).choose r:ℤ) =
      ((A+2*r+1).factorial:ℤ)*((r+l).factorial:ℤ)*(A.choose l:ℤ) := by exact_mod_cast T
  have hf : (r.factorial:ℤ)*((r+(r+l)+1).factorial:ℤ)*(A.factorial:ℤ) ≠0 := by positivity
  apply mul_left_cancel₀ hf
  calc
    _ = ((A+2*r+1).factorial:ℤ)*((r+l).factorial:ℤ)*((-1:ℤ)^r*(A.choose l:ℤ)) := H
    _ = (-1:ℤ)^r * (((A+2*r+1).factorial:ℤ)*((r+l).factorial:ℤ)*(A.choose l:ℤ)) := by ring
    _ = (-1:ℤ)^r * ((r.factorial:ℤ)*((r+(r+l)+1).factorial:ℤ)*(A.factorial:ℤ)*
      ((A+2*r+1).choose (A-l):ℤ)*((r+l).choose r:ℤ)) := by rw [T']
    _ = _ := by ring

theorem pade_coeff_above (A r l:ℕ) (hl:A<l) : padeCoeff A r (r+l)=0 := by
  have H := pade_coeff_scaled A r (r+l)
  rw [if_pos (by omega : r≤r+l),show r+l-r=l by omega,
        Nat.choose_eq_zero_of_lt hl] at H
  push_cast at H
  simp only [mul_zero] at H
  have hf : (r.factorial:ℤ)*((r+(r+l)+1).factorial:ℤ)*(A.factorial:ℤ) ≠0 := by positivity
  exact (mul_eq_zero.mp H).resolve_left hf

end PadeAux

end SourceModule1

/-! Source module PadePolynomials -/
section SourceModule2
open Polynomial
open scoped BigOperators
namespace PadeAux
noncomputable section

lemma coeff_one_sub_X_pow (n j:ℕ) :
    ((1-X:ℤ[X])^n).coeff j= (-1:ℤ)^j*(n.choose j:ℤ) := by
  rw [sub_eq_add_neg,add_comm (1:ℤ[X]),add_pow,finsetSum_coeff]
  have ht (h:ℕ) :
      (((-X:ℤ[X])^h * 1^(n-h) * (n.choose h:ℤ[X])).coeff j) =
      if j=h then (-1:ℤ)^h*(n.choose h:ℤ) else 0 := by
    have he : (-X:ℤ[X])^h * 1^(n-h) * (n.choose h:ℤ[X]) =
      C ((-1:ℤ)^h*(n.choose h:ℤ))*X^h := by
      rw [neg_pow (X:ℤ[X]),one_pow,mul_one,C_mul,C_pow,map_neg,map_one,map_natCast]
      ring
    rw [he,coeff_C_mul,coeff_X_pow]
    split <;> simp
  simp_rw [ht]
  by_cases h:j≤n
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b hb hne
      simp [Ne.symm hne]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  · rw [Nat.choose_eq_zero_of_lt (by omega : n<j)]
    simp only [Nat.cast_zero,mul_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have : j≠i := by have := Finset.mem_range.mp hi; omega
    simp [this]

def Qpoly (A r:ℕ) : ℤ[X] :=
    ∑ h∈Finset.range (r+1),
      C ((-1:ℤ)^h*((A+2*r+1).choose (r-h):ℤ)*((A+h).choose h:ℤ)) * (1-X)^h

def Vpoly (A r:ℕ) : ℤ[X] := (1-X)^(A+r+1)*Qpoly A r

def Ppoly (A r:ℕ) : ℤ[X] :=
    ∑ j∈Finset.range (r+1), monomial j ((Vpoly A r).coeff j)

def Epoly (A r:ℕ) : ℤ[X] :=
    ∑ l∈Finset.range (A+1),
      monomial l ((-1:ℤ)^l*((A+2*r+1).choose (A-l):ℤ)*((r+l).choose r:ℤ))

lemma v_coeff (A r s:ℕ) :
    (Vpoly A r).coeff (r+s+1) = (-1:ℤ)^(r+s+1)*padeCoeff A r s := by
  unfold Vpoly Qpoly padeCoeff
  rw [Finset.mul_sum,finsetSum_coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  rw [← mul_assoc,mul_comm ((1-X:ℤ[X])^(A+r+1)) (C _),mul_assoc,← pow_add,
      coeff_C_mul,coeff_one_sub_X_pow]
  ring

lemma trunc_coeff (A r j:ℕ) :
    (Ppoly A r).coeff j = if j≤r then (Vpoly A r).coeff j else 0 := by
  unfold Ppoly
  rw [finsetSum_coeff]
  simp_rw [coeff_monomial]
  by_cases h:j≤r
  · rw [if_pos h,Finset.sum_eq_single j]
    · simp
    · intro b hb hne
      simp [hne,Ne.symm hne]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    have : i≠j := by have := Finset.mem_range.mp hi; omega
    simp [this,Ne.symm this]

lemma e_coeff (A r l:ℕ) :
    (Epoly A r).coeff l = if l≤A then (-1:ℤ)^l*((A+2*r+1).choose (A-l):ℤ)*((r+l).choose r:ℤ) else 0 := by
  unfold Epoly
  rw [finsetSum_coeff]
  simp_rw [coeff_monomial]
  by_cases h:l≤A
  · rw [if_pos h,Finset.sum_eq_single l]
    · simp
    · intro b hb hne
      simp [hne,Ne.symm hne]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    have : i≠l := by have := Finset.mem_range.mp hi; omega
    simp [this,Ne.symm this]

/-- Exact polynomial Padé remainder, obtained entirely by binomial arithmetic. -/
theorem pade_remainder (A r:ℕ) :
    Ppoly A r - Vpoly A r = C ((-1:ℤ)^r)*(X^(2*r+1)*Epoly A r) := by
  ext j
  rw [coeff_sub,trunc_coeff,coeff_C_mul,coeff_X_pow_mul']
  by_cases hj:j≤r
  · simp [hj,show ¬2*r+1≤j by omega]
  · rw [if_neg hj]
    by_cases h2: j<2*r+1
    · have he : j=r+(j-r-1)+1 := by omega
      have hs : j-r-1<r := by omega
      have hzero : (Vpoly A r).coeff j=0 := by rw [he,v_coeff,pade_coeff_vanish A r _ hs,mul_zero]
      simp [hzero,show ¬2*r+1≤j by omega]
    · let l := j-(2*r+1)
      have he : j=r+(r+l)+1 := by dsimp [l]; omega
      rw [if_pos (by omega : 2*r+1≤j),show j-(2*r+1)=l by rfl,e_coeff,he,v_coeff]
      by_cases hl:l≤A
      · rw [pade_coeff_tail A r l hl,if_pos hl]
        rw [show r+(r+l)+1=2*r+l+1 by omega,pow_succ,pow_add,pow_mul]
        norm_num
        ring
      · rw [pade_coeff_above A r l (by omega),if_neg hl]
        ring

end
end PadeAux

end SourceModule2

/-! Source module PadeDeterminant -/
section SourceModule3
open Polynomial
open scoped BigOperators
namespace PadeAux
noncomputable section

def negBinSum (M B n : ℕ) : ℤ :=
    ∑ h ∈ Finset.range (n+1), (-1:ℤ)^h * (M.choose (n-h):ℤ) * ((B+h).choose h:ℤ)

lemma negBinSum_zero (M B:ℕ) : negBinSum M B 0 = 1 := by
  simp [negBinSum]

lemma negBinSum_base (M n:ℕ) :
    negBinSum M 0 (n+1) = (M.choose (n+1):ℤ) - negBinSum M 0 n := by
  unfold negBinSum
  rw [Finset.sum_range_succ']
  simp only [zero_add,Nat.choose_self,Nat.cast_one,mul_one,pow_zero,one_mul,Nat.sub_zero]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  conv_lhs => rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [pow_succ,show n+1-(i+1)=n-i by omega]
  ring

lemma negBinSum_step (M B n:ℕ) :
    negBinSum M (B+1) (n+1) = negBinSum M B (n+1) - negBinSum M (B+1) n := by
  unfold negBinSum
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => arg 1; rw [Finset.sum_range_succ']
  simp only [pow_zero,one_mul,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
  rw [show (∑ h ∈ Finset.range (n+1), (-1:ℤ)^(h+1)*(M.choose (n+1-(h+1)):ℤ)*
      ((B+1+(h+1)).choose (h+1):ℤ)) =
      (∑ h ∈ Finset.range (n+1), (-1:ℤ)^(h+1)*(M.choose (n+1-(h+1)):ℤ)*
      ((B+(h+1)).choose (h+1):ℤ)) -
      (∑ h ∈ Finset.range (n+1), (-1:ℤ)^h*(M.choose (n-h):ℤ)*((B+1+h).choose h:ℤ)) by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro h hh
      rw [show B+1+(h+1)=B+1+h+1 by omega, Nat.choose_succ_succ,
        show B+1+h=B+(h+1) by omega, Nat.cast_add,
        pow_succ,show n+1-(h+1)=n-h by omega]
      ring]
  ring

theorem negBinSum_closed (M B n:ℕ) (hM:B<M) :
    negBinSum M B n = ( (M-B-1).choose n : ℤ) := by
  induction B generalizing n with
  | zero =>
    induction n with
    | zero => simp [negBinSum_zero]
    | succ n ih =>
      rw [negBinSum_base, ih]
      have h : M=(M-1)+1 := by omega
      have hc : M.choose (n+1) = (M-1).choose n + (M-1).choose (n+1) := by
        conv_lhs => rw [h]
        rw [Nat.choose_succ_succ]
      rw [hc,Nat.cast_add]
      simp
  | succ B ih =>
    induction n with
    | zero => simp [negBinSum_zero]
    | succ n inh =>
      rw [negBinSum_step, ih (n+1) (by omega), inh]
      have h : M-B-1=(M-(B+1)-1)+1 := by omega
      rw [h, Nat.choose_succ_succ, Nat.cast_add]
      ring

theorem q_const (A r:ℕ) : (Qpoly A r).coeff 0 = ((2*r).choose r:ℤ) := by
  unfold Qpoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul,coeff_one_sub_X_pow,pow_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
  change negBinSum (A+2*r+1) A r = _
  rw [negBinSum_closed _ _ _ (by omega),show A+2*r+1-A-1=2*r by omega]

lemma q_degree (A r:ℕ) : (Qpoly A r).natDegree ≤ r := by
  unfold Qpoly
  apply natDegree_sum_le_of_forall_le
  intro h hh
  have hh' := Finset.mem_range.mp hh
  calc
    _ ≤ (C _ : ℤ[X]).natDegree + ((1-X:ℤ[X])^h).natDegree := natDegree_mul_le
    _ ≤ r := by
      rw [natDegree_C,zero_add]
      have hp : ((1-X:ℤ[X])^h).natDegree ≤ h * (1-X:ℤ[X]).natDegree := natDegree_pow_le
      have hd : (1-X:ℤ[X]).natDegree ≤ 1 := by
        exact (natDegree_sub_le (1:ℤ[X]) X).trans (by simp)
      calc
        _ ≤ h * 1 := hp.trans (Nat.mul_le_mul_left h hd)
        _ ≤ r := by omega

lemma p_degree (A r:ℕ) : (Ppoly A r).natDegree ≤ r := by
  unfold Ppoly
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact le_trans (natDegree_monomial_le _) (by have := Finset.mem_range.mp hj; omega)

theorem adjacent_det (A r:ℕ) :
    Ppoly (A+1) r * Qpoly A (r+1) - Qpoly (A+1) r * Ppoly A (r+1) =
      C ((-1:ℤ)^r * ((A+1+2*r+1).choose (A+1):ℤ) * ((2*(r+1)).choose (r+1):ℤ)) * X^(2*r+1) := by
  let D := Ppoly (A+1) r * Qpoly A (r+1) - Qpoly (A+1) r * Ppoly A (r+1)
  let B := Epoly (A+1) r * Qpoly A (r+1) + X^2 * Qpoly (A+1) r * Epoly A (r+1)
  have hd : D.natDegree ≤ 2*r+1 := by
    dsimp [D]
    apply le_trans (natDegree_sub_le _ _)
    apply max_le
    · exact le_trans natDegree_mul_le (by have := p_degree (A+1) r; have := q_degree A (r+1); omega)
    · exact le_trans natDegree_mul_le (by have := q_degree (A+1) r; have := p_degree A (r+1); omega)
  have hr := pade_remainder (A+1) r
  have hs := pade_remainder A (r+1)
  unfold Vpoly at hr hs
  rw [show A+1+r+1=A+(r+1)+1 by omega] at hr
  have hr' : Ppoly (A+1) r = (1-X)^(A+(r+1)+1)*Qpoly (A+1) r +
      C ((-1:ℤ)^r)*(X^(2*r+1)*Epoly (A+1) r) := by
    rw [← hr]; ring
  have hs' : Ppoly A (r+1) = (1-X)^(A+(r+1)+1)*Qpoly A (r+1) +
      C ((-1:ℤ)^(r+1))*(X^(2*(r+1)+1)*Epoly A (r+1)) := by
    rw [← hs]; ring
  have hD : D = C ((-1:ℤ)^r)*(X^(2*r+1)*B) := by
    dsimp [D,B]
    rw [hr',hs',pow_succ (-1:ℤ) r, C_mul,map_neg,map_one,
        show 2*(r+1)+1=2*r+1+2 by omega,pow_add]
    ring
  have hbzero (i:ℕ) (hi : 0 < i) : B.coeff i = 0 := by
    have hc : D.coeff (2*r+1+i)=0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hD,coeff_C_mul,coeff_X_pow_mul',if_pos (by omega),show 2*r+1+i-(2*r+1)=i by omega] at hc
    exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ (by norm_num))
  have hb0 : B.coeff 0 = ((A+1+2*r+1).choose (A+1):ℤ) * ((2*(r+1)).choose (r+1):ℤ) := by
    dsimp [B]
    rw [coeff_add, mul_coeff_zero, mul_coeff_zero, mul_coeff_zero, coeff_X_pow]
    simp [e_coeff,q_const]
  have hb : B = C (B.coeff 0) := by
    ext i
    cases i with
    | zero => simp
    | succ i => rw [hbzero _ (by omega), coeff_C]; simp
  change D = _
  rw [hD,hb,hb0,mul_comm (X^(2*r+1):ℤ[X]),← mul_assoc,← C_mul]
  ring

theorem adjacent_det_eval_ne_zero {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (A r : ℕ) (x : K) (hx : x ≠ 0) :
    (Ppoly (A+1) r).eval₂ (Int.castRingHom K) x * (Qpoly A (r+1)).eval₂ (Int.castRingHom K) x -
      (Qpoly (A+1) r).eval₂ (Int.castRingHom K) x * (Ppoly A (r+1)).eval₂ (Int.castRingHom K) x ≠ 0 := by
  have h := congrArg (fun f : ℤ[X] => f.eval₂ (Int.castRingHom K) x) (adjacent_det A r)
  simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_neg, eval₂_one, eval₂_natCast, map_mul, map_pow, map_neg,
    map_one, map_natCast] at h
  rw [h]
  apply mul_ne_zero
  · apply mul_ne_zero
    · apply mul_ne_zero
      · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      · exact_mod_cast (Nat.choose_pos (by omega : A+1≤A+1+2*r+1)).ne'
    · exact_mod_cast (Nat.choose_pos (by omega : r+1≤2*(r+1))).ne'
  · exact pow_ne_zero _ hx

end
end PadeAux

end SourceModule3

/-! Source module PadeIntBridge -/
section SourceModule4
namespace PadeAux

abbrev IntQuad := ℤ × ℤ
def zMul (z w:IntQuad) : IntQuad :=
  (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1-z.2*w.2)
def zNorm (z:IntQuad) : ℤ := z.1^2-z.1*z.2+z.2^2
def zL (z:IntQuad) : ℤ := z.1+4*z.2
def zBeta : IntQuad := (19,1)

theorem zNorm_mul (z w:IntQuad) : zNorm (zMul z w)=zNorm z*zNorm w := by
  unfold zNorm zMul
  dsimp
  ring

theorem zNorm_nonneg (z:IntQuad) : 0 ≤ zNorm z := by
  unfold zNorm
  nlinarith [sq_nonneg z.1,sq_nonneg z.2,sq_nonneg (z.1-z.2)]

theorem zNorm_pos (z:IntQuad) (hz : z ≠ (0,0)) : 0 < zNorm z := by
  have hh := zNorm_nonneg z
  by_contra h
  have hn : zNorm z=0 := by omega
  have h1 : z.1=0 := by
    unfold zNorm at hn
    nlinarith [sq_nonneg z.2,sq_nonneg (z.1-z.2)]
  have h2 : z.2=0 := by
    unfold zNorm at hn
    nlinarith [sq_nonneg z.1,sq_nonneg (z.1-z.2)]
  exact hz (Prod.ext h1 h2)

lemma coprime_seven (b:ℤ) (hb:¬ (7:ℤ) ∣ b) : IsCoprime (7:ℤ) b := by
  have hb0 : b % 7 ≠ 0 := by omega
  have h0 : 0≤b%7 := Int.emod_nonneg _ (by decide)
  have h7 : b%7 < 7 := Int.emod_lt_of_pos _ (by decide)
  have he : b = 7*(b/7) + b%7 := by omega
  interval_cases hr : b%7
  · omega
  · refine ⟨-(b/7),1,?_⟩; omega
  · refine ⟨-4*(b/7)-1,4,?_⟩; omega
  · refine ⟨-5*(b/7)-2,5,?_⟩; omega
  · refine ⟨-2*(b/7)-1,2,?_⟩; omega
  · refine ⟨-3*(b/7)-2,3,?_⟩; omega
  · refine ⟨-6*(b/7)-5,6,?_⟩; omega

/-- Extract beta=19+omega from integral coordinates, no UFD or algebraic ideal theory. -/
theorem beta_extract (z:IntQuad) (hN:(343:ℤ) ∣ zNorm z) (hL:¬ (7:ℤ) ∣ zL z) :
    ∃ w:IntQuad, z=zMul zBeta w ∧ ¬ (7:ℤ) ∣ zL w := by
  let a := z.1
  let b := z.2
  have hf : zNorm z - 343*b^2=(a-19*b)*(a+18*b) := by
    dsimp [a,b,zNorm]
    ring
  have hp : (343:ℤ) ∣ (a-19*b)*(a+18*b) := by
    rw [← hf]
    exact dvd_sub hN (dvd_mul_right _ _)
  have hc : ¬ (7:ℤ) ∣ a+18*b := by
    dsimp [a,b,zL] at *
    omega
  have hco : IsCoprime (343:ℤ) (a+18*b) := by
    have h := (coprime_seven (a+18*b) hc).pow_left (m:=3)
    norm_num at h
    exact h
  have hd : (343:ℤ) ∣ a-19*b := hco.dvd_of_dvd_mul_right hp
  obtain ⟨d,hd⟩ := hd
  let w : IntQuad := (b+18*d,-d)
  have he : z=zMul zBeta w := by
    apply Prod.ext <;> dsimp [w,zMul,zBeta,a,b] at * <;> linarith
  refine ⟨w,he,?_⟩
  intro hn
  apply hL
  rw [he]
  unfold zL zMul zBeta at *
  dsimp at *
  omega

def betaScale : ℕ → IntQuad → IntQuad
  | 0,z => z
  | k+1,z => zMul zBeta (betaScale k z)

lemma betaScale_norm (k:ℕ) (w:IntQuad) :
    zNorm (betaScale k w) = (343:ℤ)^k*zNorm w := by
  induction k with
  | zero => simp [betaScale]
  | succ k ih =>
    rw [betaScale,zNorm_mul,ih,pow_succ]
    norm_num [zBeta,zNorm] <;> ring

theorem beta_extract_pow (k:ℕ) (z:IntQuad) (hN:(343:ℤ)^k ∣ zNorm z)
    (hL:¬ (7:ℤ) ∣ zL z) :
    ∃ w:IntQuad, z=betaScale k w ∧ ¬ (7:ℤ) ∣ zL w := by
  induction k generalizing z with
  | zero => exact ⟨z,rfl,hL⟩
  | succ k ih =>
    have hdiv : (343:ℤ) ∣ zNorm z := by
      exact dvd_trans (by rw [pow_succ]; exact dvd_mul_left _ _) hN
    obtain ⟨w,he,hw⟩ := beta_extract z hdiv hL
    have hn : zNorm z=343*zNorm w := by
      rw [he,zNorm_mul]; norm_num [zBeta,zNorm]
    have hW : (343:ℤ)^k ∣ zNorm w := by
      obtain ⟨d,hd⟩ := hN
      refine ⟨d,?_⟩
      rw [pow_succ] at hd
      nlinarith only [hn,hd]
    obtain ⟨u,hu,hLu⟩ := ih w hW hw
    exact ⟨u,by rw [he,hu,betaScale],hLu⟩

def zConj (z:IntQuad) : IntQuad := (z.1-z.2,-z.2)

lemma zNorm_conj (z:IntQuad) : zNorm (zConj z)=zNorm z := by
  unfold zNorm zConj; dsimp; ring

theorem initial_orientation (z:IntQuad) (hb : z.2=1 ∨ z.2= -1) :
    ¬ (7:ℤ) ∣ zL z ∨ ¬ (7:ℤ) ∣ zL (zConj z) := by
  by_contra h
  push_neg at h
  unfold zL zConj at h
  dsimp at h
  rcases hb with hb|hb <;> omega

def zSub (z w:IntQuad) : IntQuad := (z.1-w.1,z.2-w.2)
def zGamma : IntQuad := (1,2)

theorem zNorm_sub_le (z w:IntQuad) :
    zNorm (zSub z w) ≤ 2*(zNorm z+zNorm w) := by
  unfold zNorm zSub
  dsimp
  nlinarith [sq_nonneg (z.1+w.1),sq_nonneg (z.2+w.2),
    sq_nonneg (z.1+w.1-z.2-w.2)]

/-- Rational-free norm form of the fundamental Padé inequality. -/
theorem fundamental_norm (k:ℕ) (xi Q E mu:IntQuad) (hxi : xi ≠ (0,0))
    (he:betaScale k xi=zSub (zMul zGamma Q) (zMul E (zConj mu)))
    (hsmall : 12*zNorm Q < (343:ℤ)^k) :
    (343:ℤ)^k < 4*zNorm E*zNorm mu := by
  have hNorm : 1≤zNorm xi := by have := zNorm_pos xi hxi; omega
  have hlow : (343:ℤ)^k ≤ zNorm (betaScale k xi) := by
    rw [betaScale_norm]
    nlinarith only [mul_le_mul_of_nonneg_left hNorm (by positivity : (0:ℤ)≤343^k)]
  rw [he] at hlow
  have hhigh := zNorm_sub_le (zMul zGamma Q) (zMul E (zConj mu))
  rw [zNorm_mul,zNorm_mul,zNorm_conj] at hhigh
  have hg : zNorm zGamma = 3 := by norm_num [zGamma,zNorm]
  rw [hg] at hhigh
  nlinarith only [hlow,hhigh,hsmall]

theorem polynomial_norm_extract (b c:ℤ) (hc:c=1 ∨ c= -1) (n k:ℕ) (hk:3*k≤n)
    (hd:(7:ℤ)^n ∣ b^2+c*b+1) :
    ∃ mu:IntQuad, (betaScale k mu=(b,-c) ∨ betaScale k mu=zConj (b,-c)) ∧
      ¬ (7:ℤ) ∣ zL mu ∧
      (343:ℤ)^k*zNorm mu=b^2+c*b+1 := by
  let z : IntQuad := (b,-c)
  have hn : zNorm z=b^2+c*b+1 := by
    rcases hc with hc|hc <;> simp [z,zNorm,hc] <;> ring
  have hdiv : (343:ℤ)^k ∣ zNorm z := by
    rw [hn,show (343:ℤ)=7^3 by norm_num,← pow_mul]
    exact dvd_trans (pow_dvd_pow _ hk) hd
  have hside : z.2=1 ∨ z.2= -1 := by rcases hc with h|h <;> simp [z,h]
  rcases initial_orientation z hside with hL|hL
  · obtain ⟨mu,he,hmu⟩ := beta_extract_pow k z hdiv hL
    refine ⟨mu,Or.inl he.symm, hmu,?_⟩
    rw [← betaScale_norm,← he,hn]
  · have hdiv' : (343:ℤ)^k ∣ zNorm (zConj z) := by rw [zNorm_conj]; exact hdiv
    obtain ⟨mu,he,hmu⟩ := beta_extract_pow k (zConj z) hdiv' hL
    refine ⟨mu,Or.inr he.symm,hmu,?_⟩
    rw [← betaScale_norm,← he,zNorm_conj,hn]

end PadeAux

end SourceModule4

/-! Source module PadeHomogeneous -/
section SourceModule5

open Polynomial
open scoped QuadraticAlgebra
namespace PadeAux
abbrev HEis := QuadraticAlgebra ℚ (-1) (-1)
abbrev ZEis := QuadraticAlgebra ℤ (-1) (-1)

instance : Fact (∀ t : ℚ, t^2 ≠ -1 + (-1)*t) :=
  ⟨fun t h => by nlinarith [sq_nonneg (t+1/2)]⟩

def zToHEis : ZEis →+* HEis where
  toFun z := ⟨z.re,z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' z w := by ext <;> simp
  map_mul' z w := by ext <;> simp <;> ring

lemma zToHEis_injective : Function.Injective zToHEis := by
  intro x y h
  ext
  · have h1 : (x.re:ℚ)=(y.re:ℚ) := congrArg QuadraticAlgebra.re h
    exact_mod_cast h1
  · have h2 : (x.im:ℚ)=(y.im:ℚ) := congrArg QuadraticAlgebra.im h
    exact_mod_cast h2

def hBeta : ZEis := ⟨19,1⟩
def hGamma : ZEis := ⟨1,2⟩
def hLambda : HEis := ⟨20/343,37/343⟩

lemma hBetaLambda : (zToHEis hBeta)*hLambda=(zToHEis hGamma) := by
  ext <;> norm_num [zToHEis,hBeta,hGamma,hLambda]
lemma hBeta_ne : (zToHEis hBeta) ≠ 0 := by
  intro h
  have := congrArg QuadraticAlgebra.re h
  norm_num [zToHEis,hBeta] at this
lemma hGamma_ne : (zToHEis hGamma) ≠ 0 := by
  intro h
  have := congrArg QuadraticAlgebra.re h
  norm_num [zToHEis,hGamma] at this
lemma hLambda_ne : hLambda ≠ 0 := by
  intro h
  have := congrArg QuadraticAlgebra.re h
  norm_num [hLambda] at this
lemma hBeta_sub : (zToHEis hBeta)*(1-hLambda)=star (zToHEis hBeta) := by
  rw [mul_sub,mul_one,hBetaLambda]
  ext <;> norm_num [zToHEis,hBeta,hGamma]

noncomputable def hEval (p:ℤ[X]) (d:ℕ) : ZEis :=
  ∑ i∈Finset.range (d+1), (p.coeff i:ZEis)*hGamma^i*hBeta^(d-i)

theorem hEval_image (p:ℤ[X]) (d:ℕ) (hd:p.natDegree≤d) :
    zToHEis (hEval p d)=(zToHEis hBeta)^d*p.eval₂ (Int.castRingHom HEis) hLambda := by
  unfold hEval
  rw [Polynomial.eval₂_eq_sum_range' _ (by omega : p.natDegree<d+1), Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i≤d := by have := Finset.mem_range.mp hi; omega
  simp only [map_mul,map_intCast,map_pow]
  rw [← hBetaLambda, mul_pow]
  calc
    _ = (zToHEis hBeta)^i*(zToHEis hBeta)^(d-i)*((p.coeff i:HEis)*hLambda^i) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hi']; rfl

lemma e_degree (A r:ℕ) : (Epoly A r).natDegree≤A := by
  unfold Epoly
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact le_trans (natDegree_monomial_le _) (by have := Finset.mem_range.mp hj; omega)

noncomputable def hP (A r:ℕ) : ZEis := hEval (Ppoly A r) r
noncomputable def hQ (A r:ℕ) : ZEis := hEval (Qpoly A r) r
noncomputable def hE (A r:ℕ) : ZEis := (-1:ZEis)^r*hGamma^(2*r+1)*hEval (Epoly A r) A

theorem h_remainder (A r:ℕ) :
    hBeta^(A+r+1)*hP A r-(star hBeta)^(A+r+1)*hQ A r=hE A r := by
  apply zToHEis_injective
  have hstar : zToHEis (star hBeta)=star (zToHEis hBeta) := by ext <;> norm_num [zToHEis,hBeta]
  simp only [map_sub,map_mul,map_pow,map_neg,map_one,hP,hQ,hE,hstar]
  rw [hEval_image _ _ (p_degree A r),hEval_image _ _ (q_degree A r),
      hEval_image _ _ (e_degree A r),← hBeta_sub,← hBetaLambda,mul_pow,mul_pow]
  have h := congrArg (fun f : ℤ[X] => f.eval₂ (Int.castRingHom HEis) hLambda) (pade_remainder A r)
  simp only [Vpoly,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_one,eval₂_X,eval₂_neg,
    map_pow,map_neg,map_one] at h
  have hbpow : (zToHEis hBeta)^(A+r+1)*(zToHEis hBeta)^r=(zToHEis hBeta)^(A+2*r+1) := by rw [← pow_add]; congr 1; omega
  have hbpow' : (zToHEis hBeta)^(2*r+1)*(zToHEis hBeta)^A=(zToHEis hBeta)^(A+2*r+1) := by rw [← pow_add]; congr 1; omega
  calc
    _ = (zToHEis hBeta)^(A+2*r+1)*((Ppoly A r).eval₂ (Int.castRingHom HEis) hLambda -
        (1-hLambda)^(A+r+1)*(Qpoly A r).eval₂ (Int.castRingHom HEis) hLambda) := by
      rw [← hbpow]; ring
    _ = (zToHEis hBeta)^(A+2*r+1)*((-1:HEis)^r*(hLambda^(2*r+1)*(Epoly A r).eval₂ (Int.castRingHom HEis) hLambda)) := by
      rw [h]
    _ = _ := by rw [← hbpow']; ring

end PadeAux

namespace PadeAux
open scoped QuadraticAlgebra

instance : IsDomain ZEis := Function.Injective.isDomain zToHEis zToHEis_injective

theorem hQ_norm (A r:ℕ) :
    ((hQ A r).norm:ℚ) = (343:ℚ)^r*((Qpoly A r).eval₂ (Int.castRingHom HEis) hLambda).norm := by
  have hcast (x:ZEis) : (x.norm:ℚ) = (zToHEis x).norm := by
    simp [QuadraticAlgebra.norm_def,zToHEis]
  rw [hcast,hQ,hEval_image _ _ (q_degree A r),map_mul,map_pow]
  have hn : ((zToHEis hBeta)).norm=343 := by norm_num [QuadraticAlgebra.norm_def,zToHEis,hBeta]
  rw [hn]

theorem hE_norm (A r:ℕ) :
    ((hE A r).norm:ℚ) = (343:ℚ)^A*3^(2*r+1)*((Epoly A r).eval₂ (Int.castRingHom HEis) hLambda).norm := by
  have hcast (x:ZEis) : (x.norm:ℚ) = (zToHEis x).norm := by
    simp [QuadraticAlgebra.norm_def,zToHEis]
  rw [hcast,hE]
  simp only [map_mul,map_pow,map_neg,map_one,QuadraticAlgebra.norm_neg,
    QuadraticAlgebra.norm_one,one_pow,one_mul]
  rw [hEval_image _ _ (e_degree A r), map_mul, map_pow]
  have hn : ((zToHEis hBeta)).norm=343 := by norm_num [QuadraticAlgebra.norm_def,zToHEis,hBeta]
  have hg : (zToHEis hGamma).norm=3 := by norm_num [QuadraticAlgebra.norm_def,zToHEis,hGamma]
  rw [hn,hg]
  ring

theorem h_adjacent_det (A r:ℕ) :
    hP (A+1) r*hQ A (r+1)-hQ (A+1) r*hP A (r+1) ≠0 := by
  intro hz
  have h := congrArg zToHEis hz
  simp only [map_sub,map_mul,map_zero,hP,hQ] at h
  rw [hEval_image _ _ (p_degree _ _),hEval_image _ _ (q_degree _ _),
      hEval_image _ _ (q_degree _ _),hEval_image _ _ (p_degree _ _)] at h
  have hdet := adjacent_det_eval_ne_zero (K:=HEis) A r hLambda hLambda_ne
  apply hdet
  have hh : ((zToHEis hBeta)^r*(zToHEis hBeta)^(r+1))*
      ((Ppoly (A+1) r).eval₂ (Int.castRingHom HEis) hLambda*(Qpoly A (r+1)).eval₂ (Int.castRingHom HEis) hLambda -
       (Qpoly (A+1) r).eval₂ (Int.castRingHom HEis) hLambda*(Ppoly A (r+1)).eval₂ (Int.castRingHom HEis) hLambda)=0 := by
    linear_combination h
  exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (pow_ne_zero _ hBeta_ne) (pow_ne_zero _ hBeta_ne))

theorem h_choose_nonzero (A r:ℕ) (mu:ZEis) (hm:mu≠0) :
    hQ (A+1) r*mu-hP (A+1) r*star mu ≠0 ∨
    hQ A (r+1)*mu-hP A (r+1)*star mu ≠0 := by
  by_contra! h
  have hdet := h_adjacent_det A r
  have hs : star mu ≠ 0 := by simpa using hm
  have hz : (hP (A+1) r*hQ A (r+1)-hQ (A+1) r*hP A (r+1))*star mu=0 := by
    linear_combination -(hQ A (r+1))*h.1+(hQ (A+1) r)*h.2
  exact (mul_ne_zero hdet hs) hz

def fromPair (z:IntQuad) : ZEis := ⟨z.1,z.2⟩
def toPair (z:ZEis) : IntQuad := (z.re,z.im)

@[simp] lemma from_to (x:ZEis) : fromPair (toPair x)=x := by ext <;> rfl
@[simp] lemma to_from (x:IntQuad) : toPair (fromPair x)=x := rfl

lemma from_pair_inj : Function.Injective fromPair := by
  intro x y h
  simpa using congrArg toPair h

@[simp] lemma from_mul (z w:IntQuad) : fromPair (zMul z w)=fromPair z*fromPair w := by
  ext <;> simp [fromPair,zMul] <;> ring
@[simp] lemma from_sub (z w:IntQuad) : fromPair (zSub z w)=fromPair z-fromPair w := by
  ext <;> simp [fromPair,zSub]
@[simp] lemma from_conj (z:IntQuad) : fromPair (zConj z)=star (fromPair z) := by
  ext <;> simp [fromPair,zConj] <;> ring
@[simp] lemma from_beta : fromPair zBeta=hBeta := rfl
@[simp] lemma from_gamma : fromPair zGamma=hGamma := rfl
@[simp] lemma from_scale (k:ℕ) (z:IntQuad) : fromPair (betaScale k z)=hBeta^k*fromPair z := by
  induction k with
  | zero => simp [betaScale]
  | succ k ih => simp [betaScale,ih,pow_succ]; ring
@[simp] lemma pair_norm (z:ZEis) : zNorm (toPair z)=z.norm := by
  simp [zNorm,toPair,QuadraticAlgebra.norm_def,pow_two]; ring

end PadeAux

end SourceModule5

/-! Source module PadeGrid -/
section SourceModule6
namespace PadeAux

def gridH (a:ℕ) : ℕ := 343*(1000-a)^2+3*a*1000
def gridIneq (a:ℕ) : Prop :=
  (1000-a)^54*(a+1)^26*(max (gridH a) (gridH (a+1)))^27*(10^16)^2 <
  1000^80*(343*1000^2)^27*55^2
instance (a:ℕ) : Decidable (gridIneq a) := inferInstanceAs (Decidable (_ < _))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem grid_certificate : ∀ a:Fin 1000, gridIneq a.val := by
  decide +kernel

theorem exponent_certificates :
    (67:ℕ)^67 < (4*10^30)*13^13*27^54 ∧
    ((4*10^30)*55*4)^2 < (3*10^16)^2*343^13 ∧
    4^54*343^27 > (9000000*(4*10^30)*3^27)^2 ∧
    3^120 < 4000000*7^60 ∧
    52*250*10^16*3^250 < 55*4^250 ∧
    2^250 > 100*250*3^119 := by
  decide +kernel

end PadeAux

end SourceModule6

/-! Source module PadeGrowth -/
section SourceModule7

namespace PadeAux

/-- The two elementary geometric estimates, propagated from J=250. -/
theorem q_decay_nat (J : ℕ) (hJ : 250 ≤ J) :
    52*J*10^16*3^J < 55*4^J := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hJ
  induction t with
  | zero => exact exponent_certificates.2.2.2.2.1
  | succ t ih =>
    have hstep : 3*(250+t+1) ≤ 4*(250+t) := by omega
    rw [Nat.add_succ, pow_succ, pow_succ]
    calc
      52 * (250 + t + 1) * 10^16 * (3^(250+t)*3)
          = (3*(250+t+1)) * (52*10^16*3^(250+t)) := by ring
      _ ≤ (4*(250+t)) * (52*10^16*3^(250+t)) := Nat.mul_le_mul_right _ hstep
      _ = 4*(52*(250+t)*10^16*3^(250+t)) := by ring
      _ < 4*(55*4^(250+t)) := Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by decide)
      _ = 55*(4^(250+t)*4) := by ring

theorem mu_gap_nat (J : ℕ) (hJ : 250 ≤ J) :
    100*J*3^119 < 2^J := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hJ
  induction t with
  | zero => exact exponent_certificates.2.2.2.2.2
  | succ t ih =>
    rw [Nat.add_succ, pow_succ]
    have hs : 250+t+1 ≤ 2*(250+t) := by omega
    calc
      100*(250+t+1)*3^119 = (250+t+1)*(100*3^119) := by ring
      _ ≤ (2*(250+t))*(100*3^119) := Nat.mul_le_mul_right _ hs
      _ = 2*(100*(250+t)*3^119) := by ring
      _ < 2*2^(250+t) := Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by decide)
      _ = 2^(250+t)*2 := by ring

theorem q_decay_rat (J : ℕ) (hJ : 250 ≤ J) :
    (52:ℚ)*J/(55/10^16)*(3/4)^J < 1 := by
  have h : (52:ℚ)*J*10^16*3^J < 55*4^J := by
    exact_mod_cast q_decay_nat J hJ
  have hpos : (0:ℚ)<4^J := by positivity
  rw [div_pow]
  calc
    (52:ℚ)*J/(55/10^16)*(3^J/4^J) = (52*J*10^16*3^J)/(55*4^J) := by
      field_simp
    _ < 1 := (div_lt_one (by positivity)).mpr h

theorem mu_gap_rat (J : ℕ) (hJ : 250 ≤ J) :
    (100:ℚ)*J*3^119 < 2^J := by exact_mod_cast mu_gap_nat J hJ

end PadeAux

namespace PadeAux

def cA : ℚ := 4*10^30
def cM : ℚ := 55/10^16

lemma cA_pos : 0 < cA := by norm_num [cA]
lemma cM_pos : 0 < cM := by norm_num [cM]

theorem q_small_norm (J r : ℕ) (hJ : 250 ≤ J) (hr : r ≤ 27*J)
    (Qn : ℚ) (hq : Qn ≤ (343:ℚ)^r * (13*J*(cA*cM)^J/cM)^2) :
    12*Qn < (343:ℚ)^(40*J) := by
  have hbase : (cA*cM)^2 < (3/4:ℚ)^2 * 343^13 := by
    norm_num [cA,cM]
  have hpow : ((cA*cM)^2)^J ≤ ((3/4:ℚ)^2 * 343^13)^J :=
    pow_le_pow_left₀ (sq_nonneg _) hbase.le _
  have hrpow : (343:ℚ)^r ≤ 343^(27*J) :=
    pow_le_pow_right₀ (by norm_num) hr
  have hdec : 52*(J:ℚ)/cM*(3/4)^J < 1 := q_decay_rat J hJ
  have hm := cM_pos
  let x : ℚ := 13*(J:ℚ)/cM*(3/4)^J
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hxeq : 4*x = 52*(J:ℚ)/cM*(3/4)^J := by dsimp [x]; ring
  have hx1 : x ≤ 1/4 := by linarith only [hdec,hxeq]
  have hsmall : 12*x^2 < 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx1)
      (add_nonneg hx0 (by norm_num : (0:ℚ)≤1/4))]
  change 12*(13*(J:ℚ)/cM*(3/4)^J)^2 < 1 at hsmall
  calc
    12*Qn ≤ 12*((343:ℚ)^r * (13*J*(cA*cM)^J/cM)^2) := by gcongr
    _ ≤ 12*((343:ℚ)^(27*J) * (13*J*(cA*cM)^J/cM)^2) := by gcongr
    _ = 12*(343:ℚ)^(27*J)*(13*J/cM)^2*((cA*cM)^2)^J := by
      rw [← pow_mul, Nat.mul_comm 2 J, pow_mul]
      ring
    _ ≤ 12*(343:ℚ)^(27*J)*(13*J/cM)^2*((3/4:ℚ)^2 * 343^13)^J := by
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (343:ℚ)^(40*J)*(12*(13*J/cM*(3/4)^J)^2) := by
      rw [mul_pow, ← pow_mul (3/4:ℚ) 2 J, Nat.mul_comm 2 J,
          pow_mul (3/4:ℚ) J 2, ← pow_mul (343:ℚ) 13 J,
          show 40*J=27*J+13*J by omega, pow_add]
      ring
    _ < (343:ℚ)^(40*J)*1 := mul_lt_mul_of_pos_left hsmall (by positivity)
    _ = _ := mul_one _

end PadeAux

namespace PadeAux

def cD : ℚ := 9/(16*343)
lemma cD_pos : 0 < cD := by norm_num [cD]
lemma cD_le_one : cD ≤ 1 := by norm_num [cD]

theorem e_normalized_bound (J r : ℕ) (hJ : 250 ≤ J) (hr : r ≤ 27*J)
    (hr' : 27*J-1 ≤ r) (En : ℚ)
    (he : En ≤ (343:ℚ)^(40*J-r-1)*3^(2*r+1)*(13*J*cA^J/4^r)^2) :
    4*En ≤ (343:ℚ)^(40*J)*(100*J)^2*((1:ℚ)/9000000^2)^J := by
  have hd := cD_pos
  have ha := cA_pos
  have hconst : 4*13^2*3/(343*cD) ≤ (100:ℚ)^2 := by norm_num [cD]
  have hbase : cA^2*cD^27 ≤ (1:ℚ)/9000000^2 := by norm_num [cA,cD]
  have hpow := pow_le_pow_left₀ (show 0≤cA^2*cD^27 by positivity) hbase J
  have hdPow := pow_le_pow_of_le_one hd.le cD_le_one hr'
  have hd_eq : cD^(27*J-1) = (cD^27)^J/cD := by
    apply (eq_div_iff hd.ne').2
    rw [← pow_succ, show 27*J-1+1=27*J by omega, pow_mul]
  have h343 : (343:ℚ)^(40*J-r-1)*343^r*343 = 343^(40*J) := by
    rw [← pow_add, ← pow_succ, show 40*J-r-1+r+1=40*J by omega]
  have hratio : (343:ℚ)^r * cD^r * (4^r)^2 = 3^(2*r) := by
    rw [← pow_mul, Nat.mul_comm r 2, pow_mul, ← mul_pow, ← mul_pow, pow_mul]
    norm_num [cD]
  have heq :
      4*((343:ℚ)^(40*J-r-1)*3^(2*r+1)*(13*J*cA^J/4^r)^2) =
      343^(40*J)*(4*13^2*3/343)*(J:ℚ)^2*(cA^2)^J*cD^r := by
    rw [pow_succ (3:ℚ) (2*r), ← hratio, ← h343, ← pow_mul (cA:ℚ) 2 J,
      Nat.mul_comm 2 J, pow_mul]
    field_simp
  calc
    4*En ≤ 4*((343:ℚ)^(40*J-r-1)*3^(2*r+1)*(13*J*cA^J/4^r)^2) := by gcongr
    _ = _ := heq
    _ ≤ 343^(40*J)*(4*13^2*3/343)*(J:ℚ)^2*(cA^2)^J*((cD^27)^J/cD) := by
      rw [← hd_eq]
      gcongr
    _ = 343^(40*J)*(4*13^2*3/(343*cD))*(J:ℚ)^2*(cA^2*cD^27)^J := by
      rw [mul_pow]
      ring
    _ ≤ 343^(40*J)*(100:ℚ)^2*(J:ℚ)^2*((1:ℚ)/9000000^2)^J := by gcongr
    _ = _ := by ring

theorem mu_upper (J s : ℕ) (hs : s < 120) (Mn : ℚ)
    (hm : Mn ≤ (3:ℚ)^(2*(120*J+s))/(343:ℚ)^(40*J)) :
    Mn ≤ (3:ℚ)^(2*119)*(4000000^2)^J := by
  have hb : (3:ℚ)^240 / 343^40 ≤ 4000000^2 := by norm_num
  have hbpow := pow_le_pow_left₀ (by positivity : (0:ℚ) ≤ 3^240/343^40) hb J
  have hs' : (3:ℚ)^(2*s) ≤ 3^(2*119) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    Mn ≤ _ := hm
    _ = (3:ℚ)^(2*s)*(3^240/343^40)^J := by
      rw [show 2*(120*J+s)=2*s+240*J by omega,pow_add, pow_mul (3:ℚ) 240 J,
        pow_mul (343:ℚ) 40 J, div_pow]
      ring
    _ ≤ _ := by gcongr

theorem e_mu_small (J : ℕ) (hJ : 250 ≤ J) (En Mn : ℚ)
    (_he0 : 0 ≤ En) (hm0 : 0 ≤ Mn)
    (he : 4*En ≤ (343:ℚ)^(40*J)*(100*J)^2*((1:ℚ)/9000000^2)^J)
    (hm : Mn ≤ (3:ℚ)^(2*119)*(4000000^2)^J) :
    4*En*Mn < (343:ℚ)^(40*J) := by
  have hgap := mu_gap_rat J hJ
  have hsquare : ((100:ℚ)*J*3^119)^2 < (2^J)^2 := by
    exact pow_lt_pow_left₀ hgap (by positivity) (by decide)
  have hratio : (4000000:ℚ)^2/9000000^2 ≤ (1/2:ℚ)^2 := by norm_num
  have hratioPow := pow_le_pow_left₀ (by positivity : (0:ℚ) ≤ 4000000^2/9000000^2) hratio J
  calc
    4*En*Mn ≤ (343:ℚ)^(40*J)*(100*J)^2*((1:ℚ)/9000000^2)^J*
        (3^(2*119)*(4000000^2)^J) := by gcongr
    _ = (343:ℚ)^(40*J)*((100:ℚ)*J*3^119)^2*(4000000^2/9000000^2)^J := by
      have hc : ((1:ℚ)/9000000^2)^J*(4000000^2)^J =
          (4000000^2/9000000^2)^J := by rw [← mul_pow]; congr 1; ring
      rw [← hc, show (2*119:ℕ)=119*2 by decide, pow_mul (3:ℚ) 119 2]
      ring
    _ ≤ (343:ℚ)^(40*J)*((100:ℚ)*J*3^119)^2*((1/2)^2)^J := by gcongr
    _ < (343:ℚ)^(40*J)*(2^J)^2*((1/2)^2)^J := by gcongr
    _ = _ := by
      have hc : ((2:ℚ)^J)^2*((1/2:ℚ)^2)^J=1 := by
        rw [← pow_mul (2:ℚ) J 2, Nat.mul_comm J 2, pow_mul (2:ℚ) 2 J, ← mul_pow]
        norm_num
      rw [mul_assoc, hc, mul_one]

end PadeAux

end SourceModule7

/-! Source module Gap -/
section SourceModule8
namespace Gap

set_option maxHeartbeats 3000000 in
theorem split_prime (p a b : Int) (hp : p = 5 ∨ p = 7)
    (h : p ∣ a*b) : p ∣ a ∨ p ∣ b := by
  rcases hp with rfl | rfl
  · rw [Int.dvd_iff_emod_eq_zero, Int.mul_emod] at h
    rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
    have ha : a%5=0 ∨ a%5=1 ∨ a%5=2 ∨ a%5=3 ∨ a%5=4 := by omega
    have hb : b%5=0 ∨ b%5=1 ∨ b%5=2 ∨ b%5=3 ∨ b%5=4 := by omega
    rcases ha with ha|ha|ha|ha|ha <;> rcases hb with hb|hb|hb|hb|hb <;> simp_all
  · rw [Int.dvd_iff_emod_eq_zero, Int.mul_emod] at h
    rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
    have ha : a%7=0 ∨ a%7=1 ∨ a%7=2 ∨ a%7=3 ∨ a%7=4 ∨ a%7=5 ∨ a%7=6 := by omega
    have hb : b%7=0 ∨ b%7=1 ∨ b%7=2 ∨ b%7=3 ∨ b%7=4 ∨ b%7=5 ∨ b%7=6 := by omega
    rcases ha with ha|ha|ha|ha|ha|ha|ha <;> rcases hb with hb|hb|hb|hb|hb|hb|hb <;> simp_all

set_option maxHeartbeats 3000000 in
theorem cancel_pow (p a : Int) (hp : p = 5 ∨ p = 7) (ha : ¬p ∣ a)
    (j : Nat) (b : Int) (h : p^j ∣ a*b) : p^j ∣ b := by
  induction j generalizing b with
  | zero => simp
  | succ j ih =>
    have hle : p ∣ p^(j+1) := by rw [Int.pow_succ]; exact Int.dvd_mul_left _ _
    have hb : p ∣ b := (split_prime p a b hp (Int.dvd_trans hle h)).resolve_left ha
    obtain ⟨k,hk⟩ := hb
    obtain ⟨t,ht⟩ := h
    have hp0 : p ≠ 0 := by omega
    have eq : a*k = p^j*t := by
      apply Int.eq_of_mul_eq_mul_left hp0
      rw [Int.pow_succ, hk] at ht
      grind
    obtain ⟨s,hs⟩ := ih k ⟨t,eq⟩
    refine ⟨s,?_⟩
    rw [Int.pow_succ, hk, hs]
    grind

set_option maxHeartbeats 3000000 in
theorem simple_root (p a c : Int)
    (hp : (p=5 ∧ c=0) ∨ (p=7 ∧ (c=1 ∨ c = -1)))
    (hf : p ∣ a*a+c*a+1) : ¬p ∣ 2*a+c := by
  intro h
  have h1 : p ∣ 4*(a*a+c*a+1) := by
    obtain ⟨k,hk⟩ := hf
    exact ⟨4*k,by grind⟩
  have h2 : p ∣ (2*a+c)*(2*a+c) := by
    obtain ⟨k,hk⟩ := h
    exact ⟨k*(2*a+c),by grind⟩
  have h3 := Int.dvd_sub h1 h2
  have eq : 4*(a*a+c*a+1)-(2*a+c)*(2*a+c)=4-c*c := by grind
  rw [eq] at h3
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩ <;> contradiction

set_option maxHeartbeats 3000000 in
theorem gap (p a b c : Int) (j : Nat)
    (hp : (p=5 ∧ c=0) ∨ (p=7 ∧ (c=1 ∨ c = -1)))
    (ha : 0<a) (hab : a<b) (hj : 0<j)
    (hA : p^j ∣ a*a+c*a+1) (hB : p^j ∣ b*b+c*b+1) :
    p^j ≤ b+a+c := by
  have hP : p=5 ∨ p=7 := by omega
  have hPl : p ∣ p^j := by
    cases j with
    | zero => omega
    | succ j => rw [Int.pow_succ]; exact Int.dvd_mul_left _ _
  have hs := simple_root p a c hp (Int.dvd_trans hPl hA)
  have hprod : p^j ∣ (b-a)*(b+a+c) := by
    have hsub := Int.dvd_sub hB hA
    have eq : b*b+c*b+1-(a*a+c*a+1)=(b-a)*(b+a+c) := by grind
    exact eq ▸ hsub
  by_cases hd : p ∣ b-a
  · have hn : ¬p ∣ b+a+c := by
      intro h
      have hdif := Int.dvd_sub h hd
      have eq : b+a+c-(b-a)=2*a+c := by omega
      exact hs (eq ▸ hdif)
    have hdiv : p^j ∣ b-a := cancel_pow p (b+a+c) hP hn j (b-a) (by rwa [Int.mul_comm])
    have hbound := Int.le_of_dvd (show 0 < b-a by omega) hdiv
    omega
  · have hdiv := cancel_pow p (b-a) hP hd j (b+a+c) hprod
    exact Int.le_of_dvd (by omega) hdiv

end Gap

end SourceModule8

/-! Source module FinalRoot -/
section SourceModule9
namespace Hensel
def rootFinal : Int := (0x1733083da1d1ff8d8981347d6e7d14aab1c95dbfbe3c9f8172fb63312a620e8af5d4cf4c9d397192498b0b286e4e828c450f8b97d0c22b4560ac5262ce5dc5fa6a9aec8210fd75bcacba3da77445f2d6e921c52a0f2b801c9d8628dc4ea5b0325bf9c36685df3ce26c37cc6bf984f0c1e145ac6294ce65edec4bee369a5c768f90549c6db76c6ee992d36be5930eda78c3568e37329f9607a2ef893a8e80ab2f56ae30120eff071b1e5c9c6c0511d16ce2e583dcfb7c7a44429a2961f03a13d47a4c97dcdcbf55667866bd90c046d165fdb23c13f023fe84f5e9837b0f158b3cb88ffbbeab826367507aa302eb2890981c6d1bac6e569cd38e34c4e4e804fa845be1d558eb0c12e9660c63c54949e08531e465ada1f45044b6e199f05a64d071760b88e9de65734aedb043a425b7015459733256178e3f0a268023a94fc0ff440fca8f84a79da710694f8d05340c2a0f3677231c30ea470449e6a7a428def30c98ee753d7a8c9851e048bd18e0ed777be8e6db8b62516c9f65ad112c42ed92476d57bd8e039fd1824d8b7555abab3a897d1300d028b0febfc415fdd27cc01da8548128ec1e75deb8504d18fd5a4e9c3e0cf2d144919aa762b73086cc8bf5ab19463b46ff0a23fedf5557f0f0e7032605db28dc563770ba11436e3e337398000c1593711fab12ec4ed6d364bde23d60e1c10445e3032a331cf052301828ef6c973bd6b7307b97389c9aaff1735c1089942a2f6c3881895d228d22af93937dd3cebf57a4d60ecd28f8deb61f2b4a8cf7ab772c3b7d7111a6dd6cefd0b880a6c68d1e84c42333d38c8f1e109092761cc099d133d42f140cd6e62ade6a7f71c7b7c7b288a5e44962239b00824aa6a46a65a2c3f7441077e79bb3120ed97f15cb96d17d72b1f67d5ab0e7672463acf27291125c04ace2fbb03ea482557cd49b733255ff9eddc94d36aef067c5e4e8bfef7f5bcf2498a61d1435fa0dc1c745ef498409970ec3b67d442077d7bf8febd4f11d1e10f73e61180426c58f25ec18c944cdb7f2316f64304fdbd5858c317e4adc2d044fd706bd7cb298788e8acd477672b2c519fc9c7fc5a4e6ad3949666775eae75235cf5f6efd34f4c26c77d19d8772509a18d083044cb0069d8319f37a923bb5d11b9ab9106d7cfd4e90826f639affe1e16abfa60658f3a606fbddf48cd0ade54480ab8a767465fd92e9be1112c50943c55e1699a9aa42adcbb4fa794518ac133c65a0b0075c595cdf54880e73c9ffd6860610fb0c6ebeace9b06f35e2719c75b37a0d403202fad5fd9e51b8710f43edaf56e5b58b5c2a2e55ff4c8d988b21b27d162646c21d1f2506e3438e9870ec42d79c1c142e2d60a7c2d5eed9096e0fcb4db213509be1f9251aa030745936f2759e6413c43d2cfa6c08443049063669a7aa96dcf39f7a1950ed25ccb88db73275e7d6bfd821dd25d357f96540dcb8f53daa6f1296b7884ba2ebf034c7c6eab099822869cc5943fbab72320abec8b0d79ec38a650395049de9495486a3308ee3f15608a154a60711689684fa0645b9186b7e704780a063d44b13873a7e86d1a36c086656b6edfa154f70767e52c6ed7589004df8fbba1996cb343c61c9f1067fd7c05127d414261cc504c7a24c0a291379bde1c6b57acac247b4f0a9bd3b12cf4fc49e1eb582b708ef27286693c61d340e5eefe13b50b056f94e8cee8709533964b9f820e2d4c9e713572faa3f1df56edf115b154f4d5a190309fbed8fe812471087a1d72977e37709e9a3f74faefcafd4b22d62445cd4016a2eab1ebbe8d6c1ab383384434853b03972d492991455f15fc75f4d372680ae7e263bd9454a7ea3d3636545d9fce7c52275fe43488413ae23d86659917ed87ea97a704f9e1bb0de60542065c9327d3861515e4b868b44df69233e9b6edf3571e5d5e048a6985c8ec44e7aaa9e0d2f63d45f2e5cac2d531e1d518bff50cecbbb2492a8c23231819063b9a5c4d973a7fba035e5c57f5782d8237d6f235ddef8016bf9036f75bf500eea790e11c6e1a6a953552cc0ba0b5a87f1f8135995e84700e9fa48334687cad90aec226d132d9d4159b34272aad141889a1e84f19174b0e38cc05b354cdfc856759f4dbfcb91ce38b6a22b8e8bbe093770beb631e05a94ebbd9a9c18d153f559d64dbd88506b98528997368edd48130609c17530d6b6b7e0aa4dafcdc619031b4f03a0a97f059af968da9550772cb74e14da7e3e9fdf382cc023bab4fd9ce6bb56a4f09210b1fae1beddda29cf1517da1af830dc34c2c931f01887c09341a2a0df084a4185f8e0ea75abbe0e1603f2ba9b7a83707dd514012f4f711e6fcebb59c63181c865a21dcf11a2df40e4d3d011b05667bafd222fe2588f73420a8c279a6352f8718965e6e1f1df70d318fc588044cdbdd5d62e9cc4d49a661c3fb3e1df7d5adc53a58739e15bd978c58d05cf064220f812fa77ec7f360281851f490ec7726fcb3fbb3a969275382efbe5729e475f5b3d08646a32a00dc619050e75024d8db0141cc17432f0d0b9d8366895a3b65d029b058790162a8241802c2dccb30921fc689fc27d0577da9867f85d4d0e5a1f444ac954620b1af83e21908504fffdc2d45bac8fb8b24f0d21593e986221fe7ef9b2b245dc85841fba64701fac1c99ba1db910074dbb5c311f043786c89c12ecdf9fd09f25627281252e1cedef0f7f14ccb26a3c244d6537f8747bfe2d36b0b6c32dd5acc225c1bd29fc000cd87fe2577b14a1d013b07d78aa3351403155d9d010d4a24b87bb28748753f136ee3aa173445a9a7461f5ed74da405b001faab130c86e8bdde56a926509bc1f69660f6ceebc5d6c1038325a4a7c0f7e6afe1ffa503bcf6fe83311c66df88e95abad1297e8d4d8f6e56d17335318bff85a594d289db803af65817e342f728289bb089329f9cf7aa22919e731ffa7c5b9d3e1f1390b950a88a6420fa35b6ce138a038d7663979f61cb12e8c622a546a69902de37b6ddbc101f97a57c3512a0f79c93919e93c132a7a7bbd9b18ab9857894cdaea4874f40a02adde596dd11f3db2965017cd378fedf53ddae47323d8615171ae3451eca76787cfa68533c147ff3b68edda702f9757ab6dc552431d19445e381ef52829bcd1187cc04b3517300ab874decb1f4a68612d77e705329c5ed89672fb57259fa83366920291508fb432501cf263bbe0717ae22f22c4a4bf2ae870712c40fab7a2928a0361f55aeff0a90e1b256706c9b1a477d588051bd6c427609280a11fdde97dfa59aa8b2cd77315e5e2280cabff7620b3aea68b18be4d3ea3f39fdff37121a4e2673c0e2006d2fe1f0f1793932052594efa675bb77f0f97b76c351be0cc080133dd8441e4c340c6fa6acac0a584e8ff8c6fe2ba6ea7d69202fc8bad1a89dff473e2fefbcd32413bfde9e482215147eae9e161527c7560166c00dcfbf51f558329fa5052e54d1090209e9124f6553274a9dd9f4c7946ffe6bbd5a8c25edd3db834c7112f73a3d9767ddd8e6514dc44af4f17acb6944bb6625266f7e45870f72eff63bb649ca134185738627ec1a4a50d91ba8f1885bfe7851b701b73040784ba81fd87cd105122c03348b013fbba1db068618431997cbbaa4e95edc435679b65a46b738d34bcae2eacc6f0b98584986e04b7a224ae743ba99ac31058594ceb21ca1225be090f1b6fef271dae3737a2b562de77b1027528395970ae9b5d3caf482edaadaaafba731eb2377c666c8cb6d5cc0fa15007f094c0d9b342df294f5555641f8e868a997b09533f56e97274d1160220a8c7244ee7affba0971613146ffe2080d5e335459c11979661133451bfcaa263a89912cd3b345a10bd346228d42f932eb93fa2382052997c0765af2aa19ade6a5b6381f40e479707df73a3db5e338442e6a7ef76cd69ed8b72b618cfcc05cd364d5d102c6c54e6f1fb8565ead9c935aa8f21e5f520fa78660fb188b58f2649e3bb4e6f21452ff2389fd5fbbcf62ed5cba1d48b7113dfa3c16ad4837d29dd99317c241947ef2b66601174cdb247f1beb62f61d3b73410fdcf227d36e779bb2dc14aac0d6d371dca92145cfbba161533842b8b752ef73549a83d0bd60a89b0d3906580eedc3a17bd78c7d36ab93c72b45c672876d2170c2e619fae0630e18808766a0992afce2fd8524694dfe30966623914f799c7a043ffd818be30c22aeb4468d7c3ec80f3502673a99ef4094e24256f6131ff54d39e71858b2b6d8e84be7fdaff536774b2081ecfc9a7a91405d763d8ca25b4d0f1c15d94c263e30035f7f5b353352e940daa03457dc2ff2e5060c0d4e8dcf59d5d00911d1fff9c539ea576c15fab79e4f7217c7841d1dd265513a4adf4ae6fcd29d6197c5441d9267c4a0477c701e44d56188465042d2780879d8afe7bedae6dba683f13e7ae9c1962c5d7aaf9af9bfe5cf0847d191525fb9c0a55abd5ec4ca3cd3a73f1af042f946c6b62cc7dfedc214504ac34dcfe86d6414a64a8f98cc5f76f6d7b8de12d790e23beb1f11f27e0890cd205559d9a4bf94a3292613a2f5ee51b5cb1a1723b5416c29597acb5069c1acbf881089fe3d4da756ff65cd50c177f44f5356783fd9c83ef59fb6cec95f41837a3cc89ece57b34e44f8d3ade164488f09dfa7a2b1518cf5bc877ea59f1a40b1d14cce817482151a7ba6219f1c43996a3bdfedaf29abc0a12e6519b5649bcbde91c67f7df15133844ddc9fc18ba6971c465dbd14963d5f316e4809af759dcdc37e2eea5e1130548201aa744f35d8bba1b5ea10ce4950d5c67f87c4b245346a47c1fc8bf3928c98993f8fed54bd40215ae73a8a15b21eb1d8a76e4a38d2a068267a8fc712ee70a094f1a8e6be0e4ec6cd4c1ec6d3798f6598f50f9d1b33188d4718ead280f411265544c1717bf75570d6ba1df4530ab6006cee6942ad42f98861f63795a65425a162e0a573c2d3e77f284c8594be1015e07bf12d32aad8d6837d68581b92bf7f36bdc76f8d099096aaea2f3254d127e537a92ba289c3c52d7f9574d30d1a919ebf479d3540c18fa437f9f17840d095fd42c9d996d6048a62cc138cd6b86a8acad6b398445722fa3360e702346fd6136e9b7e2f110588cfc3a700a2a08a248511b83a4185907211d9b23c8ba88c674ee7a7c4950af533ee3b95182a6982c0cf30bd98a7ea3c7e2bb6541a13e21bfedee374d87dc35b5c1aab66a36d8b43fa31939fac1b341c3f646710ce35b570da5091ed97e45c388679617deb51726aa896314c570f15cfdd55bf9a842df36c00157ef50b2e4f193b05837b38af27b1bac74d1fa8032d0a34c5c215b784fff3ffb15040560bab1ef74a2a67be3c6be63a5945535bb4ce14ec6e5b2e7c15cf245aed6ed850ef934ef052a5dd90a45561fe492f90954ea2a606cf8307a818a836b339051ca8fcb04fa80139b5a5b61547bde0043ebd06b0230fe605f4f5260ccd67b7480e293642f34552ab9f69c5e96bbeb503ae30215d799a3ed59101723172e1a319a2c5625ab5b74b67f8642a3e9158decbf0cca126da6e4893f80140a88c22750275b7c2715349ad781351d051d9142dc17412ae24af7454b5befcb241a3be6832f17d9c98a4ef337392c3ec091392f9f2ee749feddb06e62b238f3a593970f01b9175de820ce457077bd17dee6811c74c780202e1d6ca9a4c3f372c838d5d5a7158ba5b1e2883f7f6ab98d5f0e7ae12932bf22cbcc01c316ac77dfa46198d2cd30211220f4c3f19ea555e5dd8c2b69ed190ced6a12e734f8f87ef284504680f6d481304ee7b0a0a9a6fa912b05b42d8e6deb94ae67640583ae54279785e0cdafc66b768f471ca96dd757fc352c6f6347ecabaa009ba43a975a683c2cef87efcb013bcefed1a29c67266fa105c76fb0c1bb8994ff84ed9d4edd36b4e2d98005297aa7ca48354be4c92e1b9d4d02cdf675e7c62433f5a3cdedb51c5dbe68923243ecc31b7e35a27adef11455158ab397421eb85b3ce110f79ab36c4153f37b2cf433ab558297a3108a1984b4c94be8036639359a33a081a2b0f23526e7319efad98375f8b2062af94728a36e702ee1711252d9599b4d857e6a480ac1f037f70b31d08d6b9a7d518e04e13c656d2fdba99b48569704590d02b63367ad1888d70856c80e4ae66902a682582cc0de3cf6085e2db749aed26663166010c7f4370a6390fed9954866a263b4ff1e743e325a830101f72e0584fd3ef64ab7281d4c497fe8942a8c2df4bb2f144171ca34b9a7b4bb89e2d25bb89581fc2fb92bf3e5a644f7c9e1b77252046aa174340bbea9c8695a4ff951f6d56fef70e1edcfdd1e5025d33230caa2379dafc71a47e896b2053ea882b6f8639be36c1a67082906297a1d987bd9a7e6d84c38ead002fce8620b8ce03f8af4aaa684e748f1d5a63fb3bd9241f1e1cc98b60b6d7b2996daf45ad970f4cc4914e9b6df9dcd40b9ab3402a67c6657b95dead887bbbe6a241662b3464469d93e0ff73cbeee4b3960e48cb88f73b015a7bb9221415de306b8a584f25c8d8cf36f29bdc05e5a5da6be7fe421fb661889fd3f8dd8a9f4e45ed75eb2951edf4b84b3b44890c685332c1ca286ff401fa92d418432b740de50c5a1838dbac7dec6d8097eb8c2267ccbb08deaa5254de26bbbd13ff2d09b1541fefb1ccf81c3719d8f82838002309ba65dfedfab9358f9c7daaab525011c86385328f3f882a2767c5fd7ff892e2dca6caba8dc45cd2f9c059e5dd4b574ba79dd62367df8dfae84f4fc4dd5a74534a74cfeb14d9f7fbd73c661197d1711827b77c8ccb33bb20b4652b859de058fdd80107519ea1db2b28ca5ac298a34510fa34007af36698d94c153ee8ccc353de662eda55ec7873a9fbc5266fce4a4991a422b294336d82b8052484c21297f05db720510ebcbad693dcf4880ccf3ab3d1b682c90244f182df1f14c324164a487d16119d825991948062e30dbbacd071efc9eb0c54fb33ee3f3806f7712a7825a3563d96ed9940ff1bd723da042ad25dcf80b7f843a6685b7c1610cba083556eb76fa833ae9e5445ae320d00c36daf53c4f13db82590d34b72a9c8d97d89ba2f06ebd9c50c4086231df9351f8f2f9965883e2e7c2de5d9d87b5388fbaf05f91f89260c2d9586b9d879b09dae1c4ff4e35d0dac24b05ce87bc2001ae12fcdc0fa23a1cf4803452e2f9752d1609f578f73ebdf45e1f51e686c1dee7aa82c968e252c933b1c7c22805a07200be83095f102b61e4ee9d7b949fd6ddf3ac025f9cc4383fa7df58d5864b41df0616bdbe77273a88a026eb556e41a86bb9f4cf457247811fe04c983db92a6157bb9f2518eb5fd919917b6ac2dc7df82ec7239a143a3ca65892eda03387a5db6f29a59646d8dee09e1a8e03076788de3d030637f66d27a2fe8d30b783b088ee21ef9fff8c950a0b3d116a720fde806ccd4f44f684ad1e97c10cc14a196917a0cc05433aa18eca8731ef0c89460822430eb72d740a193b8fdb09515c2e023732e073d3a3786f538c40713a2c70fd8cd5fac3c7bfcd47e7e3c583e369d3661935b4e8be0c0ee4d3723ee75202032c3025cdf56a9f6b4ee7f78e8dd7929e61a2203fbc5420bb862d5b39e46bec8b17c1b3b4c74a1f9a3a1c0704b7d7b237404eb30f052883aa0438a8fdaf2b6c658efc559cadd94dddac28f3d15df7470f00f9c52e8de470898cae9985b02599f0664290eb2693c533806ed09b235186bbaae4ffa5ff71ea4e235acfa10ee71ac49d655de47348da1cb6ef8d8026907f92a4a4c3c273265158b201174f65986986d25d5266736e446e288b00a4c3f2efb2ae8174f742014bc02743dc1a7756fb42d4468bd650bda6e86faba3ada3a5b0d8c7963da84d6136adc30201ab340f8cb61da997c6089a54cb9e8ac7a007a19d4327ed0d251ec0f4c3780263f1d0954299fd18153ca74721c2a21bd0076078a5c141a210cf0a3712ce7182e805ef78ad37e955c4c88598f971824882150d249c593df0b86dbcbe037e440d5a2065e9756556c8b9f64f06e34b6fb295565d8dcee6299149386722360208167a3ea6ef486c038f38acbdcceeed1983216fcac64238b36c931f5641cb642abf80c952c1b6244b3c8e8cfe731960cdff5760e9d4acfcaeaad5a2a3a612d6644528469a1419495d12d3b17d0f91667465574734b2b4c2f381bc883708f6b3032bc871bfa5c59bdd14b27943eb284279d23ec904bd595a878d01b67eb3551be039d7c2caefb1e21589cbe21e97b6457f4823e512506bcd3b06d350cf884a28ca70f78fd3c5bea05bfb2c01e27f634b20773321ec6a162b1334379094278814f9d28ccf8271aa31c877da488535948d5c60bcf4e87f241e30902d9e481e20fcbbfeb3ad530bc1845ee6f9677715201d20f90af09865da6cc6f2ea57e24253d2bd853751fdb32a1e8b76845e6ea1683b9f25c541a2b1c4551269da57bb4eb95f29a11047ac6f86656fa5278910ba67c339ba6c23d4bfa619304972cf7776be1aea0a186d59a69cd3fd37881852d9013b7fd19df81ed78979e5f535631f1811f45efe33fc992aa41821f58e2ae5e672203243d93a8833f7f71586322a4bac934ebbc4b45b400c15721e7734ebd6e7c9b497e9c2607bb664b9b481789ee98c6ac5ce484510a349dba419bfaba0b7c6444cddaa167f0b9d4ca5b7bebff9923a776e95c6c4d7a3335bd440092710dbe2e3264090b4f13a138ac88b6ef97b5033c6910d2121084acdeeb534a50c00d2eaecbbd0a808beaa03de1fead84f2a1691dcb411f4fc14b6fa916a614aa6b2804f6b5add68eb86c1301d33bab28cf5d3d820cf1a1ebc7a238e8a5342dad5aaa1994cf2363e453283cbacac9afb5821547de7a553642234e365471b6987ec387122574e6a9f44baf781142d90ae831a0b6f78e83fd427b92ac47139aaa9c9869abc8429a7a065c799e07ff151c73c0ecf754ff266afd1dacff4ab688295cc5d291335a5f8b84419d6dd59a153f56cce9ccf63955cab6a98c512a110f0aee6dbf7d69c00dae98c23af4eb90cb3c29fbfea7001426a9f2c0081837d3f32e0623d77e56b238842832712b9ee434cf62ba4d3d37b9295875aad78f5eaed7eea65f779144729c7b9bbd081ef170d902b956af63c1977249408b24c1470d96760156da4b94298004190bade54278adba867b0c17d95d7403563798906b687b422c3e40c6b28962de49decddf5897ebcc6c6486a177e44323cf67852c1e02b33ba6ca00946410028cc5ad54bb875678c1f257080f3b98779c87f2c1748fca167d2dd6daf9b2fd30d0640dd5d9f238640d96b3490cf93bda1512b934e9439d0cfbc5303fe98a6dcae3f9b9d710d16e0169f630c6cc8dc1632ce9c3d71597c74b270dfd61ab4ffbf006ab6b9d60b24a2950d88bf5961531d98c24842209bec5eca276beab02ab59b5e7311598f9247e9d95703729055c614f6437f51faa0b905abd063f275b60c22095aa2a2342c9fb4275be5ac8fbf9f038b1ffcd945e8d776b11d77c756e392c823fa9f395f6f15f173c2fc1beec6a92a5054330bc06dc7a02c77ce3334efc4804653329bfba8a3ab32a8f35f5470b24661892145e05b75fd58ef6ca59e875f0ab7f9d524c1416998c3e057e935c89e77fa03f116e4ed5603083633cd8f0282e7e58676f01f1b80ea1ed08950145e34a30c15d55f69f2bf74c4ee17d337f572a095213378b71194b145c24e8c80bffa369a8a2114cc9e3c90ecb2698e25391ed1fa062356431ce9be1b7678a6003d4f7a3d04eeb871b97e998a55a9ee4a4e70cc931c9beb75643c3a9d43f3bfbdd0f4057bec9d2b979b0f090b4264d10d899fb3b9774d14e0618a12bb970f3be8fa05dbbf3aaf807bfef358c2721abe7345f7c11a93d62211f178a850da9c08a0504d2a963ccaf91448dc59ee0b4f8ab0ce769fe7c885ac4678f6da6454e11f7458469f4103f9791934da5903df3e5a6bbcd6366b77ebe8fbd9992705e0619f03c15c26f951d6c17244859566efd15d1a06efa9988ec66a1dbdfc4330ce075e3e3f9b53460bb38b3c528560caece5ead6d7a1522fb31ceeefbb64b5cc024666ea88beabb62686bd7fa9aacf1519bfdce74151347cf7a33615b6bae4feb45e3d359e5748ae8cc3b4dae38a83e526baa207396ea1613240a2c27d88a34d778de1eb65bdea2f527d90ebd2c47813d0dc7e30f70fd04e54e8f6ac2aabce16741f3584e7b33e5f8006b44ddc398562302fe2498fa5a910c30a5f8f4eef974080050e1dabf850176ee63b4b66d3b19d7f0d675d3800426c8fabd4ab386e734e3e33d7f3025d07df065a2940b6785b249e40b284bc4b780b7b22b43ba2e09ae935e898f56ba9fdebe060af71ec45e77966fd6fb90bc8cc475dcf76e3e5949b72925357ba8c82a092ca9447d661139db489ca3c09816b29c1386879a994a5926b98635afce77f926c418fe1b2edd8797a015f3806fc927dff9bb05f5c9ac71c501da0a76a17bf6c13a35c92e263a459c57ec11f747f19a7a0db6baea63e1ecac7c9356575a470c92e68d01575f2a7cb7b8ffca773c20357d55fe887890d4c32bcb3e5ced93602d384dfbbcd401fbba3f851fd470ecb46ac20c8862c1822f1502c51e9254aeb3b005d962a4a2c7d2539387008b7217064378ba3b6ed82b156c8bf7b285034e92a6a3ab3e83d4748d97608dd2ac5751251666f8311f940989c3af5ebbe8ee51ed9ab03296b4d5d42711ee442e57783647cbbe1015ffaa3f3bdd8a4b3d89fac1f3df27667af14148937b98707fd59ec8a38ca101585cf11ab2d909144944af8aeda5ce623e4212ad4b3612c8ffe56b529bcbb80f4313db4fa292b0ffdba3f36d1f4b1b214616586e1d3bf50dc09e423b02040274b52265f4508b136e294a0a8451da3d890970e99411b313a4f6925b93e2d6e3f211fa5f17c994aa398c761adb21462818e6fe4a3db177f1f3f7e52f04aedb159ecfc20293ecab495b4286c2f3d653dc1230be532726b9ed1f9f6e83f56059810b2b355355d759d734591d4a80c8bf411f793962a64ab351c8bb2d1306d2f81f78ccfbdbab8411955369ce0bb733f7278553b8536c598aeefacf748468ad57d8f6125c0550758b42d928a6e940f7890cab338fb78a198fec90ae0059c72e909f81a43b8d1c8494a0c9a7a1a83663545cec2045fd9ed88a8c976b41e151b757dcb816e1f1b4683e557cea93e1cf163e88cbbd8a1f14af455a67254a4b2c0dad72417f219603115733c154a0ac5daa4d10d1f92ae7827228954715769e86af01049df3123376a8d73580c9590586d3b0e7b82f62ac2ea12f704a839120f2130d5ccfaecec0f696802eb91fa608d7f3a79890c44c99f3ae7505a32d0d496283f2fcc07dde98815b17ba5713f627860715890c6ff28b3f880d7ec3b13ccb1f16cc434c13da910c5fa58f23422434b0d758898ff1be20a45be144df404ff74983b6ba6a988f66d3b7b0dcb1f9a4d283d2555126b34e947d146ed6b060fae6e46a91f9a88ffa4be20c7b4d85b9e64df441dbe74ca714d74c30a41a109fd662ba6cb93ba6657959b3e1308909a6444fcb12f4e6b8f336d6ab8c2ce22d6418d667a94a88fd959d6284c0a18d010c3bce7eb2417c3703ea7758d571fbeee927a12e58bca9fe4c3fcbdf20f0e53a38a3b16fae8575804f58670f19234b736843a275c2b91f04f62fe8be9783fee2cfd96440617b32b1a74a2bc0f804e589edc3dd5e6e915bea0fe8527e59b327b8a0ce4371c8efd68c1abbebf846bd56b4df024a150b795e1b33bf53b258704e9ff2d58e8d914f45fc77e7955a260b390601599f5741b16b76e64078f03fa47c678af9827ee542ed5963df92f4519cca8db293277d12fd3627869b153695eb1f5bd2aeb21bdb8ebe10239360277099d84ba642011e42a8195a4b24479091377da494a248dec0c6942f77bc38a2e60fc2a5989616ab6624537f724a91629fe83dce5f075119b697f8b719a3036f4322ef6b43a037404e1875a81071ba43761d5584247942aa0a115d22f984ba324e43ee66a11fe5bed1bcfc43b2352c294e86b752687bccc93c6d308796167b046d5f2f7e9435aa71da092a78493e8479972c32bedfe230ef1855e17edbc8da2fba9c86611562208e5936cffd93ab16c21de1a132ab24da688d7b40df9b91f09c73160f734dfd7754298acb29846ab70890f7b13fc5eaf7fdf1031a9db6a29a99f4ef64abbdc5da1060397e2ac0cc017e6a5674664f6d182a5c63c66bf96b569b6c57b81325458258135a66ef05dfc6b8f100dcaf96e3ccb82033a3e9c92ad9aa0aad5aae4e5b91c10f3fb7643b5bc81f2d64a65bb49614eb7fb69ccf877482fd0c3fd9a2f90cf8900f8fcf7f0cc2a3566262eb60c813c67c322985c7bb7e50a06fa7fd0ba0b2fefcb8030e429558cb53a0df1c2d40e70cf498b9d2541f004d2ed80dac148a15aac443f45bf1a17f61f3600534b92e54801f88fe4e837919167a6a5954f4709a92d98a2ca7dbe0c1bbf425e63fedd0d6aaba7e85017c7fe3d51220fcc733063c62380b7159e0b2b73f7075f4891fd7d79f2f1defde7535d1dd7dd141e166c59ba3bd26336cce7b6fbc245682be0ea064df288e41f3f39f697a94cd9e86d267ff7cfae4d02961421a931cfd73549250cd2abf5aeaa6d25d809e1d0418902997e26cab8624fbb8555b72bbd7d76256ce6dbf508a615a54b5a919a47c66be00e0eef3d2844bdf5888f604921afaf84e338616466aff5ffd6c31d060a293b81a915c1eab1e28eaec06413637c272d3d66f35e610dc4fd0497e2af96924b731081962269d7a578e56bf947370fe384f5e6c2c4b68a897db4219ed380c259dd0fe1a7c3279f9d8cc8c33ce2cc5b058e7d5b44942c973a27f7d5e7e99f3060a7f67f27f58a17563ab6e9bdb345d407821765971f82d5b6373aff36056dfdc4133527015deb2c911f183af2195ce616095194ef7108911f691f76cd11ac8a0c94eb92d6fdae4a58b844a908246fbb444090fa4e76f98023647d29ef161d17999b7e7b3f7aa1c689681c7478b3c10c154a07f54def0652987b20ec125946d8a65f1c6a387e7b0652b158af87cf36bf242cd1cfe9792f3b12dcbf3e885bc8438b8520434059c076c4716387a2ddad6c1174a8f6d4975c2a05c4adaed25a08ca252f0a09216144a2b34e3e719014afc7992f6c24e732594e3153acdeab27ea8727a420bb7039cc84ecae1263b1ae3c88c5c3984116f8e15759fbe7c52f1f5aecf696510c868e14a53ec53506de00d6cf7d2fbbaf28b8a21403701e6d2a0dd08e72d73254afc2c1d7a3bd39f5394f50778ec4ea3413e392183aed548dbad84a719781e9ed8e9caf10aaf377713190d54e4fdf70509d4ff94c95e3e808c9a549daf657aae7ec57d87ded8ac1ca1044718f371a3684800bcc4efd10575df3848fb05ef737c27af521265c2c4ee678280ad7435bc71a20225fe3cbfc31a2bd38653d270f3d82c847b2dd9e7051659bfab2281ffb1dcb39d46b2587535c17083abda9d26a8e71ec1ace2fd50d6da10a78fa428c7fcef4d9233a6c1438a2408d7adfa4259e8aa8274e2bce90b3a9794cce06cdab8b2ab2a84d26b57e9a06cea8bd1fb6cb0a50250c78f917efe0b34313a58ecb79400b2362fc8ee6caba6275c7099e14e204601cafabd08f4967c2289aae9a74e4cfea0952569de13af7e3fd163cc0f02167c490253ffe9d65378d045e0a3610352104f5ee16d6f2501825d23e27c0cfc1d29b268788191fe956f5881edb56eaba5d89f82d5e6a0bb384c56c888dc85f675aade0ec248a0e0395ac2faeed296c3e066b319fdf71b2d1dcd53b3af5be49a629d0139de988091487715033c779da45e69d48dd7d16eebeacee14ea02c00c204c4c20114750a81ba0842c9ec7aa7b3873c2df87154bde316d8cf170efaef0275a245d4d2b8545a3c709301a121f47caacd16c52de8a3935ab7a46412e7a0b8d9119bbac7fdfee933c73aa82cc3f19cb6c4b15cdf6372aa8bf0958e21b8e60951353c38e62daa8181a616fc50a232c909072227717848b10c5b8f0af4ad3262b972584b26673c8e0df044bc547f01d52d48a358e78e4c7aa001b7f8d5e3444f0790d9a85d4228df10b77fe7c0497558fa0e00c9a7b9f824cfd347379b2e92f1ecef13f2f22e36d06d7efdd8138826dcf7d92557e97952a5f43f64b87edab2a34038588e85b1e3196139c8da324c65c45fd79e0d6140985a14b28865c2363b700802f45964b15eeb6edf25f1b66eeefe12bd5f366bc0e7f644ca5c175d67e9644cd83c9c6d51dacc0fe83d2b49817b38e161683bbbd33406aa6d5e8950c95af9a4dca0588cf4b51bb2083d52d02d1cc6877f8919ba682c78033a45c8a5dabee783fe3762ff0e86067f57fdadeb12d182f5f8babaa06c10071907af2eb62595085591e835c6f99e936ced06e8cd045a7be9a50814217623617f62eff1b23bc7debb975f41ca9a4290be952569465e235f2161de43d997379e6b21076f8907a2003433df5fac35a6c4d5c887217305dd910fcf169abd229221ebacbcb9391eff455f8e61d24ed75eb9872eaf107ccc744dd3488b6203ef91990208d990635a46b36dbfd9c991db85ac0946f60753432912ed83ae23fbd5238969e7e0dc1ac1f5c9739c66bf954690ad126d66a561531c28391de3629ee33a35ccc95ebbcd28a81688a02049b4e5922fef5a71f2372a58b95d639496de83f1bc918c3fa7c92b8bc73e0e8bf2c00ed664632f545fefb7e29a625f624cd744425bb60189cea92e623072f17efd9e8a507ab19451d67d033e687ecd108672bea145f4a0171cc75958688491acf7d36e1cda4f20a659f1fc732bccbb2c501cd7d0e6a1b13 : Nat)
end Hensel

end SourceModule9

/-! Source module HenselSound -/
section SourceModule10
namespace Hensel
def poly (b : Int) : Int := b*b+b+1

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem roots_mod (j : Nat) (a b : Int) (hj : 0<j)
    (ha : (7:Int)^j ∣ poly a) (hb : (7:Int)^j ∣ poly b) :
    b % ((7:Int)^j) = a % ((7:Int)^j) ∨
    b % ((7:Int)^j) = (-a-1) % ((7:Int)^j) := by
  have hPl : (7:Int) ∣ (7:Int)^j := by
    cases j with
    | zero => omega
    | succ j => rw [Int.pow_succ]; exact Int.dvd_mul_left _ _
  have hs : ¬(7:Int) ∣ 2*a+1 :=
    Gap.simple_root 7 a 1 (by omega) (by simpa [poly] using Int.dvd_trans hPl ha)
  have hprod : (7:Int)^j ∣ (b-a)*(b+a+1) := by
    have hsub := Int.dvd_sub hb ha
    have eq : poly b-poly a=(b-a)*(b+a+1) := by unfold poly; grind
    exact eq ▸ hsub
  by_cases hd : (7:Int) ∣ b-a
  · have hn : ¬(7:Int) ∣ b+a+1 := by
      intro h
      have hdif := Int.dvd_sub h hd
      have eq : b+a+1-(b-a)=2*a+1 := by omega
      exact hs (eq ▸ hdif)
    have hdiv : (7:Int)^j ∣ b-a :=
      Gap.cancel_pow 7 (b+a+1) (by omega) hn j (b-a) (by rwa [Int.mul_comm])
    exact Or.inl (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hdiv))
  · have hdiv := Gap.cancel_pow 7 (b-a) (by omega) hd j (b+a+1) hprod
    have heq : b-(-a-1)=b+a+1 := by omega
    rw [← heq] at hdiv
    exact Or.inr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hdiv))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem lower_root {j J : Nat} (hj : j≤J) (r : Int)
    (hr : (7:Int)^J ∣ poly r) : (7:Int)^j ∣ poly r := by
  have hp : (7:Nat)^j ∣ (7:Nat)^J := Nat.pow_dvd_pow _ hj
  have hi := Int.natCast_dvd_natCast.mpr hp
  simp only [Int.natCast_pow] at hi
  exact Int.dvd_trans hi hr

def allowed (j : Nat) (x : Int) : Bool :=
  decide ((3:Int)^(j-1) ≤ x+2 ∧ x+2 ≤ (3:Int)^j)

def safeAt (j : Nat) : Bool :=
  !(allowed j (rootFinal % ((7:Int)^j))) &&
  !(allowed j ((-rootFinal-1) % ((7:Int)^j)))

def chunkSafe (s len : Nat) : Bool :=
  (List.range len).all (fun i => safeAt (s+i))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem chunk_sound {s len j : Nat} (hc : chunkSafe s len = true)
    (h1 : s ≤ j) (h2 : j < s+len) : safeAt j = true := by
  unfold chunkSafe at hc
  have hg := List.all_eq_true.mp hc (j-s) (List.mem_range.mpr (by omega))
  simp only [show s+(j-s)=j by omega] at hg
  exact hg

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem safe_excludes {j : Nat} (hj : 0<j) (hroot : (7:Int)^j ∣ poly rootFinal)
    (hs : safeAt j = true) (b : Int) (hb0 : 0≤b) (hb7 : b<(7:Int)^j)
    (hb3lo : (3:Int)^(j-1) ≤ b+2) (hb3hi : b+2 ≤ (3:Int)^j) :
    ¬ (7:Int)^j ∣ poly b := by
  intro hb
  have h := roots_mod j rootFinal b hj hroot hb
  rw [Int.emod_eq_of_lt hb0 hb7] at h
  have hbmem : allowed j b = true := by simp [allowed,hb3lo,hb3hi]
  unfold safeAt at hs
  rcases h with h|h <;> rw [h] at hbmem <;> simp_all

end Hensel

end SourceModule10

/-! Source module FiniteH2 (seven-anchor certificate) -/
section SourceModule11
namespace Hensel

/-- At the smaller modulus, both roots exceed the largest possible b in
the entire precision interval [m,h]. -/
def anchorSafe (m h : Nat) : Prop :=
    (3:Int)^h < rootFinal % ((7:Int)^m) ∧
    (3:Int)^h < (-rootFinal-1) % ((7:Int)^m)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem final_is_root : (7:Int)^30000 ∣ poly rootFinal := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem anchor_0 : anchorSafe 2049 3073 := by unfold anchorSafe; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem anchor_1 : anchorSafe 3074 4611 := by unfold anchorSafe; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem anchor_2 : anchorSafe 4612 6918 := by unfold anchorSafe; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem anchor_3 : anchorSafe 6919 10378 := by unfold anchorSafe; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem anchor_4 : anchorSafe 10379 15568 := by unfold anchorSafe; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem anchor_5 : anchorSafe 15569 23353 := by unfold anchorSafe; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem anchor_6 : anchorSafe 23354 30000 := by unfold anchorSafe; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem every_anchor {j : Nat} (hlo : 2049≤j) (hhi : j≤30000) :
    ∃ m h : Nat, 0 < m ∧ m≤j ∧ j≤h ∧ anchorSafe m h := by
  by_cases h0 : j≤3073
  · exact ⟨2049,3073,by omega,by omega,h0,anchor_0⟩
  by_cases h1 : j≤4611
  · exact ⟨3074,4611,by omega,by omega,h1,anchor_1⟩
  by_cases h2 : j≤6918
  · exact ⟨4612,6918,by omega,by omega,h2,anchor_2⟩
  by_cases h3 : j≤10378
  · exact ⟨6919,10378,by omega,by omega,h3,anchor_3⟩
  by_cases h4 : j≤15568
  · exact ⟨10379,15568,by omega,by omega,h4,anchor_4⟩
  by_cases h5 : j≤23353
  · exact ⟨15569,23353,by omega,by omega,h5,anchor_5⟩
  exact ⟨23354,30000,by omega,by omega,hhi,anchor_6⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem anchor_excludes {m j h : Nat} (hm : 0 < m) (hmj : m≤j)
    (hjh : j≤h) (hhi : j≤30000) (hc : anchorSafe m h)
    (b : Int) (hb0 : 0≤b) (hb3 : b<(3:Int)^j) :
    ¬ (7:Int)^j ∣ poly b := by
  intro hb
  have hroot := lower_root (Nat.le_trans hmj hhi) rootFinal final_is_root
  have hrootb := lower_root hmj b hb
  have hp := roots_mod m rootFinal b hm hroot hrootb
  have hpow : (3:Int)^j ≤ (3:Int)^h := by
    have hh : (3:Nat)^j ≤ (3:Nat)^h := Nat.pow_le_pow_right (by decide) hjh
    simpa only [Int.natCast_pow, show ((3:Nat):Int)=3 by decide] using Int.ofNat_le.mpr hh
  have hb3' := Int.lt_of_lt_of_le hb3 hpow
  have hb7 : b<(7:Int)^m := by
    have hpos : 0<(7:Int)^m := Int.pow_pos (by omega)
    have hmod := Int.emod_lt_of_pos rootFinal hpos
    exact Int.lt_trans (Int.lt_trans hb3' hc.1) hmod
  rw [Int.emod_eq_of_lt hb0 hb7] at hp
  rcases hp with hp|hp
  · exact (Int.not_lt_of_ge (by rw [hp]; exact Int.le_of_lt hc.1)) hb3'
  · exact (Int.not_lt_of_ge (by rw [hp]; exact Int.le_of_lt hc.2)) hb3'

/- Same finite interface; seven exact anchor checks replace 27,952 individual layers. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem finite_plus_minus (j : Nat) (b : Int)
    (hlo : 2049≤j) (hhi : j≤30000) (hb : 1≤b)
    (_h3lo : (3:Int)^(j-1) ≤ b+1) (h3hi : b+1 < (3:Int)^j) :
    (¬ (7:Int)^j ∣ b*b+b+1) ∧ (¬ (7:Int)^j ∣ b*b-b+1) := by
  obtain ⟨m,h,hm,hmj,hjh,hc⟩ := every_anchor hlo hhi
  constructor
  · exact anchor_excludes hm hmj hjh hhi hc b (by omega) (by omega)
  · have hh : ¬ (7:Int)^j ∣ poly (b-1) :=
      anchor_excludes hm hmj hjh hhi hc (b-1) (by omega) (by omega)
    have heq : poly (b-1)=b*b-b+1 := by unfold poly; grind
    rwa [heq] at hh

end Hensel

end SourceModule11

/-! Source module H2Interface -/
section SourceModule12

namespace Hensel

/-- Exact statement of the official R1.H1.R2.H2, without importing its parent. -/
def OfficialH2 : Prop :=
  ∀ b : ℕ, 2048 ≤ Nat.log 3 (b+1) →
    (¬ (7 : ℤ) ^ (Nat.log 3 (b+1) + 1) ∣ (b : ℤ)^2 + b + 1) ∧
    (¬ (7 : ℤ) ^ (Nat.log 3 (b+1) + 1) ∣ (b : ℤ)^2 - b + 1)

/-- Only the tail remains to establish the official statement. -/
def TailH2 : Prop :=
  ∀ (j : ℕ) (b : ℤ), 30000 ≤ j → 1 ≤ b →
    (3 : ℤ) ^ (j-1) ≤ b+1 → b+1 < (3 : ℤ)^j →
    (¬ (7 : ℤ)^j ∣ b*b+b+1) ∧ (¬ (7 : ℤ)^j ∣ b*b-b+1)

theorem log_bounds (b : ℕ) :
    (3 : ℤ)^(Nat.log 3 (b+1)+1-1) ≤ (b : ℤ)+1 ∧
    (b : ℤ)+1 < (3 : ℤ)^(Nat.log 3 (b+1)+1) := by
  have h1 := Nat.pow_log_le_self 3 (show b+1 ≠ 0 by omega)
  have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (b+1)
  have hc : ((3:ℕ):ℤ) = 3 := by decide
  constructor
  · simpa only [Nat.add_sub_cancel, Int.natCast_pow, Int.natCast_add, Int.natCast_one, hc] using
      (Int.ofNat_le.mpr h1)
  · simpa only [Int.natCast_pow, Int.natCast_add, Int.natCast_one, Nat.succ_eq_add_one, hc] using
      (Int.ofNat_lt.mpr h2)

theorem official_finite (b : ℕ) (hlo : 2048 ≤ Nat.log 3 (b+1))
    (hhi : Nat.log 3 (b+1)+1 ≤ 30000) :
    (¬ (7 : ℤ) ^ (Nat.log 3 (b+1) + 1) ∣ (b : ℤ)^2 + b + 1) ∧
    (¬ (7 : ℤ) ^ (Nat.log 3 (b+1) + 1) ∣ (b : ℤ)^2 - b + 1) := by
  have bpos : 1 ≤ (b : ℤ) := by
    by_contra h
    have hb : b = 0 := by omega
    subst b
    exact (by decide : ¬ (2048 ≤ Nat.log 3 (0+1))) hlo
  have bounds := log_bounds b
  simpa only [show ∀ z : ℤ, z^2 = z*z from fun z => by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]] using
    finite_plus_minus (Nat.log 3 (b+1)+1) b (by omega) hhi bpos bounds.1 bounds.2

theorem official_of_tail (tail : TailH2) : OfficialH2 := by
  intro b hlo
  by_cases hhi : Nat.log 3 (b+1)+1 ≤ 30000
  · exact official_finite b hlo hhi
  have bpos : 1 ≤ (b : ℤ) := by
    by_contra h
    have hb : b = 0 := by omega
    subst b
    exact (by decide : ¬ (2048 ≤ Nat.log 3 (0+1))) hlo
  have bounds := log_bounds b
  simpa only [show ∀ z : ℤ, z^2 = z*z from fun z => by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]] using
    tail (Nat.log 3 (b+1)+1) b (by omega) bpos bounds.1 bounds.2

end Hensel

end SourceModule12

/-! Source module PadeTailAssembly -/
section SourceModule13

namespace PadeAux

/-- The outstanding arithmetic approximation witness, in squared norm form. -/
def PadeWitness (J : ℕ) (mu : IntQuad) : Prop :=
  ∃ (r : ℕ) (Q E xi : IntQuad),
    r ≤ 27*J ∧ 27*J-1 ≤ r ∧ xi ≠ (0,0) ∧
    betaScale (40*J) xi = zSub (zMul zGamma Q) (zMul E (zConj mu)) ∧
    (zNorm Q:ℚ) ≤ (343:ℚ)^r*(13*J*(cA*cM)^J/cM)^2 ∧
    (zNorm E:ℚ) ≤ (343:ℚ)^(40*J-r-1)*3^(2*r+1)*(13*J*cA^J/4^r)^2

theorem witness_impossible (J s : ℕ) (hJ : 250 ≤ J) (hs : s < 120)
    (mu : IntQuad)
    (hmu : (zNorm mu:ℚ) ≤ (3:ℚ)^(2*(120*J+s))/(343:ℚ)^(40*J))
    (hw : PadeWitness J mu) : False := by
  obtain ⟨r,Q,E,xi,hr,hr',hxi,he,hq,hE⟩ := hw
  have hsmall := q_small_norm J r hJ hr _ hq
  have hsmall' : 12*zNorm Q < (343:ℤ)^(40*J) := by exact_mod_cast hsmall
  have hFund := fundamental_norm (40*J) xi Q E mu hxi he hsmall'
  have hFund' : (343:ℚ)^(40*J)<4*(zNorm E:ℚ)*(zNorm mu:ℚ) := by exact_mod_cast hFund
  have hE' := e_normalized_bound J r hJ hr hr' _ hE
  have hMu' := mu_upper J s hs _ hmu
  have hE0 : (0:ℚ) ≤ (zNorm E:ℚ) := by exact_mod_cast zNorm_nonneg E
  have hMu0 : (0:ℚ) ≤ (zNorm mu:ℚ) := by exact_mod_cast zNorm_nonneg mu
  exact (not_lt_of_ge (e_mu_small J hJ _ _ hE0 hMu0 hE' hMu').le) hFund'

/-- If a small b produces a large 7-power, its extracted coefficient has a small norm. -/
theorem extracted_norm_bound (J s : ℕ) (b c : ℤ) (hc : c=1 ∨ c= -1)
    (hb : 1≤b) (hb' : b+1<(3:ℤ)^(120*J+s)) (mu : IntQuad)
    (hnorm : (343:ℤ)^(40*J)*zNorm mu=b^2+c*b+1) :
    (zNorm mu:ℚ) ≤ (3:ℚ)^(2*(120*J+s))/(343:ℚ)^(40*J) := by
  have hpol : b^2+c*b+1 ≤ (b+1)^2 := by rcases hc with h|h <;> rw [h] <;> nlinarith
  have hp : 0≤b+1 := by omega
  have hpow : (b+1)^2 ≤ ((3:ℤ)^(120*J+s))^2 := by
    exact pow_le_pow_left₀ hp hb'.le 2
  have hn : (343:ℤ)^(40*J)*zNorm mu ≤ (3:ℤ)^(2*(120*J+s)) := by
    rw [hnorm, Nat.mul_comm 2 (120*J+s), pow_mul]
    exact hpol.trans hpow
  have hn' : (343:ℚ)^(40*J)*(zNorm mu:ℚ) ≤ (3:ℚ)^(2*(120*J+s)) := by
    exact_mod_cast hn
  exact (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hn')

/-- Full tail, conditional only on construction of the approximation witness.
    The witness hypothesis is *not* established in this file. -/
theorem tail_of_witness
    (construct : ∀ (J : ℕ) (b c : ℤ) (mu : IntQuad),
      250 ≤ J → 1 ≤ b → (c=1 ∨ c= -1) →
      (betaScale (40*J) mu=(b,-c) ∨ betaScale (40*J) mu=zConj (b,-c)) →
      PadeWitness J mu) : Hensel.TailH2 := by
  intro n b hn hb _ hb'
  let J := n/120
  let s := n%120
  have hJ : 250≤J := by dsimp [J]; omega
  have hs : s<120 := by dsimp [s]; omega
  have hns : n=120*J+s := by dsimp [J,s]; omega
  have h3k : 3*(40*J)≤n := by omega
  have avoid (c:ℤ) (hc:c=1 ∨ c= -1) : ¬(7:ℤ)^n ∣ b^2+c*b+1 := by
    intro hd
    obtain ⟨mu, he, _, hnorm⟩ := polynomial_norm_extract b c hc n (40*J) h3k hd
    have hupper := extracted_norm_bound J s b c hc hb (by rwa [← hns]) mu hnorm
    exact witness_impossible J s hJ hs mu hupper (construct J b c mu hJ hb hc he)
  constructor
  · simpa only [pow_two, one_mul] using avoid 1 (Or.inl rfl)
  · simpa only [pow_two, neg_mul, one_mul, sub_eq_add_neg] using avoid (-1) (Or.inr rfl)

theorem official_of_witness
    (construct : ∀ (J : ℕ) (b c : ℤ) (mu : IntQuad),
      250 ≤ J → 1 ≤ b → (c=1 ∨ c= -1) →
      (betaScale (40*J) mu=(b,-c) ∨ betaScale (40*J) mu=zConj (b,-c)) →
      PadeWitness J mu) : Hensel.OfficialH2 :=
  Hensel.official_of_tail (tail_of_witness construct)

end PadeAux

end SourceModule13

/-! Source module PadePrefactor -/
section SourceModule14

open Nat
open scoped BigOperators
namespace PadeAux

/-- A single binomial term cannot exceed the entire binomial sum. -/
theorem weighted_choose_le (n k x y : ℕ) (hk : k ≤ n) :
    (n.choose k:ℚ)*(x:ℚ)^k*(y:ℚ)^(n-k) ≤ (x+y:ℚ)^n := by
  rw [add_pow]
  have h := Finset.single_le_sum (f:=fun m : ℕ => (x:ℚ)^m*(y:ℚ)^(n-m)*(n.choose m:ℚ))
    (fun (i : ℕ) _ => by positivity) (Finset.mem_range.mpr (by omega : k < n+1))
  simpa [mul_comm,mul_left_comm,mul_assoc] using h

def padePref (J r : ℕ) : ℚ :=
  ((40*J+r)!:ℚ) / (((40*J-r-1)!:ℚ)*((r)!:ℚ)^2)

lemma fact_cast_pos (n:ℕ) : 0 < ((Nat.factorial n : ℕ):ℚ) := by exact_mod_cast Nat.factorial_pos n
lemma fact_cast_pred (n:ℕ) (hn:0<n) : (n:ℚ)*((Nat.factorial (n-1) : ℕ):ℚ)=((Nat.factorial n : ℕ):ℚ) := by
  exact_mod_cast Nat.mul_factorial_pred (by omega : n≠0)

theorem prefactor_eq (J : ℕ) (hJ : 1≤J) :
    padePref J (27*J) = (13*J:ℚ)*((67*J).choose (13*J):ℚ)*((54*J).choose (27*J):ℚ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (n:=67*J) (k:=13*J) (by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (n:=54*J) (k:=27*J) (by omega)
  rw [show 67*J-13*J=54*J by omega] at h1
  rw [show 54*J-27*J=27*J by omega] at h2
  have h1' : ((67*J).choose (13*J):ℚ)*((13*J)!:ℚ)*((54*J)!:ℚ)=((67*J)!:ℚ) := by exact_mod_cast h1
  have h2' : ((54*J).choose (27*J):ℚ)*((27*J)!:ℚ)*((27*J)!:ℚ)=((54*J)!:ℚ) := by exact_mod_cast h2
  have hf := fact_cast_pred (13*J) (by omega)
  unfold padePref
  rw [show 40*J+27*J=67*J by omega, show 40*J-27*J-1=13*J-1 by omega,
      ← h1', ← h2', ← hf]
  push_cast
  have h13 := fact_cast_pos (13*J-1)
  have h27 := fact_cast_pos (27*J)
  field_simp

theorem prefactor_ratio (J : ℕ) (hJ : 1≤J) :
    padePref J (27*J-1) = (729/871:ℚ)*padePref J (27*J) := by
  have h67 := fact_cast_pred (67*J) (by omega)
  have h13 := fact_cast_pred (13*J) (by omega)
  have h27 := fact_cast_pred (27*J) (by omega)
  have h67p := fact_cast_pos (67*J-1)
  have h13p := fact_cast_pos (13*J-1)
  have h27p := fact_cast_pos (27*J-1)
  have hJp : 0<(J:ℚ) := by exact_mod_cast (show 0<J by omega)
  unfold padePref
  rw [show 40*J+(27*J-1)=67*J-1 by omega,show 40*J-(27*J-1)-1=13*J by omega,
      show 40*J+27*J=67*J by omega,show 40*J-27*J-1=13*J-1 by omega,
      ← h13,← h27,← h67]
  push_cast
  field_simp
  ring

theorem prefactor_main_bound (J:ℕ) (hJ:1≤J) :
    padePref J (27*J) ≤ (13*J:ℚ)*cA^J := by
  have hchoose1 := weighted_choose_le (67*J) (13*J) 13 54 (by omega)
  have hchoose2 := weighted_choose_le (54*J) (27*J) 27 27 (by omega)
  rw [show 67*J-13*J=54*J by omega] at hchoose1
  rw [show 54*J-27*J=27*J by omega, mul_assoc, ← pow_add, show 27*J+27*J=54*J by omega] at hchoose2
  norm_num only [Nat.cast_ofNat,show (13+54:ℚ)=67 by norm_num,show (27+27:ℚ)=54 by norm_num] at hchoose1 hchoose2
  have h1 : ((67*J).choose (13*J):ℚ) ≤ (67:ℚ)^(67*J)/(13^(13*J)*54^(54*J)) := by
    apply (le_div_iff₀ (by positivity)).2
    simpa [mul_assoc] using hchoose1
  have h2 : ((54*J).choose (27*J):ℚ) ≤ (54:ℚ)^(54*J)/27^(54*J) :=
    (le_div_iff₀ (by positivity)).2 hchoose2
  have hc : (67:ℚ)^67/(13^13*27^54) ≤ cA := by norm_num [cA]
  have hpow := pow_le_pow_left₀ (show 0≤(67:ℚ)^67/(13^13*27^54) by positivity) hc J
  rw [prefactor_eq J hJ]
  calc
    (13*J:ℚ)*((67*J).choose (13*J):ℚ)*((54*J).choose (27*J):ℚ)
      ≤ (13*J:ℚ)*((67:ℚ)^(67*J)/(13^(13*J)*54^(54*J))) *
          ((54:ℚ)^(54*J)/27^(54*J)) := by gcongr
    _ = (13*J:ℚ)*((67:ℚ)^67/(13^13*27^54))^J := by
      rw [div_pow, mul_pow, ← pow_mul,← pow_mul,← pow_mul]
      field_simp
    _ ≤ _ := by gcongr

theorem prefactor_bound (J r:ℕ) (hJ:1≤J) (hr:r≤27*J) (hr':27*J-1≤r) :
    padePref J r ≤ (13*J:ℚ)*cA^J := by
  have hmain := prefactor_main_bound J hJ
  have hpos : 0≤padePref J (27*J) := by unfold padePref; positivity
  have hh : r=27*J ∨ r=27*J-1 := by omega
  rcases hh with rfl|rfl
  · exact hmain
  · rw [prefactor_ratio J hJ]
    calc
      _ ≤ 1*padePref J (27*J) := mul_le_mul_of_nonneg_right (by norm_num) hpos
      _ = _ := one_mul _
      _ ≤ _ := hmain

end PadeAux

end SourceModule14

/-! Source module PadeWitnessAssembly -/
section SourceModule15
open scoped QuadraticAlgebra
namespace PadeAux

/-- All that is required of the two norm estimates, at the chosen adjacent parameters. -/
def HNormBounds : Prop :=
  ∀ J r : ℕ, 250 ≤ J → r ≤ 27*J → 27*J-1 ≤ r →
    ((hQ (40*J-r-1) r).norm:ℚ) ≤ (343:ℚ)^r*(13*J*(cA*cM)^J/cM)^2 ∧
    ((hE (40*J-r-1) r).norm:ℚ) ≤ (343:ℚ)^(40*J-r-1)*3^(2*r+1)*(13*J*cA^J/4^r)^2

theorem witness_of_norm_bounds (bounds : HNormBounds)
    (J : ℕ) (b c : ℤ) (mu : IntQuad) (hJ : 250 ≤ J) (_hb : 1≤b)
    (hc : c=1 ∨ c= -1)
    (he : betaScale (40*J) mu=(b,-c) ∨ betaScale (40*J) mu=zConj (b,-c)) :
    PadeWitness J mu := by
  let m := fromPair mu
  have he' : hBeta^(40*J)*m=fromPair (b,-c) ∨
      hBeta^(40*J)*m=star (fromPair (b,-c)) := by
    rcases he with he|he
    · exact Or.inl (by simpa [m] using congrArg fromPair he)
    · exact Or.inr (by simpa [m] using congrArg fromPair he)
  have hdif : hBeta^(40*J)*m-(star hBeta)^(40*J)*star m=hGamma ∨
      hBeta^(40*J)*m-(star hBeta)^(40*J)*star m= -hGamma := by
    have hh : (star hBeta)^(40*J)*star m=star (hBeta^(40*J)*m) := by simp [star_mul,star_pow,mul_comm]
    rw [hh]
    rcases he' with he1|he1
    · rw [he1]
      rcases hc with hc|hc <;> rw [hc]
      · right; ext <;> simp [fromPair,hGamma] <;> ring
      · left; ext <;> simp [fromPair,hGamma] <;> ring
    · rw [he1,star_star]
      rcases hc with hc|hc <;> rw [hc]
      · left; ext <;> simp [fromPair,hGamma] <;> ring
      · right; ext <;> simp [fromPair,hGamma] <;> ring
  have hm : m≠0 := by
    intro h
    rw [h,mul_zero,star_zero,mul_zero,sub_zero] at hdif
    rcases hdif with h|h
    · have := congrArg QuadraticAlgebra.re h
      norm_num [hGamma] at this
    · have := congrArg QuadraticAlgebra.re h
      norm_num [hGamma] at this
  have hchoose := h_choose_nonzero (13*J-1) (27*J-1) m hm
  have hs : ∃ r : ℕ, r≤27*J ∧ 27*J-1≤r ∧
      hQ (40*J-r-1) r*m-hP (40*J-r-1) r*star m ≠0 := by
    rcases hchoose with h|h
    · refine ⟨27*J-1, by omega, le_rfl, ?_⟩
      simpa only [show 13*J-1+1=40*J-(27*J-1)-1 by omega] using h
    · refine ⟨27*J, le_rfl, by omega, ?_⟩
      simpa only [show 27*J-1+1=27*J by omega,show 13*J-1=40*J-27*J-1 by omega] using h
  obtain ⟨r,hr,hr',hxi⟩ := hs
  let A := 40*J-r-1
  let Q := hQ A r
  let P := hP A r
  let E := hE A r
  let xi := Q*m-P*star m
  have hxi' : xi≠0 := hxi
  have hrem : hBeta^(40*J)*P-(star hBeta)^(40*J)*Q=E := by
    have h := h_remainder A r
    have ht : A+r+1=40*J := by dsimp [A]; omega
    rw [ht] at h
    exact h
  have hrel : hBeta^(40*J)*xi =
      Q*(hBeta^(40*J)*m-(star hBeta)^(40*J)*star m)-E*star m := by
    dsimp [xi]
    linear_combination -star m*hrem
  have hbnd := bounds J r hJ hr hr'
  rcases hdif with hdif|hdif
  · refine ⟨r,toPair Q,toPair E,toPair xi,hr,hr',?_,?_,?_,?_⟩
    · intro h; apply hxi'
      have hh := congrArg fromPair h
      rw [from_to] at hh
      exact hh
    · apply from_pair_inj
      simp only [from_scale,from_to,from_sub,from_mul,from_gamma,from_conj]
      change hBeta^(40*J)*xi=hGamma*Q-E*star m
      rw [hrel,hdif,mul_comm Q hGamma]
    · simpa [Q,A] using hbnd.1
    · simpa [E,A] using hbnd.2
  · refine ⟨r,toPair Q,toPair (-E),toPair (-xi),hr,hr',?_,?_,?_,?_⟩
    · intro h; have := congrArg fromPair h
      rw [from_to] at this
      have hh : -xi=0 := this
      exact hxi' (neg_eq_zero.mp hh)
    · apply from_pair_inj
      simp only [from_scale,from_to,from_sub,from_mul,from_gamma,from_conj]
      change hBeta^(40*J)*(-xi)=hGamma*Q-(-E)*star m
      rw [mul_neg,hrel,hdif]
      ring
    · simpa [Q,A] using hbnd.1
    · simpa [E,A] using hbnd.2

theorem official_of_norm_bounds (bounds : HNormBounds) : Hensel.OfficialH2 :=
  official_of_witness (witness_of_norm_bounds bounds)

end PadeAux

end SourceModule15

/-! Source module PadeNorm -/
section SourceModule16
namespace PadeAux
abbrev Quad := ℚ × ℚ

def qmul (z w : Quad) : Quad :=
  (z.1*w.1-z.2*w.2, z.1*w.2+z.2*w.1-z.2*w.2)

def qscale (t : ℚ) (z : Quad) : Quad := (t*z.1,t*z.2)
def qadd (z w : Quad) : Quad := (z.1+w.1,z.2+w.2)
def qsub (z w : Quad) : Quad := (z.1-w.1,z.2-w.2)
def qnorm (z : Quad) : ℚ := z.1^2-z.1*z.2+z.2^2

theorem qnorm_nonneg (z : Quad) : 0 ≤ qnorm z := by
  unfold qnorm
  nlinarith [sq_nonneg z.1, sq_nonneg z.2, sq_nonneg (z.1-z.2)]

theorem qnorm_mul (z w : Quad) : qnorm (qmul z w) = qnorm z * qnorm w := by
  unfold qnorm qmul
  dsimp
  ring

theorem qnorm_scale (t : ℚ) (z:Quad) : qnorm (qscale t z) = t^2*qnorm z := by
  unfold qnorm qscale
  dsimp
  ring

theorem qnorm_mix (t : ℚ) (z w : Quad) :
    qnorm (qadd (qscale (1-t) z) (qscale t w)) =
    (1-t)*qnorm z + t*qnorm w - t*(1-t)*qnorm (qsub z w) := by
  unfold qnorm qadd qscale qsub
  dsimp
  ring

theorem qnorm_convex (t : ℚ) (z w : Quad) (ht:0≤t) (ht':t≤1)
    (M : ℚ) (hz:qnorm z≤M) (hw:qnorm w≤M) :
    qnorm (qadd (qscale (1-t) z) (qscale t w)) ≤ M := by
  rw [qnorm_mix]
  have h1 := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ht')
  have h2 := mul_le_mul_of_nonneg_left hw ht
  have h3 : 0 ≤ t*(1-t)*qnorm (qsub z w) := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (qnorm_nonneg _)
  linarith

/-- Abstract recursive beta-weighted product estimate: any family of functionals satisfying the affine recursion is bounded by the product of endpoint norm bounds. -/
theorem beta_product_bound
    (T : ℕ → ℕ → List (Quad × Quad) → Quad)
    (empty : ∀ a b, T a b [] = (1,0))
    (step : ∀ a b u v L, T a b ((u,v)::L) =
      qadd (qscale ((b+1:ℕ)/((a+b+2:ℕ):ℚ)) (qmul u (T a (b+1) L)))
           (qscale ((a+1:ℕ)/((a+b+2:ℕ):ℚ)) (qmul v (T (a+1) b L)))) :
    ∀ (L : List (Quad × Quad)) (M : ℚ), 0 ≤ M →
      (∀ uv ∈ L, qnorm uv.1 ≤ M ∧ qnorm uv.2 ≤ M) →
      ∀ a b, qnorm (T a b L) ≤ M^L.length := by
  intro L
  induction L with
  | nil =>
    intro M hM hb a b
    rw [empty]
    norm_num [qnorm]
  | cons uv L ih =>
    intro M hM hb a b
    obtain ⟨u,v⟩ := uv
    have hu := (hb (u,v) (by simp)).1
    have hv := (hb (u,v) (by simp)).2
    have hL : ∀ uv ∈ L, qnorm uv.1 ≤ M ∧ qnorm uv.2 ≤ M :=
      fun uv h => hb uv (List.mem_cons_of_mem _ h)
    have hq1 := ih M hM hL a (b+1)
    have hq2 := ih M hM hL (a+1) b
    have hden : (0:ℚ)<((a+b+2:ℕ):ℚ) := by positivity
    let t : ℚ := ((a+1:ℕ):ℚ)/((a+b+2:ℕ):ℚ)
    have ht : 0≤t := by dsimp [t]; positivity
    have ht1 : t≤1 := by
      dsimp [t]
      apply (div_le_iff₀ hden).mpr
      push_cast
      linarith
    have hw : ((b+1:ℕ):ℚ)/((a+b+2:ℕ):ℚ) = 1-t := by
      dsimp [t]
      push_cast
      field_simp
      ring
    rw [step,hw,show ((a+1:ℕ):ℚ)/((a+b+2:ℕ):ℚ)=t by rfl]
    simp only [List.length_cons,pow_succ]
    apply qnorm_convex t _ _ ht ht1
    · rw [qnorm_mul]
      nlinarith only [mul_le_mul hu hq1 (qnorm_nonneg _) hM]
    · rw [qnorm_mul]
      nlinarith only [mul_le_mul hv hq2 (qnorm_nonneg _) hM]

end PadeAux

end SourceModule16

/-! Source module PadeBeta -/
section SourceModule17
open Polynomial
open scoped BigOperators
namespace PadeAux
noncomputable section

/-- Rational coefficient functional, no analytic integration. -/
def betaL (p : ℚ[X]) : ℚ := p.sum fun n c => c/(n+1:ℚ)

lemma betaL_add (p q:ℚ[X]) : betaL (p+q)=betaL p+betaL q := by
  unfold betaL
  exact sum_add_index p q _ (fun _ => zero_div _) (fun n a b => add_div a b _)

lemma betaL_neg (p:ℚ[X]) : betaL (-p) = -betaL p := by
  have h := betaL_add p (-p)
  simp [betaL] at h ⊢
  linarith

lemma betaL_sub (p q:ℚ[X]) : betaL (p-q)=betaL p-betaL q := by
  rw [sub_eq_add_neg,betaL_add,betaL_neg,sub_eq_add_neg]

lemma betaL_X_pow (n:ℕ) : betaL ((X:ℚ[X])^n)=1/(n+1:ℚ) := by
  unfold betaL
  rw [← monomial_one_right_eq_X_pow, sum_monomial_index _ _ (by simp)]

def betaMass (a b:ℕ) : ℚ :=
  (a.factorial:ℚ)*(b.factorial:ℚ)/((a+b+1).factorial:ℚ)

lemma betaMass_pos (a b:ℕ) : 0<betaMass a b := by
  unfold betaMass
  positivity

lemma betaMass_zero (a:ℕ) : betaMass a 0 = 1/(a+1:ℚ) := by
  unfold betaMass
  simp only [add_zero,Nat.factorial_zero,Nat.cast_one,mul_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add]
  field_simp

lemma betaMass_succ (a b:ℕ) :
    betaMass a (b+1) = betaMass a b - betaMass (a+1) b := by
  unfold betaMass
  rw [show a+(b+1)+1=a+b+1+1 by omega, show a+1+b+1=a+b+1+1 by omega]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem betaL_mass (a b:ℕ) :
    betaL ((X:ℚ[X])^a*(1-X)^b) = betaMass a b := by
  induction b generalizing a with
  | zero => simp [betaMass_zero,betaL_X_pow]
  | succ b ih =>
    have h : (X:ℚ[X])^a*(1-X)^(b+1) =
        X^a*(1-X)^b-X^(a+1)*(1-X)^b := by
      rw [pow_succ,pow_succ X a]; ring
    rw [h,betaL_sub,ih,ih,betaMass_succ]

lemma betaMass_ratio_left (a b:ℕ) :
    betaMass a (b+1) / betaMass a b =
      (b+1:ℚ)/(a+b+2:ℚ) := by
  unfold betaMass
  rw [show a+(b+1)+1=a+b+1+1 by omega]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

lemma betaMass_ratio_right (a b:ℕ) :
    betaMass (a+1) b / betaMass a b =
      (a+1:ℚ)/(a+b+2:ℚ) := by
  unfold betaMass
  rw [show a+1+b+1=a+b+1+1 by omega]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

lemma betaMass_diag_step (r:ℕ) :
    betaMass (r+1) (r+1) = betaMass r r * (r+1:ℚ)/(2*(2*r+3)) := by
  unfold betaMass
  rw [show r+1+(r+1)+1=r+r+1+1+1 by omega]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem betaMass_diagonal_le (r:ℕ) : betaMass r r ≤ (1/4:ℚ)^r := by
  induction r with
  | zero => norm_num [betaMass]
  | succ r ih =>
    rw [betaMass_diag_step,pow_succ,mul_div_assoc]
    have h : (r+1:ℚ)/(2*(2*r+3)) ≤ 1/4 := by
      apply (div_le_iff₀ (by positivity : 0 < (2*(2*r+3):ℚ))).mpr
      linarith
    exact mul_le_mul ih h (by positivity) (by positivity)

end
end PadeAux

end SourceModule17

/-! Source module PadeConcreteNorm -/
section SourceModule18
open Polynomial
open scoped BigOperators
namespace PadeAux
noncomputable section

lemma betaL_C_mul (c:ℚ) (p:ℚ[X]) : betaL (C c * p)=c*betaL p := by
  unfold betaL
  rw [← smul_eq_C_mul,sum_smul_index _ _ _ (fun _ => zero_div _)]
  unfold Polynomial.sum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  ring

def scalarAffine (u v:ℚ) : ℚ[X] := C u*(1-X)+C v*X

def betaWeight (a b:ℕ) : ℚ[X] := X^a*(1-X)^b

lemma betaL_weight_affine (a b:ℕ) (u v:ℚ) (p:ℚ[X]) :
    betaL (betaWeight a b * (scalarAffine u v*p)) =
      u*betaL (betaWeight a (b+1)*p) + v*betaL (betaWeight (a+1) b*p) := by
  have h : betaWeight a b * (scalarAffine u v*p) =
      C u*(betaWeight a (b+1)*p)+C v*(betaWeight (a+1) b*p) := by
    simp only [betaWeight,scalarAffine,pow_succ]
    ring
  rw [h,betaL_add,betaL_C_mul,betaL_C_mul]

def qpolyProduct : List (Quad × Quad) → ℚ[X] × ℚ[X]
  | [] => (1,0)
  | (u,v)::L =>
    let p := qpolyProduct L
    let A := scalarAffine u.1 v.1
    let B := scalarAffine u.2 v.2
    (A*p.1-B*p.2, A*p.2+B*p.1-B*p.2)

def betaT (a b:ℕ) (L:List (Quad × Quad)) : Quad :=
  (betaL (betaWeight a b*(qpolyProduct L).1)/betaMass a b,
   betaL (betaWeight a b*(qpolyProduct L).2)/betaMass a b)

lemma betaT_empty (a b:ℕ) : betaT a b [] = (1,0) := by
  simp only [betaT,qpolyProduct,mul_one,mul_zero,betaWeight,betaL_mass]
  have hn := (betaMass_pos a b).ne'
  simp [hn,betaL]

lemma betaT_step (a b:ℕ) (u v:Quad) (L:List (Quad × Quad)) :
    betaT a b ((u,v)::L) =
      qadd (qscale ((b+1:ℕ)/((a+b+2:ℕ):ℚ)) (qmul u (betaT a (b+1) L)))
           (qscale ((a+1:ℕ)/((a+b+2:ℕ):ℚ)) (qmul v (betaT (a+1) b L))) := by
  simp only [betaT,qpolyProduct]
  dsimp only [qadd,qscale,qmul]
  simp only [mul_sub,mul_add,betaL_sub,betaL_add,betaL_weight_affine]
  have hleft : betaMass a (b+1)/betaMass a b = ((b+1:ℕ):ℚ)/((a+b+2:ℕ):ℚ) := by
    push_cast
    exact betaMass_ratio_left a b
  have hright : betaMass (a+1) b/betaMass a b = ((a+1:ℕ):ℚ)/((a+b+2:ℕ):ℚ) := by
    push_cast
    exact betaMass_ratio_right a b
  rw [← hleft, ← hright]
  apply Prod.ext <;> dsimp <;>
    field_simp [(betaMass_pos a b).ne',(betaMass_pos a (b+1)).ne',(betaMass_pos (a+1) b).ne'] <;> ring

theorem concrete_beta_product_bound
    (L:List (Quad × Quad)) (M:ℚ) (hM:0≤M)
    (h:∀ uv ∈ L, qnorm uv.1≤M ∧ qnorm uv.2≤M) (a b:ℕ) :
    qnorm (betaT a b L) ≤ M^L.length :=
  beta_product_bound betaT betaT_empty betaT_step L M hM h a b

def betaBound : List (Quad × Quad) → ℚ
  | [] => 1
  | (u,v)::L => max (qnorm u) (qnorm v) * betaBound L

lemma betaBound_nonneg (L:List (Quad × Quad)) : 0≤betaBound L := by
  induction L with
  | nil => norm_num [betaBound]
  | cons uv L ih =>
    obtain ⟨u,v⟩ := uv
    exact mul_nonneg (le_trans (qnorm_nonneg u) (le_max_left _ _)) ih

theorem concrete_beta_product_max (L:List (Quad × Quad)) (a b:ℕ) :
    qnorm (betaT a b L) ≤ betaBound L := by
  induction L generalizing a b with
  | nil =>
    rw [betaT_empty]
    norm_num [qnorm,betaBound]
  | cons uv L ih =>
    obtain ⟨u,v⟩ := uv
    rw [betaT_step]
    have hden : (0:ℚ)<((a+b+2:ℕ):ℚ) := by positivity
    let t : ℚ := ((a+1:ℕ):ℚ)/((a+b+2:ℕ):ℚ)
    have ht : 0≤t := by dsimp [t]; positivity
    have ht1 : t≤1 := by
      dsimp [t]
      apply (div_le_iff₀ hden).mpr
      push_cast
      linarith
    have hw : ((b+1:ℕ):ℚ)/((a+b+2:ℕ):ℚ) = 1-t := by
      dsimp [t]
      push_cast
      field_simp
      ring
    rw [hw,show ((a+1:ℕ):ℚ)/((a+b+2:ℕ):ℚ)=t by rfl]
    apply qnorm_convex t _ _ ht ht1
    · rw [qnorm_mul]
      exact mul_le_mul (le_max_left _ _) (ih a (b+1)) (qnorm_nonneg _) (le_trans (qnorm_nonneg _) (le_max_left _ _))
    · rw [qnorm_mul]
      exact mul_le_mul (le_max_right _ _) (ih (a+1) b) (qnorm_nonneg _) (le_trans (qnorm_nonneg _) (le_max_left _ _))

end
end PadeAux

end SourceModule18

/-! Source module PadeLambda -/
section SourceModule19
namespace PadeAux
def qBeta : Quad := (19,1)
def qGamma : Quad := (1,2)
def qLambda : Quad := (20/343,37/343)

theorem lambda_mul_beta : qmul qBeta qLambda=qGamma := by
  norm_num [qBeta,qGamma,qLambda,qmul]

theorem lambda_norm : qnorm qLambda = 3/343 := by
  norm_num [qLambda,qnorm]

theorem lambda_shift_norm (t:ℚ) :
    qnorm (qadd (1-t,0) (qscale t qLambda)) = (1-t)^2+3*t/343 := by
  unfold qnorm qadd qscale qLambda
  dsimp
  ring

theorem lambda_remainder_norm (t:ℚ) :
    qnorm (qsub (1,0) (qscale t qLambda)) = 1-3*t/343+3*t^2/343 := by
  unfold qnorm qsub qscale qLambda
  dsimp
  ring

theorem lambda_remainder_norm_le (t:ℚ) (ht:0≤t) (ht':t≤1) :
    qnorm (qsub (1,0) (qscale t qLambda)) ≤ 1 := by
  rw [lambda_remainder_norm]
  nlinarith [mul_nonneg ht (sub_nonneg.mpr ht')]

theorem lambda_shift_norm_le (t:ℚ) (ht:0≤t) (ht':t≤1) :
    qnorm (qadd (1-t,0) (qscale t qLambda)) ≤ 1 := by
  rw [lambda_shift_norm]
  nlinarith [mul_nonneg ht (sub_nonneg.mpr ht')]

theorem lambda_shift_norm_nonneg (t:ℚ) : 0≤(1-t)^2+3*t/343 := by
  rw [← lambda_shift_norm]
  exact qnorm_nonneg _

theorem grid_convex_bound (x y t:ℚ) (hx:x≤y) (ht:x≤t) (ht':t≤y) :
    (1-t)^2+3*t/343 ≤ max ((1-x)^2+3*x/343) ((1-y)^2+3*y/343) := by
  by_cases he:x=y
  · have h:t=x := by linarith
    rw [h]
    exact le_max_left _ _
  · let w := (t-x)/(y-x)
    have hden : 0 < y-x := by linarith [lt_of_le_of_ne hx he]
    have hw:0≤w := by dsimp [w]; positivity
    have hw1:w≤1 := by
      dsimp [w]; apply (div_le_iff₀ hden).mpr; linarith
    have heq : t=(1-w)*x+w*y := by dsimp [w]; field_simp; ring
    have hh : (1-t)^2+3*t/343 =
        (1-w)*((1-x)^2+3*x/343)+w*((1-y)^2+3*y/343)-w*(1-w)*(x-y)^2 := by rw [heq]; ring
    rw [hh]
    have h1:=mul_le_mul_of_nonneg_left (le_max_left ((1-x)^2+3*x/343) ((1-y)^2+3*y/343)) (sub_nonneg.mpr hw1)
    have h2:=mul_le_mul_of_nonneg_left (le_max_right ((1-x)^2+3*x/343) ((1-y)^2+3*y/343)) hw
    have h3:0≤w*(1-w)*(x-y)^2 := by positivity
    nlinarith only [h1,h2,h3]

end PadeAux

end SourceModule19

/-! Source module PadeBetaBridge -/
section SourceModule20
open Polynomial
open scoped BigOperators
namespace PadeAux
noncomputable section

/-- Unnormalized beta functional on an affine product. -/
def betaU (a b:ℕ) (L:List (Quad × Quad)) : Quad := qscale (betaMass a b) (betaT a b L)

lemma betaU_coord (a b:ℕ) (L:List (Quad × Quad)) :
    betaU a b L =
      (betaL (betaWeight a b*(qpolyProduct L).1),
       betaL (betaWeight a b*(qpolyProduct L).2)) := by
  apply Prod.ext <;> simp only [betaU,qscale,betaT] <;> field_simp [(betaMass_pos a b).ne'] <;> ring

lemma betaWeight_split (a b:ℕ) : betaWeight a (b+1) + betaWeight (a+1) b = betaWeight a b := by
  simp only [betaWeight,pow_succ]
  ring

lemma betaU_split (a b:ℕ) (L:List (Quad × Quad)) :
    qadd (betaU a (b+1) L) (betaU (a+1) b L) = betaU a b L := by
  simp only [betaU_coord,qadd]
  apply Prod.ext <;> dsimp <;> rw [← betaL_add, ← add_mul, betaWeight_split]

lemma betaU_step (a b:ℕ) (u v:Quad) (L:List (Quad × Quad)) :
    betaU a b ((u,v)::L) =
      qadd (qmul u (betaU a (b+1) L)) (qmul v (betaU (a+1) b L)) := by
  simp only [betaU,betaT_step]
  have hleft : betaMass a (b+1)/betaMass a b = ((b+1:ℕ):ℚ)/((a+b+2:ℕ):ℚ) := by
    push_cast
    exact betaMass_ratio_left a b
  have hright : betaMass (a+1) b/betaMass a b = ((a+1:ℕ):ℚ)/((a+b+2:ℕ):ℚ) := by
    push_cast
    exact betaMass_ratio_right a b
  rw [← hleft, ← hright]
  apply Prod.ext <;> dsimp [qadd,qscale,qmul] <;>
    field_simp [(betaMass_pos a b).ne'] <;> ring

def betaPowerU (a b n:ℕ) (z:Quad) : Quad :=
    betaU a b (List.replicate n ((1,0),qsub (1,0) z))

lemma betaPowerU_zero (a b:ℕ) (z:Quad) :
    betaPowerU a b 0 z = (betaMass a b,0) := by
  simp [betaPowerU,betaU,betaT_empty,qscale]

lemma betaPowerU_succ (a b n:ℕ) (z:Quad) :
    betaPowerU a b (n+1) z =
      qsub (betaPowerU a b n z) (qmul z (betaPowerU (a+1) b n z)) := by
  unfold betaPowerU
  rw [List.replicate_succ,betaU_step,← betaU_split a b]
  apply Prod.ext <;> simp only [qadd,qsub,qmul] <;> ring

def qmulLinear (z:Quad) : Quad →ₗ[ℚ] Quad where
  toFun := qmul z
  map_add' := by
    intro x y
    apply Prod.ext <;> simp [qmul] <;> ring
  map_smul' := by
    intro c x
    apply Prod.ext <;> simp [qmul] <;> ring

def qPow (z:Quad) : ℕ → Quad
  | 0 => (1,0)
  | n+1 => qmul z (qPow z n)

def betaCoeff (a b n h:ℕ) : ℚ :=
    (-1:ℚ)^h * (n.choose h:ℚ) * betaMass (a+h) b

lemma betaCoeff_zero (a b n:ℕ) :
    betaCoeff a b n 0=betaMass a b := by simp [betaCoeff]

lemma betaCoeff_end (a b n:ℕ) :
    betaCoeff a b n n=(-1:ℚ)^n*betaMass (a+n) b := by simp [betaCoeff]

lemma betaCoeff_pascal (a b n h:ℕ) :
    betaCoeff a b (n+1) (h+1) =
      betaCoeff a b n (h+1) - betaCoeff (a+1) b n h := by
  unfold betaCoeff
  rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
  rw [show a+(h+1)=a+1+h by omega]
  ring

def betaSum (a b n:ℕ) (z:Quad) : Quad :=
    ∑ h ∈ Finset.range (n+1), betaCoeff a b n h • qPow z h

lemma betaSum_zero (a b:ℕ) (z:Quad) :
    betaSum a b 0 z = (betaMass a b,0) := by
  simp [betaSum,betaCoeff_zero,qPow]

lemma qsub_eq_sub (x y:Quad) : qsub x y=x-y := rfl

lemma qmulLinear_apply (z w:Quad) : qmulLinear z w=qmul z w := rfl

lemma qmul_qPow (z:Quad) (n:ℕ) : qmul z (qPow z n)=qPow z (n+1) := rfl

lemma betaSum_succ (a b n:ℕ) (z:Quad) :
    betaSum a b (n+1) z = betaSum a b n z - qmul z (betaSum (a+1) b n z) := by
  unfold betaSum
  rw [← qmulLinear_apply, map_sum]
  simp only [map_smul, qmulLinear_apply, qmul_qPow]
  rw [Finset.sum_range_succ' (f := fun h => betaCoeff a b (n+1) h • qPow z h)]
  rw [Finset.sum_range_succ' (f := fun h => betaCoeff a b n h • qPow z h)]
  simp only [betaCoeff_zero,betaCoeff_pascal,sub_smul]
  rw [Finset.sum_sub_distrib, Finset.sum_range_succ (f := fun h => betaCoeff a b n (h+1) • qPow z (h+1))]
  have hz : betaCoeff a b n (n+1)=0 := by simp [betaCoeff,Nat.choose_eq_zero_of_lt]
  rw [hz,zero_smul,add_zero]
  abel

theorem betaPowerU_expansion (a b n:ℕ) (z:Quad) :
    betaPowerU a b n z = betaSum a b n z := by
  induction n generalizing a b with
  | zero => rw [betaPowerU_zero,betaSum_zero]
  | succ n ih => rw [betaPowerU_succ,qsub_eq_sub,ih,ih,betaSum_succ]

def betaNormalizer (a b n:ℕ) : ℚ :=
    ((a+b+n+1).factorial:ℚ) / ((a.factorial:ℚ)*(b.factorial:ℚ)*(n.factorial:ℚ))

/-- The same factorial identity gives both Padé Q and E coefficients. -/
theorem betaCoeff_factorial (a b n h:ℕ) (hh:h≤n) :
    betaNormalizer a b n * (n.choose h:ℚ) * betaMass (a+h) b =
      ((a+b+n+1).choose (n-h):ℚ)*((a+h).choose h:ℚ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hh
  have h2 := Nat.choose_mul_factorial_mul_factorial (show n-h≤a+b+n+1 by omega)
  rw [show a+b+n+1-(n-h)=a+h+b+1 by omega] at h2
  have h3 := Nat.choose_mul_factorial_mul_factorial (show h≤a+h by omega)
  rw [show a+h-h=a by omega] at h3
  have H1 : (n.choose h:ℚ)*(h.factorial:ℚ)*((n-h).factorial:ℚ) = (n.factorial:ℚ) := by exact_mod_cast h1
  have H2 : ((a+b+n+1).choose (n-h):ℚ)*((n-h).factorial:ℚ)*((a+h+b+1).factorial:ℚ) =
      ((a+b+n+1).factorial:ℚ) := by exact_mod_cast h2
  have H3 : ((a+h).choose h:ℚ)*(h.factorial:ℚ)*(a.factorial:ℚ) = ((a+h).factorial:ℚ) := by exact_mod_cast h3
  unfold betaNormalizer betaMass
  rw [← H1,← H2,← H3]
  have hne : (n.choose h:ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hh).ne'
  field_simp

/-- Exact binomial sum for the unnormalized affine power product. -/
theorem betaPowerU_normalized (a b n:ℕ) (z:Quad) :
    betaNormalizer a b n • betaPowerU a b n z =
    ∑ h ∈ Finset.range (n+1),
      ((-1:ℚ)^h * ((a+b+n+1).choose (n-h):ℚ)*((a+h).choose h:ℚ)) • qPow z h := by
  rw [betaPowerU_expansion,betaSum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  rw [smul_smul]
  congr 1
  unfold betaCoeff
  have H := betaCoeff_factorial a b n h (by simpa using Finset.mem_range.mp hh)
  calc
    _ = (-1:ℚ)^h * (betaNormalizer a b n * (n.choose h:ℚ) * betaMass (a+h) b) := by ring
    _ = _ := by rw [H]; ring

/-- Explicit Padé Q affine-binomial evaluation in the rational Eisenstein pair algebra. -/
def qEvalSum (A r:ℕ) (z:Quad) : Quad :=
    ∑ h ∈ Finset.range (r+1),
      ((-1:ℚ)^h*((A+2*r+1).choose (r-h):ℚ)*((A+h).choose h:ℚ)) • qPow (qsub (1,0) z) h

/-- Explicit Padé E monomial evaluation in the rational Eisenstein pair algebra. -/
def eEvalSum (A r:ℕ) (z:Quad) : Quad :=
    ∑ h ∈ Finset.range (A+1),
      ((-1:ℚ)^h*((A+2*r+1).choose (A-h):ℚ)*((r+h).choose r:ℚ)) • qPow z h

theorem qEvalSum_beta (A r:ℕ) (z:Quad) :
    qEvalSum A r z =
      betaNormalizer A r r • betaU A r (List.replicate r ((1,0),z)) := by
  have H := betaPowerU_normalized A r r (qsub (1,0) z)
  unfold betaPowerU at H
  have hz : qsub (1,0) (qsub (1,0) z) = z := by
    apply Prod.ext <;> simp [qsub]
  rw [hz,show A+r+r+1=A+2*r+1 by omega] at H
  exact H.symm

theorem eEvalSum_beta (A r:ℕ) (z:Quad) :
    eEvalSum A r z =
      betaNormalizer r r A • betaU r r (List.replicate A ((1,0),qsub (1,0) z)) := by
  have H := betaPowerU_normalized r r A z
  unfold betaPowerU at H
  rw [show r+r+A+1=A+2*r+1 by omega] at H
  rw [H]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Nat.choose_symm (show j≤r+j by omega),show r+j-j=r by omega]


end
end PadeAux


end SourceModule20

/-! Source module PadeEvalBridge -/
section SourceModule21
open Polynomial
open scoped BigOperators
namespace PadeAux
noncomputable section

abbrev Eis := QuadraticAlgebra ℚ (-1) (-1)

/-- Interpret rational coordinate pairs as elements of ℚ[ω], ω²+ω+1=0. -/
def toEis : Quad →ₗ[ℚ] Eis where
  toFun z := ⟨z.1,z.2⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

lemma toEis_one : toEis (1,0) = 1 := rfl
lemma toEis_qsub (x y:Quad) : toEis (qsub x y) = toEis x - toEis y := rfl
lemma toEis_qmul (x y:Quad) : toEis (qmul x y) = toEis x * toEis y := by
  ext <;> simp [toEis,qmul] <;> ring

lemma toEis_qpow (z:Quad) (n:ℕ) : toEis (qPow z n) = (toEis z)^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [qPow,toEis_qmul,ih,pow_succ']

lemma intCast_mul_eq_Q_smul (k:ℤ) (x:Eis) : (k:Eis)*x=(k:ℚ) • x := by
  ext <;> simp <;> ring

theorem qEvalSum_eval₂ (A r:ℕ) (z:Quad) :
    toEis (qEvalSum A r z) = (Qpoly A r).eval₂ (Int.castRingHom Eis) (toEis z) := by
  unfold qEvalSum Qpoly
  rw [map_sum,Polynomial.eval₂_finsetSum]
  apply Finset.sum_congr rfl
  intro h hh
  rw [map_smul,toEis_qpow,toEis_qsub,toEis_one,Polynomial.eval₂_mul,
      Polynomial.eval₂_C,Polynomial.eval₂_pow,Polynomial.eval₂_sub,
      Polynomial.eval₂_one,Polynomial.eval₂_X]
  simp only [Int.coe_castRingHom,intCast_mul_eq_Q_smul]
  push_cast
  rfl

theorem eEvalSum_eval₂ (A r:ℕ) (z:Quad) :
    toEis (eEvalSum A r z) = (Epoly A r).eval₂ (Int.castRingHom Eis) (toEis z) := by
  unfold eEvalSum Epoly
  rw [map_sum,Polynomial.eval₂_finsetSum]
  apply Finset.sum_congr rfl
  intro h hh
  rw [map_smul,toEis_qpow,Polynomial.eval₂_monomial]
  simp only [Int.coe_castRingHom,intCast_mul_eq_Q_smul]
  push_cast
  rfl

/-- The actual Padé denominator evaluated at any rational Eisenstein element. -/
theorem Qpoly_eval_beta (A r:ℕ) (z:Quad) :
    (Qpoly A r).eval₂ (Int.castRingHom Eis) (toEis z) =
      betaNormalizer A r r • toEis (betaU A r (List.replicate r ((1,0),z))) := by
  rw [← qEvalSum_eval₂,qEvalSum_beta,map_smul]

/-- The actual Padé remainder factor evaluated at any rational Eisenstein element. -/
theorem Epoly_eval_beta (A r:ℕ) (z:Quad) :
    (Epoly A r).eval₂ (Int.castRingHom Eis) (toEis z) =
      betaNormalizer r r A • toEis (betaU r r (List.replicate A ((1,0),qsub (1,0) z))) := by
  rw [← eEvalSum_eval₂,eEvalSum_beta,map_smul]

def eisNorm (z:Eis) : ℚ := qnorm (z.re,z.im)

lemma eisNorm_toEis (z:Quad) : eisNorm (toEis z) = qnorm z := rfl

lemma smul_eq_qscale (c:ℚ) (z:Quad) : c • z = qscale c z := rfl

/-- Exact E bound: when both endpoints have Eisenstein norm ≤ 1,
the unnormalized mass and the normalization factor give the full estimate. -/
theorem Epoly_eval_norm_bound (A r:ℕ) (z:Quad) (hz:qnorm (qsub (1,0) z)≤1) :
    eisNorm ((Epoly A r).eval₂ (Int.castRingHom Eis) (toEis z)) ≤
      (betaNormalizer r r A)^2 * (betaMass r r)^2 := by
  rw [← eEvalSum_eval₂,eisNorm_toEis,eEvalSum_beta,smul_eq_qscale,qnorm_scale,betaU,qnorm_scale]
  have h := concrete_beta_product_bound (List.replicate A ((1,0),qsub (1,0) z)) 1 (by norm_num)
    (by intro uv huv; have H := List.eq_of_mem_replicate huv; rw [H]; exact ⟨by norm_num [qnorm],hz⟩) r r
  simp at h
  have hh2 : betaMass r r ^ 2 * qnorm (betaT r r (List.replicate A ((1,0),qsub (1,0) z))) ≤
      betaMass r r ^ 2 := by
    simpa using mul_le_mul_of_nonneg_left h (sq_nonneg (betaMass r r))
  apply mul_le_mul_of_nonneg_left hh2 (sq_nonneg (betaNormalizer r r A))

/-- Specialization to λ=(1+2ω)/(19+ω), the actual seven-adic Padé argument. -/
theorem Epoly_lambda_norm_bound (A r:ℕ) :
    eisNorm ((Epoly A r).eval₂ (Int.castRingHom Eis) (toEis qLambda)) ≤
      (betaNormalizer r r A)^2*(1/4:ℚ)^(2*r) := by
  have hz : qnorm (qsub (1,0) qLambda) ≤ 1 := by norm_num [qnorm,qsub,qLambda]
  have H := Epoly_eval_norm_bound A r qLambda hz
  apply le_trans H
  rw [show 2*r=r*2 by omega,pow_mul]
  have hm := betaMass_diagonal_le r
  have hh := mul_le_mul hm hm (le_of_lt (betaMass_pos r r)) (by positivity : 0≤(1/4:ℚ)^r)
  have hs : (betaMass r r)^2 ≤ ((1/4:ℚ)^r)^2 := by simpa [pow_two] using hh
  exact mul_le_mul_of_nonneg_left hs (sq_nonneg (betaNormalizer r r A))


end
end PadeAux


end SourceModule21

/-! Source module PadeSubdivision -/
section SourceModule22
open Polynomial
open scoped BigOperators
namespace PadeAux
noncomputable section

lemma betaL_monomial (n:ℕ) (c:ℚ) : betaL (monomial n c) = c/(n+1:ℚ) := by
  unfold betaL
  rw [sum_monomial_index _ _ (by simp)]

lemma betaL_smul_const (c:ℚ) (p:ℚ[X]) : betaL (C c * p)=c*betaL p := by
  unfold betaL
  rw [← smul_eq_C_mul,sum_smul_index _ _ _ (fun _ => zero_div _)]
  unfold Polynomial.sum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  ring

/-- Formal-polynomial fundamental theorem, not using integrals or analysis. -/
theorem betaL_derivative (p:ℚ[X]) : betaL p.derivative = p.eval 1 - p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [derivative_add,betaL_add,hp,hq,eval_add,eval_add]
    ring
  | monomial n c =>
    cases n with
    | zero => simp [betaL,derivative_monomial]
    | succ n =>
      rw [derivative_monomial,betaL_monomial,eval_monomial,eval_monomial]
      simp only [Nat.succ_sub_one, Nat.cast_succ, one_pow, mul_one, zero_pow (Nat.succ_ne_zero _), mul_zero,sub_zero]
      field_simp

lemma derivative_surj (p:ℚ[X]) : ∃ q:ℚ[X], q.derivative=p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp
    obtain ⟨Q,hQ⟩ := hq
    exact ⟨P+Q,by rw [derivative_add,hP,hQ]⟩
  | monomial n c =>
    refine ⟨monomial (n+1) (c/(n+1:ℚ)),?_⟩
    rw [derivative_monomial,show n+1-1=n by omega,Nat.cast_add,Nat.cast_one]
    congr 1
    field_simp

def subAffine (N:ℕ) (a:ℕ) : ℚ[X] := C ((a:ℚ)/N)+C (1/(N:ℚ))*X

lemma subAffine_derivative (N a:ℕ) :
    (subAffine N a).derivative = C (1/(N:ℚ)) := by
  simp [subAffine,derivative_add,derivative_mul]

lemma subAffine_eval_zero (N a:ℕ) : (subAffine N a).eval 0=(a:ℚ)/N := by
  simp [subAffine]

lemma subAffine_eval_one (N a:ℕ) : (subAffine N a).eval 1=((a+1:ℕ):ℚ)/N := by
  simp [subAffine,Nat.cast_succ,add_div]

lemma betaL_subinterval (N a:ℕ) (q:ℚ[X]) :
    (1/(N:ℚ))*betaL (q.derivative.comp (subAffine N a)) =
      q.eval (((a+1:ℕ):ℚ)/N)-q.eval ((a:ℚ)/N) := by
  rw [← betaL_smul_const,← subAffine_derivative N a,← derivative_comp,
      betaL_derivative,eval_comp,eval_comp,subAffine_eval_one,subAffine_eval_zero]

lemma subinterval_telescope (N m:ℕ) (q:ℚ[X]) :
    (∑ a∈Finset.range m, (q.eval (((a+1:ℕ):ℚ)/N)-q.eval ((a:ℚ)/N))) =
      q.eval ((m:ℚ)/N)-q.eval 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih]
    ring

/-- Exact rational subdivision into N equal intervals, for arbitrary rational polynomials. -/
theorem betaL_subdivision (N:ℕ) (hN : 0 < N) (p:ℚ[X]) :
    betaL p = (1/(N:ℚ)) * ∑ a∈Finset.range N, betaL (p.comp (subAffine N a)) := by
  obtain ⟨q,hq⟩ := derivative_surj p
  rw [← hq,betaL_derivative,Finset.mul_sum]
  simp_rw [betaL_subinterval]
  rw [subinterval_telescope]
  have hh : (N:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  simp [hh]

end
end PadeAux

end SourceModule22

/-! Source module PadeAverage -/
section SourceModule23
open scoped BigOperators
namespace PadeAux

theorem qnorm_sum_bound {ι:Type*} (s:Finset ι) (f:ι→Quad) (M:ℚ)
    (hM:0 ≤ M) (hf:∀ i ∈ s, qnorm (f i)≤M) :
    qnorm (∑ i∈s, f i) ≤ (s.card:ℚ)^2*M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [qnorm]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha]
    by_cases hs:s.card=0
    · have he : s=∅ := Finset.card_eq_zero.mp hs
      simp [he]
      exact hf a (Finset.mem_insert_self a s)
    · let n:ℚ := s.card
      have hn : 0 < n := by dsimp [n]; exact_mod_cast Nat.pos_of_ne_zero hs
      have hn1 : n+1 ≠ 0 := by positivity
      have hn0 : n ≠ 0 := hn.ne'
      let z := (∑ i∈s, f i)
      have hz : qnorm (qscale (1/n) z) ≤ M := by
        rw [qnorm_scale]
        have h := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        change qnorm z ≤ n^2*M at h
        have hp := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1/n)^2)
        calc
          _ ≤ (1/n)^2*(n^2*M) := hp
          _ = M := by field_simp
      have hfa := hf a (Finset.mem_insert_self a s)
      have hmix : qadd (qscale (1-1/(n+1)) (qscale (1/n) z)) (qscale (1/(n+1)) (f a)) =
          qscale (1/(n+1)) (f a + z) := by
        apply Prod.ext <;> simp only [qadd,qscale,Prod.fst_add,Prod.snd_add] <;> field_simp <;> ring
      have ht : 0 ≤ 1/(n+1) := by positivity
      have ht1 : 1/(n+1) ≤ 1 := by
        apply (div_le_iff₀ (by positivity : 0 < n+1)).mpr
        linarith
      have h := qnorm_convex (1/(n+1)) (qscale (1/n) z) (f a) ht ht1 M hz hfa
      rw [hmix,qnorm_scale] at h
      have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n+1)^2)
      calc
        qnorm (f a + ∑ i∈s,f i) = (n+1)^2*((1/(n+1))^2*qnorm (f a+z)) := by
          field_simp <;> rfl
        _ ≤ (n+1)^2*M := h'
        _ = _ := by simp [n]

theorem qnorm_average_bound {ι:Type*} (s:Finset ι) (f:ι→Quad) (M:ℚ)
    (hM:0 ≤ M) (hf:∀ i∈s,qnorm (f i)≤M) (hs:s.Nonempty) :
    qnorm (qscale (1/(s.card:ℚ)) (∑ i∈s,f i)) ≤ M := by
  rw [qnorm_scale]
  have h := qnorm_sum_bound s f M hM hf
  have hn : (s.card:ℚ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr hs)
  calc
    _ ≤ (1/(s.card:ℚ))^2*((s.card:ℚ)^2*M) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = M := by field_simp

end PadeAux

end SourceModule23

/-! Source module PadeRationalGrid -/
section SourceModule24
namespace PadeAux

def hfun (t:ℚ) := (1-t)^2+3*t/343

lemma gridH_eq (a:ℕ) (ha:a≤1000) :
    hfun ((a:ℚ)/1000) = (gridH a:ℚ)/(343*1000^2) := by
  unfold hfun gridH
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub ha]
  push_cast
  ring

theorem rational_grid (a:Fin 1000) :
    (1-(a.val:ℚ)/1000)^54*(((a.val+1:ℕ):ℚ)/1000)^26*
      (max (hfun ((a.val:ℚ)/1000)) (hfun (((a.val+1:ℕ):ℚ)/1000)))^27 <
      (55/10^16:ℚ)^2 := by
  let U : ℚ := (1000-a.val:ℕ)
  let V : ℚ := (a.val+1:ℕ)
  let H : ℚ := (max (gridH a.val) (gridH (a.val+1)):ℕ)
  have ha : a.val≤1000 := by omega
  have ha' : a.val+1≤1000 := by omega
  have hcert := grid_certificate a
  have hx : U^54*V^26*H^27*(10^16:ℚ)^2 <
      (1000:ℚ)^80*(343*1000^2)^27*55^2 := by
    dsimp [U,V,H]
    exact_mod_cast hcert
  have hU : 1-(a.val:ℚ)/1000 = U/1000 := by dsimp [U]; rw [Nat.cast_sub ha]; norm_num; ring
  have hH : max (hfun ((a.val:ℚ)/1000)) (hfun (((a.val+1:ℕ):ℚ)/1000)) =
      H/(343*1000^2) := by
    rw [gridH_eq _ ha,gridH_eq _ ha']
    dsimp [H]
    rw [Nat.cast_max]
    rw [max_div_div_right (by norm_num : (0:ℚ) ≤ 343*1000^2) _ _]
  rw [hU,hH,show (((a.val+1:ℕ):ℚ)/1000)=V/1000 by rfl]
  rw [div_pow,div_pow,div_pow,div_mul_div_comm,div_mul_div_comm,div_pow]
  have hd : (0:ℚ) < (1000:ℚ)^54*1000^26*(343*1000^2)^27 := by positivity
  rw [div_lt_div_iff₀ hd (by positivity)]
  rw [← pow_add]
  norm_num only [show 54+26=80 by decide]
  norm_num at hx ⊢
  simpa [mul_assoc,mul_left_comm,mul_comm] using hx

theorem residual_power_bound (J delta:ℕ) (hJ:1≤J) (hd:delta≤1)
    (U V H:ℚ) (hU0:0≤U) (hU1:U≤1) (hV0:0≤V) (hV1:V≤1) (hH0:0≤H) (hH1:H≤1) :
    U^(54*J-2*delta)*V^(26*J+2*delta-2)*H^(27*J-delta) ≤
       (U^54*V^26*H^27)^(J-1) := by
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul]
  have hu : U^(54*J-2*delta) ≤ U^(54*(J-1)) :=
    pow_le_pow_of_le_one hU0 hU1 (by omega)
  have hv : V^(26*J+2*delta-2) ≤ V^(26*(J-1)) :=
    pow_le_pow_of_le_one hV0 hV1 (by omega)
  have hh : H^(27*J-delta) ≤ H^(27*(J-1)) :=
    pow_le_pow_of_le_one hH0 hH1 (by omega)
  gcongr

end PadeAux

end SourceModule24

/-! Source module PadeQGridBridge -/
section SourceModule25
open Polynomial
open scoped BigOperators
namespace PadeAux
noncomputable section

def xPair : Quad × Quad := ((0,0),(1,0))
def oneSubXPair : Quad × Quad := ((1,0),(0,0))

lemma qpolyProduct_X_prepend (a:ℕ) (L:List (Quad × Quad)) :
    qpolyProduct (List.replicate a xPair ++ L) =
      (X^a*(qpolyProduct L).1, X^a*(qpolyProduct L).2) := by
  induction a with
  | zero => simp [qpolyProduct]
  | succ a ih =>
    rw [List.replicate_succ,List.cons_append]
    simp only [qpolyProduct]
    rw [ih]
    simp [xPair,scalarAffine,pow_succ]
    all_goals (constructor <;> ring)

lemma qpolyProduct_oneSubX_prepend (b:ℕ) (L:List (Quad × Quad)) :
    qpolyProduct (List.replicate b oneSubXPair ++ L) =
      ((1-X)^b*(qpolyProduct L).1, (1-X)^b*(qpolyProduct L).2) := by
  induction b with
  | zero => simp [qpolyProduct]
  | succ b ih =>
    rw [List.replicate_succ,List.cons_append]
    simp only [qpolyProduct]
    rw [ih]
    simp [oneSubXPair,scalarAffine,pow_succ]
    all_goals (constructor <;> ring)

lemma betaT_zero_coords (L:List (Quad × Quad)) :
    betaT 0 0 L =
      (betaL (qpolyProduct L).1,betaL (qpolyProduct L).2) := by
  norm_num [betaT,betaMass,betaWeight]

lemma betaU_as_betaT_prefix (a b:ℕ) (L:List (Quad × Quad)) :
    betaU a b L =
      betaT 0 0 (List.replicate a xPair ++ (List.replicate b oneSubXPair ++ L)) := by
  rw [betaU_coord,betaT_zero_coords,qpolyProduct_X_prepend,qpolyProduct_oneSubX_prepend]
  simp [betaWeight,mul_assoc]

def qmix (s:ℚ) (uv:Quad × Quad) : Quad :=
    qadd (qscale (1-s) uv.1) (qscale s uv.2)

def movePair (N i:ℕ) (uv:Quad × Quad) : Quad × Quad :=
    (qmix ((i:ℚ)/N) uv,qmix (((i+1:ℕ):ℚ)/N) uv)

lemma scalarAffine_comp_subAffine (N i:ℕ) (u v:ℚ) :
    (scalarAffine u v).comp (subAffine N i) =
      scalarAffine ((1-(i:ℚ)/N)*u+((i:ℚ)/N)*v)
        ((1-((i+1:ℕ):ℚ)/N)*u+(((i+1:ℕ):ℚ)/N)*v) := by
  simp only [scalarAffine,subAffine,add_comp,mul_comp,sub_comp,one_comp,
    C_comp,X_comp,Nat.cast_succ,add_div,map_add,map_sub,map_mul,map_one]
  ring

lemma qpolyProduct_comp_subAffine (N i:ℕ) (L:List (Quad × Quad)) :
    ((qpolyProduct L).1.comp (subAffine N i),
     (qpolyProduct L).2.comp (subAffine N i)) =
      qpolyProduct (L.map (movePair N i)) := by
  induction L with
  | nil => simp [qpolyProduct]
  | cons uv L ih =>
    obtain ⟨u,v⟩ := uv
    have h1 := congr_arg Prod.fst ih
    have h2 := congr_arg Prod.snd ih
    dsimp at h1 h2
    simp only [qpolyProduct,List.map_cons]
    apply Prod.ext <;> dsimp only <;>
      simp only [sub_comp,add_comp,mul_comp,scalarAffine_comp_subAffine,h1,h2,movePair,qmix,qadd,qscale]

theorem betaT_grid_average (N:ℕ) (hN:0<N) (L:List (Quad × Quad)) :
    betaT 0 0 L =
      qscale (1/(N:ℚ)) (∑ i ∈ Finset.range N, betaT 0 0 (L.map (movePair N i))) := by
  simp only [betaT_zero_coords,qscale,Prod.fst_sum,Prod.snd_sum]
  apply Prod.ext <;> dsimp
  · rw [betaL_subdivision N hN]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [← qpolyProduct_comp_subAffine]
  · rw [betaL_subdivision N hN]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [← qpolyProduct_comp_subAffine]

lemma betaBound_append (L M:List (Quad × Quad)) :
    betaBound (L++M)=betaBound L * betaBound M := by
  induction L with
  | nil => simp [betaBound]
  | cons uv L ih =>
    obtain ⟨u,v⟩ := uv
    simp [betaBound,ih,mul_assoc]

lemma betaBound_replicate (n:ℕ) (uv:Quad × Quad) :
    betaBound (List.replicate n uv)=(max (qnorm uv.1) (qnorm uv.2))^n := by
  induction n with
  | zero => simp [betaBound]
  | succ n ih => obtain ⟨u,v⟩ := uv; rw [List.replicate_succ,betaBound,ih,pow_succ']

lemma movePair_xPair (N i:ℕ) :
    movePair N i xPair = (((i:ℚ)/N,0),(((i+1:ℕ):ℚ)/N,0)) := by
  simp [movePair,qmix,qadd,qscale,xPair]

lemma movePair_oneSubXPair (N i:ℕ) :
    movePair N i oneSubXPair = ((1-(i:ℚ)/N,0),(1-(((i+1:ℕ):ℚ)/N),0)) := by
  simp [movePair,qmix,qadd,qscale,oneSubXPair]

lemma qmix_lambda (s:ℚ) : qnorm (qmix s ((1,0),qLambda)) = hfun s := by
  unfold qmix hfun
  have heq : qscale (1-s) ((1:ℚ),0) = (1-s,0) := by simp [qscale]
  rw [heq,lambda_shift_norm]

lemma qnorm_real (s:ℚ) : qnorm (s,0)=s^2 := by simp [qnorm]

lemma grid_prefix_bound (A r N i:ℕ) (hN:0<N) (hi:i<N) :
    betaBound ((List.replicate A xPair ++
      (List.replicate r oneSubXPair ++ List.replicate r ((1,0),qLambda))).map (movePair N i)) =
      (((i+1:ℕ):ℚ)/N)^(2*A)*(1-(i:ℚ)/N)^(2*r)*
        (max (hfun ((i:ℚ)/N)) (hfun (((i+1:ℕ):ℚ)/N)))^r := by
  simp only [List.map_append,List.map_replicate,betaBound_append,betaBound_replicate,
    movePair_xPair,movePair_oneSubXPair]
  have hd : (0:ℚ)<(N:ℚ) := by exact_mod_cast hN
  have hs0 : 0≤((i:ℚ)/N) := by positivity
  have hst : ((i:ℚ)/N) ≤ (((i+1:ℕ):ℚ)/N) := by
    apply div_le_div_of_nonneg_right _ hd.le
    exact_mod_cast (Nat.le_succ i)
  have ht1 : (((i+1:ℕ):ℚ)/N)≤1 := by
    apply (div_le_iff₀ hd).mpr
    simpa using (show (((i+1:ℕ):ℚ))≤(N:ℚ) by exact_mod_cast Nat.succ_le_of_lt hi)
  have ht0 := hs0.trans hst
  have h1s : 0≤1-(i:ℚ)/N := by linarith
  have h1t : 0≤1-(((i+1:ℕ):ℚ)/N) := by linarith
  have hsq : ((i:ℚ)/N)^2 ≤ (((i+1:ℕ):ℚ)/N)^2 := by nlinarith
  have hsq' : (1-(((i+1:ℕ):ℚ)/N))^2≤(1-(i:ℚ)/N)^2 := by nlinarith
  simp only [qnorm_real]
  rw [max_eq_right hsq,max_eq_left hsq']
  simp only [movePair,qmix_lambda]
  rw [pow_mul,pow_mul]
  ring

/-- Full rational subdivision norm estimate for Q evaluated at λ.
No integration or numerical floating point is used. -/
theorem Qpoly_lambda_grid_bound (A r N:ℕ) (hN:0<N) (M:ℚ) (hM:0≤M)
    (hgrid:∀ i<N,
      (((i+1:ℕ):ℚ)/N)^(2*A)*(1-(i:ℚ)/N)^(2*r)*
        (max (hfun ((i:ℚ)/N)) (hfun (((i+1:ℕ):ℚ)/N)))^r ≤ M) :
    eisNorm ((Qpoly A r).eval₂ (Int.castRingHom Eis) (toEis qLambda)) ≤
      betaNormalizer A r r ^ 2 * M := by
  rw [← qEvalSum_eval₂,eisNorm_toEis,qEvalSum_beta,smul_eq_qscale,qnorm_scale,
      betaU_as_betaT_prefix,betaT_grid_average N hN]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg (betaNormalizer A r r))
  have H := qnorm_average_bound (Finset.range N)
    (fun i => betaT 0 0 ((List.replicate A xPair ++ (List.replicate r oneSubXPair ++
      List.replicate r ((1,0),qLambda))).map (movePair N i))) M hM
    (by
      intro i hi
      apply le_trans (concrete_beta_product_max _ _ _)
      rw [grid_prefix_bound A r N i hN (Finset.mem_range.mp hi)]
      exact hgrid i (Finset.mem_range.mp hi)) (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hN))
  simpa using H

end
end PadeAux


end SourceModule25

/-! Source module PadeQResidual -/
section SourceModule26
namespace PadeAux
noncomputable section

/-- Exact 1000-cell certificate propagated to all Padé indices used in the seven-adic tail. -/
theorem Qpoly_lambda_residual_bound (J delta:ℕ) (hJ:1≤J) (hd:delta≤1) :
    eisNorm ((Qpoly (13*J+delta-1) (27*J-delta)).eval₂ (Int.castRingHom Eis) (toEis qLambda)) ≤
      betaNormalizer (13*J+delta-1) (27*J-delta) (27*J-delta) ^ 2 *
        ((55/10^16:ℚ)^2)^(J-1) := by
  apply Qpoly_lambda_grid_bound _ _ 1000 (by decide) _ (by positivity)
  intro i hi
  let U : ℚ := 1-(i:ℚ)/1000
  let V : ℚ := ((i+1:ℕ):ℚ)/1000
  let H : ℚ := max (hfun ((i:ℚ)/1000)) (hfun (((i+1:ℕ):ℚ)/1000))
  have hs0 : 0≤((i:ℚ)/1000) := by positivity
  have hs1 : ((i:ℚ)/1000)≤1 := by
    have hi' : (i:ℚ)≤1000 := by exact_mod_cast Nat.le_of_lt hi
    linarith
  have hV0:0≤V := by dsimp [V]; positivity
  have hV1:V≤1 := by
    dsimp [V]
    have hi' : (((i+1:ℕ):ℚ))≤1000 := by exact_mod_cast Nat.succ_le_of_lt hi
    linarith
  have hU0:0≤U := by dsimp [U]; linarith
  have hU1:U≤1 := by dsimp [U]; linarith
  have hH0:0≤H := by
    exact le_trans (lambda_shift_norm_nonneg _) (le_max_left _ _)
  have hH1:H≤1 := by
    dsimp [H]
    apply max_le
    · rw [hfun,← lambda_shift_norm]
      exact lambda_shift_norm_le _ hs0 hs1
    · rw [hfun,← lambda_shift_norm]
      exact lambda_shift_norm_le _ hV0 hV1
  change V^(2*(13*J+delta-1))*U^(2*(27*J-delta))*H^(27*J-delta)≤ _
  rw [show 2*(13*J+delta-1)=26*J+2*delta-2 by omega,
      show 2*(27*J-delta)=54*J-2*delta by omega,mul_comm (V^_) (U^_)]
  apply le_trans (residual_power_bound J delta hJ hd U V H hU0 hU1 hV0 hV1 hH0 hH1)
  have h := (rational_grid ⟨i,hi⟩).le
  change U^54*V^26*H^27 ≤ _ at h
  exact pow_le_pow_left₀ (by positivity) h _

end
end PadeAux


end SourceModule26

/-! Source module PadeFullH2 -/
section SourceModule27

open scoped QuadraticAlgebra
namespace PadeAux

lemma norm_eq_eisNorm (x : HEis) : x.norm = eisNorm x := by
  simp [QuadraticAlgebra.norm_def,eisNorm,qnorm,pow_two]; ring

lemma lambda_same : hLambda = toEis qLambda := by
  ext <;> norm_num [hLambda,toEis,qLambda]

lemma normalizer_eq_Q (J r : ℕ) (hJ : 1≤J) (hr : r≤27*J) :
    betaNormalizer (40*J-r-1) r r = padePref J r := by
  unfold betaNormalizer padePref
  rw [show 40*J-r-1+r+r+1=40*J+r by omega]
  ring

lemma normalizer_eq_E (J r : ℕ) (hJ : 1≤J) (hr : r≤27*J) :
    betaNormalizer r r (40*J-r-1) = padePref J r := by
  unfold betaNormalizer padePref
  rw [show r+r+(40*J-r-1)+1=40*J+r by omega]
  ring

theorem norm_bounds : HNormBounds := by
  intro J r hJ hr hr'
  let A := 40*J-r-1
  let delta := 27*J-r
  have hdelta : delta≤1 := by dsimp [delta]; omega
  have ha : 13*J+delta-1=A := by dsimp [A,delta]; omega
  have hrD : 27*J-delta=r := by dsimp [delta]; omega
  have hQ := Qpoly_lambda_residual_bound J delta (by omega) hdelta
  rw [ha,hrD,show A=40*J-r-1 from rfl,normalizer_eq_Q J r (by omega) hr] at hQ
  have hE := Epoly_lambda_norm_bound A r
  rw [show A=40*J-r-1 from rfl,normalizer_eq_E J r (by omega) hr] at hE
  have pref := prefactor_bound J r (by omega) hr hr'
  have pref0 : 0≤padePref J r := by unfold padePref; positivity
  have hA := cA_pos
  have hM := cM_pos
  have prefSq : (padePref J r)^2 ≤ (13*(J:ℚ)*cA^J)^2 := by
    exact pow_le_pow_left₀ pref0 pref 2
  have hMeq : cM^(J-1) = cM^J/cM := by
    apply (eq_div_iff hM.ne').2
    rw [←pow_succ,show J-1+1=J by omega]
  constructor
  · rw [hQ_norm,norm_eq_eisNorm,lambda_same]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ (padePref J r)^2*(cM^2)^(J-1) := hQ
      _ ≤ (13*(J:ℚ)*cA^J)^2*(cM^2)^(J-1) := by gcongr
      _ = (13*(J:ℚ)*(cA*cM)^J/cM)^2 := by
        rw [←pow_mul cM 2 (J-1),Nat.mul_comm 2 (J-1),pow_mul,hMeq,mul_pow]
        ring
  · rw [hE_norm,norm_eq_eisNorm,lambda_same]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ (padePref J r)^2*(1/4:ℚ)^(2*r) := hE
      _ ≤ (13*(J:ℚ)*cA^J)^2*(1/4:ℚ)^(2*r) := by gcongr
      _ = (13*(J:ℚ)*cA^J/4^r)^2 := by
        rw [Nat.mul_comm 2 r,pow_mul,div_pow,one_pow]
        ring

/-- Entire H2 statement, with no additional assumptions, no external approximation lemmas. -/
theorem complete_H2 : Hensel.OfficialH2 :=
  official_of_norm_bounds norm_bounds

end PadeAux

end SourceModule27

theorem a267488_H2_verified : ∀ b : ℕ, 2048 ≤ Nat.log 3 (b+1) →
    (¬ (7 : ℤ) ^ (Nat.log 3 (b+1) + 1) ∣ (b : ℤ)^2 + b + 1) ∧
    (¬ (7 : ℤ) ^ (Nat.log 3 (b+1) + 1) ∣ (b : ℤ)^2 - b + 1) :=
  PadeAux.complete_H2


/-- Seven-adic two-sign exclusion for the official H2 leaf. -/
theorem OMA.solution : OMA.R_oeis_a267488_R1_H1_R2.H2 := PadeAux.complete_H2
