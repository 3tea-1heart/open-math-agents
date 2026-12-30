import OMAStatements.S_oeis_a303930
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

open Finset Matrix PowerSeries

-- The three symmetry counts satisfy recurrences of orders 2, 2 and 4.

open OMA.S_oeis_a303930

def entries : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1,0,0,1; 0,1,1,1; 0,1,1,1; 1,1,1,2]

lemma entries_eq : entries = transfer := by decide +kernel

lemma vector_step (n : ℕ) : v (n+1) = transfer *ᵥ v n := rfl

lemma vector_rec (k : ℕ) :
    v (k+3) = (5 : ℤ) • v (k+2) - (5 : ℤ) • v (k+1) := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, vector_step, ← entries_eq]
    decide +kernel
  | succ k ih =>
    have h := congrArg (fun z : Fin 4 → ℤ => transfer *ᵥ z) ih
    simpa only [Matrix.mulVec_sub, Matrix.mulVec_smul, ← vector_step] using h

lemma u (k : ℕ) :
    unrestricted (k+3) = 5 * unrestricted (k+2) - 5 * unrestricted (k+1) := by
  simpa [unrestricted,zsmul_eq_mul] using congrFun (vector_rec k) 0

lemma h (k : ℕ) :
    horizontal (k+2) = 3 * horizontal (k+1) - horizontal k := by
  simp only [horizontal, symmetricState]
  omega

lemma r (k : ℕ) :
    reflected (k+5) = 5 * reflected (k+3) - 5 * reflected (k+1) := by
  by_cases h : k = 0
  · subst k
    simp only [Nat.zero_add, reflected, vector_step, ← entries_eq]
    decide +kernel
  · let j := (k+5)/2 - 3
    have hv := vector_rec j
    have ha : j + 3 = (k+5)/2 := by omega
    have hb : j + 2 = (k+3)/2 := by omega
    have hc : j + 1 = (k+1)/2 := by omega
    rw [ha,hb,hc] at hv
    simp only [reflected,hv,Pi.sub_apply,Pi.smul_apply,
      show (k+5)%2=(k+1)%2 by omega,show (k+3)%2=(k+1)%2 by omega]
    simp only [zsmul_eq_mul,Int.cast_id]
    split <;> omega


-- Multiply each recurrence by the other two factors.
lemma recurrence (k : ℕ) :
    a (k+9) = 8*a (k+8)-16*a (k+7)-20*a (k+6)+95*a (k+5)-60*a (k+4)-
      80*a (k+3)+100*a (k+2)-25*a (k+1) := by
  have h : numerator (k+9)-8*numerator (k+8)+16*numerator (k+7)+20*numerator (k+6)-
      95*numerator (k+5)+60*numerator (k+4)+80*numerator (k+3)-100*numerator (k+2)+
      25*numerator (k+1) = 0 := by
    unfold numerator
    linear_combination
      u (k+6) - 3*u (k+5) - 4*u (k+4) + 15*u (k+3) - 15*u (k+1) + 5*u k
      + h (k+7) - 5*h (k+6) + 25*h (k+4) - 20*h (k+3) - 25*h (k+2) + 25*h (k+1)
      + r (k+4) - 8*r (k+3) + 21*r (k+2) - 20*r (k+1) + 5*r k
  have e := congrArg (fun x : ℤ => (x:ℚ)) h
  push_cast at e
  unfold a
  linear_combination e/4

set_option maxRecDepth 4000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a303930.main := by
  constructor
  · rintro (_|_|_|_|_|_|_|_|_|k) hn <;> try omega
    exact recurrence k
  ext n
  simp only [sub_mul,add_mul,one_mul,mul_assoc,map_add,map_sub,coeff_C_mul,
    coeff_X_pow_mul',coeff_mk,coeff_X_pow]
  by_cases hn : n<9
  · interval_cases n <;> decide +kernel
  obtain ⟨k,rfl⟩ : ∃ k,n=k+9 := ⟨n-9,by omega⟩
  simp (disch := omega) only [if_pos,if_neg,series,Nat.add_sub_assoc,Nat.reduceSub]
  linarith [recurrence k]
