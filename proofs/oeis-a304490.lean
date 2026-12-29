import OMAStatements.S_oeis_a304490
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- Credit: @yongukpark
-- The six residue classes become affine after the exceptional prefix.
open PowerSeries

def f (n : ℕ) : ℕ :=
  if n < 8 then [0, 1, 1, 1, 5, 6, 4, 5][n]! else
  if n % 6 = 0 then 5 else if n % 6 = 1 then 6 else
  if n % 6 = 2 then n-2 else if n % 6 = 3 then n-3 else n-1

lemma f_pos (n : ℕ) (hn : 0 < n) : 0 < f n := by
  by_cases h : n < 8
  · interval_cases n <;> decide +kernel
  · simp only [f, if_neg h]
    split_ifs <;> omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma f_rec (n : ℕ) (hn : 6 < n) :
    f n = f (n-f (n-2)) + f (n-f (n-4)) := by
  by_cases h : n < 18
  · interval_cases n <;> decide +kernel
  · have hm : n % 6 < 6 := Nat.mod_lt _ (by decide)
    interval_cases r : n % 6 <;>
      simp (disch := omega) only [f, if_pos, if_neg] <;>
      simp (disch := omega) only [Nat.sub_sub, Nat.sub_sub_self] <;>
      norm_num <;> omega

set_option maxHeartbeats 1600000 in
lemma linear_rec (n : ℕ) (hn : 17 < n) :
    (f n : ℤ) = 2*f (n-1) - 3*f (n-2) + 4*f (n-3) - 5*f (n-4) + 6*f (n-5)
      - 5*f (n-6) + 4*f (n-7) - 3*f (n-8) + 2*f (n-9) - f (n-10) := by
  obtain ⟨k,r,h,rfl⟩ : ∃ k r : ℕ, r < 6 ∧ n = 6*k+(18+r) :=
    ⟨(n-18)/6,(n-18)%6,by omega,by omega⟩
  have e (m : ℕ) (hm : 8 ≤ m) : f (6*k+m) =
      if m%6=0 then 5 else if m%6=1 then 6 else
      if m%6=2 then 6*k+m-2 else if m%6=3 then 6*k+m-3 else 6*k+m-1 := by
    simp [f,show ¬6*k+m<8 by omega,Nat.mul_add_mod]
  interval_cases r <;> simp (disch:=decide) only [Nat.add_sub_assoc,e] <;> norm_num <;> omega

set_option maxHeartbeats 3200000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a304490.main := by
  intro a a0 a1 a2 a3 a4 a5 a6 rec
  have hf : a=f := by
    funext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ 6
      · interval_cases n <;> simp [a0,a1,a2,a3,a4,a5,a6] <;> decide +kernel
      rw [rec n (by omega),ih (n-2) (by omega),ih (n-4) (by omega)]
      have := f_pos (n-2) (by omega)
      have := f_pos (n-4) (by omega)
      rw [ih _ (by omega),ih _ (by omega),← f_rec n (by omega)]
  subst a
  refine ⟨linear_rec,?_⟩
  let A := mk (fun n => (f n:ℤ))
  suffices A - C 2*(A*X^1) + C 3*(A*X^2) - C 4*(A*X^3) + C 5*(A*X^4)
      - C 6*(A*X^5) + C 5*(A*X^6) - C 4*(A*X^7) + C 3*(A*X^8)
      - C 2*(A*X^9) + A*X^10 =
      X^1-X^2+C 2*X^3+C 2*X^4+C 2*X^6-X^7+C 4*X^8-C 3*X^9+X^10
        -X^11-C 2*X^12+C 2*X^13-X^14+X^15+X^16-X^17 by
    change _ * A = _
    norm_num [map_ofNat] at this
    linear_combination this
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', A, coeff_mk, coeff_C, coeff_X_pow]
  by_cases h : 17 < n
  · simp (disch := omega) only [if_pos, if_neg]
    have hr := linear_rec n h
    linarith
  · interval_cases n <;> decide +kernel

