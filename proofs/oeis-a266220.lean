import OMAStatements.S_oeis_a266220
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
-- Credit: @oh-meh
open OMA.S_oeis_a266220 PowerSeries

-- The second row is empty. Every subsequent row is uniform and flips.
lemma count (n : ℕ) (h : 1<n) :
    blackCount n = if n%2=0 then 0 else 2*(n:ℤ)+1 := by
  have row : ∀ i,black n i = decide (n%2=1) := by
    change 2 ≤ n at h
    induction n,h using Nat.le_induction with
    | base =>
      intro i
      simp [black]
      omega
    | succ n _ ih =>
      intro i
      rw [black,ih,ih,ih]
      apply Bool.eq_iff_iff.mpr
      simp
      omega
  by_cases e : n%2=0
  · simp [blackCount,row,e]
  simp [blackCount,row,show n%2=1 by omega]

lemma recCount (n : ℕ) (h : 5<n) :
    blackCount n = 2*blackCount (n-2)-blackCount (n-4) := by
  rw [count n (by omega),count _ (by omega),count _ (by omega)]
  split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a266220.main := by
  refine ⟨fun n h => ?_,recCount,?_⟩
  · rw [count n h]
    rcases Nat.even_or_odd n with e|e
    · simp [e.neg_one_pow,Nat.even_iff.mp e]
    simp [e.neg_one_pow,Nat.odd_iff.mp e]
  rw [show mk blackCount * ((1-X)^2*(1+X)^2) =
      mk blackCount - 2*(mk blackCount*X^2) + mk blackCount*X^4 by ring]
  ext n
  simp only [map_add,map_sub,show (3:ℤ⟦X⟧)=2+1 by norm_num,add_mul,two_mul,
    one_mul,coeff_mul_X_pow',coeff_mk,coeff_one,coeff_X,coeff_X_pow]
  by_cases hn : n<6
  · interval_cases n <;> decide +kernel
  have := recCount n (by omega)
  split_ifs <;> omega
