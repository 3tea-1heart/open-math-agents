import OMAStatements.S_oeis_a175406
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open OMA.S_oeis_a175406 Real Finset

-- Use the first counterexample from the existing disproof.
def N : ℕ := 1121626023352383
def K : ℕ := 777451915729368

-- At x = 1/3 the logarithm of (1+x)/(1-x) is log 2.
-- At x = 1/(2N+1) it is log (1+1/N). Two terms already suffice there.
set_option maxHeartbeats 1600000 in
lemma bounds :
    (K:ℝ) ≤ (N+1/2:ℝ)*log 2 ∧ log 2 < K*log (1+1/(N:ℝ)) := by
  have lo := sum_range_le_log_div (x:=1/3) (by norm_num) (by norm_num) 33
  have hi := log_div_le_sum_range_add (x:=1/3) (by norm_num) (by norm_num) 33
  have step := sum_range_le_log_div (x:=1/(2*(N:ℝ)+1)) (by positivity) (by norm_num [N]) 2
  norm_num [sum_range_succ,N,K] at lo hi step ⊢
  constructor
  · linarith only [lo]
  · linarith only [hi,step]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a175406.main) := by
  intro h
  have lower : K ≤ a N := by
    rw [h N (by decide)]
    exact Nat.le_floor bounds.1
  have upper : a N ≤ K-1 := by
    refine csSup_le ⟨0,by norm_num⟩ ?_
    intro j hj
    by_contra! e
    have hk : K ≤ j := by omega
    have hbase : (1:ℝ) ≤ 1+1/(N:ℝ) := by norm_num [N]
    have hp := (pow_le_pow_right₀ hbase hk).trans (show (1+1/(N:ℝ))^j ≤ 2 from hj)
    have hl := log_le_log (by positivity) hp
    rw [log_pow] at hl
    exact bounds.2.not_ge hl
  have : 0<K := by decide
  omega
