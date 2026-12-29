import OMAStatements.S_oeis_a007808
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Plouffe

open OMA.S_oeis_a007808

/-! ### Exact closed-form formula `a(n) / n! = n * (∑_{k=0}^n 1/k! - 2) + 1/n!` for `n ≥ 1` -/

noncomputable def partialExp (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (k.factorial : ℝ)

lemma partialExp_succ (n : ℕ) :
    partialExp (n + 1) = partialExp n + 1 / ((n + 1).factorial : ℝ) := by
  unfold partialExp
  rw [Finset.sum_range_succ]

lemma a007808_closed_form :
    ∀ n : ℕ, 1 ≤ n →
      (a007808 n : ℝ) = (n.factorial : ℝ) * (n : ℝ) * (partialExp n - 2) + 1 := by
  have hboth : ∀ n : ℕ, 1 ≤ n →
      (a007808 n : ℝ) = (n.factorial : ℝ) * (n : ℝ) * (partialExp n - 2) + 1 ∧
      (∑ j ∈ Finset.range n, (a007808 (j + 1) : ℝ)) =
        ((n + 1).factorial : ℝ) * (partialExp n - 2) + 1 := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => norm_num [a007808, partialExp, Finset.sum_range_succ]
      | succ m =>
        obtain ⟨iha, ihs⟩ := ih (by omega)
        have ha_new : (a007808 (m + 2) : ℝ) =
            ((m + 2).factorial : ℝ) * ((m + 2 : ℕ) : ℝ) * (partialExp (m + 2) - 2) + 1 := by
          rw [a007808, Fin.sum_univ_eq_sum_range (fun j => a007808 (j + 1))]
          push_cast
          rw [iha, ihs, partialExp_succ (m + 1), Nat.factorial_succ (m + 1)]
          push_cast
          field_simp
          ring
        refine ⟨ha_new, ?_⟩
        rw [Finset.sum_range_succ, ha_new, ihs, partialExp_succ (m + 1), Nat.factorial_succ (m + 2),
          Nat.factorial_succ (m + 1)]
        push_cast
        field_simp
        ring
  exact fun n hn => (hboth n hn).1

/-! ### Part 1: `round(n! * n * (e - 2)) = a(n)` for `n ≥ 1`, from the standard two-sided bounds
`1/(n+1)! ≤ e - partialExp n ≤ (n+2)/((n+1)! (n+1))`. -/

lemma round_formula (n : ℕ) (hn : 1 ≤ n) :
    round ((n.factorial : ℝ) * (n : ℝ) * (Real.exp 1 - 2)) = (a007808 n : ℤ) := by
  have h1 := Real.sum_le_exp_of_nonneg zero_le_one (n + 2)
  have h2 := Real.exp_bound' zero_le_one le_rfl n.succ_pos
  simp only [one_pow, Finset.sum_range_succ _ (n + 1), Nat.factorial_succ] at h1 h2
  rw [round_eq, Int.floor_eq_iff]
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast [a007808_closed_form n hn, partialExp] at *
  field_simp at h1 h2
  constructor <;> nlinarith [Real.exp_pos 1, Nat.factorial_pos n]


open Finset

lemma shift (n : ℕ) :
    ∑ k ∈ range (n+1), (k : ℝ) / k.factorial = partialExp n - 1 / n.factorial := by
  rw [sum_range_succ',partialExp,sum_range_succ]
  simp only [Nat.cast_zero,zero_div,add_zero,add_sub_cancel_right]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.factorial_succ,Nat.cast_mul]
  field_simp

end Plouffe

open Plouffe OMA.S_oeis_a007808 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a007808.main := by
  refine ⟨round_formula,?_⟩
  intro x hx
  have h : ‖x‖ < 1 := by simpa using hx
  have ne : 1-x ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hx).2.ne'
  have e : HasSum (fun k : ℕ => x^k / (k.factorial:ℝ)) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸:=ℝ) x
  have q : HasSum (fun k : ℕ => ((k:ℝ)+1)*x^k) (1/(1-x)^2) := by
    simpa using hasSum_choose_mul_geometric_of_norm_lt_one 1 h
  have t := hasSum_sum_range_mul_of_summable_norm e.summable.norm q.summable.norm
  rw [e.tsum_eq,q.tsum_eq] at t
  -- The numerator simplifies to exp(x)-2x, so only one Cauchy product is needed.
  rw [show 1 + (-(x^2+1)*Real.exp (-x)+1)*Real.exp x/(-1+x)^2 =
      Real.exp x*(1/(1-x)^2)-2*(x/(1-x)^2) by
    rw [Real.exp_neg,show (-1+x)^2=(1-x)^2 by ring]
    field_simp;ring]
  refine (t.sub ((hasSum_coe_mul_geometric_of_norm_lt_one h).mul_left 2)).congr_fun fun n => ?_
  have a : (a007808 n:ℝ) = n.factorial*(n:ℝ)*(partialExp n-2)+1 := by
    cases n with
    | zero => simp [a007808]
    | succ n => exact a007808_closed_form _ (by omega)
  have c : (∑ k ∈ range (n+1), x^k/(k.factorial:ℝ)*((((n-k:ℕ):ℝ)+1)*x^(n-k))) =
      ((n+1:ℝ)*partialExp n-(partialExp n-1/n.factorial))*x^n := by
    rw [← shift,partialExp,mul_sum,← sum_sub_distrib,sum_mul]
    apply sum_congr rfl
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [Nat.cast_sub hk',show x^n=x^k*x^(n-k) by rw [← pow_add,Nat.add_sub_of_le hk']]
    ring
  rw [c,a]
  field_simp
  ring
