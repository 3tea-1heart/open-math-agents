import OMAReductions.R_oeis_a358616_R2_H2_R1
import Mathlib

open Finset Filter

theorem OMA.solution : OMA.R_oeis_a358616_R2_H2_R1.H1 := by
  intro u hu
  have ht := Metric.tendsto_atTop.mp hu.hasSum.tendsto_sum_nat (1 / 4) (by norm_num)
  obtain ⟨B, hB⟩ := ht
  refine ⟨max B 1, fun n hn => ?_⟩
  have hnB : B ≤ n := (le_max_left B 1).trans hn
  have hn1 : 1 ≤ n := (le_max_right B 1).trans hn
  have h1 := hB n hnB
  have h2 := hB (2 * n) (by omega)
  rw [Real.dist_eq] at h1 h2
  have hdiff : ∑ r ∈ Ico n (2 * n), u r < 1 / 2 := by
    have hsub : ∑ r ∈ range (2 * n), u r = ∑ r ∈ range n, u r + ∑ r ∈ Ico n (2 * n), u r := by
      rw [← sum_union (disjoint_left.mpr fun x hx hy => by
        rw [mem_range] at hx; rw [mem_Ico] at hy; omega)]
      congr 1; ext x; simp only [mem_range, mem_union, mem_Ico]; omega
    linarith [(abs_lt.mp h1).1, (abs_lt.mp h2).2]
  by_contra hall
  push Not at hall
  have hge : (1 / 2 : ℝ) ≤ ∑ r ∈ Ico n (2 * n), u r := by
    have hsum : ∑ r ∈ Ico n (2 * n), (1 / (2 * (n : ℝ))) ≤ ∑ r ∈ Ico n (2 * n), u r :=
      sum_le_sum hall
    have hcard : (Ico n (2 * n)).card = n := by simp; omega
    have hlhs : ∑ _r ∈ Ico n (2 * n), (1 / (2 * (n : ℝ))) = 1 / 2 := by
      rw [sum_const, hcard, nsmul_eq_mul]
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp
    linarith
  linarith
