import OMAReductions.R_oeis_a317190_R1_H2_R1_H1_R1
import Mathlib

-- Proof of oeis-a317190.R1.H2.R1.H1.R1.H1
-- Define the nonnegative pointwise slack g(n) = 2 + 2 * d(n) - 4 * u(n), where
-- u(n) = 1 iff d(n) >= 1. On {0, 1, 2, 3}, g takes values (2, 0, 2, 4), so
-- 2 * |a - b| <= g(a) + g(b) for every pair (a, b) in {0, 1, 2, 3}^2.
-- Summing over n in [1, t - 1] bounds the total adjacent variation by sum_{n=1}^t g(n).

open Finset

private lemma pair_var_bound (a b : ℕ) (ha : a ≤ 3) (hb : b ≤ 3) :
    let g := fun k : ℕ => (2 : ℝ) + 2 * (k : ℝ) - 4 * (if 0 < k then (1 : ℝ) else 0)
    2 * |(b : ℝ) - (a : ℝ)| ≤ g a + g b := by
  dsimp only
  interval_cases a <;> interval_cases b <;> norm_num

private lemma sum_var_le_sum_g (t : ℕ) (g : ℕ → ℝ) (d : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ g n) (hpair : ∀ n, 2 * |d (n + 1) - d n| ≤ g n + g (n + 1)) :
    ∑ n ∈ Ico 1 t, |d (n + 1) - d n| ≤ ∑ n ∈ Icc 1 t, g n := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases ht : t = 0
    · subst ht
      simp only [show Ico 1 1 = ∅ from rfl, sum_empty, show Icc 1 1 = {1} from rfl, sum_singleton]
      exact hg 1
    · have ht1 : 1 ≤ t := by omega
      have h2 : 2 * ∑ n ∈ Ico 1 (t + 1), |d (n + 1) - d n| ≤
          (∑ n ∈ Ico 1 (t + 1), g n) + (∑ n ∈ Ico 1 (t + 1), g (n + 1)) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_le_sum fun n _ => hpair n
      have hsub1 : ∑ n ∈ Ico 1 (t + 1), g n ≤ ∑ n ∈ Icc 1 (t + 1), g n := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => hg n)
        intro x hx; simp only [mem_Ico, mem_Icc] at hx ⊢; omega
      have hsub2 : ∑ n ∈ Ico 1 (t + 1), g (n + 1) ≤ ∑ n ∈ Icc 1 (t + 1), g n := by
        have heq : ∑ n ∈ Ico 1 (t + 1), g (n + 1) = ∑ m ∈ Icc 2 (t + 1), g m := by
          refine sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
          · intro n hn; simp only [mem_Ico, mem_Icc] at hn ⊢; omega
          · intro a _ b _ h; omega
          · intro m hm
            simp only [mem_Icc] at hm
            exact ⟨m - 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro n _; rfl
        rw [heq]
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => hg n)
        intro x hx; simp only [mem_Icc] at hx ⊢; omega
      linarith

theorem OMA.solution : OMA.R_oeis_a317190_R1_H2_R1_H1_R1.H1 := by
  intro A B C _ _ _ t
  let dn : ℕ → ℕ := fun n =>
    (if A n then 1 else 0) + (if B n then 1 else 0) + (if C n then 1 else 0)
  let d : ℕ → ℝ := fun n =>
    (if A n then (1 : ℝ) else 0) + (if B n then 1 else 0) + (if C n then 1 else 0)
  let u : ℕ → ℝ := fun n => if A n ∨ B n ∨ C n then (1 : ℝ) else 0
  let g : ℕ → ℝ := fun n => 2 + 2 * d n - 4 * u n
  have hd_eq : ∀ n, d n = (dn n : ℝ) := by
    intro n; dsimp only [d, dn]; split_ifs <;> norm_num
  have hdn_le : ∀ n, dn n ≤ 3 := by
    intro n; dsimp only [dn]; split_ifs <;> omega
  have hu_eq : ∀ n, u n = if 0 < dn n then (1 : ℝ) else 0 := by
    intro n; dsimp only [u, dn]
    by_cases hA : A n <;> by_cases hB : B n <;> by_cases hC : C n <;> simp [hA, hB, hC]
  have hg_nn : ∀ n, 0 ≤ g n := by
    intro n
    have hle := hdn_le n
    dsimp only [g]
    rw [hd_eq n, hu_eq n]
    generalize dn n = k at hle
    interval_cases k <;> norm_num
  have hpair : ∀ n, 2 * |d (n + 1) - d n| ≤ g n + g (n + 1) := by
    intro n
    dsimp only [g]
    rw [hd_eq n, hd_eq (n + 1), hu_eq n, hu_eq (n + 1)]
    exact pair_var_bound (dn n) (dn (n + 1)) (hdn_le n) (hdn_le (n + 1))
  have hmain := sum_var_le_sum_g t g d hg_nn hpair
  have hsum_g : ∑ n ∈ Icc 1 t, g n =
      2 * (t + (((Icc 1 t).filter A).card : ℝ) +
        (((Icc 1 t).filter B).card : ℝ) + (((Icc 1 t).filter C).card : ℝ)) -
      4 * (((Icc 1 t).filter fun n => A n ∨ B n ∨ C n).card : ℝ) := by
    have hcard_eq : ∀ (P : ℕ → Prop) [DecidablePred P],
        ∑ n ∈ Icc 1 t, (if P n then (1 : ℝ) else 0) = (((Icc 1 t).filter P).card : ℝ) := by
      intro P _
      simp [Finset.sum_boole]
    have hIcc_card : (Icc 1 t).card = t := by simp
    dsimp only [g, d, u]
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, hIcc_card,
      nsmul_eq_mul, hcard_eq]
    ring
  change 4 * (((Icc 1 t).filter fun n => A n ∨ B n ∨ C n).card : ℝ) +
      (∑ n ∈ Ico 1 t, |d (n + 1) - d n|) ≤
      2 * (t + (((Icc 1 t).filter A).card : ℝ) +
        (((Icc 1 t).filter B).card : ℝ) + (((Icc 1 t).filter C).card : ℝ))
  linarith
