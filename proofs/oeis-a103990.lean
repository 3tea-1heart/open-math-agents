import OMAStatements.S_oeis_a103990
import Mathlib

namespace OMA
open S_oeis_a103990

lemma reg_zero_succ (j : ℕ) : regular 0 (j + 1) = (j : ℚ) + 1 := by
  induction j with
  | zero => norm_num [regular]
  | succ j ih =>
    rw [regular, if_neg (by omega : ¬ (0 = 0 ∧ j + 1 = 0)), ih]
    simp [boundary, Nat.cast_succ]
    field_simp

lemma reg_one (j : ℕ) : regular 1 j = -2 / ((j : ℚ) + 1) := by
  induction j with
  | zero => norm_num [regular, boundary]
  | succ j ih =>
    simp only [regular, one_ne_zero, false_and, if_false, ih, Nat.cast_succ]
    have hb : boundary 1 (j + 1) = 0 := by cases j <;> rfl
    rw [hb]
    field_simp
    ring

lemma reg_large (i j : ℕ) : regular (i + 2) j = 0 := by
  have hb (k : ℕ) : boundary (i + 2) k = 0 := by cases k <;> rfl
  induction j with
  | zero => simp [regular, hb]
  | succ j ih =>
    rw [regular, if_neg (by omega : ¬ (i + 2 = 0 ∧ j = 0))]
    simp [ih, hb]

lemma low_zero_succ (j : ℕ) : lower 0 (j + 1) = -((j : ℚ) + 1)^2 + ((j : ℚ) + 1) - 2 := by
  simp [lower, reg_zero_succ, reg_one, Nat.cast_succ]
  field_simp
  ring

lemma low_one (j : ℕ) : lower 1 j = 2 * (j : ℚ) + 4 + 8 / ((j : ℚ) + 2) - 4 / ((j : ℚ) + 1) := by
  simp [lower, reg_zero_succ, reg_one, reg_large]
  field_simp
  ring

lemma low_two (j : ℕ) : lower 2 j = 8 / ((j : ℚ) + 4) - 16 / ((j : ℚ) + 3) := by
  simp [lower, reg_one, reg_large, show (2 : ℕ) - 1 = 1 by decide]
  field_simp
  ring

lemma low_large (i j : ℕ) : lower (i + 3) j = 0 := by
  simp [lower, show i + 3 - 1 = i + 2 by omega, reg_large,
    show i + 3 = (i + 1) + 2 by omega, show i + 1 + 2 + 1 = (i + 2) + 2 by omega]

lemma pol_zero (j : ℕ) : pole 0 j = -(j : ℚ) * ((j : ℚ)-1) / 3 - 2 * (j : ℚ) / ((j : ℚ)+1) := by
  induction j with
  | zero => norm_num [pole, lower]
  | succ j ih =>
    rw [pole, ih, low_zero_succ]
    push_cast
    norm_num
    field_simp
    ring

lemma pol_one (j : ℕ) : pole 1 j = (3*(j : ℚ)^3+23*(j : ℚ)^2+70*(j : ℚ)+48) / (6*((j : ℚ)+2)*((j : ℚ)+3)) := by
  induction j with
  | zero => norm_num [pole, low_one]
  | succ j ih =>
    rw [pole, ih, low_one]
    push_cast
    norm_num
    field_simp
    ring

lemma pol_two (j : ℕ) : pole 2 j = -(6*(j : ℚ)+40) / (3*((j : ℚ)+4)*((j : ℚ)+5)) := by
  induction j with
  | zero => norm_num [pole, low_two]
  | succ j ih =>
    rw [pole, ih, low_two]
    push_cast
    norm_num
    field_simp
    ring

lemma pol_large (i j : ℕ) : pole (i + 3) j = 0 := by
  induction j with
  | zero => simp [pole, low_large]
  | succ j ih => simp [pole, ih, low_large]

lemma endpoint_three (n : ℕ) (hn : 2 ≤ n) :
    endpoint n = -(pole 0 (2*n) + (n : ℚ) * pole 1 (2*(n-1)) + (n.choose 2 : ℚ) * pole 2 (2*(n-2))) := by
  unfold endpoint
  have hs : (∑ i ∈ Finset.range 3, (n.choose i : ℚ) * pole i (2 * (n - i))) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * pole i (2 * (n - i)) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hi
    have hk : i = (i - 3) + 3 := by
      simp only [Finset.mem_range] at hi
      omega
    rw [hk, pol_large, mul_zero]
  rw [← hs]
  norm_num [Finset.sum_range_succ]

lemma choose_cast (m : ℕ) : ((m + 1).choose 2 : ℚ) = ((m : ℚ) + 1) * (m : ℚ) / 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show m.succ + 1 = (m + 1).succ by rfl, Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    rw [ih]
    ring

end OMA

open OMA.S_oeis_a103990

theorem OMA.solution : type_of% @OMA.S_oeis_a103990.main := by
  intro n hn
  rcases n with _ | _ | m
  · omega
  · norm_num [endpoint, pole, lower, regular, boundary, Finset.sum_range_succ]
  · have hchoose : ((m + 2).choose 2 : ℚ) = ((m : ℚ) + 2) * ((m : ℚ) + 1) / 2 := by
      rw [show m + 2 = (m + 1) + 1 by rfl, OMA.choose_cast]
      push_cast
      ring
    rw [OMA.endpoint_three _ (by omega), OMA.pol_zero, OMA.pol_one, OMA.pol_two, hchoose,
      show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
    push_cast
    field_simp
    ring
