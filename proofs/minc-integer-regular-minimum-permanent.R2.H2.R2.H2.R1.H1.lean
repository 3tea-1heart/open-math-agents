import OMAReductions.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H2_R1.H1 := by
  intro n s t i g hmass hsi hgi m hyp
  have hmdef : m = ∑ b, (t b : ℤ) := rfl
  clear_value m
  have hsm : (∑ a, (s a : ℤ)) = m := by
    rw [hmdef]; exact_mod_cast hmass
  have hsi_le : (s i : ℤ) ≤ m := by
    rw [← hsm]
    exact single_le_sum (f := fun a => (s a : ℤ)) (fun _ _ => by positivity) (mem_univ i)
  have hm2 : (2 : ℤ) ≤ m := by
    have : (2 : ℤ) ≤ s i := by exact_mod_cast hsi
    linarith
  have claim1 : ∀ b, 0 < t b → ∀ a, 0 < s a →
      (m - s i) * g a b ≤ (∑ d, (t d : ℤ) * g d b) - g b b := by
    intro b htb a hsa
    have h1 : (t b : ℤ) + ∑ d ∈ univ.erase b, (t d : ℤ) = m := by
      rw [hmdef]; exact add_sum_erase _ (fun d => (t d : ℤ)) (mem_univ b)
    have h2 : (t b : ℤ) * g b b + ∑ d ∈ univ.erase b, (t d : ℤ) * g d b
        = ∑ d, (t d : ℤ) * g d b :=
      add_sum_erase _ (fun d => (t d : ℤ) * g d b) (mem_univ b)
    have hE1nn : 0 ≤ ∑ d ∈ univ.erase b, (t d : ℤ) := sum_nonneg (fun _ _ => by positivity)
    by_cases hlt : (t b : ℤ) < m
    · have hsum : ∀ d ∈ univ.erase b, (t d : ℤ) * ((m - s i) * g a b) ≤
          (t d : ℤ) * ((m - t b) * g d b + (t b - 1) * g b b) := by
        intro d hd
        have hdb : d ≠ b := ne_of_mem_erase hd
        rcases Nat.eq_zero_or_pos (t d) with h0 | hpos
        · simp [h0]
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hyp a b d hsa htb (by rw [if_neg hdb]; exact hpos)
      have key := sum_le_sum hsum
      have hL : ∑ d ∈ univ.erase b, (t d : ℤ) * ((m - s i) * g a b)
          = (∑ d ∈ univ.erase b, (t d : ℤ)) * ((m - s i) * g a b) := by
        rw [sum_mul]
      have hR : ∑ d ∈ univ.erase b, (t d : ℤ) * ((m - t b) * g d b + (t b - 1) * g b b)
          = (m - t b) * (∑ d ∈ univ.erase b, (t d : ℤ) * g d b) +
            (∑ d ∈ univ.erase b, (t d : ℤ)) * ((t b - 1) * g b b) := by
        rw [mul_sum, sum_mul, ← sum_add_distrib]
        apply sum_congr rfl
        intro d _
        ring
      rw [hL, hR] at key
      have hE1 : ∑ d ∈ univ.erase b, (t d : ℤ) = m - t b := by linarith
      rw [hE1] at key
      by_contra hcon
      push Not at hcon
      have hpos : 0 < m - (t b : ℤ) := by linarith
      have hmul := mul_lt_mul_of_pos_left hcon hpos
      rw [← h2] at hmul
      linarith
    · push Not at hlt
      have hE10 : ∑ d ∈ univ.erase b, (t d : ℤ) = 0 := by linarith
      have hz := (sum_eq_zero_iff_of_nonneg (fun d _ => (by positivity : (0:ℤ) ≤ t d))).1 hE10
      have hE20 : ∑ d ∈ univ.erase b, (t d : ℤ) * g d b = 0 :=
        sum_eq_zero (fun d hd => by rw [hz d hd, zero_mul])
      have htb2 : 2 ≤ t b := by
        have : (2 : ℤ) ≤ t b := by linarith
        exact_mod_cast this
      have hh := hyp a b b hsa htb (by rw [if_pos rfl]; omega)
      rw [← h2, hE20]
      have hmt : m - (t b : ℤ) = 0 := by linarith
      rw [hmt, zero_mul, zero_add] at hh
      linarith
  have claim2 : ∀ b, 0 < t b →
      ∑ a, (s a : ℤ) * g a b ≤ (∑ d, (t d : ℤ) * g d b) - g b b := by
    intro b htb
    have hX0 : 0 ≤ (∑ d, (t d : ℤ) * g d b) - g b b := by
      have := claim1 b htb i (by omega)
      rw [hgi b, mul_zero] at this
      exact this
    have hY : ∑ a, (s a : ℤ) * g a b = ∑ a ∈ univ.erase i, (s a : ℤ) * g a b := by
      rw [← add_sum_erase _ _ (mem_univ i), hgi b, mul_zero, zero_add]
    have hS : (s i : ℤ) + ∑ a ∈ univ.erase i, (s a : ℤ) = m := by
      rw [← hsm]; exact add_sum_erase _ (fun a => (s a : ℤ)) (mem_univ i)
    have hsum : ∀ a ∈ univ.erase i, (s a : ℤ) * ((m - s i) * g a b) ≤
        (s a : ℤ) * ((∑ d, (t d : ℤ) * g d b) - g b b) := by
      intro a _
      rcases Nat.eq_zero_or_pos (s a) with h0 | hpos
      · simp [h0]
      · exact mul_le_mul_of_nonneg_left (claim1 b htb a hpos) (by positivity)
    have key := sum_le_sum hsum
    have hL : ∑ a ∈ univ.erase i, (s a : ℤ) * ((m - s i) * g a b)
        = (m - s i) * ∑ a ∈ univ.erase i, (s a : ℤ) * g a b := by
      rw [mul_sum]; apply sum_congr rfl; intro a _; ring
    have hR : ∑ a ∈ univ.erase i, (s a : ℤ) * ((∑ d, (t d : ℤ) * g d b) - g b b)
        = (∑ a ∈ univ.erase i, (s a : ℤ)) * ((∑ d, (t d : ℤ) * g d b) - g b b) := by
      rw [sum_mul]
    rw [hL, hR] at key
    have hE : ∑ a ∈ univ.erase i, (s a : ℤ) = m - s i := by linarith
    rw [hE] at key
    rw [hY]
    rcases lt_or_eq_of_le hsi_le with hlt | heq
    · have hpos : 0 < m - (s i : ℤ) := by linarith
      exact le_of_mul_le_mul_left key hpos
    · have hE0 : ∑ a ∈ univ.erase i, (s a : ℤ) = 0 := by linarith
      have hz := (sum_eq_zero_iff_of_nonneg (fun a _ => (by positivity : (0:ℤ) ≤ s a))).1 hE0
      rw [sum_eq_zero (fun a ha => by rw [hz a ha, zero_mul])]
      exact hX0
  apply sum_nonneg
  intro b _
  rcases Nat.eq_zero_or_pos (t b) with h0 | hpos
  · simp [h0]
  · apply mul_nonneg (by positivity)
    have := claim2 b hpos
    linarith
