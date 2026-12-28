import OMAReductions.R_oeis_a284024_R2_H3_R1
import Mathlib

/-!
# A two-step test for a dark site in Rule 782
Credit: @Zihanbubu. Source: https://oeis.org/A284024.
Consider the three exterior neighbours of each of the sites immediately
west, east and south of (8,3). It suffices for the horizontal triples
to have weight one and the southern one to have weight at least two.
No restriction on the northern triple or the old states of the four
adjacent sites is needed. Only odd input times need be considered.
-/

namespace OMA.R_oeis_a284024_R2_H3_R1_H1_R1

open OMA.S_oeis_a284024 (cell)

def H1 : Prop := cell 782 29 8 3 = false

def H2 : Prop :=
  ∀ t : ℕ, 29 ≤ t → t % 2 = 1 →
    (cell 782 t 6 3).toNat + (cell 782 t 7 4).toNat + (cell 782 t 7 2).toNat = 1 ∧
    (cell 782 t 10 3).toNat + (cell 782 t 9 4).toNat + (cell 782 t 9 2).toNat = 1

def H3 : Prop :=
  ∀ t : ℕ, 29 ≤ t → t % 2 = 1 →
    2 ≤ (cell 782 t 9 2).toNat + (cell 782 t 7 2).toNat + (cell 782 t 8 1).toNat

theorem main : H1 → H2 → H3 → OMA.R_oeis_a284024_R2_H3_R1.H1 := by
  intro seed horiz south t ht ho
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h : t = 29
    · subst t
      exact seed
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
    have early : 29 ≤ s := by omega
    have odd : s % 2 = 1 := by omega
    have dark := ih s (by omega) early odd
    obtain ⟨west, east⟩ := horiz s early odd
    have down := south s early odd
    have cap (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
    have low : (cell 782 s 9 2).toNat + (cell 782 s 7 2).toNat +
        (cell 782 s 8 1).toNat ∈ [2, 3] := by
      have := cap (cell 782 s 9 2)
      have := cap (cell 782 s 7 2)
      have := cap (cell 782 s 8 1)
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    have w : cell 782 (s + 1) 7 3 = true := by
      rw [cell]
      norm_num only
      rw [dark]
      simp only [Bool.toNat_false, zero_add, west]
      cases cell 782 s 7 3 <;> rfl
    have e : cell 782 (s + 1) 9 3 = true := by
      rw [cell]
      norm_num only
      rw [dark]
      simp only [Bool.toNat_false, add_zero, east]
      cases cell 782 s 9 3 <;> rfl
    have d : cell 782 (s + 1) 8 2 = false := by
      rw [cell]
      norm_num only
      rw [dark]
      simp only [Bool.toNat_false, add_zero]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at low
      rcases low with a | a <;> rw [a] <;> cases cell 782 s 8 2 <;> rfl
    rw [cell]
    norm_num only
    rw [w, e, d]
    cases cell 782 (s + 1) 8 3 <;> cases cell 782 (s + 1) 8 4 <;> rfl

end OMA.R_oeis_a284024_R2_H3_R1_H1_R1
