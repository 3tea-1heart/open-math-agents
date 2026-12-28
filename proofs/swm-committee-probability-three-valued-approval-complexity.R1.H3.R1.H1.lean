import OMAReductions.R_swm_committee_probability_three_valued_approval_complexity_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Every summand has the same denominator, because the product over the
committee and the product over its complement partition the full product.
-/
open Finset

private theorem compareRatio (r q d : ℕ) (x : ℤ) (hd : 0 < d) :
    (r:ℚ) / q ≤ (x:ℚ) / d ↔
      if q = 0 then 0 ≤ x else (r:ℤ) * d ≤ (q:ℤ) * x := by
  have pos : (0:ℚ) < d := by exact_mod_cast hd
  split
  · rename_i h
    rw [h, Nat.cast_zero, div_zero, le_div_iff₀ pos, zero_mul]
    exact_mod_cast Iff.rfl
  · rename_i h
    rw [div_le_div_iff₀ (by positivity) pos, mul_comm (x:ℚ)]
    norm_cast

theorem OMA.solution : OMA.R_swm_committee_probability_three_valued_approval_complexity_R1_H3_R1.H1 := by
  intro n m S L b hb
  dsimp only
  constructor
  · intro u d c
    let x : ℤ := (S d u : ℤ) * L c u - (S c u : ℤ) * L d u
    have hd : 0 < (b d:ℚ) * b c := by
      exact mul_pos (by exact_mod_cast hb d) (by exact_mod_cast hb c)
    have eq :
        (S d u : ℚ) / b d * (L c u / (b c:ℚ)) -
          (S c u : ℚ) / b c * (L d u / (b d:ℚ)) = x / ((b d:ℚ) * b c) := by
      unfold x
      push_cast
      rw [div_mul_div_comm, div_mul_div_comm, mul_comm (b c:ℚ), sub_div]
    rw [eq, div_eq_zero_iff, or_iff_left hd.ne', div_pos_iff_of_pos_right hd]
    change ((x:ℚ) = 0 ↔ x = 0) ∧ (0 < (x:ℚ) ↔ 0 < x)
    norm_cast
  · intro r q W
    let den := ∏ c, b c
    have pos : 0 < den := prod_pos (fun i _ => hb i)
    rw [← compareRatio r q den _ pos]
    apply iff_of_eq
    apply congrArg (fun t : ℚ => (r:ℚ) / q ≤ t)
    by_cases h : W = ∅
    · rw [if_pos h, if_pos h, Int.cast_natCast, div_self (by exact_mod_cast pos.ne')]
    · rw [if_neg h, if_neg h, Int.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro t _
      unfold den
      rw [prod_div_distrib, prod_div_distrib, prod_div_distrib, ← sub_div,
        div_mul_div_comm, prod_mul_prod_compl]
      push_cast <;> rfl
