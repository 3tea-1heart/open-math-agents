import OMAReductions.R_swm_committee_probability_three_valued_approval_complexity_R1_H3_R1

/-!
Clearing the positive denominators `b c` turns the rational comparisons into integer ones.
-/

theorem OMA.solution :
    OMA.R_swm_committee_probability_three_valued_approval_complexity_R1_H3_R1.H1 := by
  intro n m S L b hb
  have hbq : ∀ c, (0 : ℚ) < b c := fun c => by exact_mod_cast hb c
  dsimp only
  constructor
  · intro u d c
    have hd : (0 : ℚ) < b d * b c := mul_pos (hbq d) (hbq c)
    have hz : (S d u : ℚ) / b d * ((L c u : ℚ) / b c) - (S c u : ℚ) / b c * ((L d u : ℚ) / b d) =
        ((((S d u : ℤ) * L c u - (S c u : ℤ) * L d u : ℤ)) : ℚ) / (b d * b c) := by
      push_cast
      field_simp
    rw [hz]
    constructor
    · rw [div_eq_zero_iff]
      rw [or_iff_left hd.ne', Int.cast_eq_zero]
    · rw [div_pos_iff_of_pos_right hd]
      exact_mod_cast Iff.rfl
  · intro r q W
    have hden : 0 < ∏ c, b c := Finset.prod_pos fun c _ => hb c
    have hdenq : (0 : ℚ) < ((∏ c, b c : ℕ) : ℚ) := by exact_mod_cast hden
    have hprod : ∀ (F : Fin m → ℕ → ℕ) (U : Finset (Fin m)) (t : ℕ),
        ∏ c ∈ U, (F c t : ℚ) / b c = (∏ c ∈ U, (F c t : ℚ)) / ∏ c ∈ U, (b c : ℚ) := by
      intro F U t
      exact Finset.prod_div_distrib _ _
    have hsplit : (∏ c ∈ W, (b c : ℚ)) * ∏ c ∈ Wᶜ, (b c : ℚ) = ((∏ c, b c : ℕ) : ℚ) := by
      push_cast
      exact Finset.prod_mul_prod_compl W _
    have key : (if W = ∅ then (1 : ℚ) else
        ∑ t ∈ Finset.range (n + 1),
          ((∏ c ∈ W, (S c t : ℚ) / b c) - ∏ c ∈ W, (S c (t + 1) : ℚ) / b c) *
            ∏ c ∈ Wᶜ, (L c t : ℚ) / b c) =
        (((if W = ∅ then ((∏ c, b c : ℕ) : ℤ) else
        ∑ t ∈ Finset.range (n + 1),
          ((∏ c ∈ W, (S c t : ℤ)) - ∏ c ∈ W, (S c (t + 1) : ℤ)) * ∏ c ∈ Wᶜ, (L c t : ℤ)) : ℤ) : ℚ) /
          ((∏ c, b c : ℕ) : ℚ) := by
      split_ifs with hW
      · rw [Int.cast_natCast, div_self hdenq.ne']
      · rw [Int.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hprod, hprod, hprod, ← hsplit]
        push_cast
        rw [← sub_div, div_mul_div_comm]
    rw [key]
    by_cases hq : q = 0
    · rw [if_pos hq, hq, Nat.cast_zero, div_zero, le_div_iff₀ hdenq, zero_mul]
      exact_mod_cast Iff.rfl
    · rw [if_neg hq]
      have hqq : (0 : ℚ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
      rw [div_le_div_iff₀ hqq hdenq, mul_comm _ (q : ℚ)]
      exact_mod_cast Iff.rfl
