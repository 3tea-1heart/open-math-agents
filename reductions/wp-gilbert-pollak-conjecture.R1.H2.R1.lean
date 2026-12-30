import OMAReductions.R_wp_gilbert_pollak_conjecture_R1

/-!
# Zero-Steiner-Point Discharge and Single vs. Multi-Steiner Split for the Gilbert–Pollak Conjecture (`R1.H2`)

Unconditionally discharges the zero-Steiner-point case `Q = P` (`Q.card = P.card`) by taking
`M = T` directly and using `√3 / 2 ≤ 1` together with nonnegativity of `treeLength`. Splits the
remaining `8 ≤ P.card` Steiner trees (`P ⊂ Q`) into:
- `H1`: single Steiner point (`Q.card = P.card + 1`);
- `H2`: two or more Steiner points (`P.card + 2 ≤ Q.card`).
-/

open OMA.S_wp_gilbert_pollak_conjecture

namespace OMA.R_wp_gilbert_pollak_conjecture_R1_H2_R1

private lemma sqrt_three_div_two_le_one : Real.sqrt 3 / 2 ≤ 1 := by
  have h : Real.sqrt 3 ≤ 2 := by
    calc Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := by norm_num
  linarith

/-- Steiner trees on `8 ≤ P.card` terminals with a single Steiner point (`Q.card = P.card + 1`). -/
def H1 : Prop :=
  ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 8 ≤ P.card →
    ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), P ⊆ Q → Q.card = P.card + 1 →
      ∀ T : SimpleGraph Q, T.IsTree →
        ∃ M : SimpleGraph P, M.IsTree ∧
          Real.sqrt 3 / 2 * treeLength P M ≤ treeLength Q T

/-- Steiner trees on `8 ≤ P.card` terminals with at least two Steiner points (`P.card + 2 ≤ Q.card`). -/
def H2 : Prop :=
  ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 8 ≤ P.card →
    ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), P ⊆ Q → P.card + 2 ≤ Q.card →
      ∀ T : SimpleGraph Q, T.IsTree →
        ∃ M : SimpleGraph P, M.IsTree ∧
          Real.sqrt 3 / 2 * treeLength P M ≤ treeLength Q T

theorem main : H1 → H2 → OMA.R_wp_gilbert_pollak_conjecture_R1.H2 := by
  intro h1 h2 P hP8 Q hPQ T hT
  have hle : P.card ≤ Q.card := Finset.card_le_card hPQ
  by_cases heq : Q.card = P.card
  · have hQP : P = Q := Finset.eq_of_subset_of_card_le hPQ (le_of_eq heq)
    subst hQP
    refine ⟨T, hT, ?_⟩
    have hnn : 0 ≤ treeLength P T :=
      OMA.R_wp_gilbert_pollak_conjecture_R1.treeLength_nonneg P T
    nlinarith [sqrt_three_div_two_le_one]
  · by_cases h1s : Q.card = P.card + 1
    · exact h1 P hP8 Q hPQ h1s T hT
    · exact h2 P hP8 Q hPQ (by omega) T hT

end OMA.R_wp_gilbert_pollak_conjecture_R1_H2_R1
