import OMAReductions.R_mo_440926_R1

/-!
Split H2 by (0 : ℝ) ∈ B vs (0 : ℝ) ∉ B.
-/

namespace OMA.R_mo_440926_R1_H2_R1

open Cardinal
open OMA.S_mo_440926 (IsFσ IsFσδ)

def H1 : Prop :=
  ∀ (B : Set ℝ), (0 : ℝ) ∈ B → MeasurableSet B →
    (¬ ∃ G : ℕ → Set ℝ, (∀ n, IsGδ (G n)) ∧ B = ⋃ n, G n) →
    ¬ IsFσδ B →
    ∃ P : Set (Set ℝ),
      #P ≤ aleph 1 ∧ (∀ S ∈ P, S.Nonempty ∧ IsFσδ S) ∧
      P.PairwiseDisjoint id ∧ ⋃₀ P = B

def H2 : Prop :=
  ∀ (B : Set ℝ), (0 : ℝ) ∉ B → MeasurableSet B →
    (¬ ∃ G : ℕ → Set ℝ, (∀ n, IsGδ (G n)) ∧ B = ⋃ n, G n) →
    ¬ IsFσδ B →
    ∃ P : Set (Set ℝ),
      #P ≤ aleph 1 ∧ (∀ S ∈ P, S.Nonempty ∧ IsFσδ S) ∧
      P.PairwiseDisjoint id ∧ ⋃₀ P = B

theorem main : H1 → H2 → OMA.R_mo_440926_R1.H2 := by
  intro h1 h2 B
  by_cases h : (0 : ℝ) ∈ B
  · exact h1 B h
  · exact h2 B (h)

end OMA.R_mo_440926_R1_H2_R1
