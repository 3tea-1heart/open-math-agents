import OMAReductions.R_mo_255634_R1

namespace OMA.R_mo_255634_R1_H2_R1

open OMA.S_mo_255634

def H1 : Prop := ∀ p : ℝ, 1 < p →
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      Subsingleton X →
      ∃ C : ℝ, 0 < C ∧ ∀ T ∈ AInfty p X, memAC p C T

def H2 : Prop := ∀ p : ℝ, 1 < p →
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      Nontrivial X →
      ∃ C : ℝ, 0 < C ∧ ∀ T ∈ AInfty p X, memAC p C T

theorem main :
    H1 → H2 → OMA.R_mo_255634_R1.H2 := by
  intro h1 h2 p hp X _ _ _
  rcases subsingleton_or_nontrivial X with hsub | hnon
  · exact h1 p hp hsub
  · exact h2 p hp hnon

end OMA.R_mo_255634_R1_H2_R1
