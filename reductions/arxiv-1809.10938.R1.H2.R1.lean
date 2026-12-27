import OMAReductions.R_arxiv_1809_10938_R1

/-!
Split H2 at η = 0.
-/

namespace OMA.R_arxiv_1809_10938_R1_H2_R1

open OMA.S_arxiv_1809_10938
open scoped BigOperators

def H1 : Prop :=
  ∀ (η : ℝ), η ≤ 0 → 0 < η → ∀ (d : ℕ), 2 ≤ d →
    η ≤ 1 - (1 : ℝ) / (2 : ℝ) ^ (d - 1) →
      ∃ (k : ℕ) (ρ : ℝ), 0 < ρ ∧
        ∀ (n : Fin d → ℕ), (∀ i, 0 < n i) →
          ∀ A : Set (OMA.S_arxiv_1809_10938.Tensor n),
            OMA.S_arxiv_1809_10938.ClosedAt A η →
              ∃ C : Set (OMA.S_arxiv_1809_10938.Tensor n),
                OMA.S_arxiv_1809_10938.IsSimple C k ∧
                  ρ * (C.ncard : ℝ) ≤ ((A ∩ C).ncard : ℝ)

def H2 : Prop :=
  ∀ (η : ℝ), 0 < η → 0 < η → ∀ (d : ℕ), 2 ≤ d →
    η ≤ 1 - (1 : ℝ) / (2 : ℝ) ^ (d - 1) →
      ∃ (k : ℕ) (ρ : ℝ), 0 < ρ ∧
        ∀ (n : Fin d → ℕ), (∀ i, 0 < n i) →
          ∀ A : Set (OMA.S_arxiv_1809_10938.Tensor n),
            OMA.S_arxiv_1809_10938.ClosedAt A η →
              ∃ C : Set (OMA.S_arxiv_1809_10938.Tensor n),
                OMA.S_arxiv_1809_10938.IsSimple C k ∧
                  ρ * (C.ncard : ℝ) ≤ ((A ∩ C).ncard : ℝ)

theorem main : H1 → H2 → OMA.R_arxiv_1809_10938_R1.H2 := by
  intro h1 h2 η
  rcases le_or_gt η 0 with hle | hgt
  · exact h1 η hle
  · exact h2 η hgt

end OMA.R_arxiv_1809_10938_R1_H2_R1
