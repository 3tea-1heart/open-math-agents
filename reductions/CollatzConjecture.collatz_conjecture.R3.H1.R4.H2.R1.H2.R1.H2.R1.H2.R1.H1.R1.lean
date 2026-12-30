import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R3.H1.R4.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step CollatzConjecture.collatz_conjecture.R3.H1.R4.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open CollatzConjecture Classical Finset

/-- First half. -/
def H1 : Prop :=
  ∀ (d M : ℕ), d % 2 = 0 → d ≤ 300 → 0 < d → ∃ k : ℕ, M ≤ k ∧
    (d : ℚ) * ∑ j ∈ range k, ((((Ico (2^j) (2^(j+1))).image (fun n : ℕ => n / (j+1))).filter
      (fun q => ¬ ∃ i : ℕ, i ≤ j ∧ ∃ t : ℕ, collatzStep^[t] ((j+1)*(q+1)+i) = 1)).card * (j+1) : ℚ) / 2^j ≤ k

/-- Second half. -/
def H2 : Prop :=
  ∀ (d M : ℕ), d % 2 ≠ 0 → d ≤ 300 → 0 < d → ∃ k : ℕ, M ≤ k ∧
    (d : ℚ) * ∑ j ∈ range k, ((((Ico (2^j) (2^(j+1))).image (fun n : ℕ => n / (j+1))).filter
      (fun q => ¬ ∃ i : ℕ, i ≤ j ∧ ∃ t : ℕ, collatzStep^[t] ((j+1)*(q+1)+i) = 1)).card * (j+1) : ℚ) / 2^j ≤ k

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d M
  by_cases hc : d % 2 = 0
  · exact @h1 d M hc
  · exact @h2 d M hc

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
