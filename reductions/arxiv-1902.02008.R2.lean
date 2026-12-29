import OMAStatements.S_arxiv_1902_02008

-- Reduction arxiv-1902.02008.R2 of On a conjecture for $\ell$-torsion in class groups of number fields: from the perspective of moments
-- Credit: @adavidzh

namespace OMA.R_arxiv_1902_02008_R2
open OMA.S_arxiv_1902_02008
open NumberField

/-- Even residues. -/
def H1 : Prop :=
  ∀ (n ℓ : ℕ), n % 2 = 0 → 2 ≤ n → 1 ≤ ℓ → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K = n →
        (Nat.card {a : ClassGroup (𝓞 K) // a ^ ℓ = 1} : ℝ) ≤
          C * ((NumberField.discr K).natAbs : ℝ) ^ ε

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (n ℓ : ℕ), n % 2 ≠ 0 → 2 ≤ n → 1 ≤ ℓ → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K = n →
        (Nat.card {a : ClassGroup (𝓞 K) // a ^ ℓ = 1} : ℝ) ≤
          C * ((NumberField.discr K).natAbs : ℝ) ^ ε

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_1902_02008.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n ℓ
  by_cases hc : n % 2 = 0
  · exact @h1 n ℓ hc
  · exact @h2 n ℓ hc

end OMA.R_arxiv_1902_02008_R2
