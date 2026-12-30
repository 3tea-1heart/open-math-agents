import OMAStatements.S_arxiv_2509_24119

-- Reduction arxiv-2509.24119.R1 of Rationality fields of CM modular forms
-- Credit: @adavidzh

namespace OMA.R_arxiv_2509_24119_R1
open OMA.S_arxiv_2509_24119
open UpperHalfPlane CongruenceSubgroup

/-- Even residues. -/
def H1 : Prop :=
  ∀ (d : ℕ), d % 2 = 0 → 1 ≤ d → ∀ k : ℤ,
    {K : IntermediateField ℚ ℂ | Module.finrank ℚ K = d ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (Gamma0 N) k,
        IsNewform N k f ∧ K = rationalityField f}.Finite

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (d : ℕ), d % 2 ≠ 0 → 1 ≤ d → ∀ k : ℤ,
    {K : IntermediateField ℚ ℂ | Module.finrank ℚ K = d ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (Gamma0 N) k,
        IsNewform N k f ∧ K = rationalityField f}.Finite

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2509_24119.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d
  by_cases hc : d % 2 = 0
  · exact @h1 d hc
  · exact @h2 d hc

end OMA.R_arxiv_2509_24119_R1
