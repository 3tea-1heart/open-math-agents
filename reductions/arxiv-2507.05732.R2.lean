import OMAStatements.S_arxiv_2507_05732

-- Reduction arxiv-2507.05732.R2 of Largest zero-dimensional intersection of $r$ degree $d$ hypersurfaces
-- Credit: @adavidzh

namespace OMA.R_arxiv_2507_05732_R2
open OMA.S_arxiv_2507_05732

/-- Even residues. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (d m r : ℕ), d % 2 = 0 → 1 ≤ d → 1 ≤ m → m ≤ r → r ≤ Nat.choose (d + m) m →
      ∃ a : Exponents d m,
        allowed a ∧ rank a = r - (m - 1) ∧
        (∃ forms : Fin r → Form K m, system d forms ∧
          (finiteLocus forms).ncard = predicted a) ∧
        (∀ forms : Fin r → Form K m, system d forms →
          (finiteLocus forms).ncard ≤ predicted a)

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (d m r : ℕ), d % 2 ≠ 0 → 1 ≤ d → 1 ≤ m → m ≤ r → r ≤ Nat.choose (d + m) m →
      ∃ a : Exponents d m,
        allowed a ∧ rank a = r - (m - 1) ∧
        (∃ forms : Fin r → Form K m, system d forms ∧
          (finiteLocus forms).ncard = predicted a) ∧
        (∀ forms : Fin r → Form K m, system d forms →
          (finiteLocus forms).ncard ≤ predicted a)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2507_05732.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K _inst1 _inst2 d m r
  by_cases hc : d % 2 = 0
  · exact @h1 K _inst1 _inst2 d m r hc
  · exact @h2 K _inst1 _inst2 d m r hc

end OMA.R_arxiv_2507_05732_R2
