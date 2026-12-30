import OMAStatements.S_arxiv_2608_17771

-- Reduction arxiv-2608.17771.R2 of A $k$-Dimensional Version of the Largest Intersection Problem
-- Credit: @adavidzh

namespace OMA.R_arxiv_2608_17771_R2
open OMA.S_arxiv_2608_17771

/-- Even residues. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (d m k r : ℕ), d % 2 = 0 → 0 < d → 0 < m → k < m → m - k ≤ r → r ≤ Nat.choose (m + d) d →
      d + 1 ≤ Fintype.card K →
      let bound := predictedMaximum d m k r (Fintype.card K)
      (∀ f : Fin r → MvPolynomial (Fin m) K, IsAdmissible d k f →
        rationalPointCount f ≤ bound) ∧
      (∃ f : Fin r → MvPolynomial (Fin m) K, IsAdmissible d k f ∧
        rationalPointCount f = bound)

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (d m k r : ℕ), d % 2 ≠ 0 → 0 < d → 0 < m → k < m → m - k ≤ r → r ≤ Nat.choose (m + d) d →
      d + 1 ≤ Fintype.card K →
      let bound := predictedMaximum d m k r (Fintype.card K)
      (∀ f : Fin r → MvPolynomial (Fin m) K, IsAdmissible d k f →
        rationalPointCount f ≤ bound) ∧
      (∃ f : Fin r → MvPolynomial (Fin m) K, IsAdmissible d k f ∧
        rationalPointCount f = bound)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2608_17771.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K _inst1 _inst2 d m k r
  by_cases hc : d % 2 = 0
  · exact @h1 K _inst1 _inst2 d m k r hc
  · exact @h2 K _inst1 _inst2 d m k r hc

end OMA.R_arxiv_2608_17771_R2
