import OMAStatements.S_arxiv_1906_08518

/-!
# Reduction for arXiv:1906.08518

We split the Nagata-type plane curve degree lower bound `√r * l < F.totalDegree` at the
threshold number of points `r = 10`:
* `H1`: the boundary case `r = 10`,
* `H2`: higher point counts `11 ≤ r`.
-/

namespace OMA.R_arxiv_1906_08518_R2

def H1 : Prop :=
  ∀ l : ℕ, 0 < l →
    ∃ G : MvPolynomial (Fin 10 × Fin 2) ℂ, (∃ p, OMA.S_arxiv_1906_08518.inOpen G p) ∧
      ∀ p, OMA.S_arxiv_1906_08518.inOpen G p → ∀ F : OMA.S_arxiv_1906_08518.PlanePoly,
        F ≠ 0 → 0 < F.totalDegree →
        (∀ i, F ∈ OMA.S_arxiv_1906_08518.pointIdeal (p i) ^ l) →
        Real.sqrt (10 : ℝ) * (l : ℝ) < (F.totalDegree : ℝ)

def H2 : Prop :=
  ∀ r : ℕ, 11 ≤ r → ∀ l : ℕ, 0 < l →
    ∃ G : MvPolynomial (Fin r × Fin 2) ℂ, (∃ p, OMA.S_arxiv_1906_08518.inOpen G p) ∧
      ∀ p, OMA.S_arxiv_1906_08518.inOpen G p → ∀ F : OMA.S_arxiv_1906_08518.PlanePoly,
        F ≠ 0 → 0 < F.totalDegree →
        (∀ i, F ∈ OMA.S_arxiv_1906_08518.pointIdeal (p i) ^ l) →
        Real.sqrt (r : ℝ) * (l : ℝ) < (F.totalDegree : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1906_08518.main := by
  intro h1 h2 r hr l hl
  by_cases hr10 : r = 10
  · subst hr10
    simpa using h1 l hl
  · exact h2 r (by omega) l hl

end OMA.R_arxiv_1906_08518_R2
