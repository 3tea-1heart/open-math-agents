import OMAStatements.S_arxiv_2610_21462

/-!
Reduction R2 for `arxiv-2610.21462`.

Splits ground-state simplicity in the infinite Chern band model by magnetic flux `0 ≤ B < π`:
* `H1`: zero magnetic flux (`B = 0`);
* `H2`: strictly positive magnetic flux (`0 < B < π`).
-/

namespace OMA.R_arxiv_2610_21462_R2

open OMA.S_arxiv_2610_21462

/-- Simplicity of the lowest eigenvalue at zero magnetic flux (`B = 0`). -/
def H1 : Prop :=
  ∀ h : ℝ, 0 < h → ∀ k₁ k₂ : ℝ,
    ∃ (E : ℝ) (u : Lattice → ℂ), IsEigenvector 0 h k₁ k₂ E u ∧
      (∀ E' v, IsEigenvector 0 h k₁ k₂ E' v → E ≤ E') ∧
      ∀ v, IsEigenvector 0 h k₁ k₂ E v → ∃ c : ℂ, ∀ j, v j = c * u j

/-- Simplicity of the lowest eigenvalue at positive magnetic flux (`0 < B < π`). -/
def H2 : Prop :=
  ∀ B h : ℝ, 0 < B → B < Real.pi → 0 < h → ∀ k₁ k₂ : ℝ,
    ∃ (E : ℝ) (u : Lattice → ℂ), IsEigenvector B h k₁ k₂ E u ∧
      (∀ E' v, IsEigenvector B h k₁ k₂ E' v → E ≤ E') ∧
      ∀ v, IsEigenvector B h k₁ k₂ E v → ∃ c : ℂ, ∀ j, v j = c * u j

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_21462.main := by
  intro h1 h2 B h hB0 hBpi hh k₁ k₂
  rcases eq_or_lt_of_le hB0 with rfl | hBpos
  · exact h1 h hh k₁ k₂
  · exact h2 B h hBpos hBpi hh k₁ k₂

end OMA.R_arxiv_2610_21462_R2
