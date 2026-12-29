import OMAStatements.S_mo_108714

-- Reduction mo-108714.R4 of Embeddings of hyperbolic $n$-manifolds in $R^{n+2}$
-- Credit: @adavidzh

namespace OMA.R_mo_108714_R4
open OMA.S_mo_108714

/-- First half. -/
def H1 : Prop :=
  ∃ (n : ℕ), n % 2 = 0 ∧ ∃ (Γ : Subgroup (Euclidean n ≃ₜ Euclidean n)) (f : Euclidean n → Euclidean (n + 2)), 10000 < n ∧ IsHyperbolicAction Γ ∧ ContDiff ℝ ⊤ f ∧
      (∀ x, Function.Injective (fderiv ℝ f x)) ∧
      (∀ x y, f x = f y ↔ ∃ g : Γ, g.val x = y) ∧
      ∃ K : Set (Euclidean n), IsCompact K ∧
        ∀ x : Euclidean n, ∃ y ∈ K, ∃ g : Γ, g.val y = x

/-- Second half. -/
def H2 : Prop :=
  ∃ (n : ℕ), n % 2 ≠ 0 ∧ ∃ (Γ : Subgroup (Euclidean n ≃ₜ Euclidean n)) (f : Euclidean n → Euclidean (n + 2)), 10000 < n ∧ IsHyperbolicAction Γ ∧ ContDiff ℝ ⊤ f ∧
      (∀ x, Function.Injective (fderiv ℝ f x)) ∧
      (∀ x y, f x = f y ↔ ∃ g : Γ, g.val x = y) ∧
      ∃ K : Set (Euclidean n), IsCompact K ∧
        ∀ x : Euclidean n, ∃ y ∈ K, ∃ g : Γ, g.val y = x

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_108714.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨n, _hc, hrest⟩
  exact ⟨n, hrest⟩

end OMA.R_mo_108714_R4
