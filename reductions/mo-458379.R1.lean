import OMAStatements.S_mo_458379

/-!
# Single-Point Manifold Discharge (`∃ x₀ : M, ∀ y : M, y = x₀`) for mo-458379

On any singleton topological space (`∃ x₀ : M, ∀ y : M, y = x₀`, such as the `0`-manifold `Unit`
with `χ = 1 ≠ 0`), `U = Set.univ` is an open neighbourhood of `ContinuousMap.id M` on which every
homeomorphism fixes `x₀`, reducing `mo-458379` strictly to `¬ (∃ x₀ : M, ∀ y : M, y = x₀)`.
-/

namespace OMA.R_mo_458379_R1

open OMA.S_mo_458379

/-- Unconditional fixed-point neighbourhood `U = Set.univ` on singleton spaces. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M], (∃ x₀ : M, ∀ y : M, y = x₀) →
    ∃ U : Set C(M, M),
      IsOpen U ∧ ContinuousMap.id M ∈ U ∧
        ∀ f : M ≃ₜ M, (⟨f, f.continuous⟩ : C(M, M)) ∈ U → ∃ x : M, f x = x

/-- Fixed-point `C⁰`-neighbourhood theorem for non-singleton compact manifolds with `eulerChar M ≠ 0`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Type)
    [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
    ¬ (∃ x₀ : M, ∀ y : M, y = x₀) →
    eulerChar M ≠ 0 →
    ∃ U : Set C(M, M),
      IsOpen U ∧ ContinuousMap.id M ∈ U ∧
        ∀ f : M ≃ₜ M, (⟨f, f.continuous⟩ : C(M, M)) ∈ U → ∃ x : M, f x = x

theorem main : H1 → H2 → type_of% @OMA.S_mo_458379.main := by
  intro h1 h2 n M _ _ _ _ _ hchi
  by_cases hsing : ∃ x₀ : M, ∀ y : M, y = x₀
  · exact h1 M hsing
  · exact h2 n M hsing hchi

end OMA.R_mo_458379_R1
