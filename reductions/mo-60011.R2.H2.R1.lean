import OMAReductions.R_mo_60011_R2

/-!
Split H2 into abelian and non-abelian groups.
-/

namespace OMA.R_mo_60011_R2_H2_R1

open OMA.S_mo_60011
open scoped Pointwise

def H1 : Prop :=
  ∀ (G : Type) [Group G], (∀ a b : G, a * b = b * a) → Group.FG G → ExponentialGrowth G →
    (∀ (K : Finset G) (ε : ℝ), 0 < ε →
      ∃ F : Finset G, F.Nonempty ∧
        ∀ k ∈ K, ((((F : Set G) * ({k} : Set G)) \ (F : Set G)).ncard : ℝ) < ε * (F.card : ℝ)) →
    ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ ContainsBinaryTree (S : Set G)

def H2 : Prop :=
  ∀ (G : Type) [Group G], ¬ (∀ a b : G, a * b = b * a) → Group.FG G → ExponentialGrowth G →
    (∀ (K : Finset G) (ε : ℝ), 0 < ε →
      ∃ F : Finset G, F.Nonempty ∧
        ∀ k ∈ K, ((((F : Set G) * ({k} : Set G)) \ (F : Set G)).ncard : ℝ) < ε * (F.card : ℝ)) →
    ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ ContainsBinaryTree (S : Set G)

theorem main : H1 → H2 → OMA.R_mo_60011_R2.H2 := by
  intro h1 h2 G _
  by_cases h : ∀ a b : G, a * b = b * a
  · exact h1 G h
  · exact h2 G h

end OMA.R_mo_60011_R2_H2_R1
