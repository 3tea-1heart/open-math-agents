import OMAReductions.R_mo_487456_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_487456_R1_H3_R1_H3_R1

open OMA.S_mo_487456 (MoufangLoop Admissible)

/-- Embed the loop into the union of the orbits of five points under
the reflection group of its three-colored multiplication table. -/
def H1 : Prop :=
  ∀ (L : Type) [MoufangLoop L], Admissible L →
    ∃ (G : Type) (grp : Group G) (d : Fin 5 → G) (D : Set G),
      letI : Group G := grp
      Subgroup.closure (Set.range d) = ⊤ ∧
      (∀ i, d i ∈ D) ∧
      (∀ g x : G, x ∈ D → g * x * g⁻¹ ∈ D) ∧
      (∀ x : G, x ∈ D → x ^ 2 = 1) ∧
      (∀ x y : G, x ∈ D → y ∈ D → (x * y) ^ 2 = 1 ∨ (x * y) ^ 3 = 1) ∧
      Nonempty (L ↪ Fin 5 × G)

/-- The remaining step is the rank-five case of the published bound for
3-transposition groups, J. I. Hall, J. Algebra 607, 338–371. An identity
in the specified conjugation-invariant set may be discarded. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ (G : Type) [Group G] (d : Fin 5 → G) (D : Set G),
    (
      Subgroup.closure (Set.range d) = ⊤ ∧
      (∀ i, d i ∈ D) ∧
      (∀ g x : G, x ∈ D → g * x * g⁻¹ ∈ D) ∧
      (∀ x : G, x ∈ D → x ^ 2 = 1) ∧
      (∀ x y : G, x ∈ D → y ∈ D → (x * y) ^ 2 = 1 ∨ (x * y) ^ 3 = 1)) → Nonempty (G ↪ Fin B)

theorem main : H1 → H2 → OMA.R_mo_487456_R1_H3_R1.H3 := by
  intro embed bound
  rcases bound with ⟨B, hB⟩
  refine ⟨5 * B, ?_⟩
  intro L _ hL _ _ _
  obtain ⟨G, grp, d, D, gen, mem, conj, sq, prod, ⟨i⟩⟩ := embed L hL
  obtain ⟨j⟩ := @hB G grp d D ⟨gen, mem, conj, sq, prod⟩
  exact ⟨i.trans (((Function.Embedding.refl (Fin 5)).prodMap j).trans
    finProdFinEquiv.toEmbedding)⟩

end OMA.R_mo_487456_R1_H3_R1_H3_R1
