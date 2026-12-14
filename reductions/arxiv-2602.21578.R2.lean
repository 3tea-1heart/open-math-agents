import OMAStatements.S_arxiv_2602_21578

/-!
Reduction R2 for `arxiv-2602.21578`.

Decouples the two equivariant log-concavity injection claims (`true` vs `false` branch):
* `H1`: `HasEquivariantInjection true n i j k l`;
* `H2`: `HasEquivariantInjection false n i j k l`.
-/

namespace OMA.R_arxiv_2602_21578_R2

open OMA.S_arxiv_2602_21578

/-- Equivariant injection for the `true` polarity branch. -/
def H1 : Prop :=
  ∀ i j k l : ℕ, 0 < i → i < j → j ≤ k → k < l → i + l = j + k →
    ∀ n : ℕ, HasEquivariantInjection true n i j k l

/-- Equivariant injection for the `false` polarity branch. -/
def H2 : Prop :=
  ∀ i j k l : ℕ, 0 < i → i < j → j ≤ k → k < l → i + l = j + k →
    ∀ n : ℕ, HasEquivariantInjection false n i j k l

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2602_21578.main := by
  intro h1 h2 i j k l hi hij hjk hkl hsum n
  exact ⟨h1 i j k l hi hij hjk hkl hsum n, h2 i j k l hi hij hjk hkl hsum n⟩

end OMA.R_arxiv_2602_21578_R2
