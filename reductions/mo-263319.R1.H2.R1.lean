import OMAReductions.R_mo_263319_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_263319_R1.H2` into two independent parts:
- `H1`: Fixed-point smoothness for torus conjugation on any connected affine matrix
  group `G` over an algebraically closed field `K` (existence of the identity component
  `U` of the centralizer of a torus `S` in `G`, with `Tangent G X` and `S`-invariance
  implying `Tangent U X`). Proved in `mo-263319.R1.H2.R1.H1.lean`.
- `H2`: Purely group-theoretic Cartan subgroup theorem: for connected reductive `G` and
  a maximal torus `S`, the identity component `U` of the centralizer of `S` in `G` is
  contained in `S`. This step is strictly easier than the target because it eliminates
  all differential calculus (`Tangent`, `MvPolynomial.pderiv`), smoothness, and
  fixed-point scheme reducedness arguments.
-/

namespace OMA.R_mo_263319_R1_H2_R1

open OMA.S_mo_263319

def H1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (G S : Set (Mat n K)),
    GroupLaw G → IrreducibleSet G → Torus S → S ⊆ G →
      ∃ U : Set (Mat n K), S ⊆ U ∧ U ⊆ G ∧ GroupLaw U ∧ IrreducibleSet U ∧
        (∀ x ∈ U, ∀ t ∈ S, t * x * t.adjugate = x) ∧
        (∀ W : Set (Mat n K), GroupLaw W → IrreducibleSet W → W ⊆ G →
          (∀ x ∈ W, ∀ t ∈ S, t * x * t.adjugate = x) → W ⊆ U) ∧
        ∀ X : Mat n K, Tangent G X → (∀ t ∈ S, t * X * t.adjugate = X) → Tangent U X

def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (G S U : Set (Mat n K)),
    GroupLaw G → ReductiveFiber G → MaxTorus G S →
    S ⊆ U → U ⊆ G → GroupLaw U → IrreducibleSet U →
    (∀ x ∈ U, ∀ t ∈ S, t * x * t.adjugate = x) →
    (∀ W : Set (Mat n K), GroupLaw W → IrreducibleSet W → W ⊆ G →
      (∀ x ∈ W, ∀ t ∈ S, t * x * t.adjugate = x) → W ⊆ U) →
    U ⊆ S

theorem main : H1 → H2 → OMA.R_mo_263319_R1.H2 := by
  intro h1 h2 K _ _ n G S hG hRed hMax X hTan hComm
  obtain ⟨U, hSU, hUG, hGU, hIU, hCommU, hMaxU, hTanU⟩ :=
    h1 K n G S hG hRed.1 hMax.2.1 hMax.1
  have hUS : U ⊆ S := h2 K n G S U hG hRed hMax hSU hUG hGU hIU hCommU hMaxU
  have hEq : U = S := Set.Subset.antisymm hUS hSU
  exact hEq ▸ hTanU X hTan hComm

end OMA.R_mo_263319_R1_H2_R1
