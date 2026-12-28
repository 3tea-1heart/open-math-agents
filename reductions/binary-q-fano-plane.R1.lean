import OMAStatements.S_binary_q_fano_plane

/-
Reduction of `binary-q-fano-plane` via double-counting 2-dimensional subspaces in `𝔽₂⁷`:
- `H1`: `𝔽₂⁷` contains `[(2⁷-1)(2⁷-2)] / 6 = 2667` planes (2-subspaces), and each 3-subspace
  contains `[(2³-1)(2³-2)] / 6 = 7` planes. Hence any family of 381 3-subspaces whose pairwise
  intersections have dimension at most 1 covers every 2-subspace of `𝔽₂⁷` exactly once
  (`381 * 7 = 2667`).
- `H2`: the equivalent constant-dimension-code packing formulation `A₂(7, 4; 3) = 381`: existence
  of 381 3-subspaces of `𝔽₂⁷` with pairwise intersection dimension at most 1.
-/

namespace OMA.R_binary_q_fano_plane_R1

open OMA.S_binary_q_fano_plane

open Classical in
def H1 : Prop :=
  ∀ blocks : Finset (Submodule (ZMod 2) Ambient),
    blocks.card = 381 →
    (∀ P ∈ blocks, Module.finrank (ZMod 2) P = 3) →
    (∀ P ∈ blocks, ∀ Q ∈ blocks, P ≠ Q → Module.finrank (ZMod 2) ↥(P ⊓ Q) ≤ 1) →
    ∀ L : Submodule (ZMod 2) Ambient, Module.finrank (ZMod 2) L = 2 →
      ∃! P : Submodule (ZMod 2) Ambient, P ∈ (blocks : Set _) ∧ L ≤ P

open Classical in
def H2 : Prop :=
  ∃ blocks : Finset (Submodule (ZMod 2) Ambient),
    blocks.card = 381 ∧
    (∀ P ∈ blocks, Module.finrank (ZMod 2) P = 3) ∧
    (∀ P ∈ blocks, ∀ Q ∈ blocks, P ≠ Q → Module.finrank (ZMod 2) ↥(P ⊓ Q) ≤ 1)

theorem main : H1 → H2 → type_of% @OMA.S_binary_q_fano_plane.main := by
  rintro h1 ⟨blocks, hcard, hdim, hinter⟩
  exact ⟨blocks, hdim, h1 blocks hcard hdim hinter⟩

end OMA.R_binary_q_fano_plane_R1
