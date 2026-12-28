import OMAReductions.R_gillibert_ggraph_lovasz_R1_H3_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise

namespace OMA.R_gillibert_ggraph_lovasz_R1_H3_R1_H4_R1

/-- Index two subgroups which permute, or quartic generators with a dihedral subgroup of order six. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    ∀ s t : S, s ≠ t → (∀ a : S, a = s ∨ a = t) →
    orderOf (s : G) = orderOf (t : G) →
    ((2 ∣ orderOf (s : G) ∧
      (Subgroup.zpowers ((s : G)^2) : Set G) * (Subgroup.zpowers ((t : G)^2) : Set G) =
      (Subgroup.zpowers ((t : G)^2) : Set G) * (Subgroup.zpowers ((s : G)^2) : Set G)) ∨
      (orderOf (s : G) = 4 ∧ orderOf ((s : G)^2 * (t : G)^2) = 3)) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

/-- Cyclic derived group or four free orbits of an abelian subgroup. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    ∀ s t : S, s ≠ t → (∀ a : S, a = s ∨ a = t) →
    orderOf (s : G) = orderOf (t : G) →
    Subgroup.zpowers (s : G) ⊓ Subgroup.zpowers (t : G) = ⊥ →
    (IsCyclic (commutator G) ∨ ∃ P : Subgroup G, IsMulCommutative P ∧
      Nat.card (Cycles (s:G)) = 2*Nat.card P ∧
      ∀ u : S, ∀ x : G, ∀ z ∈ P, (Quotient.mk _ (x*z) : Cycles (u:G)) = Quotient.mk _ x → z = 1) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    ∀ s t : S, s ≠ t → (∀ a : S, a = s ∨ a = t) →
    Subgroup.zpowers (s : G) ⊓ Subgroup.zpowers (t : G) = ⊥ →
    (¬ (Group.IsNilpotent G ∨
    (∃ p n : ℕ, p.Prime ∧ (Nat.card (Cycles (s : G)) = p^n ∨
      (Nat.card (Cycles (s : G)) = 2*p^n ∧ ¬ p ∣ orderOf (s : G)))))) →
    Subgroup.closure S = ⊤ → 3 < orderOf (s : G) → orderOf (s : G) = orderOf (t : G) →
    (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (t : G) : Set G) ≠
      (Subgroup.zpowers (t : G) : Set G) * (Subgroup.zpowers (s : G) : Set G) →
    (¬ ∃ h ∈ (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (t : G) : Set G),
      ∀ u : S, ∀ x : G, ∃ i : ℕ, x * (h^i)⁻¹ ∈ Subgroup.zpowers (u : G)) →
    (¬ ∃ K : Subgroup G, (∀ x ∈ K, ∀ y ∈ K, x*y = y*x) ∧
      ∀ a : S, ∀ x : G, ∃! k : K, x * (k : G)⁻¹ ∈ Subgroup.zpowers (a : G)) →
    (¬ ((2 ∣ orderOf (s : G) ∧
      (Subgroup.zpowers ((s : G)^2) : Set G) * (Subgroup.zpowers ((t : G)^2) : Set G) =
      (Subgroup.zpowers ((t : G)^2) : Set G) * (Subgroup.zpowers ((s : G)^2) : Set G)) ∨
      (orderOf (s : G) = 4 ∧ orderOf ((s : G)^2 * (t : G)^2) = 3))) →
    ¬ (IsCyclic (commutator G) ∨ ∃ P : Subgroup G, IsMulCommutative P ∧
      Nat.card (Cycles (s:G)) = 2*Nat.card P ∧
      ∀ u : S, ∀ x : G, ∀ z ∈ P, (Quotient.mk _ (x*z) : Cycles (u:G)) = Quotient.mk _ x → z = 1) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

theorem main : H1 → H2 → H3 → OMA.R_gillibert_ggraph_lovasz_R1_H3_R1.H4 := by
  intro yes derived no G grp fin S hc vt s t ne all disj spec gen big eq perm cyc comp
  by_cases h : (2 ∣ orderOf (s : G) ∧
      (Subgroup.zpowers ((s : G)^2) : Set G) * (Subgroup.zpowers ((t : G)^2) : Set G) =
      (Subgroup.zpowers ((t : G)^2) : Set G) * (Subgroup.zpowers ((s : G)^2) : Set G)) ∨
      (orderOf (s : G) = 4 ∧ orderOf ((s : G)^2 * (t : G)^2) = 3)
  · exact yes G S hc vt s t ne all eq h
  by_cases k : (IsCyclic (commutator G) ∨ ∃ P : Subgroup G, IsMulCommutative P ∧
      Nat.card (Cycles (s:G)) = 2*Nat.card P ∧
      ∀ u : S, ∀ x : G, ∀ z ∈ P, (Quotient.mk _ (x*z) : Cycles (u:G)) = Quotient.mk _ x → z = 1)
  · exact derived G S hc vt s t ne all eq disj k
  exact no G S hc vt s t ne all disj spec gen big eq perm cyc comp h k

end OMA.R_gillibert_ggraph_lovasz_R1_H3_R1_H4_R1
end
