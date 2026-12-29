import OMAReductions.R_gillibert_ggraph_lovasz_R1_H3_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise

namespace OMA.R_gillibert_ggraph_lovasz_R1_H3_R1_H3_R1

/-- Cubic relations with a nilpotent transversal or a nilpotent subgroup of alternating products. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    ∀ s t : S, s ≠ t → (∀ a : S, a = s ∨ a = t) →
    orderOf (s : G) = 3 → orderOf (t : G) = 3 →
    ((∃ K : Subgroup G, Group.IsNilpotent K ∧
      ∀ a : S, ∀ x : G, ∃! k : K, x * (k : G)⁻¹ ∈ Subgroup.zpowers (a : G)) ∨
      (∃ a b : G, Subgroup.zpowers (s : G) = Subgroup.zpowers a ∧
      Subgroup.zpowers (t : G) = Subgroup.zpowers b ∧ a^3 = 1 ∧ b^3 = 1 ∧
      Group.IsNilpotent ↥(Subgroup.zpowers (a*b⁻¹) ⊔ Subgroup.zpowers (a⁻¹*b)))) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    ∀ s t : S, s ≠ t → (∀ a : S, a = s ∨ a = t) →
    Subgroup.zpowers (s : G) ⊓ Subgroup.zpowers (t : G) = ⊥ →
    (¬ (Group.IsNilpotent G ∨
    (∃ p n : ℕ, p.Prime ∧ (Nat.card (Cycles (s : G)) = p^n ∨
      (Nat.card (Cycles (s : G)) = 2*p^n ∧ ¬ p ∣ orderOf (s : G)))))) →
    Subgroup.closure S = ⊤ → orderOf (s : G) = 3 → orderOf (t : G) = 3 →
    8 ≤ (gGraph G S).egirth →
    (¬ ∃ a b : G, Subgroup.zpowers (s : G) = Subgroup.zpowers a ∧
      Subgroup.zpowers (t : G) = Subgroup.zpowers b ∧ a^3 = 1 ∧ b^3 = 1 ∧
      a⁻¹*b ∈ Subgroup.normalizer (Subgroup.zpowers (a*b⁻¹) : Set G)) →
    (¬ ∃ h ∈ (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (t : G) : Set G),
      ∀ u : S, ∀ x : G, ∃ i : ℕ, x * (h^i)⁻¹ ∈ Subgroup.zpowers (u : G)) →
    (¬ ∃ K : Subgroup G, (∀ x ∈ K, ∀ y ∈ K, x*y = y*x) ∧
      ∀ a : S, ∀ x : G, ∃! k : K, x * (k : G)⁻¹ ∈ Subgroup.zpowers (a : G)) →
    (¬ ((∃ K : Subgroup G, Group.IsNilpotent K ∧
      ∀ a : S, ∀ x : G, ∃! k : K, x * (k : G)⁻¹ ∈ Subgroup.zpowers (a : G)) ∨
      (∃ a b : G, Subgroup.zpowers (s : G) = Subgroup.zpowers a ∧
      Subgroup.zpowers (t : G) = Subgroup.zpowers b ∧ a^3 = 1 ∧ b^3 = 1 ∧
      Group.IsNilpotent ↥(Subgroup.zpowers (a*b⁻¹) ⊔ Subgroup.zpowers (a⁻¹*b))))) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_gillibert_ggraph_lovasz_R1_H3_R1.H3 := by
  intro yes no G grp fin S hc vt s t ne all disj spec gen hs ht girth norm cyc comp
  by_cases h : (∃ K : Subgroup G, Group.IsNilpotent K ∧
      ∀ a : S, ∀ x : G, ∃! k : K, x * (k : G)⁻¹ ∈ Subgroup.zpowers (a : G)) ∨
      (∃ a b : G, Subgroup.zpowers (s : G) = Subgroup.zpowers a ∧
      Subgroup.zpowers (t : G) = Subgroup.zpowers b ∧ a^3 = 1 ∧ b^3 = 1 ∧
      Group.IsNilpotent ↥(Subgroup.zpowers (a*b⁻¹) ⊔ Subgroup.zpowers (a⁻¹*b)))
  · exact yes G S hc vt s t ne all hs ht h
  exact no G S hc vt s t ne all disj spec gen hs ht girth norm cyc comp h

end OMA.R_gillibert_ggraph_lovasz_R1_H3_R1_H3_R1
end
