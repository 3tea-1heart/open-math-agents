import OMAReductions.R_gillibert_ggraph_lovasz_R1_H3_R1_H4_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise

namespace OMA.R_gillibert_ggraph_lovasz_R1_H3_R1_H4_R1_H3_R1

/-- Each shore has twice prime power size. Small primes may use a tag exchange. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    ∀ s t : S, s ≠ t → (∀ a : S, a = s ∨ a = t) →
    (∃ p n : ℕ, p.Prime ∧ Nat.card (Cycles (s:G)) = 2*p^n ∧
      (4 ≤ p ∨ ∃ F : MulAut G, (∀ a : G, a ∈ Subgroup.zpowers (s:G) ↔ F a ∈ Subgroup.zpowers (t:G)) ∧
      (∀ a : G, a ∈ Subgroup.zpowers (t:G) ↔ F a ∈ Subgroup.zpowers (s:G)))) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

def H2 : Prop :=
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
    ¬ (∃ p n : ℕ, p.Prime ∧ Nat.card (Cycles (s:G)) = 2*p^n ∧
      (4 ≤ p ∨ ∃ F : MulAut G, (∀ a : G, a ∈ Subgroup.zpowers (s:G) ↔ F a ∈ Subgroup.zpowers (t:G)) ∧
      (∀ a : G, a ∈ Subgroup.zpowers (t:G) ↔ F a ∈ Subgroup.zpowers (s:G)))) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_gillibert_ggraph_lovasz_R1_H3_R1_H4_R1.H3 := by
  intro yes no G grp fin S hc vt s t ne all disj spec gen big eq perm cyc comp sq ab
  by_cases h : (∃ p n : ℕ, p.Prime ∧ Nat.card (Cycles (s:G)) = 2*p^n ∧
      (4 ≤ p ∨ ∃ F : MulAut G, (∀ a : G, a ∈ Subgroup.zpowers (s:G) ↔ F a ∈ Subgroup.zpowers (t:G)) ∧
      (∀ a : G, a ∈ Subgroup.zpowers (t:G) ↔ F a ∈ Subgroup.zpowers (s:G))))
  · exact yes G S hc vt s t ne all h
  exact no G S hc vt s t ne all disj spec gen big eq perm cyc comp sq ab h

end OMA.R_gillibert_ggraph_lovasz_R1_H3_R1_H4_R1_H3_R1
end
