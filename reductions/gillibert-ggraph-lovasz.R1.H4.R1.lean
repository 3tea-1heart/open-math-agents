import OMAReductions.R_gillibert_ggraph_lovasz_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise

namespace OMA.R_gillibert_ggraph_lovasz_R1_H4_R1

/-- Arrange the tags in a single cycle. At every transition but possibly one,
the two cyclic subgroups must permute as subsets of the group. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G) [Nontrivial S],
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    ∀ σ : Equiv.Perm S, σ.IsCycleOn Set.univ → ∀ b : S,
    (∀ s : S, s ≠ b →
      (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (σ s : G) : Set G) =
      (Subgroup.zpowers (σ s : G) : Set G) * (Subgroup.zpowers (s : G) : Set G)) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

/-- Sparse noncommutative systems in which every cyclic ordering of the tags
has at least two transitions between nonpermuting subgroups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G) (r : ℕ),
    3 ≤ Nat.card S → Nat.card S < 2 * r →
    (∀ s : S, orderOf (s : G) = r) → Subgroup.closure S = ⊤ →
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    (∀ v, 3 ≤ ((gGraph G S).neighborSet v).ncard) →
    (¬ ∃ K : Subgroup G, (∀ x ∈ K, ∀ y ∈ K, x*y = y*x) ∧
      ∀ s : S, ∀ x : G, ∃! k : K, x * (k : G)⁻¹ ∈ Subgroup.zpowers (s : G)) →
    (∃ x y : G, x*y ≠ y*x) →
    (∀ σ : Equiv.Perm S, σ.IsCycleOn Set.univ → ∀ b : S, ∃ s : S, s ≠ b ∧
      (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (σ s : G) : Set G) ≠
      (Subgroup.zpowers (σ s : G) : Set G) * (Subgroup.zpowers (s : G) : Set G)) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_gillibert_ggraph_lovasz_R1.H4 := by
  intro good other G grp fin S r k small eq gen hc vt low comp
  have nt : Nontrivial S := by
    let _ := Fintype.ofFinite S
    apply Fintype.one_lt_card_iff_nontrivial.mp
    rw [← Nat.card_eq_fintype_card]
    omega
  by_cases comm : ∀ x y : G, x*y = y*x
  · obtain ⟨σ,cyc,_⟩ := (Set.countable_univ (α := S)).exists_cycleOn
    apply good G S hc vt σ cyc (Classical.arbitrary S)
    intro s _
    ext x
    constructor <;> rintro ⟨a,ha,b,hb,rfl⟩ <;> exact ⟨b,hb,a,ha,comm _ _⟩
  push Not at comm
  by_cases h : ∀ σ : Equiv.Perm S, σ.IsCycleOn Set.univ → ∀ b : S, ∃ s : S, s ≠ b ∧
      (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (σ s : G) : Set G) ≠
      (Subgroup.zpowers (σ s : G) : Set G) * (Subgroup.zpowers (s : G) : Set G)
  · exact other G S r k small eq gen hc vt low comp comm h
  push Not at h
  obtain ⟨σ,cyc,b,perm⟩ := h
  exact good G S hc vt σ cyc b perm

end OMA.R_gillibert_ggraph_lovasz_R1_H4_R1
end
