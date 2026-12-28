import OMAReductions.R_gillibert_ggraph_lovasz_R1_H3_R1_H3_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
namespace OMA.R_gillibert_ggraph_lovasz_R1_H3_R1_H3_R1_H2_R1

/-- An odd parity count of trees at any boundary with two fixed choices. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    ∀ s t : S, s ≠ t → (∀ a : S, a = s ∨ a = t) →
    Subgroup.zpowers (s : G) ⊓ Subgroup.zpowers (t : G) = ⊥ →
    orderOf (s : G) = 3 → orderOf (t : G) = 3 →
    (∃ (_ : Fintype (Cycles (t:G))) (e : Cycles (t:G) ≃ Cycles (s:G))
      (u b c : Cycles (t:G)) (j k : Fin 3) (q : Cycles (t:G) → ZMod 2),
      let N := fun (i : Cycles (t:G)) (d : Fin 3) =>
        e.symm (Quotient.mk _ ((t:G)^d.val * i.out))
      let m := fun a => (Pi.single a (1 : ZMod 2) : Cycles (t:G) → ZMod 2)
      let M := fun (σ : Cycles (t:G) → Fin 3) => Matrix.of fun i =>
        if i = u then m (N u 0) else m (N i (σ i)) + m (N i (σ i + 1))
      ∑ σ, (if σ c = k then (if σ b = j then (M σ).det else 0) else 0) *
        ∏ x ∈ Finset.univ.erase (N u 1), ((∑ i, M σ i x) + (1 + q x)) ≠ 0) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

/-- Self-normalizing cyclic stabilizer. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    ∀ s t : S, s ≠ t → (∀ a : S, a = s ∨ a = t) →
    Subgroup.zpowers (s : G) ⊓ Subgroup.zpowers (t : G) = ⊥ →
    orderOf (s : G) = 3 → orderOf (t : G) = 3 →
    (Subgroup.normalizer (Subgroup.zpowers (s:G) : Set G) = Subgroup.zpowers (s:G) ∨
      Subgroup.normalizer (Subgroup.zpowers (t:G) : Set G) = Subgroup.zpowers (t:G)) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

/-- Remaining cubic graphs, where all of the parity counts vanish. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    ∀ s t : S, s ≠ t → (∀ a : S, a = s ∨ a = t) →
    Subgroup.zpowers (s : G) ⊓ Subgroup.zpowers (t : G) = ⊥ →
    orderOf (s : G) = 3 → orderOf (t : G) = 3 →
    8 ≤ (gGraph G S).egirth → Subgroup.closure S = ⊤ →
    (¬ (Subgroup.normalizer (Subgroup.zpowers (s:G) : Set G) = Subgroup.zpowers (s:G) ∨
      Subgroup.normalizer (Subgroup.zpowers (t:G) : Set G) = Subgroup.zpowers (t:G))) →
    (¬ ∃ (_ : Fintype (Cycles (t:G))) (e : Cycles (t:G) ≃ Cycles (s:G))
      (u b c : Cycles (t:G)) (j k : Fin 3) (q : Cycles (t:G) → ZMod 2),
      let N := fun (i : Cycles (t:G)) (d : Fin 3) =>
        e.symm (Quotient.mk _ ((t:G)^d.val * i.out))
      let m := fun a => (Pi.single a (1 : ZMod 2) : Cycles (t:G) → ZMod 2)
      let M := fun (σ : Cycles (t:G) → Fin 3) => Matrix.of fun i =>
        if i = u then m (N u 0) else m (N i (σ i)) + m (N i (σ i + 1))
      ∑ σ, (if σ c = k then (if σ b = j then (M σ).det else 0) else 0) *
        ∏ x ∈ Finset.univ.erase (N u 1), ((∑ i, M σ i x) + (1 + q x)) ≠ 0) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

theorem main : H1 → H2 → H3 → OMA.R_gillibert_ggraph_lovasz_R1_H3_R1_H3_R1.H2 := by
  intro parity transfer hard G grp fin S hc vt s t ne pair disj _ gen hs ht girth _ _ _ _
  by_cases n : Subgroup.normalizer (Subgroup.zpowers (s:G) : Set G) = Subgroup.zpowers (s:G) ∨
      Subgroup.normalizer (Subgroup.zpowers (t:G) : Set G) = Subgroup.zpowers (t:G)
  · exact transfer G S hc vt s t ne pair disj hs ht n
  by_cases v : ∃ (_ : Fintype (Cycles (t:G))) (e : Cycles (t:G) ≃ Cycles (s:G))
      (u b c : Cycles (t:G)) (j k : Fin 3) (q : Cycles (t:G) → ZMod 2),
      let N := fun (i : Cycles (t:G)) (d : Fin 3) =>
        e.symm (Quotient.mk _ ((t:G)^d.val * i.out))
      let m := fun a => (Pi.single a (1 : ZMod 2) : Cycles (t:G) → ZMod 2)
      let M := fun (σ : Cycles (t:G) → Fin 3) => Matrix.of fun i =>
        if i = u then m (N u 0) else m (N i (σ i)) + m (N i (σ i + 1))
      ∑ σ, (if σ c = k then (if σ b = j then (M σ).det else 0) else 0) *
        ∏ x ∈ Finset.univ.erase (N u 1), ((∑ i, M σ i x) + (1 + q x)) ≠ 0
  · exact parity G S hc vt s t ne pair disj hs ht v
  exact hard G S hc vt s t ne pair disj hs ht girth gen n v

end OMA.R_gillibert_ggraph_lovasz_R1_H3_R1_H3_R1_H2_R1
end
