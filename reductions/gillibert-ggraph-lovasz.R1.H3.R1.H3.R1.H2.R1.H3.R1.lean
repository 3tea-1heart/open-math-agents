import OMAReductions.R_gillibert_ggraph_lovasz_R1_H3_R1_H3_R1_H2_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
namespace OMA.R_gillibert_ggraph_lovasz_R1_H3_R1_H3_R1_H2_R1_H3_R1

/-- A short cycle without a fourth-power relation for the two generators. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    ∀ s t : S, s ≠ t → (∀ a : S, a = s ∨ a = t) →
    Subgroup.zpowers (s : G) ⊓ Subgroup.zpowers (t : G) = ⊥ →
    orderOf (s : G) = 3 → orderOf (t : G) = 3 →
    (gGraph G S).egirth < 10 → (¬ (∃ i j : S, ∃ a b : G, i ≠ j ∧ (∀ r : S, r = i ∨ r = j) ∧
      Subgroup.zpowers (i:G) = Subgroup.zpowers a ∧ Subgroup.zpowers (j:G) = Subgroup.zpowers b ∧
      a^3 = 1 ∧ b^3 = 1 ∧ (a*b)^4 = 1)) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

/-- Metabelian cases. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    ∀ s t : S, s ≠ t → (∀ a : S, a = s ∨ a = t) →
    Subgroup.zpowers (s : G) ⊓ Subgroup.zpowers (t : G) = ⊥ →
    orderOf (s : G) = 3 → orderOf (t : G) = 3 →
    (IsMulCommutative (commutator G) ∧ (¬3 ∣ Nat.card (commutator G) ∨
      (s:G) ∈ commutator G ∨ (t:G) ∈ commutator G ∨
      (s:G)*(t:G)⁻¹ ∈ commutator G ∨ (s:G)*(t:G) ∈ commutator G)) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

/-- Residual cubic cases. -/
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
    (10 ≤ (gGraph G S).egirth ∨ (∃ i j : S, ∃ a b : G, i ≠ j ∧ (∀ r : S, r = i ∨ r = j) ∧
      Subgroup.zpowers (i:G) = Subgroup.zpowers a ∧ Subgroup.zpowers (j:G) = Subgroup.zpowers b ∧
      a^3 = 1 ∧ b^3 = 1 ∧ (a*b)^4 = 1)) →
    (¬ (IsMulCommutative (commutator G) ∧ (¬3 ∣ Nat.card (commutator G) ∨
      (s:G) ∈ commutator G ∨ (t:G) ∈ commutator G ∨
      (s:G)*(t:G)⁻¹ ∈ commutator G ∨ (s:G)*(t:G) ∈ commutator G))) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

theorem main : H1 → H2 → H3 → OMA.R_gillibert_ggraph_lovasz_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro small moduleCase rest G grp fin S hc vt s t ne pair disj hs ht girth gen nor par
  by_cases m : (IsMulCommutative (commutator G) ∧ (¬3 ∣ Nat.card (commutator G) ∨
      (s:G) ∈ commutator G ∨ (t:G) ∈ commutator G ∨
      (s:G)*(t:G)⁻¹ ∈ commutator G ∨ (s:G)*(t:G) ∈ commutator G))
  · exact moduleCase G S hc vt s t ne pair disj hs ht m
  by_cases h : 10 ≤ (gGraph G S).egirth ∨ (∃ i j : S, ∃ a b : G, i ≠ j ∧ (∀ r : S, r = i ∨ r = j) ∧
      Subgroup.zpowers (i:G) = Subgroup.zpowers a ∧ Subgroup.zpowers (j:G) = Subgroup.zpowers b ∧
      a^3 = 1 ∧ b^3 = 1 ∧ (a*b)^4 = 1)
  · exact rest G S hc vt s t ne pair disj hs ht girth gen nor par h m
  exact small G S hc vt s t ne pair disj hs ht (lt_of_not_ge (fun e => h (.inl e)))
    (fun e => h (.inr e))

end OMA.R_gillibert_ggraph_lovasz_R1_H3_R1_H3_R1_H2_R1_H3_R1
end
