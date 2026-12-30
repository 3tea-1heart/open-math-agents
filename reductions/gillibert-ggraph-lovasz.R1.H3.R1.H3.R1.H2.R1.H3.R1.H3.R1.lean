import OMAReductions.R_gillibert_ggraph_lovasz_R1_H3_R1_H3_R1_H2_R1_H3_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
namespace OMA.R_gillibert_ggraph_lovasz_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1

/-- A cyclic square subgroup of the transversal is normal. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    ∀ s t : S, s ≠ t → (∀ a : S, a = s ∨ a = t) →
    Subgroup.zpowers (s : G) ⊓ Subgroup.zpowers (t : G) = ⊥ →
    orderOf (s : G) = 3 → orderOf (t : G) = 3 →
    (∃ a b : G, (a=(s:G) ∨ a=(s:G)⁻¹) ∧ (b=(t:G) ∨ b=(t:G)⁻¹) ∧
      a⁻¹*b ∈ Subgroup.normalizer (Subgroup.zpowers ((a*b⁻¹)^2) : Set G)) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

/-- The remaining cubic metabelian groups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    ∀ s t : S, s ≠ t → (∀ a : S, a = s ∨ a = t) →
    Subgroup.zpowers (s : G) ⊓ Subgroup.zpowers (t : G) = ⊥ →
    orderOf (s : G) = 3 → orderOf (t : G) = 3 →
    (¬ (IsMulCommutative (commutator G) ∧ (¬3 ∣ Nat.card (commutator G) ∨
      (s:G) ∈ commutator G ∨ (t:G) ∈ commutator G ∨
      (s:G)*(t:G)⁻¹ ∈ commutator G ∨ (s:G)*(t:G) ∈ commutator G))) →
    IsMulCommutative (commutator G) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

/-- Residual cubic cases. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    ∀ s t : S, s ≠ t → (∀ a : S, a = s ∨ a = t) →
    Subgroup.zpowers (s : G) ⊓ Subgroup.zpowers (t : G) = ⊥ →
    orderOf (s : G) = 3 → orderOf (t : G) = 3 →
    8 ≤ (gGraph G S).egirth →
    let Z := fun x : G => Subgroup.zpowers x
    let C := commutator G
    (¬ (Subgroup.normalizer (Z (s:G) : Set G) = Z (s:G) ∨
      Subgroup.normalizer (Z (t:G) : Set G) = Z (t:G))) →
    (¬ ∃ (_ : Fintype (Cycles (t:G))) (e : Cycles (t:G) ≃ Cycles (s:G))
      (u b c : Cycles (t:G)) (j k : Fin 3) (q : Cycles (t:G) → ZMod 2),
      let N := fun (i : Cycles (t:G)) (d : Fin 3) =>
        e.symm (Quotient.mk _ ((t:G)^d.val * i.out))
      let m := fun a => (Pi.single a (1 : ZMod 2) : Cycles (t:G) → ZMod 2)
      let M := fun (σ : Cycles (t:G) → Fin 3) => Matrix.of fun i =>
        if i = u then m (N u 0) else m (N i (σ i)) + m (N i (σ i + 1))
      ∑ σ, (if σ c = k then (if σ b = j then (M σ).det else 0) else 0) *
        ∏ x ∈ Finset.univ.erase (N u 1), ((∑ i, M σ i x) + (1 + q x)) ≠ 0) →
    (10 ≤ (gGraph G S).egirth ∨ (∃ i j : S, ∃ a b : G, i ≠ j ∧
      Z (i:G) = Z a ∧ Z (j:G) = Z b ∧
      a^3 = 1 ∧ b^3 = 1 ∧ (a*b)^4 = 1)) →
    ¬ IsMulCommutative C →
    (¬ (∃ a b : G, (a=(s:G) ∨ a=(s:G)⁻¹) ∧ (b=(t:G) ∨ b=(t:G)⁻¹) ∧
      a⁻¹*b ∈ Subgroup.normalizer (Z ((a*b⁻¹)^2) : Set G))) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

theorem main : H1 → H2 → H3 → OMA.R_gillibert_ggraph_lovasz_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro small moduleCase rest G grp fin S hc vt s t ne pair disj hs ht girth gen nor par oct m
  by_cases w : (∃ a b : G, (a=(s:G) ∨ a=(s:G)⁻¹) ∧ (b=(t:G) ∨ b=(t:G)⁻¹) ∧
      a⁻¹*b ∈ Subgroup.normalizer (Subgroup.zpowers ((a*b⁻¹)^2) : Set G))
  · exact small G S hc vt s t ne pair disj hs ht w
  by_cases v : IsMulCommutative (commutator G)
  · exact moduleCase G S hc vt s t ne pair disj hs ht m v
  apply rest G S hc vt s t ne pair disj hs ht girth nor par _ v w
  rcases oct with done|⟨i,j,a,b,n,_,l,r,q,p,e⟩
  · exact .inl done
  · exact .inr ⟨i,j,a,b,n,l,r,q,p,e⟩

end OMA.R_gillibert_ggraph_lovasz_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
end
