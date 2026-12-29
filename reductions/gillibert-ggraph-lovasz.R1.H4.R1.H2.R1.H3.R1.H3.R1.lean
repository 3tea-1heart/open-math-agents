import OMAReductions.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H3_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H3_R1_H3_R1

/-- Products, short decompositions, abelian normal subgroups, and metabelian cases. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → (∀ s : S, orderOf (s : G) = 2) →
    (∃ a b c : S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (∀ t : S, t = a ∨ t = b ∨ t = c) ∧
      let x : G := a
      let y : G := b
      let z : G := c
      let H := Subgroup.zpowers x ⊔ Subgroup.zpowers z
      let R := Subgroup.zpowers (y*x)
      let M := commutator G
      ((H : Set G) * (R : Set G) = Set.univ ∨ z ∈ Subgroup.normalizer (R : Set G) ∨
      y ∈ Subgroup.normalizer (H : Set G) ∨
      (Disjoint H (Subgroup.zpowers (x*y)) ∧ H.index ≤ orderOf (x*y) + 1) ∨
      (∃ L : Subgroup G, L.Normal ∧ IsMulCommutative L ∧ x ∈ L) ∨
      IsMulCommutative M)) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    Nat.card S = 3 → (∀ s : S, orderOf (s : G) = 2) →
    Subgroup.closure S = ⊤ → ¬ Group.IsNilpotent G →
    (∀ a b : S, a ≠ b → ¬ (Commute (a : G) b ∨ ((a : G)*b)^3 = 1)) →
    (¬ ∃ a b c : S, a ≠ b ∧ a ≠ c ∧ (∀ t : S, t = a ∨ t = b ∨ t = c) ∧
        Group.IsNilpotent ↥(Subgroup.zpowers ((a : G)*b) ⊔ Subgroup.zpowers ((a : G)*c))) →
    (¬ ∃ l : List G, l.Nodup ∧ l.IsChain (fun x y => ∃ c ∈ S, y = c * x) ∧ ∀ x, x ∈ l) →
    (¬ ∃ a b c : S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (∀ t : S, t = a ∨ t = b ∨ t = c) ∧
      let x : G := a
      let y : G := b
      let z : G := c
      let H := Subgroup.zpowers x ⊔ Subgroup.zpowers z
      let R := Subgroup.zpowers (y*x)
      let M := commutator G
      ((H : Set G) * (R : Set G) = Set.univ ∨ z ∈ Subgroup.normalizer (R : Set G) ∨
      y ∈ Subgroup.normalizer (H : Set G) ∨
      (Disjoint H (Subgroup.zpowers (x*y)) ∧ H.index ≤ orderOf (x*y) + 1) ∨
      (∃ L : Subgroup G, L.Normal ∧ IsMulCommutative L ∧ x ∈ L) ∨
      IsMulCommutative M)) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro small hard G grp fin S hc vt three ord gen nilp long even path
  by_cases test : ∃ a b c : S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (∀ t : S, t = a ∨ t = b ∨ t = c) ∧
      let x : G := a
      let y : G := b
      let z : G := c
      let H := Subgroup.zpowers x ⊔ Subgroup.zpowers z
      let R := Subgroup.zpowers (y*x)
      let M := commutator G
      ((H : Set G) * (R : Set G) = Set.univ ∨ z ∈ Subgroup.normalizer (R : Set G) ∨
      y ∈ Subgroup.normalizer (H : Set G) ∨
      (Disjoint H (Subgroup.zpowers (x*y)) ∧ H.index ≤ orderOf (x*y) + 1) ∨
      (∃ L : Subgroup G, L.Normal ∧ IsMulCommutative L ∧ x ∈ L) ∨
      IsMulCommutative M)
  · exact small G S hc ord test
  exact hard G S hc vt three ord gen nilp long even path test

end OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H3_R1_H3_R1
end
