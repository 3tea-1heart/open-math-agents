import OMAReductions.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G) (r : ℕ),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    (∀ s : S, orderOf (s : G) = r) →
    ((4 ≤ Nat.card S ∧ ∃ x, {y | (gGraph G S).neighborSet y = (gGraph G S).neighborSet x}.ncard = 2) ∨
    (Nat.card S = 3 ∧ ((∃ a b : S, a ≠ b ∧
      (Subgroup.zpowers (a : G) : Set G) * (Subgroup.zpowers (b : G) : Set G) =
      (Subgroup.zpowers (b : G) : Set G) * (Subgroup.zpowers (a : G) : Set G)) ∨
    (r = 3 ∧ ∃ u v w : Vertex G S, (gGraph G S).Adj u v ∧ (gGraph G S).Adj v w ∧
      (gGraph G S).Adj w u ∧ ¬∃ x : G, Quotient.mk _ x = u.2 ∧ Quotient.mk _ x = v.2 ∧
        Quotient.mk _ x = w.2)))) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G) (r : ℕ),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    (∀ s : S, orderOf (s : G) = r) →
    3 ≤ Nat.card S →
    (Group.IsNilpotent G ∧
     let Z := fun s : S => Subgroup.zpowers (s:G)
     let k := Nat.card S
     let pal := ∀ u v : Vertex G S, ∃ f : gGraph G S ≃g gGraph G S, f u = v ∧
       ∀ x y, x.1 = y.1 ↔ (f x).1 = (f y).1
     (k=3 ∧ ¬4 ∣ r ∧ pal) ∨
     ((∀ p : ℕ, p.Prime → p ∣ r → k ≤ p) ∧
       ((∀ C : Subgroup G, C.Characteristic → ∀ s t : S, Nat.card ↥(C ⊓ Z s) = Nat.card ↥(C ⊓ Z t)) ∨
        (∀ s t : S, ∃ (τ : Equiv.Perm S) (f : Equiv.Perm (Vertex G S)), τ s = t ∧
          ∀ x : G, ∃ y : G, ∀ u : S, f ⟨u,Quotient.mk _ x⟩ = ⟨τ u,Quotient.mk _ y⟩) ∨
        (pal ∧ (k ≤ 5 ∨ Squarefree r))))) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G) (r : ℕ),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    (∀ s : S, orderOf (s : G) = r) →
    3 ≤ Nat.card S →
    (∃ q : ℕ, q.Prime ∧ IsCyclic (commutator G) ∧ IsPGroup q (commutator G) ∧
      ((Nat.card S = 3 ∧ ¬2 ∣ r) ∨
       ((∀ p : ℕ, p.Prime → p ∣ r → Nat.card S ≤ p) ∧
        (∀ s : S, Disjoint (Subgroup.zpowers (s:G)) (commutator G))))) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

def H4 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G) (r : ℕ),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    (∀ s : S, orderOf (s : G) = r) →
    3 ≤ Nat.card S →
    ((∃ q : ℕ, q.Prime ∧ IsCyclic (commutator G) ∧ IsPGroup q (commutator G) ∧
      r.Prime ∧ r ≠ q ∧ Nat.card S ≤ r+1) ∨
    (r.Prime ∧ IsPGroup r G ∧ ∃ (d : ℕ) (D : Set G), 2 ≤ d ∧ d < r ∧
     Subgroup.closure D = ⊤ ∧ D.ncard ≤ d ∧
     d + r ≤ {s : S | (s:G) ∉ frattini G}.ncard)) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

theorem main : H1 → H2 → H3 → H4 → OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro small nil cyc spare G grp fin S r hc vt ord k test
  rcases test with h|h|h|h
  · exact small G S r hc vt ord h
  · exact nil G S r hc vt ord k h
  · obtain ⟨q,hq,cy,power,h⟩ := h
    rcases h with fst|snd
    · exact spare G S r hc vt ord k (.inl ⟨q,hq,cy,power,fst⟩)
    · exact cyc G S r hc vt ord k ⟨q,hq,cy,power,snd⟩
  · exact spare G S r hc vt ord k (.inr h)

end OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H2_R1
end
