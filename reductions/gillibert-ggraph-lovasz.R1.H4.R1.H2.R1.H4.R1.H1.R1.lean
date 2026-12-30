import OMAReductions.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
namespace OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H1_R1

/-- Subgroup transversals and Frattini restrictions. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G) (r : ℕ),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    (∀ s : S, orderOf (s : G) = r) → 3 ≤ Nat.card S → Nat.card S < 2 * r →
    ((∃ K : Subgroup G, (∃ p : ℕ, p.Prime ∧ IsPGroup p K) ∧
      ∀ a : S, ∀ x : G, ∃! k : K, x * (k : G)⁻¹ ∈ Subgroup.zpowers (a : G)) ∨
    (∃ (s : S) (p n : ℕ), p.Prime ∧ Nat.card (Cycles (s : G)) = p^n ∧ ¬ p ∣ r) ∨
    (Group.IsNilpotent G ∧ r.Prime ∧ ((∀ s ∈ S, Subgroup.closure (S \ {s}) ≠ ⊤) ∨
      ((∀ s : S, (s:G) ∉ frattini G) ∧
      (∀ b : S, ∀ X : Set S, X.Nonempty → b ∉ X → X.ncard + r ≤ Nat.card S →
       ¬∀ L : Subgroup G, (b:G) ∈ L → (∀ t ∈ X, (t:G) ∈ L) → L = ⊤))))) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

/-- Additional restrictions when the size of one part is a prime power. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G) (r : ℕ),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    (∀ s : S, orderOf (s : G) = r) → 3 ≤ Nat.card S → Nat.card S < 2 * r →
    (¬(∀ a : S, ∀ p n : ℕ, p.Prime → Nat.card (Cycles (a:G)) = p^n →
      (¬∃ m : ℕ, Nat.card S = p^m) ∧
      (Nat.card S ≤ p →
        (¬∀ u v : Vertex G S, ∃ f : gGraph G S ≃g gGraph G S, f u = v ∧
          ∀ x y, x.1 = y.1 ↔ (f x).1 = (f y).1) ∧
        (¬∀ s t : S, ∃ φ : MulAut G, ∀ x : G, (∃ i : ℕ, x ^ (p^i) = 1) →
          (x ∈ Subgroup.zpowers (s:G) ↔ φ x ∈ Subgroup.zpowers (t:G)))) ∧
      (Nat.card S = 3 → 3 ≤ p →
        (∀ x y u v : Vertex G S, (gGraph G S).Adj x y → (gGraph G S).Adj u v →
          ∃ f : gGraph G S ≃g gGraph G S, f x = u ∧ f y = v) ∧
        (r = p → ¬Group.IsSolvable (gGraph G S ≃g gGraph G S)) ∧
        (r.Prime → ∀ u v w : Vertex G S, (gGraph G S).Adj u v → (gGraph G S).Adj v w →
          (gGraph G S).Adj w u → ∃ x : G, Quotient.mk _ x = u.2 ∧ Quotient.mk _ x = v.2 ∧
          Quotient.mk _ x = w.2)) ∧
      (Nat.card S < p → r = p → Group.IsSolvable (gGraph G S ≃g gGraph G S) →
        ¬∀ u v w : Vertex G S, (gGraph G S).Adj u v → (gGraph G S).Adj v w →
          (gGraph G S).Adj w u → ∃ x : G, Quotient.mk _ x = u.2 ∧ Quotient.mk _ x = v.2 ∧
          Quotient.mk _ x = w.2))) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro first second G grp fin S r hc vt ord k size h
  exact h.elim (first G S r hc vt ord k size) (second G S r hc vt ord k size)

end OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H1_R1
end
