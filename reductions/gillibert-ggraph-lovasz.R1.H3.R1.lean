import OMAReductions.R_gillibert_ggraph_lovasz_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise

namespace OMA.R_gillibert_ggraph_lovasz_R1_H3_R1

/-- On removing the common subgroup the underlying graph is unchanged.
The hypothesis on distinct subgroups prevents the two labels from coalescing. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → ∀ s t : S, (∀ a : S, a = s ∨ a = t) →
    Subgroup.zpowers (s : G) ≠ Subgroup.zpowers (t : G) →
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (T : Set Q) (u v : T),
      u ≠ v ∧ (∀ a : T, a = u ∨ a = v) ∧
      Subgroup.zpowers (u : Q) ⊓ Subgroup.zpowers (v : Q) = ⊥ ∧
      Nonempty (gGraph G S ≃g gGraph Q T)

/-- Cases from group structure, part sizes or short cubic relations. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    ∀ s t : S, s ≠ t → (∀ a : S, a = s ∨ a = t) →
    (Group.IsNilpotent G ∨
    (∃ p n : ℕ, p.Prime ∧ (Nat.card (Cycles (s : G)) = p^n ∨
      (Nat.card (Cycles (s : G)) = 2*p^n ∧ ¬ p ∣ orderOf (s : G)))) ∨
    ((∃ K : Subgroup G, (∀ x ∈ K, ∀ y ∈ K, x*y = y*x) ∧
      ∀ a : S, ∀ x : G, ∃! k : K, x * (k : G)⁻¹ ∈ Subgroup.zpowers (a : G)) ∨
    (orderOf (s : G) = 3 ∧ ((gGraph G S).egirth < 8 ∨
      ∃ a b : G, Subgroup.zpowers (s : G) = Subgroup.zpowers a ∧
      Subgroup.zpowers (t : G) = Subgroup.zpowers b ∧ a^3 = 1 ∧ b^3 = 1 ∧
      a⁻¹*b ∈ Subgroup.normalizer (Subgroup.zpowers (a*b⁻¹) : Set G))))) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

/-- The order-three case at girth at least eight. -/
def H3 : Prop :=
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
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

/-- Higher order generators with trivial intersection. -/
def H4 : Prop :=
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
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

theorem solve_pair (easy : H2) (cubic : H3) (high : H4)
    {G : Type} [Group G] [Finite G] {S : Set G} (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (s t : S)
    (ne : s ≠ t) (all : ∀ a : S, a = s ∨ a = t)
    (disj : Subgroup.zpowers (s : G) ⊓ Subgroup.zpowers (t : G) = ⊥) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  by_cases special : Group.IsNilpotent G ∨
    (∃ p n : ℕ, p.Prime ∧ (Nat.card (Cycles (s : G)) = p^n ∨
      (Nat.card (Cycles (s : G)) = 2*p^n ∧ ¬ p ∣ orderOf (s : G))))
  · exact easy G S hc vt s t ne all (by rcases special with h|h; exact .inl h; exact .inr (.inl h))
  by_cases small : orderOf (s : G) ≤ 2
  · exact Two.path_of_two_involutions hc vt s t all small
  by_cases perm : (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (t : G) : Set G) =
      (Subgroup.zpowers (t : G) : Set G) * (Subgroup.zpowers (s : G) : Set G)
  · exact Core.path_of_two_permuting hc vt s t ne all perm.symm
  by_cases cyc : ∃ h ∈ (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (t : G) : Set G),
      ∀ u : S, ∀ x : G, ∃ i : ℕ, x * (h^i)⁻¹ ∈ Subgroup.zpowers (u : G)
  · obtain ⟨h,hh,cover⟩ := cyc
    apply Two.path_of_cyclic vt s t ne all h hh
    intro u x
    obtain ⟨i,hi⟩ := cover u x
    exact ⟨i,(point_eq _ _ _).mpr hi⟩
  by_cases comp : ∃ K : Subgroup G, (∀ x ∈ K, ∀ y ∈ K, x*y = y*x) ∧
      ∀ a : S, ∀ x : G, ∃! k : K, x * (k : G)⁻¹ ∈ Subgroup.zpowers (a : G)
  · exact easy G S hc vt s t ne all (.inr (.inr (.inl comp)))
  have gen := Core.generates hc
  have eq := General.equal_orders vt s t
  by_cases big : 3 < orderOf (s : G)
  · exact high G S hc vt s t ne all disj special gen big eq perm cyc comp
  have three : orderOf (s : G) = 3 := by omega
  by_cases h : (gGraph G S).egirth < 8 ∨
      ∃ a b : G, Subgroup.zpowers (s : G) = Subgroup.zpowers a ∧
      Subgroup.zpowers (t : G) = Subgroup.zpowers b ∧ a^3 = 1 ∧ b^3 = 1 ∧
      a⁻¹*b ∈ Subgroup.normalizer (Subgroup.zpowers (a*b⁻¹) : Set G)
  · exact easy G S hc vt s t ne all (.inr (.inr (.inr ⟨three,h⟩)))
  exact cubic G S hc vt s t ne all disj special gen three (eq.symm.trans three)
    (le_of_not_gt (not_or.mp h).1) (not_or.mp h).2 cyc comp

theorem main : H1 → H2 → H3 → H4 → OMA.R_gillibert_ggraph_lovasz_R1.H3 := by
  intro quotient easy cubic high G grp fin S s t _ all hc vt _ _ _ _ perm _ _
  have distinct : Subgroup.zpowers (s : G) ≠ Subgroup.zpowers (t : G) :=
    fun e => perm (by rw [e])
  obtain ⟨Q,gq,fq,T,u,v,ne,pair,disj,⟨iso⟩⟩ := quotient G S hc s t all distinct
  have vt' : IsVertexTransitive (gGraph Q T) := by
    intro x y
    obtain ⟨φ,h⟩ := vt (iso.symm x) (iso.symm y)
    exact ⟨(iso.symm.trans φ).trans iso, by simpa using congrArg iso h⟩
  obtain ⟨x,y,p,hp⟩ := solve_pair easy cubic high (iso.connected_iff.mp hc) vt' u v ne pair disj
  exact ⟨iso.symm x,iso.symm y,p.map iso.symm.toHom,hp.map _ iso.symm.toEquiv.bijective⟩

end OMA.R_gillibert_ggraph_lovasz_R1_H3_R1
end
