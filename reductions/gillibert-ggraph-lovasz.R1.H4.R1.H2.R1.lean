import OMAReductions.R_gillibert_ggraph_lovasz_R1_H4_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise

namespace OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1

/-- Large cliques or enough tags to connect the points and repair parity. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    Function.Injective (fun s : S => Subgroup.zpowers (s:G)) →
    (81 ≤ Nat.card S ∨ ∃ r : ℕ, 3 ≤ r ∧ (∀ s : S, orderOf (s:G) = r) ∧
      3*r ≤ 2*Nat.card S) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

/-- Collapse true or false twins. With exactly three distinct cyclic
subgroups one can quotient out all pairwise intersections at once. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) → 3 ≤ Nat.card S →
    (∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian) ∨
    (Function.Injective (fun s : S => Subgroup.zpowers (s : G)) ∧
      (∀ x, {y | (gGraph G S).neighborSet y = (gGraph G S).neighborSet x}.ncard < 3) ∧
      (Nat.card S = 3 → ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (T : Set Q),
        Nat.card T = 3 ∧
        (∀ a b : T, a ≠ b → Subgroup.zpowers (a : Q) ⊓ Subgroup.zpowers (b : Q) = ⊥) ∧
        Nonempty (gGraph G S ≃g gGraph Q T)))

/-- The order-two case consists of the line graphs of cubic Cayley graphs. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    Nat.card S = 3 → (∀ s : S, orderOf (s : G) = 2) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

/-- Remaining systems of distinct cyclic subgroups, of order at least three. -/
def H4 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G) (r : ℕ),
    3 ≤ r → 3 ≤ Nat.card S → Nat.card S < 81 → 2*Nat.card S < 3*r →
    (∀ s : S, orderOf (s : G) = r) → Subgroup.closure S = ⊤ →
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    Function.Injective (fun s : S => Subgroup.zpowers (s : G)) →
    (∀ x, {y | (gGraph G S).neighborSet y = (gGraph G S).neighborSet x}.ncard < 3) →
    (Nat.card S = 3 → ∀ a b : S, a ≠ b → Subgroup.zpowers (a : G) ⊓ Subgroup.zpowers (b : G) = ⊥) →
    (4 ≤ Nat.card S →
      (∀ v, 3 ≤ ((gGraph G S).neighborSet v).ncard) ∧
      (¬ ∃ K : Subgroup G, (∀ x ∈ K, ∀ y ∈ K, x*y = y*x) ∧
        ∀ s : S, ∀ x : G, ∃! k : K, x * (k : G)⁻¹ ∈ Subgroup.zpowers (s : G)) ∧
      (∃ x y : G, x*y ≠ y*x) ∧
      (∀ σ : Equiv.Perm S, σ.IsCycleOn Set.univ → ∀ b : S, ∃ s : S, s ≠ b ∧
        (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (σ s : G) : Set G) ≠
        (Subgroup.zpowers (σ s : G) : Set G) * (Subgroup.zpowers (s : G) : Set G))) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

theorem main : H1 → H2 → H3 → H4 → OMA.R_gillibert_ggraph_lovasz_R1_H4_R1.H2 := by
  intro wide twins inv other G grp fin S r k small ord gen hc vt low comp ne bad
  rcases twins G S hc vt k with solved|⟨inj,separate,quot⟩
  · exact solved
  by_cases large : 81 ≤ Nat.card S
  · exact wide G S hc vt inj (.inl large)
  by_cases plenty : 3 ≤ r ∧ 3*r ≤ 2*Nat.card S
  · exact wide G S hc vt inj (.inr ⟨r,plenty.1,ord,plenty.2⟩)
  by_cases three : Nat.card S = 3
  · obtain ⟨Q,gq,fq,T,card,trivial,⟨iso⟩⟩ := quot three
    have hc' := iso.connected_iff.mp hc
    have vt' : IsVertexTransitive (gGraph Q T) := by
      intro x y
      obtain ⟨φ,h⟩ := vt (iso.symm x) (iso.symm y)
      exact ⟨(iso.symm.trans φ).trans iso, by simpa using congrArg iso h⟩
    suffices ∃ (u v : Vertex Q T) (p : (gGraph Q T).Walk u v), p.IsHamiltonian by
      obtain ⟨u,v,p,hp⟩ := this
      exact ⟨iso.symm u,iso.symm v,p.map iso.symm.toHom,hp.map _ iso.symm.toEquiv.bijective⟩
    rcases twins Q T hc' vt' card.ge with solved|⟨inj',sep',_⟩
    · exact solved
    have : Nontrivial T := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a,b,ab⟩ := exists_pair_ne T
    let d := orderOf (a:Q)
    have hd (t : T) : orderOf (t : Q) = d := General.equal_orders vt' t a
    have pos : 0 < d := orderOf_pos _
    have n : d ≠ 1 := by
      intro e
      exact ab (Subtype.ext ((orderOf_eq_one_iff.mp ((hd a).trans e)).trans
        (orderOf_eq_one_iff.mp ((hd b).trans e)).symm))
    by_cases two : d = 2
    · exact inv Q T hc' vt' card (fun t => (hd t).trans two)
    exact other Q T d (by omega) card.ge (by omega) (by omega) hd (Core.generates hc')
      hc' vt' inj' sep' (fun _ => trivial) (by intro h; omega)
  exact other G S r (by omega) k (lt_of_not_ge large) (by omega) ord gen hc vt inj separate
    (fun h => (three h).elim) (fun _ => ⟨low,comp,ne,bad⟩)

end OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1
end
