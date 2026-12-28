import OMAReductions.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
namespace OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H3_R1

/-- Two of the three colors give squares or hexagons in the Cayley graph. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → Nat.card S = 3 → (∀ s : S, orderOf (s : G) = 2) →
    ∀ a b : S, a ≠ b → (Commute (a : G) b ∨ ((a : G)*b)^3 = 1) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

/-- Lift a path through group elements, including the nilpotent case. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → (∀ s : S, orderOf (s : G) = 2) →
    (Group.IsNilpotent G ∨ (∃ a b c : S, a ≠ b ∧ a ≠ c ∧ (∀ t : S, t = a ∨ t = b ∨ t = c) ∧
        Group.IsNilpotent ↥(Subgroup.zpowers ((a : G)*b) ⊔ Subgroup.zpowers ((a : G)*c))) ∨ ∃ l : List G, l.Nodup ∧
      l.IsChain (fun x y => ∃ c ∈ S, y = c * x) ∧ ∀ x, x ∈ l) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

/-- A potential counterexample would also obstruct the Cayley path conjecture. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    Nat.card S = 3 → (∀ s : S, orderOf (s : G) = 2) →
    Subgroup.closure S = ⊤ → ¬ Group.IsNilpotent G →
    (∀ a b : S, a ≠ b → ¬ (Commute (a : G) b ∨ ((a : G)*b)^3 = 1)) →
    (¬ ∃ a b c : S, a ≠ b ∧ a ≠ c ∧ (∀ t : S, t = a ∨ t = b ∨ t = c) ∧
        Group.IsNilpotent ↥(Subgroup.zpowers ((a : G)*b) ⊔ Subgroup.zpowers ((a : G)*c))) →
    (¬ ∃ l : List G, l.Nodup ∧ l.IsChain (fun x y => ∃ c ∈ S, y = c * x) ∧ ∀ x, x ∈ l) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

theorem third {T : Type} [Finite T] (three : Nat.card T = 3) (a b : T) (ab : a ≠ b) :
    ∃ c : T, a ≠ c ∧ b ≠ c ∧ ∀ s : T, s = a ∨ s = b ∨ s = c := by
  let _ := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card] at three
  have pair : ({a,b} : Finset T).card = 2 := by simp [ab]
  have h : ∃ c : T, c ∉ ({a,b} : Finset T) := by
    by_contra! h
    have := Finset.card_le_card (show Finset.univ ⊆ ({a,b} : Finset T) from fun i _ => h i)
    rw [Finset.card_univ] at this
    omega
  obtain ⟨c,hc⟩ := h
  have all := Finset.eq_of_subset_of_card_le (Finset.subset_univ (insert c ({a,b} : Finset T)))
    (by rw [Finset.card_univ,Finset.card_insert_of_notMem hc,pair,three])
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hc
  refine ⟨c,Ne.symm hc.1,Ne.symm hc.2,?_⟩
  intro s
  have h := Finset.mem_univ s
  rw [← all] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  tauto

theorem main : H1 → H2 → H3 → OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1.H3 := by
  intro small cayley frontier G grp fin S hc vt three ord
  by_cases nilp : Group.IsNilpotent G
  · exact cayley G S hc ord (.inl nilp)
  by_cases even : ∃ a b c : S, a ≠ b ∧ a ≠ c ∧ (∀ t : S, t = a ∨ t = b ∨ t = c) ∧
        Group.IsNilpotent ↥(Subgroup.zpowers ((a : G)*b) ⊔ Subgroup.zpowers ((a : G)*c))
  · exact cayley G S hc ord (.inr (.inl even))
  by_cases path : ∃ l : List G, l.Nodup ∧ l.IsChain (fun x y => ∃ c ∈ S, y = c * x) ∧ ∀ x, x ∈ l
  · exact cayley G S hc ord (.inr (.inr path))
  by_cases long : ∀ a b : S, a ≠ b → ¬ (Commute (a : G) b ∨ ((a : G)*b)^3 = 1)
  · exact frontier G S hc vt three ord (Core.generates hc) nilp long even path
  push Not at long
  obtain ⟨a,b,ab,h⟩ := long
  exact small G S hc three ord a b ab h

end OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H3_R1
end
