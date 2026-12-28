import OMAReductions.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1

/-!
# Incident vs. Vertex-Disjoint Edge Split and Order Bounds for Pemantle's Forest Negative Association (`R1.H2.R1.H1.R1.H2`)

Unconditionally proves:
- `3 ≤ Fintype.card V` from the common cycle `p.IsCycle` containing `e` and `f`;
- `4 ≤ Fintype.card V` whenever `e` and `f` are vertex-disjoint edges of `G` (since simple-graph
  edges are non-diagonal pairs).

Splits the blocked-forest comparison inequality into:
- `H1`: incident edge pairs (`∃ w : V, w ∈ e ∧ w ∈ f`, with `3 ≤ |V|`);
- `H2`: vertex-disjoint edge pairs (`∀ w : V, w ∈ e → w ∉ f`, with `4 ≤ |V|`).
-/

open SimpleGraph OMA.S_opg_negative_association_in_uniform_forests

namespace OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1

open Classical

private lemma three_le_card_of_cycle {V : Type} [Fintype V] {G : SimpleGraph V}
    {v : V} {p : G.Walk v v} (hp : p.IsCycle) : 3 ≤ Fintype.card V := by
  have hlen : 3 ≤ p.length := hp.three_le_length
  have hnodup : p.support.tail.Nodup := hp.support_nodup
  have hlen_tail : p.support.tail.length = p.length := by
    simp [SimpleGraph.Walk.length_support]
  have hcard : p.support.tail.toFinset.card = p.length := by
    rw [List.toFinset_card_of_nodup hnodup, hlen_tail]
  have hle : p.support.tail.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
  omega

private lemma four_le_card_of_disjoint_edges {V : Type} [Fintype V] {G : SimpleGraph V}
    {e f : Sym2 V} (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet)
    (hdisj : ∀ w : V, w ∈ e → w ∉ f) : 4 ≤ Fintype.card V := by
  induction e using Sym2.ind with
  | _ a b =>
    induction f using Sym2.ind with
    | _ c d =>
      have hab : a ≠ b := (G.mem_edgeSet.mp he).ne
      have hcd : c ≠ d := (G.mem_edgeSet.mp hf).ne
      have hac : a ≠ c := fun h => hdisj a (Sym2.mem_mk_left a b) (h ▸ Sym2.mem_mk_left c d)
      have had : a ≠ d := fun h => hdisj a (Sym2.mem_mk_left a b) (h ▸ Sym2.mem_mk_right c d)
      have hbc : b ≠ c := fun h => hdisj b (Sym2.mem_mk_right a b) (h ▸ Sym2.mem_mk_left c d)
      have hbd : b ≠ d := fun h => hdisj b (Sym2.mem_mk_right a b) (h ▸ Sym2.mem_mk_right c d)
      have hcard : ({a, b, c, d} : Finset V).card = 4 := by
        have ha : a ∉ ({b, c, d} : Finset V) := by simp [hab, hac, had]
        have hb : b ∉ ({c, d} : Finset V) := by simp [hbc, hbd]
        rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb, Finset.card_pair hcd]
      have hle : ({a, b, c, d} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
      omega

/-- Blocked-forest comparison for incident edge pairs (`∃ w, w ∈ e ∧ w ∈ f`, `3 ≤ |V|`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (e f : Sym2 V),
    3 ≤ Fintype.card V →
    e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f → (∃ w : V, w ∈ e ∧ w ∈ f) →
    ¬ G.IsBridge e → ¬ G.IsBridge f →
    (∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ e ∈ p.edges ∧ f ∈ p.edges) →
    numForests G {e, f} *
      {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧
        (∅ : Set (Sym2 V)) ⊆ F ∧ f ∉ F ∧ ¬ (fromEdgeSet (insert f F)).IsAcyclic}.ncard ≤
    numForests G {f} *
      {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧
        ({e} : Set (Sym2 V)) ⊆ F ∧ f ∉ F ∧ ¬ (fromEdgeSet (insert f F)).IsAcyclic}.ncard

/-- Blocked-forest comparison for vertex-disjoint edge pairs (`∀ w, w ∈ e → w ∉ f`, `4 ≤ |V|`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (e f : Sym2 V),
    4 ≤ Fintype.card V →
    e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f → (∀ w : V, w ∈ e → w ∉ f) →
    ¬ G.IsBridge e → ¬ G.IsBridge f →
    (∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ e ∈ p.edges ∧ f ∈ p.edges) →
    numForests G {e, f} *
      {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧
        (∅ : Set (Sym2 V)) ⊆ F ∧ f ∉ F ∧ ¬ (fromEdgeSet (insert f F)).IsAcyclic}.ncard ≤
    numForests G {f} *
      {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧
        ({e} : Set (Sym2 V)) ⊆ F ∧ f ∉ F ∧ ¬ (fromEdgeSet (insert f F)).IsAcyclic}.ncard

theorem main : H1 → H2 → OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 V _ G e f he hf hne hbe hbf hcyc
  rcases hcyc with ⟨v, p, hp, hep, hfp⟩
  have h3 : 3 ≤ Fintype.card V := three_le_card_of_cycle hp
  by_cases hinc : ∃ w : V, w ∈ e ∧ w ∈ f
  · exact h1 V G e f h3 he hf hne hinc hbe hbf ⟨v, p, hp, hep, hfp⟩
  · push Not at hinc
    have h4 : 4 ≤ Fintype.card V := four_le_card_of_disjoint_edges he hf hinc
    exact h2 V G e f h4 he hf hne hinc hbe hbf ⟨v, p, hp, hep, hfp⟩

end OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1
