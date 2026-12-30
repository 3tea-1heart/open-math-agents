import OMAReductions.R_opg_domination_in_cubic_graphs_R2_H2_R2
import Mathlib

-- Reduction opg-domination-in-cubic-graphs.R2.H2.R2.H1.R1 of step opg-domination-in-cubic-graphs.R2.H2.R2.H1
-- Credit: @minimumnz

namespace OMA.R_opg_domination_in_cubic_graphs_R2_H2_R2_H1_R1


-- Source: https://www.openproblemgarden.org/op/domination_in_cubic_graphs
-- We work only with the bipartite branch on at least eight vertices.
-- First remove every graph admitting a cheap cover by initial stars and walks.
-- For the remaining graphs, replace domination by the problem of grouping
-- vertices on a single side into pairs and triples with a common neighbor.
-- The cycle distinction follows the regime studied in https://doi.org/10.1002/jgt.70138
-- and no external domination theorem is assumed.

open OMA.S_opg_domination_in_cubic_graphs
open Finset

-- Credit: @Balllvin
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/opg-domination-in-cubic-graphs.R1.H2.R1.lean#L35-L95 (via LTS Wiki)
private theorem path_dom {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ (n : ℕ) (p : List V), p.length ≤ n → p.IsChain G.Adj →
      ∃ D : Finset V, (∀ v ∈ p, v ∈ D ∨ ∃ u ∈ D, G.Adj v u) ∧ D.card ≤ (p.length + 2) / 3 := by
  intro n
  induction n with
  | zero =>
    intro p hlen _
    have hp : p = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hp
    exact ⟨∅, by simp, by simp⟩
  | succ n ih =>
    intro p hlen hch
    match p with
    | [] =>
      exact ⟨∅, by simp, by simp⟩
    | [a] =>
      refine ⟨{a}, ?_, by simp⟩
      intro v hv
      simp only [List.mem_singleton] at hv
      subst hv
      exact Or.inl (Finset.mem_singleton_self _)
    | [a, b] =>
      have hab : G.Adj a b := by
        rw [List.isChain_cons_cons] at hch
        exact hch.1
      refine ⟨{a}, ?_, by simp⟩
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact Or.inl (Finset.mem_singleton_self _)
      · exact Or.inr ⟨a, Finset.mem_singleton_self _, hab.symm⟩
    | a :: b :: c :: rest =>
      rw [List.isChain_cons_cons] at hch
      have hab : G.Adj a b := hch.1
      have hch' := hch.2
      rw [List.isChain_cons_cons] at hch'
      have hbc : G.Adj b c := hch'.1
      have hrest : rest.IsChain G.Adj := by
        cases rest with
        | nil => exact List.IsChain.nil
        | cons d ds =>
          have hch'' := hch'.2
          rw [List.isChain_cons_cons] at hch''
          exact hch''.2
      have hrest_len : rest.length ≤ n := by
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨D', hD'_dom, hD'_card⟩ := ih rest hrest_len hrest
      refine ⟨insert b D', ?_, ?_⟩
      · intro v hv
        simp only [List.mem_cons] at hv
        rcases hv with rfl | rfl | rfl | hv
        · exact Or.inr ⟨b, Finset.mem_insert_self _ _, hab⟩
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr ⟨b, Finset.mem_insert_self _ _, hbc.symm⟩
        · rcases hD'_dom v hv with hmem | ⟨u, hu, hadj⟩
          · exact Or.inl (Finset.mem_insert_of_mem hmem)
          · exact Or.inr ⟨u, Finset.mem_insert_of_mem hu, hadj⟩
      · have hcard : (insert b D').card ≤ D'.card + 1 := Finset.card_insert_le b D'
        simp only [List.length_cons]
        omega

-- Credit: @Balllvin
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/opg-domination-in-cubic-graphs.R1.H2.R1.lean#L98-L125 (via LTS Wiki)
private theorem path_list_dom {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ ps : List (List V), (∀ p ∈ ps, p.IsChain G.Adj) →
      ∃ D : Finset V, (∀ p ∈ ps, ∀ v ∈ p, v ∈ D ∨ ∃ u ∈ D, G.Adj v u) ∧
        D.card ≤ (ps.map (fun p => (p.length + 2) / 3)).sum := by
  intro ps
  induction ps with
  | nil =>
    intro _
    exact ⟨∅, by simp, by simp⟩
  | cons p ps ih =>
    intro hps
    have hp : p.IsChain G.Adj := hps p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ ps, q.IsChain G.Adj := fun q hq => hps q (List.mem_cons_of_mem p hq)
    obtain ⟨Dp, hDp_dom, hDp_card⟩ := path_dom G p.length p le_rfl hp
    obtain ⟨Dps, hDps_dom, hDps_card⟩ := ih hrest
    refine ⟨Dp ∪ Dps, ?_, ?_⟩
    · intro q hq v hv
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · rcases hDp_dom v hv with hmem | ⟨u, hu, hadj⟩
        · exact Or.inl (Finset.mem_union_left _ hmem)
        · exact Or.inr ⟨u, Finset.mem_union_left _ hu, hadj⟩
      · rcases hDps_dom q hq v hv with hmem | ⟨u, hu, hadj⟩
        · exact Or.inl (Finset.mem_union_right _ hmem)
        · exact Or.inr ⟨u, Finset.mem_union_right _ hu, hadj⟩
    · have hu : (Dp ∪ Dps).card ≤ Dp.card + Dps.card := Finset.card_union_le Dp Dps
      simp only [List.map_cons, List.sum_cons]
      omega


-- An initial star costs one, regardless of how many neighbors it covers.
-- Only vertices left over after those stars have to lie on the walks.
private lemma star_walk {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (ps : List (List V)) (hch : ∀ p ∈ ps, p.IsChain G.Adj)
    (hcov : ∀ v : V, v ∉ S → (∀ u ∈ S, ¬ G.Adj v u) → ∃ p ∈ ps, v ∈ p) :
    ∃ D : Finset V, IsDominating G D ∧
      D.card ≤ S.card + (ps.map (fun p => (p.length + 2) / 3)).sum := by
  obtain ⟨A, ha, hb⟩ := path_list_dom G ps hch
  refine ⟨S ∪ A, ?_, (card_union_le _ _).trans (Nat.add_le_add le_rfl hb)⟩
  intro v
  by_cases hv : v ∈ S
  · exact Or.inl (mem_union_left _ hv)
  by_cases hn : ∃ u ∈ S, G.Adj v u
  · obtain ⟨u, hu, hc⟩ := hn
    exact Or.inr ⟨u, mem_union_left _ hu, hc⟩
  obtain ⟨p, hp, hvp⟩ := hcov v hv (fun u hu hc => hn ⟨u, hu, hc⟩)
  rcases ha p hp v hvp with hx | ⟨u, hu, hc⟩
  · exact Or.inl (mem_union_right _ hx)
  · exact Or.inr ⟨u, mem_union_right _ hu, hc⟩

-- Starting with X on the left, take all right vertices B missed by X.
-- Let U be the left vertices still missed.  Each group in P costs one
-- neighbor, and each vertex outside their union costs one singleton.
-- We count the union itself, so overlap never earns a double saving.
private lemma grouping {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (L X : Finset V) (b : ℕ)
    (hc :
      let B := Lᶜ.filter fun y => ∀ x ∈ X, ¬ G.Adj y x
      let U := (L \ X).filter fun x => ∀ y ∈ B, ¬ G.Adj x y
      ∃ P : Finset (Finset V),
        (∀ A ∈ P, A ⊆ U ∧ 2 ≤ A.card ∧ A.card ≤ 3 ∧
          ∃ y ∈ Lᶜ, ∀ x ∈ A, G.Adj x y) ∧
        X.card + B.card + U.card + P.card ≤ b + (P.biUnion id).card) :
    ∃ D : Finset V, IsDominating G D ∧ D.card ≤ b := by
  let B := Lᶜ.filter fun y => ∀ x ∈ X, ¬ G.Adj y x
  let U := (L \ X).filter fun x => ∀ y ∈ B, ¬ G.Adj x y
  obtain ⟨P, hp, hb⟩ := hc
  have hsub : P.biUnion id ⊆ U := biUnion_subset.mpr fun A hA => (hp A hA).1
  have hchoose : ∀ A ∈ P, ∃ y : V, ∀ x ∈ A, G.Adj x y := by
    intro A hA
    obtain ⟨y, _, hy⟩ := (hp A hA).2.2.2
    exact ⟨y, hy⟩
  choose! f hf using hchoose
  let T := U \ P.biUnion id
  let D := (X ∪ B) ∪ (P.image f ∪ T)
  have hX : X ⊆ D := fun _ hx => mem_union_left _ (mem_union_left _ hx)
  have hB : B ⊆ D := fun _ hy => mem_union_left _ (mem_union_right _ hy)
  refine ⟨D, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ L
    · by_cases hx : v ∈ X
      · exact Or.inl (hX hx)
      by_cases hn : ∃ y ∈ B, G.Adj v y
      · obtain ⟨y, hy, h⟩ := hn
        exact Or.inr ⟨y, hB hy, h⟩
      have hu : v ∈ U :=
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv, hx⟩, fun y hy h => hn ⟨y, hy, h⟩⟩
      by_cases hm : v ∈ P.biUnion id
      · obtain ⟨A, ha, hmem⟩ := mem_biUnion.mp hm
        exact Or.inr ⟨f A, mem_union_right _ (mem_union_left _ (mem_image_of_mem f ha)),
          hf A ha v hmem⟩
      exact Or.inl (mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hu, hm⟩)))
    · by_cases hn : ∃ x ∈ X, G.Adj v x
      · obtain ⟨x, hx, h⟩ := hn
        exact Or.inr ⟨x, hX hx, h⟩
      exact Or.inl (hB (mem_filter.mpr ⟨mem_compl.mpr hv, fun x hx h => hn ⟨x, hx, h⟩⟩))
  · have hcard : D.card ≤ X.card + B.card + (P.card + T.card) :=
      (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _)
        ((card_union_le _ _).trans (Nat.add_le_add card_image_le le_rfl)))
    have hcount : T.card + (P.biUnion id).card = U.card :=
      card_sdiff_add_card_eq_card hsub
    change X.card + B.card + U.card + P.card ≤ b + (P.biUnion id).card at hb
    omega

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 → 8 ≤ Fintype.card V → Even (Fintype.card V) →
    (∀ S : Finset V, 4 * S.card ≤ Fintype.card V →
      ∀ ps : List (List V), (∀ p ∈ ps, p.IsChain G.Adj) →
        (∀ v : V, v ∉ S → (∀ u ∈ S, ¬ G.Adj v u) → ∃ p ∈ ps, v ∈ p) →
        (Fintype.card V + 2) / 3 < S.card + (ps.map (fun p => (p.length + 2) / 3)).sum) →
    ¬ (∃ v : V, ∃ w : G.Walk v v, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)) →
    ∀ c : G.Coloring (Fin 2),
    let L := univ.filter fun v => c v = 0
    ∃ X : Finset V, X ⊆ L ∧
      let B := Lᶜ.filter fun y => ∀ x ∈ X, ¬ G.Adj y x
      let U := (L \ X).filter fun x => ∀ y ∈ B, ¬ G.Adj x y
      ∃ P : Finset (Finset V),
        (∀ A ∈ P, A ⊆ U ∧ 2 ≤ A.card ∧ A.card ≤ 3 ∧
          ∃ y ∈ Lᶜ, ∀ x ∈ A, G.Adj x y) ∧
        X.card + B.card + U.card + P.card ≤
          (Fintype.card V + 2) / 3 + (P.biUnion id).card

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 → 8 ≤ Fintype.card V → Even (Fintype.card V) →
    (∀ S : Finset V, 4 * S.card ≤ Fintype.card V →
      ∀ ps : List (List V), (∀ p ∈ ps, p.IsChain G.Adj) →
        (∀ v : V, v ∉ S → (∀ u ∈ S, ¬ G.Adj v u) → ∃ p ∈ ps, v ∈ p) →
        (Fintype.card V + 2) / 3 < S.card + (ps.map (fun p => (p.length + 2) / 3)).sum) →
    (∃ v : V, ∃ w : G.Walk v v, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)) →
    ∀ c : G.Coloring (Fin 2),
    let L := univ.filter fun v => c v = 0
    ∃ X : Finset V, X ⊆ L ∧
      let B := Lᶜ.filter fun y => ∀ x ∈ X, ¬ G.Adj y x
      let U := (L \ X).filter fun x => ∀ y ∈ B, ¬ G.Adj x y
      ∃ P : Finset (Finset V),
        (∀ A ∈ P, A ⊆ U ∧ 2 ≤ A.card ∧ A.card ≤ 3 ∧
          ∃ y ∈ Lᶜ, ∀ x ∈ A, G.Adj x y) ∧
        X.card + B.card + U.card + P.card ≤
          (Fintype.card V + 2) / 3 + (P.biUnion id).card

theorem main : H1 → H2 → OMA.R_opg_domination_in_cubic_graphs_R2_H2_R2.H1 := by
  intro h₁ h₂ V _ _ G _ hreg hcon hn he hcol
  obtain ⟨c⟩ := hcol
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases hc : ∀ S : Finset V, 4 * S.card ≤ Fintype.card V →
      ∀ ps : List (List V), (∀ p ∈ ps, p.IsChain G.Adj) →
        (∀ v : V, v ∉ S → (∀ u ∈ S, ¬ G.Adj v u) → ∃ p ∈ ps, v ∈ p) →
        (Fintype.card V + 2) / 3 < S.card + (ps.map (fun p => (p.length + 2) / 3)).sum
  · by_cases hw : ∃ v : V, ∃ w : G.Walk v v, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8)
    · obtain ⟨X, _, hx⟩ := h₂ V G hreg hcon hn he hc hw c
      exact grouping G (univ.filter fun v => c v = 0) X _ hx
    · obtain ⟨X, _, hx⟩ := h₁ V G hreg hcon hn he hc hw c
      exact grouping G (univ.filter fun v => c v = 0) X _ hx
  · push Not at hc
    obtain ⟨S, _, ps, hp, hv, hb⟩ := hc
    obtain ⟨D, hd, hcard⟩ := star_walk G S ps hp hv
    exact ⟨D, hd, hcard.trans hb⟩

end OMA.R_opg_domination_in_cubic_graphs_R2_H2_R2_H1_R1
