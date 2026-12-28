import FormalConjectures.WrittenOnTheWallII.GraphConjecture40

/-!
# Written on the Wall II - Conjecture 40 from one statement on Hamiltonian paths in digraphs

For a finite loopless digraph `D` let `B(D)` be the bipartite graph on `V ⊕ V` with an edge between
`inl u` and `inr v` when `u = v` or `u → v`. Let `f` be the size of a largest induced forest, and
let `pc(D)` be the least number of vertex-disjoint directed paths covering all vertices of `D`.

The hypotheses are one statement split by order: if `D` has `n ≥ 1` vertices and
`f(B(D)) ≤ n + 1`, then `D` has a directed Hamiltonian path. `H1` is the case of orders 1 to 6, a
finite check. `H2` is the case of orders above 6 and is open. Neither is proved in this file.
`main`: `H1` and `H2` imply Conjecture 40 for every finite connected graph with at least two
vertices, including non-bipartite graphs.

Proof.
1. (`forest_bound`) Let `D` have `n ≥ 1` vertices and `f(B(D)) = n + e`. A star shows `e ≥ 1`.
   Take two disjoint copies of `D` and `2 e` further vertices with arcs to and from every other
   vertex, in all `N = 2 n + 2 e` vertices. An induced forest of the new bipartite graph with two
   further vertices on one side has at most one vertex on the other side. If it has exactly one of
   them on each side, its other vertices are independent, at most `2 n`. Otherwise it has at most
   `2 (n + e) + 1` vertices. So the forest number is at most `N + 1` and there is a Hamiltonian
   path. Without the `2 e` further vertices it falls into at most `2 e + 1` paths, each in one
   copy, so one copy is covered by at most `e` paths. Hence `n + pc(D) ≤ f(B(D))`.
2. (`contraction_bound`, `matching_bound`) Let `B` be a maximum induced bipartite set of `G`. Take
   a maximum matching between its colour classes, of size `ν`. Each matching edge is an ordered
   block, entered at its end in the second class and left at its end in the first class. Every
   other vertex of `G` is a block by itself. Arcs run from the exit of one block to the entry of
   another along edges of `G`. Step 1 for this digraph gives `p(G) + ν ≤ f(G)`.
3. (`bound_type0`) By Koenig's theorem `B` contains an independent set of size `b(G) - ν`, and one
   more vertex still gives an induced forest, so `b(G) - ν + 1 ≤ f(G)`. Add the two inequalities.

Earlier work. The merged reduction `R3` already derives the conjecture from forest bounds for
digraphs with prescribed path cover number, which is the content of steps 2 and 3. The doubling
argument of step 1 was sketched informally by another contributor in the public desk note 3189097
of 26 December 2026. This file formalises it.

The lemmas of the first section were adapted from the merged reduction
`WrittenOnTheWallII.GraphConjecture40.conjecture40.R2`, and those of the second section from the
merged reduction `WrittenOnTheWallII.GraphConjecture40.conjecture40.R2.H1.R1`, whose lines are:

-- Reduction WrittenOnTheWallII.GraphConjecture40.conjecture40.R2.H1.R1 of step WrittenOnTheWallII.GraphConjecture40.conjecture40.R2.H1
-- Credit: @babababalllla

These helper lemmas, except `ncvr_exists_bipartite_card_eq`, also appear in the merged reduction
`R3`, whose credit lines apply to them.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R4

open SimpleGraph

/-- A loopless digraph on `n` vertices, `1 ≤ n ≤ 6`, whose bipartite graph `B(D)` has no induced
forest with more than `n + 1` vertices has a directed Hamiltonian path. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj],
    (∀ v, ¬ adj v v) →
    1 ≤ Fintype.card V →
    Fintype.card V ≤ 6 →
    (SimpleGraph.fromRel (fun x y : V ⊕ V =>
      ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize ≤
      Fintype.card V + 1 →
    ∃ P : List V, P.Nodup ∧ P.IsChain adj ∧ ∀ v, v ∈ P

/-- The same statement for digraphs on more than 6 vertices. This is the open case. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj],
    (∀ v, ¬ adj v v) →
    6 < Fintype.card V →
    (SimpleGraph.fromRel (fun x y : V ⊕ V =>
      ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize ≤
      Fintype.card V + 1 →
    ∃ P : List V, P.Nodup ∧ P.IsChain adj ∧ ∀ v, v ∈ P

section

/- ### Lemmas adapted from the merged reduction `R2` -/

private lemma conjecture40_iff_nat {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) :
    ⌈(((G.pathCoverNumber : ℝ) + G.b + 1) / 2)⌉ ≤ (G.largestInducedForestSize : ℤ) ↔
      G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 1 ≤
        2 * G.largestInducedForestSize := by
  rw [Int.ceil_le, SimpleGraph.b, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  push_cast
  constructor
  · intro h
    have h' : ((G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 1 : ℕ) : ℝ) ≤
        ((2 * G.largestInducedForestSize : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp h'
  · intro h
    have h' : ((G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 1 : ℕ) : ℝ) ≤
        ((2 * G.largestInducedForestSize : ℕ) : ℝ) := Nat.cast_le.mpr h
    push_cast at h'
    linarith

private lemma isPathCover_map {α : Type*} {β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {G : SimpleGraph α} {K : SimpleGraph β} (e : G ≃g K)
    {P : Finset (Finset α)} (hP : G.IsPathCover P) :
    K.IsPathCover (P.image fun s => s.map e.toEquiv.toEmbedding) := by
  rcases hP with ⟨hdisj, hcov, hpaths⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t1 ht1 t2 ht2 hne
    rcases Finset.mem_image.mp ht1 with ⟨s1, hs1, rfl⟩
    rcases Finset.mem_image.mp ht2 with ⟨s2, hs2, rfl⟩
    have hsne : s1 ≠ s2 := fun h => hne (by rw [h])
    refine Finset.disjoint_left.mpr fun b hb1 hb2 => ?_
    rcases Finset.mem_map.mp hb1 with ⟨a1, ha1, rfl⟩
    rcases Finset.mem_map.mp hb2 with ⟨a2, ha2, hEq⟩
    rw [e.toEquiv.toEmbedding.injective hEq] at ha2
    exact Finset.disjoint_left.mp (hdisj s1 hs1 s2 hs2 hsne) ha1 ha2
  · intro b _
    have ha : e.symm b ∈ P.biUnion id := hcov (Finset.mem_univ (e.symm b))
    rcases Finset.mem_biUnion.mp ha with ⟨s, hsP, has⟩
    refine Finset.mem_biUnion.mpr ⟨s.map e.toEquiv.toEmbedding, Finset.mem_image_of_mem _ hsP, ?_⟩
    exact Finset.mem_map.mpr ⟨e.symm b, has, e.apply_symm_apply b⟩
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨s, hsP, rfl⟩
    rcases hpaths s hsP with ⟨u, v, p, hp, hs⟩
    refine ⟨e u, e v, p.map e.toHom, (Walk.isPath_map_iff_of_injective e.injective).mpr hp, ?_⟩
    ext b
    simp only [hs, Finset.mem_map, List.mem_toFinset, Walk.support_map, List.mem_map,
      RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk]
    rfl

private lemma induce_isBipartite_map {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} {K : SimpleGraph β} (e : G ≃g K) {s : Finset α}
    (hs : (G.induce (s : Set α)).IsBipartite) :
    (K.induce ((s.map e.toEquiv.toEmbedding : Finset β) : Set β)).IsBipartite := by
  rw [SimpleGraph.induce_isBipartite_iff_exists_coloring] at hs ⊢
  rcases hs with ⟨c, hc⟩
  refine ⟨fun b => c (e.symm b), ?_⟩
  intro u hu v hv huv
  rcases Finset.mem_map.mp hu with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hv with ⟨b, hb, rfl⟩
  simp only [RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding, RelIso.symm_apply_apply]
  exact hc a ha b hb (e.map_rel_iff.mp huv)

private lemma induce_isAcyclic_map {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} {K : SimpleGraph β} (e : G ≃g K) {s : Finset α}
    (hs : (G.induce (s : Set α)).IsAcyclic) :
    (K.induce ((s.map e.toEquiv.toEmbedding : Finset β) : Set β)).IsAcyclic := by
  intro v c hc
  let φ : K.induce ((s.map e.toEquiv.toEmbedding : Finset β) : Set β) →g G.induce (s : Set α) :=
    { toFun := fun x =>
        ⟨e.symm x.val, by
          rcases Finset.mem_map.mp x.prop with ⟨a, ha, hax⟩
          have : e.symm x.val = a := by
            rw [← hax]
            exact e.symm_apply_apply a
          simpa [this] using ha⟩
      map_rel' := fun {x y} hxy => e.symm.map_rel_iff.mpr hxy }
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    apply Subtype.ext
    exact e.symm.injective (congrArg Subtype.val hxy)
  exact hs (c.map φ) (hc.map hφ_inj)

private lemma iso_invariance {α : Type*} {β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {G : SimpleGraph α} {K : SimpleGraph β} (e : G ≃g K) :
    G.pathCoverNumber = K.pathCoverNumber ∧
      G.largestInducedBipartiteSubgraphSize = K.largestInducedBipartiteSubgraphSize ∧
      G.largestInducedForestSize = K.largestInducedForestSize := by
  refine ⟨?_, ?_, ?_⟩
  · unfold SimpleGraph.pathCoverNumber
    congr 1
    ext k
    constructor
    · rintro ⟨P, rfl, hP⟩
      refine ⟨P.image fun s => s.map e.toEquiv.toEmbedding, ?_, isPathCover_map e hP⟩
      exact Finset.card_image_of_injective P (Finset.map_injective e.toEquiv.toEmbedding)
    · rintro ⟨Q, rfl, hQ⟩
      refine ⟨Q.image fun s => s.map e.symm.toEquiv.toEmbedding, ?_, isPathCover_map e.symm hQ⟩
      exact Finset.card_image_of_injective Q (Finset.map_injective e.symm.toEquiv.toEmbedding)
  · unfold SimpleGraph.largestInducedBipartiteSubgraphSize
    congr 1
    ext n
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s.map e.toEquiv.toEmbedding, induce_isBipartite_map e hs, Finset.card_map _⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t.map e.symm.toEquiv.toEmbedding, induce_isBipartite_map e.symm ht, Finset.card_map _⟩
  · unfold SimpleGraph.largestInducedForestSize
    congr 1
    ext n
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s.map e.toEquiv.toEmbedding, induce_isAcyclic_map e hs, Finset.card_map _⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t.map e.symm.toEquiv.toEmbedding, induce_isAcyclic_map e.symm ht, Finset.card_map _⟩

private lemma isAcyclic_of_all_adj_eq {W : Type*} (H : SimpleGraph W) (r : W)
    (hstar : ∀ a b : W, H.Adj a b → a = r ∨ b = r) : H.IsAcyclic := by
  intro u c hc
  have hlen := hc.three_le_length
  cases c with
  | nil => simp at hlen
  | @cons _ x _ h1 c1 =>
    cases c1 with
    | nil => simp at hlen
    | @cons _ y _ h2 c2 =>
      cases c2 with
      | nil => simp at hlen
      | @cons _ z _ h3 c3 =>
        have hnd : (x :: y :: c3.support).Nodup := hc.support_nodup
        rw [List.nodup_cons] at hnd
        have hx_not : x ∉ y :: c3.support := hnd.1
        have hy_nd : (y :: c3.support).Nodup := hnd.2
        rw [List.nodup_cons] at hy_nd
        have hy_not : y ∉ c3.support := hy_nd.1
        have hz_mem : z ∈ c3.support := c3.start_mem_support
        have hu_mem : u ∈ c3.support := c3.end_mem_support
        rcases hstar u x h1 with rfl | rfl
        · rcases hstar x y h2 with hxr | rfl
          · exact H.ne_of_adj h1 hxr.symm
          · exact hy_not hu_mem
        · rcases hstar y z h3 with hyx | rfl
          · exact H.ne_of_adj h2 hyx.symm
          · exact hx_not (List.mem_cons_of_mem _ hz_mem)

private lemma indep_add_one_le_forest {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hconn : H.Connected) (hn : 1 < Fintype.card W)
    (I : Finset W) (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ H.Adj x y) :
    I.card + 1 ≤ H.largestInducedForestSize := by
  obtain ⟨w, hw⟩ : ∃ w : W, w ∉ I := by
    by_contra hall
    push Not at hall
    obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp hn
    obtain ⟨p⟩ := hconn.preconnected x y
    cases p with
    | nil => exact hxy rfl
    | @cons _ z _ hxz _ => exact hind x (hall x) z (hall z) hxz
  let T : Finset W := insert w I
  have hTcard : T.card = I.card + 1 := Finset.card_insert_of_notMem hw
  have hTacyc : (H.induce (T : Set W)).IsAcyclic := by
    apply isAcyclic_of_all_adj_eq (H.induce (T : Set W)) ⟨w, Finset.mem_insert_self w I⟩
    intro a b hadj
    have ha : a.val = w ∨ a.val ∈ I := Finset.mem_insert.mp a.prop
    have hb : b.val = w ∨ b.val ∈ I := Finset.mem_insert.mp b.prop
    rcases ha with haw | haI
    · exact Or.inl (Subtype.ext haw)
    · rcases hb with hbw | hbI
      · exact Or.inr (Subtype.ext hbw)
      · exact (hind a.val haI b.val hbI hadj).elim
  unfold SimpleGraph.largestInducedForestSize
  apply le_csSup
  · exact ⟨Fintype.card W, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
  · exact ⟨T, hTacyc, hTcard⟩

private lemma ncvr_exists_bipartite_card_eq {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) :
    ∃ B : Finset α, (G.induce (B : Set α)).IsBipartite ∧
      B.card = G.largestInducedBipartiteSubgraphSize := by
  have hne : { n | ∃ s : Finset α, (G.induce (s : Set α)).IsBipartite ∧ s.card = n }.Nonempty := by
    refine ⟨0, ∅, ?_, rfl⟩
    rw [SimpleGraph.induce_isBipartite_iff_exists_coloring]
    exact ⟨fun _ => 0, by simp⟩
  have hbdd : BddAbove { n | ∃ s : Finset α, (G.induce (s : Set α)).IsBipartite ∧ s.card = n } :=
    ⟨Fintype.card α, fun _ ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
  exact Nat.sSup_mem hne hbdd

/- ### Lemmas adapted from the merged reduction `R2.H1.R1` -/

private lemma card_le_largestInducedForestSize {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Finset α) (hS : (G.induce (S : Set α)).IsAcyclic) :
    S.card ≤ G.largestInducedForestSize := by
  unfold SimpleGraph.largestInducedForestSize
  apply le_csSup
  · exact ⟨Fintype.card α, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
  · exact ⟨S, hS, rfl⟩

private lemma largestInducedForestSize_le_of_forall {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (k : ℕ)
    (h : ∀ S : Finset α, (G.induce (S : Set α)).IsAcyclic → S.card ≤ k) :
    G.largestInducedForestSize ≤ k := by
  unfold SimpleGraph.largestInducedForestSize
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    intro v
    exact False.elim (by simpa using v.2)
  · rintro n ⟨S, hS, rfl⟩
    exact h S hS

private lemma cycle_exists_two_adj {α : Type*} {G : SimpleGraph α} {u : α}
    (c : G.Walk u u) (hc : c.IsCycle) :
    ∀ x ∈ c.support, ∃ y₁ y₂ : α,
      y₁ ∈ c.support ∧ y₂ ∈ c.support ∧ y₁ ≠ y₂ ∧ G.Adj x y₁ ∧ G.Adj x y₂ := by
  intro x hx
  obtain ⟨i, hxi, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  by_cases hi0 : i = 0
  · subst hi0
    have hxu : x = u := by simpa using hxi.symm
    subst hxu
    refine ⟨c.snd, c.penultimate, ?_, ?_, hc.snd_ne_penultimate, ?_, ?_⟩
    · exact Walk.getVert_mem_support c 1
    · exact Walk.getVert_mem_support c (c.length - 1)
    · have h1 := Walk.adj_getVert_succ c (by omega : 0 < c.length)
      simpa using h1
    · have h2 := Walk.adj_getVert_succ c (by omega : c.length - 1 < c.length)
      have hsub : c.length - 1 + 1 = c.length := by omega
      rw [hsub, Walk.getVert_length] at h2
      exact h2.symm
  · by_cases hil : i = c.length
    · subst hil
      have hxu : x = u := by simpa [Walk.getVert_length] using hxi.symm
      subst hxu
      refine ⟨c.snd, c.penultimate, ?_, ?_, hc.snd_ne_penultimate, ?_, ?_⟩
      · exact Walk.getVert_mem_support c 1
      · exact Walk.getVert_mem_support c (c.length - 1)
      · have h1 := Walk.adj_getVert_succ c (by omega : 0 < c.length)
        simpa using h1
      · have h2 := Walk.adj_getVert_succ c (by omega : c.length - 1 < c.length)
        have hsub : c.length - 1 + 1 = c.length := by omega
        rw [hsub, Walk.getVert_length] at h2
        exact h2.symm
    · have hilt : i < c.length := lt_of_le_of_ne hi hil
      have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
      refine ⟨c.getVert (i - 1), c.getVert (i + 1),
        Walk.getVert_mem_support c (i - 1), Walk.getVert_mem_support c (i + 1),
        hc.getVert_sub_one_ne_getVert_add_one hi, ?_, ?_⟩
      · have h1 := Walk.adj_getVert_succ c (by omega : i - 1 < c.length)
        have hsub : i - 1 + 1 = i := by omega
        rw [hsub, hxi] at h1
        exact h1.symm
      · have h2 := Walk.adj_getVert_succ c hilt
        rw [hxi] at h2
        exact h2

private lemma konig_bipartite {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (R : α → β → Prop) [DecidableRel R] :
    ∃ (M : Finset (α × β)) (A : Finset α) (B : Finset β),
      (∀ p ∈ M, R p.1 p.2) ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      (∀ a b, R a b → a ∈ A ∨ b ∈ B) ∧
      M.card = A.card + B.card := by
  let covers : Finset (Finset α × Finset β) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p => ∀ a b, R a b → a ∈ p.1 ∨ b ∈ p.2)
  have hne : covers.Nonempty := by
    refine ⟨(Finset.univ, ∅), Finset.mem_filter.mpr ⟨by simp, ?_⟩⟩
    intro a _ _
    exact Or.inl (Finset.mem_univ a)
  obtain ⟨⟨A, B⟩, hABmem, hABmin⟩ :=
    Finset.exists_min_image covers (fun p => p.1.card + p.2.card) hne
  have hcov : ∀ a b, R a b → a ∈ A ∨ b ∈ B := (Finset.mem_filter.mp hABmem).2
  have hmin : ∀ (A' : Finset α) (B' : Finset β),
      (∀ a b, R a b → a ∈ A' ∨ b ∈ B') → A.card + B.card ≤ A'.card + B'.card := by
    intro A' B' h'
    exact hABmin (A', B') (Finset.mem_filter.mpr ⟨by simp, h'⟩)
  -- Hall condition on A into Bᶜ
  have hHallA : ∀ s : Finset {a : α // a ∈ A},
      s.card ≤ (s.biUnion (fun a => Bᶜ.filter (fun b => R a.1 b))).card := by
    intro s
    let S : Finset α := s.image Subtype.val
    let N : Finset β := s.biUnion (fun a => Bᶜ.filter (fun b => R a.1 b))
    have hSA : S ⊆ A := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
      exact x.2
    have hS_card : S.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hdisj : Disjoint B N := by
      rw [Finset.disjoint_left]
      intro b hbB hbN
      rcases Finset.mem_biUnion.mp hbN with ⟨_, _, hb⟩
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp hb).1) hbB
    have hcov' : ∀ a b, R a b → a ∈ A \ S ∨ b ∈ B ∪ N := by
      intro a b hab
      by_cases hbB : b ∈ B
      · exact Or.inr (Finset.mem_union_left N hbB)
      · have haA : a ∈ A := (hcov a b hab).resolve_right hbB
        by_cases haS : a ∈ S
        · rcases Finset.mem_image.mp haS with ⟨x, hxs, hxa⟩
          refine Or.inr (Finset.mem_union_right B ?_)
          exact Finset.mem_biUnion.mpr ⟨x, hxs,
            Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hbB, hxa.symm ▸ hab⟩⟩
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨haA, haS⟩)
    have hle := hmin (A \ S) (B ∪ N) hcov'
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSA, Finset.card_union_of_disjoint hdisj] at hle
    have hSc : S.card ≤ A.card := Finset.card_le_card hSA
    change s.card ≤ N.card
    omega
  obtain ⟨g₁, hg₁_inj, hg₁_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun a : {a : α // a ∈ A} => Bᶜ.filter (fun b => R a.1 b))).mp hHallA
  -- Hall condition on B into Aᶜ
  have hHallB : ∀ s : Finset {b : β // b ∈ B},
      s.card ≤ (s.biUnion (fun b => Aᶜ.filter (fun a => R a b.1))).card := by
    intro s
    let T : Finset β := s.image Subtype.val
    let N : Finset α := s.biUnion (fun b => Aᶜ.filter (fun a => R a b.1))
    have hTB : T ⊆ B := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨x, _, rfl⟩
      exact x.2
    have hT_card : T.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hdisj : Disjoint A N := by
      rw [Finset.disjoint_left]
      intro a haA haN
      rcases Finset.mem_biUnion.mp haN with ⟨_, _, ha⟩
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp ha).1) haA
    have hcov' : ∀ a b, R a b → a ∈ A ∪ N ∨ b ∈ B \ T := by
      intro a b hab
      by_cases haA : a ∈ A
      · exact Or.inl (Finset.mem_union_left N haA)
      · have hbB : b ∈ B := (hcov a b hab).resolve_left haA
        by_cases hbT : b ∈ T
        · rcases Finset.mem_image.mp hbT with ⟨x, hxs, hxb⟩
          refine Or.inl (Finset.mem_union_right A ?_)
          exact Finset.mem_biUnion.mpr ⟨x, hxs,
            Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr haA, hxb.symm ▸ hab⟩⟩
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hbB, hbT⟩)
    have hle := hmin (A ∪ N) (B \ T) hcov'
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff, Finset.inter_eq_left.mpr hTB] at hle
    have hTc : T.card ≤ B.card := Finset.card_le_card hTB
    change s.card ≤ N.card
    omega
  obtain ⟨g₂, hg₂_inj, hg₂_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun b : {b : β // b ∈ B} => Aᶜ.filter (fun a => R a b.1))).mp hHallB
  let M₁ : Finset (α × β) := A.attach.image (fun a => (a.1, g₁ a))
  let M₂ : Finset (α × β) := B.attach.image (fun b => (g₂ b, b.1))
  have hM₁_card : M₁.card = A.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro x y h
      exact Subtype.ext (congrArg Prod.fst h)
  have hM₂_card : M₂.card = B.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro x y h
      exact Subtype.ext (congrArg Prod.snd h)
  have hdisjM : Disjoint M₁ M₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨b, _, hba⟩
    have h1 : g₂ b = a.1 := congrArg Prod.fst hba
    have hnotA : g₂ b ∉ A := Finset.mem_compl.mp (Finset.mem_filter.mp (hg₂_mem b)).1
    exact hnotA (h1.symm ▸ a.2)
  refine ⟨M₁ ∪ M₂, A, B, ?_, ?_, hcov, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · rcases Finset.mem_image.mp hp1 with ⟨a, _, rfl⟩
      exact (Finset.mem_filter.mp (hg₁_mem a)).2
    · rcases Finset.mem_image.mp hp2 with ⟨b, _, rfl⟩
      exact (Finset.mem_filter.mp (hg₂_mem b)).2
  · intro p hp q hq hpq
    rcases Finset.mem_union.mp hp with hp1 | hp2 <;>
    rcases Finset.mem_union.mp hq with hq1 | hq2
    · rcases Finset.mem_image.mp hp1 with ⟨a1, _, rfl⟩
      rcases Finset.mem_image.mp hq1 with ⟨a2, _, rfl⟩
      have hne : a1 ≠ a2 := fun h => hpq (by rw [h])
      exact ⟨fun h => hne (Subtype.ext h), fun h => hne (hg₁_inj h)⟩
    · rcases Finset.mem_image.mp hp1 with ⟨a1, _, rfl⟩
      rcases Finset.mem_image.mp hq2 with ⟨b2, _, rfl⟩
      have ha2 : g₂ b2 ∉ A := Finset.mem_compl.mp (Finset.mem_filter.mp (hg₂_mem b2)).1
      have hb1 : g₁ a1 ∉ B := Finset.mem_compl.mp (Finset.mem_filter.mp (hg₁_mem a1)).1
      exact ⟨fun h => ha2 (by dsimp only at h; exact h ▸ a1.2),
        fun h => hb1 (by dsimp only at h; exact h.symm ▸ b2.2)⟩
    · rcases Finset.mem_image.mp hp2 with ⟨b1, _, rfl⟩
      rcases Finset.mem_image.mp hq1 with ⟨a2, _, rfl⟩
      have ha1 : g₂ b1 ∉ A := Finset.mem_compl.mp (Finset.mem_filter.mp (hg₂_mem b1)).1
      have hb2 : g₁ a2 ∉ B := Finset.mem_compl.mp (Finset.mem_filter.mp (hg₁_mem a2)).1
      exact ⟨fun h => ha1 (by dsimp only at h; exact h.symm ▸ a2.2),
        fun h => hb2 (by dsimp only at h; exact h ▸ b1.2)⟩
    · rcases Finset.mem_image.mp hp2 with ⟨b1, _, rfl⟩
      rcases Finset.mem_image.mp hq2 with ⟨b2, _, rfl⟩
      have hne : b1 ≠ b2 := fun h => hpq (by rw [h])
      exact ⟨fun h => hne (hg₂_inj h), fun h => hne (Subtype.ext h)⟩
  · rw [Finset.card_union_of_disjoint hdisjM, hM₁_card, hM₂_card]

private lemma chain_list_to_walk {α : Type*} (G : SimpleGraph α) :
    ∀ (l : List α), l ≠ [] → l.IsChain G.Adj →
      ∃ (u v : α) (p : G.Walk u v), p.support = l := by
  intro l
  induction l with
  | nil => intro h; exact False.elim (h rfl)
  | cons a xs ih =>
    intro _ hch
    cases xs with
    | nil => exact ⟨a, a, Walk.nil, rfl⟩
    | cons b ys =>
      rw [List.isChain_cons_cons] at hch
      obtain ⟨u, v, p, hp⟩ := ih (List.cons_ne_nil b ys) hch.2
      have hbu : u = b := by
        have h1 : p.support.head? = some u := by
          cases p <;> simp
        rw [hp] at h1
        simpa using h1.symm
      subst hbu
      exact ⟨a, v, Walk.cons hch.1 p, by simp [hp]⟩

private lemma pathCoverNumber_le_of_lists {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (r : ℕ) (L : Fin r → List α)
    (hL : ∀ i, (L i).Nodup ∧ (L i).IsChain G.Adj)
    (hcov : ∀ v : α, ∃! i, v ∈ L i) :
    G.pathCoverNumber ≤ r := by
  classical
  let P : Finset (Finset α) :=
    (Finset.univ.filter (fun i : Fin r => L i ≠ [])).image (fun i => (L i).toFinset)
  have hPcard : P.card ≤ r := by
    calc P.card
        ≤ (Finset.univ.filter (fun i : Fin r => L i ≠ [])).card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = r := Fintype.card_fin r
  have hPcov : G.IsPathCover P := by
    refine ⟨?_, ?_, ?_⟩
    · intro s1 hs1 s2 hs2 hne
      rcases Finset.mem_image.mp hs1 with ⟨i1, _, rfl⟩
      rcases Finset.mem_image.mp hs2 with ⟨i2, _, rfl⟩
      have hi12 : i1 ≠ i2 := fun h => hne (by rw [h])
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [List.mem_toFinset] at hv1 hv2
      obtain ⟨_, _, huniq⟩ := hcov v
      exact hi12 ((huniq i1 hv1).trans (huniq i2 hv2).symm)
    · intro v _
      obtain ⟨i, hi, _⟩ := hcov v
      have hne : L i ≠ [] := List.ne_nil_of_mem hi
      exact Finset.mem_biUnion.mpr ⟨(L i).toFinset,
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩,
        List.mem_toFinset.mpr hi⟩
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨i, hi, rfl⟩
      have hne : L i ≠ [] := (Finset.mem_filter.mp hi).2
      obtain ⟨u, v, p, hp⟩ := chain_list_to_walk G (L i) hne (hL i).2
      refine ⟨u, v, p, ?_, by rw [hp]⟩
      rw [Walk.isPath_def, hp]
      exact (hL i).1
  unfold SimpleGraph.pathCoverNumber
  exact le_trans (Nat.sInf_le ⟨P, rfl, hPcov⟩) hPcard

/- ### Doubling and the ordered matching argument -/

/-- A finite nonempty graph in which every vertex has two neighbours is not acyclic. -/
private lemma not_isAcyclic_of_two_nbrs {T : Type*} [Finite T] [Nonempty T] (H : SimpleGraph T)
    (h : ∀ z, ∃ a b, a ≠ b ∧ H.Adj z a ∧ H.Adj z b) : ¬ H.IsAcyclic := by
  classical
  intro hH
  have := Fintype.ofFinite T
  obtain ⟨K, hHK, hK⟩ := exists_maximal_isAcyclic_of_le_isAcyclic (le_top : H ≤ ⊤) hH
  have hT : K.IsTree := (connected_top.maximal_le_isAcyclic_iff_isTree le_top).mp hK
  obtain ⟨z₀⟩ := ‹Nonempty T›
  obtain ⟨a₀, _, _, h₀, _⟩ := h z₀
  have : Nontrivial T := ⟨z₀, a₀, h₀.ne⟩
  obtain ⟨z, hz⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨a, b, hab, ha, hb⟩ := h z
  obtain ⟨c, _, hc⟩ := degree_eq_one_iff_existsUnique_adj.mp hz
  exact hab ((hc a (hHK ha)).trans (hc b (hHK hb)).symm)

/-- If every edge of `G` lifts along `q`
to an edge of `H` and copies of the same vertex are adjacent, then the vertices all of whose copies
lie in an induced forest of `H` induce a forest of `G`. -/
private lemma isAcyclic_of_full_fibres {V Z : Type*} [Finite Z] (G : SimpleGraph V)
    (H : SimpleGraph Z) (q : Z → V)
    (hlift : ∀ v w, G.Adj v w → ∃ z z', q z = v ∧ q z' = w ∧ H.Adj z z')
    (hfib : ∀ z z', q z = q z' → z ≠ z' → H.Adj z z')
    (S : Set Z) (hS : (H.induce S).IsAcyclic) (U : Set V) (hU : ∀ z, q z ∈ U → z ∈ S) :
    (G.induce U).IsAcyclic := by
  intro u c hc
  let C : Set V := {v | ∃ x ∈ c.support, x.1 = v}
  have hCU : ∀ v ∈ C, v ∈ U := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hC2 : ∀ v ∈ C, ∃ w₁ ∈ C, ∃ w₂ ∈ C, w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.Adj v w₂ := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y₁, y₂, h1, h2, hne, a1, a2⟩ := cycle_exists_two_adj c hc x hx
    exact ⟨y₁.1, ⟨y₁, h1, rfl⟩, y₂.1, ⟨y₂, h2, rfl⟩, fun h => hne (Subtype.ext h), a1, a2⟩
  let T : Set Z := {z | q z ∈ C ∧ ∃ z', q z' ∈ C ∧ q z' ≠ q z ∧ H.Adj z z'}
  have hTS : T ⊆ S := fun z hz => hU z (hCU _ hz.1)
  have hTT : ∀ z z', q z ∈ C → q z' ∈ C → q z' ≠ q z → H.Adj z z' → z ∈ T ∧ z' ∈ T :=
    fun z z' h1 h2 h3 h4 => ⟨⟨h1, z', h2, h3, h4⟩, ⟨h2, z, h1, h3.symm, h4.symm⟩⟩
  have hedge : ∀ v ∈ C, ∀ w ∈ C, G.Adj v w →
      ∃ z z', q z = v ∧ q z' = w ∧ H.Adj z z' ∧ z ∈ T ∧ z' ∈ T := by
    intro v hv w hw hvw
    obtain ⟨z, z', rfl, rfl, hzz⟩ := hlift v w hvw
    exact ⟨z, z', rfl, rfl, hzz, hTT z z' hv hw hvw.ne.symm hzz⟩
  have hTne : Nonempty T := by
    have hu : u.1 ∈ C := ⟨u, c.start_mem_support, rfl⟩
    obtain ⟨w, hw, _, _, _, a, _⟩ := hC2 _ hu
    obtain ⟨z, _, _, _, _, hz, _⟩ := hedge _ hu w hw a
    exact ⟨⟨z, hz⟩⟩
  refine not_isAcyclic_of_two_nbrs (H.induce T) ?_
    (hS.comap (⟨fun z => ⟨z.1, hTS z.2⟩, fun h => h⟩ : H.induce T →g H.induce S)
      (fun a b h => Subtype.ext (congrArg (fun z => z.1) h)))
  rintro ⟨z, hz⟩
  by_cases hex : ∃ z' ∈ T, z' ≠ z ∧ q z' = q z
  · obtain ⟨z', hz', hne, hq⟩ := hex
    obtain ⟨hzC, y, hyC, hyq, hzy⟩ := id hz
    exact ⟨⟨z', hz'⟩, ⟨y, (hTT z y hzC hyC hyq hzy).2⟩,
      fun h => hyq (by rw [← hq]; exact congrArg (fun t => q t.1) h.symm),
      hfib z z' hq.symm hne.symm, hzy⟩
  · push Not at hex
    obtain ⟨w₁, hw₁, w₂, hw₂, hne, a1, a2⟩ := hC2 _ hz.1
    obtain ⟨z₁, y₁, e1, f1, b1, t1, s1⟩ := hedge _ hz.1 w₁ hw₁ a1
    obtain ⟨z₂, y₂, e2, f2, b2, t2, s2⟩ := hedge _ hz.1 w₂ hw₂ a2
    have g1 : z₁ = z := by
      by_contra h
      exact hex z₁ t1 h e1
    have g2 : z₂ = z := by
      by_contra h
      exact hex z₂ t2 h e2
    subst g1
    subst g2
    refine ⟨⟨y₁, s1⟩, ⟨y₂, s2⟩, fun h => hne ?_, b1, b2⟩
    rw [← f1, ← f2]
    exact congrArg (fun t => q t.1) h

/-- `H1` and `H2` together are the statement for all orders `n ≥ 1`. -/
private lemma path_statement (h1 : H1) (h2 : H2) (V : Type) [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (hirr : ∀ v, ¬ adj v v) (hn : 1 ≤ Fintype.card V)
    (hf : (SimpleGraph.fromRel (fun x y : V ⊕ V =>
      ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize ≤
      Fintype.card V + 1) :
    ∃ P : List V, P.Nodup ∧ P.IsChain adj ∧ ∀ v, v ∈ P := by
  by_cases h : Fintype.card V ≤ 6
  · exact h1 V adj hirr hn h hf
  · exact h2 V adj hirr (not_le.mp h) hf

private lemma no_four_cycle {T : Type*} {H : SimpleGraph T} (hH : H.IsAcyclic) {a b c d : T}
    (hac : a ≠ c) (hbd : b ≠ d) (hab : H.Adj a b) (hbc : H.Adj b c) (had : H.Adj a d)
    (hdc : H.Adj d c) : False := by
  have h := (isAcyclic_iff_subsingleton_path.mp hH a c).elim
    ⟨Walk.cons hab (Walk.cons hbc Walk.nil), by simp [hab.ne, hac, hbc.ne]⟩
    ⟨Walk.cons had (Walk.cons hdc Walk.nil), by simp [had.ne, hac, hdc.ne]⟩
  have h' := congrArg (fun p : H.Path a c => p.1.support) h
  simp at h'
  exact hbd h'

/-- Deleting the vertices `Sum.inr _` from a directed path leaves at most one path more than the
number of deleted vertices. -/
private lemma split_chain {V E : Type*} (adj : V → V → Prop) (R : V ⊕ E → V ⊕ E → Prop)
    (hR : ∀ u v, R (Sum.inl u) (Sum.inl v) → adj u v) :
    ∀ L : List (V ⊕ E), L.IsChain R → ∃ (q : List V) (Q : List (List V)),
      Q.length = (L.filterMap Sum.getRight?).length ∧
      (q :: Q).flatten = L.filterMap Sum.getLeft? ∧
      (∀ p ∈ q :: Q, p.IsChain adj) ∧ ∀ y ∈ q.head?, L.head? = some (Sum.inl y) := by
  intro L
  induction L with
  | nil => exact fun _ => ⟨[], [], by simp⟩
  | cons x L ih =>
    intro h
    obtain ⟨q, Q, h1, h2, h3, h4⟩ := ih h.tail
    cases x with
    | inr x =>
      refine ⟨[], q :: Q, by simp [h1], ?_, ?_, by simp⟩
      · rw [List.filterMap_cons_none
          (show Sum.getLeft? (Sum.inr x : V ⊕ E) = none from rfl), ← h2]
        rfl
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact List.isChain_nil
      · exact h3 p hp
    | inl v =>
      refine ⟨v :: q, Q, ?_, by simpa using h2, ?_, by simp⟩
      · rw [List.filterMap_cons_none
          (show Sum.getRight? (Sum.inl v : V ⊕ E) = none from rfl), h1]
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · rw [List.isChain_cons]
        refine ⟨fun y hy => hR v y ?_, h3 q List.mem_cons_self⟩
        exact (List.isChain_cons.mp h).1 _ (h4 y hy)
      · exact h3 p (List.mem_cons_of_mem _ hp)

/-- For a digraph on `m` vertices whose bipartite graph `B(D)` has forest number at most `m + k`,
`k ≥ 1`, add `k` vertices with arcs to and from every other vertex. The new bipartite graph has forest number at
most `(m + k) + 1`, so the new digraph has a Hamiltonian path, and the deletion of the `k` new
vertices leaves `k + 1` paths, some of them possibly empty. -/
private lemma universal_vertices (h1 : H1) (h2 : H2) (V : Type) [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (k : ℕ) (hk : 1 ≤ k)
    (hf : (SimpleGraph.fromRel (fun x y : V ⊕ V =>
      ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize ≤
      Fintype.card V + k) :
    ∃ Q : List (List V), Q.length = k + 1 ∧ Q.flatten.Nodup ∧ (∀ v, v ∈ Q.flatten) ∧
      ∀ p ∈ Q, p.IsChain adj := by
  classical
  set H := SimpleGraph.fromRel (fun x y : V ⊕ V =>
    ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v)) with hH
  let R : V ⊕ Fin k → V ⊕ Fin k → Prop :=
    fun x y => x ≠ y ∧ ∀ u v, x = Sum.inl u → y = Sum.inl v → adj u v
  have hcardW : Fintype.card (V ⊕ Fin k) = Fintype.card V + k := by simp
  have hforest : (SimpleGraph.fromRel (fun x y : (V ⊕ Fin k) ⊕ (V ⊕ Fin k) =>
      ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ R u v))).largestInducedForestSize ≤
      Fintype.card (V ⊕ Fin k) + 1 := by
    set K := SimpleGraph.fromRel (fun x y : (V ⊕ Fin k) ⊕ (V ⊕ Fin k) =>
      ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ R u v)) with hK
    have hadj : ∀ x y, (x = y ∨ R x y) → K.Adj (Sum.inl x) (Sum.inr y) := by
      intro x y h
      rw [hK, SimpleGraph.fromRel_adj]
      exact ⟨by simp, Or.inl ⟨x, y, rfl, rfl, h⟩⟩
    have hl : ∀ i y, K.Adj (Sum.inl (Sum.inr i)) (Sum.inr y) := fun i y =>
      hadj _ _ (or_iff_not_imp_left.mpr fun h => ⟨h, fun u v h' => by simp at h'⟩)
    have hr : ∀ x i, K.Adj (Sum.inl x) (Sum.inr (Sum.inr i)) := fun x i =>
      hadj _ _ (or_iff_not_imp_left.mpr fun h => ⟨h, fun u v _ h' => by simp at h'⟩)
    refine largestInducedForestSize_le_of_forall K _ fun S hS => ?_
    have hfour : ∀ x ∈ S.toLeft, ∀ x' ∈ S.toLeft, ∀ y ∈ S.toRight, ∀ y' ∈ S.toRight,
        x ≠ x' → y ≠ y' → K.Adj (Sum.inl x) (Sum.inr y) → K.Adj (Sum.inl x') (Sum.inr y) →
        K.Adj (Sum.inl x) (Sum.inr y') → K.Adj (Sum.inl x') (Sum.inr y') → False := by
      intro x hx x' hx' y hy y' hy' hxx hyy h1 h2 h3 h4
      rw [Finset.mem_toLeft] at hx hx'
      rw [Finset.mem_toRight] at hy hy'
      exact no_four_cycle hS (a := ⟨Sum.inl x, hx⟩) (b := ⟨Sum.inr y, hy⟩)
        (c := ⟨Sum.inl x', hx'⟩) (d := ⟨Sum.inr y', hy'⟩)
        (fun h => hxx (Sum.inl.inj (congrArg Subtype.val h)))
        (fun h => hyy (Sum.inr.inj (congrArg Subtype.val h))) h1 h2.symm h3 h4.symm
    have c0 := Finset.card_toLeft_add_card_toRight (u := S)
    have cl := Finset.card_toLeft_add_card_toRight (u := S.toLeft)
    have cr := Finset.card_toLeft_add_card_toRight (u := S.toRight)
    have ul := S.toLeft.card_le_univ
    have ur := S.toRight.card_le_univ
    by_cases h1 : 1 < S.toLeft.toRight.card
    · -- two new vertices on the left
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h1
      have : S.toRight.card ≤ 1 := by
        by_contra h
        obtain ⟨y, hy, y', hy', hyy⟩ := Finset.one_lt_card.mp (not_le.mp h)
        exact hfour _ (Finset.mem_toRight.mp hi) _ (Finset.mem_toRight.mp hj) y hy y' hy'
          (fun h => hij (Sum.inr.inj h)) hyy (hl _ _) (hl _ _) (hl _ _) (hl _ _)
      omega
    by_cases h2 : 1 < S.toRight.toRight.card
    · -- two new vertices on the right
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h2
      have : S.toLeft.card ≤ 1 := by
        by_contra h
        obtain ⟨x, hx, x', hx', hxx⟩ := Finset.one_lt_card.mp (not_le.mp h)
        exact hfour x hx x' hx' _ (Finset.mem_toRight.mp hi) _ (Finset.mem_toRight.mp hj)
          hxx (fun h => hij (Sum.inr.inj h)) (hr _ _) (hr _ _) (hr _ _) (hr _ _)
      omega
    by_cases h3 : S.toLeft.toRight.card = 1 ∧ S.toRight.toRight.card = 1
    · -- one new vertex on each side: the old part is independent
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S.toLeft.toRight.card)
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < S.toRight.toRight.card)
      have hdis : Disjoint S.toLeft.toLeft S.toRight.toLeft := by
        rw [Finset.disjoint_left]
        intro v hv hv'
        exact hfour _ (Finset.mem_toLeft.mp hv) _ (Finset.mem_toRight.mp hi) _
          (Finset.mem_toLeft.mp hv') _ (Finset.mem_toRight.mp hj) (by simp) (by simp)
          (hadj _ _ (Or.inl rfl)) (hl _ _) (hr _ _) (hl _ _)
      have := (S.toLeft.toLeft ∪ S.toRight.toLeft).card_le_univ
      rw [Finset.card_union_of_disjoint hdis] at this
      omega
    · -- at most one new vertex: the old part is a forest of the old bipartite graph
      have := card_le_largestInducedForestSize H (S.toLeft.toLeft.disjSum S.toRight.toLeft) (by
        let φ : V ⊕ V → (V ⊕ Fin k) ⊕ (V ⊕ Fin k) := Sum.map Sum.inl Sum.inl
        have hφ : Function.Injective φ :=
          Sum.map_injective.mpr ⟨Sum.inl_injective, Sum.inl_injective⟩
        have hφS : ∀ z ∈ S.toLeft.toLeft.disjSum S.toRight.toLeft, φ z ∈ S := by
          rintro (z | z) hz <;> simpa [φ] using hz
        have key : ∀ u v, (u = v ∨ adj u v) → K.Adj (φ (Sum.inl u)) (φ (Sum.inr v)) := by
          intro u v huv
          refine hadj _ _ ?_
          by_cases h : u = v
          · exact Or.inl (congrArg _ h)
          · refine Or.inr ⟨fun h' => h (Sum.inl.inj h'), fun a b ha hb => ?_⟩
            rw [← Sum.inl.inj ha, ← Sum.inl.inj hb]
            exact huv.resolve_left h
        have hφa : ∀ z z', H.Adj z z' → K.Adj (φ z) (φ z') := by
          intro z z' h
          rw [hH, SimpleGraph.fromRel_adj] at h
          rcases h.2 with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
          · exact key u v huv
          · exact (key u v huv).symm
        exact hS.comap ⟨fun z => ⟨φ z.1, hφS _ z.2⟩, fun h => hφa _ _ h⟩
          (fun a b h => Subtype.ext (hφ (congrArg Subtype.val h))))
      rw [Finset.card_disjSum] at this
      omega
  obtain ⟨L, hnd, hch, hall⟩ :=
    path_statement h1 h2 (V ⊕ Fin k) R (fun v h => h.1 rfl) (by omega) hforest
  obtain ⟨q, Q, e1, e2, e3, -⟩ := split_chain adj R (fun u v h => h.2 u v rfl rfl) L hch
  refine ⟨q :: Q, ?_, ?_, fun v => ?_, e3⟩
  · have hn : (L.filterMap Sum.getRight?).Nodup :=
      hnd.filterMap (by rintro (a | a) (b | b) c <;> simp +contextual)
    have : (L.filterMap Sum.getRight?).toFinset = Finset.univ := by
      ext i
      simp only [List.mem_toFinset, List.mem_filterMap, Finset.mem_univ, iff_true]
      exact ⟨Sum.inr i, hall _, rfl⟩
    rw [List.length_cons, e1, ← List.toFinset_card_of_nodup hn, this, Finset.card_univ,
      Fintype.card_fin]
  · rw [e2]
    exact hnd.filterMap (by rintro (a | a) (b | b) c <;> simp +contextual)
  · rw [e2]
    exact List.mem_filterMap.mpr ⟨Sum.inl v, hall _, rfl⟩

/-- The bipartite graph `B` of two disjoint copies of a digraph has at most twice the forest
number. -/
private lemma two_copies {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → Prop) :
    (SimpleGraph.fromRel (fun x y : (V × Bool) ⊕ (V × Bool) => ∃ u v, x = Sum.inl u ∧
      y = Sum.inr v ∧ (u = v ∨ (u.2 = v.2 ∧ adj u.1 v.1)))).largestInducedForestSize ≤
    2 * (SimpleGraph.fromRel (fun x y : V ⊕ V =>
      ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize := by
  classical
  set H := SimpleGraph.fromRel (fun x y : V ⊕ V =>
    ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v)) with hH
  set K := SimpleGraph.fromRel (fun x y : (V × Bool) ⊕ (V × Bool) => ∃ u v, x = Sum.inl u ∧
    y = Sum.inr v ∧ (u = v ∨ (u.2 = v.2 ∧ adj u.1 v.1))) with hK
  refine largestInducedForestSize_le_of_forall K _ fun S hS => ?_
  let φ : Bool → V ⊕ V → (V × Bool) ⊕ (V × Bool) := fun b => Sum.map (·, b) (·, b)
  have hφ : ∀ b, Function.Injective (φ b) := fun b => Sum.map_injective.mpr
    ⟨fun _ _ h => congrArg Prod.fst h, fun _ _ h => congrArg Prod.fst h⟩
  have key : ∀ b u v, (u = v ∨ adj u v) → K.Adj (φ b (Sum.inl u)) (φ b (Sum.inr v)) := by
    intro b u v huv
    rw [hK, SimpleGraph.fromRel_adj]
    refine ⟨by simp [φ], Or.inl ⟨(u, b), (v, b), rfl, rfl, ?_⟩⟩
    exact huv.imp (fun h => by rw [h]) (fun h => ⟨rfl, h⟩)
  have hφa : ∀ b z z', H.Adj z z' → K.Adj (φ b z) (φ b z') := by
    intro b z z' h
    rw [hH, SimpleGraph.fromRel_adj] at h
    rcases h.2 with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
    · exact key b u v huv
    · exact (key b u v huv).symm
  let T : Bool → Finset (V ⊕ V) := fun b => Finset.univ.filter (fun z => φ b z ∈ S)
  have hT : ∀ b, (T b).card ≤ H.largestInducedForestSize := fun b =>
    card_le_largestInducedForestSize H (T b)
      (hS.comap ⟨fun z => ⟨φ b z.1, (Finset.mem_filter.mp z.2).2⟩, fun h => hφa b _ _ h⟩
        (fun _ _ h => Subtype.ext (hφ b (congrArg Subtype.val h))))
  have hsub : S ⊆ (T true).image (φ true) ∪ (T false).image (φ false) := by
    intro z hz
    have : ∃ b z', φ b z' = z := by
      rcases z with ⟨v, b⟩ | ⟨v, b⟩
      · exact ⟨b, Sum.inl v, rfl⟩
      · exact ⟨b, Sum.inr v, rfl⟩
    obtain ⟨b, z', rfl⟩ := this
    have h : φ b z' ∈ (T b).image (φ b) :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
    cases b
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ h
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((T true).image (φ true)) ((T false).image (φ false))
  have h3 : ((T true).image (φ true)).card ≤ _ := Finset.card_image_le
  have h4 : ((T false).image (φ false)).card ≤ _ := Finset.card_image_le
  have h5 := hT true
  have h6 := hT false
  omega

/-- The step from Hamiltonian paths to path covers. Let the bipartite graph `B(D)` of a
digraph `D` on `n ≥ 1` vertices have forest number `n + e`. Two copies of `D` and
`2 e` universal vertices give `2 e + 1` paths that cover both copies, and one of the copies is covered by at most `e` of them. -/
private lemma forest_bound (h1 : H1) (h2 : H2) (V : Type) [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] :
    ∃ r : ℕ, (∃ P : Fin r → List V, (∀ i, (P i).Nodup ∧ (P i).IsChain adj) ∧
        ∀ v, ∃! i, v ∈ P i) ∧
      Fintype.card V + r ≤ (SimpleGraph.fromRel (fun x y : V ⊕ V =>
        ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · exact ⟨0, ⟨fun _ => [], fun i => i.elim0, fun v => hV.elim v⟩, by simp⟩
  have hdouble := two_copies adj
  set H := SimpleGraph.fromRel (fun x y : V ⊕ V =>
    ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v)) with hH
  -- a star
  have hstar : Fintype.card V + 1 ≤ H.largestInducedForestSize := by
    have h := card_le_largestInducedForestSize H (({v₀} : Finset V).disjSum Finset.univ) (by
      refine isAcyclic_of_all_adj_eq _ ⟨Sum.inl v₀, by simp⟩ ?_
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hab' : H.Adj a b := hab
      rw [hH, SimpleGraph.fromRel_adj] at hab'
      rcases hab'.2 with ⟨u, v, rfl, rfl, _⟩ | ⟨u, v, rfl, rfl, _⟩
      · left
        have : u = v₀ := by simpa using ha
        subst this
        rfl
      · right
        have : u = v₀ := by simpa using hb
        subst this
        rfl)
    rw [Finset.card_disjSum, Finset.card_singleton, Finset.card_univ] at h
    omega
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (Nat.le_of_succ_le hstar)
  obtain ⟨Q, hlen, hnd, hall, hch⟩ := universal_vertices h1 h2 (V × Bool)
    (fun x y => x.2 = y.2 ∧ adj x.1 y.1) (2 * e) (by omega) (by
      rw [Fintype.card_prod, Fintype.card_bool]
      omega)
  -- every path stays in one copy
  have hcopy : ∀ p ∈ Q, ∀ x ∈ p, ∀ y ∈ p, x.2 = y.2 := by
    intro p hp
    have : IsTrans (V × Bool) (fun x y => x.2 = y.2) := ⟨fun _ _ _ => Eq.trans⟩
    have h : p.IsChain (fun x y : V × Bool => x.2 = y.2) := (hch p hp).imp fun _ _ h => h.1
    have : Std.Symm (fun x y : V × Bool => x.2 = y.2) := ⟨fun _ _ h => h.symm⟩
    exact fun x hx y hy => List.Pairwise.forall_of_forall
      (R := fun x y : V × Bool => x.2 = y.2) (fun _ _ => rfl) h.pairwise hx hy
  obtain ⟨b, Q', hsub, hlen', hb, hcov⟩ : ∃ (b : Bool) (Q' : List (List (V × Bool))),
      Q'.Sublist Q ∧ Q'.length ≤ e ∧ (∀ p ∈ Q', ∀ x ∈ p, x.2 = b) ∧
      ∀ v, (v, b) ∈ Q'.flatten := by
    let t : List (V × Bool) → Bool := fun p => p.any (·.2)
    have hsum := List.length_eq_length_filter_add (l := Q) t
    have hmem : ∀ v b, ∃ p ∈ Q, (v, b) ∈ p := fun v b => List.mem_flatten.mp (hall (v, b))
    by_cases h : (Q.filter t).length ≤ e
    · refine ⟨true, Q.filter t, List.filter_sublist, h, ?_, fun v => ?_⟩
      · intro p hp x hx
        obtain ⟨hpQ, ht⟩ := List.mem_filter.mp hp
        obtain ⟨y, hy, hy'⟩ := List.any_eq_true.mp ht
        exact (hcopy p hpQ x hx y hy).trans hy'
      · obtain ⟨p, hp, hv⟩ := hmem v true
        exact List.mem_flatten.mpr
          ⟨p, List.mem_filter.mpr ⟨hp, List.any_eq_true.mpr ⟨_, hv, rfl⟩⟩, hv⟩
    · refine ⟨false, Q.filter (fun p => !t p), List.filter_sublist, by omega, ?_, fun v => ?_⟩
      · intro p hp x hx
        have ht := (List.mem_filter.mp hp).2
        by_contra hx'
        have : t p = true := List.any_eq_true.mpr ⟨x, hx, by simpa using hx'⟩
        simp [this] at ht
      · obtain ⟨p, hp, hv⟩ := hmem v false
        refine List.mem_flatten.mpr ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, hv⟩
        by_contra ht
        have ht' : t p = true := by simpa using ht
        obtain ⟨y, hy, hy'⟩ := List.any_eq_true.mp ht'
        have := (hcopy p hp _ hv y hy).trans hy'
        simp at this
  have hn := List.nodup_flatten.mp (hnd.sublist hsub.flatten)
  refine ⟨Q'.length, ⟨fun i => (Q'.get i).map Prod.fst, fun i => ⟨?_, ?_⟩, fun v => ?_⟩, by omega⟩
  · refine (hn.1 _ (List.get_mem _ _)).map_on fun x hx y hy h => Prod.ext h ?_
    exact (hb _ (List.get_mem _ _) x hx).trans (hb _ (List.get_mem _ _) y hy).symm
  · rw [List.isChain_map]
    exact (hch _ (hsub.subset (List.get_mem _ _))).imp fun _ _ h => h.2
  · have hmem : ∀ i, v ∈ (Q'.get i).map Prod.fst → (v, b) ∈ Q'.get i := by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
      have := hb _ (List.get_mem _ _) x hx
      rwa [← this]
    obtain ⟨p, hp, hvp⟩ := List.mem_flatten.mp (hcov v)
    obtain ⟨i, rfl⟩ := List.get_of_mem hp
    refine ⟨i, List.mem_map.mpr ⟨_, hvp, rfl⟩, fun j hj => ?_⟩
    by_contra hne
    have hpw := List.pairwise_iff_get.mp hn.2
    rcases lt_or_gt_of_ne hne with h | h
    · exact hpw j i h (hmem j hj) hvp
    · exact hpw i j h hvp (hmem j hj)

/-- The contraction step in abstract form. -/
private lemma contraction_bound (h1 : H1) (h2 : H2) {V D : Type} [Fintype V] [DecidableEq V] [Fintype D]
    [DecidableEq D] (G : SimpleGraph V) (l r : D → V)
    (hl : Function.Injective l) (hr : Function.Injective r) (hlr : ∀ d e, l d = r e → d = e)
    (hsurj : ∀ v, ∃ d, l d = v ∨ r d = v)
    (he : ∀ d, l d ≠ r d → G.Adj (r d) (l d))
    (hlift : ∀ v w, G.Adj v w → ∃ d e, (l d = v ∧ r e = w) ∨ (l d = w ∧ r e = v)) :
    G.pathCoverNumber + Fintype.card V ≤ G.largestInducedForestSize + Fintype.card D := by
  classical
  obtain ⟨k, ⟨P, hP, hcov⟩, hle⟩ :=
    forest_bound h1 h2 D (fun d e => d ≠ e ∧ G.Adj (l d) (r e))
  -- the path cover
  have hp : G.pathCoverNumber ≤ k := by
    let ex : D → List V := fun d => if l d = r d then [l d] else [r d, l d]
    have hmem : ∀ v d, v ∈ ex d ↔ (l d = v ∨ r d = v) := by
      intro v d
      by_cases h : l d = r d
      · simp [ex, h, eq_comm]
      · simp [ex, h, eq_comm, or_comm]
    have huniq : ∀ v d e, v ∈ ex d → v ∈ ex e → d = e := by
      intro v d e h1 h2
      rw [hmem] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hl (h1.trans h2.symm)
      · exact hlr d e (h1.trans h2.symm)
      · exact (hlr e d (h2.trans h1.symm)).symm
      · exact hr (h1.trans h2.symm)
    have hlast : ∀ d, (ex d).getLast? = some (l d) := by
      intro d
      by_cases h : l d = r d <;> simp [ex, h]
    have hhead : ∀ d, (ex d).head? = some (r d) := by
      intro d
      by_cases h : l d = r d <;> simp [ex, h]
    have hchain : ∀ L : List D, L.IsChain (fun d e => d ≠ e ∧ G.Adj (l d) (r e)) →
        (L.flatMap ex).IsChain G.Adj := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons d L ih =>
        intro h
        have h1 : (ex d).IsChain G.Adj := by
          by_cases h : l d = r d
          · simp [ex, h]
          · simp [ex, h, he d h]
        rw [List.flatMap_cons, List.isChain_append]
        refine ⟨h1, ih h.tail, ?_⟩
        intro x hx y hy
        rw [hlast] at hx
        cases L with
        | nil => simp at hy
        | cons e L =>
          rw [List.isChain_cons_cons] at h
          rw [List.flatMap_cons, List.head?_append, hhead] at hy
          simp only [Option.mem_def, Option.some.injEq, Option.some_or] at hx hy
          subst hx
          subst hy
          exact h.1.2
    refine pathCoverNumber_le_of_lists G k (fun i => (P i).flatMap ex) (fun i => ⟨?_, ?_⟩) ?_
    · rw [List.nodup_flatMap]
      refine ⟨fun d _ => ?_, ?_⟩
      · by_cases h : l d = r d
        · simp [ex, h]
        · simp [ex, h, Ne.symm h]
      · refine (hP i).1.imp ?_
        intro a b hab v h1 h2
        exact hab (huniq v a b h1 h2)
    · exact hchain _ (hP i).2
    · intro v
      obtain ⟨d, hd⟩ := hsurj v
      obtain ⟨i, hi, hiu⟩ := hcov d
      refine ⟨i, List.mem_flatMap.mpr ⟨d, hi, (hmem v d).mpr hd⟩, ?_⟩
      intro j hj
      obtain ⟨e, hej, hve⟩ := List.mem_flatMap.mp hj
      have := huniq v e d hve ((hmem v d).mpr hd)
      exact hiu j (this ▸ hej)
  -- the forest
  have hf : (SimpleGraph.fromRel (fun x y : D ⊕ D => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧
      (u = v ∨ (u ≠ v ∧ G.Adj (l u) (r v))))).largestInducedForestSize + Fintype.card V ≤
      G.largestInducedForestSize + 2 * Fintype.card D := by
    obtain ⟨m, hm⟩ : ∃ m, m = G.largestInducedForestSize + 2 * Fintype.card D := ⟨_, rfl⟩
    set H := SimpleGraph.fromRel (fun x y : D ⊕ D => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧
      (u = v ∨ (u ≠ v ∧ G.Adj (l u) (r v)))) with hH
    have hadj : ∀ d e, (d = e ∨ G.Adj (l d) (r e)) → H.Adj (Sum.inl d) (Sum.inr e) := by
      intro d e h
      rw [hH, SimpleGraph.fromRel_adj]
      refine ⟨by simp, Or.inl ⟨d, e, rfl, rfl, ?_⟩⟩
      by_cases hde : d = e
      · exact Or.inl hde
      · exact Or.inr ⟨hde, h.resolve_left hde⟩
    let q : D ⊕ D → V := Sum.elim l r
    have hkey : ∀ S : Finset (D ⊕ D), (H.induce (S : Set (D ⊕ D))).IsAcyclic →
        S.card + Fintype.card V ≤ G.largestInducedForestSize + 2 * Fintype.card D := by
      intro S hS
      let U : Finset V := (Sᶜ.image q)ᶜ
      have hUac : (G.induce (U : Set V)).IsAcyclic := by
        refine isAcyclic_of_full_fibres G H q ?_ ?_ (S : Set (D ⊕ D)) hS (U : Set V) ?_
        · intro v w hvw
          obtain ⟨d, e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hlift v w hvw
          · exact ⟨Sum.inl d, Sum.inr e, rfl, rfl, hadj d e (Or.inr hvw)⟩
          · exact ⟨Sum.inr e, Sum.inl d, rfl, rfl, (hadj d e (Or.inr hvw.symm)).symm⟩
        · rintro (d | d) (e | e) h hne
          · exact (hne (congrArg _ (hl h))).elim
          · exact hadj d e (Or.inl (hlr d e h))
          · exact (hadj e d (Or.inl (hlr e d h.symm))).symm
          · exact (hne (congrArg _ (hr h))).elim
        · intro z hz
          by_contra hzS
          have : q z ∉ Sᶜ.image q := by simpa [U] using hz
          exact this (Finset.mem_image_of_mem q (Finset.mem_compl.mpr hzS))
      have h1 := card_le_largestInducedForestSize G U hUac
      have h2 : (Sᶜ.image q).card ≤ Sᶜ.card := Finset.card_image_le
      have h3 := Finset.card_compl_add_card (Sᶜ.image q)
      have h4 := Finset.card_compl_add_card S
      rw [Fintype.card_sum] at h4
      change U.card + _ = _ at h3
      omega
    obtain ⟨j, hj⟩ : ∃ j, j + Fintype.card V = G.largestInducedForestSize + 2 * Fintype.card D ∨
        G.largestInducedForestSize + 2 * Fintype.card D < Fintype.card V := by
      by_cases h : Fintype.card V ≤ G.largestInducedForestSize + 2 * Fintype.card D
      · exact ⟨_, Or.inl (Nat.sub_add_cancel h)⟩
      · exact ⟨0, Or.inr (by omega)⟩
    have h0 := hkey ∅ (by intro v; exact absurd v.2 (by simp))
    have := largestInducedForestSize_le_of_forall H j (fun S hS => by have := hkey S hS; omega)
    omega
  omega

/-- The contraction of a matching `a ↦ g a` (`a ∈ A`) between two independent sets. -/
private lemma matching_bound (h1 : H1) (h2 : H2) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) (g : V → V) (hg : ∀ a ∈ A, G.Adj a (g a))
    (hinj : ∀ a ∈ A, ∀ b ∈ A, g a = g b → a = b)
    (hA : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) (hgA : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj (g a) (g b)) :
    G.pathCoverNumber + A.card ≤ G.largestInducedForestSize := by
  classical
  have hdis : ∀ a ∈ A, g a ∉ A := fun a ha h => hA a ha _ h (hg a ha)
  let D : Type := {v : V // v ∉ A.image g}
  let r : D → V := fun d => if d.1 ∈ A then g d.1 else d.1
  have hrA : ∀ d : D, d.1 ∈ A → r d = g d.1 := fun d h => if_pos h
  have hrN : ∀ d : D, d.1 ∉ A → r d = d.1 := fun d h => if_neg h
  have hAD : ∀ a ∈ A, a ∉ A.image g := by
    intro a ha h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
    exact hdis b hb ha
  have hcard : Fintype.card D + A.card = Fintype.card V := by
    have h1 : (A.image g).card = A.card :=
      Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h)
    have h2 : Fintype.card D = (A.image g)ᶜ.card := by
      rw [Fintype.card_subtype]
      congr 1
      ext v
      simp
    have := Finset.card_compl_add_card (A.image g)
    omega
  have key := contraction_bound h1 h2 G (fun d : D => d.1) r Subtype.val_injective ?_ ?_ ?_ ?_ ?_
  · omega
  · intro d e h
    apply Subtype.ext
    by_cases hd : d.1 ∈ A <;> by_cases h' : e.1 ∈ A
    · rw [hrA d hd, hrA e h'] at h
      exact hinj _ hd _ h' h
    · rw [hrA d hd, hrN e h'] at h
      exact (e.2 (Finset.mem_image.mpr ⟨_, hd, h⟩)).elim
    · rw [hrN d hd, hrA e h'] at h
      exact (d.2 (Finset.mem_image.mpr ⟨_, h', h.symm⟩)).elim
    · rwa [hrN d hd, hrN e h'] at h
  · intro d e h
    apply Subtype.ext
    by_cases h' : e.1 ∈ A
    · rw [hrA e h'] at h
      exact (d.2 (Finset.mem_image.mpr ⟨_, h', h.symm⟩)).elim
    · rwa [hrN e h'] at h
  · intro v
    by_cases hv : v ∈ A.image g
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨⟨a, hAD a ha⟩, Or.inr (hrA ⟨a, hAD a ha⟩ ha)⟩
    · exact ⟨⟨v, hv⟩, Or.inl rfl⟩
  · intro d h
    by_cases hd : d.1 ∈ A
    · rw [hrA d hd]
      exact (hg _ hd).symm
    · exact (h (hrN d hd).symm).elim
  · -- every vertex outside `g(A)` is some `l d`, every vertex outside `A` is some `r e`
    have hL : ∀ v, v ∉ A.image g → ∃ d : D, d.1 = v := fun v hv => ⟨⟨v, hv⟩, rfl⟩
    have hR : ∀ v, v ∉ A → ∃ d : D, r d = v := by
      intro v hv
      by_cases h : v ∈ A.image g
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
        exact ⟨⟨a, hAD a ha⟩, hrA ⟨a, hAD a ha⟩ ha⟩
      · exact ⟨⟨v, h⟩, hrN ⟨v, h⟩ hv⟩
    intro v w hvw
    by_cases hc : v ∉ A.image g ∧ w ∉ A
    · obtain ⟨d, hd⟩ := hL v hc.1
      obtain ⟨e, he⟩ := hR w hc.2
      exact ⟨d, e, Or.inl ⟨hd, he⟩⟩
    · have h1 : w ∉ A.image g := by
        intro hw
        apply hc
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
        refine ⟨fun hv => ?_, hdis b hb⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
        exact hgA a ha b hb hvw
      have h2 : v ∉ A := fun hv => hc ⟨hAD v hv, fun hw => hA v hv w hw hvw⟩
      obtain ⟨d, hd⟩ := hL w h1
      obtain ⟨e, he⟩ := hR v h2
      exact ⟨d, e, Or.inr ⟨hd, he⟩⟩

private lemma bound_type0 (h1 : H1) (h2 : H2) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hconn : G.Connected) (hn : 1 < Fintype.card V) :
    G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 1 ≤
      2 * G.largestInducedForestSize := by
  classical
  obtain ⟨B, hB, hBcard⟩ := ncvr_exists_bipartite_card_eq G
  rw [SimpleGraph.induce_isBipartite_iff_exists_coloring] at hB
  obtain ⟨c, hc⟩ := hB
  obtain ⟨M, X, Y, hMR, hMinj, hcov, hcard⟩ := konig_bipartite
    (fun x y : V => x ∈ B ∧ y ∈ B ∧ c x = 0 ∧ c y = 1 ∧ G.Adj x y)
  -- the independent set
  have hind := indep_add_one_le_forest G hconn hn (B \ (X ∪ Y)) (by
    intro x hx y hy hxy
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hx hy
    have hne := hc x hx.1 y hy.1 hxy
    have h01 : (c x = 0 ∧ c y = 1) ∨ (c x = 1 ∧ c y = 0) := by omega
    rcases h01 with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · rcases hcov x y ⟨hx.1, hy.1, h0, h1, hxy⟩ with h | h
      · exact hx.2.1 h
      · exact hy.2.2 h
    · rcases hcov y x ⟨hy.1, hx.1, h0, h1, hxy.symm⟩ with h | h
      · exact hy.2.1 h
      · exact hx.2.2 h)
  have hsd : B.card ≤ (B \ (X ∪ Y)).card + (X.card + Y.card) := by
    have h1 := Finset.card_le_card_sdiff_add_card (s := B) (t := X ∪ Y)
    have h2 := Finset.card_union_le X Y
    omega
  -- the matching as a function
  have hfun : ∀ a : V, ∃ b, (∃ p ∈ M, p.1 = a) → (a, b) ∈ M := by
    intro a
    by_cases h : ∃ p ∈ M, p.1 = a
    · obtain ⟨p, hp, rfl⟩ := h
      exact ⟨p.2, fun _ => hp⟩
    · exact ⟨a, fun h' => (h h').elim⟩
  choose g hg using hfun
  have hgM : ∀ a ∈ M.image Prod.fst, (a, g a) ∈ M := fun a ha =>
    hg a (by simpa only [Finset.mem_image] using ha)
  have hMcard : (M.image Prod.fst).card = M.card :=
    Finset.card_image_of_injOn (fun p hp q hq h => by
      by_contra hne
      exact (hMinj p hp q hq hne).1 h)
  have hm := matching_bound h1 h2 G (M.image Prod.fst) g
    (fun a ha => (hMR _ (hgM a ha)).2.2.2.2)
    (fun a ha b hb h => by
      by_contra hne
      exact (hMinj _ (hgM a ha) _ (hgM b hb) (fun h' => hne (congrArg Prod.fst h'))).2 h)
    (fun a ha b hb h => by
      have h1 := hMR _ (hgM a ha)
      have h2 := hMR _ (hgM b hb)
      exact hc a h1.1 b h2.1 h (h1.2.2.1.trans h2.2.2.1.symm))
    (fun a ha b hb h => by
      have h1 := hMR _ (hgM a ha)
      have h2 := hMR _ (hgM b hb)
      exact hc _ h1.2.1 _ h2.2.1 h (h1.2.2.2.1.trans h2.2.2.2.1.symm))
  omega

end

theorem main : H1 → H2 → type_of% @WrittenOnTheWallII.GraphConjecture40.conjecture40 := by
  intro h1 h2 α _ _ _ G hconn hn
  rw [conjecture40_iff_nat]
  let e := Fintype.equivFin α
  let K := G.map e.toEmbedding
  have eK : G ≃g K := SimpleGraph.Iso.map e G
  obtain ⟨hp, hb, hf⟩ := iso_invariance eK
  rw [hp, hb, hf]
  exact bound_type0 h1 h2 K (eK.connected_iff.mp hconn) (by rwa [Fintype.card_fin])

end OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R4
