import OMAReductions.R_ReconstructionConjecture_edge_reconstruction_conjecture_R2

/-
# Harary's degree-multiset reconstruction, stars, regular graphs, and connectivity split

This reduction advances the sparse-half core
`OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R2.H2` of Harary's edge
reconstruction conjecture (for finite simple graphs with `4 ≤ |E(G)|` and
`2 |E(G)| ≤ C(|V|, 2)`):

1. **Edge count and vertex count**: `EdgeHypomorphic G H` implies `|E(G)| = |E(H)|` and
   `|V(G)| = |V(H)|`.
2. **Degree-multiset reconstruction**: For every `d : ℕ`, let
   `N_G(d) = #{v ∈ V | deg_G(v) = d}` and `D_G(d) = ∑_{e ∈ E(G)} N_{G - e}(d)`.
   Double counting yields the exact triangular recurrence
   `D_G(d) = (|E(G)| - d) * N_G(d) + (d + 1) * N_G(d + 1)`.
   When `4 ≤ |E(G)|`, `N_G(m) ≤ 1` and handshaking forces `N_G(m - 1) < m` whenever
   `N_G(m) = 0`, so `N_G(m) = 1 ↔ m ≤ D_G(m - 1)`. Downward induction then proves
   `∀ d, N_G(d) = N_H(d)`.
3. **Regular graphs**: Every `d`-regular graph with `4 ≤ |E(G)|` is edge-reconstructible.
   Any isomorphism `φ : G - e ≃g H - e'` sends the unique two vertices of degree `d - 1`
   in `G - e` to those in `H - e'`, hence preserves the deleted edge and extends directly to
   `G ≃g H`.
4. **Star graphs**: Every graph with a vertex of degree `|E(G)|` (a star plus isolated
   vertices) is edge-reconstructible by matching centers, leaves, and isolated vertices.
5. **Connectivity split**: The remaining open regime — non-regular, non-star sparse graphs
   carrying the reconstructed invariants — is split into `H1` (disconnected) and `H2`
   (connected).

References:
* F. Harary, "On the reconstruction of a graph from a collection of subgraphs", *Theory of
  Graphs and its Applications* (1964), 47–52.
* Parent reduction `ReconstructionConjecture.edge_reconstruction_conjecture.R2` (Lovász 1972).
-/

namespace OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R2_H2_R1

open SimpleGraph Finset ReconstructionConjecture
open scoped Classical

lemma edgeSet_ncard_eq_edgeFinset_card {V : Type} [Fintype V] (G : SimpleGraph V) :
    G.edgeSet.ncard = G.edgeFinset.card := by
  have h : G.edgeSet = (G.edgeFinset : Set (Sym2 V)) := by
    ext e
    simp
  rw [h, Set.ncard_coe_finset]

lemma edgeFinset_card_eq {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (h : EdgeHypomorphic G H) : G.edgeFinset.card = H.edgeFinset.card := by
  obtain ⟨σ, _⟩ := h
  have eG : G.edgeFinset ≃ G.edgeSet :=
    Equiv.subtypeEquivRight fun e => by simp
  have eH : H.edgeFinset ≃ H.edgeSet :=
    Equiv.subtypeEquivRight fun e => by simp
  rw [← Fintype.card_coe G.edgeFinset, ← Fintype.card_coe H.edgeFinset]
  exact Fintype.card_congr ((eG.trans σ).trans eH.symm)

lemma edgeSet_ncard_eq {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (h : EdgeHypomorphic G H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  rw [edgeSet_ncard_eq_edgeFinset_card, edgeSet_ncard_eq_edgeFinset_card]
  exact edgeFinset_card_eq h

lemma card_vertices_eq {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hm : 1 ≤ G.edgeSet.ncard) (h : EdgeHypomorphic G H) :
    Fintype.card V = Fintype.card W := by
  obtain ⟨σ, hσ⟩ := h
  have hne : G.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨e, he⟩ := hne
  obtain ⟨φ⟩ := hσ ⟨e, he⟩
  exact Fintype.card_congr φ.toEquiv

lemma iso_neighborFinset_card {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (v : V) :
    (H.neighborFinset (φ v)).card = (G.neighborFinset v).card := by
  symm
  refine Finset.card_bij (fun u _ => φ u) ?_ ?_ ?_
  · intro u hu
    rw [mem_neighborFinset] at hu ⊢
    exact φ.map_rel_iff.mpr hu
  · intro u₁ _ u₂ _ heq
    exact φ.injective heq
  · intro w hw
    refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
    rw [mem_neighborFinset] at hw ⊢
    exact φ.map_rel_iff.mp (by simpa using hw)

lemma degCount_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (d : ℕ) :
    (Finset.univ.filter fun v : V => (G.neighborFinset v).card = d).card =
      (Finset.univ.filter fun w : W => (H.neighborFinset w).card = d).card := by
  refine Finset.card_bij (fun v _ => φ v) ?_ ?_ ?_
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    rw [iso_neighborFinset_card φ v, hv]
  · intro v₁ _ v₂ _ heq
    exact φ.injective heq
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [← iso_neighborFinset_card φ (φ.symm w), φ.apply_symm_apply w, hw]

lemma deckDegSum_eq {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (h : EdgeHypomorphic G H) (d : ℕ) :
    (∑ e ∈ G.edgeFinset,
        (Finset.univ.filter fun v : V => ((G.deleteEdges {e}).neighborFinset v).card = d).card) =
      (∑ e ∈ H.edgeFinset,
        (Finset.univ.filter fun w : W => ((H.deleteEdges {e}).neighborFinset w).card = d).card) := by
  obtain ⟨σ, hσ⟩ := h
  refine Finset.sum_bij (fun e he => ((σ ⟨e, mem_edgeFinset.mp he⟩ : H.edgeSet) : Sym2 W))
    ?_ ?_ ?_ ?_
  · intro e he
    exact mem_edgeFinset.mpr (σ ⟨e, mem_edgeFinset.mp he⟩).property
  · intro e₁ he₁ e₂ he₂ heq
    have hsub : σ ⟨e₁, mem_edgeFinset.mp he₁⟩ = σ ⟨e₂, mem_edgeFinset.mp he₂⟩ :=
      Subtype.ext heq
    exact congrArg Subtype.val (σ.injective hsub)
  · intro e' he'
    let x := σ.symm ⟨e', mem_edgeFinset.mp he'⟩
    refine ⟨(x : Sym2 V), mem_edgeFinset.mpr x.property, ?_⟩
    simp [x]
  · intro e he
    obtain ⟨φ⟩ := hσ ⟨e, mem_edgeFinset.mp he⟩
    convert degCount_iso φ d

lemma neighborFinset_deleteEdges_of_not_mem {V : Type} [Fintype V]
    (G : SimpleGraph V) (e : Sym2 V) (v : V) (hv : v ∉ e) :
    (G.deleteEdges {e}).neighborFinset v = G.neighborFinset v := by
  ext w
  simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff]
  constructor
  · exact And.left
  · intro hadj
    refine ⟨hadj, ?_⟩
    intro heq
    exact hv (heq ▸ Sym2.mem_mk_left v w)

lemma neighborFinset_deleteEdges_of_mem_eq_erase {V : Type} [Fintype V]
    (G : SimpleGraph V) (v u : V) :
    (G.deleteEdges {s(v, u)}).neighborFinset v = (G.neighborFinset v).erase u := by
  ext w
  simp only [mem_neighborFinset, mem_erase, deleteEdges_adj, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hadj, hne⟩
    refine ⟨?_, hadj⟩
    intro hw
    exact hne (by rw [hw])
  · rintro ⟨hw, hadj⟩
    refine ⟨hadj, ?_⟩
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, hwu⟩ | ⟨_, hwv⟩
    · exact hw hwu
    · exact G.loopless.irrefl v (hwv ▸ hadj)

lemma card_neighborFinset_deleteEdges_of_mem {V : Type} [Fintype V]
    (G : SimpleGraph V) {e : Sym2 V} (he : e ∈ G.edgeFinset) {v : V} (hv : v ∈ e) :
    ((G.deleteEdges {e}).neighborFinset v).card = (G.neighborFinset v).card - 1 := by
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : G.Adj a b := mem_edgeFinset.mp he
    simp only [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · rw [neighborFinset_deleteEdges_of_mem_eq_erase]
      exact Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hadj)
    · rw [Sym2.eq_swap, neighborFinset_deleteEdges_of_mem_eq_erase]
      exact Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hadj.symm)

lemma card_neighborFinset_deleteEdges_pos_of_mem {V : Type} [Fintype V]
    (G : SimpleGraph V) {e : Sym2 V} (he : e ∈ G.edgeFinset) {v : V} (hv : v ∈ e) :
    1 ≤ (G.neighborFinset v).card := by
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : G.Adj a b := mem_edgeFinset.mp he
    simp only [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset _ _).mpr hadj⟩
    · exact Finset.card_pos.mpr ⟨a, (G.mem_neighborFinset _ _).mpr hadj.symm⟩

lemma card_incident_edges {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    (G.edgeFinset.filter fun e => v ∈ e).card = (G.neighborFinset v).card := by
  symm
  refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
  · intro w hw
    simp only [mem_filter, mem_edgeFinset, Sym2.mem_mk_left, and_true]
    exact (G.mem_neighborFinset _ _).mp hw
  · intro w₁ _ w₂ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h₁, h₂⟩
    · exact h
    · exact h₂.trans h₁
  · intro e he
    simp only [mem_filter, mem_edgeFinset] at he
    obtain ⟨hadj, hv⟩ := he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact ⟨b, (G.mem_neighborFinset _ _).mpr hadj, rfl⟩
      · exact ⟨a, (G.mem_neighborFinset _ _).mpr hadj.symm, Sym2.eq_swap⟩

lemma degree_le_edgeFinset_card {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    (G.neighborFinset v).card ≤ G.edgeFinset.card := by
  rw [← card_incident_edges G v]
  exact Finset.card_filter_le _ _

lemma card_nonincident_edges {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    (G.edgeFinset.filter fun e => v ∉ e).card =
      G.edgeFinset.card - (G.neighborFinset v).card := by
  have hpart : (G.edgeFinset.filter fun e => v ∈ e).card +
      (G.edgeFinset.filter fun e => v ∉ e).card = G.edgeFinset.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      by_cases h : v ∈ e <;> simp [h]
    · rw [Finset.disjoint_filter]
      intro e _ h1 h2
      exact h2 h1
  rw [card_incident_edges] at hpart
  omega

lemma deckDegSum_formula {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    (∑ e ∈ G.edgeFinset,
        (Finset.univ.filter fun v : V => ((G.deleteEdges {e}).neighborFinset v).card = d).card) =
      (G.edgeFinset.card - d) *
          (Finset.univ.filter fun v : V => (G.neighborFinset v).card = d).card +
        (d + 1) *
          (Finset.univ.filter fun v : V => (G.neighborFinset v).card = d + 1).card := by
  have hswap :
      (∑ e ∈ G.edgeFinset,
          (Finset.univ.filter fun v : V => ((G.deleteEdges {e}).neighborFinset v).card = d).card) =
      ∑ v : V, ∑ e ∈ G.edgeFinset,
        if ((G.deleteEdges {e}).neighborFinset v).card = d then 1 else 0 := by
    calc
      ∑ e ∈ G.edgeFinset,
          (Finset.univ.filter fun v : V =>
            ((G.deleteEdges {e}).neighborFinset v).card = d).card
        = ∑ e ∈ G.edgeFinset, ∑ v : V,
            if ((G.deleteEdges {e}).neighborFinset v).card = d then 1 else 0 := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.card_filter]
      _ = ∑ v : V, ∑ e ∈ G.edgeFinset,
            if ((G.deleteEdges {e}).neighborFinset v).card = d then 1 else 0 :=
            Finset.sum_comm
  rw [hswap]
  have hinner : ∀ v : V,
      (∑ e ∈ G.edgeFinset,
          if ((G.deleteEdges {e}).neighborFinset v).card = d then 1 else 0) =
        (if (G.neighborFinset v).card = d then G.edgeFinset.card - d else 0) +
        (if (G.neighborFinset v).card = d + 1 then d + 1 else 0) := by
    intro v
    have hsplit :
        (∑ e ∈ G.edgeFinset,
            if ((G.deleteEdges {e}).neighborFinset v).card = d then 1 else 0) =
        (∑ e ∈ G.edgeFinset.filter (fun e => v ∉ e),
            if ((G.deleteEdges {e}).neighborFinset v).card = d then 1 else 0) +
        (∑ e ∈ G.edgeFinset.filter (fun e => v ∈ e),
            if ((G.deleteEdges {e}).neighborFinset v).card = d then 1 else 0) := by
      have hu : G.edgeFinset =
          G.edgeFinset.filter (fun e => v ∉ e) ∪ G.edgeFinset.filter (fun e => v ∈ e) := by
        ext e
        by_cases h : v ∈ e <;> simp [h]
      conv_lhs => rw [hu]
      rw [Finset.sum_union]
      rw [Finset.disjoint_filter]
      intro e _ h1 h2
      exact h1 h2
    rw [hsplit]
    have hnon :
        (∑ e ∈ G.edgeFinset.filter (fun e => v ∉ e),
            if ((G.deleteEdges {e}).neighborFinset v).card = d then 1 else 0) =
          if (G.neighborFinset v).card = d then G.edgeFinset.card - d else 0 := by
      have hc :
          ∀ e ∈ G.edgeFinset.filter (fun e => v ∉ e),
            (if ((G.deleteEdges {e}).neighborFinset v).card = d then 1 else 0) =
              if (G.neighborFinset v).card = d then 1 else 0 := by
        intro e he
        rw [neighborFinset_deleteEdges_of_not_mem G e v (mem_filter.mp he).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
      by_cases hd : (G.neighborFinset v).card = d
      · rw [if_pos hd, if_pos hd, mul_one, card_nonincident_edges, hd]
      · rw [if_neg hd, if_neg hd, mul_zero]
    have hinc :
        (∑ e ∈ G.edgeFinset.filter (fun e => v ∈ e),
            if ((G.deleteEdges {e}).neighborFinset v).card = d then 1 else 0) =
          if (G.neighborFinset v).card = d + 1 then d + 1 else 0 := by
      have hc :
          ∀ e ∈ G.edgeFinset.filter (fun e => v ∈ e),
            (if ((G.deleteEdges {e}).neighborFinset v).card = d then 1 else 0) =
              if (G.neighborFinset v).card = d + 1 then 1 else 0 := by
        intro e he
        have he' := (mem_filter.mp he).1
        have hv' := (mem_filter.mp he).2
        rw [card_neighborFinset_deleteEdges_of_mem G he' hv']
        have hpos := card_neighborFinset_deleteEdges_pos_of_mem G he' hv'
        have hiff : (G.neighborFinset v).card - 1 = d ↔ (G.neighborFinset v).card = d + 1 := by
          omega
        simp only [hiff]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
      by_cases hd : (G.neighborFinset v).card = d + 1
      · rw [if_pos hd, if_pos hd, mul_one, card_incident_edges, hd]
      · rw [if_neg hd, if_neg hd, mul_zero]
    rw [hnon, hinc]
  calc
    (∑ v : V, ∑ e ∈ G.edgeFinset,
        if ((G.deleteEdges {e}).neighborFinset v).card = d then 1 else 0)
      = (∑ v : V, if (G.neighborFinset v).card = d then G.edgeFinset.card - d else 0) +
        (∑ v : V, if (G.neighborFinset v).card = d + 1 then d + 1 else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ => hinner v
    _ = (G.edgeFinset.card - d) *
          (Finset.univ.filter fun v : V => (G.neighborFinset v).card = d).card +
        (d + 1) *
          (Finset.univ.filter fun v : V => (G.neighborFinset v).card = d + 1).card := by
          congr 1
          · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
          · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

lemma degCount_top_le_one {V : Type} [Fintype V] (G : SimpleGraph V)
    (hm : 2 ≤ G.edgeFinset.card) :
    (Finset.univ.filter fun v : V => (G.neighborFinset v).card = G.edgeFinset.card).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro u hu v hv
  by_contra hne
  simp only [mem_filter, mem_univ, true_and] at hu hv
  have hu_all : G.edgeFinset.filter (fun e => u ∈ e) = G.edgeFinset := by
    refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
    rw [card_incident_edges, hu]
  have hv_all : G.edgeFinset.filter (fun e => v ∈ e) = G.edgeFinset := by
    refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
    rw [card_incident_edges, hv]
  have hsub : G.edgeFinset ⊆ {s(u, v)} := by
    intro e he
    have hu' : u ∈ e := (Finset.mem_filter.mp (show e ∈ G.edgeFinset.filter (fun e => u ∈ e) by rwa [hu_all])).2
    have hv' : v ∈ e := (Finset.mem_filter.mp (show e ∈ G.edgeFinset.filter (fun e => v ∈ e) by rwa [hv_all])).2
    rw [Finset.mem_singleton]
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mem_iff] at hu' hv'
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact (hne rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hne rfl).elim
  have hle1 : G.edgeFinset.card ≤ 1 :=
    (Finset.card_le_card hsub).trans (by simp)
  omega

lemma sum_deg_eq_two_mul_edges {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∑ v : V, (G.neighborFinset v).card = 2 * G.edgeFinset.card := by
  simpa [SimpleGraph.card_neighborFinset_eq_degree] using G.sum_degrees_eq_twice_card_edges

lemma degCount_top_iff_deck {V : Type} [Fintype V] (G : SimpleGraph V)
    (hm : 4 ≤ G.edgeFinset.card) :
    (Finset.univ.filter fun v : V => (G.neighborFinset v).card = G.edgeFinset.card).card = 1 ↔
      G.edgeFinset.card ≤
        ∑ e ∈ G.edgeFinset,
          (Finset.univ.filter fun v : V =>
            ((G.deleteEdges {e}).neighborFinset v).card = G.edgeFinset.card - 1).card := by
  set m := G.edgeFinset.card with hm_def
  set cTop := (Finset.univ.filter fun v : V => (G.neighborFinset v).card = m).card
  set cPrev := (Finset.univ.filter fun v : V => (G.neighborFinset v).card = m - 1).card
  have hform :
      (∑ e ∈ G.edgeFinset,
          (Finset.univ.filter fun v : V =>
            ((G.deleteEdges {e}).neighborFinset v).card = m - 1).card) =
        cPrev + m * cTop := by
    have h := deckDegSum_formula G (m - 1)
    have h1 : m - (m - 1) = 1 := by omega
    have h2 : (m - 1) + 1 = m := by omega
    rw [← hm_def, h1, h2, one_mul] at h
    exact h
  rw [hform]
  have hle1 : cTop ≤ 1 := degCount_top_le_one G (by omega)
  constructor
  · intro htop
    rw [htop]
    omega
  · intro hge
    by_contra hne1
    have h0 : cTop = 0 := by omega
    rw [h0, mul_zero, add_zero] at hge
    have hhand : (m - 1) * cPrev ≤ 2 * m := by
      have hsum := sum_deg_eq_two_mul_edges G
      rw [← hm_def] at hsum
      calc
        (m - 1) * cPrev
          = ∑ v ∈ Finset.univ.filter (fun v : V => (G.neighborFinset v).card = m - 1),
              (G.neighborFinset v).card := by
              rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
              exact Finset.sum_congr rfl fun v hv => (mem_filter.mp hv).2.symm
        _ ≤ ∑ v : V, (G.neighborFinset v).card :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = 2 * m := hsum
    have hmul : (m - 1) * m ≤ (m - 1) * cPrev :=
      Nat.mul_le_mul_left (m - 1) hge
    have hstrict : 2 * m < (m - 1) * m :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega

lemma degCount_eq_of_edgeHypomorphic {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hm : 4 ≤ G.edgeSet.ncard) (h : EdgeHypomorphic G H) (d : ℕ) :
    (Finset.univ.filter fun v : V => (G.neighborFinset v).card = d).card =
      (Finset.univ.filter fun w : W => (H.neighborFinset w).card = d).card := by
  have hmG : 4 ≤ G.edgeFinset.card := by
    rwa [← edgeSet_ncard_eq_edgeFinset_card]
  have hmeq : G.edgeFinset.card = H.edgeFinset.card := edgeFinset_card_eq h
  set m := G.edgeFinset.card with hm_def
  have htop :
      (Finset.univ.filter fun v : V => (G.neighborFinset v).card = m).card =
        (Finset.univ.filter fun w : W => (H.neighborFinset w).card = m).card := by
    have hG1 :
        (Finset.univ.filter fun v : V => (G.neighborFinset v).card = m).card ≤ 1 :=
      degCount_top_le_one G (by omega)
    have hH1 :
        (Finset.univ.filter fun w : W => (H.neighborFinset w).card = m).card ≤ 1 := by
      rw [hmeq]
      exact degCount_top_le_one H (by omega)
    have hiffG := degCount_top_iff_deck G hmG
    have hiffH := degCount_top_iff_deck H (by omega)
    rw [← hmeq] at hiffH
    have hsum := deckDegSum_eq h (m - 1)
    by_cases h1 :
        m ≤ ∑ e ∈ G.edgeFinset,
          (Finset.univ.filter fun v : V =>
            ((G.deleteEdges {e}).neighborFinset v).card = m - 1).card
    · rw [hiffG.mpr h1, hiffH.mpr (hsum ▸ h1)]
    · have hG0 : (Finset.univ.filter fun v : V => (G.neighborFinset v).card = m).card = 0 := by
        have : (Finset.univ.filter fun v : V => (G.neighborFinset v).card = m).card ≠ 1 :=
          fun he => h1 (hiffG.mp he)
        omega
      have hH0 : (Finset.univ.filter fun w : W => (H.neighborFinset w).card = m).card = 0 := by
        have : (Finset.univ.filter fun w : W => (H.neighborFinset w).card = m).card ≠ 1 :=
          fun he => h1 (hsum ▸ hiffH.mp he)
        omega
      rw [hG0, hH0]
  have hdown : ∀ k : ℕ, k ≤ m →
      (Finset.univ.filter fun v : V => (G.neighborFinset v).card = m - k).card =
        (Finset.univ.filter fun w : W => (H.neighborFinset w).card = m - k).card := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      exact htop
    | succ k ih =>
      intro hk
      have hih := ih (by omega)
      have hsucc : (m - (k + 1)) + 1 = m - k := by omega
      have hG := deckDegSum_formula G (m - (k + 1))
      have hH := deckDegSum_formula H (m - (k + 1))
      rw [← hmeq] at hH
      simp only [hsucc] at hG hH
      rw [hih] at hG
      have hsum := deckDegSum_eq h (m - (k + 1))
      have hcancel :
          (m - (m - (k + 1))) *
              (Finset.univ.filter fun v : V => (G.neighborFinset v).card = m - (k + 1)).card =
            (m - (m - (k + 1))) *
              (Finset.univ.filter fun w : W => (H.neighborFinset w).card = m - (k + 1)).card :=
        Nat.add_right_cancel (hG.symm.trans (hsum.trans hH))
      exact Nat.eq_of_mul_eq_mul_left (by omega) hcancel
  by_cases hle : d ≤ m
  · have := hdown (m - d) (by omega)
    have hsub : m - (m - d) = d := by omega
    rwa [hsub] at this
  · have hG0 : (Finset.univ.filter fun v : V => (G.neighborFinset v).card = d).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _
      have := degree_le_edgeFinset_card G v
      omega
    have hH0 : (Finset.univ.filter fun w : W => (H.neighborFinset w).card = d).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _
      have := degree_le_edgeFinset_card H w
      omega
    rw [hG0, hH0]

lemma star_adj_iff {V : Type} [Fintype V] (G : SimpleGraph V) (v₀ : V)
    (hv₀ : (G.neighborFinset v₀).card = G.edgeFinset.card) (x y : V) :
    G.Adj x y ↔ (x = v₀ ∧ y ∈ G.neighborFinset v₀) ∨ (y = v₀ ∧ x ∈ G.neighborFinset v₀) := by
  have hall : G.edgeFinset.filter (fun e => v₀ ∈ e) = G.edgeFinset := by
    refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
    rw [card_incident_edges, hv₀]
  constructor
  · intro hadj
    have hmem : s(x, y) ∈ G.edgeFinset := mem_edgeFinset.mpr hadj
    have hmem' : s(x, y) ∈ G.edgeFinset.filter (fun e => v₀ ∈ e) := by
      rwa [hall]
    have hv : v₀ ∈ s(x, y) := (Finset.mem_filter.mp hmem').2
    simp only [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact Or.inl ⟨rfl, (G.mem_neighborFinset _ _).mpr hadj⟩
    · exact Or.inr ⟨rfl, (G.mem_neighborFinset _ _).mpr hadj.symm⟩
  · rintro (⟨rfl, hy⟩ | ⟨rfl, hx⟩)
    · exact (G.mem_neighborFinset _ _).mp hy
    · exact ((G.mem_neighborFinset _ _).mp hx).symm

lemma iso_of_star {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hm : 4 ≤ G.edgeSet.ncard) (h : EdgeHypomorphic G H)
    {v₀ : V} (hv₀ : (G.neighborFinset v₀).card = G.edgeSet.ncard) :
    Nonempty (G ≃g H) := by
  have hmG : 4 ≤ G.edgeFinset.card := by
    rwa [← edgeSet_ncard_eq_edgeFinset_card]
  have hv₀' : (G.neighborFinset v₀).card = G.edgeFinset.card := by
    rwa [← edgeSet_ncard_eq_edgeFinset_card]
  have hmeq : G.edgeFinset.card = H.edgeFinset.card := edgeFinset_card_eq h
  have hdegTop := (degCount_eq_of_edgeHypomorphic hm h G.edgeFinset.card).symm
  have hGpos :
      0 < (Finset.univ.filter fun v : V => (G.neighborFinset v).card = G.edgeFinset.card).card :=
    Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨mem_univ v₀, hv₀'⟩⟩
  have hHpos :
      0 < (Finset.univ.filter fun w : W => (H.neighborFinset w).card = G.edgeFinset.card).card :=
    hdegTop ▸ hGpos
  obtain ⟨w₀, hw₀_mem⟩ := Finset.card_pos.mp hHpos
  have hw₀ : (H.neighborFinset w₀).card = H.edgeFinset.card := by
    simp only [mem_filter, mem_univ, true_and] at hw₀_mem
    omega
  have hcardVW : Fintype.card V = Fintype.card W := card_vertices_eq (by omega) h
  let NG : Finset V := G.neighborFinset v₀
  let NH : Finset W := H.neighborFinset w₀
  let IG : Finset V := (Finset.univ.erase v₀) \ NG
  let IH : Finset W := (Finset.univ.erase w₀) \ NH
  have hv₀_not_NG : v₀ ∉ NG := by simp [NG]
  have hw₀_not_NH : w₀ ∉ NH := by simp [NH]
  have hNG_sub : NG ⊆ Finset.univ.erase v₀ := by
    intro x hx
    exact mem_erase.mpr ⟨fun he => hv₀_not_NG (he ▸ hx), mem_univ x⟩
  have hNH_sub : NH ⊆ Finset.univ.erase w₀ := by
    intro y hy
    exact mem_erase.mpr ⟨fun he => hw₀_not_NH (he ▸ hy), mem_univ y⟩
  have hcardN : Fintype.card NG = Fintype.card NH := by
    simp only [Fintype.card_coe, NG, NH, hv₀', hw₀, hmeq]
  have hcardI : Fintype.card IG = Fintype.card IH := by
    simp only [Fintype.card_coe, IG, IH]
    rw [Finset.card_sdiff_of_subset hNG_sub, Finset.card_sdiff_of_subset hNH_sub,
        Finset.card_erase_of_mem (mem_univ v₀), Finset.card_erase_of_mem (mem_univ w₀),
        Finset.card_univ, Finset.card_univ, hcardVW]
    simp only [NG, NH, hv₀', hw₀, hmeq]
  let eN : NG ≃ NH := Fintype.equivOfCardEq hcardN
  let eI : IG ≃ IH := Fintype.equivOfCardEq hcardI
  let toFun : V → W := fun x =>
    if hx0 : x = v₀ then w₀
    else if hxN : x ∈ NG then (eN ⟨x, hxN⟩ : W)
    else (eI ⟨x, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hx0, mem_univ x⟩, hxN⟩⟩ : W)
  let invFun : W → V := fun y =>
    if hy0 : y = w₀ then v₀
    else if hyN : y ∈ NH then (eN.symm ⟨y, hyN⟩ : V)
    else (eI.symm ⟨y, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hy0, mem_univ y⟩, hyN⟩⟩ : V)
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    by_cases hx0 : x = v₀
    · simp [toFun, invFun, hx0]
    · by_cases hxN : x ∈ NG
      · have hyN : (eN ⟨x, hxN⟩ : W) ∈ NH := (eN ⟨x, hxN⟩).property
        have hy0 : (eN ⟨x, hxN⟩ : W) ≠ w₀ := fun he => hw₀_not_NH (he ▸ hyN)
        simp [toFun, invFun, hx0, hxN, hy0, hyN]
      · let ix : IG := ⟨x, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hx0, mem_univ x⟩, hxN⟩⟩
        have hyI : (eI ix : W) ∈ IH := (eI ix).property
        have hy0 : (eI ix : W) ≠ w₀ := (mem_erase.mp (mem_sdiff.mp hyI).1).1
        have hyN : (eI ix : W) ∉ NH := (mem_sdiff.mp hyI).2
        simp [toFun, invFun, hx0, hxN, hy0, hyN, ix]
  have hright : Function.RightInverse invFun toFun := by
    intro y
    by_cases hy0 : y = w₀
    · simp [toFun, invFun, hy0]
    · by_cases hyN : y ∈ NH
      · have hxN : (eN.symm ⟨y, hyN⟩ : V) ∈ NG := (eN.symm ⟨y, hyN⟩).property
        have hx0 : (eN.symm ⟨y, hyN⟩ : V) ≠ v₀ := fun he => hv₀_not_NG (he ▸ hxN)
        simp [toFun, invFun, hy0, hyN, hx0, hxN]
      · let iy : IH := ⟨y, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hy0, mem_univ y⟩, hyN⟩⟩
        have hxI : (eI.symm iy : V) ∈ IG := (eI.symm iy).property
        have hx0 : (eI.symm iy : V) ≠ v₀ := (mem_erase.mp (mem_sdiff.mp hxI).1).1
        have hxN : (eI.symm iy : V) ∉ NG := (mem_sdiff.mp hxI).2
        simp [toFun, invFun, hy0, hyN, hx0, hxN, iy]
  have hto_eq : ∀ x : V, toFun x = w₀ ↔ x = v₀ := by
    intro x
    constructor
    · intro hxw
      have := congrArg invFun hxw
      rw [hleft x] at this
      simpa [invFun] using this
    · intro hx; simp [toFun, hx]
  have hto_mem : ∀ x : V, toFun x ∈ NH ↔ x ∈ NG := by
    intro x
    constructor
    · intro hxNH
      by_cases hx0 : x = v₀
      · simp [toFun, hx0, hw₀_not_NH] at hxNH
      · by_cases hxN : x ∈ NG
        · exact hxN
        · let ix : IG := ⟨x, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hx0, mem_univ x⟩, hxN⟩⟩
          have hyI : (eI ix : W) ∈ IH := (eI ix).property
          have hnot : (eI ix : W) ∉ NH := (mem_sdiff.mp hyI).2
          have : toFun x = (eI ix : W) := by simp [toFun, hx0, hxN, ix]
          exact (hnot (this ▸ hxNH)).elim
    · intro hxN
      have hx0 : x ≠ v₀ := fun he => hv₀_not_NG (he ▸ hxN)
      simp only [toFun, hx0, hxN, ↓reduceDIte]
      exact (eN ⟨x, hxN⟩).property
  exact ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := hright
    map_rel_iff' := by
      intro x y
      rw [star_adj_iff H w₀ hw₀, star_adj_iff G v₀ hv₀']
      change (toFun x = w₀ ∧ toFun y ∈ NH) ∨ (toFun y = w₀ ∧ toFun x ∈ NH) ↔
        (x = v₀ ∧ y ∈ NG) ∨ (y = v₀ ∧ x ∈ NG)
      rw [hto_eq x, hto_eq y, hto_mem x, hto_mem y]
  }⟩

lemma iso_of_regular {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hm : 4 ≤ G.edgeSet.ncard) (h : EdgeHypomorphic G H)
    {d : ℕ} (hd : ∀ v : V, (G.neighborFinset v).card = d) :
    Nonempty (G ≃g H) := by
  have hcardVW : Fintype.card V = Fintype.card W := card_vertices_eq (by omega) h
  have hdG :
      (Finset.univ.filter fun v : V => (G.neighborFinset v).card = d).card = Fintype.card V := by
    simp [hd]
  have hdH :
      (Finset.univ.filter fun w : W => (H.neighborFinset w).card = d).card = Fintype.card W := by
    rw [← degCount_eq_of_edgeHypomorphic hm h d, hdG, hcardVW]
  have hregH : ∀ w : W, (H.neighborFinset w).card = d := by
    have heq : (Finset.univ.filter fun w : W => (H.neighborFinset w).card = d) = Finset.univ := by
      refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
      rw [Finset.card_univ]
      exact hdH.ge
    intro w
    have hw : w ∈ Finset.univ.filter fun w : W => (H.neighborFinset w).card = d := by
      rw [heq]; exact mem_univ w
    exact (mem_filter.mp hw).2
  obtain ⟨σ, hσ⟩ := h
  have hne : G.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨e, he⟩ := hne
  let e' : Sym2 W := (σ ⟨e, he⟩ : Sym2 W)
  have he' : e' ∈ H.edgeSet := (σ ⟨e, he⟩).property
  obtain ⟨φ⟩ := hσ ⟨e, he⟩
  have hd_pos : 1 ≤ d := by
    induction e using Sym2.ind with
    | _ a b =>
      rw [← hd a]
      exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset a b).mpr he⟩
  have hmemG : ∀ x : V, x ∈ e ↔ ((G.deleteEdges {e}).neighborFinset x).card = d - 1 := by
    intro x
    by_cases hx : x ∈ e
    · simp only [hx, true_iff]
      rw [card_neighborFinset_deleteEdges_of_mem G (mem_edgeFinset.mpr he) hx, hd x]
    · simp only [hx, false_iff]
      rw [neighborFinset_deleteEdges_of_not_mem G e x hx, hd x]
      omega
  have hmemH : ∀ y : W, y ∈ e' ↔ ((H.deleteEdges {e'}).neighborFinset y).card = d - 1 := by
    intro y
    by_cases hy : y ∈ e'
    · simp only [hy, true_iff]
      rw [card_neighborFinset_deleteEdges_of_mem H (mem_edgeFinset.mpr he') hy, hregH y]
    · simp only [hy, false_iff]
      rw [neighborFinset_deleteEdges_of_not_mem H e' y hy, hregH y]
      omega
  have hpres : ∀ x : V, x ∈ e ↔ φ x ∈ e' := by
    intro x
    rw [hmemG x, hmemH (φ x)]
    have hdegφ : ((H.deleteEdges {e'}).neighborFinset (φ x)).card =
        ((G.deleteEdges {e}).neighborFinset x).card := by
      convert iso_neighborFinset_card φ x
    rw [hdegφ]
  have hpair_eq : ∀ {α : Type} {s : Sym2 α} (hs : ¬ s.IsDiag) {x y : α},
      s(x, y) = s ↔ x ≠ y ∧ x ∈ s ∧ y ∈ s := by
    intro α s hs x y
    induction s using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hs
      simp only [Sym2.eq_iff, Sym2.mem_iff]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hab, Or.inl rfl, Or.inr rfl⟩
        · exact ⟨hab.symm, Or.inr rfl, Or.inl rfl⟩
      · rintro ⟨hxy, rfl | rfl, rfl | rfl⟩
        · exact (hxy rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hxy rfl).elim
  have hndG : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet he
  have hndH : ¬ e'.IsDiag := H.not_isDiag_of_mem_edgeSet he'
  have hedge_pres : ∀ x y : V, s(φ x, φ y) = e' ↔ s(x, y) = e := by
    intro x y
    rw [hpair_eq hndH, hpair_eq hndG, ← hpres x, ← hpres y]
    exact and_congr_left' φ.injective.ne_iff
  exact ⟨{
    toEquiv := φ.toEquiv
    map_rel_iff' := by
      intro x y
      have hGadj : G.Adj x y ↔ (G.deleteEdges {e}).Adj x y ∨ s(x, y) = e := by
        simp only [deleteEdges_adj, Set.mem_singleton_iff]
        constructor
        · intro hadj
          by_cases heq : s(x, y) = e
          · exact Or.inr heq
          · exact Or.inl ⟨hadj, heq⟩
        · rintro (⟨hadj, _⟩ | heq)
          · exact hadj
          · have hmem : s(x, y) ∈ G.edgeSet := heq.symm ▸ he
            simpa using hmem
      have hHadj : H.Adj (φ x) (φ y) ↔
          (H.deleteEdges {e'}).Adj (φ x) (φ y) ∨ s(φ x, φ y) = e' := by
        simp only [deleteEdges_adj, Set.mem_singleton_iff]
        constructor
        · intro hadj
          by_cases heq : s(φ x, φ y) = e'
          · exact Or.inr heq
          · exact Or.inl ⟨hadj, heq⟩
        · rintro (⟨hadj, _⟩ | heq)
          · exact hadj
          · have hmem : s(φ x, φ y) ∈ H.edgeSet := heq.symm ▸ he'
            simpa using hmem
      change H.Adj (φ x) (φ y) ↔ G.Adj x y
      rw [hHadj, hGadj, φ.map_rel_iff, hedge_pres x y]
  }⟩

/-- Disconnected non-regular, non-star sparse-half core with reconstructed edge count and
degree multiplicities. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G H : SimpleGraph V),
    4 ≤ G.edgeSet.ncard →
    2 * G.edgeSet.ncard ≤ (Fintype.card V).choose 2 →
    EdgeHypomorphic G H →
    G.edgeSet.ncard = H.edgeSet.ncard →
    (∀ d : ℕ,
      (Finset.univ.filter fun v : V => (G.neighborFinset v).card = d).card =
      (Finset.univ.filter fun v : V => (H.neighborFinset v).card = d).card) →
    (¬ ∃ d : ℕ, ∀ v : V, (G.neighborFinset v).card = d) →
    (∀ v : V, (G.neighborFinset v).card < G.edgeSet.ncard) →
    ¬ G.Connected →
    Nonempty (G ≃g H)

/-- Connected non-regular, non-star sparse-half core with reconstructed edge count and
degree multiplicities. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G H : SimpleGraph V),
    4 ≤ G.edgeSet.ncard →
    2 * G.edgeSet.ncard ≤ (Fintype.card V).choose 2 →
    EdgeHypomorphic G H →
    G.edgeSet.ncard = H.edgeSet.ncard →
    (∀ d : ℕ,
      (Finset.univ.filter fun v : V => (G.neighborFinset v).card = d).card =
      (Finset.univ.filter fun v : V => (H.neighborFinset v).card = d).card) →
    (¬ ∃ d : ℕ, ∀ v : V, (G.neighborFinset v).card = d) →
    (∀ v : V, (G.neighborFinset v).card < G.edgeSet.ncard) →
    G.Connected →
    Nonempty (G ≃g H)

theorem main :
    H1 → H2 → OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R2.H2 := by
  intro hdisc hconn V _ G H hm hsparse hhyp
  have hmeq : G.edgeSet.ncard = H.edgeSet.ncard := edgeSet_ncard_eq hhyp
  have hdeg : ∀ d : ℕ,
      (Finset.univ.filter fun v : V => (G.neighborFinset v).card = d).card =
      (Finset.univ.filter fun v : V => (H.neighborFinset v).card = d).card :=
    degCount_eq_of_edgeHypomorphic hm hhyp
  by_cases hreg : ∃ d : ℕ, ∀ v : V, (G.neighborFinset v).card = d
  · obtain ⟨d, hd⟩ := hreg
    exact iso_of_regular hm hhyp hd
  · by_cases hstar : ∃ v : V, (G.neighborFinset v).card = G.edgeSet.ncard
    · obtain ⟨v₀, hv₀⟩ := hstar
      exact iso_of_star hm hhyp hv₀
    · have hlt : ∀ v : V, (G.neighborFinset v).card < G.edgeSet.ncard := by
        intro v
        have hle : (G.neighborFinset v).card ≤ G.edgeSet.ncard := by
          rw [edgeSet_ncard_eq_edgeFinset_card]
          exact degree_le_edgeFinset_card G v
        exact lt_of_le_of_ne hle (fun heq => hstar ⟨v, heq⟩)
      by_cases hc : G.Connected
      · exact hconn G H hm hsparse hhyp hmeq hdeg hreg hlt hc
      · exact hdisc G H hm hsparse hhyp hmeq hdeg hreg hlt hc

end OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R2_H2_R1
