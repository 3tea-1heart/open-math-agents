import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R1

/-!
# Reconstructibility of separable graphs without endvertices (Bondy 1969)

Author: Xavier Butler (with AI research assistance)

We prove `OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R1.H1`,
closing the entire separable-graph branch of the Reconstruction Conjecture reduction
for all `7 ≤ Fintype.card V`.

In fact we prove the full classical theorem of J. A. Bondy (1969), *"On Ulam's conjecture
for separable graphs"*, *Pacific J. Math.* 31(2), 281–288: every finite connected separable
graph with minimum degree at least `2` is reconstructible from its deck of vertex-deleted
subgraphs.
-/

namespace OMA.P_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R1_H1

open SimpleGraph ReconstructionConjecture Finset Classical

/-! ## Part 1: Basic induced subgraph helpers and hypomorphism transfers -/

/-- Induced subgraph on a `Finset` of vertices. -/
noncomputable abbrev ind {V : Type*} (G : SimpleGraph V) (S : Finset V) : SimpleGraph S :=
  G.induce (S : Set V)

/-- Transport an induced subgraph across a graph isomorphism. -/
noncomputable def indIsoOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (S : Finset V) : ind G S ≃g ind H (S.map f.toEquiv.toEmbedding) where
  toEquiv :=
    { toFun := fun x => ⟨f x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨f.symm y.1, by
        rcases Finset.mem_map.mp y.2 with ⟨a, ha, hfa⟩
        change f a = y.1 at hfa
        simpa [← hfa] using ha⟩
      left_inv := fun x => Subtype.ext (f.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (f.apply_symm_apply y.1) }
  map_rel_iff' := fun {a b} => f.map_rel_iff

/-- Equivalence between `G.induce {v}ᶜ` and `ind G (univ.erase v)`. -/
noncomputable def delIso {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    G.induce {v}ᶜ ≃g ind G (Finset.univ.erase v) where
  toEquiv :=
    { toFun := fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
      invFun := fun y => ⟨y.1, (Finset.mem_erase.mp y.2).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := Iff.rfl

/-- Graph isomorphism on induced subgraphs from equal `Finset`s. -/
noncomputable def indIsoOfEq {V : Type*} (G : SimpleGraph V) {S T : Finset V} (h : S = T) :
    ind G S ≃g ind G T where
  toEquiv := Equiv.subtypeEquivRight (fun x => by rw [h])
  map_rel_iff' := Iff.rfl

/-- Deleting `v` removes exactly `G.degree v` edges from `G.edgeFinset`. -/
private lemma card_edgeFinset_del_add_deg {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) :
    (G.induce {v}ᶜ).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  have hpart : G.edgeFinset =
      G.edgeFinset.filter (fun e => v ∉ e) ∪ G.edgeFinset.filter (fun e => v ∈ e) := by
    ext e
    simp only [mem_union, mem_filter]
    tauto
  have hdisj : Disjoint (G.edgeFinset.filter (fun e => v ∉ e))
      (G.edgeFinset.filter (fun e => v ∈ e)) := by
    rw [Finset.disjoint_filter]
    intro e _ h1 h2
    exact h1 h2
  have hcard_all : G.edgeFinset.card =
      (G.edgeFinset.filter (fun e => v ∉ e)).card +
      (G.edgeFinset.filter (fun e => v ∈ e)).card := by
    conv_lhs => rw [hpart]
    exact Finset.card_union_of_disjoint hdisj
  have hinc : (G.edgeFinset.filter (fun e => v ∈ e)).card = G.degree v := by
    rw [← G.card_incidenceFinset_eq_degree v]
    congr 1
    ext e
    simp only [mem_filter, mem_edgeFinset, mem_incidenceFinset, SimpleGraph.incidenceSet,
      Set.mem_ofPred_eq, and_comm]
  have hdel : (G.induce {v}ᶜ).edgeFinset.card = (G.edgeFinset.filter (fun e => v ∉ e)).card := by
    refine Finset.card_bij
      (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      rw [mem_edgeFinset] at he
      rw [mem_filter, mem_edgeFinset]
      refine ⟨?_, ?_⟩
      · rcases e with ⟨a, b⟩
        exact he
      · rcases e with ⟨a, b⟩
        simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
        exact ⟨Ne.symm a.2, Ne.symm b.2⟩
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      rw [mem_filter, mem_edgeFinset] at he
      rcases e with ⟨a, b⟩
      have ha : a ≠ v := fun h => he.2 (by simp [h])
      have hb : b ≠ v := fun h => he.2 (by simp [h])
      refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
      rw [mem_edgeFinset]
      exact he.1
  omega

/-- Sum of edge counts of all vertex-deleted subgraphs. -/
private lemma sum_card_edgeFinset_del {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∑ v : V, (G.induce {v}ᶜ).edgeFinset.card) + 2 * G.edgeFinset.card =
      Fintype.card V * G.edgeFinset.card := by
  have h1 : ∑ v : V, ((G.induce {v}ᶜ).edgeFinset.card + G.degree v) =
      ∑ _v : V, G.edgeFinset.card :=
    Finset.sum_congr rfl fun v _ => card_edgeFinset_del_add_deg G v
  rw [Finset.sum_add_distrib, SimpleGraph.sum_degrees_eq_twice_card_edges,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  exact h1

/-- Edge count is preserved under graph isomorphism. -/
private lemma card_edgeFinset_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.edgeFinset.card = H.edgeFinset.card := by
  refine Finset.card_bij (fun e _ => Sym2.map f e) ?_ ?_ ?_
  · intro e he
    rw [mem_edgeFinset] at he ⊢
    rcases e with ⟨a, b⟩
    exact f.map_rel_iff.mpr he
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective f.injective h
  · intro e he
    rw [mem_edgeFinset] at he
    rcases e with ⟨a, b⟩
    refine ⟨s(f.symm a, f.symm b), ?_, ?_⟩
    · rw [mem_edgeFinset]
      exact f.symm.map_rel_iff.mpr he
    · simp

/-- Under hypomorphism with `3 ≤ |V|`, the bijection `σ` preserves vertex degrees. -/
private lemma degree_eq_of_hypomorphic {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hcard : 3 ≤ Fintype.card V) (σ : V ≃ W)
    (hcards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)) :
    ∀ v : V, G.degree v = H.degree (σ v) := by
  have hVeq : Fintype.card V = Fintype.card W := Fintype.card_congr σ
  have hcard_del_eq : ∀ v : V,
      (G.induce {v}ᶜ).edgeFinset.card = (H.induce {σ v}ᶜ).edgeFinset.card := by
    intro v
    obtain ⟨f⟩ := hcards v
    convert card_edgeFinset_eq_of_iso f
  have hsum_eq : ∑ v : V, (G.induce {v}ᶜ).edgeFinset.card =
      ∑ w : W, (H.induce {w}ᶜ).edgeFinset.card := by
    calc ∑ v : V, (G.induce {v}ᶜ).edgeFinset.card
        = ∑ v : V, (H.induce {σ v}ᶜ).edgeFinset.card :=
          Finset.sum_congr rfl fun v _ => hcard_del_eq v
      _ = ∑ w : W, (H.induce {w}ᶜ).edgeFinset.card :=
          Fintype.sum_equiv σ _ _ (fun _ => rfl)
  have hG := sum_card_edgeFinset_del G
  have hH := sum_card_edgeFinset_del H
  have hEeq : G.edgeFinset.card = H.edgeFinset.card := by
    have h1 : (Fintype.card V - 2) * G.edgeFinset.card =
        (Fintype.card V - 2) * H.edgeFinset.card := by
      have : Fintype.card V * G.edgeFinset.card - 2 * G.edgeFinset.card =
          Fintype.card W * H.edgeFinset.card - 2 * H.edgeFinset.card := by omega
      rw [← Nat.sub_mul, ← hVeq, ← Nat.sub_mul] at this
      exact this
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Fintype.card V - 2) h1
  intro v
  have hfv := hcard_del_eq v
  have hdG := card_edgeFinset_del_add_deg G v
  have hdH := card_edgeFinset_del_add_deg H (σ v)
  omega

/-- Every finite connected graph on at least `2` vertices has a non-cut-vertex distinct
from any prescribed vertex `c` (namely, a vertex at maximum BFS distance from `c`). -/
private lemma exists_nonCutVertex_ne {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (c : V) :
    ∃ v : V, v ≠ c ∧ (G.induce {v}ᶜ).Connected := by
  have hne : (Finset.univ : Finset V).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image Finset.univ (fun u => G.dist c u) hne
  have hvc : v ≠ c := by
    have hex : ∃ u : V, u ≠ c := by
      by_contra h
      push Not at h
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by rw [h a, h b]
      omega
    obtain ⟨u, huc⟩ := hex
    have hpos : 0 < G.dist c u := by
      have hne0 : G.dist c u ≠ 0 := by
        intro h0
        exact huc ((hconn.dist_eq_zero_iff.mp h0).symm)
      omega
    have hle := hvmax u (Finset.mem_univ u)
    intro heq
    subst heq
    simp only [SimpleGraph.dist_self] at hle
    omega
  refine ⟨v, hvc, ?_⟩
  have : Nonempty ({v}ᶜ : Set V) := ⟨⟨c, hvc.symm⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  have hreach_c : ∀ x : ({v}ᶜ : Set V), (G.induce {v}ᶜ).Reachable ⟨c, hvc.symm⟩ x := by
    intro x
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist c x.1
    have hv_not : v ∉ p.support := by
      intro hvmem
      have hlen_le : G.dist c v ≤ (p.takeUntil v hvmem).length :=
        SimpleGraph.dist_le (p.takeUntil v hvmem)
      have htake_lt : (p.takeUntil v hvmem).length < p.length := by
        have hsum := congr_arg SimpleGraph.Walk.length (p.take_spec hvmem)
        rw [SimpleGraph.Walk.length_append] at hsum
        have hdrop_pos : 0 < (p.dropUntil v hvmem).length := by
          by_contra h0
          have h0' : (p.dropUntil v hvmem).length = 0 := by omega
          exact x.2 (SimpleGraph.Walk.eq_of_length_eq_zero h0').symm
        omega
      have hle_max := hvmax x.1 (Finset.mem_univ x.1)
      omega
    exact ⟨p.induce {v}ᶜ (fun z hz hzv => hv_not (hzv ▸ hz))⟩
  exact (hreach_c a).symm.trans (hreach_c b)

/-- Connectedness transfers across hypomorphism when `3 ≤ |V|` and `∀ v, 1 ≤ G.degree v`. -/
private lemma connected_of_hypomorphic {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hcard : 3 ≤ Fintype.card V) (hconn : G.Connected)
    (hdeg : ∀ v : V, 1 ≤ G.degree v)
    (σ : V ≃ W) (hcards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)) :
    H.Connected := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, _, hvconn⟩ := exists_nonCutVertex_ne G hconn (by omega) (Classical.arbitrary V)
  obtain ⟨f⟩ := hcards v
  have hHdel : (H.induce {σ v}ᶜ).Connected := hvconn.map f.toHom f.surjective
  have hdegH : 1 ≤ H.degree (σ v) := by
    rw [← degree_eq_of_hypomorphic hcard σ hcards v]
    exact hdeg v
  have hnbr : ∃ u : W, H.Adj (σ v) u := by
    have hpos : 0 < (H.neighborFinset (σ v)).card := by rwa [SimpleGraph.card_neighborFinset_eq_degree]
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨u, (SimpleGraph.mem_neighborFinset H (σ v) u).mp hu⟩
  obtain ⟨u, huv⟩ := hnbr
  have hu_ne : u ≠ σ v := (H.ne_of_adj huv).symm
  have : Nonempty W := ⟨σ v⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  have hto_u : ∀ x : W, H.Reachable x u := by
    intro x
    by_cases hx : x = σ v
    · subst hx; exact huv.reachable
    · obtain ⟨p⟩ := hHdel ⟨x, hx⟩ ⟨u, hu_ne⟩
      exact ⟨p.map (SimpleGraph.Embedding.induce {σ v}ᶜ).toHom⟩
  exact (hto_u a).trans (hto_u b).symm

/-- Existence of a cut-vertex transfers across hypomorphism. -/
private lemma exists_cutVertex_of_hypomorphic {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (σ : V ≃ W) (hcards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (hcut : ∃ c : V, ¬ (G.induce {c}ᶜ).Connected) :
    ∃ c : W, ¬ (H.induce {c}ᶜ).Connected := by
  obtain ⟨c, hc⟩ := hcut
  obtain ⟨f⟩ := hcards c
  refine ⟨σ c, fun hH => hc (hH.map f.symm.toHom f.symm.surjective)⟩

/-! ## Part 2: `Is2Conn`, `IsBlock`, union lemma, and unique containing block -/

/-- Uniform 2-connectivity predicate on a vertex subset `S` (`|S| ≥ 2`). -/
def Is2Conn {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  2 ≤ S.card ∧ (ind G S).Connected ∧ ∀ v ∈ S, (ind G (S.erase v)).Connected

/-- A block of `G` is a maximal `Is2Conn` vertex subset. -/
def IsBlock {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  Is2Conn G S ∧ ∀ T : Finset V, Is2Conn G T → S ⊆ T → T = S

/-- Connectedness of `ind G (S ∪ T)` when `S` and `T` are connected and intersect. -/
private lemma connected_union_of_inter {V : Type*} {G : SimpleGraph V} {S T : Finset V}
    (hS : (ind G S).Connected) (hT : (ind G T).Connected)
    (hinter : (S ∩ T).Nonempty) : (ind G (S ∪ T)).Connected := by
  obtain ⟨w, hw⟩ := hinter
  have hwS : w ∈ S := (Finset.mem_inter.mp hw).1
  have hwT : w ∈ T := (Finset.mem_inter.mp hw).2
  have hwU : w ∈ S ∪ T := Finset.mem_union_left T hwS
  have : Nonempty ↥(S ∪ T) := ⟨⟨w, hwU⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  have hto_w : ∀ x : ↥(S ∪ T), (ind G (S ∪ T)).Reachable x ⟨w, hwU⟩ := by
    intro x
    rcases Finset.mem_union.mp x.2 with hxS | hxT
    · obtain ⟨p⟩ := hS ⟨x.1, hxS⟩ ⟨w, hwS⟩
      let inc : ind G S →g ind G (S ∪ T) :=
        ⟨fun z => ⟨z.1, Finset.mem_union_left T z.2⟩, fun h => h⟩
      exact ⟨p.map inc⟩
    · obtain ⟨p⟩ := hT ⟨x.1, hxT⟩ ⟨w, hwT⟩
      let inc : ind G T →g ind G (S ∪ T) :=
        ⟨fun z => ⟨z.1, Finset.mem_union_right S z.2⟩, fun h => h⟩
      exact ⟨p.map inc⟩
  exact (hto_w a).trans (hto_w b).symm

/-- Union of two `Is2Conn` sets sharing at least `2` vertices is `Is2Conn`. -/
private lemma Is2Conn.union {V : Type*} {G : SimpleGraph V} {S T : Finset V}
    (hS : Is2Conn G S) (hT : Is2Conn G T) (hinter : 2 ≤ (S ∩ T).card) :
    Is2Conn G (S ∪ T) := by
  refine ⟨le_trans hS.1 (Finset.card_le_card Finset.subset_union_left), ?_, ?_⟩
  · exact connected_union_of_inter hS.2.1 hT.2.1 (Finset.card_pos.mp (by omega))
  · intro v _
    have heq : (S ∪ T).erase v = S.erase v ∪ T.erase v := by
      ext x; simp only [mem_erase, mem_union]; tauto
    rw [heq]
    have hS' : (ind G (S.erase v)).Connected := by
      by_cases hv : v ∈ S
      · exact hS.2.2 v hv
      · rw [Finset.erase_eq_of_notMem hv]; exact hS.2.1
    have hT' : (ind G (T.erase v)).Connected := by
      by_cases hv : v ∈ T
      · exact hT.2.2 v hv
      · rw [Finset.erase_eq_of_notMem hv]; exact hT.2.1
    have hinter' : (S.erase v ∩ T.erase v).Nonempty := by
      have hsub : (S ∩ T).erase v ⊆ S.erase v ∩ T.erase v := by
        intro x hx
        simp only [mem_erase, mem_inter] at hx ⊢
        exact ⟨⟨hx.1, hx.2.1⟩, ⟨hx.1, hx.2.2⟩⟩
      have hpos : 0 < ((S ∩ T).erase v).card := by
        have := Finset.pred_card_le_card_erase (s := S ∩ T) (a := v)
        omega
      exact (Finset.card_pos.mp hpos).mono hsub
    exact connected_union_of_inter hS' hT' hinter'

/-- Every `Is2Conn` subset is contained in a unique block. -/
private lemma existsUnique_block_of_is2Conn {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : Finset V} (hS : Is2Conn G S) :
    ∃! B : Finset V, IsBlock G B ∧ S ⊆ B := by
  let pool : Finset (Finset V) := Finset.univ.filter fun T => Is2Conn G T ∧ S ⊆ T
  have hmemS : S ∈ pool := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, Subset.rfl⟩
  obtain ⟨B, hBmem, hBmax⟩ := Finset.exists_max_image pool Finset.card ⟨S, hmemS⟩
  have hBprop := (Finset.mem_filter.mp hBmem).2
  have hBblk : IsBlock G B := by
    refine ⟨hBprop.1, fun T hT hBT => ?_⟩
    have hTmem : T ∈ pool := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT, hBprop.2.trans hBT⟩
    have hle := hBmax T hTmem
    exact (Finset.eq_of_subset_of_card_le hBT hle).symm
  refine ⟨B, ⟨hBblk, hBprop.2⟩, fun B' ⟨hB'blk, hSB'⟩ => ?_⟩
  have hinter : 2 ≤ (B ∩ B').card :=
    le_trans hS.1 (Finset.card_le_card (Finset.subset_inter hBprop.2 hSB'))
  have hU : Is2Conn G (B ∪ B') := hBblk.1.union hB'blk.1 hinter
  have h1 := hBblk.2 (B ∪ B') hU Finset.subset_union_left
  have h2 := hB'blk.2 (B ∪ B') hU Finset.subset_union_right
  exact h2.symm.trans h1

/-- Distinct blocks share at most one vertex. -/
private lemma card_inter_le_one_of_blocks {V : Type*} {G : SimpleGraph V}
    {B₁ B₂ : Finset V} (h₁ : IsBlock G B₁) (h₂ : IsBlock G B₂) (hne : B₁ ≠ B₂) :
    (B₁ ∩ B₂).card ≤ 1 := by
  by_contra h
  have hinter : 2 ≤ (B₁ ∩ B₂).card := by omega
  have hU := h₁.1.union h₂.1 hinter
  exact hne ((h₁.2 _ hU Finset.subset_union_left).symm.trans (h₂.2 _ hU Finset.subset_union_right))

/-- An edge `{u, v}` is `Is2Conn`. -/
private lemma is2Conn_pair {V : Type*} {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    Is2Conn G {u, v} := by
  have hne : u ≠ v := G.ne_of_adj hadj
  refine ⟨by rw [Finset.card_pair hne], ?_, ?_⟩
  · have : Nonempty ({u, v} : Finset V) := ⟨⟨u, by simp⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    rcases Finset.mem_insert.mp a.2 with ha | ha <;>
    rcases Finset.mem_insert.mp b.2 with hb | hb
    · have : a = b := Subtype.ext (ha.trans hb.symm); rw [this]
    · rw [Finset.mem_singleton] at hb
      have hrel : (ind G {u, v}).Adj a b := by change G.Adj a.1 b.1; rw [ha, hb]; exact hadj
      exact hrel.reachable
    · rw [Finset.mem_singleton] at ha
      have hrel : (ind G {u, v}).Adj a b := by change G.Adj a.1 b.1; rw [ha, hb]; exact hadj.symm
      exact hrel.reachable
    · rw [Finset.mem_singleton] at ha hb
      have : a = b := Subtype.ext (ha.trans hb.symm); rw [this]
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have heq : ({w, v} : Finset V).erase w = {v} := by
        ext x; simp only [mem_erase, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h1, rfl | rfl⟩
          · exact absurd rfl h1
          · rfl
        · rintro rfl; exact ⟨hne.symm, Or.inr rfl⟩
      rw [heq]
      have : Nonempty ({v} : Finset V) := ⟨⟨v, by simp⟩⟩
      exact SimpleGraph.Connected.mk fun a b => by
        have : a = b := Subtype.ext ((Finset.mem_singleton.mp a.2).trans
          (Finset.mem_singleton.mp b.2).symm)
        rw [this]
    · rw [Finset.mem_singleton] at hw; subst hw
      have heq : ({u, w} : Finset V).erase w = {u} := by
        ext x; simp only [mem_erase, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h1, rfl | rfl⟩
          · rfl
          · exact absurd rfl h1
        · rintro rfl; exact ⟨hne, Or.inl rfl⟩
      rw [heq]
      have : Nonempty ({u} : Finset V) := ⟨⟨u, by simp⟩⟩
      exact SimpleGraph.Connected.mk fun a b => by
        have : a = b := Subtype.ext ((Finset.mem_singleton.mp a.2).trans
          (Finset.mem_singleton.mp b.2).symm)
        rw [this]

/-- Invariance of `Is2Conn` under graph isomorphism. -/
private lemma is2Conn_map_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (S : Finset V) :
    Is2Conn H (S.map f.toEquiv.toEmbedding) ↔ Is2Conn G S := by
  have map_erase : ∀ v : V,
      (S.map f.toEquiv.toEmbedding).erase (f v) = (S.erase v).map f.toEquiv.toEmbedding := by
    intro v; ext y
    simp only [mem_erase, mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨hne, a, ha, rfl⟩
      exact ⟨a, ⟨fun h => hne (by subst h; rfl), ha⟩, rfl⟩
    · rintro ⟨a, ⟨hne, ha⟩, rfl⟩
      exact ⟨fun h => hne (f.injective h), a, ha, rfl⟩
  constructor
  · rintro ⟨hcard, hconn, hdel⟩
    refine ⟨by simpa using hcard,
      hconn.map (indIsoOfIso f S).symm.toHom (indIsoOfIso f S).symm.surjective, ?_⟩
    intro v hv
    have hv' : f v ∈ S.map f.toEquiv.toEmbedding := Finset.mem_map.mpr ⟨v, hv, rfl⟩
    have hc := hdel (f v) hv'
    rw [map_erase v] at hc
    exact hc.map (indIsoOfIso f (S.erase v)).symm.toHom (indIsoOfIso f (S.erase v)).symm.surjective
  · rintro ⟨hcard, hconn, hdel⟩
    refine ⟨by simpa using hcard,
      hconn.map (indIsoOfIso f S).toHom (indIsoOfIso f S).surjective, ?_⟩
    intro w hw
    rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩
    change (ind H ((S.map f.toEquiv.toEmbedding).erase (f v))).Connected
    rw [map_erase v]
    exact (hdel v hv).map (indIsoOfIso f (S.erase v)).toHom (indIsoOfIso f (S.erase v)).surjective

/-- Equivalence between `Is2Conn G S` and `Is2Conn (ind G S) univ`. -/
private lemma is2Conn_iff_univ {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    Is2Conn G S ↔ Is2Conn (ind G S) Finset.univ := by
  let eAll : ind G S ≃g ind (ind G S) Finset.univ :=
    { toEquiv :=
        { toFun := fun x => ⟨x, Finset.mem_univ _⟩
          invFun := fun x => x.1
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }
  have eDel : ∀ v : S, ind G (S.erase v.1) ≃g ind (ind G S) (Finset.univ.erase v) := fun v =>
    { toEquiv :=
        { toFun := fun y => ⟨⟨y.1, (Finset.mem_erase.mp y.2).2⟩,
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp y.2).1 (congr_arg Subtype.val h),
              Finset.mem_univ _⟩⟩
          invFun := fun x => ⟨x.1.1, Finset.mem_erase.mpr
            ⟨fun h => (Finset.mem_erase.mp x.2).1 (Subtype.ext h), x.1.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }
  constructor
  · rintro ⟨hc, hconn, hdel⟩
    refine ⟨by simpa using hc, hconn.map eAll.toHom eAll.surjective, fun v _ => ?_⟩
    have hc' := (hdel v.1 v.2).map (eDel v).toHom (eDel v).surjective
    convert hc'
  · rintro ⟨hc, hconn, hdel⟩
    refine ⟨by simpa using hc, hconn.map eAll.symm.toHom eAll.symm.surjective, fun v hv => ?_⟩
    have hc' : (ind (ind G S) (Finset.univ.erase ⟨v, hv⟩)).Connected := by
      convert hdel ⟨v, hv⟩ (Finset.mem_univ _)
    exact hc'.map (eDel ⟨v, hv⟩).symm.toHom (eDel ⟨v, hv⟩).symm.surjective

/-- Invariance of `IsBlock` under graph isomorphism. -/
private lemma isBlock_map_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (S : Finset V) :
    IsBlock H (S.map f.toEquiv.toEmbedding) ↔ IsBlock G S := by
  constructor
  · rintro ⟨h2, hmax⟩
    refine ⟨(is2Conn_map_iff f S).mp h2, fun T hT hST => ?_⟩
    have hT' := (is2Conn_map_iff f T).mpr hT
    have hsub : S.map f.toEquiv.toEmbedding ⊆ T.map f.toEquiv.toEmbedding :=
      Finset.map_subset_map.mpr hST
    have heq := hmax _ hT' hsub
    ext x
    have hx := Finset.ext_iff.mp heq (f x)
    simp only [mem_map, Equiv.toEmbedding_apply] at hx
    constructor
    · intro hxT
      obtain ⟨a, haS, hfa⟩ := hx.mp ⟨x, hxT, rfl⟩
      exact f.injective hfa ▸ haS
    · intro hxS
      exact hST hxS
  · rintro ⟨h2, hmax⟩
    refine ⟨(is2Conn_map_iff f S).mpr h2, fun T hT hST => ?_⟩
    let T' := T.map f.symm.toEquiv.toEmbedding
    have hTmap : T'.map f.toEquiv.toEmbedding = T := by
      ext y
      simp only [T', mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; simpa using hb
      · intro hy; exact ⟨f.symm y, ⟨y, hy, rfl⟩, by simp⟩
    have hT' : Is2Conn G T' := by
      rw [← is2Conn_map_iff f T', hTmap]; exact hT
    have hsub : S ⊆ T' := by
      intro x hx
      have hfx : f x ∈ T := hST (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
      exact Finset.mem_map.mpr ⟨f x, hfx, by simp⟩
    have heq := hmax T' hT' hsub
    rw [← hTmap, heq]

/-- Helper: reachability in `ind G U` from a walk in `G` whose support lies in `U`. -/
private lemma reachable_ind_of_walk {V : Type*} {G : SimpleGraph V} {U : Finset V}
    {a b : V} (ha : a ∈ U) (hb : b ∈ U) (p : G.Walk a b)
    (hsupp : ∀ z ∈ p.support, z ∈ U) :
    (ind G U).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
  ⟨p.induce (U : Set V) hsupp⟩

/-- Every non-cut-vertex `u` (with `1 ≤ G.degree u`) lies in a unique block of `G`. -/
private lemma unique_block_of_nonCutVertex {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u : V}
    (hdeg : 1 ≤ G.degree u) (hdel : (G.induce {u}ᶜ).Connected) :
    ∃! B : Finset V, IsBlock G B ∧ u ∈ B := by
  have hnbr : ∃ a : V, G.Adj u a := by
    have hpos : 0 < (G.neighborFinset u).card := by
      rwa [SimpleGraph.card_neighborFinset_eq_degree]
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    exact ⟨a, (SimpleGraph.mem_neighborFinset G u a).mp ha⟩
  obtain ⟨a₀, ha₀⟩ := hnbr
  obtain ⟨B₀, ⟨hB₀, hsub₀⟩, _⟩ := existsUnique_block_of_is2Conn (is2Conn_pair ha₀)
  refine ⟨B₀, ⟨hB₀, hsub₀ (by simp)⟩, fun B₁ ⟨hB₁, hu₁⟩ => ?_⟩
  by_contra hne
  have hinter : B₁ ∩ B₀ = {u} := by
    have hle := card_inter_le_one_of_blocks hB₁ hB₀ hne
    have hu_in : u ∈ B₁ ∩ B₀ := Finset.mem_inter.mpr ⟨hu₁, hsub₀ (by simp)⟩
    have hsub : {u} ⊆ B₁ ∩ B₀ := Finset.singleton_subset_iff.mpr hu_in
    exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hle)).symm
  have hne1 : (B₁.erase u).Nonempty := Finset.card_pos.mp (by
    have := Finset.card_erase_of_mem hu₁; have := hB₁.1.1; omega)
  have hne0 : (B₀.erase u).Nonempty := Finset.card_pos.mp (by
    have := Finset.card_erase_of_mem (hsub₀ (by simp : u ∈ ({u, a₀} : Finset V)))
    have := hB₀.1.1; omega)
  -- Pick a minimum-length *path* in `G - u` between `B₁ \ {u}` and `B₀ \ {u}`.
  let P (l : ℕ) : Prop :=
    ∃ (a b : ({u}ᶜ : Set V)) (p : (G.induce {u}ᶜ).Walk a b),
      p.IsPath ∧ a.1 ∈ B₁.erase u ∧ b.1 ∈ B₀.erase u ∧ p.length = l
  have hexP : ∃ l, P l := by
    obtain ⟨a, ha⟩ := hne1
    obtain ⟨b, hb⟩ := hne0
    obtain ⟨q⟩ := hdel ⟨a, (Finset.mem_erase.mp ha).1⟩ ⟨b, (Finset.mem_erase.mp hb).1⟩
    exact ⟨q.toPath.1.length, ⟨a, _⟩, ⟨b, _⟩, q.toPath.1, q.toPath.2, ha, hb, rfl⟩
  obtain ⟨a, b, p, hpath, ha1, hb0, hplen⟩ := Nat.find_spec hexP
  have hmin : ∀ (a' b' : ({u}ᶜ : Set V)) (q : (G.induce {u}ᶜ).Walk a' b'),
      a'.1 ∈ B₁.erase u → b'.1 ∈ B₀.erase u → p.length ≤ q.length := by
    intro a' b' q ha' hb'
    have hle : Nat.find hexP ≤ q.toPath.1.length :=
      Nat.find_min' hexP ⟨a', b', q.toPath.1, q.toPath.2, ha', hb', rfl⟩
    have hqle : q.toPath.1.length ≤ q.length := SimpleGraph.Walk.length_bypass_le_length q
    omega
  -- Map walk `p` into `G`
  let incU : G.induce {u}ᶜ →g G := (SimpleGraph.Embedding.induce {u}ᶜ).toHom
  let pG : G.Walk (incU a) (incU b) := p.map incU
  let SP : Finset V := pG.support.toFinset
  let U : Finset V := B₁ ∪ B₀ ∪ SP
  have ha_SP : a.1 ∈ SP := List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support pG)
  have hb_SP : b.1 ∈ SP := List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support pG)
  have hu_not_SP : u ∉ SP := by
    intro huSP
    have hu_sup : u ∈ (p.map incU).support := List.mem_toFinset.mp huSP
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hu_sup
    obtain ⟨z, _, hzu⟩ := hu_sup
    exact z.2 hzu
  have hSP_conn : (ind G SP).Connected := by
    have : Nonempty SP := ⟨⟨a.1, ha_SP⟩⟩
    refine SimpleGraph.Connected.mk fun x y => ?_
    have hto_a : ∀ x : SP, (ind G SP).Reachable ⟨a.1, ha_SP⟩ x := by
      intro x
      have hx_mem : x.1 ∈ pG.support := List.mem_toFinset.mp x.2
      exact reachable_ind_of_walk ha_SP x.2 (pG.takeUntil x.1 hx_mem) fun z hz =>
        List.mem_toFinset.mpr (SimpleGraph.Walk.support_takeUntil_subset_support pG hx_mem hz)
    exact (hto_a x).symm.trans (hto_a y)
  have hU_is2 : Is2Conn G U := by
    refine ⟨le_trans hB₁.1.1 (Finset.card_le_card
      (Finset.subset_union_left.trans Finset.subset_union_left)), ?_, ?_⟩
    · have h12 : (ind G (B₁ ∪ B₀)).Connected :=
        connected_union_of_inter hB₁.1.2.1 hB₀.1.2.1 ⟨u, by rw [hinter]; simp⟩
      exact connected_union_of_inter h12 hSP_conn
        ⟨a.1, Finset.mem_inter.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_erase.mp ha1).2, ha_SP⟩⟩
    · intro v hvU
      by_cases hvu : v = u
      · subst hvu
        have heq : U.erase v = B₁.erase v ∪ SP ∪ B₀.erase v := by
          ext x
          simp only [U, mem_erase, mem_union]
          constructor
          · rintro ⟨hne', (h1 | h0) | hp'⟩
            · exact Or.inl (Or.inl ⟨hne', h1⟩)
            · exact Or.inr ⟨hne', h0⟩
            · exact Or.inl (Or.inr hp')
          · rintro ((⟨hne', h1⟩ | hp') | ⟨hne', h0⟩)
            · exact ⟨hne', Or.inl (Or.inl h1)⟩
            · exact ⟨fun h => hu_not_SP (h ▸ hp'), Or.inr hp'⟩
            · exact ⟨hne', Or.inl (Or.inr h0)⟩
        rw [heq]
        have h1p : (ind G (B₁.erase v ∪ SP)).Connected :=
          connected_union_of_inter (hB₁.1.2.2 v hu₁) hSP_conn
            ⟨a.1, Finset.mem_inter.mpr ⟨ha1, ha_SP⟩⟩
        exact connected_union_of_inter h1p (hB₀.1.2.2 v (hsub₀ (by simp)))
          ⟨b.1, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hb_SP, hb0⟩⟩
      · have huU' : u ∈ U.erase v := Finset.mem_erase.mpr
          ⟨Ne.symm hvu, Finset.mem_union_left _ (Finset.mem_union_left _ hu₁)⟩
        have hB1' : (ind G (B₁.erase v)).Connected := by
          by_cases hv1 : v ∈ B₁
          · exact hB₁.1.2.2 v hv1
          · rw [Finset.erase_eq_of_notMem hv1]; exact hB₁.1.2.1
        have hB0' : (ind G (B₀.erase v)).Connected := by
          by_cases hv0 : v ∈ B₀
          · exact hB₀.1.2.2 v hv0
          · rw [Finset.erase_eq_of_notMem hv0]; exact hB₀.1.2.1
        have hB10' : (ind G (B₁.erase v ∪ B₀.erase v)).Connected :=
          connected_union_of_inter hB1' hB0'
            ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨Ne.symm hvu, hu₁⟩,
              Finset.mem_erase.mpr ⟨Ne.symm hvu, hsub₀ (by simp)⟩⟩⟩
        have hsub10 : B₁.erase v ∪ B₀.erase v ⊆ U.erase v := by
          intro x hx
          rcases Finset.mem_union.mp hx with h1 | h0
          · rcases Finset.mem_erase.mp h1 with ⟨hxne, hx1⟩
            exact Finset.mem_erase.mpr ⟨hxne, Finset.mem_union_left _ (Finset.mem_union_left _ hx1)⟩
          · rcases Finset.mem_erase.mp h0 with ⟨hxne, hx0⟩
            exact Finset.mem_erase.mpr ⟨hxne, Finset.mem_union_left _ (Finset.mem_union_right _ hx0)⟩
        let inc10 : ind G (B₁.erase v ∪ B₀.erase v) →g ind G (U.erase v) :=
          ⟨fun z => ⟨z.1, hsub10 z.2⟩, fun h => h⟩
        have hreach_from_10 : ∀ x : U.erase v,
            x.1 ∈ B₁.erase v ∪ B₀.erase v →
            (ind G (U.erase v)).Reachable x ⟨u, huU'⟩ := by
          intro x hx
          obtain ⟨q⟩ := hB10' ⟨x.1, hx⟩ ⟨u, Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨Ne.symm hvu, hu₁⟩)⟩
          exact ⟨q.map inc10⟩
        have : Nonempty (U.erase v) := ⟨⟨u, huU'⟩⟩
        refine SimpleGraph.Connected.mk fun x y => ?_
        have hto_u : ∀ x : U.erase v,
            (ind G (U.erase v)).Reachable x ⟨u, huU'⟩ := by
          intro x
          have hxne : x.1 ≠ v := (Finset.mem_erase.mp x.2).1
          rcases Finset.mem_union.mp (Finset.mem_erase.mp x.2).2 with hx10 | hxSP
          · exact hreach_from_10 x (by
              rcases Finset.mem_union.mp hx10 with h1 | h0
              · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxne, h1⟩)
              · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxne, h0⟩))
          · have hx_sup : x.1 ∈ (p.map incU).support := List.mem_toFinset.mp hxSP
            rw [SimpleGraph.Walk.support_map, List.mem_map] at hx_sup
            obtain ⟨zx, hzx_sup, hzx_eq⟩ := hx_sup
            by_cases hv_pre : (⟨v, hvu⟩ : ({u}ᶜ : Set V)) ∈ (p.takeUntil zx hzx_sup).support
            · have hv_not_drop : (⟨v, hvu⟩ : ({u}ᶜ : Set V)) ∉ (p.dropUntil zx hzx_sup).support := by
                intro hv_drop
                have hnd : p.support.Nodup := hpath.support_nodup
                have hsp := congr_arg SimpleGraph.Walk.support (p.take_spec hzx_sup)
                rw [SimpleGraph.Walk.support_append] at hsp
                rw [← hsp] at hnd
                have htail : (⟨v, hvu⟩ : ({u}ᶜ : Set V)) ∈ (p.dropUntil zx hzx_sup).support.tail := by
                  cases hd : (p.dropUntil zx hzx_sup).support with
                  | nil => exact absurd (hd ▸ hv_drop) List.not_mem_nil
                  | cons hd0 tl =>
                    have hhd : hd0 = zx := by
                      have := SimpleGraph.Walk.head_support (p.dropUntil zx hzx_sup)
                      simp [hd] at this
                      exact this
                    rcases List.mem_cons.mp (hd ▸ hv_drop) with heq | hmem
                    · exfalso
                      exact hxne (hzx_eq.symm.trans (congr_arg Subtype.val (heq.trans hhd)).symm)
                    · exact hmem
                have hdisj_nd := (List.nodup_append.mp hnd).2.2
                exact hdisj_nd _ hv_pre _ htail rfl
              have hvb : b.1 ≠ v := by
                intro hbv
                have hbe : b = (⟨v, hvu⟩ : ({u}ᶜ : Set V)) := Subtype.ext hbv
                have hb_mem : b ∈ (p.dropUntil zx hzx_sup).support :=
                  SimpleGraph.Walk.end_mem_support _
                exact hv_not_drop (hbe ▸ hb_mem)
              have hbU' : b.1 ∈ U.erase v := Finset.mem_erase.mpr
                ⟨hvb, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mp hb0).2)⟩
              have hq_reach : (ind G (U.erase v)).Reachable x ⟨b.1, hbU'⟩ := by
                let q : G.Walk (incU zx) (incU b) := (p.dropUntil zx hzx_sup).map incU
                have hzxU' : incU zx ∈ U.erase v := hzx_eq.symm ▸ x.2
                have hbU'' : incU b ∈ U.erase v := hbU'
                have hq0 : (ind G (U.erase v)).Reachable ⟨incU zx, hzxU'⟩ ⟨incU b, hbU''⟩ :=
                  reachable_ind_of_walk hzxU' hbU'' q fun z hz => by
                    dsimp only [q] at hz
                    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
                    obtain ⟨w, hw, rfl⟩ := hz
                    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_union_right _ ?_⟩
                    · intro hwu
                      have hwe : w = ⟨v, hvu⟩ := Subtype.ext hwu
                      exact hv_not_drop (hwe ▸ hw)
                    · rw [List.mem_toFinset]
                      change incU w ∈ (p.map incU).support
                      rw [SimpleGraph.Walk.support_map, List.mem_map]
                      exact ⟨w, SimpleGraph.Walk.support_dropUntil_subset_support p hzx_sup hw, rfl⟩
                have hx_eq : x = ⟨incU zx, hzxU'⟩ := Subtype.ext hzx_eq.symm
                rw [hx_eq]; exact hq0
              exact hq_reach.trans (hreach_from_10 ⟨b.1, hbU'⟩
                (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hvb, (Finset.mem_erase.mp hb0).2⟩)))
            · have hva : a.1 ≠ v := by
                intro hav
                have hae : a = (⟨v, hvu⟩ : ({u}ᶜ : Set V)) := Subtype.ext hav
                have ha_mem : a ∈ (p.takeUntil zx hzx_sup).support :=
                  SimpleGraph.Walk.start_mem_support _
                exact hv_pre (hae ▸ ha_mem)
              have haU' : a.1 ∈ U.erase v := Finset.mem_erase.mpr
                ⟨hva, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mp ha1).2)⟩
              have hq_reach : (ind G (U.erase v)).Reachable ⟨a.1, haU'⟩ x := by
                let q : G.Walk (incU a) (incU zx) := (p.takeUntil zx hzx_sup).map incU
                have hzxU' : incU zx ∈ U.erase v := hzx_eq.symm ▸ x.2
                have haU'' : incU a ∈ U.erase v := haU'
                have hq0 : (ind G (U.erase v)).Reachable ⟨incU a, haU''⟩ ⟨incU zx, hzxU'⟩ :=
                  reachable_ind_of_walk haU'' hzxU' q fun z hz => by
                    dsimp only [q] at hz
                    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
                    obtain ⟨w, hw, rfl⟩ := hz
                    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_union_right _ ?_⟩
                    · intro hwu
                      have hwe : w = ⟨v, hvu⟩ := Subtype.ext hwu
                      exact hv_pre (hwe ▸ hw)
                    · rw [List.mem_toFinset]
                      change incU w ∈ (p.map incU).support
                      rw [SimpleGraph.Walk.support_map, List.mem_map]
                      exact ⟨w, SimpleGraph.Walk.support_takeUntil_subset_support p hzx_sup hw, rfl⟩
                have hx_eq : x = ⟨incU zx, hzxU'⟩ := Subtype.ext hzx_eq.symm
                rw [hx_eq]; exact hq0
              exact hq_reach.symm.trans (hreach_from_10 ⟨a.1, haU'⟩
                (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hva, (Finset.mem_erase.mp ha1).2⟩)))
        exact (hto_u x).trans (hto_u y).symm
  have hU_eq : U = B₁ := hB₁.2 U hU_is2
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have hb_in_B1 : b.1 ∈ B₁ := hU_eq ▸ Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_erase.mp hb0).2)
  have hb_inter : b.1 ∈ B₁ ∩ B₀ := Finset.mem_inter.mpr ⟨hb_in_B1, (Finset.mem_erase.mp hb0).2⟩
  rw [hinter, Finset.mem_singleton] at hb_inter
  exact b.2 hb_inter

/-! ## Part 3: Kelly's Lemma and deck-invariance of `numBlocksOfSize` -/

/-- Number of blocks of `G` of cardinality `s`. -/
noncomputable def numBlocksOfSize {V : Type*} [Fintype V] (G : SimpleGraph V) (s : ℕ) : ℕ :=
  (Finset.univ.filter fun B : Finset V => IsBlock G B ∧ B.card = s).card

/-- `numBlocksOfSize` is preserved under graph isomorphism. -/
private lemma numBlocksOfSize_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (s : ℕ) :
    numBlocksOfSize G s = numBlocksOfSize H s := by
  unfold numBlocksOfSize
  refine Finset.card_bij (fun B _ => B.map f.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro B hB
    simp only [mem_filter, mem_univ, true_and] at hB ⊢
    exact ⟨(isBlock_map_iff f B).mpr hB.1, by simpa using hB.2⟩
  · intro B₁ _ B₂ _ h
    exact Finset.map_injective f.toEquiv.toEmbedding h
  · intro B hB
    simp only [mem_filter, mem_univ, true_and] at hB
    have hmap : (B.map f.symm.toEquiv.toEmbedding).map f.toEquiv.toEmbedding = B := by
      ext y
      simp only [mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; simpa using hb
      · intro hy; exact ⟨f.symm y, ⟨y, hy, rfl⟩, by simp⟩
    refine ⟨B.map f.symm.toEquiv.toEmbedding, ?_, hmap⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨(isBlock_map_iff f _).mp (hmap.symm ▸ hB.1), by simpa using hB.2⟩

/-- Effect of deleting a non-cut-vertex `u` (lying in unique block `Bu`) on `numBlocksOfSize`. -/
private lemma numBlocksOfSize_del_nonCutVertex {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u : V} {Bu : Finset V}
    (hdeg : 1 ≤ G.degree u) (hdel : (G.induce {u}ᶜ).Connected)
    (hBu : IsBlock G Bu) (huBu : u ∈ Bu) :
    (∀ s, Bu.card < s → numBlocksOfSize (G.induce {u}ᶜ) s = numBlocksOfSize G s) ∧
    numBlocksOfSize (G.induce {u}ᶜ) Bu.card + 1 = numBlocksOfSize G Bu.card := by
  have huniq : ∀ B : Finset V, IsBlock G B → u ∈ B → B = Bu := by
    obtain ⟨B₀, _, hB₀⟩ := unique_block_of_nonCutVertex hdeg hdel
    intro B hB huB
    exact (hB₀ B ⟨hB, huB⟩).trans (hB₀ Bu ⟨hBu, huBu⟩).symm
  let lift : Finset ({u}ᶜ : Set V) ↪ Finset V :=
    ⟨fun C => C.map ⟨Subtype.val, Subtype.val_injective⟩,
     Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩⟩
  have hlift_iso : ∀ C : Finset ({u}ᶜ : Set V),
      ind (G.induce {u}ᶜ) C ≃g ind G (lift C) := fun C =>
    { toEquiv :=
        { toFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y =>
            let h := Finset.mem_map.mp y.2
            ⟨h.choose, h.choose_spec.1⟩
          left_inv := fun x => by
            ext
            exact (Finset.mem_map.mp (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩ :
              x.1.1 ∈ lift C)).choose_spec.2
          right_inv := fun y => by
            ext
            exact (Finset.mem_map.mp y.2).choose_spec.2 }
      map_rel_iff' := Iff.rfl }
  have hlift_is2 : ∀ C : Finset ({u}ᶜ : Set V),
      Is2Conn (G.induce {u}ᶜ) C ↔ Is2Conn G (lift C) := by
    intro C
    have hcard_eq : (lift C).card = C.card := Finset.card_map _
    have herase : ∀ w : ({u}ᶜ : Set V), (lift C).erase w.1 = lift (C.erase w) := by
      intro w; ext y
      simp only [lift, Function.Embedding.coeFn_mk, mem_erase, mem_map]
      constructor
      · rintro ⟨hne, z, hz, rfl⟩
        exact ⟨z, ⟨fun h => hne (congr_arg Subtype.val h), hz⟩, rfl⟩
      · rintro ⟨z, ⟨hne, hzC⟩, rfl⟩
        exact ⟨fun h => hne (Subtype.ext h), z, hzC, rfl⟩
    constructor
    · rintro ⟨hc, hconn, hdelC⟩
      refine ⟨by rw [hcard_eq]; exact hc, hconn.map (hlift_iso C).toHom (hlift_iso C).surjective, ?_⟩
      intro v hv
      rcases Finset.mem_map.mp hv with ⟨w, hw, rfl⟩
      change (ind G ((lift C).erase w.1)).Connected
      rw [herase w]
      have hdw : (ind (G.induce {u}ᶜ) (C.erase w)).Connected := by convert hdelC w hw
      exact hdw.map (hlift_iso (C.erase w)).toHom (hlift_iso (C.erase w)).surjective
    · rintro ⟨hc, hconn, hdelC⟩
      refine ⟨by rw [← hcard_eq]; exact hc,
        hconn.map (hlift_iso C).symm.toHom (hlift_iso C).symm.surjective, ?_⟩
      intro w hw
      have hc' := hdelC w.1 (Finset.mem_map.mpr ⟨w, hw, rfl⟩)
      rw [herase w] at hc'
      have := hc'.map (hlift_iso (C.erase w)).symm.toHom (hlift_iso (C.erase w)).symm.surjective
      convert this
  have hbij : ∀ s, Bu.card ≤ s →
      numBlocksOfSize (G.induce {u}ᶜ) s =
      ((Finset.univ.filter fun B : Finset V => IsBlock G B ∧ B.card = s).erase Bu).card := by
    intro s hs
    unfold numBlocksOfSize
    refine Finset.card_bij (fun C _ => lift C) ?_ ?_ ?_
    · intro C hC
      simp only [mem_filter, mem_univ, true_and] at hC
      have hC2 : Is2Conn G (lift C) := (hlift_is2 C).mp hC.1.1
      obtain ⟨B, ⟨hB, hsub⟩, _⟩ := existsUnique_block_of_is2Conn hC2
      have hu_not_C : u ∉ lift C := by
        intro huC
        rcases Finset.mem_map.mp huC with ⟨w, _, hw⟩
        exact w.2 hw
      have hBne : B ≠ Bu := by
        intro hBeq
        subst B
        have hlt : (lift C).card < Bu.card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hu_not_C (heq ▸ huBu)⟩)
        have hlc : (lift C).card = C.card := Finset.card_map _
        omega
      have hu_not_B : u ∉ B := fun huB => hBne (huniq B hB huB)
      let B' : Finset ({u}ᶜ : Set V) := Finset.univ.filter fun x => x.1 ∈ B
      have hliftB' : lift B' = B := by
        ext y
        simp only [lift, B', Function.Embedding.coeFn_mk, mem_map, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact hw
        · intro hy; exact ⟨⟨y, fun h => hu_not_B (h ▸ hy)⟩, hy, rfl⟩
      have hB'2 : Is2Conn (G.induce {u}ᶜ) B' := (hlift_is2 B').mpr (hliftB'.symm ▸ hB.1)
      have hCB' : C ⊆ B' := by
        intro w hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (Finset.mem_map.mpr ⟨w, hw, rfl⟩)⟩
      have hCeqB' : B' = C := hC.1.2 B' hB'2 hCB'
      have hliftC : lift C = B := by rw [← hCeqB', hliftB']
      rw [hliftC]
      refine Finset.mem_erase.mpr ⟨hBne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB, ?_⟩⟩
      have hlc : (lift C).card = C.card := Finset.card_map _
      rw [hliftC, hC.2] at hlc
      exact hlc
    · intro C₁ _ C₂ _ h
      exact lift.injective h
    · intro B hB
      rcases Finset.mem_erase.mp hB with ⟨hBne, hBmem⟩
      rcases (Finset.mem_filter.mp hBmem).2 with ⟨hBblk, hBcard⟩
      have hu_not_B : u ∉ B := fun huB => hBne (huniq B hBblk huB)
      let B' : Finset ({u}ᶜ : Set V) := Finset.univ.filter fun x => x.1 ∈ B
      have hliftB' : lift B' = B := by
        ext y
        simp only [lift, B', Function.Embedding.coeFn_mk, mem_map, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact hw
        · intro hy; exact ⟨⟨y, fun h => hu_not_B (h ▸ hy)⟩, hy, rfl⟩
      refine ⟨B', ?_, hliftB'⟩
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨⟨(hlift_is2 B').mpr (hliftB'.symm ▸ hBblk.1), fun T hT hBT => ?_⟩, ?_⟩
      · have hT2 : Is2Conn G (lift T) := (hlift_is2 T).mp hT
        have hsub : B ⊆ lift T := by
          rw [← hliftB']
          exact Finset.map_subset_map.mpr hBT
        have heq := hBblk.2 (lift T) hT2 hsub
        exact lift.injective (heq.trans hliftB'.symm)
      · have hcard_eq : (lift B').card = B'.card := Finset.card_map _
        rw [hliftB'] at hcard_eq
        omega
  constructor
  · intro s hs
    rw [hbij s (le_of_lt hs)]
    unfold numBlocksOfSize
    rw [Finset.erase_eq_of_notMem]
    simp only [mem_filter, mem_univ, true_and, not_and]
    intro _ heq; omega
  · rw [hbij Bu.card le_rfl]
    unfold numBlocksOfSize
    exact Finset.card_erase_add_one
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBu, rfl⟩)

/-- Graph isomorphism setoid on `SimpleGraph (Fin r)`. -/
private def isoSetoid (r : ℕ) : Setoid (SimpleGraph (Fin r)) where
  r F₁ F₂ := Nonempty (F₁ ≃g F₂)
  iseqv :=
    ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩,
     fun ⟨f⟩ => ⟨f.symm⟩,
     fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

/-- Canonical quotient class of an induced subgraph of cardinality `r`. -/
private noncomputable def toQuot {U : Type*} [Fintype U] (X : SimpleGraph U) (r : ℕ)
    (B : Finset U) : Quotient (isoSetoid r) :=
  if h : B.card = r then
    Quotient.mk (isoSetoid r)
      ((ind X B).comap (Fintype.equivFinOfCardEq (by simpa using h)).symm)
  else Quotient.mk (isoSetoid r) ⊥

private lemma toQuot_iso {U : Type*} [Fintype U] (X : SimpleGraph U) {r : ℕ}
    (B : Finset U) (h : B.card = r) :
    Nonempty (ind X B ≃g (toQuot X r B).out) := by
  let e : B ≃ Fin r := Fintype.equivFinOfCardEq (by simpa using h)
  have hmk : toQuot X r B = Quotient.mk (isoSetoid r) ((ind X B).comap e.symm) := by
    simp only [toQuot, dif_pos h, e]
  have f1 : ind X B ≃g (ind X B).comap e.symm :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp [SimpleGraph.comap_adj] }
  have heq : Quotient.mk (isoSetoid r) ((ind X B).comap e.symm) =
      Quotient.mk (isoSetoid r) (toQuot X r B).out := by
    rw [← hmk, Quotient.out_eq]
  have h2 : Nonempty (((ind X B).comap e.symm) ≃g (toQuot X r B).out) :=
    Quotient.exact heq
  obtain ⟨f2⟩ := h2
  exact ⟨f1.trans f2⟩

/-- Number of induced subgraphs of `G` isomorphic to `F`. -/
noncomputable def cntIso {V : Type*} [Fintype V] (G : SimpleGraph V)
    {m : ℕ} (F : SimpleGraph (Fin m)) : ℕ :=
  (Finset.univ.filter fun S : Finset V => Nonempty (ind G S ≃g F)).card

/-- Number of blocks of `G` isomorphic to `F`. -/
noncomputable def cntBlockIso {V : Type*} [Fintype V] (G : SimpleGraph V)
    {m : ℕ} (F : SimpleGraph (Fin m)) : ℕ :=
  (Finset.univ.filter fun B : Finset V => IsBlock G B ∧ Nonempty (ind G B ≃g F)).card

/-- `cntIso` is preserved under graph isomorphism of the host graph. -/
private lemma cntIso_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {m : ℕ} (F : SimpleGraph (Fin m)) :
    cntIso G F = cntIso H F := by
  unfold cntIso
  refine Finset.card_bij (fun S _ => S.map f.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS ⊢
    obtain ⟨g⟩ := hS
    exact ⟨(indIsoOfIso f S).symm.trans g⟩
  · intro S₁ _ S₂ _ h; exact Finset.map_injective f.toEquiv.toEmbedding h
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT
    obtain ⟨g⟩ := hT
    let S := T.map f.symm.toEquiv.toEmbedding
    have hmap : S.map f.toEquiv.toEmbedding = T := by
      ext y
      simp only [S, mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; simpa using hb
      · intro hy; exact ⟨f.symm y, ⟨y, hy, rfl⟩, by simp⟩
    refine ⟨S, ?_, hmap⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨(indIsoOfIso f S).trans ((indIsoOfEq H hmap).trans g)⟩

/-- If `F` is not `Is2Conn`, then `cntBlockIso X F = 0`. -/
private lemma cntBlockIso_eq_zero_of_not_is2Conn {U : Type*} [Fintype U]
    (X : SimpleGraph U) {r : ℕ} (F : SimpleGraph (Fin r)) (hn2 : ¬ Is2Conn F Finset.univ) :
    cntBlockIso X F = 0 := by
  unfold cntBlockIso
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro B _ ⟨hBblk, ⟨g⟩⟩
  apply hn2
  have hB2 : Is2Conn (ind X B) Finset.univ := (is2Conn_iff_univ X B).mp hBblk.1
  have hmap : (Finset.univ : Finset B).map g.toEquiv.toEmbedding = Finset.univ := by
    ext x
    simp only [mem_map, mem_univ, true_and, Equiv.toEmbedding_apply, iff_true]
    exact ⟨g.symm x, by simp⟩
  rw [← hmap, is2Conn_map_iff g Finset.univ]
  exact hB2

/-- `numBlocksOfSize X s` equals the sum of `cntBlockIso X q.out` over all isomorphism classes. -/
private lemma numBlocksOfSize_eq_sum_cntBlockIso {U : Type*} [Fintype U]
    (X : SimpleGraph U) (s : ℕ) :
    numBlocksOfSize X s = ∑ q : Quotient (isoSetoid s), cntBlockIso X q.out := by
  unfold numBlocksOfSize
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := toQuot X s)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.card_eq_sum_ones]
  unfold cntBlockIso
  congr 1; ext B
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨hblk, hBs⟩, hBq⟩
    obtain ⟨f⟩ := toQuot_iso X B hBs
    rw [hBq] at f; exact ⟨hblk, ⟨f⟩⟩
  · rintro ⟨hblk, ⟨f⟩⟩
    have hBs : B.card = s := by simpa using Fintype.card_congr f.toEquiv
    refine ⟨⟨hblk, hBs⟩, ?_⟩
    obtain ⟨g⟩ := toQuot_iso X B hBs
    have hrel : (isoSetoid s).r (toQuot X s B).out q.out := ⟨g.symm.trans f⟩
    have hqeq : Quotient.mk (isoSetoid s) (toQuot X s B).out = Quotient.mk (isoSetoid s) q.out :=
      Quotient.sound hrel
    simpa [Quotient.out_eq] using hqeq

/-- Kelly's Lemma: for `m < |V|`, `(n - m) * cntIso G F = ∑ v, cntIso (G - v) F`. -/
private lemma kelly_lemma {V : Type*} [Fintype V] (G : SimpleGraph V)
    {m : ℕ} (F : SimpleGraph (Fin m)) :
    (Fintype.card V - m) * cntIso G F = ∑ v : V, cntIso (G.induce {v}ᶜ) F := by
  let P := Finset.univ.filter fun p : V × Finset V =>
    p.1 ∉ p.2 ∧ Nonempty (ind G p.2 ≃g F)
  have h1 : P.card = (Fintype.card V - m) * cntIso G F := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := Prod.snd) (t := Finset.univ.filter fun S : Finset V => Nonempty (ind G S ≃g F))
      (fun p hp => by
        simp only [P, mem_filter, mem_univ, true_and] at hp ⊢
        exact hp.2)]
    have hconst : ∀ S ∈ Finset.univ.filter (fun S : Finset V => Nonempty (ind G S ≃g F)),
        (∑ _p ∈ P.filter (fun p => p.2 = S), 1) = Fintype.card V - m := by
      intro S hS
      simp only [mem_filter, mem_univ, true_and] at hS
      obtain ⟨g⟩ := hS
      have hScard : S.card = m := by
        have := Fintype.card_congr g.toEquiv
        simpa using this
      rw [← Finset.card_eq_sum_ones]
      have hbij : (P.filter fun p => p.2 = S).card = (Finset.univ \ S).card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp
          simp only [P, mem_filter, mem_univ, true_and] at hp
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp.2 ▸ hp.1.1⟩
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [mem_filter] at hp₁ hp₂
          exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
        · intro v hv
          refine ⟨(v, S), ?_, rfl⟩
          simp only [P, mem_filter, mem_univ, true_and]
          exact ⟨⟨(Finset.mem_sdiff.mp hv).2, ⟨g⟩⟩, trivial⟩
      rw [hbij, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hScard]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    rfl
  have h2 : P.card = ∑ v : V, cntIso (G.induce {v}ᶜ) F := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := Prod.fst) (t := (Finset.univ : Finset V)) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.card_eq_sum_ones]
    unfold cntIso
    symm
    refine Finset.card_bij
      (fun C _ => (v, C.map ⟨Subtype.val, Subtype.val_injective⟩)) ?_ ?_ ?_
    · intro C hC
      simp only [P, mem_filter, mem_univ, true_and] at hC ⊢
      obtain ⟨g⟩ := hC
      let S : Finset V := C.map ⟨Subtype.val, Subtype.val_injective⟩
      have hvS : v ∉ S := by
        intro h; rcases Finset.mem_map.mp h with ⟨z, _, hz⟩; exact z.2 hz
      refine ⟨⟨hvS, ?_⟩, trivial⟩
      let e : ind G S ≃g ind (G.induce {v}ᶜ) C :=
        { toEquiv :=
            { toFun := fun z => ⟨⟨z.1, fun h => hvS (h ▸ z.2)⟩, by
                rcases Finset.mem_map.mp z.2 with ⟨a, ha, hval⟩
                have : a = ⟨z.1, fun h => hvS (h ▸ z.2)⟩ := Subtype.ext hval
                exact this ▸ ha⟩
              invFun := fun z => ⟨z.1.1, Finset.mem_map.mpr ⟨z.1, z.2, rfl⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          map_rel_iff' := Iff.rfl }
      exact ⟨e.trans g⟩
    · intro C₁ _ C₂ _ h
      have hs : C₁.map ⟨Subtype.val, Subtype.val_injective⟩ =
          C₂.map ⟨Subtype.val, Subtype.val_injective⟩ := congr_arg Prod.snd h
      exact Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ hs
    · intro p hp
      simp only [P, mem_filter, mem_univ, true_and] at hp
      obtain ⟨⟨hvn, ⟨g⟩⟩, rfl⟩ := hp
      let C : Finset ({p.1}ᶜ : Set V) := Finset.univ.filter fun x => x.1 ∈ p.2
      have hmap : C.map ⟨Subtype.val, Subtype.val_injective⟩ = p.2 := by
        ext x
        simp only [C, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact hw
        · intro hx; exact ⟨⟨x, fun h => hvn (h ▸ hx)⟩, hx, rfl⟩
      refine ⟨C, ?_, Prod.ext rfl hmap⟩
      simp only [mem_filter, mem_univ, true_and]
      let e : ind (G.induce {p.1}ᶜ) C ≃g ind G p.2 :=
        { toEquiv :=
            { toFun := fun z => ⟨z.1.1, (Finset.mem_filter.mp z.2).2⟩
              invFun := fun z => ⟨⟨z.1, fun h => hvn (h ▸ z.2)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          map_rel_iff' := Iff.rfl }
      exact ⟨e.trans g⟩
  omega

/-- Under hypomorphism, `cntIso G F = cntIso H F` for all `m < |V|`. -/
private lemma cntIso_eq_of_hypomorphic {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (σ : V ≃ W) (hcards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    {m : ℕ} (hm : m < Fintype.card V) (F : SimpleGraph (Fin m)) :
    cntIso G F = cntIso H F := by
  have hVeq : Fintype.card V = Fintype.card W := Fintype.card_congr σ
  have hG := kelly_lemma G F
  have hH := kelly_lemma H F
  have hsum : ∑ v : V, cntIso (G.induce {v}ᶜ) F = ∑ w : W, cntIso (H.induce {w}ᶜ) F := by
    calc ∑ v : V, cntIso (G.induce {v}ᶜ) F
        = ∑ v : V, cntIso (H.induce {σ v}ᶜ) F := by
          refine Finset.sum_congr rfl fun v _ => ?_
          obtain ⟨f⟩ := hcards v
          exact cntIso_eq_of_iso f F
      _ = ∑ w : W, cntIso (H.induce {w}ᶜ) F := Fintype.sum_equiv σ _ _ (fun _ => rfl)
  rw [← hVeq] at hH
  have hmul : (Fintype.card V - m) * cntIso G F = (Fintype.card V - m) * cntIso H F := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Fintype.card V - m) hmul

/-- Decomposition of `cntIso G F` by unique containing block when `F` is `Is2Conn` and `G` is separable. -/
private lemma cntIso_eq_cntBlockIso_add_sum {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hcut : ∃ c : V, ¬ (G.induce {c}ᶜ).Connected)
    {m : ℕ} (hmV : m < Fintype.card V) (F : SimpleGraph (Fin m)) (hF2 : Is2Conn F Finset.univ) :
    cntIso G F = cntBlockIso G F +
      ∑ r ∈ Finset.Ioo m (Fintype.card V),
        ∑ q : Quotient (isoSetoid r), cntBlockIso G q.out * cntIso q.out F := by
  have hblk_lt : ∀ B : Finset V, IsBlock G B → B.card < Fintype.card V := by
    intro B hB
    have hle : B.card ≤ Fintype.card V := Finset.card_le_univ B
    refine lt_of_le_of_ne hle fun heq => ?_
    have hBuniv : B = Finset.univ := Finset.eq_univ_of_card B heq
    obtain ⟨c, hc⟩ := hcut
    have hconn := hB.1.2.2 c (hBuniv ▸ Finset.mem_univ c)
    rw [hBuniv] at hconn
    exact hc (hconn.map (delIso G c).symm.toHom (delIso G c).symm.surjective)
  have hS_is2 : ∀ S : Finset V, Nonempty (ind G S ≃g F) → Is2Conn G S := by
    intro S ⟨g⟩
    have hmap : (Finset.univ : Finset S).map g.toEquiv.toEmbedding = Finset.univ := by
      ext x
      simp only [mem_map, mem_univ, true_and, Equiv.toEmbedding_apply, iff_true]
      exact ⟨g.symm x, by simp⟩
    have hF' : Is2Conn (ind G S) Finset.univ := by
      rw [← is2Conn_map_iff g Finset.univ, hmap]; exact hF2
    exact (is2Conn_iff_univ G S).mpr hF'
  let allS := Finset.univ.filter fun S : Finset V => Nonempty (ind G S ≃g F)
  let allB := Finset.univ.filter fun B : Finset V => IsBlock G B
  let owner (S : Finset V) : Finset V :=
    if h : Is2Conn G S then (existsUnique_block_of_is2Conn h).choose else ∅
  have howner_spec : ∀ S ∈ allS, IsBlock G (owner S) ∧ S ⊆ owner S := by
    intro S hS
    have h2 := hS_is2 S (Finset.mem_filter.mp hS).2
    simp only [owner, dif_pos h2]
    exact (existsUnique_block_of_is2Conn h2).choose_spec.1
  have howner_eq : ∀ S ∈ allS, ∀ B : Finset V, IsBlock G B → S ⊆ B → owner S = B := by
    intro S hS B hB hSB
    have h2 := hS_is2 S (Finset.mem_filter.mp hS).2
    simp only [owner, dif_pos h2]
    exact ((existsUnique_block_of_is2Conn h2).choose_spec.2 B ⟨hB, hSB⟩).symm
  have hpart : cntIso G F = ∑ B ∈ allB, cntIso (ind G B) F := by
    unfold cntIso
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := owner) (t := allB) (fun S hS => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (howner_spec S hS).1⟩)]
    refine Finset.sum_congr rfl fun B hB => ?_
    have hBblk : IsBlock G B := (Finset.mem_filter.mp hB).2
    rw [← Finset.card_eq_sum_ones]
    symm
    refine Finset.card_bij
      (fun C _ => C.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_ ?_
    · intro C hC
      simp only [mem_filter, mem_univ, true_and] at hC
      obtain ⟨g⟩ := hC
      let S : Finset V := C.map ⟨Subtype.val, Subtype.val_injective⟩
      have hSB : S ⊆ B := fun x hx => by
        rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩; exact a.2
      have hSall : S ∈ allS := by
        simp only [allS, mem_filter, mem_univ, true_and]
        let e : ind G S ≃g ind (ind G B) C :=
          { toEquiv :=
              { toFun := fun z => ⟨⟨z.1, hSB z.2⟩, by
                  rcases Finset.mem_map.mp z.2 with ⟨a, ha, hval⟩
                  have : a = ⟨z.1, hSB z.2⟩ := Subtype.ext hval
                  exact this ▸ ha⟩
                invFun := fun z => ⟨z.1.1, Finset.mem_map.mpr ⟨z.1, z.2, rfl⟩⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            map_rel_iff' := Iff.rfl }
        exact ⟨e.trans g⟩
      exact Finset.mem_filter.mpr ⟨hSall, howner_eq S hSall B hBblk hSB⟩
    · intro C₁ _ C₂ _ h
      exact Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ h
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSall, hown⟩
      have hSB : S ⊆ B := hown ▸ (howner_spec S hSall).2
      obtain ⟨g⟩ := (Finset.mem_filter.mp hSall).2
      let C : Finset B := Finset.univ.filter fun x => x.1 ∈ S
      have hmap : C.map ⟨Subtype.val, Subtype.val_injective⟩ = S := by
        ext x
        simp only [C, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact hw
        · intro hx; exact ⟨⟨x, hSB hx⟩, hx, rfl⟩
      refine ⟨C, ?_, hmap⟩
      simp only [mem_filter, mem_univ, true_and]
      let e : ind (ind G B) C ≃g ind G S :=
        { toEquiv :=
            { toFun := fun z => ⟨z.1.1, (Finset.mem_filter.mp z.2).2⟩
              invFun := fun z => ⟨⟨z.1, hSB z.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          map_rel_iff' := Iff.rfl }
      exact ⟨e.trans g⟩
  rw [hpart]
  have hsum_card : ∑ B ∈ allB, cntIso (ind G B) F =
      ∑ r ∈ Finset.Ico m (Fintype.card V),
        ∑ B ∈ allB.filter (fun B => B.card = r), cntIso (ind G B) F := by
    have hzero : ∀ B ∈ allB, B.card < m → cntIso (ind G B) F = 0 := by
      intro B _ hlt
      unfold cntIso
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro C _ ⟨g⟩
      have hc : C.card = m := by simpa using Fintype.card_congr g.toEquiv
      have hcle : C.card ≤ B.card := by simpa using Finset.card_le_univ C
      omega
    have hfilt : ∑ B ∈ allB, cntIso (ind G B) F =
        ∑ B ∈ allB.filter (fun B => m ≤ B.card), cntIso (ind G B) F := by
      rw [← Finset.sum_filter_add_sum_filter_not allB (fun B => m ≤ B.card)]
      have hz : ∑ B ∈ allB.filter (fun B => ¬ m ≤ B.card), cntIso (ind G B) F = 0 :=
        Finset.sum_eq_zero fun B hB => hzero B (Finset.mem_filter.mp hB).1
          (by have := (Finset.mem_filter.mp hB).2; omega)
      omega
    rw [hfilt, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (t := Finset.Ico m (Fintype.card V))]
    · refine Finset.sum_congr rfl fun r hr => ?_
      congr 1; ext B
      simp only [mem_filter, Finset.mem_Ico] at hr ⊢
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.symm ▸ hr.1⟩, h2⟩
    · intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBall, hge⟩
      exact Finset.mem_Ico.mpr ⟨hge, hblk_lt B (Finset.mem_filter.mp hBall).2⟩
  rw [hsum_card]
  have hsplit : Finset.Ico m (Fintype.card V) = insert m (Finset.Ioo m (Fintype.card V)) := by
    ext r; simp only [mem_Ico, mem_insert, mem_Ioo]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  congr 1
  · have hterm : ∀ B ∈ allB.filter (fun B => B.card = m),
        cntIso (ind G B) F = if Nonempty (ind G B ≃g F) then 1 else 0 := by
      intro B hB
      have hBm : B.card = m := (Finset.mem_filter.mp hB).2
      unfold cntIso
      split_ifs with h
      · obtain ⟨g⟩ := h
        have heq : (Finset.univ.filter fun C : Finset B => Nonempty (ind (ind G B) C ≃g F)) =
            {Finset.univ} := by
          ext C
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · rintro ⟨g'⟩
            have hCm : C.card = m := by simpa using Fintype.card_congr g'.toEquiv
            exact Finset.eq_univ_of_card C (by simpa [hBm] using hCm)
          · rintro rfl
            let e : ind (ind G B) Finset.univ ≃g ind G B :=
              { toEquiv :=
                  { toFun := fun x => x.1
                    invFun := fun x => ⟨x, Finset.mem_univ _⟩
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl }
                map_rel_iff' := Iff.rfl }
            exact ⟨e.trans g⟩
        rw [heq, Finset.card_singleton]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro C _ ⟨g'⟩
        have hCm : C.card = m := by simpa using Fintype.card_congr g'.toEquiv
        have hCu : C = Finset.univ := Finset.eq_univ_of_card C (by simpa [hBm] using hCm)
        subst hCu
        let e : ind G B ≃g ind (ind G B) Finset.univ :=
          { toEquiv :=
              { toFun := fun x => ⟨x, Finset.mem_univ _⟩
                invFun := fun x => x.1
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            map_rel_iff' := Iff.rfl }
        exact h ⟨e.trans g'⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id]
    unfold cntBlockIso
    congr 1; ext B
    simp only [allB, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, ⟨g⟩⟩
      exact ⟨⟨h1, by simpa using Fintype.card_congr g.toEquiv⟩, ⟨g⟩⟩
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := toQuot G r) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hconst : ∀ B ∈ (allB.filter fun B => B.card = r).filter (fun B => toQuot G r B = q),
        cntIso (ind G B) F = cntIso q.out F := by
      intro B hB
      have hBr : B.card = r := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
      have hBq : toQuot G r B = q := (Finset.mem_filter.mp hB).2
      obtain ⟨f⟩ := toQuot_iso G B hBr
      rw [hBq] at f
      exact cntIso_eq_of_iso f F
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    congr 1
    unfold cntBlockIso
    congr 1; ext B
    simp only [allB, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hblk, hBr⟩, hBq⟩
      obtain ⟨f⟩ := toQuot_iso G B hBr
      rw [hBq] at f
      exact ⟨hblk, ⟨f⟩⟩
    · rintro ⟨hblk, ⟨f⟩⟩
      have hBr : B.card = r := by simpa using Fintype.card_congr f.toEquiv
      refine ⟨⟨hblk, hBr⟩, ?_⟩
      obtain ⟨g⟩ := toQuot_iso G B hBr
      have hrel : (isoSetoid r).r (toQuot G r B).out q.out := ⟨g.symm.trans f⟩
      have hqeq : Quotient.mk (isoSetoid r) (toQuot G r B).out = Quotient.mk (isoSetoid r) q.out :=
        Quotient.sound hrel
      simpa [Quotient.out_eq] using hqeq

/-- Downward induction: under hypomorphism on separable graphs, `cntBlockIso G F = cntBlockIso H F`
for all `2 ≤ m < |V|` and 2-connected `F : SimpleGraph (Fin m)`. -/
private lemma cntBlockIso_eq_of_hypomorphic {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (σ : V ≃ W) (hcards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (hcutG : ∃ c : V, ¬ (G.induce {c}ᶜ).Connected) :
    ∀ {m : ℕ}, 2 ≤ m → m < Fintype.card V →
      ∀ (F : SimpleGraph (Fin m)), Is2Conn F Finset.univ →
        cntBlockIso G F = cntBlockIso H F := by
  have hcutH := exists_cutVertex_of_hypomorphic σ hcards hcutG
  have hVeq : Fintype.card V = Fintype.card W := Fintype.card_congr σ
  suffices h : ∀ d : ℕ, ∀ m : ℕ, Fintype.card V - m = d → 2 ≤ m → m < Fintype.card V →
      ∀ (F : SimpleGraph (Fin m)), Is2Conn F Finset.univ →
        cntBlockIso G F = cntBlockIso H F by
    intro m hm2 hmV F hF2
    exact h (Fintype.card V - m) m rfl hm2 hmV F hF2
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro m hd hm2 hmV F hF2
    have hG := cntIso_eq_cntBlockIso_add_sum G hcutG hmV F hF2
    have hH := cntIso_eq_cntBlockIso_add_sum H hcutH (hVeq ▸ hmV) F hF2
    rw [← hVeq] at hH
    have hIso : cntIso G F = cntIso H F := cntIso_eq_of_hypomorphic σ hcards hmV F
    have hsum_eq :
        ∑ r ∈ Finset.Ioo m (Fintype.card V),
          ∑ q : Quotient (isoSetoid r), cntBlockIso G q.out * cntIso q.out F =
        ∑ r ∈ Finset.Ioo m (Fintype.card V),
          ∑ q : Quotient (isoSetoid r), cntBlockIso H q.out * cntIso q.out F := by
      refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun q _ => ?_
      have hrm : m < r := (Finset.mem_Ioo.mp hr).1
      have hrV : r < Fintype.card V := (Finset.mem_Ioo.mp hr).2
      by_cases hq2 : Is2Conn q.out Finset.univ
      · rw [ih (Fintype.card V - r) (by omega) r rfl (by omega) hrV q.out hq2]
      · rw [cntBlockIso_eq_zero_of_not_is2Conn G q.out hq2,
          cntBlockIso_eq_zero_of_not_is2Conn H q.out hq2]
    omega

/-- Under hypomorphism on separable graphs, `numBlocksOfSize G s = numBlocksOfSize H s`
for every `s < |V|`. -/
private lemma numBlocksOfSize_eq_of_hypomorphic {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (σ : V ≃ W) (hcards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (hcutG : ∃ c : V, ¬ (G.induce {c}ᶜ).Connected) :
    ∀ s, s < Fintype.card V → numBlocksOfSize G s = numBlocksOfSize H s := by
  intro s hs
  by_cases hs2 : 2 ≤ s
  · rw [numBlocksOfSize_eq_sum_cntBlockIso G s, numBlocksOfSize_eq_sum_cntBlockIso H s]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq2 : Is2Conn q.out Finset.univ
    · exact cntBlockIso_eq_of_hypomorphic σ hcards hcutG hs2 hs q.out hq2
    · rw [cntBlockIso_eq_zero_of_not_is2Conn G q.out hq2,
        cntBlockIso_eq_zero_of_not_is2Conn H q.out hq2]
  · have hzeroG : numBlocksOfSize G s = 0 := by
      unfold numBlocksOfSize; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro B _ ⟨hblk, hcard⟩; have := hblk.1.1; omega
    have hzeroH : numBlocksOfSize H s = 0 := by
      unfold numBlocksOfSize; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro B _ ⟨hblk, hcard⟩; have := hblk.1.1; omega
    rw [hzeroG, hzeroH]

/-! ## Part 4A: Minimum cut-component size `k`, `sVal`, and GOOD cards -/

/-- The vertex subset of `G` forming the connected component of `u` in `G - c`. -/
noncomputable def cutCompOf {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V)
    (u : ({c}ᶜ : Set V)) : Finset V :=
  Finset.univ.filter fun v : V => ∃ hv : v ≠ c, (G.induce {c}ᶜ).Reachable u ⟨v, hv⟩

private lemma mem_cutCompOf {V : Type*} [Fintype V] {G : SimpleGraph V} {c : V}
    {u : ({c}ᶜ : Set V)} {v : V} :
    v ∈ cutCompOf G c u ↔ ∃ hv : v ≠ c, (G.induce {c}ᶜ).Reachable u ⟨v, hv⟩ := by
  unfold cutCompOf; rw [Finset.mem_filter]; simp

/-- `K` is a connected component of `G - c` where `c` is a cut-vertex of `G`. -/
def IsCutComp {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V) (K : Finset V) : Prop :=
  ¬ (G.induce {c}ᶜ).Connected ∧ ∃ u : ({c}ᶜ : Set V), K = cutCompOf G c u

private lemma IsCutComp.notMem {V : Type*} [Fintype V] {G : SimpleGraph V} {c : V} {K : Finset V}
    (h : IsCutComp G c K) : c ∉ K := by
  rcases h with ⟨_, u, rfl⟩
  rw [mem_cutCompOf]
  rintro ⟨hnc, _⟩
  exact hnc rfl

private lemma IsCutComp.nonempty {V : Type*} [Fintype V] {G : SimpleGraph V} {c : V} {K : Finset V}
    (h : IsCutComp G c K) : K.Nonempty := by
  rcases h with ⟨_, u, rfl⟩
  exact ⟨u.1, mem_cutCompOf.mpr ⟨u.2, SimpleGraph.Reachable.refl u⟩⟩

private lemma IsCutComp.closed_adj {V : Type*} [Fintype V] {G : SimpleGraph V} {c : V}
    {K : Finset V} (h : IsCutComp G c K) {x y : V} (hx : x ∈ K) (hyc : y ≠ c) (hadj : G.Adj x y) :
    y ∈ K := by
  rcases h with ⟨_, u, rfl⟩
  rcases mem_cutCompOf.mp hx with ⟨hxc, hru⟩
  refine mem_cutCompOf.mpr ⟨hyc, hru.trans ?_⟩
  exact SimpleGraph.Adj.reachable (show (G.induce {c}ᶜ).Adj ⟨x, hxc⟩ ⟨y, hyc⟩ from hadj)

private lemma IsCutComp.no_edge_out {V : Type*} [Fintype V] {G : SimpleGraph V} {c : V}
    {K : Finset V} (h : IsCutComp G c K) {x y : V} (hx : x ∈ K) (hy : y ∉ insert c K) :
    ¬ G.Adj x y := by
  intro hadj
  have hyc : y ≠ c := fun heq => hy (heq ▸ Finset.mem_insert_self c K)
  exact hy (Finset.mem_insert_of_mem (h.closed_adj hx hyc hadj))

private lemma IsCutComp.eq_cutCompOf_of_mem {V : Type*} [Fintype V] {G : SimpleGraph V} {c : V}
    {K : Finset V} (h : IsCutComp G c K) {x : V} (hx : x ∈ K) :
    K = cutCompOf G c ⟨x, fun heq => h.notMem (heq ▸ hx)⟩ := by
  rcases h with ⟨_, u, rfl⟩
  rcases mem_cutCompOf.mp hx with ⟨hxc, hru⟩
  ext y
  simp only [mem_cutCompOf]
  exact ⟨fun ⟨hyc, hry⟩ => ⟨hyc, hru.symm.trans hry⟩,
         fun ⟨hyc, hry⟩ => ⟨hyc, hru.trans hry⟩⟩

private lemma IsCutComp.eq_or_disjoint {V : Type*} [Fintype V] {G : SimpleGraph V} {c : V}
    {K₁ K₂ : Finset V} (h₁ : IsCutComp G c K₁) (h₂ : IsCutComp G c K₂) :
    K₁ = K₂ ∨ Disjoint K₁ K₂ := by
  by_cases h : (K₁ ∩ K₂).Nonempty
  · obtain ⟨x, hx⟩ := h
    rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
    exact Or.inl ((h₁.eq_cutCompOf_of_mem hx1).trans (h₂.eq_cutCompOf_of_mem hx2).symm)
  · rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at h
    exact Or.inr h

private lemma IsCutComp.connected {V : Type*} [Fintype V] {G : SimpleGraph V} {c : V}
    {K : Finset V} (h : IsCutComp G c K) : (ind G K).Connected := by
  obtain ⟨u0, hu0⟩ := h.nonempty
  have hu0c : u0 ≠ c := fun heq => h.notMem (heq ▸ hu0)
  have hKe := h.eq_cutCompOf_of_mem hu0
  have : Nonempty K := ⟨⟨u0, hu0⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  have hto : ∀ x : K, (ind G K).Reachable ⟨u0, hu0⟩ x := by
    intro x
    have hxK : x.1 ∈ cutCompOf G c ⟨u0, hu0c⟩ := hKe ▸ x.2
    rcases mem_cutCompOf.mp hxK with ⟨hxc, ⟨p⟩⟩
    have hwalk : ∀ {s t : ({c}ᶜ : Set V)} (q : (G.induce {c}ᶜ).Walk s t)
        (hs : s.1 ∈ K) (ht : t.1 ∈ K),
        (ind G K).Reachable ⟨s.1, hs⟩ ⟨t.1, ht⟩ := by
      intro s t q
      induction q with
      | nil => intro hs ht; exact SimpleGraph.Reachable.refl _
      | @cons s' t' d' hst q' ih =>
        intro hs hd
        have ht' : t'.1 ∈ K := h.closed_adj hs t'.2 hst
        exact (SimpleGraph.Adj.reachable (show (ind G K).Adj ⟨s'.1, hs⟩ ⟨t'.1, ht'⟩ from hst)).trans
          (ih ht' hd)
    exact hwalk p hu0 x.2
  exact (hto a).symm.trans (hto b)

private lemma IsCutComp.exists_adj_cut {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {c : V} {K : Finset V} (h : IsCutComp G c K) :
    ∃ a ∈ K, G.Adj a c := by
  obtain ⟨u, hu⟩ := h.nonempty
  obtain ⟨p⟩ := hconn u c
  have hstep : ∀ {x y : V} (q : G.Walk x y), x ∈ K → y ∉ K → ∃ a ∈ K, G.Adj a c := by
    intro x y q
    induction q with
    | nil => intro hx hnx; exact absurd hx hnx
    | @cons a b d hab q' ih =>
      intro ha hnd
      by_cases hb : b ∈ K
      · exact ih hb hnd
      · by_cases hbc : b = c
        · exact ⟨a, ha, hbc ▸ hab⟩
        · exact absurd (h.closed_adj ha hbc hab) hb
  exact hstep p hu h.notMem

private lemma IsCutComp.connected_insert {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {c : V} {K : Finset V} (h : IsCutComp G c K) :
    (ind G (insert c K)).Connected := by
  obtain ⟨a, ha, hac⟩ := h.exists_adj_cut hconn
  have hcI : c ∈ insert c K := Finset.mem_insert_self c K
  have haI : a ∈ insert c K := Finset.mem_insert_of_mem ha
  have : Nonempty ↥(insert c K) := ⟨⟨c, hcI⟩⟩
  refine SimpleGraph.Connected.mk fun x y => ?_
  have hto : ∀ x : ↥(insert c K), (ind G (insert c K)).Reachable x ⟨c, hcI⟩ := by
    intro x
    rcases Finset.mem_insert.mp x.2 with hx | hx
    · have : x = ⟨c, hcI⟩ := Subtype.ext hx; rw [this]
    · obtain ⟨p⟩ := h.connected ⟨x.1, hx⟩ ⟨a, ha⟩
      let incK : ind G K →g ind G (insert c K) :=
        ⟨fun z => ⟨z.1, Finset.mem_insert_of_mem z.2⟩, fun h => h⟩
      have h1 : (ind G (insert c K)).Reachable x ⟨a, haI⟩ := ⟨p.map incK⟩
      have h2 : (ind G (insert c K)).Adj ⟨a, haI⟩ ⟨c, hcI⟩ := hac
      exact h1.trans h2.reachable
  exact (hto x).trans (hto y).symm

private lemma IsCutComp.exists_other {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : V} {K : Finset V} (h : IsCutComp G c K) :
    ∃ K' : Finset V, IsCutComp G c K' ∧ Disjoint K K' := by
  obtain ⟨u, hu⟩ := h.nonempty
  have huc : u ≠ c := fun heq => h.notMem (heq ▸ hu)
  have hKe := h.eq_cutCompOf_of_mem hu
  have hex : ∃ w : ({c}ᶜ : Set V), ¬ (G.induce {c}ᶜ).Reachable ⟨u, huc⟩ w := by
    by_contra hall
    push Not at hall
    apply h.1
    have : Nonempty ({c}ᶜ : Set V) := ⟨⟨u, huc⟩⟩
    exact SimpleGraph.Connected.mk fun a b => (hall a).symm.trans (hall b)
  obtain ⟨w, hw⟩ := hex
  refine ⟨cutCompOf G c w, ⟨h.1, w, rfl⟩, ?_⟩
  rcases h.eq_or_disjoint ⟨h.1, w, rfl⟩ with heq | hdisj
  · exfalso
    have hwK : w.1 ∈ K := heq ▸ mem_cutCompOf.mpr ⟨w.2, SimpleGraph.Reachable.refl w⟩
    rw [hKe] at hwK
    rcases mem_cutCompOf.mp hwK with ⟨_, hru⟩
    exact hw hru
  · exact hdisj

/-- Map a cut-component across a graph isomorphism. -/
private lemma isCutComp_map_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (c : V) (K : Finset V) :
    IsCutComp H (f c) (K.map f.toEquiv.toEmbedding) ↔ IsCutComp G c K := by
  let delF : G.induce {c}ᶜ ≃g H.induce {f c}ᶜ :=
    { toEquiv := Equiv.subtypeEquiv f.toEquiv fun x => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact not_congr f.injective.eq_iff.symm
      map_rel_iff' := fun {a b} => f.map_rel_iff }
  have hconn_iff : (H.induce {f c}ᶜ).Connected ↔ (G.induce {c}ᶜ).Connected :=
    ⟨fun h => h.map delF.symm.toHom delF.symm.surjective,
     fun h => h.map delF.toHom delF.surjective⟩
  have hreach_iff : ∀ (a b : ({c}ᶜ : Set V)),
      (H.induce {f c}ᶜ).Reachable (delF a) (delF b) ↔ (G.induce {c}ᶜ).Reachable a b := by
    intro a b
    constructor
    · rintro ⟨p⟩
      have h := p.map delF.symm.toHom
      simpa using h.reachable
    · rintro ⟨p⟩; exact ⟨p.map delF.toHom⟩
  constructor
  · rintro ⟨hnc, u', hK'⟩
    refine ⟨fun hc => hnc (hconn_iff.mpr hc), delF.symm u', ?_⟩
    ext x
    have hx := Finset.ext_iff.mp hK' (f x)
    simp only [mem_map, Equiv.toEmbedding_apply, mem_cutCompOf] at hx ⊢
    constructor
    · intro hxK
      obtain ⟨hfxne, hru⟩ := hx.mp ⟨x, hxK, rfl⟩
      have hxne : x ≠ c := fun h => hfxne (by rw [h])
      refine ⟨hxne, (hreach_iff (delF.symm u') ⟨x, hxne⟩).mp ?_⟩
      have h1 : delF (delF.symm u') = u' := delF.apply_symm_apply u'
      have h2 : delF ⟨x, hxne⟩ = ⟨f x, hfxne⟩ := rfl
      rw [h1, h2]; exact hru
    · rintro ⟨hxne, hru⟩
      have hfxne : f x ≠ f c := fun h => hxne (f.injective h)
      have hru' : (H.induce {f c}ᶜ).Reachable u' ⟨f x, hfxne⟩ := by
        have h := (hreach_iff (delF.symm u') ⟨x, hxne⟩).mpr hru
        have h1 : delF (delF.symm u') = u' := delF.apply_symm_apply u'
        have h2 : delF ⟨x, hxne⟩ = ⟨f x, hfxne⟩ := rfl
        rw [h1, h2] at h; exact h
      obtain ⟨a, haK, hfa⟩ := hx.mpr ⟨hfxne, hru'⟩
      exact f.injective hfa ▸ haK
  · rintro ⟨hnc, u, rfl⟩
    refine ⟨fun hc => hnc (hconn_iff.mp hc), delF u, ?_⟩
    ext y
    simp only [mem_map, Equiv.toEmbedding_apply, mem_cutCompOf]
    constructor
    · rintro ⟨a, ⟨hane, hru⟩, rfl⟩
      have hfane : f a ≠ f c := fun h => hane (f.injective h)
      exact ⟨hfane, (hreach_iff u ⟨a, hane⟩).mpr hru⟩
    · rintro ⟨hyne, hru⟩
      have hxne : f.symm y ≠ c := fun h => hyne (by rw [← h, f.apply_symm_apply])
      have hdel_eq : delF ⟨f.symm y, hxne⟩ = ⟨y, hyne⟩ := Subtype.ext (f.apply_symm_apply y)
      refine ⟨f.symm y, ⟨hxne, (hreach_iff u ⟨f.symm y, hxne⟩).mp (hdel_eq.symm ▸ hru)⟩,
        f.apply_symm_apply y⟩

/-- Transfer a cut-component cardinality across an isomorphism of deleted cards. -/
private lemma exists_isCutComp_card_of_del_iso {A B : Type*} [Fintype A] [Fintype B]
    {X : SimpleGraph A} {Y : SimpleGraph B} {a : A} {b : B}
    (f : X.induce {a}ᶜ ≃g Y.induce {b}ᶜ) {K : Finset A}
    (hK : IsCutComp X a K) :
    ∃ K' : Finset B, IsCutComp Y b K' ∧ K'.card = K.card := by
  rcases hK with ⟨hnc, u, rfl⟩
  have hnc' : ¬ (Y.induce {b}ᶜ).Connected :=
    fun hc => hnc (hc.map f.symm.toHom f.symm.surjective)
  refine ⟨cutCompOf Y b (f u), ⟨hnc', f u, rfl⟩, ?_⟩
  symm
  refine Finset.card_bij (fun x hx => (f ⟨x, (mem_cutCompOf.mp hx).1⟩).1) ?_ ?_ ?_
  · intro x hx
    rcases mem_cutCompOf.mp hx with ⟨hxa, hru⟩
    refine mem_cutCompOf.mpr ⟨(f ⟨x, hxa⟩).2, ?_⟩
    obtain ⟨p⟩ := hru
    exact ⟨p.map f.toHom⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have hf := f.injective (Subtype.ext heq)
    exact congr_arg Subtype.val hf
  · intro y hy
    rcases mem_cutCompOf.mp hy with ⟨hyb, hru⟩
    let z := f.symm ⟨y, hyb⟩
    refine ⟨z.1, ?_, congr_arg Subtype.val (f.apply_symm_apply ⟨y, hyb⟩)⟩
    refine mem_cutCompOf.mpr ⟨z.2, ?_⟩
    obtain ⟨p⟩ := hru
    have h := p.map f.symm.toHom
    simpa [z] using h.reachable

/-- Minimum size of a connected component of `G - c` over all cut-vertices `c`. -/
noncomputable def minCutCompSize {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  let S := ((Finset.univ : Finset (V × Finset V)).filter (fun p => IsCutComp G p.1 p.2)).image
    (fun p => p.2.card)
  if h : S.Nonempty then S.min' h else 0

private lemma minCutCompSize_spec {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) (hcut : ∃ c : V, ¬ (G.induce {c}ᶜ).Connected) :
    (∃ c K, IsCutComp G c K ∧ K.card = minCutCompSize G) ∧
    (∀ c K, IsCutComp G c K → minCutCompSize G ≤ K.card) := by
  let S := ((Finset.univ : Finset (V × Finset V)).filter (fun p => IsCutComp G p.1 p.2)).image
    (fun p => p.2.card)
  have hSne : S.Nonempty := by
    obtain ⟨c, hc⟩ := hcut
    have hex : ∃ u : V, u ≠ c := by
      by_contra hall; push Not at hall
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by rw [hall a, hall b]
      omega
    obtain ⟨u, huc⟩ := hex
    refine ⟨(cutCompOf G c ⟨u, huc⟩).card, Finset.mem_image.mpr
      ⟨(c, cutCompOf G c ⟨u, huc⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, ⟨u, huc⟩, rfl⟩, rfl⟩⟩
  have hdef : minCutCompSize G = S.min' hSne := by
    unfold minCutCompSize
    exact dif_pos hSne
  constructor
  · have hmem : S.min' hSne ∈ S := Finset.min'_mem S hSne
    rcases Finset.mem_image.mp hmem with ⟨⟨c, K⟩, hCK, hcardK⟩
    exact ⟨c, K, (Finset.mem_filter.mp hCK).2, hcardK.trans hdef.symm⟩
  · intro c K hCK
    rw [hdef]
    exact Finset.min'_le S K.card (Finset.mem_image.mpr
      ⟨(c, K), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCK⟩, rfl⟩)

/-- `minCutCompSize` is deck-invariant under hypomorphism. -/
private lemma minCutCompSize_eq_of_hypomorphic {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hcard : 2 ≤ Fintype.card V)
    (σ : V ≃ W) (hcards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (hcutG : ∃ c : V, ¬ (G.induce {c}ᶜ).Connected) :
    minCutCompSize G = minCutCompSize H := by
  have hVeq : Fintype.card V = Fintype.card W := Fintype.card_congr σ
  have hcutH := exists_cutVertex_of_hypomorphic σ hcards hcutG
  obtain ⟨⟨cG, KG, hKG, hKGcard⟩, hGmin⟩ := minCutCompSize_spec hcard hcutG
  obtain ⟨⟨cH, KH, hKH, hKHcard⟩, hHmin⟩ := minCutCompSize_spec (hVeq ▸ hcard) hcutH
  obtain ⟨fG⟩ := hcards cG
  obtain ⟨KH', hKH', hKH'c⟩ := exists_isCutComp_card_of_del_iso fG hKG
  have hle1 : minCutCompSize H ≤ minCutCompSize G := hKGcard ▸ hKH'c ▸ hHmin (σ cG) KH' hKH'
  obtain ⟨fH⟩ := hcards (σ.symm cH)
  have hcards_symm : Nonempty (H.induce {cH}ᶜ ≃g G.induce {σ.symm cH}ᶜ) := by
    have heq : σ (σ.symm cH) = cH := σ.apply_symm_apply cH
    rw [heq] at fH
    exact ⟨fH.symm⟩
  obtain ⟨fH'⟩ := hcards_symm
  obtain ⟨KG', hKG', hKG'c⟩ := exists_isCutComp_card_of_del_iso fH' hKH
  have hle2 : minCutCompSize G ≤ minCutCompSize H := hKHcard ▸ hKG'c ▸ hGmin (σ.symm cH) KG' hKG'
  omega

/-- If every vertex has degree at least `2`, then every cut-component has size at least `2`. -/
private lemma two_le_card_of_isCutComp {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hdeg : ∀ v : V, 2 ≤ G.degree v) {c : V} {K : Finset V} (h : IsCutComp G c K) :
    2 ≤ K.card := by
  by_contra hlt
  have h1 : K.card = 1 := by
    have := Finset.card_pos.mpr h.nonempty
    omega
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
  have hsub : G.neighborFinset x ⊆ {c} := by
    intro y hy
    have hadj : G.Adj x y := (SimpleGraph.mem_neighborFinset G x y).mp hy
    by_contra hyc
    rw [Finset.mem_singleton] at hyc
    have hyK := h.closed_adj (Finset.mem_singleton_self x) hyc hadj
    rw [Finset.mem_singleton] at hyK
    exact G.ne_of_adj hadj hyK.symm
  have hle := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton] at hle
  have := hdeg x
  omega

/-- Every minimum cut-component `K` of `G - c` forms a 2-connected end-block `insert c K`,
and every vertex `u ∈ K` is a non-cut-vertex of `G`. -/
private lemma minCutComp_endBlock {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdeg : ∀ v : V, 2 ≤ G.degree v)
    {c : V} {K : Finset V} (hK : IsCutComp G c K)
    (hKmin : ∀ c' K', IsCutComp G c' K' → K.card ≤ K'.card) :
    Is2Conn G (insert c K) ∧ IsBlock G (insert c K) ∧
      ∀ u ∈ K, (G.induce {u}ᶜ).Connected := by
  have hk2 : 2 ≤ K.card := two_le_card_of_isCutComp hdeg hK
  have hdel_B : ∀ u ∈ K, (ind G ((insert c K).erase u)).Connected := by
    intro u hu
    by_contra hnc
    have hc_in : c ∈ (insert c K).erase u :=
      Finset.mem_erase.mpr ⟨fun h => hK.notMem (h ▸ hu), Finset.mem_insert_self c K⟩
    have hex : ∃ w : ↥((insert c K).erase u),
        ¬ (ind G ((insert c K).erase u)).Reachable ⟨c, hc_in⟩ w := by
      by_contra hall; push Not at hall
      apply hnc
      have : Nonempty ↥((insert c K).erase u) := ⟨⟨c, hc_in⟩⟩
      exact SimpleGraph.Connected.mk fun a b => (hall a).symm.trans (hall b)
    obtain ⟨w, hw⟩ := hex
    have hwu : w.1 ≠ u := (Finset.mem_erase.mp w.2).1
    have hwc : w.1 ≠ c := fun h => hw (by
      have : w = ⟨c, hc_in⟩ := Subtype.ext h; rw [this])
    have hwK : w.1 ∈ K := by
      rcases Finset.mem_insert.mp (Finset.mem_erase.mp w.2).2 with h | h
      · exact absurd h hwc
      · exact h
    have hno_c : ¬ (G.induce {u}ᶜ).Reachable ⟨w.1, hwu⟩ ⟨c, fun h => hK.notMem (h ▸ hu)⟩ := by
      rintro ⟨p⟩
      have hwalk_in : ∀ {x y : ({u}ᶜ : Set V)} (q : (G.induce {u}ᶜ).Walk x y) (hx : x.1 ∈ K),
          y.1 = c →
          (ind G ((insert c K).erase u)).Reachable
            ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_insert_of_mem hx⟩⟩
            ⟨c, hc_in⟩ := by
        intro x y q
        induction q with
        | nil =>
          intro hx hy
          exact absurd (hy ▸ hx) hK.notMem
        | @cons a b d hab q' ih =>
          intro ha hd
          by_cases hbc : b.1 = c
          · have hadj : (ind G ((insert c K).erase u)).Adj
                ⟨a.1, Finset.mem_erase.mpr ⟨a.2, Finset.mem_insert_of_mem ha⟩⟩ ⟨c, hc_in⟩ := by
              change G.Adj a.1 c
              rw [← hbc]; exact hab
            exact hadj.reachable
          · have hbK : b.1 ∈ K := hK.closed_adj ha hbc hab
            have hadj : (ind G ((insert c K).erase u)).Adj
                ⟨a.1, Finset.mem_erase.mpr ⟨a.2, Finset.mem_insert_of_mem ha⟩⟩
                ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_insert_of_mem hbK⟩⟩ := hab
            exact hadj.reachable.trans (ih hbK hd)
      exact hw (hwalk_in p hwK rfl).symm
    have hGu_nc : ¬ (G.induce {u}ᶜ).Connected :=
      fun h => hno_c (h ⟨w.1, hwu⟩ ⟨c, fun h' => hK.notMem (h' ▸ hu)⟩)
    let C' := cutCompOf G u ⟨w.1, hwu⟩
    have hC' : IsCutComp G u C' := ⟨hGu_nc, ⟨w.1, hwu⟩, rfl⟩
    have hC'sub : C' ⊆ K.erase u := by
      intro z hz
      rcases mem_cutCompOf.mp hz with ⟨hzu, ⟨q⟩⟩
      refine Finset.mem_erase.mpr ⟨hzu, ?_⟩
      have hstay : ∀ {x y : ({u}ᶜ : Set V)} (r : (G.induce {u}ᶜ).Walk x y),
          x.1 ∈ K → (∀ t ∈ r.support, t.1 ≠ c) → y.1 ∈ K := by
        intro x y r
        induction r with
        | nil => intro hx _; exact hx
        | @cons a b d hab r' ih =>
          intro ha hnc'
          have hbc : b.1 ≠ c := hnc' b (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
          exact ih (hK.closed_adj ha hbc hab) fun t ht => hnc' t (List.mem_cons_of_mem _ ht)
      exact hstay q hwK fun t ht htc =>
        hno_c ⟨(q.takeUntil t ht).copy rfl (Subtype.ext htc)⟩
    have hle_min := hKmin u C' hC'
    have hlt_card : C'.card < K.card :=
      lt_of_le_of_lt (Finset.card_le_card hC'sub) (Finset.card_erase_lt_of_mem hu)
    omega
  have h2conn : Is2Conn G (insert c K) := by
    refine ⟨by rw [Finset.card_insert_of_notMem hK.notMem]; omega,
      hK.connected_insert hconn, ?_⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hvK
    · rw [Finset.erase_insert hK.notMem]; exact hK.connected
    · exact hdel_B v hvK
  have hblk : IsBlock G (insert c K) := by
    refine ⟨h2conn, fun T hT hsub => ?_⟩
    by_contra hne
    have hex : ∃ z ∈ T, z ∉ insert c K := by
      by_contra hall; push Not at hall
      exact hne (Finset.Subset.antisymm hall hsub)
    obtain ⟨z, hzT, hzNot⟩ := hex
    obtain ⟨a, haK⟩ := hK.nonempty
    have hzc : z ≠ c := fun h => hzNot (h ▸ Finset.mem_insert_self c K)
    have hac : a ≠ c := fun h => hK.notMem (h ▸ haK)
    have hTc := hT.2.2 c (hsub (Finset.mem_insert_self c K))
    obtain ⟨p⟩ := hTc ⟨a, Finset.mem_erase.mpr ⟨hac, hsub (Finset.mem_insert_of_mem haK)⟩⟩
      ⟨z, Finset.mem_erase.mpr ⟨hzc, hzT⟩⟩
    have hstay : ∀ {x y : ↥(T.erase c)} (q : (ind G (T.erase c)).Walk x y),
        x.1 ∈ K → y.1 ∈ K := by
      intro x y q
      induction q with
      | nil => intro hx; exact hx
      | @cons s t d hst q' ih =>
        intro hs
        exact ih (hK.closed_adj hs (Finset.mem_erase.mp t.2).1 hst)
    exact hzNot (Finset.mem_insert_of_mem (hstay p haK))
  refine ⟨h2conn, hblk, fun u hu => ?_⟩
  have huc : u ≠ c := fun h => hK.notMem (h ▸ hu)
  have hc_in : c ∈ (insert c K).erase u :=
    Finset.mem_erase.mpr ⟨huc.symm, Finset.mem_insert_self c K⟩
  have : Nonempty ({u}ᶜ : Set V) := ⟨⟨c, huc.symm⟩⟩
  refine SimpleGraph.Connected.mk fun x y => ?_
  have hto_c : ∀ x : ({u}ᶜ : Set V), (G.induce {u}ᶜ).Reachable x ⟨c, huc.symm⟩ := by
    intro x
    by_cases hxK : x.1 ∈ insert c K
    · obtain ⟨p⟩ := hdel_B u hu ⟨x.1, Finset.mem_erase.mpr ⟨x.2, hxK⟩⟩ ⟨c, hc_in⟩
      let incB : ind G ((insert c K).erase u) →g G.induce {u}ᶜ :=
        ⟨fun z => ⟨z.1, (Finset.mem_erase.mp z.2).1⟩, fun h => h⟩
      exact ⟨p.map incB⟩
    · obtain ⟨p⟩ := hconn x.1 c
      have hreach : ∀ {a b : V} (q : G.Walk a b),
          a ∉ insert c K → b ∈ insert c K →
          ∃ ha : a ≠ u, (G.induce {u}ᶜ).Reachable ⟨a, ha⟩ ⟨c, huc.symm⟩ := by
        intro a b q
        induction q with
        | nil => intro hna hb; exact absurd hb hna
        | @cons s t d hst q' ih =>
          intro hns hd
          have hsu : s ≠ u := fun h => hns (h ▸ Finset.mem_insert_of_mem hu)
          by_cases ht : t ∈ insert c K
          · have htc : t = c := by
              by_contra hntc
              have htK : t ∈ K := (Finset.mem_insert.mp ht).resolve_left hntc
              exact hK.no_edge_out htK hns hst.symm
            exact ⟨hsu, SimpleGraph.Adj.reachable (show (G.induce {u}ᶜ).Adj ⟨s, hsu⟩ ⟨c, huc.symm⟩
              from htc ▸ hst)⟩
          · obtain ⟨htu, hr⟩ := ih ht hd
            exact ⟨hsu, (SimpleGraph.Adj.reachable
              (show (G.induce {u}ᶜ).Adj ⟨s, hsu⟩ ⟨t, htu⟩ from hst)).trans hr⟩
      obtain ⟨_, hr⟩ := hreach p hxK (Finset.mem_insert_self c K)
      exact hr
  exact (hto_c x).trans (hto_c y).symm

/-- Distinct minimum cut-components are pairwise disjoint! -/
private lemma minCutComp_disjoint {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdeg : ∀ v : V, 2 ≤ G.degree v)
    {c₁ c₂ : V} {K₁ K₂ : Finset V}
    (h₁ : IsCutComp G c₁ K₁) (h₂ : IsCutComp G c₂ K₂)
    (hmin₁ : ∀ c' K', IsCutComp G c' K' → K₁.card ≤ K'.card)
    (hmin₂ : ∀ c' K', IsCutComp G c' K' → K₂.card ≤ K'.card)
    (hne : (c₁, K₁) ≠ (c₂, K₂)) :
    Disjoint K₁ K₂ := by
  by_cases hc : c₁ = c₂
  · subst hc
    rcases h₁.eq_or_disjoint h₂ with rfl | hdisj
    · exact absurd rfl hne
    · exact hdisj
  · obtain ⟨_, hB₁, hnc₁⟩ := minCutComp_endBlock hconn hdeg h₁ hmin₁
    obtain ⟨_, hB₂, _⟩ := minCutComp_endBlock hconn hdeg h₂ hmin₂
    have hBne : insert c₁ K₁ ≠ insert c₂ K₂ := by
      intro heq
      have hc2_in : c₂ ∈ insert c₁ K₁ := heq ▸ Finset.mem_insert_self c₂ K₂
      rcases Finset.mem_insert.mp hc2_in with h | h
      · exact hc h.symm
      · exact h₂.1 (hnc₁ c₂ h)
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨B₀, _, huniq⟩ := unique_block_of_nonCutVertex (by have := hdeg u; omega) (hnc₁ u hu1)
    have h1 := huniq (insert c₁ K₁) ⟨hB₁, Finset.mem_insert_of_mem hu1⟩
    have h2 := huniq (insert c₂ K₂) ⟨hB₂, Finset.mem_insert_of_mem hu2⟩
    exact hBne (h1.trans h2.symm)

/-- Union of all cut-components of `X - x` having cardinality strictly less than `k`. -/
noncomputable def smallUnion {α : Type*} [Fintype α] (X : SimpleGraph α) (k : ℕ) (x : α) :
    Finset α :=
  Finset.univ.filter fun u : α => ∃ K : Finset α, IsCutComp X x K ∧ K.card < k ∧ u ∈ K

private lemma mem_smallUnion {α : Type*} [Fintype α] {X : SimpleGraph α} {k : ℕ} {x u : α} :
    u ∈ smallUnion X k x ↔ ∃ K : Finset α, IsCutComp X x K ∧ K.card < k ∧ u ∈ K := by
  unfold smallUnion; rw [Finset.mem_filter]; simp

/-- Total size `s(X, x)` of all `< k`-components of `X - x`. -/
noncomputable def sVal {α : Type*} [Fintype α] (X : SimpleGraph α) (k : ℕ) (x : α) : ℕ :=
  (smallUnion X k x).card

private lemma smallUnion_map {α β : Type*} [Fintype α] [Fintype β]
    {X : SimpleGraph α} {Y : SimpleGraph β} (f : X ≃g Y) (k : ℕ) (x : α) :
    smallUnion Y k (f x) = (smallUnion X k x).map f.toEquiv.toEmbedding := by
  ext y
  simp only [mem_smallUnion, mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨K', hK', hlt, hyK'⟩
    let K := K'.map f.symm.toEquiv.toEmbedding
    have hmap : K.map f.toEquiv.toEmbedding = K' := by
      ext z; simp only [K, mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; simpa using hb
      · intro hz; exact ⟨f.symm z, ⟨z, hz, rfl⟩, by simp⟩
    have hK : IsCutComp X x K := (isCutComp_map_iff f x K).mp (hmap.symm ▸ hK')
    refine ⟨f.symm y, ⟨K, hK, by simpa [K] using hlt, Finset.mem_map.mpr ⟨y, hyK', rfl⟩⟩, by simp⟩
  · rintro ⟨a, ⟨K, hK, hlt, haK⟩, rfl⟩
    exact ⟨K.map f.toEquiv.toEmbedding, (isCutComp_map_iff f x K).mpr hK,
      by simpa using hlt, Finset.mem_map.mpr ⟨a, haK, rfl⟩⟩

private lemma sVal_eq_of_iso {α β : Type*} [Fintype α] [Fintype β]
    {X : SimpleGraph α} {Y : SimpleGraph β} (f : X ≃g Y) (k : ℕ) (x : α) :
    sVal Y k (f x) = sVal X k x := by
  unfold sVal
  rw [smallUnion_map f k x, Finset.card_map]

/-- Predicate for a GOOD card `G - u`: connected, largest missing block size is `k + 1`,
and some vertex `x` of `G - u` has `sVal (G - u) k x = k - 1`. -/
def IsGoodCard {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (u : V) : Prop :=
  (G.induce {u}ᶜ).Connected ∧
  numBlocksOfSize (G.induce {u}ᶜ) (k + 1) < numBlocksOfSize G (k + 1) ∧
  (∀ s, k + 1 < s → s < Fintype.card V → numBlocksOfSize (G.induce {u}ᶜ) s = numBlocksOfSize G s) ∧
  ∃ x : ({u}ᶜ : Set V), sVal (G.induce {u}ᶜ) k x = k - 1

/-- `IsGoodCard` is preserved by hypomorphism! -/
private lemma isGoodCard_iff_of_hypomorphic {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (σ : V ≃ W) (hcards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (hcutG : ∃ c : V, ¬ (G.induce {c}ᶜ).Connected)
    (k : ℕ) (hk : k + 1 < Fintype.card V) (u : V) :
    IsGoodCard G k u ↔ IsGoodCard H k (σ u) := by
  have hVeq : Fintype.card V = Fintype.card W := Fintype.card_congr σ
  obtain ⟨f⟩ := hcards u
  have hblk_eq := numBlocksOfSize_eq_of_hypomorphic σ hcards hcutG
  have hconn_iff : (G.induce {u}ᶜ).Connected ↔ (H.induce {σ u}ᶜ).Connected :=
    ⟨fun h => h.map f.toHom f.surjective, fun h => h.map f.symm.toHom f.symm.surjective⟩
  have hs_iff : (∃ x : ({u}ᶜ : Set V), sVal (G.induce {u}ᶜ) k x = k - 1) ↔
      (∃ y : ({σ u}ᶜ : Set W), sVal (H.induce {σ u}ᶜ) k y = k - 1) := by
    constructor
    · rintro ⟨x, hx⟩; exact ⟨f x, by rw [sVal_eq_of_iso f k x, hx]⟩
    · rintro ⟨y, hy⟩; exact ⟨f.symm y, by rw [← sVal_eq_of_iso f k (f.symm y), f.apply_symm_apply, hy]⟩
  unfold IsGoodCard
  rw [hconn_iff, numBlocksOfSize_eq_of_iso f (k + 1), hblk_eq (k + 1) hk, hs_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · intro h s hs hsW
    rw [← numBlocksOfSize_eq_of_iso f s, ← hblk_eq s (hVeq.symm ▸ hsW)]
    exact h s hs (hVeq.symm ▸ hsW)
  · intro h s hs hsV
    rw [numBlocksOfSize_eq_of_iso f s, hblk_eq s hsV]
    exact h s hs (hVeq ▸ hsV)

/-- Any cut-component `L` of `(G - u) - x` with `L.card < k` (where `k` is a lower bound on
all cut-component sizes of `G`) must contain a neighbor of `u` in `G`. -/
private lemma cutComp_del_hits_u {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hmin : ∀ c' K', IsCutComp G c' K' → k ≤ K'.card)
    {u : V} {x : ({u}ᶜ : Set V)} {L : Finset ({u}ᶜ : Set V)}
    (hL : IsCutComp (G.induce {u}ᶜ) x L) (hLlt : L.card < k) :
    ∃ a ∈ L, G.Adj u a.1 := by
  let lift : Finset ({u}ᶜ : Set V) → Finset V :=
    fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
  by_contra hno; push Not at hno
  obtain ⟨w, hwL⟩ := hL.nonempty
  have hwx : w.1 ≠ x.1 := fun h => hL.notMem (Subtype.ext h ▸ hwL)
  have hlift_eq : lift L = cutCompOf G x.1 ⟨w.1, hwx⟩ := by
    ext z
    simp only [lift, mem_map, Function.Embedding.coeFn_mk, mem_cutCompOf]
    constructor
    · rintro ⟨a, haL, rfl⟩
      have hax : a.1 ≠ x.1 := fun h => hL.notMem (Subtype.ext h ▸ haL)
      refine ⟨hax, ?_⟩
      obtain ⟨p⟩ := hL.connected ⟨w, hwL⟩ ⟨a, haL⟩
      let inc : ind (G.induce {u}ᶜ) L →g G.induce {x.1}ᶜ :=
        ⟨fun t => ⟨t.1.1, fun h => hL.notMem (Subtype.ext h ▸ t.2)⟩, fun h => h⟩
      exact ⟨p.map inc⟩
    · rintro ⟨hzx, ⟨p⟩⟩
      have hstay : ∀ {s t : ({x.1}ᶜ : Set V)} (q : (G.induce {x.1}ᶜ).Walk s t),
          (∃ hs : s.1 ≠ u, (⟨s.1, hs⟩ : ({u}ᶜ : Set V)) ∈ L) →
          ∃ ht : t.1 ≠ u, (⟨t.1, ht⟩ : ({u}ᶜ : Set V)) ∈ L := by
        intro s t q
        induction q with
        | nil => intro h; exact h
        | @cons a b d hab q' ih =>
          rintro ⟨hau, haL⟩
          have hbu : b.1 ≠ u := by
            intro h
            have hab' : G.Adj b.1 a.1 := hab.symm
            rw [h] at hab'
            exact hno ⟨a.1, hau⟩ haL hab'
          have hbx : (⟨b.1, hbu⟩ : ({u}ᶜ : Set V)) ≠ x := fun h => b.2 (congr_arg Subtype.val h)
          exact ih ⟨hbu, hL.closed_adj haL hbx hab⟩
      obtain ⟨hzu, hzL⟩ := hstay p ⟨w.2, hwL⟩
      exact ⟨⟨z, hzu⟩, hzL, rfl⟩
  have hGx_nc : ¬ (G.induce {x.1}ᶜ).Connected := by
    intro hGx
    obtain ⟨L', hL', hdisj⟩ := hL.exists_other
    obtain ⟨z, hzL'⟩ := hL'.nonempty
    have hzx : z.1 ≠ x.1 := fun h => hL'.notMem (Subtype.ext h ▸ hzL')
    have hz_in : z.1 ∈ lift L := by
      rw [hlift_eq]
      exact mem_cutCompOf.mpr ⟨hzx, hGx ⟨w.1, hwx⟩ ⟨z.1, hzx⟩⟩
    rcases Finset.mem_map.mp hz_in with ⟨a, haL, haz⟩
    have ha_eq : a = z := Subtype.ext haz
    exact Finset.disjoint_left.mp hdisj (ha_eq ▸ haL) hzL'
  have hle := hmin x.1 (lift L) ⟨hGx_nc, ⟨w.1, hwx⟩, hlift_eq⟩
  have hc : (lift L).card = L.card := Finset.card_map _
  omega

/-- If two distinct blocks `B₁` and `B₂` of `G` share a vertex `w`, and `y ∈ B₂ \ {w}`,
then `w` is a cut-vertex of `G` and the component `M = cutCompOf G w ⟨y, _⟩` is disjoint
from `B₁.erase w`. -/
private lemma block_exit_cutComp_disjoint {V : Type*} [Fintype V] {G : SimpleGraph V}
    {B₁ B₂ : Finset V} {w y : V}
    (hB₁ : IsBlock G B₁) (hB₂ : IsBlock G B₂) (hBne : B₁ ≠ B₂)
    (hw1 : w ∈ B₁) (hw2 : w ∈ B₂) (hy2 : y ∈ B₂) (hyw : y ≠ w)
    (hdegw : 1 ≤ G.degree w) :
    IsCutComp G w (cutCompOf G w ⟨y, hyw⟩) ∧
      ∀ v ∈ B₁.erase w, v ∉ cutCompOf G w ⟨y, hyw⟩ := by
  have hGw_nc : ¬ (G.induce {w}ᶜ).Connected := by
    intro hGw_conn
    obtain ⟨B₀, _, huniq⟩ := unique_block_of_nonCutVertex hdegw hGw_conn
    have h1 := huniq B₁ ⟨hB₁, hw1⟩
    have h2 := huniq B₂ ⟨hB₂, hw2⟩
    exact hBne (h1.trans h2.symm)
  let M := cutCompOf G w ⟨y, hyw⟩
  have hM : IsCutComp G w M := ⟨hGw_nc, ⟨y, hyw⟩, rfl⟩
  refine ⟨hM, fun v hvB₁ hvM => ?_⟩
  have hB₁_sub_M : B₁.erase w ⊆ M := by
    intro t ht
    have htw : t ≠ w := (Finset.mem_erase.mp ht).1
    obtain ⟨q⟩ := hB₁.1.2.2 w hw1 ⟨v, hvB₁⟩ ⟨t, ht⟩
    let inc1 : ind G (B₁.erase w) →g G.induce {w}ᶜ :=
      ⟨fun r => ⟨r.1, (Finset.mem_erase.mp r.2).1⟩, fun h => h⟩
    have hreach_vt : (G.induce {w}ᶜ).Reachable ⟨v, (Finset.mem_erase.mp hvB₁).1⟩ ⟨t, htw⟩ :=
      ⟨q.map inc1⟩
    rcases mem_cutCompOf.mp hvM with ⟨_, hrv⟩
    exact mem_cutCompOf.mpr ⟨htw, hrv.trans hreach_vt⟩
  let S := insert w M
  have hwS : w ∈ S := Finset.mem_insert_self _ _
  have hB₁S : B₁ ⊆ S := by
    intro t ht
    by_cases htw : t = w
    · exact htw ▸ hwS
    · exact Finset.mem_insert_of_mem (hB₁_sub_M (Finset.mem_erase.mpr ⟨htw, ht⟩))
  have hB₂S : B₂ ⊆ S := by
    intro t ht
    by_cases htw : t = w
    · exact htw ▸ hwS
    · refine Finset.mem_insert_of_mem ?_
      obtain ⟨q⟩ := hB₂.1.2.2 w hw2 ⟨y, Finset.mem_erase.mpr ⟨hyw, hy2⟩⟩
        ⟨t, Finset.mem_erase.mpr ⟨htw, ht⟩⟩
      let inc2 : ind G (B₂.erase w) →g G.induce {w}ᶜ :=
        ⟨fun r => ⟨r.1, (Finset.mem_erase.mp r.2).1⟩, fun h => h⟩
      exact mem_cutCompOf.mpr ⟨htw, ⟨q.map inc2⟩⟩
  have hSdel : ((ind G S).induce {⟨w, hwS⟩}ᶜ).Connected := by
    let e : ind G M ≃g (ind G S).induce {⟨w, hwS⟩}ᶜ :=
      { toEquiv :=
          { toFun := fun z => ⟨⟨z.1, Finset.mem_insert_of_mem z.2⟩,
              fun h => by
                have heq : z.1 = w := congr_arg Subtype.val h
                exact hM.notMem (heq ▸ z.2)⟩
            invFun := fun z => ⟨z.1.1, (Finset.mem_insert.mp z.1.2).resolve_left
              (fun h => z.2 (Subtype.ext h))⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        map_rel_iff' := Iff.rfl }
    exact hM.connected.map e.toHom e.surjective
  have hdegS : 1 ≤ (ind G S).degree ⟨w, hwS⟩ := by
    have hnbr : ∃ z ∈ B₁.erase w, G.Adj w z := by
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hw1]; have := hB₁.1.1; omega : 0 < (B₁.erase w).card)
      obtain ⟨p⟩ := hB₁.1.2.1 ⟨w, hw1⟩ ⟨z, (Finset.mem_erase.mp hz).2⟩
      cases p with
      | nil => exact absurd rfl (Finset.mem_erase.mp hz).1
      | @cons _ b _ hwb _ =>
        exact ⟨b.1, Finset.mem_erase.mpr ⟨(G.ne_of_adj hwb).symm, b.2⟩, hwb⟩
    obtain ⟨z, hz, hwz⟩ := hnbr
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨⟨z, hB₁S (Finset.mem_erase.mp hz).2⟩,
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hwz⟩
  let toS (A : Finset V) (hA : A ⊆ S) : Finset S := Finset.univ.filter fun t => t.1 ∈ A
  have htoS_is2 : ∀ (A : Finset V) (hA : A ⊆ S), Is2Conn G A → Is2Conn (ind G S) (toS A hA) := by
    intro A hA hA2
    let e : ind G A ≃g ind (ind G S) (toS A hA) :=
      { toEquiv :=
          { toFun := fun z => ⟨⟨z.1, hA z.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩
            invFun := fun z => ⟨z.1.1, (Finset.mem_filter.mp z.2).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        map_rel_iff' := Iff.rfl }
    have hcardA : (toS A hA).card = A.card := by
      have := Fintype.card_congr e.toEquiv; simpa using this.symm
    refine ⟨by rw [hcardA]; exact hA2.1, hA2.2.1.map e.toHom e.surjective, fun z hz => ?_⟩
    have hzA : z.1 ∈ A := (Finset.mem_filter.mp hz).2
    let ez : ind G (A.erase z.1) ≃g ind (ind G S) ((toS A hA).erase z) :=
      { toEquiv :=
          { toFun := fun t => ⟨⟨t.1, hA (Finset.mem_erase.mp t.2).2⟩,
              Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp t.2).1 (congr_arg Subtype.val h),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp t.2).2⟩⟩⟩
            invFun := fun t => ⟨t.1.1, Finset.mem_erase.mpr
              ⟨fun h => (Finset.mem_erase.mp t.2).1 (Subtype.ext h),
                (Finset.mem_filter.mp (Finset.mem_erase.mp t.2).2).2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        map_rel_iff' := Iff.rfl }
    have hc := (hA2.2.2 z.1 hzA).map ez.toHom ez.surjective
    convert hc
  obtain ⟨BS, ⟨hBSblk, _⟩, hBSuniq⟩ := unique_block_of_nonCutVertex hdegS hSdel
  obtain ⟨C1, ⟨hC1blk, hsub1⟩, _⟩ := existsUnique_block_of_is2Conn (htoS_is2 B₁ hB₁S hB₁.1)
  obtain ⟨C2, ⟨hC2blk, hsub2⟩, _⟩ := existsUnique_block_of_is2Conn (htoS_is2 B₂ hB₂S hB₂.1)
  have hC1eq : C1 = BS := hBSuniq C1 ⟨hC1blk, hsub1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩)⟩
  have hC2eq : C2 = BS := hBSuniq C2 ⟨hC2blk, hsub2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2⟩)⟩
  let BS_V : Finset V := BS.map ⟨Subtype.val, Subtype.val_injective⟩
  have hBS_V_is2 : Is2Conn G BS_V := by
    let e : ind (ind G S) BS ≃g ind G BS_V :=
      { toEquiv :=
          { toFun := fun t => ⟨t.1.1, Finset.mem_map.mpr ⟨t.1, t.2, rfl⟩⟩
            invFun := fun t =>
              let h := Finset.mem_map.mp t.2
              ⟨h.choose, h.choose_spec.1⟩
            left_inv := fun t => by
              ext; exact (Finset.mem_map.mp (Finset.mem_map.mpr ⟨t.1, t.2, rfl⟩ :
                t.1.1 ∈ BS_V)).choose_spec.2
            right_inv := fun t => by
              ext; exact (Finset.mem_map.mp t.2).choose_spec.2 }
        map_rel_iff' := Iff.rfl }
    refine ⟨by simpa [BS_V] using hBSblk.1.1,
      hBSblk.1.2.1.map e.toHom e.surjective, fun z hz => ?_⟩
    rcases Finset.mem_map.mp hz with ⟨t, ht, rfl⟩
    have heq_er : BS_V.erase t.1 = (BS.erase t).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext r; simp only [BS_V, mem_erase, mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hne, s, hs, rfl⟩; exact ⟨s, ⟨fun h => hne (congr_arg Subtype.val h), hs⟩, rfl⟩
      · rintro ⟨s, ⟨hne, hs⟩, rfl⟩; exact ⟨fun h => hne (Subtype.ext h), s, hs, rfl⟩
    change (ind G (BS_V.erase t.1)).Connected
    rw [heq_er]
    let et : ind (ind G S) (BS.erase t) ≃g
        ind G ((BS.erase t).map ⟨Subtype.val, Subtype.val_injective⟩) :=
      { toEquiv :=
          { toFun := fun r => ⟨r.1.1, Finset.mem_map.mpr ⟨r.1, r.2, rfl⟩⟩
            invFun := fun r =>
              let h := Finset.mem_map.mp r.2
              ⟨h.choose, h.choose_spec.1⟩
            left_inv := fun r => by
              ext; exact (Finset.mem_map.mp (Finset.mem_map.mpr ⟨r.1, r.2, rfl⟩ :
                r.1.1 ∈ (BS.erase t).map ⟨Subtype.val, Subtype.val_injective⟩)).choose_spec.2
            right_inv := fun r => by
              ext; exact (Finset.mem_map.mp r.2).choose_spec.2 }
        map_rel_iff' := Iff.rfl }
    have hdt : (ind (ind G S) (BS.erase t)).Connected := by convert hBSblk.1.2.2 t ht
    exact hdt.map et.toHom et.surjective
  have hB₁_sub : B₁ ⊆ BS_V := fun r hr =>
    Finset.mem_map.mpr ⟨⟨r, hB₁S hr⟩, hC1eq ▸ hsub1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩), rfl⟩
  have hB₂_sub : B₂ ⊆ BS_V := fun r hr =>
    Finset.mem_map.mpr ⟨⟨r, hB₂S hr⟩, hC2eq ▸ hsub2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩), rfl⟩
  exact hBne ((hB₁.2 BS_V hBS_V_is2 hB₁_sub).symm.trans (hB₂.2 BS_V hBS_V_is2 hB₂_sub))

/-- Exact characterization of `smallUnion` and `sVal` on a card `G - u` when `u ∈ K`
for a minimum cut-component `K` of `G - c`:
1. `c` is the UNIQUE vertex `x` of `G - u` with `sVal (G - u) k x = k - 1`.
2. `smallUnion (G - u) k ⟨c, _⟩` lifts to `K.erase u`. -/
private lemma minCutComp_card_sVal {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdeg : ∀ v : V, 2 ≤ G.degree v)
    {c : V} {K : Finset V} (hK : IsCutComp G c K)
    (hKmin : ∀ c' K', IsCutComp G c' K' → K.card ≤ K'.card)
    {u : V} (hu : u ∈ K) :
    let hcu : c ≠ u := fun h => hK.notMem (h ▸ hu)
    let lift : Finset ({u}ᶜ : Set V) → Finset V :=
      fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
    lift (smallUnion (G.induce {u}ᶜ) K.card ⟨c, hcu⟩) = K.erase u ∧
    sVal (G.induce {u}ᶜ) K.card ⟨c, hcu⟩ = K.card - 1 ∧
    ∀ x : ({u}ᶜ : Set V), x.1 ≠ c → sVal (G.induce {u}ᶜ) K.card x < K.card - 1 := by
  intro hcu lift
  have hk2 : 2 ≤ K.card := two_le_card_of_isCutComp hdeg hK
  obtain ⟨hB2, _, _⟩ := minCutComp_endBlock hconn hdeg hK hKmin
  have hsmall_c : lift (smallUnion (G.induce {u}ᶜ) K.card ⟨c, hcu⟩) = K.erase u := by
    have hGuc_nc : ¬ ((G.induce {u}ᶜ).induce {⟨c, hcu⟩}ᶜ).Connected := by
      intro hconn'
      obtain ⟨w, hwK⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hu]; omega : 0 < (K.erase u).card)
      rcases Finset.mem_erase.mp hwK with ⟨hwu, hwK'⟩
      have hwc : (⟨w, hwu⟩ : ({u}ᶜ : Set V)) ≠ ⟨c, hcu⟩ := by
        intro h
        have heq : w = c := congr_arg Subtype.val h
        exact hK.notMem (heq ▸ hwK')
      obtain ⟨K', hK', hdisj⟩ := hK.exists_other
      obtain ⟨z, hzK'⟩ := hK'.nonempty
      have hzu : z ≠ u := fun h => Finset.disjoint_left.mp hdisj hu (h ▸ hzK')
      have hzc : (⟨z, hzu⟩ : ({u}ᶜ : Set V)) ≠ ⟨c, hcu⟩ := by
        intro h
        have heq : z = c := congr_arg Subtype.val h
        exact hK'.notMem (heq ▸ hzK')
      obtain ⟨p⟩ := hconn' ⟨⟨w, hwu⟩, hwc⟩ ⟨⟨z, hzu⟩, hzc⟩
      have hstay : ∀ {a b : ({⟨c, hcu⟩}ᶜ : Set ({u}ᶜ : Set V))}
          (q : ((G.induce {u}ᶜ).induce {⟨c, hcu⟩}ᶜ).Walk a b), a.1.1 ∈ K → b.1.1 ∈ K := by
        intro a b q
        induction q with
        | nil => intro ha; exact ha
        | @cons s t d hst q' ih =>
          intro hs
          have htc : t.1.1 ≠ c := fun h => t.2 (Subtype.ext h)
          exact ih (hK.closed_adj hs htc hst)
      exact Finset.disjoint_left.mp hdisj (hstay p hwK') hzK'
    ext z
    simp only [lift, mem_map, mem_smallUnion, Function.Embedding.coeFn_mk, mem_erase]
    constructor
    · rintro ⟨a, ⟨L, hL, hLlt, haL⟩, rfl⟩
      refine ⟨a.2, ?_⟩
      obtain ⟨b, hbL, hub⟩ := cutComp_del_hits_u hKmin hL hLlt
      have hbc : b.1 ≠ c := fun h => hL.notMem ((Subtype.ext h : b = ⟨c, hcu⟩) ▸ hbL)
      have hbK : b.1 ∈ K := hK.closed_adj hu hbc hub
      obtain ⟨p⟩ := hL.connected ⟨b, hbL⟩ ⟨a, haL⟩
      have hstay : ∀ {s t : L} (q : (ind (G.induce {u}ᶜ) L).Walk s t), s.1.1 ∈ K → t.1.1 ∈ K := by
        intro s t q
        induction q with
        | nil => intro hs; exact hs
        | @cons s' t' d' hst q' ih =>
          intro hs
          have htc : t'.1.1 ≠ c := fun h => hL.notMem ((Subtype.ext h : t'.1 = ⟨c, hcu⟩) ▸ t'.2)
          exact ih (hK.closed_adj hs htc hst)
      exact hstay p hbK
    · rintro ⟨hzu, hzK⟩
      have hzc : (⟨z, hzu⟩ : ({u}ᶜ : Set V)) ≠ ⟨c, hcu⟩ := by
        intro h
        have heq : z = c := congr_arg Subtype.val h
        exact hK.notMem (heq ▸ hzK)
      let L := cutCompOf (G.induce {u}ᶜ) ⟨c, hcu⟩ ⟨⟨z, hzu⟩, hzc⟩
      have hL : IsCutComp (G.induce {u}ᶜ) ⟨c, hcu⟩ L := ⟨hGuc_nc, ⟨⟨z, hzu⟩, hzc⟩, rfl⟩
      have hLsub : lift L ⊆ K.erase u := by
        intro y hy
        rcases Finset.mem_map.mp hy with ⟨w, hwL, rfl⟩
        refine Finset.mem_erase.mpr ⟨w.2, ?_⟩
        rcases mem_cutCompOf.mp hwL with ⟨_, ⟨p⟩⟩
        have hstay : ∀ {s t : ({⟨c, hcu⟩}ᶜ : Set ({u}ᶜ : Set V))}
            (q : ((G.induce {u}ᶜ).induce {⟨c, hcu⟩}ᶜ).Walk s t), s.1.1 ∈ K → t.1.1 ∈ K := by
          intro s t q
          induction q with
          | nil => intro hs; exact hs
          | @cons s' t' d' hst q' ih =>
            intro hs
            have htc : t'.1.1 ≠ c := fun h => t'.2 (Subtype.ext h)
            exact ih (hK.closed_adj hs htc hst)
        exact hstay p hzK
      have hLlt : L.card < K.card := by
        have h1 : L.card = (lift L).card := (Finset.card_map _).symm
        have h2 := Finset.card_le_card hLsub
        have h3 := Finset.card_erase_lt_of_mem hu
        omega
      refine ⟨⟨z, hzu⟩, ⟨L, hL, hLlt, ?_⟩, rfl⟩
      exact mem_cutCompOf.mpr ⟨hzc, SimpleGraph.Reachable.refl _⟩
  have hs_c : sVal (G.induce {u}ᶜ) K.card ⟨c, hcu⟩ = K.card - 1 := by
    unfold sVal
    have h1 : (lift (smallUnion (G.induce {u}ᶜ) K.card ⟨c, hcu⟩)).card =
        (smallUnion (G.induce {u}ᶜ) K.card ⟨c, hcu⟩).card := Finset.card_map _
    rw [← h1, hsmall_c, Finset.card_erase_of_mem hu]
  refine ⟨hsmall_c, hs_c, fun x hxc => ?_⟩
  by_cases hxK : x.1 ∈ K
  · have hsub : lift (smallUnion (G.induce {u}ᶜ) K.card x) ⊆ (K.erase u).erase x.1 := by
      intro z hz
      rcases Finset.mem_map.mp hz with ⟨a, haS, rfl⟩
      rcases mem_smallUnion.mp haS with ⟨L, hL, hLlt, haL⟩
      have hax : a.1 ≠ x.1 := fun h => hL.notMem (Subtype.ext h ▸ haL)
      refine Finset.mem_erase.mpr ⟨hax, Finset.mem_erase.mpr ⟨a.2, ?_⟩⟩
      have hc_not_L : (⟨c, hcu⟩ : ({u}ᶜ : Set V)) ∉ L := by
        intro hcL
        obtain ⟨K', hK', hdisj⟩ := hK.exists_other
        have hK'sub : insert c K' ⊆ lift L := by
          intro y hy
          have hyu : y ≠ u := by
            rcases Finset.mem_insert.mp hy with rfl | hyK'
            · exact hcu
            · exact fun h => Finset.disjoint_left.mp hdisj hu (h ▸ hyK')
          refine Finset.mem_map.mpr ⟨⟨y, hyu⟩, ?_, rfl⟩
          obtain ⟨p⟩ := (hK'.connected_insert hconn) ⟨c, Finset.mem_insert_self c K'⟩ ⟨y, hy⟩
          have hstay : ∀ {s t : ↥(insert c K')} (q : (ind G (insert c K')).Walk s t),
              (∃ hs : s.1 ≠ u, (⟨s.1, hs⟩ : ({u}ᶜ : Set V)) ∈ L) →
              ∃ ht : t.1 ≠ u, (⟨t.1, ht⟩ : ({u}ᶜ : Set V)) ∈ L := by
            intro s t q
            induction q with
            | nil => intro h; exact h
            | @cons s' t' d' hst q' ih =>
              rintro ⟨_, hsL⟩
              have htu : t'.1 ≠ u := by
                rcases Finset.mem_insert.mp t'.2 with h | h
                · rw [h]; exact hcu
                · intro he; rw [he] at h; exact Finset.disjoint_left.mp hdisj hu h
              have htx : (⟨t'.1, htu⟩ : ({u}ᶜ : Set V)) ≠ x := by
                intro he
                have he' : t'.1 = x.1 := congr_arg Subtype.val he
                rcases Finset.mem_insert.mp t'.2 with h | h
                · exact hxc (he'.symm.trans h)
                · rw [he'] at h; exact Finset.disjoint_left.mp hdisj hxK h
              exact ih ⟨htu, hL.closed_adj hsL htx hst⟩
          obtain ⟨_, hmem⟩ := hstay p ⟨hcu, hcL⟩
          exact hmem
        have hle1 : K.card ≤ K'.card := hKmin c K' hK'
        have hle2 : (insert c K').card ≤ (lift L).card := Finset.card_le_card hK'sub
        have hcard_ins : (insert c K').card = K'.card + 1 := Finset.card_insert_of_notMem hK'.notMem
        have hcard_lift : (lift L).card = L.card := Finset.card_map _
        omega
      obtain ⟨b, hbL, hub⟩ := cutComp_del_hits_u hKmin hL hLlt
      have hbc : b.1 ≠ c := fun h => hc_not_L ((Subtype.ext h : b = ⟨c, hcu⟩) ▸ hbL)
      have hbK : b.1 ∈ K := hK.closed_adj hu hbc hub
      obtain ⟨p⟩ := hL.connected ⟨b, hbL⟩ ⟨a, haL⟩
      have hstay : ∀ {s t : L} (q : (ind (G.induce {u}ᶜ) L).Walk s t), s.1.1 ∈ K → t.1.1 ∈ K := by
        intro s t q
        induction q with
        | nil => intro hs; exact hs
        | @cons s' t' d' hst q' ih =>
          intro hs
          have htc : t'.1.1 ≠ c := fun h => hc_not_L ((Subtype.ext h : t'.1 = ⟨c, hcu⟩) ▸ t'.2)
          exact ih (hK.closed_adj hs htc hst)
      exact hstay p hbK
    unfold sVal
    have h1 : (lift (smallUnion (G.induce {u}ᶜ) K.card x)).card =
        (smallUnion (G.induce {u}ᶜ) K.card x).card := Finset.card_map _
    have h2 := Finset.card_le_card hsub
    have h3 : ((K.erase u).erase x.1).card = K.card - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨x.2, hxK⟩), Finset.card_erase_of_mem hu]
      omega
    omega
  · have hempty : smallUnion (G.induce {u}ᶜ) K.card x = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a haS
      rcases mem_smallUnion.mp haS with ⟨L, hL, hLlt, _⟩
      obtain ⟨b, hbL, hub⟩ := cutComp_del_hits_u hKmin hL hLlt
      have hbB : b.1 ∈ (insert c K).erase u := by
        refine Finset.mem_erase.mpr ⟨b.2, ?_⟩
        by_cases hbc : b.1 = c
        · exact hbc ▸ Finset.mem_insert_self c K
        · exact Finset.mem_insert_of_mem (hK.closed_adj hu hbc hub)
      have hBsub : (insert c K).erase u ⊆ lift L := by
        intro y hy
        rcases Finset.mem_erase.mp hy with ⟨hyu, _⟩
        refine Finset.mem_map.mpr ⟨⟨y, hyu⟩, ?_, rfl⟩
        obtain ⟨p⟩ := hB2.2.2 u (Finset.mem_insert_of_mem hu) ⟨b.1, hbB⟩ ⟨y, hy⟩
        have hstay : ∀ {s t : ↥((insert c K).erase u)}
            (q : (ind G ((insert c K).erase u)).Walk s t),
            (∃ hs : s.1 ≠ u, (⟨s.1, hs⟩ : ({u}ᶜ : Set V)) ∈ L) →
            ∃ ht : t.1 ≠ u, (⟨t.1, ht⟩ : ({u}ᶜ : Set V)) ∈ L := by
          intro s t q
          induction q with
          | nil => intro h; exact h
          | @cons s' t' d' hst q' ih =>
            rintro ⟨_, hsL⟩
            have htu : t'.1 ≠ u := (Finset.mem_erase.mp t'.2).1
            have htx : (⟨t'.1, htu⟩ : ({u}ᶜ : Set V)) ≠ x := by
              intro he
              have he' : t'.1 = x.1 := congr_arg Subtype.val he
              rcases Finset.mem_insert.mp (Finset.mem_erase.mp t'.2).2 with h | h
              · exact hxc (he'.symm.trans h)
              · exact hxK (he' ▸ h)
            exact ih ⟨htu, hL.closed_adj hsL htx hst⟩
        obtain ⟨_, hmem⟩ := hstay p ⟨b.2, hbL⟩
        exact hmem
      have hle := Finset.card_le_card hBsub
      have hc1 : ((insert c K).erase u).card = K.card := by
        rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hu),
          Finset.card_insert_of_notMem hK.notMem]
        omega
      have hc2 : (lift L).card = L.card := Finset.card_map _
      omega
    unfold sVal
    rw [hempty, Finset.card_empty]
    omega

/-- Exact characterization of GOOD cards: `IsGoodCard G k u` holds iff `u` belongs to a
size-`k` cut-component `K` of `G - c`! -/
private lemma isGoodCard_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (hcut : ∃ c : V, ¬ (G.induce {c}ᶜ).Connected) (u : V) :
    IsGoodCard G (minCutCompSize G) u ↔
      ∃ c K, IsCutComp G c K ∧ K.card = minCutCompSize G ∧ u ∈ K := by
  have hcard2 : 2 ≤ Fintype.card V := by
    obtain ⟨c, _⟩ := hcut
    have hpos : 2 ≤ (G.neighborFinset c).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg c
    have := Finset.card_le_univ (G.neighborFinset c)
    omega
  obtain ⟨⟨c₀, K₀, hK₀, hK₀c⟩, hmin⟩ := minCutCompSize_spec hcard2 hcut
  set k := minCutCompSize G with hk_def
  have hk2 : 2 ≤ k := by rw [← hK₀c]; exact two_le_card_of_isCutComp hdeg hK₀
  constructor
  · rintro ⟨hGu_conn, hdrop, hsame, ⟨x, hxs⟩⟩
    obtain ⟨Bu, ⟨hBu_blk, huBu⟩, hBu_uniq⟩ :=
      unique_block_of_nonCutVertex (by have := hdeg u; omega) hGu_conn
    obtain ⟨hdel_gt, hdel_eq⟩ :=
      numBlocksOfSize_del_nonCutVertex (by have := hdeg u; omega) hGu_conn hBu_blk huBu
    have hBu_lt_V : Bu.card < Fintype.card V := by
      have hle := Finset.card_le_univ Bu
      refine lt_of_le_of_ne hle fun heq => ?_
      have hBuniv : Bu = Finset.univ := Finset.eq_univ_of_card Bu heq
      obtain ⟨c, hc⟩ := hcut
      have hconn' := hBu_blk.1.2.2 c (hBuniv ▸ Finset.mem_univ c)
      rw [hBuniv] at hconn'
      exact hc (hconn'.map (delIso G c).symm.toHom (delIso G c).symm.surjective)
    have hBu_card : Bu.card = k + 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hdel_gt (k + 1) hlt; omega
      · have := hsame Bu.card hgt hBu_lt_V; omega
    have hnbr_in_Bu : ∀ w : V, G.Adj u w → w ∈ Bu := by
      intro w huw
      obtain ⟨B', ⟨hB'blk, hsub⟩, _⟩ := existsUnique_block_of_is2Conn (is2Conn_pair huw)
      have hB'eq : B' = Bu := hBu_uniq B' ⟨hB'blk, hsub (by simp)⟩
      exact hB'eq ▸ hsub (by simp)
    let lift : Finset ({u}ᶜ : Set V) → Finset V :=
      fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hSU_ne : (smallUnion (G.induce {u}ᶜ) k x).Nonempty :=
      Finset.card_pos.mp (by unfold sVal at hxs; omega)
    obtain ⟨a₀, ha₀S⟩ := hSU_ne
    obtain ⟨L₀, hL₀, hL₀lt, _⟩ := mem_smallUnion.mp ha₀S
    have hx_in_Bu : x.1 ∈ Bu.erase u := by
      by_contra hxnot
      obtain ⟨b, hbL, hub⟩ := cutComp_del_hits_u hmin hL₀ hL₀lt
      have hbBu : b.1 ∈ Bu.erase u := Finset.mem_erase.mpr ⟨b.2, hnbr_in_Bu b.1 hub⟩
      have hBsub : Bu.erase u ⊆ lift L₀ := by
        intro y hy
        rcases Finset.mem_erase.mp hy with ⟨hyu, _⟩
        refine Finset.mem_map.mpr ⟨⟨y, hyu⟩, ?_, rfl⟩
        obtain ⟨p⟩ := hBu_blk.1.2.2 u huBu ⟨b.1, hbBu⟩ ⟨y, hy⟩
        have hstay : ∀ {s t : ↥(Bu.erase u)} (q : (ind G (Bu.erase u)).Walk s t),
            (∃ hs : s.1 ≠ u, (⟨s.1, hs⟩ : ({u}ᶜ : Set V)) ∈ L₀) →
            ∃ ht : t.1 ≠ u, (⟨t.1, ht⟩ : ({u}ᶜ : Set V)) ∈ L₀ := by
          intro s t q
          induction q with
          | nil => intro h; exact h
          | @cons s' t' d' hst q' ih =>
            rintro ⟨_, hsL⟩
            have htu : t'.1 ≠ u := (Finset.mem_erase.mp t'.2).1
            have htx : (⟨t'.1, htu⟩ : ({u}ᶜ : Set V)) ≠ x :=
              fun he => hxnot ((congr_arg Subtype.val he : t'.1 = x.1) ▸ t'.2)
            exact ih ⟨htu, hL₀.closed_adj hsL htx hst⟩
        obtain ⟨_, hmem⟩ := hstay p ⟨b.2, hbL⟩
        exact hmem
      have hle := Finset.card_le_card hBsub
      have hc1 : (Bu.erase u).card = k := by rw [Finset.card_erase_of_mem huBu, hBu_card]; omega
      have hc2 : (lift L₀).card = L₀.card := Finset.card_map _
      omega
    have hSU_sub : lift (smallUnion (G.induce {u}ᶜ) k x) ⊆ (Bu.erase u).erase x.1 := by
      intro z hz
      rcases Finset.mem_map.mp hz with ⟨a, haS, rfl⟩
      rcases mem_smallUnion.mp haS with ⟨L, hL, hLlt, haL⟩
      have hax : a.1 ≠ x.1 := fun h => hL.notMem (Subtype.ext h ▸ haL)
      refine Finset.mem_erase.mpr ⟨hax, Finset.mem_erase.mpr ⟨a.2, ?_⟩⟩
      by_contra ha_not_Bu
      obtain ⟨b, hbL, hub⟩ := cutComp_del_hits_u hmin hL hLlt
      have hbBu : b.1 ∈ Bu := hnbr_in_Bu b.1 hub
      obtain ⟨p⟩ := hL.connected ⟨b, hbL⟩ ⟨a, haL⟩
      have hex_exit : ∃ (w y : L), w.1.1 ∈ Bu ∧ y.1.1 ∉ Bu ∧ G.Adj w.1.1 y.1.1 := by
        have hstep : ∀ {s t : L} (q : (ind (G.induce {u}ᶜ) L).Walk s t),
            s.1.1 ∈ Bu → t.1.1 ∉ Bu →
            ∃ w y : L, w.1.1 ∈ Bu ∧ y.1.1 ∉ Bu ∧ G.Adj w.1.1 y.1.1 := by
          intro s t q
          induction q with
          | nil => intro hs hns; exact absurd hs hns
          | @cons s' t' d' hst q' ih =>
            intro hs hnd
            by_cases ht : t'.1.1 ∈ Bu
            · exact ih ht hnd
            · exact ⟨s', t', hs, ht, hst⟩
        exact hstep p hbBu ha_not_Bu
      obtain ⟨w, y, hwBu, hyNotBu, hwy⟩ := hex_exit
      obtain ⟨Bwy, ⟨hBwy_blk, hsub_wy⟩, _⟩ := existsUnique_block_of_is2Conn (is2Conn_pair hwy)
      have hBne : Bu ≠ Bwy := fun heq => hyNotBu (heq ▸ hsub_wy (by simp))
      have hwy_ne : y.1.1 ≠ w.1.1 := (G.ne_of_adj hwy).symm
      obtain ⟨hM, hBu_disj_M⟩ := block_exit_cutComp_disjoint hBu_blk hBwy_blk hBne
        hwBu (hsub_wy (by simp)) (hsub_wy (by simp)) hwy_ne (by have := hdeg w.1.1; omega)
      let M := cutCompOf G w.1.1 ⟨y.1.1, hwy_ne⟩
      have hu_not_M : u ∉ M := hBu_disj_M u (Finset.mem_erase.mpr ⟨Ne.symm w.1.2, huBu⟩)
      have hx_not_M : x.1 ∉ M := hBu_disj_M x.1 (Finset.mem_erase.mpr
        ⟨fun h => hL.notMem ((Subtype.ext h.symm : w.1 = x) ▸ w.2),
         (Finset.mem_erase.mp hx_in_Bu).2⟩)
      have hMsub : M ⊆ lift L := by
        intro t ht
        have htu : t ≠ u := fun h => hu_not_M (h ▸ ht)
        refine Finset.mem_map.mpr ⟨⟨t, htu⟩, ?_, rfl⟩
        obtain ⟨q⟩ := hM.connected ⟨y.1.1, mem_cutCompOf.mpr
          ⟨hwy_ne, SimpleGraph.Reachable.refl _⟩⟩ ⟨t, ht⟩
        have hstay : ∀ {s' t' : M} (r : (ind G M).Walk s' t'),
            (∃ hs : s'.1 ≠ u, (⟨s'.1, hs⟩ : ({u}ᶜ : Set V)) ∈ L) →
            ∃ ht' : t'.1 ≠ u, (⟨t'.1, ht'⟩ : ({u}ᶜ : Set V)) ∈ L := by
          intro s' t' r
          induction r with
          | nil => intro h; exact h
          | @cons a' b' d' hab' r' ih =>
            rintro ⟨_, haL'⟩
            have hbu : b'.1 ≠ u := fun h => hu_not_M (h ▸ b'.2)
            have hbx : (⟨b'.1, hbu⟩ : ({u}ᶜ : Set V)) ≠ x :=
              fun he => hx_not_M ((congr_arg Subtype.val he : b'.1 = x.1) ▸ b'.2)
            exact ih ⟨hbu, hL.closed_adj haL' hbx hab'⟩
        obtain ⟨_, hmem⟩ := hstay q ⟨y.1.2, y.2⟩
        exact hmem
      have hle1 := hmin w.1.1 M hM
      have hle2 := Finset.card_le_card hMsub
      have hcL : (lift L).card = L.card := Finset.card_map _
      omega
    have hSU_eq : lift (smallUnion (G.induce {u}ᶜ) k x) = (Bu.erase u).erase x.1 := by
      refine Finset.eq_of_subset_of_card_le hSU_sub ?_
      have hc1 : (lift (smallUnion (G.induce {u}ᶜ) k x)).card = k - 1 := by
        rw [Finset.card_map]; exact hxs
      have hc2 : ((Bu.erase u).erase x.1).card = k - 1 := by
        rw [Finset.card_erase_of_mem hx_in_Bu, Finset.card_erase_of_mem huBu, hBu_card]; omega
      omega
    have hno_out : ∀ z ∈ Bu.erase x.1, ∀ y : V, y ∉ Bu → ¬ G.Adj z y := by
      intro z hz y hyNotBu hzy
      by_cases hzu : z = u
      · exact hyNotBu (hnbr_in_Bu y (hzu ▸ hzy))
      · have hzSU : z ∈ lift (smallUnion (G.induce {u}ᶜ) k x) := by
          rw [hSU_eq]
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1,
            Finset.mem_erase.mpr ⟨hzu, (Finset.mem_erase.mp hz).2⟩⟩
        rcases Finset.mem_map.mp hzSU with ⟨a, haS, haz⟩
        rcases mem_smallUnion.mp haS with ⟨L, hL, hLlt, haL⟩
        have hyu : y ≠ u := fun h => hyNotBu (h ▸ huBu)
        have hyx : (⟨y, hyu⟩ : ({u}ᶜ : Set V)) ≠ x := by
          intro h
          have hyx' : y = x.1 := congr_arg Subtype.val h
          rw [hyx'] at hyNotBu
          exact hyNotBu (Finset.mem_erase.mp hx_in_Bu).2
        have hadj' : (G.induce {u}ᶜ).Adj a ⟨y, hyu⟩ := by
          change G.Adj a.1 y; change a.1 = z at haz; rw [haz]; exact hzy
        have hyL : (⟨y, hyu⟩ : ({u}ᶜ : Set V)) ∈ L := hL.closed_adj haL hyx hadj'
        have hySU : y ∈ lift (smallUnion (G.induce {u}ᶜ) k x) :=
          Finset.mem_map.mpr ⟨⟨y, hyu⟩, mem_smallUnion.mpr ⟨L, hL, hLlt, hyL⟩, rfl⟩
        rw [hSU_eq] at hySU
        exact hyNotBu (Finset.mem_erase.mp (Finset.mem_erase.mp hySU).2).2
    let K := Bu.erase x.1
    have hKcard : K.card = k := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mp hx_in_Bu).2, hBu_card]; omega
    have huK : u ∈ K := Finset.mem_erase.mpr ⟨Ne.symm x.2, huBu⟩
    have hK_eq_comp : K = cutCompOf G x.1 ⟨u, Ne.symm x.2⟩ := by
      ext z
      simp only [mem_cutCompOf]
      constructor
      · intro hzK
        have hzx : z ≠ x.1 := (Finset.mem_erase.mp hzK).1
        refine ⟨hzx, ?_⟩
        obtain ⟨p⟩ := hBu_blk.1.2.2 x.1 (Finset.mem_erase.mp hx_in_Bu).2 ⟨u, huK⟩ ⟨z, hzK⟩
        let incK : ind G (Bu.erase x.1) →g G.induce {x.1}ᶜ :=
          ⟨fun t => ⟨t.1, (Finset.mem_erase.mp t.2).1⟩, fun h => h⟩
        exact ⟨p.map incK⟩
      · rintro ⟨hzx, ⟨p⟩⟩
        have hstay : ∀ {a b : ({x.1}ᶜ : Set V)} (q : (G.induce {x.1}ᶜ).Walk a b),
            a.1 ∈ K → b.1 ∈ K := by
          intro a b q
          induction q with
          | nil => intro ha; exact ha
          | @cons s t d hst q' ih =>
            intro hs
            have htBu : t.1 ∈ Bu := by
              by_contra hnt; exact hno_out s.1 hs t.1 hnt hst
            exact ih (Finset.mem_erase.mpr ⟨t.2, htBu⟩)
        exact hstay p huK
    have hGx_nc : ¬ (G.induce {x.1}ᶜ).Connected := by
      intro hGx
      have hex : ∃ z : V, z ∉ Bu := by
        by_contra hall; push Not at hall
        have : Bu = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [this, Finset.card_univ] at hBu_lt_V; omega
      obtain ⟨z, hzNotBu⟩ := hex
      have hzx : z ≠ x.1 := fun h => hzNotBu (h ▸ (Finset.mem_erase.mp hx_in_Bu).2)
      have hzK : z ∈ K := by
        rw [hK_eq_comp]
        exact mem_cutCompOf.mpr ⟨hzx, hGx ⟨u, Ne.symm x.2⟩ ⟨z, hzx⟩⟩
      exact hzNotBu (Finset.mem_erase.mp hzK).2
    exact ⟨x.1, K, ⟨hGx_nc, ⟨u, Ne.symm x.2⟩, hK_eq_comp⟩, hKcard, huK⟩
  · rintro ⟨c, K, hK, hKcard, huK⟩
    have hKmin : ∀ c' K', IsCutComp G c' K' → K.card ≤ K'.card := fun c' K' h' =>
      hKcard.symm ▸ hmin c' K' h'
    obtain ⟨_, hBblk, hGu_conn⟩ := minCutComp_endBlock hconn hdeg hK hKmin
    have hBcard : (insert c K).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hK.notMem, hKcard]
    obtain ⟨hdel_gt, hdel_eq⟩ :=
      numBlocksOfSize_del_nonCutVertex (by have := hdeg u; omega) (hGu_conn u huK)
        hBblk (Finset.mem_insert_of_mem huK)
    rw [hBcard] at hdel_gt hdel_eq
    obtain ⟨_, hs_c, _⟩ := minCutComp_card_sVal hconn hdeg hK hKmin huK
    rw [hKcard] at hs_c
    exact ⟨hGu_conn u huK, by omega, fun s hs _ => hdel_gt s hs,
      ⟨⟨c, fun h => hK.notMem (h ▸ huK)⟩, hs_c⟩⟩

/-! ## Part 4B: Rooted isomorphism, gluing, `cntEndBlock`, and Bondy (1969) -/

/-- Rooted graph isomorphism: a graph isomorphism mapping `c₁` to `c₂`. -/
def RootedIso {α β : Type*} (G₁ : SimpleGraph α) (c₁ : α) (G₂ : SimpleGraph β) (c₂ : β) : Prop :=
  ∃ f : G₁ ≃g G₂, f c₁ = c₂

private lemma RootedIso.refl {α : Type*} (G₁ : SimpleGraph α) (c₁ : α) :
    RootedIso G₁ c₁ G₁ c₁ :=
  ⟨SimpleGraph.Iso.refl, rfl⟩

private lemma RootedIso.symm {α β : Type*} {G₁ : SimpleGraph α} {c₁ : α}
    {G₂ : SimpleGraph β} {c₂ : β} (h : RootedIso G₁ c₁ G₂ c₂) :
    RootedIso G₂ c₂ G₁ c₁ := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.symm, by rw [← hf, f.symm_apply_apply]⟩

private lemma RootedIso.trans {α β γ : Type*} {G₁ : SimpleGraph α} {c₁ : α}
    {G₂ : SimpleGraph β} {c₂ : β} {G₃ : SimpleGraph γ} {c₃ : γ}
    (h₁ : RootedIso G₁ c₁ G₂ c₂) (h₂ : RootedIso G₂ c₂ G₃ c₃) :
    RootedIso G₁ c₁ G₃ c₃ := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  exact ⟨f.trans g, by simp [hf, hg]⟩

/-- Every finite rooted graph on `k + 1` vertices has a rooted isomorphic representative on `Fin (k + 1)`
with root `0`. -/
private lemma exists_rooted_rep {α : Type*} [Fintype α] (X : SimpleGraph α) (c : α)
    {k : ℕ} (hcard : Fintype.card α = k + 1) :
    ∃ R : SimpleGraph (Fin (k + 1)), RootedIso X c R 0 := by
  let e0 : α ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hcard
  let e : α ≃ Fin (k + 1) := e0.trans (Equiv.swap (e0 c) 0)
  have hec : e c = 0 := by simp [e]
  refine ⟨X.comap e.symm, ⟨{ toEquiv := e, map_rel_iff' := by intro a b; simp [SimpleGraph.comap_adj] }, hec⟩⟩

/-- Gluing lemma: if `K` is a cut-component of `G - c` and `K'` is a cut-component of `H - c'`,
and both the end-blocks `(insert c K, c) ≃ (insert c' K', c')` and the complements
`(V \ K, c) ≃ (W \ K', c')` are rooted-isomorphic, then `G ≃g H`. -/
private lemma glue_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {c : V} {K : Finset V} {c' : W} {K' : Finset W}
    (hK : IsCutComp G c K) (hK' : IsCutComp H c' K')
    (hB : RootedIso (ind G (insert c K)) ⟨c, Finset.mem_insert_self c K⟩
                    (ind H (insert c' K')) ⟨c', Finset.mem_insert_self c' K'⟩)
    (hQ : RootedIso (ind G (Finset.univ \ K))
                      ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hK.notMem⟩⟩
                    (ind H (Finset.univ \ K'))
                      ⟨c', Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hK'.notMem⟩⟩) :
    Nonempty (G ≃g H) := by
  obtain ⟨f₁, hf₁⟩ := hB
  obtain ⟨f₂, hf₂⟩ := hQ
  have hcQ : c ∈ Finset.univ \ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hK.notMem⟩
  have hc'Q : c' ∈ Finset.univ \ K' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hK'.notMem⟩
  have hf₁_K : ∀ {x : V} (hx : x ∈ K), (f₁ ⟨x, Finset.mem_insert_of_mem hx⟩).1 ∈ K' := by
    intro x hx
    have hxc : x ≠ c := fun h => hK.notMem (h ▸ hx)
    have hne : f₁ ⟨x, Finset.mem_insert_of_mem hx⟩ ≠ ⟨c', Finset.mem_insert_self c' K'⟩ := by
      intro heq
      have h1 : (⟨x, Finset.mem_insert_of_mem hx⟩ : ↥(insert c K)) = ⟨c, Finset.mem_insert_self c K⟩ :=
        f₁.injective (heq.trans hf₁.symm)
      exact hxc (congr_arg Subtype.val h1)
    exact (Finset.mem_insert.mp (f₁ ⟨x, Finset.mem_insert_of_mem hx⟩).2).resolve_left
      (fun h => hne (Subtype.ext h))
  have hf₁s_K : ∀ {y : W} (hy : y ∈ K'), (f₁.symm ⟨y, Finset.mem_insert_of_mem hy⟩).1 ∈ K := by
    intro y hy
    have hyc : y ≠ c' := fun h => hK'.notMem (h ▸ hy)
    have hne : f₁.symm ⟨y, Finset.mem_insert_of_mem hy⟩ ≠ ⟨c, Finset.mem_insert_self c K⟩ := by
      intro heq
      have h1 : (⟨y, Finset.mem_insert_of_mem hy⟩ : ↥(insert c' K')) = ⟨c', Finset.mem_insert_self c' K'⟩ := by
        rw [← hf₁, ← heq, f₁.apply_symm_apply]
      exact hyc (congr_arg Subtype.val h1)
    exact (Finset.mem_insert.mp (f₁.symm ⟨y, Finset.mem_insert_of_mem hy⟩).2).resolve_left
      (fun h => hne (Subtype.ext h))
  let toF (x : V) : W :=
    if hx : x ∈ K then (f₁ ⟨x, Finset.mem_insert_of_mem hx⟩).1
    else (f₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1
  let invF (y : W) : V :=
    if hy : y ∈ K' then (f₁.symm ⟨y, Finset.mem_insert_of_mem hy⟩).1
    else (f₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).1
  have htoF_c : toF c = c' := by
    simp only [toF, dif_neg hK.notMem]
    exact congr_arg Subtype.val hf₂
  have htoF_notK : ∀ {x : V} (hx : x ∉ K), toF x ∉ K' := by
    intro x hx
    simp only [toF, dif_neg hx]
    exact (Finset.mem_sdiff.mp (f₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).2).2
  have htoF_inK : ∀ {x : V} (hx : x ∈ K), toF x ∈ K' := by
    intro x hx; simp only [toF, dif_pos hx]; exact hf₁_K hx
  have hleft : Function.LeftInverse invF toF := by
    intro x
    by_cases hx : x ∈ K
    · have hy : toF x ∈ K' := htoF_inK hx
      simp only [invF, dif_pos hy]
      have hsub : (⟨toF x, Finset.mem_insert_of_mem hy⟩ : ↥(insert c' K')) =
          f₁ ⟨x, Finset.mem_insert_of_mem hx⟩ := Subtype.ext (by simp [toF, hx])
      rw [hsub, f₁.symm_apply_apply]
    · have hy : toF x ∉ K' := htoF_notK hx
      simp only [invF, dif_neg hy]
      have hsub : (⟨toF x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩ : ↥(Finset.univ \ K')) =
          f₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩ := Subtype.ext (by simp [toF, hx])
      rw [hsub, f₂.symm_apply_apply]
  have hright : Function.RightInverse invF toF := by
    intro y
    by_cases hy : y ∈ K'
    · have hx : invF y ∈ K := by simp only [invF, dif_pos hy]; exact hf₁s_K hy
      simp only [toF, dif_pos hx]
      have hsub : (⟨invF y, Finset.mem_insert_of_mem hx⟩ : ↥(insert c K)) =
          f₁.symm ⟨y, Finset.mem_insert_of_mem hy⟩ := Subtype.ext (by simp [invF, hy])
      rw [hsub, f₁.apply_symm_apply]
    · have hx : invF y ∉ K := by
        simp only [invF, dif_neg hy]
        exact (Finset.mem_sdiff.mp (f₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).2).2
      simp only [toF, dif_neg hx]
      have hsub : (⟨invF y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩ : ↥(Finset.univ \ K)) =
          f₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩ := Subtype.ext (by simp [invF, hy])
      rw [hsub, f₂.apply_symm_apply]
  have hrel : ∀ {a b : V}, H.Adj (toF a) (toF b) ↔ G.Adj a b := by
    intro a b
    by_cases ha : a ∈ K <;> by_cases hb : b ∈ K
    · simp only [toF, dif_pos ha, dif_pos hb]
      exact f₁.map_rel_iff
    · by_cases hbc : b = c
      · subst hbc
        rw [htoF_c]
        simp only [toF, dif_pos ha]
        have heq := f₁.map_rel_iff (a := ⟨a, Finset.mem_insert_of_mem ha⟩)
          (b := ⟨b, Finset.mem_insert_self b K⟩)
        rw [hf₁] at heq
        exact heq
      · have hb_not : b ∉ insert c K := by
          simp only [mem_insert, not_or]; exact ⟨hbc, hb⟩
        have hfb_not : toF b ∉ insert c' K' := by
          simp only [mem_insert, not_or]
          refine ⟨?_, htoF_notK hb⟩
          intro hfb
          exact hbc (hleft b ▸ hleft c ▸ congr_arg invF (hfb.trans htoF_c.symm))
        exact iff_of_false (hK'.no_edge_out (htoF_inK ha) hfb_not) (hK.no_edge_out ha hb_not)
    · by_cases hac : a = c
      · subst hac
        rw [htoF_c]
        simp only [toF, dif_pos hb]
        have heq := f₁.map_rel_iff (a := ⟨a, Finset.mem_insert_self a K⟩)
          (b := ⟨b, Finset.mem_insert_of_mem hb⟩)
        rw [hf₁] at heq
        exact heq
      · have ha_not : a ∉ insert c K := by
          simp only [mem_insert, not_or]; exact ⟨hac, ha⟩
        have hfa_not : toF a ∉ insert c' K' := by
          simp only [mem_insert, not_or]
          refine ⟨?_, htoF_notK ha⟩
          intro hfa
          exact hac (hleft a ▸ hleft c ▸ congr_arg invF (hfa.trans htoF_c.symm))
        exact iff_of_false
          (fun h => hK'.no_edge_out (htoF_inK hb) hfa_not h.symm)
          (fun h => hK.no_edge_out hb ha_not h.symm)
    · simp only [toF, dif_neg ha, dif_neg hb]
      exact f₂.map_rel_iff
  exact ⟨{ toEquiv := ⟨toF, invF, hleft, hright⟩, map_rel_iff' := hrel }⟩

/-- From any matched GOOD card `G - u ≃g H - w` (with `u ∈ K` of `G - c` and `w ∈ K'` of `H - c'`),
we recover a rooted isomorphism `(G - K, c) ≃ (H - K', c')`. -/
private lemma rooted_base_iso_of_good {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hconnG : G.Connected) (hdegG : ∀ v : V, 2 ≤ G.degree v)
    (hconnH : H.Connected) (hdegH : ∀ w : W, 2 ≤ H.degree w)
    {k : ℕ}
    (hminG : ∀ c K, IsCutComp G c K → k ≤ K.card)
    (hminH : ∀ c K, IsCutComp H c K → k ≤ K.card)
    {c : V} {K : Finset V} {u : V}
    (hK : IsCutComp G c K) (hKcard : K.card = k) (hu : u ∈ K)
    {c' : W} {K' : Finset W} {w : W}
    (hK' : IsCutComp H c' K') (hK'card : K'.card = k) (hw : w ∈ K')
    (f : G.induce {u}ᶜ ≃g H.induce {w}ᶜ) :
    RootedIso (ind G (Finset.univ \ K))
                ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hK.notMem⟩⟩
              (ind H (Finset.univ \ K'))
                ⟨c', Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hK'.notMem⟩⟩ := by
  have hcu : c ∈ ({u}ᶜ : Set V) := fun h => hK.notMem (h ▸ hu)
  have hc'w : c' ∈ ({w}ᶜ : Set W) := fun h => hK'.notMem (h ▸ hw)
  obtain ⟨hsuG, hsG_c, hsG_lt⟩ :=
    minCutComp_card_sVal hconnG hdegG hK (fun c0 K0 h0 => hKcard.symm ▸ hminG c0 K0 h0) hu
  obtain ⟨hsuH, hsH_c, hsH_lt⟩ :=
    minCutComp_card_sVal hconnH hdegH hK' (fun c0 K0 h0 => hK'card.symm ▸ hminH c0 K0 h0) hw
  rw [hKcard] at hsuG hsG_c hsG_lt
  rw [hK'card] at hsuH hsH_c hsH_lt
  dsimp only at hsuG hsuH
  -- `f ⟨c, hcu⟩ = ⟨c', hc'w⟩` by uniqueness of the `sVal = k - 1` maximizer!
  have hfc : f ⟨c, hcu⟩ = ⟨c', hc'w⟩ := by
    by_contra hne
    have hne' : (f ⟨c, hcu⟩).1 ≠ c' := fun h => hne (Subtype.ext h)
    have hlt := hsH_lt (f ⟨c, hcu⟩) hne'
    rw [sVal_eq_of_iso f k ⟨c, hcu⟩, hsG_c] at hlt
    omega
  -- `f` maps `smallUnion (G - u) k ⟨c, hcu⟩` onto `smallUnion (H - w) k ⟨c', hc'w⟩`,
  -- so `f` maps `univ \ smallUnion` (i.e. `univ \ K`) onto `univ \ smallUnion` (i.e. `univ \ K'`)!
  have hsu_map : smallUnion (H.induce {w}ᶜ) k ⟨c', hc'w⟩ =
      (smallUnion (G.induce {u}ᶜ) k ⟨c, hcu⟩).map f.toEquiv.toEmbedding := by
    rw [← hfc]; exact smallUnion_map f k ⟨c, hcu⟩
  have hmem_G : ∀ x : ({u}ᶜ : Set V), x ∈ smallUnion (G.induce {u}ᶜ) k ⟨c, hcu⟩ ↔ x.1 ∈ K := by
    intro x
    have hx_iff : x.1 ∈ (smallUnion (G.induce {u}ᶜ) k ⟨c, hcu⟩).map ⟨Subtype.val, Subtype.val_injective⟩ ↔
        x.1 ∈ K.erase u := by rw [hsuG]
    rw [Finset.mem_erase] at hx_iff
    simp only [mem_map, Function.Embedding.coeFn_mk] at hx_iff
    constructor
    · intro hx; exact (hx_iff.mp ⟨x, hx, rfl⟩).2
    · intro hxK
      obtain ⟨a, ha, hax⟩ := hx_iff.mpr ⟨x.2, hxK⟩
      exact (Subtype.ext hax : a = x) ▸ ha
  have hmem_H : ∀ y : ({w}ᶜ : Set W), y ∈ smallUnion (H.induce {w}ᶜ) k ⟨c', hc'w⟩ ↔ y.1 ∈ K' := by
    intro y
    have hy_iff : y.1 ∈ (smallUnion (H.induce {w}ᶜ) k ⟨c', hc'w⟩).map ⟨Subtype.val, Subtype.val_injective⟩ ↔
        y.1 ∈ K'.erase w := by rw [hsuH]
    rw [Finset.mem_erase] at hy_iff
    simp only [mem_map, Function.Embedding.coeFn_mk] at hy_iff
    constructor
    · intro hy; exact (hy_iff.mp ⟨y, hy, rfl⟩).2
    · intro hyK'
      obtain ⟨a, ha, hay⟩ := hy_iff.mpr ⟨y.2, hyK'⟩
      exact (Subtype.ext hay : a = y) ▸ ha
  let toQ (x : ↥(Finset.univ \ K)) : ↥(Finset.univ \ K') :=
    let hxnotK : x.1 ∉ K := (Finset.mem_sdiff.mp x.2).2
    let hxu : x.1 ≠ u := fun h => hxnotK (h ▸ hu)
    ⟨(f ⟨x.1, hxu⟩).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hK'm => by
      have h1 : f ⟨x.1, hxu⟩ ∈ smallUnion (H.induce {w}ᶜ) k ⟨c', hc'w⟩ := (hmem_H _).mpr hK'm
      rw [hsu_map, Finset.mem_map] at h1
      obtain ⟨a, ha, hfa⟩ := h1
      have haeq : a = ⟨x.1, hxu⟩ := f.injective hfa
      exact hxnotK ((hmem_G ⟨x.1, hxu⟩).mp (haeq ▸ ha))⟩⟩
  let invQ (y : ↥(Finset.univ \ K')) : ↥(Finset.univ \ K) :=
    let hynotK' : y.1 ∉ K' := (Finset.mem_sdiff.mp y.2).2
    let hyw : y.1 ≠ w := fun h => hynotK' (h ▸ hw)
    ⟨(f.symm ⟨y.1, hyw⟩).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hKm => by
      have h1 : f.symm ⟨y.1, hyw⟩ ∈ smallUnion (G.induce {u}ᶜ) k ⟨c, hcu⟩ := (hmem_G _).mpr hKm
      have h2 : f (f.symm ⟨y.1, hyw⟩) ∈ smallUnion (H.induce {w}ᶜ) k ⟨c', hc'w⟩ := by
        rw [hsu_map]; exact Finset.mem_map.mpr ⟨_, h1, rfl⟩
      rw [f.apply_symm_apply] at h2
      exact hynotK' ((hmem_H _).mp h2)⟩⟩
  refine ⟨{ toEquiv := ⟨toQ, invQ, fun x => ?_, fun y => ?_⟩, map_rel_iff' := fun {a b} => f.map_rel_iff }, ?_⟩
  · ext
    simp only [toQ, invQ]
    exact congr_arg Subtype.val (f.symm_apply_apply _)
  · ext
    simp only [toQ, invQ]
    exact congr_arg Subtype.val (f.apply_symm_apply _)
  · ext
    simp only [toQ]
    exact congr_arg Subtype.val hfc

/-- Number of size-`(k + 1)` 2-connected rooted end-blocks `(insert c K, c)` of `X`
rooted-isomorphic to `(R, 0)`. -/
noncomputable def cntEndBlock {α : Type*} [Fintype α] [DecidableEq α] (X : SimpleGraph α) (k : ℕ)
    (R : SimpleGraph (Fin (k + 1))) : ℕ :=
  (Finset.univ.filter fun p : α × Finset α =>
    IsCutComp X p.1 p.2 ∧ p.2.card = k ∧ Is2Conn X (insert p.1 p.2) ∧
    RootedIso (ind X (insert p.1 p.2)) ⟨p.1, Finset.mem_insert_self p.1 p.2⟩ R 0).card

private lemma cntEndBlock_eq_of_iso {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {X : SimpleGraph α} {Y : SimpleGraph β} (f : X ≃g Y)
    (k : ℕ) (R : SimpleGraph (Fin (k + 1))) :
    cntEndBlock X k R = cntEndBlock Y k R := by
  unfold cntEndBlock
  refine Finset.card_bij (fun p _ => (f p.1, p.2.map f.toEquiv.toEmbedding)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    rcases hp with ⟨hK, hKc, h2, hR⟩
    have hmap_ins : insert (f p.1) (p.2.map f.toEquiv.toEmbedding) =
        (insert p.1 p.2).map f.toEquiv.toEmbedding := by
      ext y; simp [mem_insert]
    refine ⟨(isCutComp_map_iff f p.1 p.2).mpr hK, by simpa using hKc,
      by rw [hmap_ins]; exact (is2Conn_map_iff f _).mpr h2, ?_⟩
    have hroot : RootedIso (ind Y (insert (f p.1) (p.2.map f.toEquiv.toEmbedding)))
        ⟨f p.1, Finset.mem_insert_self _ _⟩
        (ind X (insert p.1 p.2)) ⟨p.1, Finset.mem_insert_self _ _⟩ := by
      refine ⟨(indIsoOfEq Y hmap_ins).trans (indIsoOfIso f (insert p.1 p.2)).symm, ?_⟩
      ext; change f.symm (f p.1) = p.1; exact f.symm_apply_apply p.1
    exact hroot.trans hR
  · intro p₁ _ p₂ _ h
    exact Prod.ext (f.injective (congr_arg Prod.fst h))
      (Finset.map_injective f.toEquiv.toEmbedding (congr_arg Prod.snd h))
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    rcases hq with ⟨hK', hK'c, h2', hR'⟩
    let c := f.symm q.1
    let K := q.2.map f.symm.toEquiv.toEmbedding
    have hKmap : K.map f.toEquiv.toEmbedding = q.2 := by
      ext y; simp only [K, mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; simpa using hb
      · intro hy; exact ⟨f.symm y, ⟨y, hy, rfl⟩, by simp⟩
    have hfc : f c = q.1 := f.apply_symm_apply q.1
    have hmap_ins : (insert c K).map f.toEquiv.toEmbedding = insert q.1 q.2 := by
      ext y; simp only [mem_map, mem_insert, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨a, rfl | haK, rfl⟩
        · exact Or.inl hfc
        · exact Or.inr (hKmap ▸ Finset.mem_map.mpr ⟨a, haK, rfl⟩)
      · rintro (rfl | hy)
        · exact ⟨c, Or.inl rfl, hfc⟩
        · rw [← hKmap, Finset.mem_map] at hy
          obtain ⟨a, haK, rfl⟩ := hy
          exact ⟨a, Or.inr haK, rfl⟩
    refine ⟨(c, K), ?_, Prod.ext hfc hKmap⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨(isCutComp_map_iff f c K).mp (hfc.symm ▸ hKmap.symm ▸ hK'),
      by simpa [K] using hK'c,
      (is2Conn_map_iff f (insert c K)).mp (hmap_ins.symm ▸ h2'), ?_⟩
    have hroot : RootedIso (ind X (insert c K)) ⟨c, Finset.mem_insert_self _ _⟩
        (ind Y (insert q.1 q.2)) ⟨q.1, Finset.mem_insert_self _ _⟩ := by
      refine ⟨(indIsoOfIso f (insert c K)).trans (indIsoOfEq Y hmap_ins), ?_⟩
      ext; exact hfc
    exact hroot.trans hR'

/-- In `G - u` (where `u ∈ K` of a minimum cut-component `(c, K)` of size `k`), no size-`k`
2-connected end-block `(y, L)` of `G - u` contains a neighbor of `u` in `G`. -/
private lemma cutComp_del_good_no_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdeg : ∀ v : V, 2 ≤ G.degree v)
    {k : ℕ} (hmin : ∀ c' K', IsCutComp G c' K' → k ≤ K'.card)
    {c : V} {K : Finset V} (hK : IsCutComp G c K) (hKcard : K.card = k)
    {u : V} (hu : u ∈ K)
    {y : ({u}ᶜ : Set V)} {L : Finset ({u}ᶜ : Set V)}
    (hL : IsCutComp (G.induce {u}ᶜ) y L) (hLcard : L.card = k)
    (hL2G : Is2Conn G (insert y.1 (L.map ⟨Subtype.val, Subtype.val_injective⟩))) :
    ∀ a ∈ L, ¬ G.Adj u a.1 := by
  have hk2 : 2 ≤ k := hKcard ▸ two_le_card_of_isCutComp hdeg hK
  have hKmin : ∀ c' K', IsCutComp G c' K' → K.card ≤ K'.card := fun c' K' h' =>
    hKcard.symm ▸ hmin c' K' h'
  obtain ⟨hB2, _, _⟩ := minCutComp_endBlock hconn hdeg hK hKmin
  let lift : Finset ({u}ᶜ : Set V) → Finset V :=
    fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
  intro a haL hua
  have haB : a.1 ∈ (insert c K).erase u := by
    refine Finset.mem_erase.mpr ⟨a.2, ?_⟩
    by_cases hac : a.1 = c
    · exact hac ▸ Finset.mem_insert_self c K
    · exact Finset.mem_insert_of_mem (hK.closed_adj hu hac hua)
  by_cases hyB : y.1 ∈ insert c K
  · by_cases hyc : y.1 = c
    · have haK : a.1 ∈ K := by
        rcases Finset.mem_insert.mp (Finset.mem_erase.mp haB).2 with h | h
        · exfalso; exact hL.notMem ((Subtype.ext (h.trans hyc.symm) : a = y) ▸ haL)
        · exact h
      have hLsub : lift L ⊆ K.erase u := by
        intro z hz
        rcases Finset.mem_map.mp hz with ⟨b, hbL, rfl⟩
        refine Finset.mem_erase.mpr ⟨b.2, ?_⟩
        obtain ⟨q⟩ := hL.connected ⟨a, haL⟩ ⟨b, hbL⟩
        have hstay : ∀ {s t : L} (r : (ind (G.induce {u}ᶜ) L).Walk s t), s.1.1 ∈ K → t.1.1 ∈ K := by
          intro s t r
          induction r with
          | nil => intro hs; exact hs
          | @cons s' t' d' hst r' ih =>
            intro hs
            have htc : t'.1.1 ≠ c := fun h => hL.notMem ((Subtype.ext (h.trans hyc.symm) : t'.1 = y) ▸ t'.2)
            exact ih (hK.closed_adj hs htc hst)
        exact hstay q haK
      have hle := Finset.card_le_card hLsub
      have h1 : (lift L).card = k := by rw [Finset.card_map]; exact hLcard
      have h2 := Finset.card_erase_lt_of_mem hu
      omega
    · have hyK : y.1 ∈ K := (Finset.mem_insert.mp hyB).resolve_left hyc
      have hcu : c ≠ u := fun h => hK.notMem (h ▸ hu)
      have hc_not_L : (⟨c, hcu⟩ : ({u}ᶜ : Set V)) ∉ L := by
        intro hcL
        obtain ⟨K', hK', hdisj⟩ := hK.exists_other
        have hK'sub : insert c K' ⊆ lift L := by
          intro z hz
          have hzu : z ≠ u := by
            rcases Finset.mem_insert.mp hz with rfl | hzK'
            · exact hcu
            · exact fun h => Finset.disjoint_left.mp hdisj hu (h ▸ hzK')
          refine Finset.mem_map.mpr ⟨⟨z, hzu⟩, ?_, rfl⟩
          obtain ⟨q⟩ := (hK'.connected_insert hconn) ⟨c, Finset.mem_insert_self c K'⟩ ⟨z, hz⟩
          have hstay : ∀ {s t : ↥(insert c K')} (r : (ind G (insert c K')).Walk s t),
              (∃ hs : s.1 ≠ u, (⟨s.1, hs⟩ : ({u}ᶜ : Set V)) ∈ L) →
              ∃ ht : t.1 ≠ u, (⟨t.1, ht⟩ : ({u}ᶜ : Set V)) ∈ L := by
            intro s t r
            induction r with
            | nil => intro h; exact h
            | @cons s' t' d' hst r' ih =>
              rintro ⟨_, hsL⟩
              have htu : t'.1 ≠ u := by
                rcases Finset.mem_insert.mp t'.2 with h | h
                · rw [h]; exact hcu
                · intro he; rw [he] at h; exact Finset.disjoint_left.mp hdisj hu h
              have hty : (⟨t'.1, htu⟩ : ({u}ᶜ : Set V)) ≠ y := by
                intro he
                have he' : t'.1 = y.1 := congr_arg Subtype.val he
                rcases Finset.mem_insert.mp t'.2 with h | h
                · exact hyc (he'.symm.trans h)
                · rw [he'] at h; exact Finset.disjoint_left.mp hdisj hyK h
              exact ih ⟨htu, hL.closed_adj hsL hty hst⟩
          obtain ⟨_, hmem⟩ := hstay q ⟨hcu, hcL⟩
          exact hmem
        have h1 := hmin c K' hK'
        have h2 := Finset.card_le_card hK'sub
        have h3 : (insert c K').card = K'.card + 1 := Finset.card_insert_of_notMem hK'.notMem
        have h4 : (lift L).card = k := by rw [Finset.card_map]; exact hLcard
        omega
      have haK : a.1 ∈ K := by
        rcases Finset.mem_insert.mp (Finset.mem_erase.mp haB).2 with h | h
        · exfalso; exact hc_not_L ((Subtype.ext h : a = ⟨c, hcu⟩) ▸ haL)
        · exact h
      have hLsub : lift L ⊆ K.erase u := by
        intro z hz
        rcases Finset.mem_map.mp hz with ⟨b, hbL, rfl⟩
        refine Finset.mem_erase.mpr ⟨b.2, ?_⟩
        obtain ⟨q⟩ := hL.connected ⟨a, haL⟩ ⟨b, hbL⟩
        have hstay : ∀ {s t : L} (r : (ind (G.induce {u}ᶜ) L).Walk s t), s.1.1 ∈ K → t.1.1 ∈ K := by
          intro s t r
          induction r with
          | nil => intro hs; exact hs
          | @cons s' t' d' hst r' ih =>
            intro hs
            have htc : t'.1.1 ≠ c := fun h => hc_not_L ((Subtype.ext h : t'.1 = ⟨c, hcu⟩) ▸ t'.2)
            exact ih (hK.closed_adj hs htc hst)
        exact hstay q haK
      have hle := Finset.card_le_card hLsub
      have h1 : (lift L).card = k := by rw [Finset.card_map]; exact hLcard
      have h2 := Finset.card_erase_lt_of_mem hu
      omega
  · have hBsub : (insert c K).erase u ⊆ lift L := by
      intro z hz
      rcases Finset.mem_erase.mp hz with ⟨hzu, _⟩
      refine Finset.mem_map.mpr ⟨⟨z, hzu⟩, ?_, rfl⟩
      obtain ⟨q⟩ := hB2.2.2 u (Finset.mem_insert_of_mem hu) ⟨a.1, haB⟩ ⟨z, hz⟩
      have hstay : ∀ {s t : ↥((insert c K).erase u)} (r : (ind G ((insert c K).erase u)).Walk s t),
          (∃ hs : s.1 ≠ u, (⟨s.1, hs⟩ : ({u}ᶜ : Set V)) ∈ L) →
          ∃ ht : t.1 ≠ u, (⟨t.1, ht⟩ : ({u}ᶜ : Set V)) ∈ L := by
        intro s t r
        induction r with
        | nil => intro h; exact h
        | @cons s' t' d' hst r' ih =>
          rintro ⟨_, hsL⟩
          have htu : t'.1 ≠ u := (Finset.mem_erase.mp t'.2).1
          have hty : (⟨t'.1, htu⟩ : ({u}ᶜ : Set V)) ≠ y := fun he =>
            hyB ((congr_arg Subtype.val he : t'.1 = y.1) ▸ (Finset.mem_erase.mp t'.2).2)
          exact ih ⟨htu, hL.closed_adj hsL hty hst⟩
      obtain ⟨_, hmem⟩ := hstay q ⟨a.2, haL⟩
      exact hmem
    have hBeq : (insert c K).erase u = lift L := by
      refine Finset.eq_of_subset_of_card_le hBsub ?_
      have h1 : (lift L).card = k := by rw [Finset.card_map]; exact hLcard
      have h2 : ((insert c K).erase u).card = k := by
        rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hu),
          Finset.card_insert_of_notMem hK.notMem, hKcard]; omega
      omega
    have h2G : Is2Conn G (insert y.1 ((insert c K).erase u)) := by
      rw [hBeq]; exact hL2G
    have hc_in : c ∈ insert y.1 ((insert c K).erase u) :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun h => hK.notMem (h ▸ hu), Finset.mem_insert_self c K⟩)
    obtain ⟨w0, hw0⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hu, hKcard]; omega : 0 < (K.erase u).card)
    rcases Finset.mem_erase.mp hw0 with ⟨hw0u, hw0K⟩
    have hw0_in : w0 ∈ (insert y.1 ((insert c K).erase u)).erase c :=
      Finset.mem_erase.mpr ⟨fun h => hK.notMem (h ▸ hw0K),
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hw0u, Finset.mem_insert_of_mem hw0K⟩)⟩
    have hy_in : y.1 ∈ (insert y.1 ((insert c K).erase u)).erase c :=
      Finset.mem_erase.mpr ⟨fun h => hyB (h ▸ Finset.mem_insert_self c K),
        Finset.mem_insert_self _ _⟩
    obtain ⟨q⟩ := h2G.2.2 c hc_in ⟨w0, hw0_in⟩ ⟨y.1, hy_in⟩
    have hstay : ∀ {s t : ↥((insert y.1 ((insert c K).erase u)).erase c)}
        (r : (ind G ((insert y.1 ((insert c K).erase u)).erase c)).Walk s t),
        s.1 ∈ K → t.1 ∈ K := by
      intro s t r
      induction r with
      | nil => intro hs; exact hs
      | @cons s' t' d' hst r' ih =>
        intro hs
        exact ih (hK.closed_adj hs (Finset.mem_erase.mp t'.2).1 hst)
    exact hyB (Finset.mem_insert_of_mem (hstay q hw0K))

/-- Deleting a vertex `u ∈ K` of a minimum cut-component `(c, K)` removes ONLY `(c, K)`
from `cntEndBlock G k R`! -/
private lemma cntEndBlock_del_good {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdeg : ∀ v : V, 2 ≤ G.degree v)
    {k : ℕ} (hmin : ∀ c' K', IsCutComp G c' K' → k ≤ K'.card)
    {c : V} {K : Finset V} (hK : IsCutComp G c K) (hKcard : K.card = k)
    {u : V} (hu : u ∈ K) (R : SimpleGraph (Fin (k + 1))) :
    cntEndBlock (G.induce {u}ᶜ) k R +
      (if RootedIso (ind G (insert c K)) ⟨c, Finset.mem_insert_self c K⟩ R 0 then 1 else 0) =
      cntEndBlock G k R := by
  have hk2 : 2 ≤ k := hKcard ▸ two_le_card_of_isCutComp hdeg hK
  have hKmin : ∀ c' K', IsCutComp G c' K' → K.card ≤ K'.card := fun c' K' h' =>
    hKcard.symm ▸ hmin c' K' h'
  obtain ⟨hB2, _, hGu_conn⟩ := minCutComp_endBlock hconn hdeg hK hKmin
  let lift : Finset ({u}ᶜ : Set V) → Finset V :=
    fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
  let liftIso : ∀ (S : Finset ({u}ᶜ : Set V)), ind (G.induce {u}ᶜ) S ≃g ind G (lift S) := fun S =>
    { toEquiv :=
        { toFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y => let h := Finset.mem_map.mp y.2; ⟨h.choose, h.choose_spec.1⟩
          left_inv := fun x => by
            ext; exact (Finset.mem_map.mp (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩ :
              x.1.1 ∈ lift S)).choose_spec.2
          right_inv := fun y => by
            ext; exact (Finset.mem_map.mp y.2).choose_spec.2 }
      map_rel_iff' := Iff.rfl }
  have hlift_ins : ∀ (y : ({u}ᶜ : Set V)) (L : Finset ({u}ᶜ : Set V)),
      lift (insert y L) = insert y.1 (lift L) := by
    intro y L; ext z; simp [lift]
  have hlift_is2 : ∀ (S : Finset ({u}ᶜ : Set V)), Is2Conn (G.induce {u}ᶜ) S ↔ Is2Conn G (lift S) := by
    intro S
    have hcard_eq : (lift S).card = S.card := Finset.card_map _
    have herase : ∀ w : ({u}ᶜ : Set V), (lift S).erase w.1 = lift (S.erase w) := by
      intro w; ext z; simp only [lift, mem_erase, mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hne, a, ha, rfl⟩; exact ⟨a, ⟨fun h => hne (congr_arg Subtype.val h), ha⟩, rfl⟩
      · rintro ⟨a, ⟨hne, ha⟩, rfl⟩; exact ⟨fun h => hne (Subtype.ext h), a, ha, rfl⟩
    constructor
    · rintro ⟨hc, hcn, hdl⟩
      refine ⟨by rw [hcard_eq]; exact hc, hcn.map (liftIso S).toHom (liftIso S).surjective, fun v hv => ?_⟩
      rcases Finset.mem_map.mp hv with ⟨w, hw, rfl⟩
      change (ind G ((lift S).erase w.1)).Connected; rw [herase w]
      have hdw : (ind (G.induce {u}ᶜ) (S.erase w)).Connected := by convert hdl w hw
      exact hdw.map (liftIso (S.erase w)).toHom (liftIso (S.erase w)).surjective
    · rintro ⟨hc, hcn, hdl⟩
      refine ⟨by rw [← hcard_eq]; exact hc, hcn.map (liftIso S).symm.toHom (liftIso S).symm.surjective, fun w hw => ?_⟩
      have hc' := hdl w.1 (Finset.mem_map.mpr ⟨w, hw, rfl⟩)
      rw [herase w] at hc'
      have := hc'.map (liftIso (S.erase w)).symm.toHom (liftIso (S.erase w)).symm.surjective
      convert this
  -- Compare `cntEndBlock (G - u) k R` with `((filter for G).erase (c, K)).card`!
  let SG := Finset.univ.filter fun p : V × Finset V =>
    IsCutComp G p.1 p.2 ∧ p.2.card = k ∧ Is2Conn G (insert p.1 p.2) ∧
    RootedIso (ind G (insert p.1 p.2)) ⟨p.1, Finset.mem_insert_self p.1 p.2⟩ R 0
  have hbij : cntEndBlock (G.induce {u}ᶜ) k R = (SG.erase (c, K)).card := by
    unfold cntEndBlock
    refine Finset.card_bij (fun p _ => (p.1.1, lift p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      rcases hp with ⟨hL, hLcard, hL2, hLR⟩
      -- Key claim: `L` has NO neighbor of `u` in `G`!
      have hno_u : ∀ a ∈ p.2, ¬ G.Adj u a.1 :=
        cutComp_del_good_no_adj hconn hdeg hmin hK hKcard hu hL hLcard
          (by rw [← hlift_ins]; exact (hlift_is2 _).mp hL2)
      -- Since `L` has no edge to `u`, `lift L` is a cut-component of `G - p.1.1` avoiding `u`!
      obtain ⟨w0, hw0L⟩ := hL.nonempty
      have hw0y : w0.1 ≠ p.1.1 := fun h => hL.notMem (Subtype.ext h ▸ hw0L)
      have hlift_eq : lift p.2 = cutCompOf G p.1.1 ⟨w0.1, hw0y⟩ := by
        ext z
        simp only [lift, mem_map, Function.Embedding.coeFn_mk, mem_cutCompOf]
        constructor
        · rintro ⟨a, haL, rfl⟩
          have hay : a.1 ≠ p.1.1 := fun h => hL.notMem (Subtype.ext h ▸ haL)
          refine ⟨hay, ?_⟩
          obtain ⟨q⟩ := hL.connected ⟨w0, hw0L⟩ ⟨a, haL⟩
          let inc : ind (G.induce {u}ᶜ) p.2 →g G.induce {p.1.1}ᶜ :=
            ⟨fun t => ⟨t.1.1, fun h => hL.notMem (Subtype.ext h ▸ t.2)⟩, fun h => h⟩
          exact ⟨q.map inc⟩
        · rintro ⟨hzy, ⟨q⟩⟩
          have hstay : ∀ {s t : ({p.1.1}ᶜ : Set V)} (r : (G.induce {p.1.1}ᶜ).Walk s t),
              (∃ hs : s.1 ≠ u, (⟨s.1, hs⟩ : ({u}ᶜ : Set V)) ∈ p.2) →
              ∃ ht : t.1 ≠ u, (⟨t.1, ht⟩ : ({u}ᶜ : Set V)) ∈ p.2 := by
            intro s t r
            induction r with
            | nil => intro h; exact h
            | @cons a b d hab r' ih =>
              rintro ⟨hau, haL⟩
              have hbu : b.1 ≠ u := by
                intro h; have hab' : G.Adj b.1 a.1 := hab.symm; rw [h] at hab'
                exact hno_u ⟨a.1, hau⟩ haL hab'
              have hby : (⟨b.1, hbu⟩ : ({u}ᶜ : Set V)) ≠ p.1 := fun h => b.2 (congr_arg Subtype.val h)
              exact ih ⟨hbu, hL.closed_adj haL hby hab⟩
          obtain ⟨hzu, hzL⟩ := hstay q ⟨w0.2, hw0L⟩
          exact ⟨⟨z, hzu⟩, hzL, rfl⟩
      have hGy_nc : ¬ (G.induce {p.1.1}ᶜ).Connected := by
        intro hGy
        obtain ⟨L', hL', hdisj⟩ := hL.exists_other
        obtain ⟨z, hzL'⟩ := hL'.nonempty
        have hzy : z.1 ≠ p.1.1 := fun h => hL'.notMem (Subtype.ext h ▸ hzL')
        have hz_in : z.1 ∈ lift p.2 := by
          rw [hlift_eq]; exact mem_cutCompOf.mpr ⟨hzy, hGy ⟨w0.1, hw0y⟩ ⟨z.1, hzy⟩⟩
        rcases Finset.mem_map.mp hz_in with ⟨a, haL, haz⟩
        exact Finset.disjoint_left.mp hdisj ((Subtype.ext haz : a = z) ▸ haL) hzL'
      have hne_cK : (p.1.1, lift p.2) ≠ (c, K) := by
        intro heq
        have hKe : lift p.2 = K := congr_arg Prod.snd heq
        have huL : u ∈ lift p.2 := hKe ▸ hu
        rcases Finset.mem_map.mp huL with ⟨a, _, hau⟩
        exact a.2 hau
      refine Finset.mem_erase.mpr ⟨hne_cK, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨hGy_nc, ⟨w0.1, hw0y⟩, hlift_eq⟩,
        by rw [Finset.card_map]; exact hLcard,
        by rw [← hlift_ins]; exact (hlift_is2 _).mp hL2, ?_⟩⟩
      have hroot : RootedIso (ind G (insert p.1.1 (lift p.2))) ⟨p.1.1, Finset.mem_insert_self _ _⟩
          (ind (G.induce {u}ᶜ) (insert p.1 p.2)) ⟨p.1, Finset.mem_insert_self _ _⟩ := by
        refine RootedIso.symm ⟨(liftIso (insert p.1 p.2)).trans
          (indIsoOfEq G (hlift_ins p.1 p.2)), ?_⟩
        ext; rfl
      exact hroot.trans hLR
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Subtype.ext (congr_arg Prod.fst h))
        (Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ (congr_arg Prod.snd h))
    · intro q hq
      rcases Finset.mem_erase.mp hq with ⟨hqne, hqSG⟩
      rcases (Finset.mem_filter.mp hqSG).2 with ⟨hKq, hKqcard, hKq2, hKqR⟩
      have hKqmin : ∀ c' K', IsCutComp G c' K' → q.2.card ≤ K'.card := fun c' K' h' =>
        hKqcard.symm ▸ hmin c' K' h'
      have hdisj : Disjoint K q.2 := minCutComp_disjoint hconn hdeg hK hKq hKmin hKqmin hqne.symm
      have hu_not_q2 : u ∉ q.2 := Finset.disjoint_left.mp hdisj hu
      have hq1_ne_u : q.1 ∈ ({u}ᶜ : Set V) := fun h => hKq.1 (h ▸ hGu_conn u hu)
      obtain ⟨L, hLmem⟩ : ∃ L : Finset ({u}ᶜ : Set V), ∀ x : ({u}ᶜ : Set V), x ∈ L ↔ x.1 ∈ q.2 :=
        ⟨Finset.univ.filter fun x => x.1 ∈ q.2, fun x => by simp⟩
      have hliftL : lift L = q.2 := by
        ext z; simp only [lift, mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact (hLmem a).mp ha
        · intro hz; exact ⟨⟨z, fun h => hu_not_q2 (h ▸ hz)⟩, (hLmem _).mpr hz, rfl⟩
      have hLcard : L.card = k := by
        have h1 : (lift L).card = L.card := Finset.card_map _
        rw [hliftL] at h1; omega
      obtain ⟨w0, hw0q⟩ := hKq.nonempty
      have hw0u : w0 ∈ ({u}ᶜ : Set V) := fun h => hu_not_q2 (h ▸ hw0q)
      have hw0q1 : (⟨w0, hw0u⟩ : ({u}ᶜ : Set V)) ≠ ⟨q.1, hq1_ne_u⟩ := by
        intro h; have h' : w0 = q.1 := congr_arg Subtype.val h; exact hKq.notMem (h' ▸ hw0q)
      have hL_eq_comp : L = cutCompOf (G.induce {u}ᶜ) ⟨q.1, hq1_ne_u⟩ ⟨⟨w0, hw0u⟩, hw0q1⟩ := by
        ext z
        rw [hLmem z, mem_cutCompOf]
        constructor
        · intro hzq
          have hzq1 : z ≠ ⟨q.1, hq1_ne_u⟩ := fun h =>
            hKq.notMem ((show z.1 = q.1 from congr_arg Subtype.val h) ▸ hzq)
          refine ⟨hzq1, ?_⟩
          obtain ⟨p⟩ := hKq.connected ⟨w0, hw0q⟩ ⟨z.1, hzq⟩
          let inc : ind G q.2 →g (G.induce {u}ᶜ).induce {⟨q.1, hq1_ne_u⟩}ᶜ :=
            ⟨fun t => ⟨⟨t.1, fun h => hu_not_q2 (h ▸ t.2)⟩,
              fun h => hKq.notMem ((show t.1 = q.1 from congr_arg Subtype.val h) ▸ t.2)⟩, fun h => h⟩
          exact ⟨p.map inc⟩
        · rintro ⟨_, ⟨p⟩⟩
          have hstay : ∀ {s t : ({⟨q.1, hq1_ne_u⟩}ᶜ : Set ({u}ᶜ : Set V))}
              (r : ((G.induce {u}ᶜ).induce {⟨q.1, hq1_ne_u⟩}ᶜ).Walk s t),
              s.1.1 ∈ q.2 → t.1.1 ∈ q.2 := by
            intro s t r
            induction r with
            | nil => intro hs; exact hs
            | @cons s' t' d' hst r' ih =>
              intro hs
              have htq1 : t'.1.1 ≠ q.1 := fun h => t'.2 (Subtype.ext h)
              exact ih (hKq.closed_adj hs htq1 hst)
          exact hstay p hw0q
      have hGuq1_nc : ¬ ((G.induce {u}ᶜ).induce {⟨q.1, hq1_ne_u⟩}ᶜ).Connected := by
        intro hconn'
        obtain ⟨K', hK', hdisj'⟩ := hKq.exists_other
        have hK'card : 2 ≤ K'.card := two_le_card_of_isCutComp hdeg hK'
        obtain ⟨z, hzK'⟩ := Finset.card_pos.mp
          (by have := Finset.pred_card_le_card_erase (s := K') (a := u); omega : 0 < (K'.erase u).card)
        rcases Finset.mem_erase.mp hzK' with ⟨hzu, hzK'm⟩
        have hzq1 : (⟨z, hzu⟩ : ({u}ᶜ : Set V)) ≠ ⟨q.1, hq1_ne_u⟩ := by
          intro h; exact hK'.notMem ((show z = q.1 from congr_arg Subtype.val h) ▸ hzK'm)
        have hzL : (⟨z, hzu⟩ : ({u}ᶜ : Set V)) ∈ L := by
          rw [hL_eq_comp]
          exact mem_cutCompOf.mpr ⟨hzq1, hconn' ⟨⟨w0, hw0u⟩, hw0q1⟩ ⟨⟨z, hzu⟩, hzq1⟩⟩
        exact Finset.disjoint_left.mp hdisj' ((hLmem _).mp hzL) hzK'm
      have hlift_ins_L : lift (insert ⟨q.1, hq1_ne_u⟩ L) = insert q.1 q.2 := by
        rw [hlift_ins, hliftL]
      refine ⟨(⟨q.1, hq1_ne_u⟩, L), ?_, Prod.ext rfl hliftL⟩
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨⟨hGuq1_nc, ⟨⟨w0, hw0u⟩, hw0q1⟩, hL_eq_comp⟩, hLcard,
        (hlift_is2 _).mpr (by rw [hlift_ins_L]; exact hKq2), ?_⟩
      have hroot : RootedIso (ind (G.induce {u}ᶜ) (insert ⟨q.1, hq1_ne_u⟩ L))
          ⟨⟨q.1, hq1_ne_u⟩, Finset.mem_insert_self _ _⟩
          (ind G (insert q.1 q.2)) ⟨q.1, Finset.mem_insert_self _ _⟩ := by
        refine ⟨(liftIso (insert ⟨q.1, hq1_ne_u⟩ L)).trans (indIsoOfEq G hlift_ins_L), ?_⟩
        ext; rfl
      exact hroot.trans hKqR
  rw [hbij]
  split_ifs with hR
  · have hmem : (c, K) ∈ SG := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hK, hKcard, hB2, hR⟩
    exact Finset.card_erase_add_one hmem
  · have hnotmem : (c, K) ∉ SG := by
      simp only [SG, mem_filter, mem_univ, true_and, not_and]
      intro _ _ _; exact hR
    rw [Finset.erase_eq_of_notMem hnotmem, add_zero]; rfl

/-- Extra size-`(k+1)` 2-connected rooted end-blocks inside `Q - w` (not containing root `r` inside
their body, and allowing `y = r` even when `Q - w - r` is connected). -/
noncomputable def cntExtra {α : Type*} [Fintype α] [DecidableEq α] (Q : SimpleGraph α) (r : α) (w : α)
    (k : ℕ) (R : SimpleGraph (Fin (k + 1))) : ℕ :=
  (Finset.univ.filter fun p : ({w}ᶜ : Set α) × Finset ({w}ᶜ : Set α) =>
    (p.1.1 ≠ r → ¬ ((Q.induce {w}ᶜ).induce {p.1}ᶜ).Connected) ∧
    (∃ u : ({p.1}ᶜ : Set ({w}ᶜ : Set α)), p.2 = cutCompOf (Q.induce {w}ᶜ) p.1 u) ∧
    p.2.card = k ∧
    (∀ z ∈ p.2, z.1 ≠ r) ∧
    Is2Conn (Q.induce {w}ᶜ) (insert p.1 p.2) ∧
    RootedIso (ind (Q.induce {w}ᶜ) (insert p.1 p.2)) ⟨p.1, Finset.mem_insert_self _ _⟩ R 0).card

private lemma cntExtra_eq_of_rootedIso {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {Q₁ : SimpleGraph α} {r₁ : α} {Q₂ : SimpleGraph β} {r₂ : β}
    (f : Q₁ ≃g Q₂) (hf : f r₁ = r₂) (w : α) (k : ℕ) (R : SimpleGraph (Fin (k + 1))) :
    cntExtra Q₁ r₁ w k R = cntExtra Q₂ r₂ (f w) k R := by
  let delF : Q₁.induce {w}ᶜ ≃g Q₂.induce {f w}ᶜ :=
    { toEquiv := Equiv.subtypeEquiv f.toEquiv fun x => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact not_congr f.injective.eq_iff.symm
      map_rel_iff' := fun {a b} => f.map_rel_iff }
  have hdel_map_comp : ∀ (y : ({w}ᶜ : Set α)) (u : ({y}ᶜ : Set ({w}ᶜ : Set α))),
      (cutCompOf (Q₁.induce {w}ᶜ) y u).map delF.toEquiv.toEmbedding =
      cutCompOf (Q₂.induce {f w}ᶜ) (delF y) ⟨delF u.1, fun h => u.2 (delF.injective h)⟩ := by
    intro y u
    let ddF : (Q₁.induce {w}ᶜ).induce {y}ᶜ ≃g (Q₂.induce {f w}ᶜ).induce {delF y}ᶜ :=
      { toEquiv := Equiv.subtypeEquiv delF.toEquiv fun z => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          exact not_congr delF.injective.eq_iff.symm
        map_rel_iff' := fun {a b} => delF.map_rel_iff }
    ext z
    simp only [mem_map, Equiv.toEmbedding_apply, mem_cutCompOf]
    constructor
    · rintro ⟨a, ⟨hay, ⟨p⟩⟩, rfl⟩
      refine ⟨fun h => hay (delF.injective h), ?_⟩
      exact ⟨p.map ddF.toHom⟩
    · rintro ⟨hzy, ⟨p⟩⟩
      have hay : delF.symm z ≠ y := fun h => hzy (by rw [← h, delF.apply_symm_apply])
      refine ⟨delF.symm z, ⟨hay, ?_⟩, delF.apply_symm_apply z⟩
      have h1 : ddF.symm ⟨delF u.1, fun h => u.2 (delF.injective h)⟩ = u := by
        ext; exact congr_arg Subtype.val (delF.symm_apply_apply u.1)
      have h2 : ddF.symm ⟨z, hzy⟩ = ⟨delF.symm z, hay⟩ := rfl
      have hr : ((Q₁.induce {w}ᶜ).induce {y}ᶜ).Reachable (ddF.symm _) (ddF.symm ⟨z, hzy⟩) :=
        ⟨p.map ddF.symm.toHom⟩
      rw [h1, h2] at hr; exact hr
  unfold cntExtra
  refine Finset.card_bij (fun p _ => (delF p.1, p.2.map delF.toEquiv.toEmbedding)) ?_ ?_ ?_
  · intro p hp
    rcases p with ⟨y, L⟩
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    rcases hp with ⟨hnc, ⟨u, rfl⟩, hcard, hnr, h2, hR⟩
    have hmap_ins : insert (delF y) ((cutCompOf (Q₁.induce {w}ᶜ) y u).map delF.toEquiv.toEmbedding) =
        (insert y (cutCompOf (Q₁.induce {w}ᶜ) y u)).map delF.toEquiv.toEmbedding := by
      ext z; simp [mem_insert]
    refine ⟨?_, ⟨⟨delF u.1, fun h => u.2 (delF.injective h)⟩, hdel_map_comp y u⟩,
      by simpa using hcard, ?_,
      by rw [hmap_ins]; exact (is2Conn_map_iff delF _).mpr h2, ?_⟩
    · intro hne hconn2
      have hne1 : y.1 ≠ r₁ := fun h => hne (by change f y.1 = r₂; rw [h, hf])
      let ddF : (Q₁.induce {w}ᶜ).induce {y}ᶜ ≃g (Q₂.induce {f w}ᶜ).induce {delF y}ᶜ :=
        { toEquiv := Equiv.subtypeEquiv delF.toEquiv fun z => by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            exact not_congr delF.injective.eq_iff.symm
          map_rel_iff' := fun {a b} => delF.map_rel_iff }
      exact hnc hne1 (hconn2.map ddF.symm.toHom ddF.symm.surjective)
    · intro z hz
      rcases Finset.mem_map.mp hz with ⟨a, ha, rfl⟩
      intro heq
      exact hnr a ha (f.injective (heq.trans hf.symm))
    · have hroot : RootedIso (ind (Q₂.induce {f w}ᶜ) (insert (delF y)
            ((cutCompOf (Q₁.induce {w}ᶜ) y u).map delF.toEquiv.toEmbedding)))
          ⟨delF y, Finset.mem_insert_self _ _⟩
          (ind (Q₁.induce {w}ᶜ) (insert y (cutCompOf (Q₁.induce {w}ᶜ) y u)))
          ⟨y, Finset.mem_insert_self _ _⟩ := by
        refine ⟨(indIsoOfEq _ hmap_ins).trans (indIsoOfIso delF _).symm, ?_⟩
        ext; change (delF.symm (delF y)).1 = y.1; rw [delF.symm_apply_apply]
      exact hroot.trans hR
  · intro p₁ _ p₂ _ h
    exact Prod.ext (delF.injective (congr_arg Prod.fst h))
      (Finset.map_injective delF.toEquiv.toEmbedding (congr_arg Prod.snd h))
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    rcases hq with ⟨hnc, ⟨u', hq2⟩, hcard, hnr, h2, hR⟩
    let y := delF.symm q.1
    let L := q.2.map delF.symm.toEquiv.toEmbedding
    have hLmap : L.map delF.toEquiv.toEmbedding = q.2 := by
      ext z; simp only [L, mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; simpa using hb
      · intro hz; exact ⟨delF.symm z, ⟨z, hz, rfl⟩, by simp⟩
    have hfy : delF y = q.1 := delF.apply_symm_apply q.1
    have hmap_ins : (insert y L).map delF.toEquiv.toEmbedding = insert q.1 q.2 := by
      ext z; simp only [mem_map, mem_insert, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨a, rfl | haL, rfl⟩
        · exact Or.inl hfy
        · exact Or.inr (hLmap ▸ Finset.mem_map.mpr ⟨a, haL, rfl⟩)
      · rintro (rfl | hz)
        · exact ⟨y, Or.inl rfl, hfy⟩
        · rw [← hLmap, Finset.mem_map] at hz
          obtain ⟨a, haL, rfl⟩ := hz
          exact ⟨a, Or.inr haL, rfl⟩
    refine ⟨(y, L), ?_, Prod.ext hfy hLmap⟩
    simp only [mem_filter, mem_univ, true_and]
    have hu1_ne : delF.symm u'.1 ≠ y := fun h =>
      u'.2 ((delF.apply_symm_apply u'.1).symm.trans ((congr_arg delF h).trans hfy))
    have hL_comp : L = cutCompOf (Q₁.induce {w}ᶜ) y ⟨delF.symm u'.1, hu1_ne⟩ := by
      apply Finset.map_injective delF.toEquiv.toEmbedding
      rw [hLmap, hdel_map_comp y ⟨delF.symm u'.1, hu1_ne⟩, hq2]
      congr 1
      · exact hfy.symm
      · refine (Subtype.heq_iff_coe_eq (fun _ => by rw [hfy])).mpr ?_
        exact (delF.apply_symm_apply u'.1).symm
    refine ⟨?_, ⟨⟨delF.symm u'.1, hu1_ne⟩, hL_comp⟩, by simpa [L] using hcard, ?_,
      (is2Conn_map_iff delF _).mp (hmap_ins.symm ▸ h2), ?_⟩
    · intro hne1 hconn1
      have hne2 : q.1.1 ≠ r₂ := fun h => hne1 (by
        have : f y.1 = q.1.1 := congr_arg Subtype.val hfy
        exact f.injective (this.trans (h.trans hf.symm)))
      let ddF : (Q₁.induce {w}ᶜ).induce {y}ᶜ ≃g (Q₂.induce {f w}ᶜ).induce {q.1}ᶜ :=
        { toEquiv := Equiv.subtypeEquiv delF.toEquiv fun z => by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            rw [← hfy]; exact not_congr delF.injective.eq_iff.symm
          map_rel_iff' := fun {a b} => delF.map_rel_iff }
      exact hnc hne2 (hconn1.map ddF.toHom ddF.surjective)
    · intro z hz heq
      have hfz : delF z ∈ q.2 := hLmap ▸ Finset.mem_map.mpr ⟨z, hz, rfl⟩
      exact hnr (delF z) hfz (by change f z.1 = r₂; rw [heq, hf])
    · have hroot : RootedIso (ind (Q₁.induce {w}ᶜ) (insert y L)) ⟨y, Finset.mem_insert_self _ _⟩
          (ind (Q₂.induce {f w}ᶜ) (insert q.1 q.2)) ⟨q.1, Finset.mem_insert_self _ _⟩ := by
        refine ⟨(indIsoOfIso delF _).trans (indIsoOfEq _ hmap_ins), ?_⟩
        ext; exact congr_arg Subtype.val hfy
      exact hroot.trans hR

/-- When `t = 1` (unique minimum cut-component `(c₁, K₁)` of size `k`), for every non-GOOD
connected card `G - w`:
1. `w ∈ Q \ {c₁}` and `(Q - w).Connected` (where `Q = univ \ K₁`).
2. `cntEndBlock (G - w) k R = (if RootedIso B₁ R then 1 else 0) + cntExtra Q c₁ w k R`. -/
private lemma cntEndBlock_del_nonGoodConn_unique {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdeg : ∀ v : V, 2 ≤ G.degree v)
    {k : ℕ} (hmin : ∀ c' K', IsCutComp G c' K' → k ≤ K'.card)
    {c₁ : V} {K₁ : Finset V} (hK₁ : IsCutComp G c₁ K₁) (hK₁card : K₁.card = k)
    (huniq_eb : ∀ c' K', IsCutComp G c' K' → K'.card = k → c' = c₁ ∧ K' = K₁) :
    let Q : Finset V := Finset.univ \ K₁
    let hc₁Q : c₁ ∈ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hK₁.notMem⟩
    (ind G Q).Connected ∧
    2 ≤ Q.card ∧
    (∀ w : V, ((G.induce {w}ᶜ).Connected ∧ w ∉ K₁) ↔
      ∃ hwQ : w ∈ Q, w ≠ c₁ ∧ ((ind G Q).induce {⟨w, hwQ⟩}ᶜ).Connected) ∧
    ∀ (w : V) (hwQ : w ∈ Q) (_hwc₁ : w ≠ c₁)
      (_hQw_conn : ((ind G Q).induce {⟨w, hwQ⟩}ᶜ).Connected)
      (R : SimpleGraph (Fin (k + 1))),
      cntEndBlock (G.induce {w}ᶜ) k R =
        (if RootedIso (ind G (insert c₁ K₁)) ⟨c₁, Finset.mem_insert_self c₁ K₁⟩ R 0 then 1 else 0) +
        cntExtra (ind G Q) ⟨c₁, hc₁Q⟩ ⟨w, hwQ⟩ k R := by
  intro Q hc₁Q
  have hk2 : 2 ≤ k := hK₁card ▸ two_le_card_of_isCutComp hdeg hK₁
  have hK₁min : ∀ c' K', IsCutComp G c' K' → K₁.card ≤ K'.card := fun c' K' h' =>
    hK₁card.symm ▸ hmin c' K' h'
  obtain ⟨hB₁2, _, hK₁_nc⟩ := minCutComp_endBlock hconn hdeg hK₁ hK₁min
  -- First: `|Q.erase c₁| ≥ k + 1` (since `K₁` has another component `K'` of `G - c₁` inside `Q.erase c₁`,
  -- and if `K'.card = k` that would contradict `huniq_eb`!).
  have hQ_large : k + 1 ≤ (Q.erase c₁).card := by
    obtain ⟨K', hK', hdisj⟩ := hK₁.exists_other
    have hK'sub : K' ⊆ Q.erase c₁ := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨fun h => hK'.notMem (h ▸ hx),
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hx1 => Finset.disjoint_left.mp hdisj hx1 hx⟩⟩
    have hge := hmin c₁ K' hK'
    have hne : K'.card ≠ k := by
      intro heq
      have hK'eq := (huniq_eb c₁ K' hK' heq).2
      obtain ⟨x, hx⟩ := hK₁.nonempty
      exact Finset.disjoint_left.mp hdisj hx (hK'eq.symm ▸ hx)
    have hle := Finset.card_le_card hK'sub
    omega
  have hQ_card2 : 2 ≤ Q.card := by
    have := Finset.card_erase_lt_of_mem hc₁Q
    omega
  -- `ind G Q` is connected (every `x ∈ Q` walks to `c₁` in `G`; first hit of `insert c₁ K₁` must be `c₁`!).
  have hQ_conn : (ind G Q).Connected := by
    have : Nonempty Q := ⟨⟨c₁, hc₁Q⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    have hto : ∀ x : Q, (ind G Q).Reachable x ⟨c₁, hc₁Q⟩ := by
      intro x
      obtain ⟨p⟩ := hconn x.1 c₁
      have hwalk : ∀ {s t : V} (q : G.Walk s t) (hs : s ∈ Q), t ∈ insert c₁ K₁ →
          (ind G Q).Reachable ⟨s, hs⟩ ⟨c₁, hc₁Q⟩ := by
        intro s t q
        induction q with
        | @nil u =>
          intro hs ht
          have hsc : u = c₁ := (Finset.mem_insert.mp ht).resolve_right (Finset.mem_sdiff.mp hs).2
          have : (⟨u, hs⟩ : Q) = ⟨c₁, hc₁Q⟩ := Subtype.ext hsc
          rw [this]
        | @cons a' b' d' hab q' ih =>
          intro ha hd
          by_cases hac : a' = c₁
          · have : (⟨a', ha⟩ : Q) = ⟨c₁, hc₁Q⟩ := Subtype.ext hac; rw [this]
          · by_cases hb : b' ∈ insert c₁ K₁
            · have hbc : b' = c₁ := by
                by_contra hnbc
                have hbK : b' ∈ K₁ := (Finset.mem_insert.mp hb).resolve_left hnbc
                exact hK₁.no_edge_out hbK
                  (by simp [mem_insert, hac, (Finset.mem_sdiff.mp ha).2]) hab.symm
              have hadj : (ind G Q).Adj ⟨a', ha⟩ ⟨c₁, hc₁Q⟩ := by
                change G.Adj a' c₁; rw [← hbc]; exact hab
              exact hadj.reachable
            · have hbQ : b' ∈ Q := Finset.mem_sdiff.mpr
                ⟨Finset.mem_univ _, fun h => hb (Finset.mem_insert_of_mem h)⟩
              have hadj : (ind G Q).Adj ⟨a', ha⟩ ⟨b', hbQ⟩ := hab
              exact hadj.reachable.trans (ih hbQ hd)
      exact hwalk p x.2 (Finset.mem_insert_self c₁ K₁)
    exact (hto a).trans (hto b).symm
  -- Equivalence of `(G - w).Connected ∧ w ∉ K₁` and `w ∈ Q \ {c₁} ∧ (Q - w).Connected`:
  have hconn_iff : ∀ w : V, ((G.induce {w}ᶜ).Connected ∧ w ∉ K₁) ↔
      ∃ hwQ : w ∈ Q, w ≠ c₁ ∧ ((ind G Q).induce {⟨w, hwQ⟩}ᶜ).Connected := by
    intro w
    constructor
    · rintro ⟨hGw, hwNotK⟩
      have hwQ : w ∈ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwNotK⟩
      have hwc₁ : w ≠ c₁ := fun h => hK₁.1 (h ▸ hGw)
      refine ⟨hwQ, hwc₁, ?_⟩
      have : Nonempty ({⟨w, hwQ⟩}ᶜ : Set Q) := ⟨⟨⟨c₁, hc₁Q⟩, fun h => hwc₁ (congr_arg Subtype.val h).symm⟩⟩
      refine SimpleGraph.Connected.mk fun a b => ?_
      have hto : ∀ x : ({⟨w, hwQ⟩}ᶜ : Set Q),
          ((ind G Q).induce {⟨w, hwQ⟩}ᶜ).Reachable x ⟨⟨c₁, hc₁Q⟩, fun h => hwc₁ (congr_arg Subtype.val h).symm⟩ := by
        intro x
        have hxw : x.1.1 ≠ w := fun h => x.2 (Subtype.ext h)
        obtain ⟨p⟩ := hGw ⟨x.1.1, hxw⟩ ⟨c₁, hwc₁.symm⟩
        have hwalk : ∀ {s t : ({w}ᶜ : Set V)} (q : (G.induce {w}ᶜ).Walk s t)
            (hs : s.1 ∈ Q), t.1 ∈ insert c₁ K₁ →
            ((ind G Q).induce {⟨w, hwQ⟩}ᶜ).Reachable
              (⟨⟨s.1, hs⟩, fun (h : (⟨s.1, hs⟩ : Q) = ⟨w, hwQ⟩) =>
                s.2 (show s.1 = w from congr_arg Subtype.val h)⟩ : ({⟨w, hwQ⟩}ᶜ : Set Q))
              ⟨⟨c₁, hc₁Q⟩, fun h => hwc₁ (congr_arg Subtype.val h).symm⟩ := by
          intro s t q
          induction q with
          | @nil u =>
            intro hs ht
            have hsc : u.1 = c₁ := (Finset.mem_insert.mp ht).resolve_right (Finset.mem_sdiff.mp hs).2
            have heq : (⟨⟨u.1, hs⟩, fun (h : (⟨u.1, hs⟩ : Q) = ⟨w, hwQ⟩) =>
                u.2 (show u.1 = w from congr_arg Subtype.val h)⟩ : ({⟨w, hwQ⟩}ᶜ : Set Q)) =
                ⟨⟨c₁, hc₁Q⟩, fun h => hwc₁ (congr_arg Subtype.val h).symm⟩ :=
              Subtype.ext (Subtype.ext hsc)
            rw [heq]
          | @cons a' b' d' hab q' ih =>
            intro ha hd
            by_cases hac : a'.1 = c₁
            · have heq : (⟨⟨a'.1, ha⟩, fun (h : (⟨a'.1, ha⟩ : Q) = ⟨w, hwQ⟩) =>
                  a'.2 (show a'.1 = w from congr_arg Subtype.val h)⟩ : ({⟨w, hwQ⟩}ᶜ : Set Q)) =
                  ⟨⟨c₁, hc₁Q⟩, fun h => hwc₁ (congr_arg Subtype.val h).symm⟩ :=
                Subtype.ext (Subtype.ext hac)
              rw [heq]
            · by_cases hb : b'.1 ∈ insert c₁ K₁
              · have hbc : b'.1 = c₁ := by
                  by_contra hnbc
                  have hbK : b'.1 ∈ K₁ := (Finset.mem_insert.mp hb).resolve_left hnbc
                  exact hK₁.no_edge_out hbK
                    (by simp [mem_insert, hac, (Finset.mem_sdiff.mp ha).2]) hab.symm
                have hadj : ((ind G Q).induce {⟨w, hwQ⟩}ᶜ).Adj
                    (⟨⟨a'.1, ha⟩, fun (h : (⟨a'.1, ha⟩ : Q) = ⟨w, hwQ⟩) =>
                      a'.2 (show a'.1 = w from congr_arg Subtype.val h)⟩ : ({⟨w, hwQ⟩}ᶜ : Set Q))
                    ⟨⟨c₁, hc₁Q⟩, fun h => hwc₁ (congr_arg Subtype.val h).symm⟩ := by
                  change G.Adj a'.1 c₁; rw [← hbc]; exact hab
                exact hadj.reachable
              · have hbQ : b'.1 ∈ Q := Finset.mem_sdiff.mpr
                  ⟨Finset.mem_univ _, fun h => hb (Finset.mem_insert_of_mem h)⟩
                have hadj : ((ind G Q).induce {⟨w, hwQ⟩}ᶜ).Adj
                    (⟨⟨a'.1, ha⟩, fun (h : (⟨a'.1, ha⟩ : Q) = ⟨w, hwQ⟩) =>
                      a'.2 (show a'.1 = w from congr_arg Subtype.val h)⟩ : ({⟨w, hwQ⟩}ᶜ : Set Q))
                    (⟨⟨b'.1, hbQ⟩, fun (h : (⟨b'.1, hbQ⟩ : Q) = ⟨w, hwQ⟩) =>
                      b'.2 (show b'.1 = w from congr_arg Subtype.val h)⟩ : ({⟨w, hwQ⟩}ᶜ : Set Q)) := hab
                exact hadj.reachable.trans (ih hbQ hd)
        exact hwalk p x.1.2 (Finset.mem_insert_self c₁ K₁)
      exact (hto a).trans (hto b).symm
    · rintro ⟨hwQ, hwc₁, hQw⟩
      refine ⟨?_, (Finset.mem_sdiff.mp hwQ).2⟩
      have : Nonempty ({w}ᶜ : Set V) := ⟨⟨c₁, hwc₁.symm⟩⟩
      refine SimpleGraph.Connected.mk fun a b => ?_
      have hto : ∀ x : ({w}ᶜ : Set V), (G.induce {w}ᶜ).Reachable x ⟨c₁, hwc₁.symm⟩ := by
        intro x
        by_cases hxK : x.1 ∈ K₁
        · obtain ⟨p⟩ := hB₁2.2.1 ⟨x.1, Finset.mem_insert_of_mem hxK⟩ ⟨c₁, Finset.mem_insert_self c₁ K₁⟩
          let incB : ind G (insert c₁ K₁) →g G.induce {w}ᶜ :=
            ⟨fun z => ⟨z.1, by
              rcases Finset.mem_insert.mp z.2 with hzc | hzK
              · exact fun h => hwc₁ (h.symm.trans hzc)
              · exact fun h => (Finset.mem_sdiff.mp hwQ).2 (h ▸ hzK)⟩, fun h => h⟩
          exact ⟨p.map incB⟩
        · have hxQ : x.1 ∈ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxK⟩
          obtain ⟨p⟩ := hQw ⟨⟨x.1, hxQ⟩, fun h => x.2 (congr_arg Subtype.val h)⟩
            ⟨⟨c₁, hc₁Q⟩, fun h => hwc₁ (congr_arg Subtype.val h).symm⟩
          let incQ : (ind G Q).induce {⟨w, hwQ⟩}ᶜ →g G.induce {w}ᶜ :=
            ⟨fun z => ⟨z.1.1, fun h => z.2 (Subtype.ext h)⟩, fun h => h⟩
          exact ⟨p.map incQ⟩
      exact (hto a).trans (hto b).symm
  refine ⟨hQ_conn, hQ_card2, hconn_iff, fun w hwQ hwc₁ hQw_conn R => ?_⟩
  have hwNotK : w ∉ K₁ := (Finset.mem_sdiff.mp hwQ).2
  have hGw_conn : (G.induce {w}ᶜ).Connected := ((hconn_iff w).mpr ⟨hwQ, hwc₁, hQw_conn⟩).1
  let lift : Finset ({w}ᶜ : Set V) → Finset V :=
    fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
  let liftIso : ∀ (S : Finset ({w}ᶜ : Set V)), ind (G.induce {w}ᶜ) S ≃g ind G (lift S) := fun S =>
    { toEquiv :=
        { toFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y => let h := Finset.mem_map.mp y.2; ⟨h.choose, h.choose_spec.1⟩
          left_inv := fun x => by
            ext; exact (Finset.mem_map.mp (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩ :
              x.1.1 ∈ lift S)).choose_spec.2
          right_inv := fun y => by
            ext; exact (Finset.mem_map.mp y.2).choose_spec.2 }
      map_rel_iff' := Iff.rfl }
  have hlift_ins : ∀ (y : ({w}ᶜ : Set V)) (L : Finset ({w}ᶜ : Set V)),
      lift (insert y L) = insert y.1 (lift L) := by
    intro y L; ext z; simp [lift]
  have hlift_is2 : ∀ (S : Finset ({w}ᶜ : Set V)), Is2Conn (G.induce {w}ᶜ) S ↔ Is2Conn G (lift S) := by
    intro S
    have hcard_eq : (lift S).card = S.card := Finset.card_map _
    have herase : ∀ x : ({w}ᶜ : Set V), (lift S).erase x.1 = lift (S.erase x) := by
      intro x; ext z; simp only [lift, mem_erase, mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hne, a, ha, rfl⟩; exact ⟨a, ⟨fun h => hne (congr_arg Subtype.val h), ha⟩, rfl⟩
      · rintro ⟨a, ⟨hne, ha⟩, rfl⟩; exact ⟨fun h => hne (Subtype.ext h), a, ha, rfl⟩
    constructor
    · rintro ⟨hc, hcn, hdl⟩
      refine ⟨by rw [hcard_eq]; exact hc, hcn.map (liftIso S).toHom (liftIso S).surjective, fun v hv => ?_⟩
      rcases Finset.mem_map.mp hv with ⟨x, hx, rfl⟩
      change (ind G ((lift S).erase x.1)).Connected; rw [herase x]
      have hdx : (ind (G.induce {w}ᶜ) (S.erase x)).Connected := by convert hdl x hx
      exact hdx.map (liftIso (S.erase x)).toHom (liftIso (S.erase x)).surjective
    · rintro ⟨hc, hcn, hdl⟩
      refine ⟨by rw [← hcard_eq]; exact hc, hcn.map (liftIso S).symm.toHom (liftIso S).symm.surjective, fun x hx => ?_⟩
      have hc' := hdl x.1 (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
      rw [herase x] at hc'
      have := hc'.map (liftIso (S.erase x)).symm.toHom (liftIso (S.erase x)).symm.surjective
      convert this
  -- Build the `(c₁, K₁)` element in `G - w`:
  let K₁w : Finset ({w}ᶜ : Set V) := Finset.univ.filter fun x => x.1 ∈ K₁
  have hliftK₁w : lift K₁w = K₁ := by
    ext z; simp only [lift, K₁w, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hz; exact ⟨⟨z, fun h => hwNotK (h ▸ hz)⟩, hz, rfl⟩
  have hK₁w_card : K₁w.card = k := by
    have h1 : (lift K₁w).card = K₁w.card := Finset.card_map _
    rw [hliftK₁w] at h1; omega
  have hK₁w_cut : IsCutComp (G.induce {w}ᶜ) ⟨c₁, hwc₁.symm⟩ K₁w := by
    obtain ⟨u0, hu0⟩ := hK₁.nonempty
    have hu0w : u0 ∈ ({w}ᶜ : Set V) := fun h => hwNotK (h ▸ hu0)
    have hu0c : (⟨u0, hu0w⟩ : ({w}ᶜ : Set V)) ≠ ⟨c₁, hwc₁.symm⟩ := by
      intro h; exact hK₁.notMem ((show u0 = c₁ from congr_arg Subtype.val h) ▸ hu0)
    have hK₁w_eq : K₁w = cutCompOf (G.induce {w}ᶜ) ⟨c₁, hwc₁.symm⟩ ⟨⟨u0, hu0w⟩, hu0c⟩ := by
      ext z; simp only [K₁w, mem_filter, mem_univ, true_and, mem_cutCompOf]
      constructor
      · intro hz
        have hzc : z ≠ ⟨c₁, hwc₁.symm⟩ := fun h =>
          hK₁.notMem ((show z.1 = c₁ from congr_arg Subtype.val h) ▸ hz)
        refine ⟨hzc, ?_⟩
        obtain ⟨p⟩ := hK₁.connected ⟨u0, hu0⟩ ⟨z.1, hz⟩
        let inc : ind G K₁ →g (G.induce {w}ᶜ).induce {⟨c₁, hwc₁.symm⟩}ᶜ :=
          ⟨fun t => ⟨⟨t.1, fun h => hwNotK (h ▸ t.2)⟩,
            fun h => hK₁.notMem ((show t.1 = c₁ from congr_arg Subtype.val h) ▸ t.2)⟩, fun h => h⟩
        exact ⟨p.map inc⟩
      · rintro ⟨_, ⟨p⟩⟩
        have hstay : ∀ {s t : ({⟨c₁, hwc₁.symm⟩}ᶜ : Set ({w}ᶜ : Set V))}
            (r : ((G.induce {w}ᶜ).induce {⟨c₁, hwc₁.symm⟩}ᶜ).Walk s t),
            s.1.1 ∈ K₁ → t.1.1 ∈ K₁ := by
          intro s t r
          induction r with
          | nil => intro hs; exact hs
          | @cons s' t' d' hst r' ih =>
            intro hs
            have htc : t'.1.1 ≠ c₁ := fun h => t'.2 (Subtype.ext h)
            exact ih (hK₁.closed_adj hs htc hst)
        exact hstay p hu0
    have hnc : ¬ ((G.induce {w}ᶜ).induce {⟨c₁, hwc₁.symm⟩}ᶜ).Connected := by
      intro hc
      obtain ⟨z, hz⟩ := Finset.card_pos.mp
        (by have := Finset.pred_card_le_card_erase (s := Q.erase c₁) (a := w); omega :
          0 < ((Q.erase c₁).erase w).card)
      rcases Finset.mem_erase.mp hz with ⟨hzw, hzQ1⟩
      rcases Finset.mem_erase.mp hzQ1 with ⟨hzc₁, hzQ⟩
      have hzc' : (⟨z, hzw⟩ : ({w}ᶜ : Set V)) ≠ ⟨c₁, hwc₁.symm⟩ :=
        fun h => hzc₁ (congr_arg Subtype.val h)
      have hzIn : (⟨z, hzw⟩ : ({w}ᶜ : Set V)) ∈ K₁w := by
        rw [hK₁w_eq]
        exact mem_cutCompOf.mpr ⟨hzc', hc ⟨⟨u0, hu0w⟩, hu0c⟩ ⟨⟨z, hzw⟩, hzc'⟩⟩
      exact (Finset.mem_sdiff.mp hzQ).2 (Finset.mem_filter.mp hzIn).2
    exact ⟨hnc, ⟨⟨u0, hu0w⟩, hu0c⟩, hK₁w_eq⟩
  have hK₁w_2conn : Is2Conn (G.induce {w}ᶜ) (insert ⟨c₁, hwc₁.symm⟩ K₁w) :=
    (hlift_is2 _).mpr (by rw [hlift_ins, hliftK₁w]; exact hB₁2)
  have hK₁w_root : RootedIso (ind (G.induce {w}ᶜ) (insert ⟨c₁, hwc₁.symm⟩ K₁w))
      ⟨⟨c₁, hwc₁.symm⟩, Finset.mem_insert_self _ _⟩
      (ind G (insert c₁ K₁)) ⟨c₁, Finset.mem_insert_self _ _⟩ := by
    refine ⟨(liftIso _).trans (indIsoOfEq G (by rw [hlift_ins, hliftK₁w])), ?_⟩
    ext; rfl
  let SW := Finset.univ.filter fun p : ({w}ᶜ : Set V) × Finset ({w}ᶜ : Set V) =>
    IsCutComp (G.induce {w}ᶜ) p.1 p.2 ∧ p.2.card = k ∧
    Is2Conn (G.induce {w}ᶜ) (insert p.1 p.2) ∧
    RootedIso (ind (G.induce {w}ᶜ) (insert p.1 p.2)) ⟨p.1, Finset.mem_insert_self p.1 p.2⟩ R 0
  let p₁ : ({w}ᶜ : Set V) × Finset ({w}ᶜ : Set V) := (⟨c₁, hwc₁.symm⟩, K₁w)
  -- Split `SW` into `p₁` and `SW.erase p₁`:
  have hsplit : SW.card =
      (if RootedIso (ind G (insert c₁ K₁)) ⟨c₁, Finset.mem_insert_self c₁ K₁⟩ R 0 then 1 else 0) +
      (SW.erase p₁).card := by
    split_ifs with hR
    · have hp₁ : p₁ ∈ SW := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hK₁w_cut, hK₁w_card, hK₁w_2conn, hK₁w_root.trans hR⟩
      have := Finset.card_erase_add_one hp₁
      omega
    · rw [Finset.erase_eq_of_notMem, zero_add]
      intro hp₁
      exact hR (hK₁w_root.symm.trans (Finset.mem_filter.mp hp₁).2.2.2.2)
  change SW.card = _
  rw [hsplit]
  congr 1
  -- Bijection between `SW.erase p₁` and `cntExtra (ind G Q) ⟨c₁, hc₁Q⟩ ⟨w, hwQ⟩ k R`!
  -- First note: for any `(y, L) ∈ SW.erase p₁`, `y.1 ∈ Q` AND `∀ z ∈ L, z.1 ∈ Q ∧ z.1 ≠ c₁`!
  have hSW_in_Q : ∀ p ∈ SW.erase p₁, p.1.1 ∈ Q ∧ ∀ z ∈ p.2, z.1 ∈ Q ∧ z.1 ≠ c₁ := by
    intro p hp
    rcases Finset.mem_erase.mp hp with ⟨hpne, hpSW⟩
    rcases (Finset.mem_filter.mp hpSW).2 with ⟨hL, hLcard, _, _⟩
    -- First: `p.1.1 ∉ K₁` (otherwise `(G - w) - p.1` is connected!)
    have hyNotK₁ : p.1.1 ∉ K₁ := by
      intro hyK₁
      apply hL.1
      have : Nonempty ({p.1}ᶜ : Set ({w}ᶜ : Set V)) :=
        ⟨⟨⟨c₁, hwc₁.symm⟩, fun h => hK₁.notMem ((show c₁ = p.1.1 from congr_arg Subtype.val h).symm ▸ hyK₁)⟩⟩
      refine SimpleGraph.Connected.mk fun a b => ?_
      have hto : ∀ x : ({p.1}ᶜ : Set ({w}ᶜ : Set V)),
          ((G.induce {w}ᶜ).induce {p.1}ᶜ).Reachable x
            ⟨⟨c₁, hwc₁.symm⟩, fun h => hK₁.notMem ((show c₁ = p.1.1 from congr_arg Subtype.val h).symm ▸ hyK₁)⟩ := by
        intro x
        by_cases hxK : x.1.1 ∈ insert c₁ K₁
        · have hx_er : x.1.1 ∈ (insert c₁ K₁).erase p.1.1 :=
            Finset.mem_erase.mpr ⟨fun h => x.2 (Subtype.ext h), hxK⟩
          have hc_er : c₁ ∈ (insert c₁ K₁).erase p.1.1 :=
            Finset.mem_erase.mpr ⟨fun h => hK₁.notMem (h ▸ hyK₁), Finset.mem_insert_self c₁ K₁⟩
          obtain ⟨q⟩ := hB₁2.2.2 p.1.1 (Finset.mem_insert_of_mem hyK₁) ⟨x.1.1, hx_er⟩ ⟨c₁, hc_er⟩
          let inc : ind G ((insert c₁ K₁).erase p.1.1) →g (G.induce {w}ᶜ).induce {p.1}ᶜ :=
            ⟨fun t => ⟨⟨t.1, by
              rcases Finset.mem_insert.mp (Finset.mem_erase.mp t.2).2 with htc | htK
              · exact fun h => hwc₁ (h.symm.trans htc)
              · exact fun h => hwNotK (h ▸ htK)⟩,
              fun h => (Finset.mem_erase.mp t.2).1 (congr_arg Subtype.val h)⟩, fun h => h⟩
          exact ⟨q.map inc⟩
        · have hxQ : x.1.1 ∈ Q := Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, fun h => hxK (Finset.mem_insert_of_mem h)⟩
          obtain ⟨q⟩ := hQw_conn ⟨⟨x.1.1, hxQ⟩, fun h => x.1.2 (congr_arg Subtype.val h)⟩
            ⟨⟨c₁, hc₁Q⟩, fun h => hwc₁ (congr_arg Subtype.val h).symm⟩
          let inc : (ind G Q).induce {⟨w, hwQ⟩}ᶜ →g (G.induce {w}ᶜ).induce {p.1}ᶜ :=
            ⟨fun t => ⟨⟨t.1.1, fun h => t.2 (Subtype.ext h)⟩,
              fun h => (Finset.mem_sdiff.mp t.1.2).2 ((congr_arg Subtype.val h : t.1.1 = p.1.1) ▸ hyK₁)⟩,
              fun h => h⟩
          exact ⟨q.map inc⟩
      exact (hto a).trans (hto b).symm
    have hyQ : p.1.1 ∈ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyNotK₁⟩
    refine ⟨hyQ, fun z hzL => ?_⟩
    -- Next: `c₁ ∉ lift p.2` (else `insert c₁ K₁ ⊆ lift p.2`, forcing `k + 1 ≤ k`, impossible!).
    have hc₁_not_L : (⟨c₁, hwc₁.symm⟩ : ({w}ᶜ : Set V)) ∉ p.2 := by
      intro hcL
      have hsub : insert c₁ K₁ ⊆ lift p.2 := by
        intro t ht
        have htw : t ≠ w := by
          rcases Finset.mem_insert.mp ht with rfl | htK
          · exact hwc₁.symm
          · exact fun h => hwNotK (h ▸ htK)
        refine Finset.mem_map.mpr ⟨⟨t, htw⟩, ?_, rfl⟩
        obtain ⟨q⟩ := hB₁2.2.1 ⟨c₁, Finset.mem_insert_self c₁ K₁⟩ ⟨t, ht⟩
        have hstay : ∀ {a b : ↥(insert c₁ K₁)} (r : (ind G (insert c₁ K₁)).Walk a b),
            (∃ ha : a.1 ≠ w, (⟨a.1, ha⟩ : ({w}ᶜ : Set V)) ∈ p.2) →
            ∃ hb : b.1 ≠ w, (⟨b.1, hb⟩ : ({w}ᶜ : Set V)) ∈ p.2 := by
          intro a b r
          induction r with
          | nil => intro h; exact h
          | @cons s' t' d' hst r' ih =>
            rintro ⟨_, hsL⟩
            have htw' : t'.1 ≠ w := by
              rcases Finset.mem_insert.mp t'.2 with h | h
              · rw [h]; exact hwc₁.symm
              · intro he; rw [he] at h; exact hwNotK h
            have hty' : (⟨t'.1, htw'⟩ : ({w}ᶜ : Set V)) ≠ p.1 := by
              intro he
              have he' : t'.1 = p.1.1 := congr_arg Subtype.val he
              rcases Finset.mem_insert.mp t'.2 with h | h
              · exact hL.notMem ((Subtype.ext (he'.symm.trans h).symm : ⟨c₁, hwc₁.symm⟩ = p.1) ▸ hcL)
              · rw [he'] at h; exact hyNotK₁ h
            exact ih ⟨htw', hL.closed_adj hsL hty' hst⟩
        obtain ⟨_, hmem⟩ := hstay q ⟨hwc₁.symm, hcL⟩
        exact hmem
      have h1 := Finset.card_le_card hsub
      have h2 : (insert c₁ K₁).card = k + 1 := by
        rw [Finset.card_insert_of_notMem hK₁.notMem, hK₁card]
      have h3 : (lift p.2).card = k := by rw [Finset.card_map]; exact hLcard
      omega
    have hzc₁ : z.1 ≠ c₁ := fun h => hc₁_not_L ((Subtype.ext h : z = ⟨c₁, hwc₁.symm⟩) ▸ hzL)
    -- And `z.1 ∉ K₁`: if `z.1 ∈ K₁`, then `p.1.1 = c₁` (else `c₁` would be in `p.2` since `K₁` has an edge to `c₁`!),
    -- and then `p.2 = K₁w`, contradicting `p ≠ p₁`!
    have hzNotK₁ : z.1 ∉ K₁ := by
      intro hzK₁
      have hyc₁ : p.1 = ⟨c₁, hwc₁.symm⟩ := by
        obtain ⟨a, haK₁, hac₁⟩ := hK₁.exists_adj_cut hconn
        obtain ⟨q⟩ := hK₁.connected ⟨z.1, hzK₁⟩ ⟨a, haK₁⟩
        have hstay : ∀ {s t : K₁} (r : (ind G K₁).Walk s t),
            (∃ hs : s.1 ≠ w, (⟨s.1, hs⟩ : ({w}ᶜ : Set V)) ∈ p.2) →
            ∃ ht : t.1 ≠ w, (⟨t.1, ht⟩ : ({w}ᶜ : Set V)) ∈ p.2 := by
          intro s t r
          induction r with
          | nil => intro h; exact h
          | @cons s' t' d' hst r' ih =>
            rintro ⟨_, hsL⟩
            have htw' : t'.1 ≠ w := fun h => hwNotK (h ▸ t'.2)
            have hty' : (⟨t'.1, htw'⟩ : ({w}ᶜ : Set V)) ≠ p.1 :=
              fun he => hyNotK₁ ((congr_arg Subtype.val he : t'.1 = p.1.1) ▸ t'.2)
            exact ih ⟨htw', hL.closed_adj hsL hty' hst⟩
        obtain ⟨haw, haL⟩ := hstay q ⟨z.2, hzL⟩
        by_contra hne
        exact hc₁_not_L (hL.closed_adj haL (Ne.symm hne) hac₁)
      have hp2eq : p.2 = K₁w := by
        have h1 : IsCutComp (G.induce {w}ᶜ) ⟨c₁, hwc₁.symm⟩ p.2 := hyc₁ ▸ hL
        rcases h1.eq_or_disjoint hK₁w_cut with heq | hdisj
        · exact heq
        · exfalso; exact Finset.disjoint_left.mp hdisj hzL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzK₁⟩)
      exact hpne (Prod.ext hyc₁ hp2eq)
    exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzNotK₁⟩, hzc₁⟩
  -- Embed `Q - w` into `G - w`:
  let embQ : ({⟨w, hwQ⟩}ᶜ : Set Q) ↪ ({w}ᶜ : Set V) :=
    ⟨fun x => ⟨x.1.1, fun h => x.2 (Subtype.ext h)⟩,
     by intro a b h; dsimp only at h
        exact Subtype.ext (Subtype.ext (congr_arg (Subtype.val : ({w}ᶜ : Set V) → V) h))⟩
  let embIso : ∀ (S : Finset ({⟨w, hwQ⟩}ᶜ : Set Q)),
      ind ((ind G Q).induce {⟨w, hwQ⟩}ᶜ) S ≃g ind (G.induce {w}ᶜ) (S.map embQ) := fun S =>
    { toEquiv :=
        { toFun := fun x => ⟨embQ x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y => let h := Finset.mem_map.mp y.2; ⟨h.choose, h.choose_spec.1⟩
          left_inv := fun x => Subtype.ext (embQ.injective
            ((Finset.mem_map.mp (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩ : embQ x.1 ∈ S.map embQ)).choose_spec.2))
          right_inv := fun y => Subtype.ext
            ((Finset.mem_map.mp y.2).choose_spec.2) }
      map_rel_iff' := Iff.rfl }
  have hemb_is2 : ∀ (S : Finset ({⟨w, hwQ⟩}ᶜ : Set Q)),
      Is2Conn ((ind G Q).induce {⟨w, hwQ⟩}ᶜ) S ↔ Is2Conn (G.induce {w}ᶜ) (S.map embQ) := by
    intro S
    have hcard_eq : (S.map embQ).card = S.card := Finset.card_map _
    have herase : ∀ x : ({⟨w, hwQ⟩}ᶜ : Set Q), (S.map embQ).erase (embQ x) = (S.erase x).map embQ := by
      intro x; ext z; simp only [mem_erase, mem_map]
      constructor
      · rintro ⟨hne, a, ha, rfl⟩; exact ⟨a, ⟨fun h => hne (by rw [h]), ha⟩, rfl⟩
      · rintro ⟨a, ⟨hne, ha⟩, rfl⟩; exact ⟨fun h => hne (embQ.injective h), a, ha, rfl⟩
    constructor
    · rintro ⟨hc, hcn, hdl⟩
      refine ⟨by rw [hcard_eq]; exact hc, hcn.map (embIso S).toHom (embIso S).surjective, fun v hv => ?_⟩
      rcases Finset.mem_map.mp hv with ⟨x, hx, rfl⟩
      have her' : @Finset.erase _ (Classical.decEq _) (S.map embQ) (embQ x) = (S.erase x).map embQ := by
        convert herase x
      rw [her']
      have hdx : (ind ((ind G Q).induce {⟨w, hwQ⟩}ᶜ) (S.erase x)).Connected := by convert hdl x hx
      exact hdx.map (embIso (S.erase x)).toHom (embIso (S.erase x)).surjective
    · rintro ⟨hc, hcn, hdl⟩
      refine ⟨by rw [← hcard_eq]; exact hc, hcn.map (embIso S).symm.toHom (embIso S).symm.surjective, fun x hx => ?_⟩
      have hc' := hdl (embQ x) (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
      have her' : @Finset.erase _ (Classical.decEq _) (S.map embQ) (embQ x) = (S.erase x).map embQ := by
        convert herase x
      rw [her'] at hc'
      have := hc'.map (embIso (S.erase x)).symm.toHom (embIso (S.erase x)).symm.surjective
      convert this
  -- Symmetrize `Finset.card_bij` from `cntExtra` to `SW.erase p₁`!
  unfold cntExtra
  symm
  refine Finset.card_bij (fun p _ => (embQ p.1, p.2.map embQ)) ?_ ?_ ?_
  · intro p hp
    rcases p with ⟨y, L⟩
    simp only [mem_filter, mem_univ, true_and] at hp
    rcases hp with ⟨hnc, ⟨u0, rfl⟩, hcard, hnr, h2, hR⟩
    have hmap_ins : insert (embQ y) ((cutCompOf ((ind G Q).induce {⟨w, hwQ⟩}ᶜ) y u0).map embQ) =
        (insert y (cutCompOf ((ind G Q).induce {⟨w, hwQ⟩}ᶜ) y u0)).map embQ := by
      ext z; simp [mem_insert]
    -- Show `(cutCompOf ...).map embQ = cutCompOf (G - w) (embQ y) (embQ u0)`!
    have hu0_ne : embQ u0.1 ≠ embQ y := fun h => u0.2 (embQ.injective h)
    have hcomp_eq : (cutCompOf ((ind G Q).induce {⟨w, hwQ⟩}ᶜ) y u0).map embQ =
        cutCompOf (G.induce {w}ᶜ) (embQ y) ⟨embQ u0.1, hu0_ne⟩ := by
      ext z; simp only [mem_map, mem_cutCompOf]
      constructor
      · rintro ⟨a, ⟨hap, ⟨q⟩⟩, rfl⟩
        refine ⟨fun h => hap (embQ.injective h), ?_⟩
        let inc : ((ind G Q).induce {⟨w, hwQ⟩}ᶜ).induce {y}ᶜ →g (G.induce {w}ᶜ).induce {embQ y}ᶜ :=
          ⟨fun t => ⟨embQ t.1, fun h => t.2 (embQ.injective h)⟩, fun h => h⟩
        exact ⟨q.map inc⟩
      · rintro ⟨hzp, ⟨q⟩⟩
        have hstay : ∀ {s t : ({embQ y}ᶜ : Set ({w}ᶜ : Set V))}
            (r : ((G.induce {w}ᶜ).induce {embQ y}ᶜ).Walk s t),
            (∃ a : ({⟨w, hwQ⟩}ᶜ : Set Q), embQ a = s.1 ∧ a ∈ cutCompOf ((ind G Q).induce {⟨w, hwQ⟩}ᶜ) y u0) →
            ∃ b : ({⟨w, hwQ⟩}ᶜ : Set Q), embQ b = t.1 ∧ b ∈ cutCompOf ((ind G Q).induce {⟨w, hwQ⟩}ᶜ) y u0 := by
          intro s t r
          induction r with
          | nil => intro h; exact h
          | @cons a' b' d' hab r' ih =>
            rintro ⟨a, haeq, haC⟩
            have hac₁ : a.1.1 ≠ c₁ := fun h => hnr a haC (Subtype.ext h)
            have haNotK₁ : a.1.1 ∉ K₁ := (Finset.mem_sdiff.mp a.1.2).2
            have hbNotK₁ : b'.1.1 ∉ K₁ := by
              intro hbK₁
              have ha_val : a.1.1 = a'.1.1 := congr_arg Subtype.val haeq
              have hab_G : G.Adj b'.1.1 a.1.1 := by rw [ha_val]; exact hab.symm
              exact hK₁.no_edge_out hbK₁ (by simp [mem_insert, hac₁, haNotK₁]) hab_G
            have hbQ : b'.1.1 ∈ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbNotK₁⟩
            let b : ({⟨w, hwQ⟩}ᶜ : Set Q) := ⟨⟨b'.1.1, hbQ⟩, fun h => b'.1.2 (congr_arg Subtype.val h)⟩
            have hbeq : embQ b = b'.1 := rfl
            have hbp : b ≠ y := fun h => b'.2 (hbeq.symm.trans (congr_arg embQ h))
            have hap : a ≠ y := (mem_cutCompOf.mp haC).1
            have habQ : (((ind G Q).induce {⟨w, hwQ⟩}ᶜ).induce {y}ᶜ).Adj ⟨a, hap⟩ ⟨b, hbp⟩ := by
              change G.Adj a.1.1 b'.1.1
              have ha_val : a.1.1 = a'.1.1 := congr_arg Subtype.val haeq
              rw [ha_val]; exact hab
            exact ih ⟨b, hbeq, mem_cutCompOf.mpr ⟨hbp, (mem_cutCompOf.mp haC).2.trans habQ.reachable⟩⟩
        obtain ⟨b, hbeq, hbC⟩ := hstay q ⟨u0.1, rfl, mem_cutCompOf.mpr ⟨u0.2, SimpleGraph.Reachable.refl _⟩⟩
        exact ⟨b, mem_cutCompOf.mp hbC, hbeq⟩
    -- Prove `(G - w) - embQ y` is disconnected!
    have hGw_y_nc : ¬ ((G.induce {w}ᶜ).induce {embQ y}ᶜ).Connected := by
      intro hconn'
      by_cases hpc₁ : y.1 = ⟨c₁, hc₁Q⟩
      · -- `y.1 = c₁`: pick `v0 ∈ K₁` (outside `Q`, hence not in `map embQ`)!
        obtain ⟨v0, hv0⟩ := hK₁.nonempty
        have hv0w : v0 ≠ w := fun h => hwNotK (h ▸ hv0)
        have hv0p : (⟨v0, hv0w⟩ : ({w}ᶜ : Set V)) ≠ embQ y := by
          intro h
          have : v0 = c₁ := (congr_arg Subtype.val h).trans (congr_arg Subtype.val hpc₁)
          exact hK₁.notMem (this ▸ hv0)
        have hv0_in : (⟨v0, hv0w⟩ : ({w}ᶜ : Set V)) ∈ cutCompOf (G.induce {w}ᶜ) (embQ y) ⟨embQ u0.1, hu0_ne⟩ :=
          mem_cutCompOf.mpr ⟨hv0p, hconn' ⟨embQ u0.1, hu0_ne⟩ ⟨⟨v0, hv0w⟩, hv0p⟩⟩
        rw [← hcomp_eq, Finset.mem_map] at hv0_in
        obtain ⟨a, _, hav0⟩ := hv0_in
        exact (Finset.mem_sdiff.mp a.1.2).2 ((congr_arg Subtype.val hav0 : a.1.1 = v0) ▸ hv0)
      · -- `y.1 ≠ c₁`: if `(G - w) - embQ y` were connected, `u0` reaches `c₁`, contradicting `hnr`!
        have hc₁p : (⟨c₁, hwc₁.symm⟩ : ({w}ᶜ : Set V)) ≠ embQ y :=
          fun h => hpc₁ (Subtype.ext (congr_arg Subtype.val h).symm)
        have hc₁_in : (⟨c₁, hwc₁.symm⟩ : ({w}ᶜ : Set V)) ∈
            cutCompOf (G.induce {w}ᶜ) (embQ y) ⟨embQ u0.1, hu0_ne⟩ :=
          mem_cutCompOf.mpr ⟨hc₁p, hconn' ⟨embQ u0.1, hu0_ne⟩ ⟨⟨c₁, hwc₁.symm⟩, hc₁p⟩⟩
        rw [← hcomp_eq, Finset.mem_map] at hc₁_in
        obtain ⟨a, haC, hac₁⟩ := hc₁_in
        exact hnr a haC (Subtype.ext (show a.1.1 = c₁ from congr_arg Subtype.val hac₁))
    have hne_p₁ : (embQ y, (cutCompOf ((ind G Q).induce {⟨w, hwQ⟩}ᶜ) y u0).map embQ) ≠ p₁ := by
      intro heq
      have h2eq : (cutCompOf ((ind G Q).induce {⟨w, hwQ⟩}ᶜ) y u0).map embQ = K₁w :=
        congr_arg Prod.snd heq
      have hu0_in : embQ u0.1 ∈ K₁w := h2eq ▸ Finset.mem_map.mpr
        ⟨u0.1, mem_cutCompOf.mpr ⟨u0.2, SimpleGraph.Reachable.refl _⟩, rfl⟩
      exact (Finset.mem_sdiff.mp u0.1.1.2).2 (Finset.mem_filter.mp hu0_in).2
    refine Finset.mem_erase.mpr ⟨hne_p₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨hGw_y_nc, ⟨embQ u0.1, hu0_ne⟩, hcomp_eq⟩,
      by rw [Finset.card_map]; exact hcard,
      by rw [hmap_ins]; exact (hemb_is2 _).mp h2, ?_⟩⟩
    have hroot : RootedIso (ind (G.induce {w}ᶜ) (insert (embQ y)
          ((cutCompOf ((ind G Q).induce {⟨w, hwQ⟩}ᶜ) y u0).map embQ)))
        ⟨embQ y, Finset.mem_insert_self _ _⟩
        (ind ((ind G Q).induce {⟨w, hwQ⟩}ᶜ) (insert y (cutCompOf ((ind G Q).induce {⟨w, hwQ⟩}ᶜ) y u0)))
        ⟨y, Finset.mem_insert_self _ _⟩ := by
      refine RootedIso.symm ⟨(embIso _).trans (indIsoOfEq _ hmap_ins.symm), ?_⟩
      ext; rfl
    exact hroot.trans hR
  · intro p₁' _ p₂' _ h
    exact Prod.ext (embQ.injective (congr_arg Prod.fst h))
      (Finset.map_injective embQ (congr_arg Prod.snd h))
  · intro q hq
    obtain ⟨hyQ, hL_in_Q⟩ := hSW_in_Q q hq
    rcases Finset.mem_erase.mp hq with ⟨_, hqSW⟩
    rcases (Finset.mem_filter.mp hqSW).2 with ⟨hL, hLcard, hL2, hLR⟩
    let y : ({⟨w, hwQ⟩}ᶜ : Set Q) := ⟨⟨q.1.1, hyQ⟩, fun h => q.1.2 (congr_arg Subtype.val h)⟩
    let L : Finset ({⟨w, hwQ⟩}ᶜ : Set Q) := Finset.univ.filter fun x => embQ x ∈ q.2
    have hLmap : L.map embQ = q.2 := by
      ext z; simp only [L, mem_map, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hz
        obtain ⟨hzQ, _⟩ := hL_in_Q z hz
        exact ⟨⟨⟨z.1, hzQ⟩, fun h => z.2 (congr_arg Subtype.val h)⟩, hz, rfl⟩
    have hmap_ins : (insert y L).map embQ = insert q.1 q.2 := by
      ext z; simp only [mem_map, mem_insert]
      constructor
      · rintro ⟨a, rfl | haL, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (hLmap ▸ Finset.mem_map.mpr ⟨a, haL, rfl⟩)
      · rintro (rfl | hz)
        · exact ⟨y, Or.inl rfl, rfl⟩
        · rw [← hLmap, Finset.mem_map] at hz
          obtain ⟨a, haL, rfl⟩ := hz
          exact ⟨a, Or.inr haL, rfl⟩
    obtain ⟨u0, hu0q⟩ := hL.nonempty
    obtain ⟨hu0Q, _⟩ := hL_in_Q u0 hu0q
    let u0' : ({⟨w, hwQ⟩}ᶜ : Set Q) := ⟨⟨u0.1, hu0Q⟩, fun h => u0.2 (congr_arg Subtype.val h)⟩
    have hu0'y : u0' ≠ y := fun h => hL.notMem ((show u0 = q.1 from congr_arg embQ h) ▸ hu0q)
    have hL_comp : L = cutCompOf ((ind G Q).induce {⟨w, hwQ⟩}ᶜ) y ⟨u0', hu0'y⟩ := by
      ext z; simp only [L, mem_filter, mem_univ, true_and, mem_cutCompOf]
      constructor
      · intro hz
        have hzy : z ≠ y := fun h => hL.notMem ((show embQ z = q.1 from congr_arg embQ h) ▸ hz)
        refine ⟨hzy, ?_⟩
        obtain ⟨r⟩ := hL.connected ⟨u0, hu0q⟩ ⟨embQ z, hz⟩
        have hwalk : ∀ {s t : q.2} (r' : (ind (G.induce {w}ᶜ) q.2).Walk s t)
            (hs : ∃ a : ({⟨w, hwQ⟩}ᶜ : Set Q), embQ a = s.1 ∧ a ≠ y)
            (ht : ∃ b : ({⟨w, hwQ⟩}ᶜ : Set Q), embQ b = t.1 ∧ b ≠ y),
            ((ind G Q).induce {⟨w, hwQ⟩}ᶜ).induce {y}ᶜ |>.Reachable ⟨hs.choose, hs.choose_spec.2⟩ ⟨ht.choose, ht.choose_spec.2⟩ := by
          intro s t r'
          induction r' with
          | nil =>
            intro hs ht
            have heq : hs.choose = ht.choose := embQ.injective (hs.choose_spec.1.trans ht.choose_spec.1.symm)
            have : (⟨hs.choose, hs.choose_spec.2⟩ : ({y}ᶜ : Set ({⟨w, hwQ⟩}ᶜ : Set Q))) =
                ⟨ht.choose, ht.choose_spec.2⟩ := Subtype.ext heq
            rw [this]
          | @cons s' t' d' hst r'' ih =>
            intro hs hd
            obtain ⟨htQ, _⟩ := hL_in_Q t'.1 t'.2
            let bt : ({⟨w, hwQ⟩}ᶜ : Set Q) := ⟨⟨t'.1.1, htQ⟩, fun h => t'.1.2 (congr_arg Subtype.val h)⟩
            have hbt_ne : bt ≠ y := fun h => hL.notMem ((show t'.1 = q.1 from congr_arg embQ h) ▸ t'.2)
            have ht' : ∃ b : ({⟨w, hwQ⟩}ᶜ : Set Q), embQ b = t'.1 ∧ b ≠ y := ⟨bt, rfl, hbt_ne⟩
            have hadj : (((ind G Q).induce {⟨w, hwQ⟩}ᶜ).induce {y}ᶜ).Adj
                ⟨hs.choose, hs.choose_spec.2⟩ ⟨ht'.choose, ht'.choose_spec.2⟩ := by
              change G.Adj hs.choose.1.1 ht'.choose.1.1
              have h1 : hs.choose.1.1 = s'.1.1 := congr_arg Subtype.val hs.choose_spec.1
              have h2 : ht'.choose.1.1 = t'.1.1 := congr_arg Subtype.val ht'.choose_spec.1
              rw [h1, h2]; exact hst
            exact hadj.reachable.trans (ih ht' hd)
        have hs0 : ∃ a : ({⟨w, hwQ⟩}ᶜ : Set Q), embQ a = u0 ∧ a ≠ y := ⟨u0', rfl, hu0'y⟩
        have ht0 : ∃ b : ({⟨w, hwQ⟩}ᶜ : Set Q), embQ b = embQ z ∧ b ≠ y := ⟨z, rfl, hzy⟩
        have hr' := hwalk r hs0 ht0
        have h1 : (⟨u0', hu0'y⟩ : ({y}ᶜ : Set ({⟨w, hwQ⟩}ᶜ : Set Q))) = ⟨hs0.choose, hs0.choose_spec.2⟩ :=
          Subtype.ext (embQ.injective hs0.choose_spec.1.symm)
        have h2 : (⟨z, hzy⟩ : ({y}ᶜ : Set ({⟨w, hwQ⟩}ᶜ : Set Q))) = ⟨ht0.choose, ht0.choose_spec.2⟩ :=
          Subtype.ext (embQ.injective ht0.choose_spec.1.symm)
        rw [h1, h2]; exact hr'
      · rintro ⟨hzy, ⟨r⟩⟩
        have hstay : ∀ {s t : ({y}ᶜ : Set ({⟨w, hwQ⟩}ᶜ : Set Q))}
            (r' : (((ind G Q).induce {⟨w, hwQ⟩}ᶜ).induce {y}ᶜ).Walk s t),
            embQ s.1 ∈ q.2 → embQ t.1 ∈ q.2 := by
          intro s t r'
          induction r' with
          | nil => intro hs; exact hs
          | @cons s' t' d' hst r'' ih =>
            intro hs
            have hty : embQ t'.1 ≠ q.1 := fun h => t'.2 (embQ.injective h)
            exact ih (hL.closed_adj hs hty hst)
        exact hstay r hu0q
    refine ⟨(y, L), ?_, Prod.ext rfl hLmap⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨?_, ⟨⟨u0', hu0'y⟩, hL_comp⟩, by have := Finset.card_map embQ (s := L); rw [hLmap] at this; omega,
      fun z hz heq => (hL_in_Q (embQ z) (hLmap ▸ Finset.mem_map.mpr ⟨z, hz, rfl⟩)).2
        (congr_arg Subtype.val heq),
      (hemb_is2 _).mpr (by rw [hmap_ins]; exact hL2), ?_⟩
    · intro hyc₁ hconnQ
      -- If `y ≠ c₁` and `(Q - w) - y` is connected, then `(G - w) - q.1` is connected (contradicting `hL.1`)!
      apply hL.1
      have hc₁_ne : (⟨c₁, hwc₁.symm⟩ : ({w}ᶜ : Set V)) ≠ q.1 :=
        fun h => hyc₁ (Subtype.ext (congr_arg Subtype.val h).symm)
      have : Nonempty ({q.1}ᶜ : Set ({w}ᶜ : Set V)) := ⟨⟨⟨c₁, hwc₁.symm⟩, hc₁_ne⟩⟩
      refine SimpleGraph.Connected.mk fun a b => ?_
      have hto : ∀ x : ({q.1}ᶜ : Set ({w}ᶜ : Set V)),
          ((G.induce {w}ᶜ).induce {q.1}ᶜ).Reachable x ⟨⟨c₁, hwc₁.symm⟩, hc₁_ne⟩ := by
        intro x
        by_cases hxK : x.1.1 ∈ K₁
        · obtain ⟨r⟩ := hB₁2.2.1 ⟨x.1.1, Finset.mem_insert_of_mem hxK⟩ ⟨c₁, Finset.mem_insert_self c₁ K₁⟩
          let inc : ind G (insert c₁ K₁) →g (G.induce {w}ᶜ).induce {q.1}ᶜ :=
            ⟨fun t => ⟨⟨t.1, by
              rcases Finset.mem_insert.mp t.2 with htc | htK
              · exact fun h => hwc₁ (h.symm.trans htc)
              · exact fun h => hwNotK (h ▸ htK)⟩,
              fun h => by
                have heq : t.1 = q.1.1 := congr_arg Subtype.val h
                rcases Finset.mem_insert.mp t.2 with ht | ht
                · exact hc₁_ne (Subtype.ext (ht.symm.trans heq))
                · exact (Finset.mem_sdiff.mp hyQ).2 (heq ▸ ht)⟩, fun h => h⟩
          exact ⟨r.map inc⟩
        · have hxQ : x.1.1 ∈ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxK⟩
          let x' : ({⟨w, hwQ⟩}ᶜ : Set Q) := ⟨⟨x.1.1, hxQ⟩, fun h => x.1.2 (congr_arg Subtype.val h)⟩
          let c₁' : ({⟨w, hwQ⟩}ᶜ : Set Q) := ⟨⟨c₁, hc₁Q⟩, fun h => hwc₁ (congr_arg Subtype.val h).symm⟩
          have hx'y : x' ≠ y := fun h => x.2 (congr_arg embQ h)
          have hc₁'y : c₁' ≠ y := fun h => hyc₁ (congr_arg Subtype.val h).symm
          obtain ⟨r⟩ := hconnQ ⟨x', hx'y⟩ ⟨c₁', hc₁'y⟩
          let inc : (((ind G Q).induce {⟨w, hwQ⟩}ᶜ).induce {y}ᶜ) →g (G.induce {w}ᶜ).induce {q.1}ᶜ :=
            ⟨fun t => ⟨embQ t.1, fun h => t.2 (embQ.injective h)⟩, fun h => h⟩
          exact ⟨r.map inc⟩
      exact (hto a).trans (hto b).symm
    · have hroot : RootedIso (ind ((ind G Q).induce {⟨w, hwQ⟩}ᶜ) (insert y L))
          ⟨y, Finset.mem_insert_self _ _⟩
          (ind (G.induce {w}ᶜ) (insert q.1 q.2)) ⟨q.1, Finset.mem_insert_self _ _⟩ := by
        refine ⟨(embIso (insert y L)).trans (indIsoOfEq _ hmap_ins), ?_⟩
        ext; rfl
      exact hroot.trans hLR

/-- **Bondy's Theorem (1969)**: Every finite connected separable graph with minimum degree
at least `2` is reconstructible from its deck of vertex-deleted subgraphs. -/
theorem bondy_1969 {V W : Type*} [Fintype V] [Fintype W]
    (hcard : 3 ≤ Fintype.card V)
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hconnG : G.Connected) (hdegG : ∀ v : V, 2 ≤ G.degree v)
    (hcutG : ∃ c : V, ¬ (G.induce {c}ᶜ).Connected)
    (hhyp : Hypomorphic G H) :
    Nonempty (G ≃g H) := by
  obtain ⟨σ, hcards⟩ := hhyp
  have hVeq : Fintype.card V = Fintype.card W := Fintype.card_congr σ
  have hdegEq := degree_eq_of_hypomorphic hcard σ hcards
  have hdegH : ∀ w : W, 2 ≤ H.degree w := fun w => by
    have := hdegEq (σ.symm w); rw [σ.apply_symm_apply] at this; rw [← this]; exact hdegG _
  have hconnH := connected_of_hypomorphic hcard hconnG (fun v => by have := hdegG v; omega) σ hcards
  have hcutH := exists_cutVertex_of_hypomorphic σ hcards hcutG
  have hk_eq : minCutCompSize G = minCutCompSize H :=
    minCutCompSize_eq_of_hypomorphic (by omega) σ hcards hcutG
  set k := minCutCompSize G
  obtain ⟨⟨cG0, KG0, hKG0, hKG0card⟩, hminG⟩ := minCutCompSize_spec (by omega) hcutG
  obtain ⟨⟨cH0, KH0, hKH0, hKH0card⟩, hminH⟩ := minCutCompSize_spec (by omega) hcutH
  change KG0.card = k at hKG0card
  change ∀ c K, IsCutComp G c K → k ≤ K.card at hminG
  rw [← hk_eq] at hKH0card hminH
  have hk2 : 2 ≤ k := hKG0card ▸ two_le_card_of_isCutComp hdegG hKG0
  have hk_lt_V : k + 1 < Fintype.card V := by
    obtain ⟨K', hK', hdisj⟩ := hKG0.exists_other
    have hK'ge := hminG cG0 K' hK'
    have hc1 : (insert cG0 KG0).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hKG0.notMem, hKG0card]
    have hdisj2 : Disjoint (insert cG0 KG0) K' :=
      Finset.disjoint_insert_left.mpr ⟨hK'.notMem, hdisj⟩
    have hle := Finset.card_le_univ (insert cG0 KG0 ∪ K')
    rw [Finset.card_union_of_disjoint hdisj2, hc1] at hle
    omega
  -- Minimum end-block sets `EB_G`, `EB_H` and GOOD vertex sets `Good_G`, `Good_H`.
  let EB_G : Finset (V × Finset V) :=
    Finset.univ.filter fun p => IsCutComp G p.1 p.2 ∧ p.2.card = k
  let EB_H : Finset (W × Finset W) :=
    Finset.univ.filter fun p => IsCutComp H p.1 p.2 ∧ p.2.card = k
  let Good_G : Finset V := Finset.univ.filter fun u => IsGoodCard G k u
  let Good_H : Finset W := Finset.univ.filter fun w => IsGoodCard H k w
  have hGood_iff_G : ∀ u : V, u ∈ Good_G ↔ ∃ p ∈ EB_G, u ∈ p.2 := by
    intro u
    simp only [Good_G, EB_G, mem_filter, mem_univ, true_and, Prod.exists, and_assoc]
    exact isGoodCard_iff hconnG hdegG hcutG u
  have hGood_iff_H : ∀ w : W, w ∈ Good_H ↔ ∃ p ∈ EB_H, w ∈ p.2 := by
    intro w
    simp only [Good_H, EB_H, mem_filter, mem_univ, true_and, Prod.exists, and_assoc]
    have := isGoodCard_iff hconnH hdegH hcutH w
    rwa [← hk_eq] at this
  have hGood_σ : ∀ u : V, u ∈ Good_G ↔ σ u ∈ Good_H := by
    intro u
    simp only [Good_G, Good_H, mem_filter, mem_univ, true_and]
    exact isGoodCard_iff_of_hypomorphic σ hcards hcutG k hk_lt_V u
  -- Partition `Good_G` by `EB_G` (pairwise disjoint size-`k` sets!):
  have hGood_card_G : Good_G.card = EB_G.card * k := by
    have hdisj : Set.PairwiseDisjoint (EB_G : Set (V × Finset V)) Prod.snd := by
      intro p₁ hp₁ p₂ hp₂ hne
      rcases (Finset.mem_filter.mp hp₁).2 with ⟨h1, hc1⟩
      rcases (Finset.mem_filter.mp hp₂).2 with ⟨h2, hc2⟩
      exact minCutComp_disjoint hconnG hdegG h1 h2
        (fun c' K' h' => hc1.symm ▸ hminG c' K' h')
        (fun c' K' h' => hc2.symm ▸ hminG c' K' h') hne
    have hbiU : Good_G = EB_G.biUnion Prod.snd := by
      ext u; simp only [hGood_iff_G, mem_biUnion]
    rw [hbiU, Finset.card_biUnion hdisj]
    have hconst : ∀ p ∈ EB_G, p.2.card = k := fun p hp => (Finset.mem_filter.mp hp).2.2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hGood_card_H : Good_H.card = EB_H.card * k := by
    have hdisj : Set.PairwiseDisjoint (EB_H : Set (W × Finset W)) Prod.snd := by
      intro p₁ hp₁ p₂ hp₂ hne
      rcases (Finset.mem_filter.mp hp₁).2 with ⟨h1, hc1⟩
      rcases (Finset.mem_filter.mp hp₂).2 with ⟨h2, hc2⟩
      exact minCutComp_disjoint hconnH hdegH h1 h2
        (fun c' K' h' => hc1.symm ▸ hminH c' K' h')
        (fun c' K' h' => hc2.symm ▸ hminH c' K' h') hne
    have hbiU : Good_H = EB_H.biUnion Prod.snd := by
      ext w; simp only [hGood_iff_H, mem_biUnion]
    rw [hbiU, Finset.card_biUnion hdisj]
    have hconst : ∀ p ∈ EB_H, p.2.card = k := fun p hp => (Finset.mem_filter.mp hp).2.2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hGood_card_eq : Good_G.card = Good_H.card := by
    refine Finset.card_bij (fun u _ => σ u) ?_ ?_ ?_
    · intro u hu; exact (hGood_σ u).mp hu
    · intro u₁ _ u₂ _ h; exact σ.injective h
    · intro w hw; exact ⟨σ.symm w, (hGood_σ (σ.symm w)).mpr (by simpa using hw), σ.apply_symm_apply w⟩
  have ht_eq : EB_G.card = EB_H.card :=
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (hGood_card_G.symm.trans (hGood_card_eq.trans hGood_card_H))
  have ht_pos : 1 ≤ EB_G.card := Finset.card_pos.mpr
    ⟨(cG0, KG0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKG0, hKG0card⟩⟩
  -- Pick a GOOD vertex `u0 ∈ KG0`, its matched GOOD vertex `σ u0 ∈ KH1` of `(cH1, KH1)`!
  obtain ⟨u0, hu0⟩ := hKG0.nonempty
  have hu0_good : u0 ∈ Good_G := (hGood_iff_G u0).mpr
    ⟨(cG0, KG0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKG0, hKG0card⟩, hu0⟩
  obtain ⟨⟨cH1, KH1⟩, hEBH1, hσu0_KH1⟩ := (hGood_iff_H (σ u0)).mp ((hGood_σ u0).mp hu0_good)
  rcases (Finset.mem_filter.mp hEBH1).2 with ⟨hKH1, hKH1card⟩
  obtain ⟨fu0⟩ := hcards u0
  -- We ALREADY have the rooted base isomorphism `(G - KG0, cG0) ≃ (H - KH1, cH1)`!
  have hQ_iso := rooted_base_iso_of_good hconnG hdegG hconnH hdegH hminG hminH
    hKG0 hKG0card hu0 hKH1 hKH1card hσu0_KH1 fu0
  -- Obtain a representative `R : SimpleGraph (Fin (k + 1))` of `(insert cG0 KG0, cG0)`!
  have hB0card : Fintype.card ↥(insert cG0 KG0) = k + 1 := by
    rw [Fintype.card_coe, Finset.card_insert_of_notMem hKG0.notMem, hKG0card]
  obtain ⟨R, hR0⟩ := exists_rooted_rep (ind G (insert cG0 KG0)) ⟨cG0, Finset.mem_insert_self _ _⟩ hB0card
  -- It suffices to prove `RootedIso (ind H (insert cH1 KH1)) ⟨cH1, _⟩ R 0`, then glue!
  suffices hRH1 : RootedIso (ind H (insert cH1 KH1)) ⟨cH1, Finset.mem_insert_self _ _⟩ R 0 by
    exact glue_iso hKG0 hKH1 (hR0.trans hRH1.symm) hQ_iso
  by_cases ht2 : 2 ≤ EB_G.card
  · -- CASE 1: `t ≥ 2`! Sum `cntEndBlock (G - u) k R` over all GOOD `u`!
    have hsum_good_G : (∑ u ∈ Good_G, cntEndBlock (G.induce {u}ᶜ) k R) + k * cntEndBlock G k R =
        EB_G.card * k * cntEndBlock G k R := by
      have hdisj : Set.PairwiseDisjoint (EB_G : Set (V × Finset V)) Prod.snd := by
        intro p₁ hp₁ p₂ hp₂ hne
        rcases (Finset.mem_filter.mp hp₁).2 with ⟨h1, hc1⟩
        rcases (Finset.mem_filter.mp hp₂).2 with ⟨h2, hc2⟩
        exact minCutComp_disjoint hconnG hdegG h1 h2
          (fun c' K' h' => hc1.symm ▸ hminG c' K' h')
          (fun c' K' h' => hc2.symm ▸ hminG c' K' h') hne
      have hbiU : Good_G = EB_G.biUnion Prod.snd := by ext u; simp only [hGood_iff_G, mem_biUnion]
      -- Expand directly via `sum_biUnion`:
      have hsum_eq : ∑ p ∈ EB_G, ∑ u ∈ p.2,
          (cntEndBlock (G.induce {u}ᶜ) k R +
            if RootedIso (ind G (insert p.1 p.2)) ⟨p.1, Finset.mem_insert_self p.1 p.2⟩ R 0 then 1 else 0) =
          ∑ p ∈ EB_G, ∑ _u ∈ p.2, cntEndBlock G k R := by
        refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun u hu => ?_
        rcases (Finset.mem_filter.mp hp).2 with ⟨hKp, hKpcard⟩
        exact cntEndBlock_del_good hconnG hdegG hminG hKp hKpcard hu R
      have hlhs : ∑ p ∈ EB_G, ∑ u ∈ p.2,
          (cntEndBlock (G.induce {u}ᶜ) k R +
            if RootedIso (ind G (insert p.1 p.2)) ⟨p.1, Finset.mem_insert_self p.1 p.2⟩ R 0 then 1 else 0) =
          (∑ u ∈ Good_G, cntEndBlock (G.induce {u}ᶜ) k R) + k * cntEndBlock G k R := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        rw [← Finset.sum_biUnion hdisj, ← hbiU]
        congr 1
        have hconst : ∀ p ∈ EB_G, p.2.card * (if RootedIso (ind G (insert p.1 p.2))
            ⟨p.1, Finset.mem_insert_self p.1 p.2⟩ R 0 then 1 else 0) =
            k * (if RootedIso (ind G (insert p.1 p.2))
            ⟨p.1, Finset.mem_insert_self p.1 p.2⟩ R 0 then 1 else 0) := by
          intro p hp; rw [(Finset.mem_filter.mp hp).2.2]
        rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id]
        congr 1
        unfold cntEndBlock
        congr 1; ext p
        simp only [EB_G, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨hKp, hKpcard⟩, hRp⟩
          have h2 := (minCutComp_endBlock hconnG hdegG hKp
            (fun c' K' h' => hKpcard.symm ▸ hminG c' K' h')).1
          exact ⟨hKp, hKpcard, h2, hRp⟩
        · rintro ⟨hKp, hKpcard, _, hRp⟩
          exact ⟨⟨hKp, hKpcard⟩, hRp⟩
      have hrhs : ∑ p ∈ EB_G, ∑ _u ∈ p.2, cntEndBlock G k R = EB_G.card * k * cntEndBlock G k R := by
        have hinner : ∀ p ∈ EB_G, ∑ _u ∈ p.2, cntEndBlock G k R = k * cntEndBlock G k R := by
          intro p hp
          rw [Finset.sum_const, smul_eq_mul, (Finset.mem_filter.mp hp).2.2]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_assoc]
      omega
    have hsum_good_H : (∑ w ∈ Good_H, cntEndBlock (H.induce {w}ᶜ) k R) + k * cntEndBlock H k R =
        EB_H.card * k * cntEndBlock H k R := by
      have hdisj : Set.PairwiseDisjoint (EB_H : Set (W × Finset W)) Prod.snd := by
        intro p₁ hp₁ p₂ hp₂ hne
        rcases (Finset.mem_filter.mp hp₁).2 with ⟨h1, hc1⟩
        rcases (Finset.mem_filter.mp hp₂).2 with ⟨h2, hc2⟩
        exact minCutComp_disjoint hconnH hdegH h1 h2
          (fun c' K' h' => hc1.symm ▸ hminH c' K' h')
          (fun c' K' h' => hc2.symm ▸ hminH c' K' h') hne
      have hbiU : Good_H = EB_H.biUnion Prod.snd := by ext w; simp only [hGood_iff_H, mem_biUnion]
      have hsum_eq : ∑ p ∈ EB_H, ∑ w ∈ p.2,
          (cntEndBlock (H.induce {w}ᶜ) k R +
            if RootedIso (ind H (insert p.1 p.2)) ⟨p.1, Finset.mem_insert_self p.1 p.2⟩ R 0 then 1 else 0) =
          ∑ p ∈ EB_H, ∑ _w ∈ p.2, cntEndBlock H k R := by
        refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun w hw => ?_
        rcases (Finset.mem_filter.mp hp).2 with ⟨hKp, hKpcard⟩
        exact cntEndBlock_del_good hconnH hdegH hminH hKp hKpcard hw R
      have hlhs : ∑ p ∈ EB_H, ∑ w ∈ p.2,
          (cntEndBlock (H.induce {w}ᶜ) k R +
            if RootedIso (ind H (insert p.1 p.2)) ⟨p.1, Finset.mem_insert_self p.1 p.2⟩ R 0 then 1 else 0) =
          (∑ w ∈ Good_H, cntEndBlock (H.induce {w}ᶜ) k R) + k * cntEndBlock H k R := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        rw [← Finset.sum_biUnion hdisj, ← hbiU]
        congr 1
        have hconst : ∀ p ∈ EB_H, p.2.card * (if RootedIso (ind H (insert p.1 p.2))
            ⟨p.1, Finset.mem_insert_self p.1 p.2⟩ R 0 then 1 else 0) =
            k * (if RootedIso (ind H (insert p.1 p.2))
            ⟨p.1, Finset.mem_insert_self p.1 p.2⟩ R 0 then 1 else 0) := by
          intro p hp; rw [(Finset.mem_filter.mp hp).2.2]
        rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id]
        congr 1
        unfold cntEndBlock
        congr 1; ext p
        simp only [EB_H, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨hKp, hKpcard⟩, hRp⟩
          have h2 := (minCutComp_endBlock hconnH hdegH hKp
            (fun c' K' h' => hKpcard.symm ▸ hminH c' K' h')).1
          exact ⟨hKp, hKpcard, h2, hRp⟩
        · rintro ⟨hKp, hKpcard, _, hRp⟩
          exact ⟨⟨hKp, hKpcard⟩, hRp⟩
      have hrhs : ∑ p ∈ EB_H, ∑ _w ∈ p.2, cntEndBlock H k R = EB_H.card * k * cntEndBlock H k R := by
        have hinner : ∀ p ∈ EB_H, ∑ _w ∈ p.2, cntEndBlock H k R = k * cntEndBlock H k R := by
          intro p hp
          rw [Finset.sum_const, smul_eq_mul, (Finset.mem_filter.mp hp).2.2]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_assoc]
      omega
    have hsum_deck : ∑ u ∈ Good_G, cntEndBlock (G.induce {u}ᶜ) k R =
        ∑ w ∈ Good_H, cntEndBlock (H.induce {w}ᶜ) k R := by
      refine Finset.sum_bij (fun u _ => σ u) ?_ ?_ ?_ ?_
      · intro u hu; exact (hGood_σ u).mp hu
      · intro u₁ _ u₂ _ h; exact σ.injective h
      · intro w hw; exact ⟨σ.symm w, (hGood_σ (σ.symm w)).mpr (by simpa using hw), σ.apply_symm_apply w⟩
      · intro u _
        obtain ⟨fu⟩ := hcards u
        exact cntEndBlock_eq_of_iso fu k R
    have hcnt_eq : cntEndBlock G k R = cntEndBlock H k R := by
      have hmul : (EB_G.card - 1) * k * cntEndBlock G k R = (EB_G.card - 1) * k * cntEndBlock H k R := by
        have h1 : (EB_G.card - 1) * k * cntEndBlock G k R =
            EB_G.card * k * cntEndBlock G k R - k * cntEndBlock G k R := by
          rw [Nat.sub_mul, Nat.sub_mul, one_mul]
        have h2 : (EB_G.card - 1) * k * cntEndBlock H k R =
            EB_H.card * k * cntEndBlock H k R - k * cntEndBlock H k R := by
          rw [← ht_eq, Nat.sub_mul, Nat.sub_mul, one_mul]
        omega
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (by omega)) hmul
    -- Now compare the matched GOOD card `G - u0 ≃g H - σ u0`!
    have hdelG := cntEndBlock_del_good hconnG hdegG hminG hKG0 hKG0card hu0 R
    have hdelH := cntEndBlock_del_good hconnH hdegH hminH hKH1 hKH1card hσu0_KH1 R
    have hdelEq : cntEndBlock (G.induce {u0}ᶜ) k R = cntEndBlock (H.induce {σ u0}ᶜ) k R :=
      cntEndBlock_eq_of_iso fu0 k R
    rw [if_pos hR0] at hdelG
    by_contra hnotR
    rw [if_neg hnotR] at hdelH
    omega
  · -- CASE 2: `t = 1`! Unique minimum end-block `(cG0, KG0)` in `G` and `(cH1, KH1)` in `H`!
    have htG1 : EB_G.card = 1 := by omega
    have htH1 : EB_H.card = 1 := by omega
    have huniqG : ∀ c' K', IsCutComp G c' K' → K'.card = k → c' = cG0 ∧ K' = KG0 := by
      intro c' K' hK' hK'c
      have h1 : (c', K') ∈ EB_G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK', hK'c⟩
      have h0 : (cG0, KG0) ∈ EB_G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKG0, hKG0card⟩
      have heq := Finset.card_le_one.mp (le_of_eq htG1) _ h1 _ h0
      exact ⟨congr_arg Prod.fst heq, congr_arg Prod.snd heq⟩
    have huniqH : ∀ c' K', IsCutComp H c' K' → K'.card = k → c' = cH1 ∧ K' = KH1 := by
      intro c' K' hK' hK'c
      have h1 : (c', K') ∈ EB_H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK', hK'c⟩
      have h0 : (cH1, KH1) ∈ EB_H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKH1, hKH1card⟩
      have heq := Finset.card_le_one.mp (le_of_eq htH1) _ h1 _ h0
      exact ⟨congr_arg Prod.fst heq, congr_arg Prod.snd heq⟩
    obtain ⟨hQG_conn, hQG_card2, hconn_iff_G, hdel_G⟩ :=
      cntEndBlock_del_nonGoodConn_unique hconnG hdegG hminG hKG0 hKG0card huniqG
    obtain ⟨hQH_conn, _, hconn_iff_H, hdel_H⟩ :=
      cntEndBlock_del_nonGoodConn_unique hconnH hdegH hminH hKH1 hKH1card huniqH
    let QG := Finset.univ \ KG0
    let QH := Finset.univ \ KH1
    have hcG_Q : cG0 ∈ QG := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hKG0.notMem⟩
    have hcH_Q : cH1 ∈ QH := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hKH1.notMem⟩
    -- Non-GOOD connected cards:
    let NGG : Finset V := Finset.univ.filter fun w => (G.induce {w}ᶜ).Connected ∧ ¬ IsGoodCard G k w
    let NGH : Finset W := Finset.univ.filter fun w => (H.induce {w}ᶜ).Connected ∧ ¬ IsGoodCard H k w
    have hNGG_eq : ∀ w : V, w ∈ NGG ↔ (G.induce {w}ᶜ).Connected ∧ w ∉ KG0 := by
      intro w
      simp only [NGG, mem_filter, mem_univ, true_and]
      refine and_congr_right fun _ => not_congr ?_
      rw [isGoodCard_iff hconnG hdegG hcutG w]
      constructor
      · rintro ⟨c', K', hK', hK'c, hwK'⟩
        have := (huniqG c' K' hK' hK'c).2
        exact this ▸ hwK'
      · intro hw; exact ⟨cG0, KG0, hKG0, hKG0card, hw⟩
    have hNGH_eq : ∀ w : W, w ∈ NGH ↔ (H.induce {w}ᶜ).Connected ∧ w ∉ KH1 := by
      intro w
      simp only [NGH, mem_filter, mem_univ, true_and]
      refine and_congr_right fun _ => not_congr ?_
      have hiff := isGoodCard_iff hconnH hdegH hcutH w
      rw [← hk_eq] at hiff
      rw [hiff]
      constructor
      · rintro ⟨c', K', hK', hK'c, hwK'⟩
        have := (huniqH c' K' hK' hK'c).2
        exact this ▸ hwK'
      · intro hw; exact ⟨cH1, KH1, hKH1, hKH1card, hw⟩
    -- Deck invariance of `∑_{w ∈ NGG} cntEndBlock (G - w) k R`!
    have hNG_σ : ∀ w : V, w ∈ NGG ↔ σ w ∈ NGH := by
      intro w
      simp only [NGG, NGH, mem_filter, mem_univ, true_and]
      obtain ⟨fw⟩ := hcards w
      exact and_congr
        ⟨fun h => h.map fw.toHom fw.surjective, fun h => h.map fw.symm.toHom fw.symm.surjective⟩
        (not_congr (isGoodCard_iff_of_hypomorphic σ hcards hcutG k hk_lt_V w))
    have hsum_NG_deck : ∑ w ∈ NGG, cntEndBlock (G.induce {w}ᶜ) k R =
        ∑ w ∈ NGH, cntEndBlock (H.induce {w}ᶜ) k R := by
      refine Finset.sum_bij (fun w _ => σ w) ?_ ?_ ?_ ?_
      · intro w hw; exact (hNG_σ w).mp hw
      · intro w₁ _ w₂ _ h; exact σ.injective h
      · intro w hw; exact ⟨σ.symm w, (hNG_σ (σ.symm w)).mpr (by simpa using hw), σ.apply_symm_apply w⟩
      · intro w _; obtain ⟨fw⟩ := hcards w; exact cntEndBlock_eq_of_iso fw k R
    -- Express both sums over `QG` and `QH`!
    let QG_nc : Finset QG := Finset.univ.filter fun x : QG =>
      x ≠ ⟨cG0, hcG_Q⟩ ∧ ((ind G QG).induce {x}ᶜ).Connected
    let QH_nc : Finset QH := Finset.univ.filter fun x : QH =>
      x ≠ ⟨cH1, hcH_Q⟩ ∧ ((ind H QH).induce {x}ᶜ).Connected
    have hsum_G_split : ∑ w ∈ NGG, cntEndBlock (G.induce {w}ᶜ) k R =
        QG_nc.card * 1 + ∑ x ∈ QG_nc, cntExtra (ind G QG) ⟨cG0, hcG_Q⟩ x k R := by
      have hbij_sum : ∑ w ∈ NGG, cntEndBlock (G.induce {w}ᶜ) k R =
          ∑ x ∈ QG_nc, (1 + cntExtra (ind G QG) ⟨cG0, hcG_Q⟩ x k R) := by
        symm
        refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
        · intro x hx
          rcases (Finset.mem_filter.mp hx).2 with ⟨hxne, hxconn⟩
          rw [hNGG_eq, hconn_iff_G]
          exact ⟨x.2, fun h => hxne (Subtype.ext h), hxconn⟩
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro w hw
          obtain ⟨hwQ, hwc, hQw⟩ := (hconn_iff_G w).mp ((hNGG_eq w).mp hw)
          exact ⟨⟨w, hwQ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hwc (congr_arg Subtype.val h), hQw⟩, rfl⟩
        · intro x hx
          rcases (Finset.mem_filter.mp hx).2 with ⟨hxne, hxconn⟩
          have h1 := hdel_G x.1 x.2 (fun h => hxne (Subtype.ext h)) hxconn R
          rw [if_pos hR0] at h1
          exact h1.symm
      rw [hbij_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hsum_H_split : ∑ w ∈ NGH, cntEndBlock (H.induce {w}ᶜ) k R =
        QH_nc.card * (if RootedIso (ind H (insert cH1 KH1)) ⟨cH1, Finset.mem_insert_self _ _⟩ R 0 then 1 else 0) +
        ∑ x ∈ QH_nc, cntExtra (ind H QH) ⟨cH1, hcH_Q⟩ x k R := by
      have hbij_sum : ∑ w ∈ NGH, cntEndBlock (H.induce {w}ᶜ) k R =
          ∑ x ∈ QH_nc, ((if RootedIso (ind H (insert cH1 KH1)) ⟨cH1, Finset.mem_insert_self _ _⟩ R 0 then 1 else 0) +
            cntExtra (ind H QH) ⟨cH1, hcH_Q⟩ x k R) := by
        symm
        refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
        · intro x hx
          rcases (Finset.mem_filter.mp hx).2 with ⟨hxne, hxconn⟩
          rw [hNGH_eq, hconn_iff_H]
          exact ⟨x.2, fun h => hxne (Subtype.ext h), hxconn⟩
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro w hw
          obtain ⟨hwQ, hwc, hQw⟩ := (hconn_iff_H w).mp ((hNGH_eq w).mp hw)
          exact ⟨⟨w, hwQ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hwc (congr_arg Subtype.val h), hQw⟩, rfl⟩
        · intro x hx
          rcases (Finset.mem_filter.mp hx).2 with ⟨hxne, hxconn⟩
          exact (hdel_H x.1 x.2 (fun h => hxne (Subtype.ext h)) hxconn R).symm
      rw [hbij_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    -- Use `hQ_iso : RootedIso (ind G QG) ⟨cG0, _⟩ (ind H QH) ⟨cH1, _⟩` to equate `QG_nc.card` and the `cntExtra` sums!
    obtain ⟨fQ, hfQ⟩ := hQ_iso
    have hQnc_iff : ∀ x : QG, x ∈ QG_nc ↔ fQ x ∈ QH_nc := by
      intro x
      simp only [QG_nc, QH_nc, mem_filter, mem_univ, true_and]
      let delQ : (ind G QG).induce {x}ᶜ ≃g (ind H QH).induce {fQ x}ᶜ :=
        { toEquiv := Equiv.subtypeEquiv fQ.toEquiv fun z => by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            exact not_congr fQ.injective.eq_iff.symm
          map_rel_iff' := fun {a b} => fQ.map_rel_iff }
      exact and_congr
        ⟨fun h heq => h (fQ.injective (heq.trans hfQ.symm)), fun h heq => h (by rw [heq, hfQ])⟩
        ⟨fun h => h.map delQ.toHom delQ.surjective, fun h => h.map delQ.symm.toHom delQ.symm.surjective⟩
    have hQnc_card_eq : QG_nc.card = QH_nc.card := by
      refine Finset.card_bij (fun x _ => fQ x) ?_ ?_ ?_
      · intro x hx; exact (hQnc_iff x).mp hx
      · intro x₁ _ x₂ _ h; exact fQ.injective h
      · intro y hy; exact ⟨fQ.symm y, (hQnc_iff (fQ.symm y)).mpr (by simpa using hy), fQ.apply_symm_apply y⟩
    have hExtra_sum_eq : ∑ x ∈ QG_nc, cntExtra (ind G QG) ⟨cG0, hcG_Q⟩ x k R =
        ∑ y ∈ QH_nc, cntExtra (ind H QH) ⟨cH1, hcH_Q⟩ y k R := by
      refine Finset.sum_bij (fun x _ => fQ x) ?_ ?_ ?_ ?_
      · intro x hx; exact (hQnc_iff x).mp hx
      · intro x₁ _ x₂ _ h; exact fQ.injective h
      · intro y hy; exact ⟨fQ.symm y, (hQnc_iff (fQ.symm y)).mpr (by simpa using hy), fQ.apply_symm_apply y⟩
      · intro x _; exact cntExtra_eq_of_rootedIso fQ hfQ x k R
    -- `QG_nc` is nonempty by `exists_nonCutVertex_ne` on `ind G QG`!
    have hQnc_pos : 0 < QG_nc.card := by
      obtain ⟨v, hvne, hvconn⟩ := exists_nonCutVertex_ne (ind G QG) hQG_conn
        (by simpa using hQG_card2) ⟨cG0, hcG_Q⟩
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvne, hvconn⟩⟩
    by_contra hnotR
    rw [if_neg hnotR, mul_zero, zero_add] at hsum_H_split
    omega

end OMA.P_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R1_H1

theorem OMA.solution :
    OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R1.H1 := by
  classical
  intro V W _ _ hV7 G H d hd2 _ hconn _ hhyp hall _ _ _ _ _ hcut
  have hdeg2 : ∀ v : V, 2 ≤ G.degree v := fun v => by
    rcases hall v with h | h <;> omega
  exact OMA.P_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R1_H1.bondy_1969
    (by omega) G H hconn hdeg2 hcut hhyp
