import OMAReductions.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1_H2_R2

-- Step opg-cycle-double-covers-containing-predefined-2-regular-subgraphs.R1.H2.R2.H1: hypothesis H1 of reduction opg-cycle-double-covers-containing-predefined-2-regular-subgraphs.R1.H2.R2
-- Credit: @csjune

namespace CDC6Proof

open Classical
open SimpleGraph Finset
open OMA.S_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs

section CycleBuilder

private def nextIdx {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩

private def prevIdx {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + k - 1) % k, Nat.mod_lt _ hk⟩

private lemma nextIdx_prevIdx {k : ℕ} (hk : 0 < k) (i : Fin k) :
    nextIdx hk (prevIdx hk i) = i := by
  have hi := i.isLt
  ext
  simp only [nextIdx, prevIdx]
  by_cases h0 : i.val = 0
  · rw [h0, zero_add]
    have h1 : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, show k - 1 + 1 = k by omega, Nat.mod_self]
  · have h1 : (i.val + k - 1) % k = i.val - 1 := by
      rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [h1, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]

private lemma prevIdx_nextIdx {k : ℕ} (hk : 0 < k) (i : Fin k) :
    prevIdx hk (nextIdx hk i) = i := by
  have hi := i.isLt
  ext
  simp only [nextIdx, prevIdx]
  by_cases hlast : i.val + 1 = k
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hlt : i.val + 1 < k := by omega
    rw [Nat.mod_eq_of_lt hlt, show i.val + 1 + k - 1 = i.val + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma nextIdx_ne_prevIdx {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    nextIdx (by omega) i ≠ prevIdx (by omega) i := by
  have hi := i.isLt
  intro h
  have hval := congrArg Fin.val h
  simp only [nextIdx, prevIdx] at hval
  by_cases h0 : i.val = 0
  · rw [h0] at hval
    have h1 : (0 + 1) % k = 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (0 + k - 1) % k = k - 1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [h1, h2] at hval; omega
  · by_cases hlast : i.val + 1 = k
    · rw [hlast, Nat.mod_self] at hval
      have h2 : (i.val + k - 1) % k = i.val - 1 := by
        rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h2] at hval; omega
    · have h1 : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (i.val + k - 1) % k = i.val - 1 := by
        rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2] at hval; omega

private noncomputable def mkCycle {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k)
    (f : Fin k → V) (hadj : ∀ i : Fin k, G.Adj (f i) (f (nextIdx (by omega) i))) :
    G.Subgraph where
  verts := Set.range f
  Adj u v := ∃ i : Fin k,
    (u = f i ∧ v = f (nextIdx (by omega) i)) ∨ (u = f (nextIdx (by omega) i) ∧ v = f i)
  adj_sub := by
    rintro u v ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hadj i
    · exact (hadj i).symm
  edge_vert := by
    rintro u v ⟨i, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · exact ⟨i, rfl⟩
    · exact ⟨nextIdx (by omega) i, rfl⟩
  symm := ⟨by
    rintro u v ⟨i, h | h⟩
    · exact ⟨i, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨i, Or.inl ⟨h.2, h.1⟩⟩⟩

private lemma mkCycle_verts {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k)
    (f : Fin k → V) (hadj : ∀ i : Fin k, G.Adj (f i) (f (nextIdx (by omega) i))) :
    (mkCycle G hk f hadj).verts = Set.range f := rfl

private lemma mkCycle_edgeSet {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k)
    (f : Fin k → V) (hadj : ∀ i : Fin k, G.Adj (f i) (f (nextIdx (by omega) i)))
    (e : Sym2 V) :
    e ∈ (mkCycle G hk f hadj).edgeSet ↔ ∃ i : Fin k, e = s(f i, f (nextIdx (by omega) i)) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [Subgraph.mem_edgeSet]
    constructor
    · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨i, rfl⟩
      · exact ⟨i, Sym2.eq_swap⟩
    · rintro ⟨i, h⟩
      rw [Sym2.eq_iff] at h
      exact ⟨i, h⟩

private lemma mkCycle_isCycle {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k)
    (f : Fin k → V) (hf : Function.Injective f)
    (hadj : ∀ i : Fin k, G.Adj (f i) (f (nextIdx (by omega) i))) :
    IsCycleSubgraph (mkCycle G hk f hadj) := by
  set C := mkCycle G hk f hadj
  have hk0 : 0 < k := by omega
  constructor
  · have hne : Nonempty C.verts := ⟨⟨f ⟨0, hk0⟩, ⟨⟨0, hk0⟩, rfl⟩⟩⟩
    refine ⟨@SimpleGraph.Connected.mk C.verts C.coe ?_ hne⟩
    have hreach0 : ∀ n : ℕ, (hn : n < k) →
        C.coe.Reachable ⟨f ⟨0, hk0⟩, ⟨⟨0, hk0⟩, rfl⟩⟩ ⟨f ⟨n, hn⟩, ⟨⟨n, hn⟩, rfl⟩⟩ := by
      intro n
      induction n with
      | zero => intro _; exact Reachable.refl _
      | succ m ih =>
        intro hm
        have hstep : C.coe.Adj ⟨f ⟨m, by omega⟩, ⟨⟨m, by omega⟩, rfl⟩⟩
            ⟨f ⟨m + 1, hm⟩, ⟨⟨m + 1, hm⟩, rfl⟩⟩ := by
          refine ⟨⟨m, by omega⟩, Or.inl ⟨rfl, ?_⟩⟩
          exact congrArg f (Fin.ext (by simp [nextIdx, Nat.mod_eq_of_lt hm]))
        exact (ih (by omega)).trans hstep.reachable
    rintro ⟨u, i, rfl⟩ ⟨v, j, rfl⟩
    exact (hreach0 i.val i.isLt).symm.trans (hreach0 j.val j.isLt)
  · rintro _ ⟨i, rfl⟩
    have hns : C.neighborSet (f i) = {f (nextIdx hk0 i), f (prevIdx hk0 i)} := by
      ext w
      simp only [Subgraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
        · left; rw [hf h1]
        · right
          have hji : nextIdx hk0 j = i := hf h1.symm
          have hjeq : j = prevIdx hk0 i := by
            rw [← prevIdx_nextIdx hk0 j, hji]
          rw [hjeq]
      · rintro (rfl | rfl)
        · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨prevIdx hk0 i, Or.inr ⟨by rw [nextIdx_prevIdx], rfl⟩⟩
    rw [hns]
    exact Set.ncard_pair (fun h => nextIdx_ne_prevIdx hk i (hf h))

end CycleBuilder

section GraphHelpers

private lemma sadj_symm {V : Type*} {G : SimpleGraph V} {S : G.Subgraph} {u v : V}
    (h : S.Adj u v) : S.Adj v u :=
  S.symm.symm u v h

private lemma sadj_ne {V : Type*} {G : SimpleGraph V} {S : G.Subgraph} {u v : V}
    (h : S.Adj u v) : u ≠ v :=
  G.ne_of_adj (S.adj_sub h)

private lemma sadj_irrefl {V : Type*} {G : SimpleGraph V} {S : G.Subgraph} (u : V) :
    ¬ S.Adj u u :=
  fun h => G.loopless.irrefl u (S.adj_sub h)

private noncomputable def nbG {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V :=
  Finset.univ.filter fun u => G.Adj v u

private noncomputable def nbS {V : Type*} [Fintype V] {G : SimpleGraph V} (S : G.Subgraph)
    (v : V) : Finset V :=
  Finset.univ.filter fun u => S.Adj v u

private noncomputable def nbH {V : Type*} [Fintype V] (G : SimpleGraph V) (S : G.Subgraph)
    (v : V) : Finset V :=
  Finset.univ.filter fun u => (G.deleteEdges S.edgeSet).Adj v u

private noncomputable def vertsF {V : Type*} [Fintype V] {G : SimpleGraph V}
    (S : G.Subgraph) : Finset V :=
  Finset.univ.filter fun u => u ∈ S.verts

private lemma mem_nbG {V : Type*} [Fintype V] {G : SimpleGraph V} {v u : V} :
    u ∈ nbG G v ↔ G.Adj v u := by
  simp [nbG]

private lemma mem_nbS {V : Type*} [Fintype V] {G : SimpleGraph V} {S : G.Subgraph} {v u : V} :
    u ∈ nbS S v ↔ S.Adj v u := by
  simp [nbS]

private lemma mem_nbH {V : Type*} [Fintype V] {G : SimpleGraph V} {S : G.Subgraph} {v u : V} :
    u ∈ nbH G S v ↔ G.Adj v u ∧ ¬ S.Adj v u := by
  simp [nbH, SimpleGraph.deleteEdges_adj, Subgraph.mem_edgeSet]

private lemma mem_vertsF {V : Type*} [Fintype V] {G : SimpleGraph V} {S : G.Subgraph} {u : V} :
    u ∈ vertsF S ↔ u ∈ S.verts := by
  simp [vertsF]

private lemma nbG_card {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (nbG G v).card = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  congr 1; ext u; simp [nbG]

private lemma nbS_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (S : G.Subgraph) (hS2 : IsTwoRegular S) {v : V} (hv : v ∈ S.verts) :
    (nbS S v).card = 2 := by
  have h := hS2 v hv
  rw [Set.ncard_eq_toFinset_card'] at h
  have hEq : nbS S v = (S.neighborSet v).toFinset := by
    ext u; simp [nbS, Subgraph.mem_neighborSet]
  rw [hEq, h]

private lemma nbH_eq_sdiff {V : Type*} [Fintype V] (G : SimpleGraph V) (S : G.Subgraph) (v : V) :
    nbH G S v = nbG G v \ nbS S v := by
  ext u; simp [mem_nbH, mem_nbG, mem_nbS]

private lemma nbH_card_of_mem {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (S : G.Subgraph) (hS2 : IsTwoRegular S)
    {v : V} (hv : v ∈ S.verts) :
    (nbH G S v).card = 1 := by
  rw [nbH_eq_sdiff, Finset.card_sdiff_of_subset]
  · rw [nbG_card, hreg v, nbS_card S hS2 hv]
  · intro u hu; exact mem_nbG.mpr (S.adj_sub (mem_nbS.mp hu))

private lemma nbH_card_of_not_mem {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (S : G.Subgraph) {v : V} (hv : v ∉ S.verts) :
    (nbH G S v).card = 3 := by
  have hS0 : nbS S v = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu; exact hv (S.edge_vert (mem_nbS.mp hu))
  rw [nbH_eq_sdiff, hS0, Finset.sdiff_empty, nbG_card, hreg v]

private lemma walk_mem_closed {V : Type*} (H : SimpleGraph V) (K : Set V)
    (hclosed : ∀ u ∈ K, ∀ v, H.Adj u v → v ∈ K) {a b : V} (p : H.Walk a b) (ha : a ∈ K) :
    b ∈ K := by
  induction p with
  | nil => exact ha
  | @cons u v w huv _ ih => exact ih (hclosed u ha v huv)

private lemma reachable_mem_closed {V : Type*} (H : SimpleGraph V) (K : Set V)
    (hclosed : ∀ u ∈ K, ∀ v, H.Adj u v → v ∈ K) {a b : V} (hr : H.Reachable a b) (ha : a ∈ K) :
    b ∈ K := by
  rcases hr with ⟨p⟩
  exact walk_mem_closed H K hclosed p ha

private lemma vertsF_card_three_or_four {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hV : Fintype.card V = 6) (hreg : G.IsRegularOfDegree 3)
    (S : G.Subgraph) (hSne : S.edgeSet.Nonempty) (hS2 : IsTwoRegular S)
    (hdel : (G.deleteEdges S.edgeSet).Connected) :
    (vertsF S).card = 3 ∨ (vertsF S).card = 4 := by
  set H := G.deleteEdges S.edgeSet
  set SV := vertsF S
  have hge3 : 3 ≤ SV.card := by
    rcases hSne with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [Subgraph.mem_edgeSet] at he
      have hu : u ∈ S.verts := S.edge_vert he
      have hsub : insert u (nbS S u) ⊆ SV := by
        intro x hx
        rw [Finset.mem_insert, mem_nbS] at hx
        rw [mem_vertsF]
        rcases hx with rfl | hux
        · exact hu
        · exact S.edge_vert (sadj_symm hux)
      have hnot : u ∉ nbS S u := by rw [mem_nbS]; exact sadj_irrefl u
      have hcard : (insert u (nbS S u)).card = 3 := by
        rw [Finset.card_insert_of_notMem hnot, nbS_card S hS2 hu]
      exact hcard ▸ Finset.card_le_card hsub
  have hle6 : SV.card ≤ 6 := by
    calc SV.card ≤ (Finset.univ : Finset V).card := Finset.card_le_univ _
      _ = 6 := by rw [Finset.card_univ, hV]
  have hne6 : SV.card ≠ 6 := by
    intro h6
    have hall : ∀ v : V, v ∈ S.verts := by
      have hEq : SV = Finset.univ := Finset.eq_univ_of_card SV (by rw [h6, hV])
      intro v; rw [← mem_vertsF]; change v ∈ SV; rw [hEq]; exact Finset.mem_univ v
    have huniq : ∀ v : V, ∃! w : V, H.Adj v w := by
      intro v
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (nbH_card_of_mem G hreg S hS2 (hall v))
      refine ⟨w, ?_, ?_⟩
      · have hmem : w ∈ nbH G S v := by rw [hw]; simp
        exact SimpleGraph.deleteEdges_adj.mpr ⟨(mem_nbH.mp hmem).1, by
          rw [Subgraph.mem_edgeSet]; exact (mem_nbH.mp hmem).2⟩
      · intro z hz
        have hmem : z ∈ nbH G S v := mem_nbH.mpr (by
          have hdz := SimpleGraph.deleteEdges_adj.mp hz
          exact ⟨hdz.1, Subgraph.mem_edgeSet.not.mp hdz.2⟩)
        rw [hw, Finset.mem_singleton] at hmem; exact hmem
    have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := hneV
    obtain ⟨w, hvw, hwuniq⟩ := huniq v
    obtain ⟨w', _, hw'uniq⟩ := huniq w
    have hclosed : ∀ u ∈ ({v, w} : Set V), ∀ z, H.Adj u z → z ∈ ({v, w} : Set V) := by
      rintro u (rfl | rfl) z huz
      · right; exact hwuniq z huz
      · left
        exact (hw'uniq z huz).trans (hw'uniq v hvw.symm).symm
    have hsub : (Finset.univ : Finset V) ⊆ ({v, w} : Finset V) := by
      intro z _
      have hz := reachable_mem_closed H {v, w} hclosed (hdel.preconnected v z) (Or.inl rfl)
      simpa using hz
    have hcard : Fintype.card V ≤ 2 := by
      calc Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
        _ ≤ ({v, w} : Finset V).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    omega
  have hne5 : SV.card ≠ 5 := by
    intro h5
    have hcomp : (Finset.univ \ SV).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV, h5]
    obtain ⟨x, hxEq⟩ := Finset.card_eq_one.mp hcomp
    have hx_not : x ∉ S.verts := by
      have : x ∈ Finset.univ \ SV := by rw [hxEq]; simp
      rw [Finset.mem_sdiff, mem_vertsF] at this; exact this.2
    have hmem_of_ne : ∀ u : V, u ≠ x → u ∈ S.verts := by
      intro u hne
      by_contra hnu
      have : u ∈ Finset.univ \ SV :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rwa [mem_vertsF]⟩
      rw [hxEq, Finset.mem_singleton] at this
      exact hne this
    set K : Finset V := insert x (nbH G S x)
    have hclosed : ∀ u ∈ (K : Set V), ∀ z, H.Adj u z → z ∈ (K : Set V) := by
      intro u hu z huz
      rw [Finset.mem_coe, Finset.mem_insert, mem_nbH] at hu ⊢
      rcases hu with rfl | hxu
      · right
        have hdz := SimpleGraph.deleteEdges_adj.mp huz
        exact ⟨hdz.1, Subgraph.mem_edgeSet.not.mp hdz.2⟩
      · left
        have hux_ne : u ≠ x := (G.ne_of_adj hxu.1).symm
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (nbH_card_of_mem G hreg S hS2 (hmem_of_ne u hux_ne))
        have h1 : x ∈ nbH G S u := mem_nbH.mpr ⟨hxu.1.symm, fun h => hxu.2 (sadj_symm h)⟩
        have huz' := SimpleGraph.deleteEdges_adj.mp huz
        have h2 : z ∈ nbH G S u := mem_nbH.mpr ⟨huz'.1, Subgraph.mem_edgeSet.not.mp huz'.2⟩
        rw [hy, Finset.mem_singleton] at h1 h2
        exact h2.trans h1.symm
    have hsub : (Finset.univ : Finset V) ⊆ K := by
      intro z _
      have hz := reachable_mem_closed H (K : Set V) hclosed (hdel.preconnected x z)
        (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
      exact Finset.mem_coe.mp hz
    have hKcard : K.card ≤ 4 := by
      calc K.card ≤ (nbH G S x).card + 1 := Finset.card_insert_le _ _
        _ = 4 := by rw [nbH_card_of_not_mem G hreg S hx_not]
    have hcard : Fintype.card V ≤ 4 := by
      calc Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
        _ ≤ K.card := Finset.card_le_card hsub
        _ ≤ 4 := hKcard
    omega
  omega

private lemma cycle_le_eq_of_card_le_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    (S : G.Subgraph) (hS2 : IsTwoRegular S) (hSV4 : (vertsF S).card ≤ 4)
    (C : G.Subgraph) (hCS : C ≤ S) (hC : IsCycleSubgraph C) :
    C = S := by
  have hCsub : vertsF C ⊆ vertsF S := by
    intro v hv; rw [mem_vertsF] at hv ⊢; exact hCS.1 hv
  have hCge3 : 3 ≤ (vertsF C).card := by
    obtain ⟨u, hu⟩ := hC.1.nonempty
    have hsub : insert u (nbS C u) ⊆ vertsF C := by
      intro x hx
      rw [Finset.mem_insert, mem_nbS] at hx
      rw [mem_vertsF]
      rcases hx with rfl | hux
      · exact hu
      · exact C.edge_vert (sadj_symm hux)
    have hnot : u ∉ nbS C u := by rw [mem_nbS]; exact sadj_irrefl u
    have hcard : (insert u (nbS C u)).card = 3 := by
      rw [Finset.card_insert_of_notMem hnot, nbS_card C hC.2 hu]
    exact hcard ▸ Finset.card_le_card hsub
  have hns_eq : ∀ u ∈ C.verts, nbS C u = nbS S u := by
    intro u hu
    have hsub : nbS C u ⊆ nbS S u := by
      intro x hx; rw [mem_nbS] at hx ⊢; exact hCS.2 hx
    exact Finset.eq_of_subset_of_card_le hsub (by
      rw [nbS_card C hC.2 hu, nbS_card S hS2 (hCS.1 hu)])
  have hverts : C.verts = S.verts := by
    by_contra hne
    have hlt : (vertsF C).card < (vertsF S).card := by
      refine lt_of_le_of_ne (Finset.card_le_card hCsub) ?_
      intro hcard
      have hEq := Finset.eq_of_subset_of_card_le hCsub (le_of_eq hcard.symm)
      apply hne; ext v; rw [← mem_vertsF, ← mem_vertsF, hEq]
    have hdiff : (vertsF S \ vertsF C).card = 1 := by
      rw [Finset.card_sdiff_of_subset hCsub]; omega
    obtain ⟨w, hwEq⟩ := Finset.card_eq_one.mp hdiff
    have hw_in : w ∈ vertsF S \ vertsF C := by rw [hwEq]; simp
    have hw_mem : w ∈ S.verts := mem_vertsF.mp (Finset.mem_sdiff.mp hw_in).1
    have hw_not : w ∉ C.verts := fun h => (Finset.mem_sdiff.mp hw_in).2 (mem_vertsF.mpr h)
    have hw_deg : (nbS S w).card = 2 := nbS_card S hS2 hw_mem
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (nbS S w).card)
    have hwu : S.Adj w u := mem_nbS.mp hu
    have hu_in_S : u ∈ S.verts := S.edge_vert (sadj_symm hwu)
    have hu_ne_w : u ≠ w := (sadj_ne hwu).symm
    have hu_in_C : u ∈ C.verts := by
      by_contra hnu
      have : u ∈ vertsF S \ vertsF C :=
        Finset.mem_sdiff.mpr ⟨mem_vertsF.mpr hu_in_S, by rwa [mem_vertsF]⟩
      rw [hwEq, Finset.mem_singleton] at this
      exact hu_ne_w this
    have hw_in_Cu : w ∈ nbS C u := by
      rw [hns_eq u hu_in_C]; exact mem_nbS.mpr (sadj_symm hwu)
    exact hw_not (C.edge_vert (sadj_symm (mem_nbS.mp hw_in_Cu)))
  ext u v
  · exact Set.ext_iff.mp hverts u
  · constructor
    · intro h; exact hCS.2 h
    · intro h
      have hu : u ∈ C.verts := hverts.symm ▸ S.edge_vert h
      have : v ∈ nbS C u := by rw [hns_eq u hu]; exact mem_nbS.mpr h
      exact mem_nbS.mp this

end GraphHelpers

section ExplicitCovers

private lemma ncard_filter_eq_two {α : Type*} {S : Set α} {P : α → Prop} {A B : α}
    (hAB : A ≠ B) (hA : A ∈ S) (hB : B ∈ S) (hPA : P A) (hPB : P B)
    (honly : ∀ C ∈ S, P C → C = A ∨ C = B) :
    {C ∈ S | P C}.ncard = 2 := by
  have hset : {C ∈ S | P C} = {A, B} := by
    ext C
    constructor
    · rintro ⟨hCS, hPC⟩
      exact honly C hCS hPC
    · rintro (rfl | rfl)
      · exact ⟨hA, hPA⟩
      · exact ⟨hB, hPB⟩
  rw [hset]
  exact Set.ncard_pair hAB

private lemma sub_ne_of_vert {V : Type*} {G : SimpleGraph V} {A B : G.Subgraph}
    {x : V} (hxA : x ∈ A.verts) (hxB : x ∉ B.verts) : A ≠ B :=
  fun h => hxB (h ▸ hxA)

private lemma not_mem_edgeSet_left {V : Type*} {G : SimpleGraph V} {C : G.Subgraph} {a b : V}
    (ha : a ∉ C.verts) : s(a, b) ∉ C.edgeSet :=
  fun h => ha (C.edge_vert (Subgraph.mem_edgeSet.mp h))

private lemma not_mem_edgeSet_right {V : Type*} {G : SimpleGraph V} {C : G.Subgraph} {a b : V}
    (hb : b ∉ C.verts) : s(a, b) ∉ C.edgeSet :=
  fun h => hb (C.edge_vert (sadj_symm (Subgraph.mem_edgeSet.mp h)))

private lemma inj3 {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a, b, c] := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢
  all_goals first
    | exact absurd h hab | exact absurd h hac | exact absurd h hbc
    | exact absurd h.symm hab | exact absurd h.symm hac | exact absurd h.symm hbc

private lemma inj4 {α : Type*} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective ![a, b, c, d] := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢
  all_goals first
    | exact absurd h hab | exact absurd h hac | exact absurd h had
    | exact absurd h hbc | exact absurd h hbd | exact absurd h hcd
    | exact absurd h.symm hab | exact absurd h.symm hac | exact absurd h.symm had
    | exact absurd h.symm hbc | exact absurd h.symm hbd | exact absurd h.symm hcd

private lemma inj6 {α : Type*} {a b c d e f : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    Function.Injective ![a, b, c, d, e, f] := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢
  all_goals first
    | exact absurd h hab | exact absurd h hac | exact absurd h had | exact absurd h hae | exact absurd h haf
    | exact absurd h hbc | exact absurd h hbd | exact absurd h hbe | exact absurd h hbf
    | exact absurd h hcd | exact absurd h hce | exact absurd h hcf
    | exact absurd h hde | exact absurd h hdf | exact absurd h hef
    | exact absurd h.symm hab | exact absurd h.symm hac | exact absurd h.symm had | exact absurd h.symm hae | exact absurd h.symm haf
    | exact absurd h.symm hbc | exact absurd h.symm hbd | exact absurd h.symm hbe | exact absurd h.symm hbf
    | exact absurd h.symm hcd | exact absurd h.symm hce | exact absurd h.symm hcf
    | exact absurd h.symm hde | exact absurd h.symm hdf | exact absurd h.symm hef

-- Explicit 5-cycle double cover for the triangular prism with predefined triangle S = (v0, v1, v2).
private lemma cdc_prism_from_tri {V : Type*} (G : SimpleGraph V) (S : G.Subgraph)
    (v0 v1 v2 w0 w1 w2 : V)
    (hdist : [v0, v1, v2, w0, w1, w2].Nodup)
    (hv01 : G.Adj v0 v1) (hv12 : G.Adj v1 v2) (hv20 : G.Adj v2 v0)
    (hw01 : G.Adj w0 w1) (hw12 : G.Adj w1 w2) (hw20 : G.Adj w2 w0)
    (hm0 : G.Adj v0 w0) (hm1 : G.Adj v1 w1) (hm2 : G.Adj v2 w2)
    (hedges : ∀ e ∈ G.edgeSet, e = s(v0, v1) ∨ e = s(v1, v2) ∨ e = s(v2, v0) ∨
      e = s(w0, w1) ∨ e = s(w1, w2) ∨ e = s(w2, w0) ∨
      e = s(v0, w0) ∨ e = s(v1, w1) ∨ e = s(v2, w2))
    (hS_eq : S.verts = {v0, v1, v2} ∧
      ∀ e, e ∈ S.edgeSet ↔ e = s(v0, v1) ∨ e = s(v1, v2) ∨ e = s(v2, v0))
    (huniqC : ∀ C : G.Subgraph, C ≤ S → IsCycleSubgraph C → C = S) :
    ∃ 𝒞 : Set G.Subgraph, (∀ C ∈ 𝒞, IsCycleSubgraph C) ∧
      (∀ e ∈ G.edgeSet, {C ∈ 𝒞 | e ∈ C.edgeSet}.ncard = 2) ∧
      ∀ C : G.Subgraph, C ≤ S → IsCycleSubgraph C → C ∈ 𝒞 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true] at hdist
  rcases hdist with ⟨⟨d01, d02, d0w0, d0w1, d0w2⟩, ⟨d12, d1w0, d1w1, d1w2⟩,
    ⟨d2w0, d2w1, d2w2⟩, ⟨dw01, dw02⟩, dw12⟩
  let f1 : Fin 3 → V := ![v0, v1, v2]
  let f2 : Fin 3 → V := ![w0, w1, w2]
  let f3 : Fin 4 → V := ![v0, v1, w1, w0]
  let f4 : Fin 4 → V := ![v1, v2, w2, w1]
  let f5 : Fin 4 → V := ![v2, v0, w0, w2]
  have hf1 : Function.Injective f1 := inj3 d01 d02 d12
  have hf2 : Function.Injective f2 := inj3 dw01 dw02 dw12
  have hf3 : Function.Injective f3 := inj4 d01 d0w1 d0w0 d1w1 d1w0 (Ne.symm dw01)
  have hf4 : Function.Injective f4 := inj4 d12 d1w2 d1w1 d2w2 d2w1 (Ne.symm dw12)
  have hf5 : Function.Injective f5 := inj4 (Ne.symm d02) d2w0 d2w2 d0w0 d0w2 dw02
  have ha1 : ∀ i : Fin 3, G.Adj (f1 i) (f1 (nextIdx (by omega) i)) := by
    intro i; fin_cases i <;> simpa [f1, nextIdx] using (by first | exact hv01 | exact hv12 | exact hv20)
  have ha2 : ∀ i : Fin 3, G.Adj (f2 i) (f2 (nextIdx (by omega) i)) := by
    intro i; fin_cases i <;> simpa [f2, nextIdx] using (by first | exact hw01 | exact hw12 | exact hw20)
  have ha3 : ∀ i : Fin 4, G.Adj (f3 i) (f3 (nextIdx (by omega) i)) := by
    intro i; fin_cases i <;> simpa [f3, nextIdx] using (by first | exact hv01 | exact hm1 | exact hw01.symm | exact hm0.symm)
  have ha4 : ∀ i : Fin 4, G.Adj (f4 i) (f4 (nextIdx (by omega) i)) := by
    intro i; fin_cases i <;> simpa [f4, nextIdx] using (by first | exact hv12 | exact hm2 | exact hw12.symm | exact hm1.symm)
  have ha5 : ∀ i : Fin 4, G.Adj (f5 i) (f5 (nextIdx (by omega) i)) := by
    intro i; fin_cases i <;> simpa [f5, nextIdx] using (by first | exact hv20 | exact hm0 | exact hw20.symm | exact hm2.symm)
  let C1 := mkCycle G (by omega) f1 ha1
  let C2 := mkCycle G (by omega) f2 ha2
  let C3 := mkCycle G (by omega) f3 ha3
  let C4 := mkCycle G (by omega) f4 ha4
  let C5 := mkCycle G (by omega) f5 ha5
  have hC1_e : ∀ e, e ∈ C1.edgeSet ↔ e = s(v0, v1) ∨ e = s(v1, v2) ∨ e = s(v2, v0) := by
    intro e; rw [mkCycle_edgeSet]; simp [Fin.exists_fin_succ, f1, nextIdx]
  have hC2_e : ∀ e, e ∈ C2.edgeSet ↔ e = s(w0, w1) ∨ e = s(w1, w2) ∨ e = s(w2, w0) := by
    intro e; rw [mkCycle_edgeSet]; simp [Fin.exists_fin_succ, f2, nextIdx]
  have hC3_e : ∀ e, e ∈ C3.edgeSet ↔ e = s(v0, v1) ∨ e = s(v1, w1) ∨ e = s(w1, w0) ∨ e = s(w0, v0) := by
    intro e; rw [mkCycle_edgeSet]; simp [Fin.exists_fin_succ, f3, nextIdx]
  have hC4_e : ∀ e, e ∈ C4.edgeSet ↔ e = s(v1, v2) ∨ e = s(v2, w2) ∨ e = s(w2, w1) ∨ e = s(w1, v1) := by
    intro e; rw [mkCycle_edgeSet]; simp [Fin.exists_fin_succ, f4, nextIdx]
  have hC5_e : ∀ e, e ∈ C5.edgeSet ↔ e = s(v2, v0) ∨ e = s(v0, w0) ∨ e = s(w0, w2) ∨ e = s(w2, v2) := by
    intro e; rw [mkCycle_edgeSet]; simp [Fin.exists_fin_succ, f5, nextIdx]
  have hC1_S : C1 = S := by
    ext u v
    · rw [mkCycle_verts, hS_eq.1]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [f1]
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    · rw [← Subgraph.mem_edgeSet, ← Subgraph.mem_edgeSet, hC1_e, hS_eq.2]
  have hw0_nC1 : w0 ∉ C1.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f1] at hi <;> first | exact d0w0 hi | exact d1w0 hi | exact d2w0 hi
  have hw1_nC1 : w1 ∉ C1.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f1] at hi <;> first | exact d0w1 hi | exact d1w1 hi | exact d2w1 hi
  have hw2_nC1 : w2 ∉ C1.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f1] at hi <;> first | exact d0w2 hi | exact d1w2 hi | exact d2w2 hi
  have hv0_nC2 : v0 ∉ C2.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f2] at hi <;> first | exact d0w0 hi.symm | exact d0w1 hi.symm | exact d0w2 hi.symm
  have hv1_nC2 : v1 ∉ C2.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f2] at hi <;> first | exact d1w0 hi.symm | exact d1w1 hi.symm | exact d1w2 hi.symm
  have hv2_nC2 : v2 ∉ C2.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f2] at hi <;> first | exact d2w0 hi.symm | exact d2w1 hi.symm | exact d2w2 hi.symm
  have hv2_nC3 : v2 ∉ C3.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f3] at hi <;> first | exact d02 hi | exact d12 hi | exact d2w1 hi.symm | exact d2w0 hi.symm
  have hw2_nC3 : w2 ∉ C3.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f3] at hi <;> first | exact d0w2 hi | exact d1w2 hi | exact dw12 hi | exact dw02 hi
  have hv0_nC4 : v0 ∉ C4.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f4] at hi <;> first | exact d01 hi.symm | exact d02 hi.symm | exact d0w2 hi.symm | exact d0w1 hi.symm
  have hw0_nC4 : w0 ∉ C4.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f4] at hi <;> first | exact d1w0 hi | exact d2w0 hi | exact dw02 hi.symm | exact dw01 hi.symm
  have hv1_nC5 : v1 ∉ C5.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f5] at hi <;> first | exact d12 hi.symm | exact d01 hi | exact d1w0 hi.symm | exact d1w2 hi.symm
  have hw1_nC5 : w1 ∉ C5.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f5] at hi <;> first | exact d2w1 hi | exact d0w1 hi | exact dw01 hi | exact dw12 hi.symm
  have hne13 : C1 ≠ C3 := sub_ne_of_vert ⟨2, rfl⟩ hv2_nC3
  have hne14 : C1 ≠ C4 := sub_ne_of_vert ⟨0, rfl⟩ hv0_nC4
  have hne15 : C1 ≠ C5 := sub_ne_of_vert ⟨1, rfl⟩ hv1_nC5
  have hne23 : C2 ≠ C3 := sub_ne_of_vert ⟨2, rfl⟩ hw2_nC3
  have hne24 : C2 ≠ C4 := sub_ne_of_vert ⟨0, rfl⟩ hw0_nC4
  have hne25 : C2 ≠ C5 := sub_ne_of_vert ⟨1, rfl⟩ hw1_nC5
  have hne34 : C3 ≠ C4 := sub_ne_of_vert ⟨0, rfl⟩ hv0_nC4
  have hne35 : C3 ≠ C5 := sub_ne_of_vert ⟨1, rfl⟩ hv1_nC5
  have hne45 : C4 ≠ C5 := sub_ne_of_vert ⟨0, rfl⟩ hv1_nC5
  refine ⟨{C1, C2, C3, C4, C5}, ?_, ?_, ?_⟩
  · rintro C (rfl | rfl | rfl | rfl | rfl)
    · exact mkCycle_isCycle G (by omega) f1 hf1 ha1
    · exact mkCycle_isCycle G (by omega) f2 hf2 ha2
    · exact mkCycle_isCycle G (by omega) f3 hf3 ha3
    · exact mkCycle_isCycle G (by omega) f4 hf4 ha4
    · exact mkCycle_isCycle G (by omega) f5 hf5 ha5
  · intro e he
    rcases hedges e he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ncard_filter_eq_two hne13 (by simp) (by simp) ((hC1_e _).mpr (Or.inl rfl))
        ((hC3_e _).mpr (Or.inl rfl)) ?_
      rintro C (rfl | rfl | rfl | rfl | rfl) hP
      · exact Or.inl rfl
      · exact absurd hP (not_mem_edgeSet_left hv0_nC2)
      · exact Or.inr rfl
      · exact absurd hP (not_mem_edgeSet_left hv0_nC4)
      · exact absurd hP (not_mem_edgeSet_right hv1_nC5)
    · refine ncard_filter_eq_two hne14 (by simp) (by simp) ((hC1_e _).mpr (Or.inr (Or.inl rfl)))
        ((hC4_e _).mpr (Or.inl rfl)) ?_
      rintro C (rfl | rfl | rfl | rfl | rfl) hP
      · exact Or.inl rfl
      · exact absurd hP (not_mem_edgeSet_left hv1_nC2)
      · exact absurd hP (not_mem_edgeSet_right hv2_nC3)
      · exact Or.inr rfl
      · exact absurd hP (not_mem_edgeSet_left hv1_nC5)
    · refine ncard_filter_eq_two hne15 (by simp) (by simp) ((hC1_e _).mpr (Or.inr (Or.inr rfl)))
        ((hC5_e _).mpr (Or.inl rfl)) ?_
      rintro C (rfl | rfl | rfl | rfl | rfl) hP
      · exact Or.inl rfl
      · exact absurd hP (not_mem_edgeSet_left hv2_nC2)
      · exact absurd hP (not_mem_edgeSet_left hv2_nC3)
      · exact absurd hP (not_mem_edgeSet_right hv0_nC4)
      · exact Or.inr rfl
    · refine ncard_filter_eq_two hne23 (by simp) (by simp) ((hC2_e _).mpr (Or.inl rfl))
        ((hC3_e _).mpr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))) ?_
      rintro C (rfl | rfl | rfl | rfl | rfl) hP
      · exact absurd hP (not_mem_edgeSet_left hw0_nC1)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hP (not_mem_edgeSet_left hw0_nC4)
      · exact absurd hP (not_mem_edgeSet_right hw1_nC5)
    · refine ncard_filter_eq_two hne24 (by simp) (by simp) ((hC2_e _).mpr (Or.inr (Or.inl rfl)))
        ((hC4_e _).mpr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))) ?_
      rintro C (rfl | rfl | rfl | rfl | rfl) hP
      · exact absurd hP (not_mem_edgeSet_left hw1_nC1)
      · exact Or.inl rfl
      · exact absurd hP (not_mem_edgeSet_right hw2_nC3)
      · exact Or.inr rfl
      · exact absurd hP (not_mem_edgeSet_left hw1_nC5)
    · refine ncard_filter_eq_two hne25 (by simp) (by simp) ((hC2_e _).mpr (Or.inr (Or.inr rfl)))
        ((hC5_e _).mpr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))) ?_
      rintro C (rfl | rfl | rfl | rfl | rfl) hP
      · exact absurd hP (not_mem_edgeSet_left hw2_nC1)
      · exact Or.inl rfl
      · exact absurd hP (not_mem_edgeSet_left hw2_nC3)
      · exact absurd hP (not_mem_edgeSet_right hw0_nC4)
      · exact Or.inr rfl
    · refine ncard_filter_eq_two hne35 (by simp) (by simp)
        ((hC3_e _).mpr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
        ((hC5_e _).mpr (Or.inr (Or.inl rfl))) ?_
      rintro C (rfl | rfl | rfl | rfl | rfl) hP
      · exact absurd hP (not_mem_edgeSet_right hw0_nC1)
      · exact absurd hP (not_mem_edgeSet_left hv0_nC2)
      · exact Or.inl rfl
      · exact absurd hP (not_mem_edgeSet_left hv0_nC4)
      · exact Or.inr rfl
    · refine ncard_filter_eq_two hne34 (by simp) (by simp) ((hC3_e _).mpr (Or.inr (Or.inl rfl)))
        ((hC4_e _).mpr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))) ?_
      rintro C (rfl | rfl | rfl | rfl | rfl) hP
      · exact absurd hP (not_mem_edgeSet_right hw1_nC1)
      · exact absurd hP (not_mem_edgeSet_left hv1_nC2)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hP (not_mem_edgeSet_left hv1_nC5)
    · refine ncard_filter_eq_two hne45 (by simp) (by simp) ((hC4_e _).mpr (Or.inr (Or.inl rfl)))
        ((hC5_e _).mpr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))) ?_
      rintro C (rfl | rfl | rfl | rfl | rfl) hP
      · exact absurd hP (not_mem_edgeSet_right hw2_nC1)
      · exact absurd hP (not_mem_edgeSet_left hv2_nC2)
      · exact absurd hP (not_mem_edgeSet_left hv2_nC3)
      · exact Or.inl rfl
      · exact Or.inr rfl
  · intro C hCS hC
    rw [huniqC C hCS hC, ← hC1_S]; simp

-- Explicit 5-cycle double cover for the triangular prism with predefined 4-cycle S = (v0, v1, v2, v3)
-- where w0 is adjacent to {v0, v1} and w1 is adjacent to {v2, v3}.
private lemma cdc_prism_from_quad {V : Type*} (G : SimpleGraph V) (S : G.Subgraph)
    (v0 v1 v2 v3 w0 w1 : V)
    (hdist : [v0, v1, v2, v3, w0, w1].Nodup)
    (hv01 : G.Adj v0 v1) (hv12 : G.Adj v1 v2) (hv23 : G.Adj v2 v3) (hv30 : G.Adj v3 v0)
    (hw0v0 : G.Adj w0 v0) (hw0v1 : G.Adj w0 v1)
    (hw1v2 : G.Adj w1 v2) (hw1v3 : G.Adj w1 v3) (hw01 : G.Adj w0 w1)
    (hedges : ∀ e ∈ G.edgeSet, e = s(v0, v1) ∨ e = s(v1, v2) ∨ e = s(v2, v3) ∨ e = s(v3, v0) ∨
      e = s(w0, v0) ∨ e = s(w0, v1) ∨ e = s(w1, v2) ∨ e = s(w1, v3) ∨ e = s(w0, w1))
    (hS_eq : S.verts = {v0, v1, v2, v3} ∧
      ∀ e, e ∈ S.edgeSet ↔ e = s(v0, v1) ∨ e = s(v1, v2) ∨ e = s(v2, v3) ∨ e = s(v3, v0))
    (huniqC : ∀ C : G.Subgraph, C ≤ S → IsCycleSubgraph C → C = S) :
    ∃ 𝒞 : Set G.Subgraph, (∀ C ∈ 𝒞, IsCycleSubgraph C) ∧
      (∀ e ∈ G.edgeSet, {C ∈ 𝒞 | e ∈ C.edgeSet}.ncard = 2) ∧
      ∀ C : G.Subgraph, C ≤ S → IsCycleSubgraph C → C ∈ 𝒞 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true] at hdist
  rcases hdist with ⟨⟨d01, d02, d03, d0w0, d0w1⟩, ⟨d12, d13, d1w0, d1w1⟩,
    ⟨d23, d2w0, d2w1⟩, ⟨d3w0, d3w1⟩, dw01⟩
  let f1 : Fin 4 → V := ![v0, v1, v2, v3]
  let f2 : Fin 3 → V := ![v0, v1, w0]
  let f3 : Fin 3 → V := ![v2, v3, w1]
  let f4 : Fin 4 → V := ![v1, v2, w1, w0]
  let f5 : Fin 4 → V := ![v0, v3, w1, w0]
  have hf1 : Function.Injective f1 := inj4 d01 d02 d03 d12 d13 d23
  have hf2 : Function.Injective f2 := inj3 d01 d0w0 d1w0
  have hf3 : Function.Injective f3 := inj3 d23 d2w1 d3w1
  have hf4 : Function.Injective f4 := inj4 d12 d1w1 d1w0 d2w1 d2w0 (Ne.symm dw01)
  have hf5 : Function.Injective f5 := inj4 d03 d0w1 d0w0 d3w1 d3w0 (Ne.symm dw01)
  have ha1 : ∀ i : Fin 4, G.Adj (f1 i) (f1 (nextIdx (by omega) i)) := by
    intro i; fin_cases i <;> simpa [f1, nextIdx] using (by first | exact hv01 | exact hv12 | exact hv23 | exact hv30)
  have ha2 : ∀ i : Fin 3, G.Adj (f2 i) (f2 (nextIdx (by omega) i)) := by
    intro i; fin_cases i <;> simpa [f2, nextIdx] using (by first | exact hv01 | exact hw0v1.symm | exact hw0v0)
  have ha3 : ∀ i : Fin 3, G.Adj (f3 i) (f3 (nextIdx (by omega) i)) := by
    intro i; fin_cases i <;> simpa [f3, nextIdx] using (by first | exact hv23 | exact hw1v3.symm | exact hw1v2)
  have ha4 : ∀ i : Fin 4, G.Adj (f4 i) (f4 (nextIdx (by omega) i)) := by
    intro i; fin_cases i <;> simpa [f4, nextIdx] using (by first | exact hv12 | exact hw1v2.symm | exact hw01.symm | exact hw0v1)
  have ha5 : ∀ i : Fin 4, G.Adj (f5 i) (f5 (nextIdx (by omega) i)) := by
    intro i; fin_cases i <;> simpa [f5, nextIdx] using (by first | exact hv30.symm | exact hw1v3.symm | exact hw01.symm | exact hw0v0)
  let C1 := mkCycle G (by omega) f1 ha1
  let C2 := mkCycle G (by omega) f2 ha2
  let C3 := mkCycle G (by omega) f3 ha3
  let C4 := mkCycle G (by omega) f4 ha4
  let C5 := mkCycle G (by omega) f5 ha5
  have hC1_e : ∀ e, e ∈ C1.edgeSet ↔ e = s(v0, v1) ∨ e = s(v1, v2) ∨ e = s(v2, v3) ∨ e = s(v3, v0) := by
    intro e; rw [mkCycle_edgeSet]; simp [Fin.exists_fin_succ, f1, nextIdx]
  have hC2_e : ∀ e, e ∈ C2.edgeSet ↔ e = s(v0, v1) ∨ e = s(v1, w0) ∨ e = s(w0, v0) := by
    intro e; rw [mkCycle_edgeSet]; simp [Fin.exists_fin_succ, f2, nextIdx]
  have hC3_e : ∀ e, e ∈ C3.edgeSet ↔ e = s(v2, v3) ∨ e = s(v3, w1) ∨ e = s(w1, v2) := by
    intro e; rw [mkCycle_edgeSet]; simp [Fin.exists_fin_succ, f3, nextIdx]
  have hC4_e : ∀ e, e ∈ C4.edgeSet ↔ e = s(v1, v2) ∨ e = s(v2, w1) ∨ e = s(w1, w0) ∨ e = s(w0, v1) := by
    intro e; rw [mkCycle_edgeSet]; simp [Fin.exists_fin_succ, f4, nextIdx]
  have hC5_e : ∀ e, e ∈ C5.edgeSet ↔ e = s(v0, v3) ∨ e = s(v3, w1) ∨ e = s(w1, w0) ∨ e = s(w0, v0) := by
    intro e; rw [mkCycle_edgeSet]; simp [Fin.exists_fin_succ, f5, nextIdx]
  have hC1_S : C1 = S := by
    ext u v
    · rw [mkCycle_verts, hS_eq.1]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [f1]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    · rw [← Subgraph.mem_edgeSet, ← Subgraph.mem_edgeSet, hC1_e, hS_eq.2]
  have hw0_nC1 : w0 ∉ C1.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f1] at hi <;> first | exact d0w0 hi | exact d1w0 hi | exact d2w0 hi | exact d3w0 hi
  have hw1_nC1 : w1 ∉ C1.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f1] at hi <;> first | exact d0w1 hi | exact d1w1 hi | exact d2w1 hi | exact d3w1 hi
  have hv2_nC2 : v2 ∉ C2.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f2] at hi <;> first | exact d02 hi | exact d12 hi | exact d2w0 hi.symm
  have hv3_nC2 : v3 ∉ C2.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f2] at hi <;> first | exact d03 hi | exact d13 hi | exact d3w0 hi.symm
  have hw1_nC2 : w1 ∉ C2.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f2] at hi <;> first | exact d0w1 hi | exact d1w1 hi | exact dw01 hi
  have hv0_nC3 : v0 ∉ C3.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f3] at hi <;> first | exact d02 hi.symm | exact d03 hi.symm | exact d0w1 hi.symm
  have hv1_nC3 : v1 ∉ C3.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f3] at hi <;> first | exact d12 hi.symm | exact d13 hi.symm | exact d1w1 hi.symm
  have hw0_nC3 : w0 ∉ C3.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f3] at hi <;> first | exact d2w0 hi | exact d3w0 hi | exact dw01 hi.symm
  have hv0_nC4 : v0 ∉ C4.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f4] at hi <;> first | exact d01 hi.symm | exact d02 hi.symm | exact d0w1 hi.symm | exact d0w0 hi.symm
  have hv3_nC4 : v3 ∉ C4.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f4] at hi <;> first | exact d13 hi | exact d23 hi | exact d3w1 hi.symm | exact d3w0 hi.symm
  have hv1_nC5 : v1 ∉ C5.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f5] at hi <;> first | exact d01 hi | exact d13 hi.symm | exact d1w1 hi.symm | exact d1w0 hi.symm
  have hv2_nC5 : v2 ∉ C5.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f5] at hi <;> first | exact d02 hi | exact d23 hi.symm | exact d2w1 hi.symm | exact d2w0 hi.symm
  have hne12 : C1 ≠ C2 := sub_ne_of_vert ⟨2, rfl⟩ hv2_nC2
  have hne13 : C1 ≠ C3 := sub_ne_of_vert ⟨0, rfl⟩ hv0_nC3
  have hne14 : C1 ≠ C4 := sub_ne_of_vert ⟨0, rfl⟩ hv0_nC4
  have hne15 : C1 ≠ C5 := sub_ne_of_vert ⟨1, rfl⟩ hv1_nC5
  have hne24 : C2 ≠ C4 := sub_ne_of_vert ⟨0, rfl⟩ hv0_nC4
  have hne25 : C2 ≠ C5 := sub_ne_of_vert ⟨1, rfl⟩ hv1_nC5
  have hne34 : C3 ≠ C4 := sub_ne_of_vert ⟨1, rfl⟩ hv3_nC4
  have hne35 : C3 ≠ C5 := sub_ne_of_vert ⟨0, rfl⟩ hv2_nC5
  have hne45 : C4 ≠ C5 := sub_ne_of_vert ⟨0, rfl⟩ hv1_nC5
  refine ⟨{C1, C2, C3, C4, C5}, ?_, ?_, ?_⟩
  · rintro C (rfl | rfl | rfl | rfl | rfl)
    · exact mkCycle_isCycle G (by omega) f1 hf1 ha1
    · exact mkCycle_isCycle G (by omega) f2 hf2 ha2
    · exact mkCycle_isCycle G (by omega) f3 hf3 ha3
    · exact mkCycle_isCycle G (by omega) f4 hf4 ha4
    · exact mkCycle_isCycle G (by omega) f5 hf5 ha5
  · intro e he
    rcases hedges e he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ncard_filter_eq_two hne12 (by simp) (by simp) ((hC1_e _).mpr (Or.inl rfl))
        ((hC2_e _).mpr (Or.inl rfl)) ?_
      rintro C (rfl | rfl | rfl | rfl | rfl) hP
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hP (not_mem_edgeSet_left hv0_nC3)
      · exact absurd hP (not_mem_edgeSet_left hv0_nC4)
      · exact absurd hP (not_mem_edgeSet_right hv1_nC5)
    · refine ncard_filter_eq_two hne14 (by simp) (by simp) ((hC1_e _).mpr (Or.inr (Or.inl rfl)))
        ((hC4_e _).mpr (Or.inl rfl)) ?_
      rintro C (rfl | rfl | rfl | rfl | rfl) hP
      · exact Or.inl rfl
      · exact absurd hP (not_mem_edgeSet_right hv2_nC2)
      · exact absurd hP (not_mem_edgeSet_left hv1_nC3)
      · exact Or.inr rfl
      · exact absurd hP (not_mem_edgeSet_left hv1_nC5)
    · refine ncard_filter_eq_two hne13 (by simp) (by simp)
        ((hC1_e _).mpr (Or.inr (Or.inr (Or.inl rfl))))
        ((hC3_e _).mpr (Or.inl rfl)) ?_
      rintro C (rfl | rfl | rfl | rfl | rfl) hP
      · exact Or.inl rfl
      · exact absurd hP (not_mem_edgeSet_left hv2_nC2)
      · exact Or.inr rfl
      · exact absurd hP (not_mem_edgeSet_right hv3_nC4)
      · exact absurd hP (not_mem_edgeSet_left hv2_nC5)
    · refine ncard_filter_eq_two hne15 (by simp) (by simp)
        ((hC1_e _).mpr (Or.inr (Or.inr (Or.inr rfl))))
        ((hC5_e _).mpr (Or.inl Sym2.eq_swap)) ?_
      rintro C (rfl | rfl | rfl | rfl | rfl) hP
      · exact Or.inl rfl
      · exact absurd hP (not_mem_edgeSet_left hv3_nC2)
      · exact absurd hP (not_mem_edgeSet_right hv0_nC3)
      · exact absurd hP (not_mem_edgeSet_left hv3_nC4)
      · exact Or.inr rfl
    · refine ncard_filter_eq_two hne25 (by simp) (by simp)
        ((hC2_e _).mpr (Or.inr (Or.inr rfl)))
        ((hC5_e _).mpr (Or.inr (Or.inr (Or.inr rfl)))) ?_
      rintro C (rfl | rfl | rfl | rfl | rfl) hP
      · exact absurd hP (not_mem_edgeSet_left hw0_nC1)
      · exact Or.inl rfl
      · exact absurd hP (not_mem_edgeSet_left hw0_nC3)
      · exact absurd hP (not_mem_edgeSet_right hv0_nC4)
      · exact Or.inr rfl
    · refine ncard_filter_eq_two hne24 (by simp) (by simp)
        ((hC2_e _).mpr (Or.inr (Or.inl Sym2.eq_swap)))
        ((hC4_e _).mpr (Or.inr (Or.inr (Or.inr rfl)))) ?_
      rintro C (rfl | rfl | rfl | rfl | rfl) hP
      · exact absurd hP (not_mem_edgeSet_left hw0_nC1)
      · exact Or.inl rfl
      · exact absurd hP (not_mem_edgeSet_left hw0_nC3)
      · exact Or.inr rfl
      · exact absurd hP (not_mem_edgeSet_right hv1_nC5)
    · refine ncard_filter_eq_two hne34 (by simp) (by simp)
        ((hC3_e _).mpr (Or.inr (Or.inr rfl)))
        ((hC4_e _).mpr (Or.inr (Or.inl Sym2.eq_swap))) ?_
      rintro C (rfl | rfl | rfl | rfl | rfl) hP
      · exact absurd hP (not_mem_edgeSet_left hw1_nC1)
      · exact absurd hP (not_mem_edgeSet_left hw1_nC2)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hP (not_mem_edgeSet_right hv2_nC5)
    · refine ncard_filter_eq_two hne35 (by simp) (by simp)
        ((hC3_e _).mpr (Or.inr (Or.inl Sym2.eq_swap)))
        ((hC5_e _).mpr (Or.inr (Or.inl Sym2.eq_swap))) ?_
      rintro C (rfl | rfl | rfl | rfl | rfl) hP
      · exact absurd hP (not_mem_edgeSet_left hw1_nC1)
      · exact absurd hP (not_mem_edgeSet_left hw1_nC2)
      · exact Or.inl rfl
      · exact absurd hP (not_mem_edgeSet_right hv3_nC4)
      · exact Or.inr rfl
    · refine ncard_filter_eq_two hne45 (by simp) (by simp)
        ((hC4_e _).mpr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
        ((hC5_e _).mpr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))) ?_
      rintro C (rfl | rfl | rfl | rfl | rfl) hP
      · exact absurd hP (not_mem_edgeSet_left hw0_nC1)
      · exact absurd hP (not_mem_edgeSet_right hw1_nC2)
      · exact absurd hP (not_mem_edgeSet_left hw0_nC3)
      · exact Or.inl rfl
      · exact Or.inr rfl
  · intro C hCS hC
    rw [huniqC C hCS hC, ← hC1_S]; simp

-- Explicit 4-cycle double cover for K_{3,3} with predefined 4-cycle S = (v0, v1, v2, v3)
-- where w0 is adjacent to {v0, v2} and w1 is adjacent to {v1, v3}.
private lemma cdc_k33_from_quad {V : Type*} (G : SimpleGraph V) (S : G.Subgraph)
    (v0 v1 v2 v3 w0 w1 : V)
    (hdist : [v0, v1, v2, v3, w0, w1].Nodup)
    (hv01 : G.Adj v0 v1) (hv12 : G.Adj v1 v2) (hv23 : G.Adj v2 v3) (hv30 : G.Adj v3 v0)
    (hw0v0 : G.Adj w0 v0) (hw0v2 : G.Adj w0 v2)
    (hw1v1 : G.Adj w1 v1) (hw1v3 : G.Adj w1 v3) (hw01 : G.Adj w0 w1)
    (hedges : ∀ e ∈ G.edgeSet, e = s(v0, v1) ∨ e = s(v1, v2) ∨ e = s(v2, v3) ∨ e = s(v3, v0) ∨
      e = s(w0, v0) ∨ e = s(w0, v2) ∨ e = s(w1, v1) ∨ e = s(w1, v3) ∨ e = s(w0, w1))
    (hS_eq : S.verts = {v0, v1, v2, v3} ∧
      ∀ e, e ∈ S.edgeSet ↔ e = s(v0, v1) ∨ e = s(v1, v2) ∨ e = s(v2, v3) ∨ e = s(v3, v0))
    (huniqC : ∀ C : G.Subgraph, C ≤ S → IsCycleSubgraph C → C = S) :
    ∃ 𝒞 : Set G.Subgraph, (∀ C ∈ 𝒞, IsCycleSubgraph C) ∧
      (∀ e ∈ G.edgeSet, {C ∈ 𝒞 | e ∈ C.edgeSet}.ncard = 2) ∧
      ∀ C : G.Subgraph, C ≤ S → IsCycleSubgraph C → C ∈ 𝒞 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true] at hdist
  rcases hdist with ⟨⟨d01, d02, d03, d0w0, d0w1⟩, ⟨d12, d13, d1w0, d1w1⟩,
    ⟨d23, d2w0, d2w1⟩, ⟨d3w0, d3w1⟩, dw01⟩
  let f1 : Fin 4 → V := ![v0, v1, v2, v3]
  let f2 : Fin 4 → V := ![v0, v1, w1, w0]
  let f3 : Fin 4 → V := ![v2, v3, w1, w0]
  let f4 : Fin 6 → V := ![v0, w0, v2, v1, w1, v3]
  have hf1 : Function.Injective f1 := inj4 d01 d02 d03 d12 d13 d23
  have hf2 : Function.Injective f2 := inj4 d01 d0w1 d0w0 d1w1 d1w0 (Ne.symm dw01)
  have hf3 : Function.Injective f3 := inj4 d23 d2w1 d2w0 d3w1 d3w0 (Ne.symm dw01)
  have hf4 : Function.Injective f4 :=
    inj6 d0w0 d02 d01 d0w1 d03 (Ne.symm d2w0) (Ne.symm d1w0) dw01 (Ne.symm d3w0) (Ne.symm d12) d2w1 d23 d1w1 d13 (Ne.symm d3w1)
  have ha1 : ∀ i : Fin 4, G.Adj (f1 i) (f1 (nextIdx (by omega) i)) := by
    intro i; fin_cases i <;> simpa [f1, nextIdx] using (by first | exact hv01 | exact hv12 | exact hv23 | exact hv30)
  have ha2 : ∀ i : Fin 4, G.Adj (f2 i) (f2 (nextIdx (by omega) i)) := by
    intro i; fin_cases i <;> simpa [f2, nextIdx] using (by first | exact hv01 | exact hw1v1.symm | exact hw01.symm | exact hw0v0)
  have ha3 : ∀ i : Fin 4, G.Adj (f3 i) (f3 (nextIdx (by omega) i)) := by
    intro i; fin_cases i <;> simpa [f3, nextIdx] using (by first | exact hv23 | exact hw1v3.symm | exact hw01.symm | exact hw0v2)
  have ha4 : ∀ i : Fin 6, G.Adj (f4 i) (f4 (nextIdx (by omega) i)) := by
    intro i; fin_cases i <;> simpa [f4, nextIdx] using
      (by first | exact hw0v0.symm | exact hw0v2 | exact hv12.symm | exact hw1v1.symm | exact hw1v3 | exact hv30)
  let C1 := mkCycle G (by omega) f1 ha1
  let C2 := mkCycle G (by omega) f2 ha2
  let C3 := mkCycle G (by omega) f3 ha3
  let C4 := mkCycle G (by omega) f4 ha4
  have hC1_e : ∀ e, e ∈ C1.edgeSet ↔ e = s(v0, v1) ∨ e = s(v1, v2) ∨ e = s(v2, v3) ∨ e = s(v3, v0) := by
    intro e; rw [mkCycle_edgeSet]; simp [Fin.exists_fin_succ, f1, nextIdx]
  have hC2_e : ∀ e, e ∈ C2.edgeSet ↔ e = s(v0, v1) ∨ e = s(v1, w1) ∨ e = s(w1, w0) ∨ e = s(w0, v0) := by
    intro e; rw [mkCycle_edgeSet]; simp [Fin.exists_fin_succ, f2, nextIdx]
  have hC3_e : ∀ e, e ∈ C3.edgeSet ↔ e = s(v2, v3) ∨ e = s(v3, w1) ∨ e = s(w1, w0) ∨ e = s(w0, v2) := by
    intro e; rw [mkCycle_edgeSet]; simp [Fin.exists_fin_succ, f3, nextIdx]
  have hC4_e : ∀ e, e ∈ C4.edgeSet ↔ e = s(v0, w0) ∨ e = s(w0, v2) ∨ e = s(v2, v1) ∨
      e = s(v1, w1) ∨ e = s(w1, v3) ∨ e = s(v3, v0) := by
    intro e; rw [mkCycle_edgeSet]; simp [Fin.exists_fin_succ, f4, nextIdx]
  have hC1_S : C1 = S := by
    ext u v
    · rw [mkCycle_verts, hS_eq.1]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [f1]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    · rw [← Subgraph.mem_edgeSet, ← Subgraph.mem_edgeSet, hC1_e, hS_eq.2]
  have hw0_nC1 : w0 ∉ C1.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f1] at hi <;> first | exact d0w0 hi | exact d1w0 hi | exact d2w0 hi | exact d3w0 hi
  have hw1_nC1 : w1 ∉ C1.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f1] at hi <;> first | exact d0w1 hi | exact d1w1 hi | exact d2w1 hi | exact d3w1 hi
  have hv2_nC2 : v2 ∉ C2.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f2] at hi <;> first | exact d02 hi | exact d12 hi | exact d2w1 hi.symm | exact d2w0 hi.symm
  have hv3_nC2 : v3 ∉ C2.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f2] at hi <;> first | exact d03 hi | exact d13 hi | exact d3w1 hi.symm | exact d3w0 hi.symm
  have hv0_nC3 : v0 ∉ C3.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f3] at hi <;> first | exact d02 hi.symm | exact d03 hi.symm | exact d0w1 hi.symm | exact d0w0 hi.symm
  have hv1_nC3 : v1 ∉ C3.verts := by rintro ⟨i, hi⟩; fin_cases i <;> simp [f3] at hi <;> first | exact d12 hi.symm | exact d13 hi.symm | exact d1w1 hi.symm | exact d1w0 hi.symm
  have hv0v1_nC4 : s(v0, v1) ∉ C4.edgeSet := by
    rw [hC4_e]
    rintro (h | h | h | h | h | h) <;> rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals first
      | exact d1w0 h2 | exact d0w0 h1 | exact d02 h1 | exact d12 h2 | exact d01 h1
      | exact d1w1 h2 | exact d0w1 h1 | exact d03 h1 | exact d13 h2
  have hv2v3_nC4 : s(v2, v3) ∉ C4.edgeSet := by
    rw [hC4_e]
    rintro (h | h | h | h | h | h) <;> rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals first
      | exact d02 h1.symm | exact d2w0 h1 | exact d3w0 h2 | exact d13 h2.symm
      | exact d12 h1.symm | exact d2w1 h1 | exact d3w1 h2 | exact d03 h2.symm
  have hw0w1_nC4 : s(w0, w1) ∉ C4.edgeSet := by
    rw [hC4_e]
    rintro (h | h | h | h | h | h) <;> rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals first
      | exact d0w0 h1.symm | exact d0w1 h2.symm | exact d2w1 h2.symm | exact d2w0 h1.symm
      | exact d1w0 h1.symm | exact d1w1 h2.symm | exact d3w1 h2.symm | exact d3w0 h1.symm
  have hne12 : C1 ≠ C2 := sub_ne_of_vert ⟨2, rfl⟩ hv2_nC2
  have hne13 : C1 ≠ C3 := sub_ne_of_vert ⟨0, rfl⟩ hv0_nC3
  have hne14 : C1 ≠ C4 := (sub_ne_of_vert (A := C4) ⟨1, rfl⟩ hw0_nC1).symm
  have hne23 : C2 ≠ C3 := sub_ne_of_vert ⟨0, rfl⟩ hv0_nC3
  have hne24 : C2 ≠ C4 := (sub_ne_of_vert (A := C4) ⟨2, rfl⟩ hv2_nC2).symm
  have hne34 : C3 ≠ C4 := (sub_ne_of_vert (A := C4) ⟨0, rfl⟩ hv0_nC3).symm
  refine ⟨{C1, C2, C3, C4}, ?_, ?_, ?_⟩
  · rintro C (rfl | rfl | rfl | rfl)
    · exact mkCycle_isCycle G (by omega) f1 hf1 ha1
    · exact mkCycle_isCycle G (by omega) f2 hf2 ha2
    · exact mkCycle_isCycle G (by omega) f3 hf3 ha3
    · exact mkCycle_isCycle G (by omega) f4 hf4 ha4
  · intro e he
    rcases hedges e he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ncard_filter_eq_two hne12 (by simp) (by simp) ((hC1_e _).mpr (Or.inl rfl))
        ((hC2_e _).mpr (Or.inl rfl)) ?_
      rintro C (rfl | rfl | rfl | rfl) hP
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hP (not_mem_edgeSet_left hv0_nC3)
      · exact absurd hP hv0v1_nC4
    · refine ncard_filter_eq_two hne14 (by simp) (by simp) ((hC1_e _).mpr (Or.inr (Or.inl rfl)))
        ((hC4_e _).mpr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))) ?_
      rintro C (rfl | rfl | rfl | rfl) hP
      · exact Or.inl rfl
      · exact absurd hP (not_mem_edgeSet_right hv2_nC2)
      · exact absurd hP (not_mem_edgeSet_left hv1_nC3)
      · exact Or.inr rfl
    · refine ncard_filter_eq_two hne13 (by simp) (by simp)
        ((hC1_e _).mpr (Or.inr (Or.inr (Or.inl rfl))))
        ((hC3_e _).mpr (Or.inl rfl)) ?_
      rintro C (rfl | rfl | rfl | rfl) hP
      · exact Or.inl rfl
      · exact absurd hP (not_mem_edgeSet_left hv2_nC2)
      · exact Or.inr rfl
      · exact absurd hP hv2v3_nC4
    · refine ncard_filter_eq_two hne14 (by simp) (by simp)
        ((hC1_e _).mpr (Or.inr (Or.inr (Or.inr rfl))))
        ((hC4_e _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) ?_
      rintro C (rfl | rfl | rfl | rfl) hP
      · exact Or.inl rfl
      · exact absurd hP (not_mem_edgeSet_left hv3_nC2)
      · exact absurd hP (not_mem_edgeSet_right hv0_nC3)
      · exact Or.inr rfl
    · refine ncard_filter_eq_two hne24 (by simp) (by simp)
        ((hC2_e _).mpr (Or.inr (Or.inr (Or.inr rfl))))
        ((hC4_e _).mpr (Or.inl Sym2.eq_swap)) ?_
      rintro C (rfl | rfl | rfl | rfl) hP
      · exact absurd hP (not_mem_edgeSet_left hw0_nC1)
      · exact Or.inl rfl
      · exact absurd hP (not_mem_edgeSet_right hv0_nC3)
      · exact Or.inr rfl
    · refine ncard_filter_eq_two hne34 (by simp) (by simp)
        ((hC3_e _).mpr (Or.inr (Or.inr (Or.inr rfl))))
        ((hC4_e _).mpr (Or.inr (Or.inl rfl))) ?_
      rintro C (rfl | rfl | rfl | rfl) hP
      · exact absurd hP (not_mem_edgeSet_left hw0_nC1)
      · exact absurd hP (not_mem_edgeSet_right hv2_nC2)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · refine ncard_filter_eq_two hne24 (by simp) (by simp)
        ((hC2_e _).mpr (Or.inr (Or.inl Sym2.eq_swap)))
        ((hC4_e _).mpr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))) ?_
      rintro C (rfl | rfl | rfl | rfl) hP
      · exact absurd hP (not_mem_edgeSet_left hw1_nC1)
      · exact Or.inl rfl
      · exact absurd hP (not_mem_edgeSet_right hv1_nC3)
      · exact Or.inr rfl
    · refine ncard_filter_eq_two hne34 (by simp) (by simp)
        ((hC3_e _).mpr (Or.inr (Or.inl Sym2.eq_swap)))
        ((hC4_e _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) ?_
      rintro C (rfl | rfl | rfl | rfl) hP
      · exact absurd hP (not_mem_edgeSet_left hw1_nC1)
      · exact absurd hP (not_mem_edgeSet_right hv3_nC2)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · refine ncard_filter_eq_two hne23 (by simp) (by simp)
        ((hC2_e _).mpr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
        ((hC3_e _).mpr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))) ?_
      rintro C (rfl | rfl | rfl | rfl) hP
      · exact absurd hP (not_mem_edgeSet_left hw0_nC1)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hP hw0w1_nC4
  · intro C hCS hC
    rw [huniqC C hCS hC, ← hC1_S]; simp

end ExplicitCovers

section Classification

private lemma case_card_three {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 6) (hreg : G.IsRegularOfDegree 3)
    (S : G.Subgraph) (hS2 : IsTwoRegular S) (hSV3 : (vertsF S).card = 3) :
    ∃ 𝒞 : Set G.Subgraph, (∀ C ∈ 𝒞, IsCycleSubgraph C) ∧
      (∀ e ∈ G.edgeSet, {C ∈ 𝒞 | e ∈ C.edgeSet}.ncard = 2) ∧
      ∀ C : G.Subgraph, C ≤ S → IsCycleSubgraph C → C ∈ 𝒞 := by
  set SV := vertsF S
  set W := Finset.univ \ SV
  obtain ⟨v0, v1, v2, hv01_ne, hv02_ne, hv12_ne, hSVeq⟩ := Finset.card_eq_three.mp hSV3
  have hv0SV : v0 ∈ SV := by rw [hSVeq]; simp
  have hv1SV : v1 ∈ SV := by rw [hSVeq]; simp
  have hv2SV : v2 ∈ SV := by rw [hSVeq]; simp
  have hv0_mem : v0 ∈ S.verts := mem_vertsF.mp hv0SV
  have hv1_mem : v1 ∈ S.verts := mem_vertsF.mp hv1SV
  have hv2_mem : v2 ∈ S.verts := mem_vertsF.mp hv2SV
  have hS_ns : ∀ v ∈ S.verts, nbS S v = SV.erase v := by
    intro v hv
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      have huv := mem_nbS.mp hu
      exact Finset.mem_erase.mpr ⟨(sadj_ne huv).symm, mem_vertsF.mpr (S.edge_vert (sadj_symm huv))⟩
    · rw [Finset.card_erase_of_mem (mem_vertsF.mpr hv), hSV3, nbS_card S hS2 hv]
  have hS01 : S.Adj v0 v1 := mem_nbS.mp (by rw [hS_ns v0 hv0_mem, hSVeq]; simp [hv01_ne.symm])
  have hS12 : S.Adj v1 v2 := mem_nbS.mp (by rw [hS_ns v1 hv1_mem, hSVeq]; simp [hv12_ne.symm])
  have hS20 : S.Adj v2 v0 := mem_nbS.mp (by rw [hS_ns v2 hv2_mem, hSVeq]; simp [hv02_ne])
  have hS_edge : ∀ e, e ∈ S.edgeSet ↔ e = s(v0, v1) ∨ e = s(v1, v2) ∨ e = s(v2, v0) := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      rw [Subgraph.mem_edgeSet]
      constructor
      · intro hab
        have ha : a ∈ SV := mem_vertsF.mpr (S.edge_vert hab)
        have hb : b ∈ SV := mem_vertsF.mpr (S.edge_vert (sadj_symm hab))
        have hne : a ≠ b := sadj_ne hab
        rw [hSVeq] at ha hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          simp at hne ⊢
      · rintro (h | h | h) <;> rw [Sym2.eq_iff] at h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hS01
        · exact sadj_symm hS01
        · exact hS12
        · exact sadj_symm hS12
        · exact hS20
        · exact sadj_symm hS20
  have hH_in_W : ∀ v ∈ S.verts, ∃! w, w ∈ W ∧ G.Adj v w := by
    intro v hv
    obtain ⟨w, hwEq⟩ := Finset.card_eq_one.mp (nbH_card_of_mem G hreg S hS2 hv)
    have hvw : G.Adj v w ∧ ¬ S.Adj v w := mem_nbH.mp (by rw [hwEq]; simp)
    have hwW : w ∈ W := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, fun hwSV => ?_⟩
      have hne : w ≠ v := (G.ne_of_adj hvw.1).symm
      have : w ∈ nbS S v := by rw [hS_ns v hv]; exact Finset.mem_erase.mpr ⟨hne, hwSV⟩
      exact hvw.2 (mem_nbS.mp this)
    refine ⟨w, ⟨hwW, hvw.1⟩, ?_⟩
    rintro z ⟨hzW, hvzG⟩
    have hvzNS : ¬ S.Adj v z :=
      fun h => (Finset.mem_sdiff.mp hzW).2 (mem_vertsF.mpr (S.edge_vert (sadj_symm h)))
    have hzH : z ∈ nbH G S v := mem_nbH.mpr ⟨hvzG, hvzNS⟩
    rw [hwEq, Finset.mem_singleton] at hzH; exact hzH
  obtain ⟨w0, ⟨hw0W, hm0⟩, hw0_uniq⟩ := hH_in_W v0 hv0_mem
  obtain ⟨w1, ⟨hw1W, hm1⟩, hw1_uniq⟩ := hH_in_W v1 hv1_mem
  obtain ⟨w2, ⟨hw2W, hm2⟩, hw2_uniq⟩ := hH_in_W v2 hv2_mem
  have hWcard : W.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV, hSV3]
  have hW_sub : W ⊆ {w0, w1, w2} := by
    intro x hxW
    have hx_deg : (nbG G x).card = 3 := by rw [nbG_card, hreg x]
    have hnot_sub : ¬ nbG G x ⊆ W.erase x := by
      intro hsub
      have := Finset.card_le_card hsub
      rw [hx_deg, Finset.card_erase_of_mem hxW, hWcard] at this
      omega
    obtain ⟨u, huG, huNW⟩ := Finset.not_subset.mp hnot_sub
    have hxu : G.Adj x u := mem_nbG.mp huG
    have hne : u ≠ x := (G.ne_of_adj hxu).symm
    have huSV : u ∈ SV := by
      by_contra hnu
      exact huNW (Finset.mem_erase.mpr ⟨hne, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnu⟩⟩)
    rw [hSVeq] at huSV
    simp only [Finset.mem_insert, Finset.mem_singleton] at huSV ⊢
    rcases huSV with rfl | rfl | rfl
    · left; exact hw0_uniq x ⟨hxW, hxu.symm⟩
    · right; left; exact hw1_uniq x ⟨hxW, hxu.symm⟩
    · right; right; exact hw2_uniq x ⟨hxW, hxu.symm⟩
  have hW_eq : W = {w0, w1, w2} :=
    Finset.eq_of_subset_of_card_le hW_sub (by
      calc ({w0, w1, w2} : Finset V).card ≤ ({w1, w2} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
        _ = W.card := by omega)
  have hW3 : ({w0, w1, w2} : Finset V).card = 3 := hW_eq ▸ hWcard
  have hw01_ne : w0 ≠ w1 := by
    intro h; subst h
    have : ({w0, w0, w2} : Finset V).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem (by simp)]; exact Finset.card_le_two
    omega
  have hw02_ne : w0 ≠ w2 := by
    intro h; subst h
    have : ({w0, w1, w0} : Finset V).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem (by simp)]; exact Finset.card_le_two
    omega
  have hw12_ne : w1 ≠ w2 := by
    intro h; subst h
    have : ({w0, w1, w1} : Finset V).card ≤ 2 := by
      have : ({w0, w1, w1} : Finset V) = {w0, w1} := by ext z; simp
      rw [this]; exact Finset.card_le_two
    omega
  have hw0_ns : nbG G w0 = {v0, w1, w2} := by
    have hsub : nbG G w0 ⊆ {v0, w1, w2} := by
      intro u hu
      have hwu : G.Adj w0 u := mem_nbG.mp hu
      have hne : u ≠ w0 := (G.ne_of_adj hwu).symm
      by_cases huW : u ∈ W
      · rw [hW_eq] at huW; simp only [Finset.mem_insert, Finset.mem_singleton] at huW ⊢
        rcases huW with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · have huSV : u ∈ SV := by
          by_contra hnu; exact huW (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnu⟩)
        rw [hSVeq] at huSV; simp only [Finset.mem_insert, Finset.mem_singleton] at huSV ⊢
        rcases huSV with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd (hw1_uniq w0 ⟨hw0W, hwu.symm⟩) hw01_ne
        · exact absurd (hw2_uniq w0 ⟨hw0W, hwu.symm⟩) hw02_ne
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [nbG_card, hreg w0]
    calc ({v0, w1, w2} : Finset V).card ≤ ({w1, w2} : Finset V).card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
  have hw1_ns : nbG G w1 = {v1, w0, w2} := by
    have hsub : nbG G w1 ⊆ {v1, w0, w2} := by
      intro u hu
      have hwu : G.Adj w1 u := mem_nbG.mp hu
      have hne : u ≠ w1 := (G.ne_of_adj hwu).symm
      by_cases huW : u ∈ W
      · rw [hW_eq] at huW; simp only [Finset.mem_insert, Finset.mem_singleton] at huW ⊢
        rcases huW with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd rfl hne
        · exact Or.inr (Or.inr rfl)
      · have huSV : u ∈ SV := by
          by_contra hnu; exact huW (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnu⟩)
        rw [hSVeq] at huSV; simp only [Finset.mem_insert, Finset.mem_singleton] at huSV ⊢
        rcases huSV with rfl | rfl | rfl
        · exact absurd (hw0_uniq w1 ⟨hw1W, hwu.symm⟩) hw01_ne.symm
        · exact Or.inl rfl
        · exact absurd (hw2_uniq w1 ⟨hw1W, hwu.symm⟩) hw12_ne
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [nbG_card, hreg w1]
    calc ({v1, w0, w2} : Finset V).card ≤ ({w0, w2} : Finset V).card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
  have hw01 : G.Adj w0 w1 := mem_nbG.mp (by rw [hw0_ns]; simp)
  have hw20 : G.Adj w2 w0 := (mem_nbG.mp (by rw [hw0_ns]; simp) : G.Adj w0 w2).symm
  have hw12 : G.Adj w1 w2 := mem_nbG.mp (by rw [hw1_ns]; simp)
  have hdisj : ∀ v ∈ SV, ∀ w ∈ W, v ≠ w := by
    intro v hv w hw hEq; subst hEq; exact (Finset.mem_sdiff.mp hw).2 hv
  have hdist : [v0, v1, v2, w0, w1, w2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hv01_ne, hv02_ne, hdisj v0 hv0SV w0 hw0W, hdisj v0 hv0SV w1 hw1W, hdisj v0 hv0SV w2 hw2W⟩,
      ⟨hv12_ne, hdisj v1 hv1SV w0 hw0W, hdisj v1 hv1SV w1 hw1W, hdisj v1 hv1SV w2 hw2W⟩,
      ⟨hdisj v2 hv2SV w0 hw0W, hdisj v2 hv2SV w1 hw1W, hdisj v2 hv2SV w2 hw2W⟩,
      ⟨hw01_ne, hw02_ne⟩, hw12_ne⟩
  have hedges : ∀ e ∈ G.edgeSet, e = s(v0, v1) ∨ e = s(v1, v2) ∨ e = s(v2, v0) ∨
      e = s(w0, w1) ∨ e = s(w1, w2) ∨ e = s(w2, w0) ∨
      e = s(v0, w0) ∨ e = s(v1, w1) ∨ e = s(v2, w2) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at he
      have hall : ∀ u : V, u = v0 ∨ u = v1 ∨ u = v2 ∨ u = w0 ∨ u = w1 ∨ u = w2 := by
        intro u
        by_cases hu : u ∈ SV
        · rw [hSVeq] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu; tauto
        · have huW : u ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩
          rw [hW_eq] at huW; simp only [Finset.mem_insert, Finset.mem_singleton] at huW; tauto
      rcases hall a with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hall b with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd he (G.loopless.irrefl _)
        | exact Or.inl rfl
        | exact Or.inl Sym2.eq_swap
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inl Sym2.eq_swap)
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))))))
        | (exfalso; exact hw01_ne (hw0_uniq _ ⟨hw1W, he⟩).symm)
        | (exfalso; exact hw02_ne (hw0_uniq _ ⟨hw2W, he⟩).symm)
        | (exfalso; exact hw01_ne (hw1_uniq _ ⟨hw0W, he⟩))
        | (exfalso; exact hw12_ne (hw1_uniq _ ⟨hw2W, he⟩).symm)
        | (exfalso; exact hw02_ne (hw2_uniq _ ⟨hw0W, he⟩))
        | (exfalso; exact hw12_ne (hw2_uniq _ ⟨hw1W, he⟩))
        | (exfalso; exact hw01_ne (hw0_uniq _ ⟨hw1W, he.symm⟩).symm)
        | (exfalso; exact hw02_ne (hw0_uniq _ ⟨hw2W, he.symm⟩).symm)
        | (exfalso; exact hw01_ne (hw1_uniq _ ⟨hw0W, he.symm⟩))
        | (exfalso; exact hw12_ne (hw1_uniq _ ⟨hw2W, he.symm⟩).symm)
        | (exfalso; exact hw02_ne (hw2_uniq _ ⟨hw0W, he.symm⟩))
        | (exfalso; exact hw12_ne (hw2_uniq _ ⟨hw1W, he.symm⟩))
  have hS_verts : S.verts = {v0, v1, v2} := by
    ext u; rw [← mem_vertsF]; change u ∈ SV ↔ _; rw [hSVeq]; simp
  exact cdc_prism_from_tri G S v0 v1 v2 w0 w1 w2 hdist
    (S.adj_sub hS01) (S.adj_sub hS12) (S.adj_sub hS20) hw01 hw12 hw20 hm0 hm1 hm2
    hedges ⟨hS_verts, hS_edge⟩ (cycle_le_eq_of_card_le_four S hS2 (by change SV.card ≤ 4; omega))

private lemma case_card_four {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 6) (hreg : G.IsRegularOfDegree 3)
    (S : G.Subgraph) (hS2 : IsTwoRegular S) (hSV4 : (vertsF S).card = 4) :
    ∃ 𝒞 : Set G.Subgraph, (∀ C ∈ 𝒞, IsCycleSubgraph C) ∧
      (∀ e ∈ G.edgeSet, {C ∈ 𝒞 | e ∈ C.edgeSet}.ncard = 2) ∧
      ∀ C : G.Subgraph, C ≤ S → IsCycleSubgraph C → C ∈ 𝒞 := by
  set SV := vertsF S
  set W := Finset.univ \ SV
  obtain ⟨v0, hv0SV⟩ := Finset.card_pos.mp (by omega : 0 < SV.card)
  have hv0_mem : v0 ∈ S.verts := mem_vertsF.mp hv0SV
  obtain ⟨v1, v3, hv13_ne, hns0⟩ := Finset.card_eq_two.mp (nbS_card S hS2 hv0_mem)
  have hS01 : S.Adj v0 v1 := mem_nbS.mp (by rw [hns0]; simp)
  have hS03 : S.Adj v0 v3 := mem_nbS.mp (by rw [hns0]; simp)
  have hv01_ne : v0 ≠ v1 := sadj_ne hS01
  have hv03_ne : v0 ≠ v3 := sadj_ne hS03
  have hv1SV : v1 ∈ SV := mem_vertsF.mpr (S.edge_vert (sadj_symm hS01))
  have hv3SV : v3 ∈ SV := mem_vertsF.mpr (S.edge_vert (sadj_symm hS03))
  have h3sub : ({v0, v1, v3} : Finset V) ⊆ SV := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have h3card : ({v0, v1, v3} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hv01_ne, hv03_ne]),
      Finset.card_insert_of_notMem (by simp [hv13_ne]), Finset.card_singleton]
  have hrem1 : (SV \ {v0, v1, v3}).card = 1 := by
    rw [Finset.card_sdiff_of_subset h3sub, hSV4, h3card]
  obtain ⟨v2, hv2Eq⟩ := Finset.card_eq_one.mp hrem1
  have hv2_in : v2 ∈ SV \ {v0, v1, v3} := by rw [hv2Eq]; simp
  have hv2SV : v2 ∈ SV := (Finset.mem_sdiff.mp hv2_in).1
  have hv2_mem : v2 ∈ S.verts := mem_vertsF.mp hv2SV
  have hv2_not3 : v2 ∉ ({v0, v1, v3} : Finset V) := (Finset.mem_sdiff.mp hv2_in).2
  have hv02_ne : v0 ≠ v2 := fun h => hv2_not3 (by simp [h])
  have hv12_ne : v1 ≠ v2 := fun h => hv2_not3 (by simp [h])
  have hv23_ne : v2 ≠ v3 := fun h => hv2_not3 (by simp [h])
  have hSVeq : SV = {v0, v1, v2, v3} := by
    ext u
    constructor
    · intro hu
      by_cases h3 : u ∈ ({v0, v1, v3} : Finset V)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h3 ⊢; tauto
      · have : u ∈ SV \ {v0, v1, v3} := Finset.mem_sdiff.mpr ⟨hu, h3⟩
        rw [hv2Eq, Finset.mem_singleton] at this; simp [this]
    · intro hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
  have hns2 : nbS S v2 = {v1, v3} := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      have h2u : S.Adj v2 u := mem_nbS.mp hu
      have huSV : u ∈ SV := mem_vertsF.mpr (S.edge_vert (sadj_symm h2u))
      rw [hSVeq] at huSV
      simp only [Finset.mem_insert, Finset.mem_singleton] at huSV ⊢
      rcases huSV with hu0 | hu1 | hu2 | hu3
      · exfalso
        have : v2 ∈ nbS S v0 := mem_nbS.mpr (sadj_symm (hu0 ▸ h2u))
        rw [hns0] at this; simp [hv12_ne.symm, hv23_ne] at this
      · exact Or.inl hu1
      · exact absurd (hu2 ▸ h2u) (sadj_irrefl v2)
      · exact Or.inr hu3
    · rw [Finset.card_pair hv13_ne, nbS_card S hS2 hv2_mem]
  have hS12 : S.Adj v1 v2 := sadj_symm (mem_nbS.mp (by rw [hns2]; simp))
  have hS23 : S.Adj v2 v3 := mem_nbS.mp (by rw [hns2]; simp)
  have hS30 : S.Adj v3 v0 := sadj_symm hS03
  have hns1 : nbS S v1 = {v0, v2} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [mem_nbS]
      rcases hu with rfl | rfl
      · exact sadj_symm hS01
      · exact hS12
    · rw [nbS_card S hS2 (mem_vertsF.mp hv1SV), Finset.card_pair hv02_ne]
  have hns3 : nbS S v3 = {v0, v2} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [mem_nbS]
      rcases hu with rfl | rfl
      · exact hS30
      · exact sadj_symm hS23
    · rw [nbS_card S hS2 (mem_vertsF.mp hv3SV), Finset.card_pair hv02_ne]
  have hS_edge : ∀ e, e ∈ S.edgeSet ↔ e = s(v0, v1) ∨ e = s(v1, v2) ∨ e = s(v2, v3) ∨ e = s(v3, v0) := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      rw [Subgraph.mem_edgeSet]
      constructor
      · intro hab
        have ha : a ∈ SV := mem_vertsF.mpr (S.edge_vert hab)
        rw [hSVeq] at ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ha0 | ha1 | ha2 | ha3
        · rw [ha0] at hab ⊢
          have hb : b ∈ nbS S v0 := mem_nbS.mpr hab
          rw [hns0] at hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with hb1 | hb3
          · rw [hb1]; exact Or.inl rfl
          · rw [hb3]; exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
        · rw [ha1] at hab ⊢
          have hb : b ∈ nbS S v1 := mem_nbS.mpr hab
          rw [hns1] at hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with hb0 | hb2
          · rw [hb0]; exact Or.inl Sym2.eq_swap
          · rw [hb2]; exact Or.inr (Or.inl rfl)
        · rw [ha2] at hab ⊢
          have hb : b ∈ nbS S v2 := mem_nbS.mpr hab
          rw [hns2] at hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with hb1 | hb3
          · rw [hb1]; exact Or.inr (Or.inl Sym2.eq_swap)
          · rw [hb3]; exact Or.inr (Or.inr (Or.inl rfl))
        · rw [ha3] at hab ⊢
          have hb : b ∈ nbS S v3 := mem_nbS.mpr hab
          rw [hns3] at hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with hb0 | hb2
          · rw [hb0]; exact Or.inr (Or.inr (Or.inr rfl))
          · rw [hb2]; exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · rintro (h | h | h | h) <;> rw [Sym2.eq_iff] at h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hS01
        · exact sadj_symm hS01
        · exact hS12
        · exact sadj_symm hS12
        · exact hS23
        · exact sadj_symm hS23
        · exact hS30
        · exact sadj_symm hS30
  have hWcard : W.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV, hSV4]
  obtain ⟨w0, w1, hw01_ne, hWeq⟩ := Finset.card_eq_two.mp hWcard
  have hw0W : w0 ∈ W := by rw [hWeq]; simp
  have hw1W : w1 ∈ W := by rw [hWeq]; simp
  let degW (v : V) : ℕ := (nbG G v ∩ W).card
  let degS (w : V) : ℕ := (nbG G w ∩ SV).card
  have hdegW_le : ∀ v ∈ SV, degW v ≤ 1 := by
    intro v hv
    have hdisj : Disjoint (nbG G v ∩ W) (nbS S v) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have huW := (Finset.mem_inter.mp hu1).2
      have huSV : u ∈ SV := mem_vertsF.mpr (S.edge_vert (sadj_symm (mem_nbS.mp hu2)))
      exact (Finset.mem_sdiff.mp huW).2 huSV
    have hunion_sub : (nbG G v ∩ W) ∪ nbS S v ⊆ nbG G v := by
      intro u hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact (Finset.mem_inter.mp h1).1
      · exact mem_nbG.mpr (S.adj_sub (mem_nbS.mp h2))
    have hle := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj, nbG_card, hreg v, nbS_card S hS2 (mem_vertsF.mp hv)] at hle
    exact Nat.le_of_add_le_add_right hle
  have hdegS_ge : ∀ w ∈ W, 2 ≤ degS w := by
    intro w hw
    have hsub : nbG G w ⊆ (nbG G w ∩ SV) ∪ (W.erase w) := by
      intro u hu
      have hne : u ≠ w := (G.ne_of_adj (mem_nbG.mp hu)).symm
      by_cases huSV : u ∈ SV
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huSV⟩)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huSV⟩⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [nbG_card, hreg w, Finset.card_erase_of_mem hw, hWcard] at hle
    dsimp only [degS]; omega
  have hdouble : (∑ v ∈ SV, degW v) = ∑ w ∈ W, degS w := by
    have hl : (∑ v ∈ SV, degW v) = ((SV ×ˢ W).filter fun p => G.Adj p.1 p.2).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro v _
      simp only [degW, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      congr 1; ext w; simp [mem_nbG, and_comm]
    have hr : (∑ w ∈ W, degS w) = ((SV ×ˢ W).filter fun p => G.Adj p.1 p.2).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      apply Finset.sum_congr rfl; intro w _
      simp only [degS, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      congr 1; ext v; simp [mem_nbG, SimpleGraph.adj_comm, and_comm]
    rw [hl, hr]
  have hsumW_le : ∑ v ∈ SV, degW v ≤ 4 := by
    calc ∑ v ∈ SV, degW v ≤ ∑ _v ∈ SV, 1 := Finset.sum_le_sum hdegW_le
      _ = 4 := by simp [hSV4]
  have hsumS_ge : 4 ≤ ∑ w ∈ W, degS w := by
    calc 4 = ∑ _w ∈ W, 2 := by simp [hWcard]
      _ ≤ ∑ w ∈ W, degS w := Finset.sum_le_sum hdegS_ge
  have hsum_eq4 : ∑ v ∈ SV, degW v = 4 := by omega
  have hdegW_eq1 : ∀ v ∈ SV, degW v = 1 := by
    intro v hv
    by_contra hne
    have hlt : degW v < 1 := lt_of_le_of_ne (hdegW_le v hv) hne
    have hsumlt : ∑ u ∈ SV, degW u < ∑ _u ∈ SV, 1 :=
      Finset.sum_lt_sum hdegW_le ⟨v, hv, hlt⟩
    simp [hSV4] at hsumlt; omega
  have hdegS_eq2 : ∀ w ∈ W, degS w = 2 := by
    intro w hw
    by_contra hne
    have hgt : 2 < degS w := lt_of_le_of_ne (hdegS_ge w hw) (Ne.symm hne)
    have hsumgt : ∑ _u ∈ W, 2 < ∑ u ∈ W, degS u :=
      Finset.sum_lt_sum hdegS_ge ⟨w, hw, hgt⟩
    simp [hWcard] at hsumgt; omega
  have hw01 : G.Adj w0 w1 := by
    have hnot_sub : ¬ nbG G w0 ⊆ nbG G w0 ∩ SV := by
      intro hsub
      have := Finset.card_le_card hsub
      rw [nbG_card, hreg w0] at this
      have h2 := hdegS_eq2 w0 hw0W
      change (nbG G w0 ∩ SV).card = 2 at h2
      omega
    obtain ⟨u, huG, huN⟩ := Finset.not_subset.mp hnot_sub
    have huNSV : u ∉ SV := fun h => huN (Finset.mem_inter.mpr ⟨huG, h⟩)
    have huW : u ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huNSV⟩
    have hne : u ≠ w0 := (G.ne_of_adj (mem_nbG.mp huG)).symm
    rw [hWeq] at huW; simp only [Finset.mem_insert, Finset.mem_singleton] at huW
    rcases huW with rfl | rfl
    · exact absurd rfl hne
    · exact mem_nbG.mp huG
  have hno_chord : ∀ u ∈ SV, ∀ v ∈ SV, G.Adj u v → S.Adj u v := by
    intro u hu v hv huv
    have hdisj : Disjoint (nbG G u ∩ W) (nbS S u) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz1).2).2
        (mem_vertsF.mpr (S.edge_vert (sadj_symm (mem_nbS.mp hz2))))
    have hunion_sub : (nbG G u ∩ W) ∪ nbS S u ⊆ nbG G u := by
      intro z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · exact (Finset.mem_inter.mp h1).1
      · exact mem_nbG.mpr (S.adj_sub (mem_nbS.mp h2))
    have hunion_eq := Finset.eq_of_subset_of_card_le hunion_sub (by
      rw [Finset.card_union_of_disjoint hdisj, nbG_card, hreg u, nbS_card S hS2 (mem_vertsF.mp hu)]
      have h1 := hdegW_eq1 u hu
      change (nbG G u ∩ W).card = 1 at h1
      omega)
    have hvmem : v ∈ (nbG G u ∩ W) ∪ nbS S u := by
      rw [hunion_eq]; exact mem_nbG.mpr huv
    rcases Finset.mem_union.mp hvmem with h1 | h2
    · exact absurd hv (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2
    · exact mem_nbS.mp h2
  have hv_adj_xor : ∀ v ∈ SV, (G.Adj w0 v ∧ ¬ G.Adj w1 v) ∨ (G.Adj w1 v ∧ ¬ G.Adj w0 v) := by
    intro v hv
    have h1 := hdegW_eq1 v hv
    change (nbG G v ∩ W).card = 1 at h1
    obtain ⟨w, hwEq⟩ := Finset.card_eq_one.mp h1
    have hw_in : w ∈ nbG G v ∩ W := by rw [hwEq]; simp
    have hvw : G.Adj v w := mem_nbG.mp (Finset.mem_inter.mp hw_in).1
    have hwW : w ∈ W := (Finset.mem_inter.mp hw_in).2
    rw [hWeq] at hwW; simp only [Finset.mem_insert, Finset.mem_singleton] at hwW
    rcases hwW with rfl | rfl
    · left; refine ⟨hvw.symm, fun h1v => ?_⟩
      have : w1 ∈ nbG G v ∩ W := Finset.mem_inter.mpr ⟨mem_nbG.mpr h1v.symm, hw1W⟩
      rw [hwEq, Finset.mem_singleton] at this; exact hw01_ne this.symm
    · right; refine ⟨hvw.symm, fun h0v => ?_⟩
      have : w0 ∈ nbG G v ∩ W := Finset.mem_inter.mpr ⟨mem_nbG.mpr h0v.symm, hw0W⟩
      rw [hwEq, Finset.mem_singleton] at this; exact hw01_ne this
  have hdisj : ∀ v ∈ SV, ∀ w ∈ W, v ≠ w := by
    intro v hv w hw hEq; subst hEq; exact (Finset.mem_sdiff.mp hw).2 hv
  have hS_verts : S.verts = {v0, v1, v2, v3} := by
    ext u; rw [← mem_vertsF]; change u ∈ SV ↔ _; rw [hSVeq]; simp
  have huniqC := cycle_le_eq_of_card_le_four S hS2 (by change SV.card ≤ 4; omega)
  have mk_hedges : ∀ (u0 u1 : V) (p0 p1 q0 q1 : V),
      ({u0, u1} : Finset V) = W →
      ({p0, p1, q0, q1} : Finset V) = SV →
      G.Adj u0 p0 → G.Adj u0 p1 → G.Adj u1 q0 → G.Adj u1 q1 →
      ¬ G.Adj u0 q0 → ¬ G.Adj u0 q1 → ¬ G.Adj u1 p0 → ¬ G.Adj u1 p1 →
      ∀ e ∈ G.edgeSet, e = s(v0, v1) ∨ e = s(v1, v2) ∨ e = s(v2, v3) ∨ e = s(v3, v0) ∨
        e = s(u0, p0) ∨ e = s(u0, p1) ∨ e = s(u1, q0) ∨ e = s(u1, q1) ∨ e = s(u0, u1) := by
    intro u0 u1 p0 p1 q0 q1 hWu hSVp _ _ _ _ hnuq0 hnuq1 hnup0 hnup1 e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at he
      by_cases ha : a ∈ SV <;> by_cases hb : b ∈ SV
      · have hSab : S.Adj a b := hno_chord a ha b hb he
        have := (hS_edge s(a, b)).mp (Subgraph.mem_edgeSet.mpr hSab)
        tauto
      · have hbW : b ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩
        rw [← hWu] at hbW; rw [← hSVp] at ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hbW
        rcases hbW with rfl | rfl <;> rcases ha with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))))
        · exact absurd he.symm hnuq0
        · exact absurd he.symm hnuq1
        · exact absurd he.symm hnup0
        · exact absurd he.symm hnup1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))))))
      · have haW : a ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩
        rw [← hWu] at haW; rw [← hSVp] at hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at haW hb
        rcases haW with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact absurd he hnuq0
        · exact absurd he hnuq1
        · exact absurd he hnup0
        · exact absurd he hnup1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · have haW : a ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩
        have hbW : b ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩
        rw [← hWu] at haW hbW
        simp only [Finset.mem_insert, Finset.mem_singleton] at haW hbW
        rcases haW with rfl | rfl <;> rcases hbW with rfl | rfl
        · exact absurd he (G.loopless.irrefl _)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))))))
        · exact absurd he (G.loopless.irrefl _)
  have hchoose : ∃ u0 u1 : V, ({u0, u1} : Finset V) = W ∧ u0 ≠ u1 ∧ G.Adj u0 u1 ∧
      G.Adj u0 v0 ∧ ¬ G.Adj u1 v0 ∧
      (∀ v ∈ SV, (G.Adj u0 v ∧ ¬ G.Adj u1 v) ∨ (G.Adj u1 v ∧ ¬ G.Adj u0 v)) ∧
      (nbG G u0 ∩ SV).card = 2 := by
    rcases hv_adj_xor v0 hv0SV with ⟨h0, hn1⟩ | ⟨h1, hn0⟩
    · exact ⟨w0, w1, hWeq.symm, hw01_ne, hw01, h0, hn1, hv_adj_xor, hdegS_eq2 w0 hw0W⟩
    · refine ⟨w1, w0, ?_, hw01_ne.symm, hw01.symm, h1, hn0, ?_, hdegS_eq2 w1 hw1W⟩
      · rw [hWeq]; ext z; simp [or_comm]
      · intro v hv; rcases hv_adj_xor v hv with h | h; exact Or.inr h; exact Or.inl h
  obtain ⟨u0, u1, hWu, hu01_ne, hu01, hu0v0, hnu1v0, hxor, hcard_u0⟩ := hchoose
  have hu0W : u0 ∈ W := by rw [← hWu]; simp
  have hu1W : u1 ∈ W := by rw [← hWu]; simp
  have hdist0 : [v0, v1, v2, v3, u0, u1].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hv01_ne, hv02_ne, hv03_ne, hdisj v0 hv0SV u0 hu0W, hdisj v0 hv0SV u1 hu1W⟩,
      ⟨hv12_ne, hv13_ne, hdisj v1 hv1SV u0 hu0W, hdisj v1 hv1SV u1 hu1W⟩,
      ⟨hv23_ne, hdisj v2 hv2SV u0 hu0W, hdisj v2 hv2SV u1 hu1W⟩,
      ⟨hdisj v3 hv3SV u0 hu0W, hdisj v3 hv3SV u1 hu1W⟩, hu01_ne⟩
  rcases hxor v1 hv1SV with ⟨hu0v1, hnu1v1⟩ | ⟨hu1v1, hnu0v1⟩
  · have hns_u0 : nbG G u0 ∩ SV = {v0, v1} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨mem_nbG.mpr hu0v0, hv0SV⟩
        · exact Finset.mem_inter.mpr ⟨mem_nbG.mpr hu0v1, hv1SV⟩
      · rw [hcard_u0, Finset.card_pair hv01_ne]
    have hnu0v2 : ¬ G.Adj u0 v2 := fun h => by
      have : v2 ∈ nbG G u0 ∩ SV := Finset.mem_inter.mpr ⟨mem_nbG.mpr h, hv2SV⟩
      rw [hns_u0] at this; simp [hv02_ne.symm, hv12_ne.symm] at this
    have hnu0v3 : ¬ G.Adj u0 v3 := fun h => by
      have : v3 ∈ nbG G u0 ∩ SV := Finset.mem_inter.mpr ⟨mem_nbG.mpr h, hv3SV⟩
      rw [hns_u0] at this; simp [hv03_ne.symm, hv13_ne.symm] at this
    have hu1v2 : G.Adj u1 v2 := by rcases hxor v2 hv2SV with ⟨h, _⟩ | ⟨h, _⟩; exact absurd h hnu0v2; exact h
    have hu1v3 : G.Adj u1 v3 := by rcases hxor v3 hv3SV with ⟨h, _⟩ | ⟨h, _⟩; exact absurd h hnu0v3; exact h
    exact cdc_prism_from_quad G S v0 v1 v2 v3 u0 u1 hdist0
      (S.adj_sub hS01) (S.adj_sub hS12) (S.adj_sub hS23) (S.adj_sub hS30)
      hu0v0 hu0v1 hu1v2 hu1v3 hu01
      (mk_hedges u0 u1 v0 v1 v2 v3 hWu hSVeq.symm hu0v0 hu0v1 hu1v2 hu1v3 hnu0v2 hnu0v3 hnu1v0 hnu1v1)
      ⟨hS_verts, hS_edge⟩ huniqC
  · rcases hxor v3 hv3SV with ⟨hu0v3, hnu1v3⟩ | ⟨hu1v3, hnu0v3⟩
    · have hns_u0 : nbG G u0 ∩ SV = {v0, v3} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨mem_nbG.mpr hu0v0, hv0SV⟩
          · exact Finset.mem_inter.mpr ⟨mem_nbG.mpr hu0v3, hv3SV⟩
        · rw [hcard_u0, Finset.card_pair hv03_ne]
      have hnu0v2 : ¬ G.Adj u0 v2 := fun h => by
        have : v2 ∈ nbG G u0 ∩ SV := Finset.mem_inter.mpr ⟨mem_nbG.mpr h, hv2SV⟩
        rw [hns_u0] at this; simp [hv02_ne.symm, hv23_ne] at this
      have hu1v2 : G.Adj u1 v2 := by rcases hxor v2 hv2SV with ⟨h, _⟩ | ⟨h, _⟩; exact absurd h hnu0v2; exact h
      have hdist_rev : [v0, v3, v2, v1, u0, u1].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hv03_ne, hv02_ne, hv01_ne, hdisj v0 hv0SV u0 hu0W, hdisj v0 hv0SV u1 hu1W⟩,
          ⟨hv23_ne.symm, hv13_ne.symm, hdisj v3 hv3SV u0 hu0W, hdisj v3 hv3SV u1 hu1W⟩,
          ⟨hv12_ne.symm, hdisj v2 hv2SV u0 hu0W, hdisj v2 hv2SV u1 hu1W⟩,
          ⟨hdisj v1 hv1SV u0 hu0W, hdisj v1 hv1SV u1 hu1W⟩, hu01_ne⟩
      have hSV_rev : ({v0, v3, v2, v1} : Finset V) = SV := by
        rw [hSVeq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
      have hS_verts_rev : S.verts = {v0, v3, v2, v1} := by
        rw [hS_verts]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
      have hS_edge_rev : ∀ e, e ∈ S.edgeSet ↔ e = s(v0, v3) ∨ e = s(v3, v2) ∨ e = s(v2, v1) ∨ e = s(v1, v0) := by
        intro e; rw [hS_edge]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
          · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact Or.inl Sym2.eq_swap
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
          · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact Or.inl Sym2.eq_swap
      have hedges_rev : ∀ e ∈ G.edgeSet, e = s(v0, v3) ∨ e = s(v3, v2) ∨ e = s(v2, v1) ∨ e = s(v1, v0) ∨
          e = s(u0, v0) ∨ e = s(u0, v3) ∨ e = s(u1, v2) ∨ e = s(u1, v1) ∨ e = s(u0, u1) := by
        intro e he
        have h := mk_hedges u0 u1 v0 v3 v2 v1 hWu hSV_rev hu0v0 hu0v3 hu1v2 hu1v1 hnu0v2 hnu0v1 hnu1v0 hnu1v3 e he
        rcases h with rfl | rfl | rfl | rfl | hrest
        · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
        · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inl Sym2.eq_swap
        · exact Or.inr (Or.inr (Or.inr (Or.inr hrest)))
      exact cdc_prism_from_quad G S v0 v3 v2 v1 u0 u1 hdist_rev
        (S.adj_sub hS03) (S.adj_sub (sadj_symm hS23)) (S.adj_sub (sadj_symm hS12)) (S.adj_sub (sadj_symm hS01))
        hu0v0 hu0v3 hu1v2 hu1v1 hu01 hedges_rev ⟨hS_verts_rev, hS_edge_rev⟩ huniqC
    · have hu0v2 : G.Adj u0 v2 := by
        by_contra hnu0v2
        have hsub : nbG G u0 ∩ SV ⊆ {v0} := by
          intro x hx
          have hxSV := (Finset.mem_inter.mp hx).2
          have hxu := mem_nbG.mp (Finset.mem_inter.mp hx).1
          rw [hSVeq] at hxSV; simp only [Finset.mem_insert, Finset.mem_singleton] at hxSV ⊢
          rcases hxSV with rfl | rfl | rfl | rfl
          · rfl
          · exact absurd hxu hnu0v1
          · exact absurd hxu hnu0v2
          · exact absurd hxu hnu0v3
        have := Finset.card_le_card hsub
        rw [hcard_u0, Finset.card_singleton] at this; omega
      have hnu1v2 : ¬ G.Adj u1 v2 := by
        rcases hxor v2 hv2SV with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact absurd hu0v2 h
      have hSV_k : ({v0, v2, v1, v3} : Finset V) = SV := by
        rw [hSVeq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
      exact cdc_k33_from_quad G S v0 v1 v2 v3 u0 u1 hdist0
        (S.adj_sub hS01) (S.adj_sub hS12) (S.adj_sub hS23) (S.adj_sub hS30)
        hu0v0 hu0v2 hu1v1 hu1v3 hu01
        (mk_hedges u0 u1 v0 v2 v1 v3 hWu hSV_k hu0v0 hu0v2 hu1v1 hu1v3 hnu0v1 hnu0v3 hnu1v0 hnu1v2)
        ⟨hS_verts, hS_edge⟩ huniqC

end Classification

theorem cdc6_H1 :
    OMA.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1_H2_R2.H1 := by
  intro V _ G _ hV _ _ hreg S hSne hS2 hdel
  rcases vertsF_card_three_or_four G hV hreg S hSne hS2 hdel with h3 | h4
  · exact case_card_three G hV hreg S hS2 h3
  · exact case_card_four G hV hreg S hS2 h4

end CDC6Proof

theorem OMA.solution :
    OMA.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1_H2_R2.H1 :=
  CDC6Proof.cdc6_H1
