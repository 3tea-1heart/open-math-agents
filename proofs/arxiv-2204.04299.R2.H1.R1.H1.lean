import OMAReductions.R_arxiv_2204_04299_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2204_04299_R2_H1_R1_H1

open OMA.S_arxiv_2204_04299 OMA.R_arxiv_2204_04299_R2_H1_R1 Finset

def IsEdgeColoring {V : Type*} (G : SimpleGraph V) {k : ℕ} (f : Sym2 V → Fin k) : Prop :=
  ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → f s(u, v) ≠ f s(u, w)

def EdgeColorable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : Sym2 V → Fin k, IsEdgeColoring G f

def deleteVert {V : Type*} (G : SimpleGraph V) (v0 : V) : SimpleGraph V where
  Adj x y := x ≠ v0 ∧ y ≠ v0 ∧ G.Adj x y
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

def delEdge {V : Type*} (G : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ s(u, v) ≠ s(a, b)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

section VertexDeletion

lemma deg_eq_of_isRealization {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsRealization G (fun _ => k)) (v : Fin n) : (G.neighborFinset v).card = k := by
  have h := hG v
  rw [← G.coe_neighborFinset, Set.ncard_coe_finset] at h
  exact h

lemma vertex_deletion_one_factors {n k : ℕ} (he : Even n) (hk : 1 ≤ k)
    {W : SimpleGraph (Fin n)} [DecidableRel W.Adj]
    (hW : IsRealization W (fun _ => k)) (v0 : Fin n)
    (hcol : EdgeColorable (deleteVert W v0) k) :
    HasDisjointOneFactors W k := by
  classical
  obtain ⟨f, hf⟩ := hcol
  let W' := deleteVert W v0
  let Mc (c : Fin k) : SimpleGraph (Fin n) :=
    { Adj := fun x y => W'.Adj x y ∧ f s(x, y) = c
      symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hMc_deg_le : ∀ (c : Fin k) (x : Fin n), ((Mc c).neighborFinset x).card ≤ 1 := by
    intro c x
    rw [Finset.card_le_one]
    intro y hy z hz
    rw [SimpleGraph.mem_neighborFinset] at hy hz
    by_contra hne
    exact hf x y z hy.1 hz.1 hne (hy.2.trans hz.2.symm)
  have hMc_v0 : ∀ c : Fin k, ((Mc c).neighborFinset v0).card = 0 := by
    intro c
    rw [Finset.card_eq_zero]
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
    intro h
    exact h.1.1 rfl
  let miss (c : Fin k) : Finset (Fin n) :=
    (Finset.univ.erase v0).filter (fun x => ((Mc c).neighborFinset x).card = 0)
  have hmiss_pos : ∀ c : Fin k, 1 ≤ (miss c).card := by
    intro c
    let matched := (Finset.univ.erase v0).filter (fun x => ((Mc c).neighborFinset x).card = 1)
    have hdisj : Disjoint matched (miss c) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [matched, miss, Finset.mem_filter] at hx1 hx2
      omega
    have hunion : matched ∪ miss c = Finset.univ.erase v0 := by
      ext x
      simp only [Finset.mem_union, matched, miss, Finset.mem_filter]
      have hle := hMc_deg_le c x
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hx
        by_cases h0 : ((Mc c).neighborFinset x).card = 0
        · exact Or.inr ⟨hx, h0⟩
        · exact Or.inl ⟨hx, by omega⟩
    have hsum_card : matched.card + (miss c).card = n - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion,
        Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin]
    have hmatched_even : Even matched.card := by
      have h1 : ∑ x : Fin n, (Mc c).degree x = 2 * (Mc c).edgeFinset.card :=
        SimpleGraph.sum_degrees_eq_twice_card_edges (Mc c)
      have h2 : ∑ x : Fin n, (Mc c).degree x = matched.card := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0)]
        have hv0deg : (Mc c).degree v0 = 0 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact hMc_v0 c
        rw [hv0deg, zero_add]
        have hsplit : ∑ x ∈ Finset.univ.erase v0, (Mc c).degree x =
            ∑ x ∈ matched, (Mc c).degree x + ∑ x ∈ miss c, (Mc c).degree x := by
          rw [← Finset.sum_union hdisj, hunion]
        rw [hsplit]
        have hm1 : ∑ x ∈ matched, (Mc c).degree x = matched.card := by
          have : ∀ x ∈ matched, (Mc c).degree x = 1 := by
            intro x hx
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact (Finset.mem_filter.mp hx).2
          rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
        have hm0 : ∑ x ∈ miss c, (Mc c).degree x = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact (Finset.mem_filter.mp hx).2
        rw [hm1, hm0, add_zero]
      exact ⟨(Mc c).edgeFinset.card, by omega⟩
    obtain ⟨m, hm⟩ := he
    obtain ⟨t, ht⟩ := hmatched_even
    have hn_pos : 1 ≤ n := Fin.pos v0
    omega
  have hx_miss_card : ∀ x ∈ Finset.univ.erase v0,
      (Finset.univ.filter (fun c : Fin k => x ∈ miss c)).card =
      if W.Adj v0 x then 1 else 0 := by
    intro x hx
    have hxv0 : x ≠ v0 := (Finset.mem_erase.mp hx).1
    let used : Finset (Fin k) := (W'.neighborFinset x).image (fun y => f s(x, y))
    have hinj : Set.InjOn (fun y => f s(x, y)) (W'.neighborFinset x) := by
      intro y hy z hz heq
      by_contra hne
      exact hf x y z ((W'.mem_neighborFinset x y).mp hy) ((W'.mem_neighborFinset x z).mp hz) hne heq
    have hused_card : used.card = (W'.neighborFinset x).card :=
      Finset.card_image_of_injOn hinj
    have hfilt_eq : Finset.univ.filter (fun c : Fin k => x ∈ miss c) = Finset.univ \ used := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, miss, hx, Finset.mem_sdiff, used,
        Finset.mem_image, SimpleGraph.mem_neighborFinset, not_exists, not_and]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      simp only [SimpleGraph.mem_neighborFinset, Mc, not_and]
    have hW'_deg : (W'.neighborFinset x).card = if W.Adj v0 x then k - 1 else k := by
      have heq : W'.neighborFinset x = (W.neighborFinset x).erase v0 := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
        change (x ≠ v0 ∧ y ≠ v0 ∧ W.Adj x y) ↔ (y ≠ v0 ∧ W.Adj x y)
        tauto
      rw [heq]
      by_cases h : W.Adj v0 x
      · have hmem : v0 ∈ W.neighborFinset x := (W.mem_neighborFinset x v0).mpr h.symm
        rw [if_pos h, Finset.card_erase_of_mem hmem, deg_eq_of_isRealization hW x]
      · have hnmem : v0 ∉ W.neighborFinset x := fun hm => h ((W.mem_neighborFinset x v0).mp hm).symm
        rw [if_neg h, Finset.erase_eq_of_notMem hnmem, deg_eq_of_isRealization hW x]
    rw [hfilt_eq, Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ, Fintype.card_fin,
      hused_card, hW'_deg]
    split_ifs <;> omega
  have hsum_miss : ∑ c : Fin k, (miss c).card = k := by
    have hswap : ∑ c : Fin k, (miss c).card =
        ∑ x ∈ Finset.univ.erase v0, (Finset.univ.filter (fun c : Fin k => x ∈ miss c)).card := by
      calc ∑ c : Fin k, (miss c).card
          = ∑ c : Fin k, ∑ x ∈ Finset.univ.erase v0, if x ∈ miss c then 1 else 0 := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← Finset.card_filter]
            congr 1
            ext x
            simp only [Finset.mem_filter]
            exact ⟨fun h => ⟨(Finset.mem_filter.mp h).1, h⟩, And.right⟩
        _ = ∑ x ∈ Finset.univ.erase v0, ∑ c : Fin k, if x ∈ miss c then 1 else 0 := Finset.sum_comm
        _ = ∑ x ∈ Finset.univ.erase v0, (Finset.univ.filter (fun c : Fin k => x ∈ miss c)).card := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.card_filter]
    rw [hswap, Finset.sum_congr rfl hx_miss_card]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hfeq : (Finset.univ.erase v0).filter (fun x => W.Adj v0 x) = W.neighborFinset v0 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        SimpleGraph.mem_neighborFinset]
      exact ⟨And.right, fun h => ⟨h.ne.symm, h⟩⟩
    rw [hfeq, deg_eq_of_isRealization hW v0]
  have hmiss_eq_one : ∀ c : Fin k, (miss c).card = 1 := by
    intro c
    by_contra hne
    have hgt : 2 ≤ (miss c).card := by have := hmiss_pos c; omega
    have hle : ∑ d ∈ (Finset.univ : Finset (Fin k)).erase c, 1 ≤
        ∑ d ∈ (Finset.univ : Finset (Fin k)).erase c, (miss d).card :=
      Finset.sum_le_sum fun d _ => hmiss_pos d
    have htot := hsum_miss
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at htot
    rw [Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin] at hle
    omega
  choose p hp using fun c => Finset.card_eq_one.mp (hmiss_eq_one c)
  have hp_mem : ∀ c, p c ∈ miss c := fun c => by rw [hp c]; exact Finset.mem_singleton_self _
  have hp_ne : ∀ c, p c ≠ v0 := fun c => (Finset.mem_erase.mp (Finset.mem_filter.mp (hp_mem c)).1).1
  have hp_adj : ∀ c, W.Adj v0 (p c) := by
    intro c
    have hcard := hx_miss_card (p c) (Finset.mem_filter.mp (hp_mem c)).1
    have hpos : 0 < (Finset.univ.filter (fun d : Fin k => p c ∈ miss d)).card :=
      Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hp_mem c⟩⟩
    split_ifs at hcard with hadj
    · exact hadj
    · omega
  have hp_inj : Function.Injective p := by
    intro c1 c2 heq
    have hcard := hx_miss_card (p c1) (Finset.mem_filter.mp (hp_mem c1)).1
    rw [if_pos (hp_adj c1)] at hcard
    have h1 : c1 ∈ Finset.univ.filter (fun d : Fin k => p c1 ∈ miss d) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ c1, hp_mem c1⟩
    have h2 : c2 ∈ Finset.univ.filter (fun d : Fin k => p c1 ∈ miss d) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ c2, heq ▸ hp_mem c2⟩
    exact Finset.card_le_one.mp hcard.le c1 h1 c2 h2
  let M (c : Fin k) : SimpleGraph (Fin n) :=
    { Adj := fun x y => (Mc c).Adj x y ∨ (x = v0 ∧ y = p c) ∨ (x = p c ∧ y = v0)
      symm := ⟨fun x y h => by
        rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      loopless := ⟨fun x h => by
        rcases h with h | ⟨rfl, h⟩ | ⟨h, rfl⟩
        · exact h.ne rfl
        · exact hp_ne c h.symm
        · exact hp_ne c h.symm⟩ }
  refine ⟨M, ?_, ?_⟩
  · intro c
    refine ⟨?_, ?_⟩
    · intro x y h
      rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h.1.2.2
      · exact hp_adj c
      · exact (hp_adj c).symm
    · intro x
      by_cases hxv0 : x = v0
      · subst hxv0
        refine ⟨p c, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
        intro y hy
        rcases hy with hy | ⟨_, rfl⟩ | ⟨h, _⟩
        · exact (hy.1.1 rfl).elim
        · rfl
        · exact (hp_ne c h.symm).elim
      · by_cases hxp : x = p c
        · subst hxp
          refine ⟨v0, Or.inr (Or.inr ⟨rfl, rfl⟩), ?_⟩
          intro y hy
          rcases hy with hy | ⟨h, _⟩ | ⟨_, rfl⟩
          · have h0 : ((Mc c).neighborFinset (p c)).card = 0 := (Finset.mem_filter.mp (hp_mem c)).2
            rw [Finset.card_eq_zero] at h0
            have hm : y ∈ (Mc c).neighborFinset (p c) := ((Mc c).mem_neighborFinset _ _).mpr hy
            rw [h0] at hm
            exact (Finset.notMem_empty y hm).elim
          · exact (hp_ne c h).elim
          · rfl
        · have hxnot : x ∉ miss c := by rw [hp c]; simp [hxp]
          have hpos : 0 < ((Mc c).neighborFinset x).card := by
            by_contra h0
            have h0' : ((Mc c).neighborFinset x).card = 0 := by omega
            exact hxnot (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxv0, Finset.mem_univ x⟩, h0'⟩)
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
          rw [SimpleGraph.mem_neighborFinset] at hy
          refine ⟨y, Or.inl hy, ?_⟩
          intro z hz
          rcases hz with hz | ⟨h, _⟩ | ⟨h, _⟩
          · exact Finset.card_le_one.mp (hMc_deg_le c x) z
              (((Mc c).mem_neighborFinset _ _).mpr hz) y
              (((Mc c).mem_neighborFinset _ _).mpr hy)
          · exact (hxv0 h).elim
          · exact (hxp h).elim
  · intro c1 c2 hne
    rw [SimpleGraph.disjoint_left]
    intro x y h1 h2
    rcases h1 with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h2 with h2 | ⟨h, _⟩ | ⟨_, h⟩
      · exact hne (h1.2.symm.trans h2.2)
      · exact h1.1.1 h
      · exact h1.1.2.1 h
    · rcases h2 with h2 | ⟨_, h⟩ | ⟨h, _⟩
      · exact h2.1.1 rfl
      · exact hne (hp_inj h)
      · exact hp_ne c2 h.symm
    · rcases h2 with h2 | ⟨h, _⟩ | ⟨h, _⟩
      · exact h2.1.2.1 rfl
      · exact hp_ne c1 h
      · exact hne (hp_inj h)

end VertexDeletion

section KempeAndVAL

open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma walk_cross_edge {G : SimpleGraph V} {S : Finset V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ u ∈ S, ∃ w ∉ S, G.Adj u w := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v c huv q ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, huv⟩

private lemma connected_component_deg_bound (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    2 * ((Finset.univ.filter (G.Reachable x)).card - 1) ≤
      ∑ v ∈ Finset.univ.filter (G.Reachable x), (G.neighborFinset v).card := by
  classical
  let C := Finset.univ.filter (G.Reachable x)
  suffices h : ∀ t : ℕ, ∀ S : Finset V, S ⊆ C → x ∈ S → C.card - S.card = t →
      2 * (S.card - 1) ≤ ∑ v ∈ S, ((G.neighborFinset v) ∩ S).card →
      2 * (C.card - 1) ≤ ∑ v ∈ C, ((G.neighborFinset v) ∩ C).card by
    have hxC : x ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ x, SimpleGraph.Reachable.refl x⟩
    have hbase := h (C.card - 1) {x} (Finset.singleton_subset_iff.mpr hxC)
      (Finset.mem_singleton_self x) (by simp) (by simp)
    exact hbase.trans (Finset.sum_le_sum fun v _ => Finset.card_le_card Finset.inter_subset_left)
  intro t
  induction t with
  | zero =>
    intro S hSC _ hdiff hsum
    have hle := Finset.card_le_card hSC
    have hEq : S = C := Finset.eq_of_subset_of_card_le hSC (by omega)
    rwa [← hEq]
  | succ t ih =>
    intro S hSC hxS hdiff hsum
    have hlt : S.card < C.card := by
      have := Finset.card_le_card hSC; omega
    obtain ⟨z, hzC, hzS⟩ : ∃ z ∈ C, z ∉ S := by
      by_contra hall
      push_neg at hall
      have := Finset.card_le_card (show C ⊆ S from hall)
      omega
    have hreach : G.Reachable x z := (Finset.mem_filter.mp hzC).2
    obtain ⟨p⟩ := hreach
    obtain ⟨u, huS, w, hwS, huw⟩ := walk_cross_edge p hxS hzS
    have hwC : w ∈ C := by
      have huC : G.Reachable x u := (Finset.mem_filter.mp (hSC huS)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, huC.trans (SimpleGraph.Adj.reachable huw)⟩
    let S' := insert w S
    have hS'C : S' ⊆ C := Finset.insert_subset hwC hSC
    have hxS' : x ∈ S' := Finset.mem_insert_of_mem hxS
    have hS'card : S'.card = S.card + 1 := Finset.card_insert_of_notMem hwS
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hxS⟩
    have hsum' : 2 * (S'.card - 1) ≤ ∑ v ∈ S', ((G.neighborFinset v) ∩ S').card := by
      rw [Finset.sum_insert hwS]
      have hw_ge : 1 ≤ (G.neighborFinset w ∩ S').card :=
        Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset w u).mpr huw.symm, Finset.mem_insert_of_mem huS⟩⟩
      have hu_gt : (G.neighborFinset u ∩ S).card + 1 ≤ (G.neighborFinset u ∩ S').card := by
        have hsub : insert w (G.neighborFinset u ∩ S) ⊆ G.neighborFinset u ∩ S' := by
          intro a ha
          rcases Finset.mem_insert.mp ha with ha' | ha'
          · rw [ha']; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr huw, Finset.mem_insert_self _ _⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha').1,
              Finset.mem_insert_of_mem (Finset.mem_inter.mp ha').2⟩
        have hwnot : w ∉ G.neighborFinset u ∩ S := fun h => hwS (Finset.mem_inter.mp h).2
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_insert_of_notMem hwnot] at hc
      have hrest : ∑ v ∈ S.erase u, (G.neighborFinset v ∩ S).card ≤
          ∑ v ∈ S.erase u, (G.neighborFinset v ∩ S').card :=
        Finset.sum_le_sum fun v _ => Finset.card_le_card
          (Finset.inter_subset_inter_left (Finset.subset_insert w S))
      have hsplit1 := (Finset.add_sum_erase S (fun v => (G.neighborFinset v ∩ S).card) huS).symm
      have hsplit2 := (Finset.add_sum_erase S (fun v => (G.neighborFinset v ∩ S').card) huS).symm
      omega
    exact ih S' hS'C hxS' (by omega) hsum'

/-- In a graph of max degree <= 2, no connected component contains 3 distinct vertices of deg <= 1. -/
private lemma max_deg_two_at_most_two_endpoints (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmax : ∀ v : V, (G.neighborFinset v).card ≤ 2)
    {x u v : V} (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v)
    (hx1 : (G.neighborFinset x).card ≤ 1)
    (hu1 : (G.neighborFinset u).card ≤ 1)
    (hv1 : (G.neighborFinset v).card ≤ 1)
    (hru : G.Reachable x u) (hrv : G.Reachable x v) : False := by
  let C := Finset.univ.filter (G.Reachable x)
  have hbound : 2 * (C.card - 1) ≤ ∑ w ∈ C, (G.neighborFinset w).card :=
    connected_component_deg_bound G x
  let T : Finset V := {x, u, v}
  have hTC : T ⊆ C := by
    intro w hw
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrv⟩
  have hTcard : T.card = 3 := by simp [T, hxu, hxv, huv]
  have hsum_split : ∑ w ∈ C, (G.neighborFinset w).card =
      ∑ w ∈ T, (G.neighborFinset w).card + ∑ w ∈ C \ T, (G.neighborFinset w).card := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hTC]
  have hTsum : ∑ w ∈ T, (G.neighborFinset w).card ≤ 3 := by
    have h1 : ∀ w ∈ T, (G.neighborFinset w).card ≤ 1 := by
      intro w hw
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    calc ∑ w ∈ T, (G.neighborFinset w).card
        ≤ ∑ _w ∈ T, 1 := Finset.sum_le_sum h1
      _ = T.card := by simp
      _ = 3 := hTcard
  have hRsum : ∑ w ∈ C \ T, (G.neighborFinset w).card ≤ 2 * (C.card - 3) := by
    calc ∑ w ∈ C \ T, (G.neighborFinset w).card
        ≤ ∑ _w ∈ C \ T, 2 := Finset.sum_le_sum fun w _ => hmax w
      _ = (C \ T).card * 2 := by simp
      _ = 2 * (C.card - 3) := by rw [Finset.card_sdiff_of_subset hTC, hTcard]; ring
  have hCge : 3 ≤ C.card := by rw [← hTcard]; exact Finset.card_le_card hTC
  omega

/-- Free colors at vertex v in coloring g of G. -/
def freeColors {k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (g : Sym2 V → Fin k) (v : V) :
    Finset (Fin k) :=
  Finset.univ.filter (fun c => ∀ w, G.Adj v w → g s(v, w) ≠ c)

lemma card_freeColors {k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    {g : Sym2 V → Fin k} (hg : IsEdgeColoring G g) (v : V) :
    (freeColors G g v).card + (G.neighborFinset v).card = k := by
  classical
  let used := (G.neighborFinset v).image (fun w => g s(v, w))
  have hinj : Set.InjOn (fun w => g s(v, w)) (G.neighborFinset v) := by
    intro a ha b hb heq
    by_contra hne
    exact hg v a b ((G.mem_neighborFinset v a).mp ha) ((G.mem_neighborFinset v b).mp hb) hne heq
  have hused_card : used.card = (G.neighborFinset v).card := Finset.card_image_of_injOn hinj
  have heq : freeColors G g v = Finset.univ \ used := by
    ext c
    simp only [freeColors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, used,
      Finset.mem_image, SimpleGraph.mem_neighborFinset, not_exists, not_and]
  rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ, Fintype.card_fin,
    hused_card]
  have hle : used.card ≤ k := by
    calc used.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ used
      _ = k := by simp
  omega

/-- A Vizing fan at x starting from y in H' = delEdge H x y under coloring g. -/
def IsFan {k : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj] (x y : V)
    (g : Sym2 V → Fin k) (L : List V) : Prop :=
  L.Nodup ∧ (∀ z ∈ L, H.Adj x z) ∧ (∃ h : L ≠ [], L.head h = y) ∧
    (∀ (i : ℕ) (hi : i + 1 < L.length),
      g s(x, L[i + 1]) ∈ freeColors (delEdge H x y) g L[i])

/-- Fan shifting: in any non-k-colorable graph H, a fan's last vertex cannot share a free color with x. -/
lemma fan_shift_disjoint {k : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj]
    (hnc : ¬ EdgeColorable H k) (x : V) :
    ∀ (m : ℕ) (y : V) (_hxy : H.Adj x y) (g : Sym2 V → Fin k)
      (_hg : IsEdgeColoring (delEdge H x y) g)
      (L : List V) (_hL : IsFan H x y g L) (_hlen : L.length = m + 1)
      (c : Fin k), c ∈ freeColors (delEdge H x y) g x →
      c ∉ freeColors (delEdge H x y) g (L.getLast (by intro h; simp [h] at _hlen)) := by
  classical
  intro m
  induction m with
  | zero =>
    intro y hxy g hg L hL hlen c hcx hclast
    obtain ⟨_, _, ⟨hne, hhead⟩, _⟩ := hL
    have hLy : L = [y] := by
      cases L with
      | nil => simp at hlen
      | cons a t =>
        simp only [List.length_cons, Nat.add_right_cancel_iff, List.length_eq_zero_iff] at hlen
        subst hlen
        simp only [List.head_cons] at hhead
        subst a
        rfl
    have hcy : c ∈ freeColors (delEdge H x y) g y := by
      simpa [hLy] using hclast
    simp only [freeColors, Finset.mem_filter, Finset.mem_univ, true_and] at hcx hcy
    apply hnc
    refine ⟨fun e => if e = s(x, y) then c else g e, ?_⟩
    intro u v w huv huw hvw
    by_cases he1 : s(u, v) = s(x, y)
    · have he2 : s(u, w) ≠ s(x, y) := by
        intro h
        have := Sym2.eq_iff.mp (he1.trans h.symm)
        rcases this with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · exact hvw rfl
        · exact huv.ne rfl
      dsimp only
      rw [if_pos he1, if_neg he2]
      have huw' : (delEdge H x y).Adj u w := ⟨huw, he2⟩
      rw [Sym2.eq_iff] at he1
      rcases he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hcx w huw').symm
      · exact (hcy w huw').symm
    · by_cases he2 : s(u, w) = s(x, y)
      · dsimp only
        rw [if_neg he1, if_pos he2]
        have huv' : (delEdge H x y).Adj u v := ⟨huv, he1⟩
        rw [Sym2.eq_iff] at he2
        rcases he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcx v huv'
        · exact hcy v huv'
      · dsimp only
        rw [if_neg he1, if_neg he2]
        exact hg u v w ⟨huv, he1⟩ ⟨huw, he2⟩ hvw
  | succ m ih =>
    intro y hxy g hg L hL hlen c hcx hclast
    obtain ⟨hnodup, hadj, ⟨hne, hhead⟩, hstep⟩ := hL
    cases L with
    | nil => simp at hlen
    | cons a rest =>
      simp only [List.head_cons] at hhead
      subst a
      cases rest with
      | nil => simp at hlen
      | cons y1 tail =>
        have hxy1 : H.Adj x y1 := hadj y1 (by simp)
        have hyy1 : y ≠ y1 := by
          have := (List.nodup_cons.mp hnodup).1
          intro h; subst h; exact this List.mem_cons_self
        have hc1_free : g s(x, y1) ∈ freeColors (delEdge H x y) g y := by
          have hs := hstep 0 (by simp [List.length_cons])
          simpa using hs
        have hxy1' : (delEdge H x y).Adj x y1 :=
          ⟨hxy1, fun h => by
            rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
            · exact hyy1 h'.symm
            · exact hxy.ne h'⟩
        let c1 := g s(x, y1)
        let g1 : Sym2 V → Fin k := fun e => if e = s(x, y) then c1 else g e
        have hg1 : IsEdgeColoring (delEdge H x y1) g1 := by
          intro u v w huv huw hvw
          by_cases he1 : s(u, v) = s(x, y)
          · have he2 : s(u, w) ≠ s(x, y) := by
              intro h
              have := Sym2.eq_iff.mp (he1.trans h.symm)
              rcases this with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
              · exact hvw rfl
              · exact huv.1.ne rfl
            dsimp only [g1]
            rw [if_pos he1, if_neg he2]
            rw [Sym2.eq_iff] at he1
            rcases he1 with ⟨hux, hvy⟩ | ⟨huy, hvx⟩
            · subst u; subst v
              have hwy1 : w ≠ y1 := fun h => huw.2 (by rw [h])
              exact hg x y1 w hxy1' ⟨huw.1, he2⟩ hwy1.symm
            · subst u; subst v
              exact ((Finset.mem_filter.mp hc1_free).2 w ⟨huw.1, he2⟩).symm
          · by_cases he2 : s(u, w) = s(x, y)
            · dsimp only [g1]
              rw [if_neg he1, if_pos he2]
              rw [Sym2.eq_iff] at he2
              rcases he2 with ⟨hux, hwy⟩ | ⟨huy, hwx⟩
              · subst u; subst w
                have hvy1 : v ≠ y1 := fun h => huv.2 (by rw [h])
                exact hg x v y1 ⟨huv.1, he1⟩ hxy1' hvy1
              · subst u; subst w
                exact (Finset.mem_filter.mp hc1_free).2 v ⟨huv.1, he1⟩
            · dsimp only [g1]
              rw [if_neg he1, if_neg he2]
              exact hg u v w ⟨huv.1, he1⟩ ⟨huw.1, he2⟩ hvw
        have hfree_x : c ∈ freeColors (delEdge H x y1) g1 x := by
          rw [freeColors, Finset.mem_filter]
          refine ⟨Finset.mem_univ c, fun w hw => ?_⟩
          dsimp only [g1]
          by_cases he : s(x, w) = s(x, y)
          · rw [if_pos he]
            exact (Finset.mem_filter.mp hcx).2 y1 hxy1'
          · rw [if_neg he]
            exact (Finset.mem_filter.mp hcx).2 w ⟨hw.1, he⟩
        have hfree_sub : ∀ z ∈ (y1 :: tail),
            freeColors (delEdge H x y) g z ⊆ freeColors (delEdge H x y1) g1 z := by
          intro z hz d hd
          have hzy : z ≠ y := by
            have := List.nodup_cons.mp hnodup
            exact fun h => this.1 (h ▸ hz)
          rw [freeColors, Finset.mem_filter] at hd ⊢
          refine ⟨Finset.mem_univ d, fun w hw => ?_⟩
          have he : s(z, w) ≠ s(x, y) := by
            intro h
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact (hadj z (List.mem_cons_of_mem y hz)).ne h1.symm
            · exact hzy h1
          dsimp only [g1]
          rw [if_neg he]
          exact hd.2 w ⟨hw.1, he⟩
        have hL1 : IsFan H x y1 g1 (y1 :: tail) := by
          refine ⟨(List.nodup_cons.mp hnodup).2, fun z hz => hadj z (List.mem_cons_of_mem y hz),
            ⟨List.cons_ne_nil _ _, rfl⟩, ?_⟩
          intro i hi
          have hs := hstep (i + 1) (by simpa using hi)
          have hmem : (y1 :: tail)[i] ∈ y1 :: tail := List.getElem_mem _
          have hne_xy : s(x, (y1 :: tail)[i + 1]) ≠ s(x, y) := by
            intro h
            have hzmem : (y1 :: tail)[i + 1] ∈ y1 :: tail := List.getElem_mem _
            have hzy : (y1 :: tail)[i + 1] ≠ y := fun he => (List.nodup_cons.mp hnodup).1 (he ▸ hzmem)
            rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
            · exact hzy h'
            · exact (h' ▸ hxy).ne rfl
          have hval : g1 s(x, (y1 :: tail)[i + 1]) = g s(x, (y1 :: tail)[i + 1]) := by
            dsimp only [g1]; rw [if_neg hne_xy]
          rw [hval]
          exact hfree_sub _ hmem hs
        have hlast_eq : (y :: y1 :: tail).getLast (by simp) = (y1 :: tail).getLast (by simp) := rfl
        have hclast1 : c ∈ freeColors (delEdge H x y1) g1 ((y1 :: tail).getLast (by simp)) :=
          hfree_sub _ (List.getLast_mem _) (by simpa [hlast_eq] using hclast)
        exact ih y1 hxy1 g1 hg1 (y1 :: tail) hL1 (by simpa using hlen) c hfree_x hclast1

/-- Kempe graph for colors α, β in G under coloring g. -/
def kempeGraph {k : ℕ} (G : SimpleGraph V) (g : Sym2 V → Fin k) (α β : Fin k) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (g s(u, v) = α ∨ g s(u, v) = β)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma kempe_deg_le_two {k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    {g : Sym2 V → Fin k} (hg : IsEdgeColoring G g) (α β : Fin k) (v : V) :
    ((kempeGraph G g α β).neighborFinset v).card ≤ 2 := by
  classical
  let K := kempeGraph G g α β
  have hinj : Set.InjOn (fun w => g s(v, w)) (K.neighborFinset v) := by
    intro a ha b hb heq
    by_contra hne
    exact hg v a b ((K.mem_neighborFinset v a).mp ha).1 ((K.mem_neighborFinset v b).mp hb).1 hne heq
  have hsub : (K.neighborFinset v).image (fun w => g s(v, w)) ⊆ ({α, β} : Finset (Fin k)) := by
    intro c hc
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
    rcases ((K.mem_neighborFinset v w).mp hw).2 with h | h <;> simp [h]
  calc (K.neighborFinset v).card
      = ((K.neighborFinset v).image (fun w => g s(v, w))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ({α, β} : Finset (Fin k)).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

lemma kempe_deg_le_one_of_free {k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    {g : Sym2 V → Fin k} (hg : IsEdgeColoring G g) {α β : Fin k} {v : V}
    (hfree : α ∈ freeColors G g v ∨ β ∈ freeColors G g v) :
    ((kempeGraph G g α β).neighborFinset v).card ≤ 1 := by
  classical
  let K := kempeGraph G g α β
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [SimpleGraph.mem_neighborFinset] at ha hb
  by_contra hne
  have hnecol := hg v a b ha.1 hb.1 hne
  rcases hfree with hα | hβ
  · have ha' : g s(v, a) ≠ α := (Finset.mem_filter.mp hα).2 a ha.1
    have hb' : g s(v, b) ≠ α := (Finset.mem_filter.mp hα).2 b hb.1
    rcases ha.2 with h1 | h1
    · exact ha' h1
    · rcases hb.2 with h2 | h2
      · exact hb' h2
      · exact hnecol (h1.trans h2.symm)
  · have ha' : g s(v, a) ≠ β := (Finset.mem_filter.mp hβ).2 a ha.1
    have hb' : g s(v, b) ≠ β := (Finset.mem_filter.mp hβ).2 b hb.1
    rcases ha.2 with h1 | h1
    · rcases hb.2 with h2 | h2
      · exact hnecol (h1.trans h2.symm)
      · exact hb' h2
    · exact ha' h1

/-- Swap colors α and β on the Kempe component of vertex root. -/
lemma kempe_swap {k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    {g : Sym2 V → Fin k} (hg : IsEdgeColoring G g) (α β : Fin k) (root : V) :
    let K := kempeGraph G g α β
    ∃ g' : Sym2 V → Fin k,
      IsEdgeColoring G g' ∧
      (∀ u v, G.Adj u v → ¬ K.Reachable root u → ¬ K.Reachable root v → g' s(u, v) = g s(u, v)) ∧
      (∀ u v, G.Adj u v → g s(u, v) ≠ α → g s(u, v) ≠ β → g' s(u, v) = g s(u, v)) ∧
      (∀ w, ¬ K.Reachable root w → freeColors G g' w = freeColors G g w) ∧
      (∀ w c, c ≠ α → c ≠ β → (c ∈ freeColors G g' w ↔ c ∈ freeColors G g w)) ∧
      (∀ w, K.Reachable root w → (α ∈ freeColors G g' w ↔ β ∈ freeColors G g w)) := by
  classical
  intro K
  let swapC : Fin k → Fin k := fun c => if c = α then β else if c = β then α else c
  have hswap_inv : ∀ c, swapC (swapC c) = c := by
    intro c; dsimp only [swapC]; split_ifs <;> simp_all
  have hswap_inj : Function.Injective swapC := Function.LeftInverse.injective hswap_inv
  -- Define g' on Sym2 V using Sym2.lift? Even simpler: check if SOME endpoint is in Comp(root) AND g e ∈ {α, β}!
  let inComp : Sym2 V → Prop := Sym2.lift ⟨fun u v => K.Reachable root u ∧ K.Reachable root v,
    fun _ _ => propext and_comm⟩
  let g' : Sym2 V → Fin k := fun e => if inComp e then swapC (g e) else g e
  have hg'_edge : ∀ u v, G.Adj u v →
      (K.Reachable root u ∧ (g s(u, v) = α ∨ g s(u, v) = β) → g' s(u, v) = swapC (g s(u, v))) ∧
      (¬ K.Reachable root u → g' s(u, v) = g s(u, v)) ∧
      (g s(u, v) ≠ α → g s(u, v) ≠ β → g' s(u, v) = g s(u, v)) := by
    intro u v huv
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨hru, hcol⟩
      have hrv : K.Reachable root v := hru.trans (SimpleGraph.Adj.reachable ⟨huv, hcol⟩)
      dsimp only [g', inComp]; rw [if_pos ⟨hru, hrv⟩]
    · intro hnru
      dsimp only [g', inComp]; rw [if_neg (fun h => hnru h.1)]
    · intro hna hnb
      dsimp only [g', inComp]
      split_ifs
      · dsimp only [swapC]; rw [if_neg hna, if_neg hnb]
      · rfl
  have hg' : IsEdgeColoring G g' := by
    intro u v w huv huw hvw
    by_cases hru : K.Reachable root u
    · have h1 : g' s(u, v) = swapC (g s(u, v)) := by
        by_cases hc : g s(u, v) = α ∨ g s(u, v) = β
        · exact (hg'_edge u v huv).1 ⟨hru, hc⟩
        · push_neg at hc
          rw [(hg'_edge u v huv).2.2 hc.1 hc.2]
          dsimp only [swapC]; rw [if_neg hc.1, if_neg hc.2]
      have h2 : g' s(u, w) = swapC (g s(u, w)) := by
        by_cases hc : g s(u, w) = α ∨ g s(u, w) = β
        · exact (hg'_edge u w huw).1 ⟨hru, hc⟩
        · push_neg at hc
          rw [(hg'_edge u w huw).2.2 hc.1 hc.2]
          dsimp only [swapC]; rw [if_neg hc.1, if_neg hc.2]
      rw [h1, h2]
      exact hswap_inj.ne (hg u v w huv huw hvw)
    · rw [(hg'_edge u v huv).2.1 hru, (hg'_edge u w huw).2.1 hru]
      exact hg u v w huv huw hvw
  refine ⟨g', hg', ?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv hnru _; exact (hg'_edge u v huv).2.1 hnru
  · intro u v huv hna hnb; exact (hg'_edge u v huv).2.2 hna hnb
  · intro w hnrw
    ext c
    simp only [freeColors, Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall_congr' fun z => forall_congr' fun hwz => ?_
    rw [(hg'_edge w z hwz).2.1 hnrw]
  · intro w c hca hcb
    simp only [freeColors, Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall_congr' fun z => forall_congr' fun hwz => ?_
    by_cases hrw : K.Reachable root w
    · have h1 : g' s(w, z) = swapC (g s(w, z)) := by
        by_cases hc : g s(w, z) = α ∨ g s(w, z) = β
        · exact (hg'_edge w z hwz).1 ⟨hrw, hc⟩
        · rw [not_or] at hc
          rw [(hg'_edge w z hwz).2.2 hc.1 hc.2]
          dsimp only [swapC]; rw [if_neg hc.1, if_neg hc.2]
      rw [h1]
      have hsc : swapC c = c := by dsimp only [swapC]; rw [if_neg hca, if_neg hcb]
      constructor
      · intro h h'; exact h (by rw [h', hsc])
      · intro h h'; exact h (hswap_inj (h'.trans hsc.symm))
    · rw [(hg'_edge w z hwz).2.1 hrw]
  · intro w hrw
    simp only [freeColors, Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall_congr' fun z => forall_congr' fun hwz => ?_
    have h1 : g' s(w, z) = swapC (g s(w, z)) := by
      by_cases hc : g s(w, z) = α ∨ g s(w, z) = β
      · exact (hg'_edge w z hwz).1 ⟨hrw, hc⟩
      · push_neg at hc
        rw [(hg'_edge w z hwz).2.2 hc.1 hc.2]
        dsimp only [swapC]; rw [if_neg hc.1, if_neg hc.2]
    rw [h1]
    have hsb : swapC β = α := by
      dsimp only [swapC]
      by_cases hab : β = α
      · simp [hab]
      · simp [hab]
    rw [← hsb, hswap_inj.ne_iff]

/-- Vizing's Adjacency Lemma (multi-fan proof). -/
lemma vizing_adjacency_lemma {k : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj]
    (hΔ : ∀ v, (H.neighborFinset v).card ≤ k)
    (hnc : ¬ EdgeColorable H k)
    (hcrit : ∀ a b, H.Adj a b → EdgeColorable (delEdge H a b) k)
    {x y : V} (hxy : H.Adj x y) :
    k - (H.neighborFinset y).card + 1 ≤
      (((H.neighborFinset x).erase y).filter (fun w => (H.neighborFinset w).card = k)).card := by
  classical
  let H' := delEdge H x y
  obtain ⟨f, hf⟩ := hcrit x y hxy
  have hfree_x_ne : (freeColors H' f x).Nonempty := by
    have hcf := card_freeColors H' hf x
    have hsub : H'.neighborFinset x = (H.neighborFinset x).erase y := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      change (H.Adj x w ∧ s(x, w) ≠ s(x, y)) ↔ (w ≠ y ∧ H.Adj x w)
      constructor
      · rintro ⟨hadj, hne⟩; exact ⟨fun h => hne (by rw [h]), hadj⟩
      · rintro ⟨hne, hadj⟩
        refine ⟨hadj, fun h => ?_⟩
        rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hne h'
        · exact hxy.ne h'
    have hyin : y ∈ H.neighborFinset x := (H.mem_neighborFinset x y).mpr hxy
    have hdx := hΔ x
    rw [hsub, Finset.card_erase_of_mem hyin] at hcf
    have hpos : 0 < (H.neighborFinset x).card := Finset.card_pos.mpr ⟨y, hyin⟩
    exact Finset.card_pos.mp (by omega)
  obtain ⟨α, hαx⟩ := hfree_x_ne
  -- Reachable set R of vertices ending some fan at x from y
  let R : Finset V := Finset.univ.filter (fun v =>
    ∃ L : List V, IsFan H x y f L ∧ ∃ h : L ≠ [], L.getLast h = v)
  have hyR : y ∈ R := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ y, [y], ⟨List.nodup_singleton y, by simpa using hxy, ⟨by simp, rfl⟩, ?_⟩,
      by simp, rfl⟩
    intro i hi; simp at hi
  have hR_sub : R ⊆ H.neighborFinset x := by
    intro v hv
    obtain ⟨L, hL, hne, rfl⟩ := (Finset.mem_filter.mp hv).2
    exact (H.mem_neighborFinset x _).mpr (hL.2.1 _ (List.getLast_mem hne))
  have hR_disj_x : ∀ v ∈ R, Disjoint (freeColors H' f x) (freeColors H' f v) := by
    intro v hv
    rw [Finset.disjoint_left]
    intro c hcx hcv
    obtain ⟨L, hL, hne, rfl⟩ := (Finset.mem_filter.mp hv).2
    have hlen : L.length = (L.length - 1) + 1 := by
      have := List.length_pos_of_ne_nil hne; omega
    exact fan_shift_disjoint H hnc x (L.length - 1) y hxy f hf L hL hlen c hcx hcv
  -- Helper: any prefix of a fan is a fan!
  have hfan_take : ∀ (L : List V), IsFan H x y f L → ∀ (m : ℕ), 1 ≤ m → m ≤ L.length →
      IsFan H x y f (L.take m) := by
    intro L ⟨hnodup, hadj, ⟨hne, hhead⟩, hstep⟩ m hm1 hmlen
    refine ⟨hnodup.sublist (List.take_sublist m L),
      fun z hz => hadj z (List.mem_of_mem_take hz),
      ⟨by intro h; have := congrArg List.length h; simp [List.length_take, Nat.min_eq_left hmlen] at this; omega, ?_⟩, ?_⟩
    · cases L with
      | nil => exact (hne rfl).elim
      | cons a t =>
        cases m with
        | zero => omega
        | succ m' => simpa using hhead
    · intro i hi
      simp only [List.length_take, Nat.lt_min] at hi
      have hi1 : i < L.length := by omega
      have hi2 : i + 1 < L.length := by omega
      simpa [List.getElem_take] using hstep i hi2
  -- Key claim: freeColors H' f u and freeColors H' f v are disjoint for distinct u, v ∈ R!
  have hR_pair_disj : ∀ u ∈ R, ∀ v ∈ R, u ≠ v →
      Disjoint (freeColors H' f u) (freeColors H' f v) := by
    intro u0 hu0 v0 hv0 huv0
    rw [Finset.disjoint_left]
    intro β hβu0 hβv0
    have hαβ : α ≠ β := fun h =>
      Finset.disjoint_left.mp (hR_disj_x u0 hu0) hαx (h ▸ hβu0)
    -- Pick a shortest fan P ending at some u with β ∈ freeColors H' f u
    have hexP : ∃ len : ℕ, ∃ P : List V, P.length = len ∧ IsFan H x y f P ∧
        ∃ h : P ≠ [], β ∈ freeColors H' f (P.getLast h) := by
      obtain ⟨L, hL, hne, rfl⟩ := (Finset.mem_filter.mp hu0).2
      exact ⟨L.length, L, rfl, hL, hne, hβu0⟩
    let lenP := Nat.find hexP
    obtain ⟨P, hPlen, hPfan, hPne, hPβ⟩ := Nat.find_spec hexP
    let u := P.getLast hPne
    have hPmin : ∀ (i : ℕ) (hi : i + 1 < P.length), β ∉ freeColors H' f P[i] := by
      intro i hi hβi
      let P' := P.take (i + 1)
      have hP'fan : IsFan H x y f P' := hfan_take P hPfan (i + 1) (by omega) (by omega)
      have hP'len : P'.length = i + 1 := by simp [P', List.length_take]; omega
      have hP'ne : P' ≠ [] := by intro h; rw [h] at hP'len; simp at hP'len
      have hlast : P'.getLast hP'ne = P[i] := by
        rw [List.getLast_eq_getElem]
        simp [P', hP'len, List.getElem_take]
      have hlt : P'.length < lenP := by omega
      exact Nat.find_min hexP hlt ⟨P', rfl, hP'fan, hP'ne, hlast ▸ hβi⟩
    -- Pick a shortest fan Q ending at some v ≠ u with β ∈ freeColors H' f v
    have hexQ : ∃ len : ℕ, ∃ Q : List V, Q.length = len ∧ IsFan H x y f Q ∧
        ∃ h : Q ≠ [], Q.getLast h ≠ u ∧ β ∈ freeColors H' f (Q.getLast h) := by
      by_cases h1 : u0 = u
      · obtain ⟨L, hL, hne, rfl⟩ := (Finset.mem_filter.mp hv0).2
        exact ⟨L.length, L, rfl, hL, hne, h1 ▸ huv0.symm, hβv0⟩
      · obtain ⟨L, hL, hne, rfl⟩ := (Finset.mem_filter.mp hu0).2
        exact ⟨L.length, L, rfl, hL, hne, h1, hβu0⟩
    let lenQ := Nat.find hexQ
    obtain ⟨Q, hQlen, hQfan, hQne, hvu, hQβ⟩ := Nat.find_spec hexQ
    let v := Q.getLast hQne
    have hQmin : ∀ (i : ℕ) (hi : i + 1 < Q.length), Q[i] ≠ u → β ∉ freeColors H' f Q[i] := by
      intro i hi hne_u hβi
      let Q' := Q.take (i + 1)
      have hQ'fan : IsFan H x y f Q' := hfan_take Q hQfan (i + 1) (by omega) (by omega)
      have hQ'len : Q'.length = i + 1 := by simp [Q', List.length_take]; omega
      have hQ'ne : Q' ≠ [] := by intro h; rw [h] at hQ'len; simp at hQ'len
      have hlast : Q'.getLast hQ'ne = Q[i] := by
        rw [List.getLast_eq_getElem]
        simp [Q', hQ'len, List.getElem_take]
      have hlt : Q'.length < lenQ := by omega
      exact Nat.find_min hexQ hlt ⟨Q', rfl, hQ'fan, hQ'ne, hlast ▸ hne_u, hlast ▸ hβi⟩
    -- Kempe graph K = kempeGraph H' f α β
    let K := kempeGraph H' f α β
    have hxu : x ≠ u := (hPfan.2.1 u (List.getLast_mem hPne)).ne
    have hxv : x ≠ v := (hQfan.2.1 v (List.getLast_mem hQne)).ne
    have hnotboth : ¬ (K.Reachable x u ∧ K.Reachable x v) := by
      rintro ⟨hru, hrv⟩
      exact max_deg_two_at_most_two_endpoints K (kempe_deg_le_two H' hf α β)
        hxu hxv hvu.symm
        (kempe_deg_le_one_of_free H' hf (Or.inl hαx))
        (kempe_deg_le_one_of_free H' hf (Or.inr hPβ))
        (kempe_deg_le_one_of_free H' hf (Or.inr hQβ))
        hru hrv
    by_cases hru : K.Reachable x u
    · have hnrv : ¬ K.Reachable x v := fun hrv => hnotboth ⟨hru, hrv⟩
      obtain ⟨f', hf', hsame_out, hsame_col, hfree_out, hfree_col, hfree_in⟩ :=
        kempe_swap H' hf α β v
      have hnrx : ¬ K.Reachable v x := fun h => hnrv h.symm
      have hnru : ¬ K.Reachable v u := fun h => hnrv (hru.trans h.symm)
      have hαx' : α ∈ freeColors H' f' x := by rwa [hfree_out x hnrx]
      have hαv' : α ∈ freeColors H' f' v := (hfree_in v (SimpleGraph.Reachable.refl v)).mpr hQβ
      have hQfan' : IsFan H x y f' Q := by
        refine ⟨hQfan.1, hQfan.2.1, hQfan.2.2.1, ?_⟩
        intro i hi
        have hstep := hQfan.2.2.2 i hi
        have hQimem : Q[i] ∈ R := by
          let Q' := Q.take (i + 1)
          have hQ'fan := hfan_take Q hQfan (i + 1) (by omega) (by omega)
          have hQ'len : Q'.length = i + 1 := by simp [Q', List.length_take]; omega
          have hQ'ne : Q' ≠ [] := by intro h; rw [h] at hQ'len; simp at hQ'len
          have hlast : Q'.getLast hQ'ne = Q[i] := by
            rw [List.getLast_eq_getElem]; simp [Q', hQ'len, List.getElem_take]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Q', hQ'fan, hQ'ne, hlast⟩
        have hne_y : Q[i + 1] ≠ y := by
          obtain ⟨hQn, hQh⟩ := hQfan.2.2.1
          have h0 : Q[0] = y := by rwa [← List.head_eq_getElem_zero]
          intro h
          have : i + 1 = 0 := (hQfan.1.getElem_inj_iff (hi := by omega) (hj := by omega)).mp (h.trans h0.symm)
          omega
        have hadj' : H'.Adj x Q[i + 1] := by
          refine ⟨hQfan.2.1 _ (List.getElem_mem _), fun h => ?_⟩
          rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
          · exact hne_y h'
          · exact (h' ▸ hxy).ne rfl
        have hna : f s(x, Q[i + 1]) ≠ α := (Finset.mem_filter.mp hαx).2 _ hadj'
        by_cases hiu : Q[i] = u
        · have hnrQi : ¬ K.Reachable v Q[i] := hiu ▸ hnru
          have hsame_e : f' s(x, Q[i + 1]) = f s(x, Q[i + 1]) := by
            by_cases hnb : f s(x, Q[i + 1]) = β
            · have hnrnext : ¬ K.Reachable v Q[i + 1] := by
                intro hreach
                have hadjK : K.Adj x Q[i + 1] := ⟨hadj', Or.inr hnb⟩
                exact hnrx (hreach.trans (SimpleGraph.Adj.reachable hadjK.symm))
              exact hsame_out x Q[i + 1] hadj' hnrx hnrnext
            · exact hsame_col x Q[i + 1] hadj' hna hnb
          rw [hsame_e, hfree_out Q[i] hnrQi]
          exact hstep
        · have hnb : f s(x, Q[i + 1]) ≠ β := fun h => hQmin i hi hiu (h ▸ hstep)
          rw [hsame_col x Q[i + 1] hadj' hna hnb]
          exact (hfree_col Q[i] _ hna hnb).mpr hstep
      have hlenQ : Q.length = (Q.length - 1) + 1 := by
        have := List.length_pos_of_ne_nil hQne; omega
      exact fan_shift_disjoint H hnc x (Q.length - 1) y hxy f' hf' Q hQfan' hlenQ α hαx' hαv'
    · obtain ⟨f', hf', _, hsame_col, hfree_out, hfree_col, hfree_in⟩ :=
        kempe_swap H' hf α β u
      have hnrx : ¬ K.Reachable u x := fun h => hru h.symm
      have hαx' : α ∈ freeColors H' f' x := by rwa [hfree_out x hnrx]
      have hαu' : α ∈ freeColors H' f' u := (hfree_in u (SimpleGraph.Reachable.refl u)).mpr hPβ
      have hPfan' : IsFan H x y f' P := by
        refine ⟨hPfan.1, hPfan.2.1, hPfan.2.2.1, ?_⟩
        intro i hi
        have hstep := hPfan.2.2.2 i hi
        have hne_y : P[i + 1] ≠ y := by
          obtain ⟨hPn, hPh⟩ := hPfan.2.2.1
          have h0 : P[0] = y := by rwa [← List.head_eq_getElem_zero]
          intro h
          have : i + 1 = 0 := (hPfan.1.getElem_inj_iff (hi := by omega) (hj := by omega)).mp (h.trans h0.symm)
          omega
        have hadj' : H'.Adj x P[i + 1] := by
          refine ⟨hPfan.2.1 _ (List.getElem_mem _), fun h => ?_⟩
          rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
          · exact hne_y h'
          · exact (h' ▸ hxy).ne rfl
        have hna : f s(x, P[i + 1]) ≠ α := (Finset.mem_filter.mp hαx).2 _ hadj'
        have hnb : f s(x, P[i + 1]) ≠ β := fun h => hPmin i hi (h ▸ hstep)
        rw [hsame_col x P[i + 1] hadj' hna hnb]
        exact (hfree_col P[i] _ hna hnb).mpr hstep
      have hlenP : P.length = (P.length - 1) + 1 := by
        have := List.length_pos_of_ne_nil hPne; omega
      exact fan_shift_disjoint H hnc x (P.length - 1) y hxy f' hf' P hPfan' hlenP α hαx' hαu'
  -- Now map every color in biUnion_{v in R} (freeColors H' f v) injectively into R.erase y!
  have hbi_le : (R.biUnion (freeColors H' f)).card ≤ (R.erase y).card := by
    have hmap : ∀ c ∈ R.biUnion (freeColors H' f), ∃ w ∈ R.erase y, f s(x, w) = c := by
      intro c hc
      obtain ⟨v, hvR, hcv⟩ := Finset.mem_biUnion.mp hc
      have hcnotx : c ∉ freeColors H' f x := fun hcx =>
        Finset.disjoint_left.mp (hR_disj_x v hvR) hcx hcv
      rw [freeColors, Finset.mem_filter] at hcnotx
      push_neg at hcnotx
      obtain ⟨w, hxw', hfw⟩ := hcnotx (Finset.mem_univ c)
      have hwy : w ≠ y := fun h => hxw'.2 (by rw [h])
      have hwR : w ∈ R := by
        obtain ⟨L, hL, hne, rfl⟩ := (Finset.mem_filter.mp hvR).2
        by_cases hwL : w ∈ L
        · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hwL
          let L' := L.take (idx + 1)
          have hL'fan := hfan_take L hL (idx + 1) (by omega) (by omega)
          have hL'len : L'.length = idx + 1 := by simp [L', List.length_take]; omega
          have hL'ne : L' ≠ [] := by intro h; rw [h] at hL'len; simp at hL'len
          have hlast : L'.getLast hL'ne = L[idx] := by
            rw [List.getLast_eq_getElem]; simp [L', hL'len, List.getElem_take]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, L', hL'fan, hL'ne, hlast⟩
        · let L' := L ++ [w]
          have hL'nodup : L'.Nodup := by
            rw [List.nodup_append]
            exact ⟨hL.1, List.nodup_singleton w, fun a ha b hb => by
              simp only [List.mem_singleton] at hb; subst hb; exact fun h => hwL (h ▸ ha)⟩
          have hL'adj : ∀ z ∈ L', H.Adj x z := by
            intro z hz
            rcases List.mem_append.mp hz with h | h
            · exact hL.2.1 z h
            · simp only [List.mem_singleton] at h; subst h; exact hxw'.1
          have hL'head : ∃ h : L' ≠ [], L'.head h = y := by
            obtain ⟨hLn, hLh⟩ := hL.2.2.1
            refine ⟨by simp [L'], ?_⟩
            cases L with
            | nil => exact (hLn rfl).elim
            | cons a t => simpa [L'] using hLh
          have hL'step : ∀ (i : ℕ) (hi : i + 1 < L'.length),
              f s(x, L'[i + 1]) ∈ freeColors H' f L'[i] := by
            intro i hi
            simp only [L', List.length_append, List.length_singleton] at hi
            by_cases hi' : i + 1 < L.length
            · simp only [L', List.getElem_append_left hi', List.getElem_append_left (by omega : i < L.length)]
              exact hL.2.2.2 i hi'
            · have hi_eq : i + 1 = L.length := by omega
              have hlen_pos := List.length_pos_of_ne_nil hne
              have hi_last : L'[i] = L.getLast hne := by
                rw [List.getLast_eq_getElem]
                simp only [L', List.getElem_append_left (by omega : i < L.length)]
                congr 1; omega
              have hi_next : L'[i + 1] = w := by
                simp [L', hi_eq]
              rw [hi_last, hi_next, hfw]
              exact hcv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, L', ⟨hL'nodup, hL'adj, hL'head, hL'step⟩,
            by simp [L'], by simp [L']⟩
      exact ⟨w, Finset.mem_erase.mpr ⟨hwy, hwR⟩, hfw⟩
    have hsub : R.biUnion (freeColors H' f) ⊆ (R.erase y).image (fun w => f s(x, w)) := by
      intro c hc
      obtain ⟨w, hw, hfw⟩ := hmap c hc
      exact Finset.mem_image.mpr ⟨w, hw, hfw⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hbi_eq : (R.biUnion (freeColors H' f)).card = ∑ v ∈ R, (freeColors H' f v).card :=
    Finset.card_biUnion fun u hu v hv hne => hR_pair_disj u hu v hv hne
  rw [hbi_eq] at hbi_le
  -- Compute freeColors card for v = y and v ∈ R.erase y
  have hfree_y : (freeColors H' f y).card = k - (H.neighborFinset y).card + 1 := by
    have hcf := card_freeColors H' hf y
    have hsub : H'.neighborFinset y = (H.neighborFinset y).erase x := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      change (H.Adj y w ∧ s(y, w) ≠ s(x, y)) ↔ (w ≠ x ∧ H.Adj y w)
      constructor
      · rintro ⟨hadj, hne⟩; exact ⟨fun h => hne (by rw [h, Sym2.eq_swap]), hadj⟩
      · rintro ⟨hne, hadj⟩
        refine ⟨hadj, fun h => ?_⟩
        rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
        · exact hxy.ne h'.symm
        · exact hne h'
    have hxin : x ∈ H.neighborFinset y := (H.mem_neighborFinset y x).mpr hxy.symm
    have hdy := hΔ y
    have hpos : 0 < (H.neighborFinset y).card := Finset.card_pos.mpr ⟨x, hxin⟩
    rw [hsub, Finset.card_erase_of_mem hxin] at hcf
    omega
  have hfree_other : ∀ v ∈ R.erase y, (freeColors H' f v).card = k - (H.neighborFinset v).card := by
    intro v hv
    have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
    have hvx : v ≠ x := (H.mem_neighborFinset x v).mp (hR_sub (Finset.mem_erase.mp hv).2) |>.ne.symm
    have hcf := card_freeColors H' hf v
    have heq : H'.neighborFinset v = H.neighborFinset v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset]
      change (H.Adj v w ∧ s(v, w) ≠ s(x, y)) ↔ H.Adj v w
      refine ⟨And.left, fun hadj => ⟨hadj, fun h => ?_⟩⟩
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hvx h1
      · exact hvy h1
    rw [heq] at hcf
    have := hΔ v
    omega
  -- Split R.erase y into M (deg = k) and Lset (deg < k)
  let M := (R.erase y).filter (fun v => (H.neighborFinset v).card = k)
  let Lset := (R.erase y).filter (fun v => (H.neighborFinset v).card ≠ k)
  have hML_disj : Disjoint M Lset := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hML_union : M ∪ Lset = R.erase y := by
    ext v; simp only [M, Lset, Finset.mem_union, Finset.mem_filter]; tauto
  have hML_card : M.card + Lset.card = (R.erase y).card := by
    rw [← Finset.card_union_of_disjoint hML_disj, hML_union]
  have hL_le : Lset.card ≤ ∑ v ∈ R.erase y, (freeColors H' f v).card := by
    calc Lset.card
        = ∑ _v ∈ Lset, 1 := by simp
      _ ≤ ∑ v ∈ Lset, (freeColors H' f v).card := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hvR : v ∈ R.erase y := (Finset.mem_filter.mp hv).1
          have hne : (H.neighborFinset v).card ≠ k := (Finset.mem_filter.mp hv).2
          have hle := hΔ v
          rw [hfree_other v hvR]; omega
      _ ≤ ∑ v ∈ R.erase y, (freeColors H' f v).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rw [← Finset.add_sum_erase _ _ hyR, hfree_y] at hbi_le
  have hM_sub : M ⊆ ((H.neighborFinset x).erase y).filter (fun w => (H.neighborFinset w).card = k) := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv1).1,
      hR_sub (Finset.mem_erase.mp hv1).2⟩, hv2⟩
  have hM_le := Finset.card_le_card hM_sub
  omega

end KempeAndVAL

private theorem regular_bip_col {V : Type*} [Fintype V] (k : ℕ)
    (hk : 0 < k) (G : SimpleGraph V) (hG : ∀ v, (G.neighborSet v).ncard = k)
    (hb : G.Colorable 2) : EdgeColorable G k := by
  classical
  induction k generalizing G with
  | zero => omega
  | succ k ih =>
    have hdeg (v : V) : G.degree v = k + 1 := by
      rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]
      exact hG v
    obtain ⟨P, hP⟩ := OMA.R_arxiv_2204_04299_R2.regular_bipartite_match G hk hdeg hb
    let M := P.spanningCoe
    have hm (v : V) : ∃! w : V, M.Adj v w := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hP v
    have hmle : M ≤ G := P.spanningCoe_le
    have hrest : ∀ v, ((G \ M).neighborSet v).ncard = k := by
      intro v
      rw [SimpleGraph.neighborSet_sdiff]
      have h := Set.ncard_sdiff_add_ncard_of_subset (M.neighborSet_mono hmle v)
      obtain ⟨w, hw, hu⟩ := hm v
      have hc : M.neighborSet v = {w} := by
        ext z
        exact ⟨hu z, fun ht => by rwa [Set.mem_singleton_iff.mp ht]⟩
      have hMcard : (M.neighborSet v).ncard = 1 := by rw [hc, Set.ncard_singleton]
      rw [hMcard, hG v] at h
      exact Nat.add_right_cancel h
    by_cases h0 : k = 0
    · refine ⟨fun _ => ⟨0, hk⟩, ?_⟩
      intro u v w huv huw hne
      have allM (x y : V) (h : G.Adj x y) : M.Adj x y := by
        by_contra hn
        have ha : y ∈ (G \ M).neighborSet x := ⟨h, hn⟩
        have ht := (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, ha⟩
        rw [hrest, h0] at ht
        omega
      obtain ⟨z, _, hu⟩ := hm u
      exact (hne ((hu v (allM u v huv)).trans (hu w (allM u w huw)).symm)).elim
    · have hbm : (G \ M).Colorable 2 := hb.mono_left (show G \ M ≤ G from fun _ _ h => h.1)
      obtain ⟨f, hf⟩ := ih (by omega) (G \ M) hrest hbm
      refine ⟨fun s => if s ∈ M.edgeSet then Fin.last k else (f s).castSucc, ?_⟩
      intro u v w huv huw hne
      by_cases hvm : M.Adj u v <;> by_cases hwm : M.Adj u w
      · obtain ⟨z, _, hu⟩ := hm u
        exact (hne ((hu v hvm).trans (hu w hwm).symm)).elim
      · simpa [hvm, hwm] using (Fin.castSucc_ne_last (f s(u,w))).symm
      · simp [hvm, hwm, Fin.castSucc_ne_last]
      · simpa [hvm, hwm] using hf u v w ⟨huv, hvm⟩ ⟨huw, hwm⟩ hne

private noncomputable def addDeficitCopy {V : Type*} (k : ℕ) (G : SimpleGraph V) :
    SimpleGraph (Bool × V) where
  Adj a b := (a.1 = b.1 ∧ G.Adj a.2 b.2) ∨
    (a.1 ≠ b.1 ∧ a.2 = b.2 ∧ (G.neighborSet a.2).ncard < k)
  symm := ⟨by
    intro a b h
    rcases h with ⟨he, h⟩ | ⟨hne, he, hd⟩
    · exact Or.inl ⟨he.symm, h.symm⟩
    · exact Or.inr ⟨hne.symm, he.symm, he ▸ hd⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2.ne rfl) (fun h => h.1 rfl)⟩

private theorem addDeficitCopy_degree {V : Type*} [Fintype V]
    (k : ℕ) (G : SimpleGraph V) (a : Bool × V) :
    ((addDeficitCopy k G).neighborSet a).ncard =
      (G.neighborSet a.2).ncard + if (G.neighborSet a.2).ncard < k then 1 else 0 := by
  classical
  let d := (G.neighborSet a.2).ncard
  let b : Bool × V := (!a.1, a.2)
  let f : V → Bool × V := fun v => (a.1, v)
  let S := (G.neighborFinset a.2).image f
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.snd h
  have hs : S.card = d := by
    rw [card_image_of_injective _ hf, ← Set.ncard_coe_finset, G.coe_neighborFinset]
  have hnb : b ∉ S := by
    intro h
    obtain ⟨v, _, he⟩ := mem_image.mp h
    have hv := congrArg Prod.fst he
    change a.1 = !a.1 at hv
    cases a.1 <;> simp_all
  have hN : (addDeficitCopy k G).neighborFinset a =
      if d < k then insert b S else S := by
    ext z
    rw [SimpleGraph.mem_neighborFinset]
    have hs' : z ∈ S ↔ a.1 = z.1 ∧ G.Adj a.2 z.2 := by
      constructor
      · rintro hz
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
        exact ⟨rfl, (G.mem_neighborFinset _ _).mp hv⟩
      · rintro ⟨he, hz⟩
        exact mem_image.mpr ⟨z.2, (G.mem_neighborFinset _ _).mpr hz, Prod.ext he rfl⟩
    have hb' : (a.1 ≠ z.1 ∧ a.2 = z.2) ↔ z = b := by
      constructor
      · rintro ⟨hne, he⟩
        rw [Prod.ext_iff]
        change (z.1 = !a.1) ∧ (z.2 = a.2)
        refine ⟨?_, he.symm⟩
        cases ha : a.1 <;> cases hz : z.1 <;> simp_all
      · rintro rfl
        exact ⟨by change a.1 ≠ !a.1; cases a.1 <;> simp, rfl⟩
    change (_ ∨ (_ ∧ _ ∧ d < k)) ↔ _
    by_cases h : d < k
    · rw [if_pos h, mem_insert, hs']
      tauto
    · simp [h, hs']
  rw [← (addDeficitCopy k G).coe_neighborFinset, Set.ncard_coe_finset, hN]
  change (if d < k then insert b S else S).card = d + if d < k then 1 else 0
  split_ifs <;> simp [card_insert_of_notMem hnb, hs]

private theorem addDeficitCopy_bip {V : Type*} (k : ℕ) {G : SimpleGraph V}
    (h : G.Colorable 2) : (addDeficitCopy k G).Colorable 2 := by
  obtain ⟨c⟩ := h
  refine ⟨SimpleGraph.Coloring.mk (fun a : Bool × V =>
    if a.1 then (c a.2).rev else c a.2) ?_⟩
  intro a b h
  rcases h with ⟨he, hab⟩ | ⟨hne, he, _⟩
  · have hc := c.valid hab
    cases ha : a.1 <;> simp_all
  · have hrev (i : Fin 2) : i ≠ i.rev := by
      intro h
      have hv := congrArg Fin.val h
      rw [Fin.val_rev] at hv
      have := i.isLt
      omega
    rw [← he]
    cases ha : a.1 <;> cases hb : b.1
    · exact (hne (ha.trans hb.symm)).elim
    · simpa only [ha, hb, Bool.false_eq_true, if_false, if_true] using hrev (c a.2)
    · simpa only [ha, hb, Bool.false_eq_true, if_false, if_true] using (hrev (c a.2)).symm
    · exact (hne (ha.trans hb.symm)).elim

private theorem bip_col_of_bound {V : Type} [Fintype V] (k : ℕ) (hk : 0 < k)
    (G : SimpleGraph V) (hG : ∀ v, (G.neighborSet v).ncard ≤ k) (hb : G.Colorable 2) :
    EdgeColorable G k := by
  have lower (t : ℕ) : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (∀ v, (G.neighborSet v).ncard ≤ k ∧ k ≤ (G.neighborSet v).ncard + t) →
      G.Colorable 2 → EdgeColorable G k := by
    induction t with
    | zero =>
      intro V _ G h hb
      exact regular_bip_col k hk G (fun v => by obtain ⟨_, _⟩ := h v; omega) hb
    | succ t ih =>
      intro V _ G h hb
      have hD (a : Bool × V) :
          ((addDeficitCopy k G).neighborSet a).ncard ≤ k ∧
          k ≤ ((addDeficitCopy k G).neighborSet a).ncard + t := by
        rw [addDeficitCopy_degree]
        obtain ⟨_, _⟩ := h a.2
        split_ifs <;> omega
      obtain ⟨f,hf⟩ := ih (Bool × V) (addDeficitCopy k G) hD (addDeficitCopy_bip k hb)
      let g : V → Bool × V := fun x => (false,x)
      refine ⟨fun x => f (Sym2.map g x), ?_⟩
      intro u v w huv huw hne
      exact hf (g u) (g v) (g w) (Or.inl ⟨rfl, huv⟩) (Or.inl ⟨rfl, huw⟩)
        (fun h => hne (congrArg Prod.snd h))
  exact lower k V G (fun v => ⟨hG v, by omega⟩) hb

private theorem soundness : OMA.R_arxiv_2204_04299_R2_H1_R1.H1 := by
  classical
  intro n he k hk W hW ⟨z, hCore⟩
  by_contra hnofac
  have hncol : ¬ EdgeColorable (deleteVert W z) k :=
    fun h => hnofac (vertex_deletion_one_factors he (by omega) hW z h)
  let W' := deleteVert W z
  have hex : ∃ m : ℕ, ∃ Q : SimpleGraph (Fin n),
      Q ≤ W' ∧ ¬ EdgeColorable Q k ∧ Q.edgeFinset.card = m :=
    ⟨W'.edgeFinset.card, W', le_rfl, hncol, rfl⟩
  obtain ⟨Q, hQW', hQnc, hQcard⟩ := Nat.find_spec hex
  have hQcrit : ∀ a b, Q.Adj a b → EdgeColorable (delEdge Q a b) k := by
    intro a b hab
    by_contra hnc
    have hle : delEdge Q a b ≤ W' := fun _ _ h => hQW' h.1
    have hsub : (delEdge Q a b).edgeFinset ⊂ Q.edgeFinset := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro e h
        rw [SimpleGraph.mem_edgeFinset] at h ⊢
        induction e using Sym2.ind with
        | _ u v => exact h.1
      · intro heq
        have hmem : s(a,b) ∈ Q.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
        rw [← heq, SimpleGraph.mem_edgeFinset] at hmem
        exact hmem.2 rfl
    have hlt : (delEdge Q a b).edgeFinset.card < Nat.find hex := by
      rw [← hQcard]
      exact Finset.card_lt_card hsub
    exact Nat.find_min hex hlt ⟨delEdge Q a b, hle, hnc, rfl⟩
  have hW'W : W' ≤ W := fun _ _ h => h.2.2
  have hQW := hQW'.trans hW'W
  have hQdeg (v : Fin n) : (Q.neighborSet v).ncard ≤ k :=
    (Set.ncard_le_ncard (Q.neighborSet_mono hQW v)).trans (hW v).le
  have degree_eq (v : Fin n) : (Q.neighborFinset v).card = (Q.neighborSet v).ncard := by
    calc
      _ = (↑(Q.neighborFinset v) : Set (Fin n)).ncard := (Set.ncard_coe_finset _).symm
      _ = _ := congrArg Set.ncard (Q.coe_neighborFinset v)
  have hQb : Q.Colorable 2 := by
    refine hCore Q hQW (fun v h => (hQW' h).1 rfl) ?_
    intro a b h
    have hBound (v : Fin n) : (Q.neighborFinset v).card ≤ k :=
      (degree_eq v).trans_le (hQdeg v)
    have hv := vizing_adjacency_lemma Q hBound hQnc hQcrit h
    have heq : (↑(((Q.neighborFinset a).erase b).filter
        (fun w => (Q.neighborFinset w).card = k)) : Set (Fin n)) =
        {z | Q.Adj a z ∧ z ≠ b ∧ (Q.neighborSet z).ncard = k} := by
      ext x
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase,
        SimpleGraph.mem_neighborFinset, Set.mem_ofPred_eq, degree_eq]
      tauto
    rw [← heq, Set.ncard_coe_finset, ← degree_eq b]
    have hb := hBound b
    omega
  exact hQnc (bip_col_of_bound k (by omega) Q hQdeg hQb)

end OMA.P_arxiv_2204_04299_R2_H1_R1_H1

theorem OMA.solution : OMA.R_arxiv_2204_04299_R2_H1_R1.H1 :=
  OMA.P_arxiv_2204_04299_R2_H1_R1_H1.soundness
