import OMAReductions.R_mse_23945_c2_R1

/-!
# Proof of `mse-23945-c2.R1.H3`

Recognition of 2-connected `K₄`-minor-free graphs: no vertex-minimal `K₄`-minor graph `H`
with minimum degree `2` has the same vertex-deleted deck as a 2-connected `K₄`-minor-free
graph `G` on `≥ 5` vertices.

Proof outline:
1. Suppress all degree-2 bare paths of `H` to obtain the homeomorphic reduction `M = homeoGraph H`
   on `V₃(H)` (`|V₃(H)| ≥ 4`). Vertex-minimality of `H` implies `M` is vertex-minimal `K₄`-minor,
   has no parallel bare paths or direct edges over bare paths, preserves all degrees of `V₃(H)`,
   is 3-connected, and admits an edge `u₀w₀` whose deletion `K = M - u₀w₀` is `K₄`-minor-free.
2. Extending `K` to a maximal `K₄`-minor-free graph `T` yields a two-path decomposition
   (`TwoPathDecomp T u₀ w₀`), from which `M` is either a wheel of order `≥ 5` (every spoke
   deletion retains a `K₄`-minor) or 3-regular.
3. Wheel case: no bare path touches the hub `h`, so `H - h` is connected 2-regular with
   `deg_H(h) ≥ 4`. By `SameDeck G H`, `G - σ⁻¹(h)` is connected 2-regular with `deg_G ≥ 4`,
   forcing `HasK4Minor G`, contradiction.
4. 3-regular case: compare the deck invariant `phi3 K = ∑_{deg v = 3} nonBridgeCount (K - v)`.
   3-connectivity of `M` yields `(|V₃(H)| - 2) * |E(H)| ≤ phi3 H`, while `dirac_min_deg_le_two`
   on `homeoGraph G` exhibits an edge failing in three degree-3 cards, giving
   `phi3 G + 1 ≤ (|V₃(G)| - 2) * |E(G)|`, contradicting `phi3 G = phi3 H`.
-/

open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1 OMA.R_mse_23945_c2_R1.PartialTwoTree
open SimpleGraph Finset
open scoped Classical

namespace H3Proof

private lemma hasK4Minor_mono {V : Type} {G G' : SimpleGraph V} (hle : G ≤ G')
    (h : HasK4Minor G) : HasK4Minor G' := by
  obtain ⟨B, hne, hdisj, hconn, hadj⟩ := h
  refine ⟨B, hne, hdisj, ?_, ?_⟩
  · intro i
    have : Nonempty (B i) := Set.nonempty_coe_sort.mpr (hne i)
    refine ⟨fun x y => ?_⟩
    obtain ⟨p⟩ := (hconn i).preconnected x y
    let f : (G.induce (B i)) →g (G'.induce (B i)) := ⟨id, fun h => hle h⟩
    exact ⟨p.map f⟩
  · intro i j hij
    obtain ⟨u, hu, v, hv, huv⟩ := hadj i j hij
    exact ⟨u, hu, v, hv, hle huv⟩

private lemma hasK4Minor_of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : HasK4Minor G) : HasK4Minor H :=
  b1_minor_of_embedding e.toEmbedding h

/-- In a K4-minor model, no bag is a singleton of degree at most 2. -/
private lemma bag_not_singleton_deg_le_two {V : Type} [Fintype V]
    {G : SimpleGraph V} {B : Fin 4 → Set V}
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hadj : ∀ i j, i ≠ j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v)
    {i : Fin 4} {v : V} (hBi : B i = {v}) :
    3 ≤ (G.neighborSet v).ncard := by
  have hex : ∀ j : Fin 4, j ≠ i → ∃ w ∈ B j, G.Adj v w := by
    intro j hj
    obtain ⟨u, hu, w, hw, huv⟩ := hadj i j hj.symm
    rw [hBi, Set.mem_singleton_iff] at hu
    subst hu
    exact ⟨w, hw, huv⟩
  choose f hfB hfA using hex
  let g : {j : Fin 4 // j ≠ i} → V := fun j => f j.1 j.2
  have hinj : Function.Injective g := by
    intro j1 j2 heq
    by_contra hne
    have hne' : j1.1 ≠ j2.1 := fun h => hne (Subtype.ext h)
    have h1 : g j1 ∈ B j1.1 := hfB j1.1 j1.2
    have h2 : g j1 ∈ B j2.1 := heq ▸ hfB j2.1 j2.2
    exact Set.disjoint_left.mp (hdisj j1.1 j2.1 hne') h1 h2
  have hsub : Set.range g ⊆ G.neighborSet v := by
    rintro x ⟨j, rfl⟩
    exact hfA j.1 j.2
  have hcard1 : (Set.range g).ncard = 3 := by
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
    fin_cases i <;> decide
  calc 3 = (Set.range g).ncard := hcard1.symm
    _ ≤ (G.neighborSet v).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Deleting a degree-2 vertex whose neighbors are adjacent preserves `HasK4Minor`. -/
private lemma hasK4Minor_del_deg2_triangle {V : Type} [Fintype V]
    {G : SimpleGraph V} {v u w : V}
    (hN : G.neighborSet v = {u, w}) (huw : G.Adj u w)
    (hK4 : HasK4Minor G) :
    HasK4Minor (G.induce {x : V | x ≠ v}) := by
  obtain ⟨B, hne, hdisj, hconn, hadj⟩ := hK4
  have huv_ne : u ≠ v := by
    have : G.Adj v u := by
      have : u ∈ G.neighborSet v := by rw [hN]; exact Or.inl rfl
      exact this
    exact (G.ne_of_adj this).symm
  have hwv_ne : w ≠ v := by
    have : G.Adj v w := by
      have : w ∈ G.neighborSet v := by rw [hN]; exact Or.inr rfl
      exact this
    exact (G.ne_of_adj this).symm
  let B' : Fin 4 → Set {x : V | x ≠ v} := fun i => {x | x.1 ∈ B i}
  by_cases hv : ∃ i, v ∈ B i
  · obtain ⟨i₀, hi₀⟩ := hv
    have hdeg : (G.neighborSet v).ncard ≤ 2 := by
      rw [hN]; exact (Set.ncard_insert_le u {w}).trans (by simp)
    have hnot_sing : B i₀ ≠ {v} := by
      intro hsing; have := bag_not_singleton_deg_le_two hdisj hadj hsing; omega
    have hne' : (B i₀ \ {v}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      apply hnot_sing
      ext x
      constructor
      · intro hx; by_contra hxv
        have : x ∈ B i₀ \ {v} := ⟨hx, hxv⟩
        rw [hempty] at this; exact this
      · intro hx; rw [Set.mem_singleton_iff] at hx; exact hx ▸ hi₀
    have huw_mem : u ∈ B i₀ ∨ w ∈ B i₀ := by
      obtain ⟨y, hyB, hyv⟩ := hne'
      obtain ⟨p⟩ := (hconn i₀).preconnected ⟨v, hi₀⟩ ⟨y, hyB⟩
      cases p with
      | nil => exact absurd rfl hyv
      | @cons _ z _ hstep _ =>
        have hzmem : z.1 ∈ G.neighborSet v := hstep
        rw [hN] at hzmem
        rcases hzmem with hz_eq | hz_eq
        · exact Or.inl (hz_eq ▸ z.2)
        · exact Or.inr (hz_eq ▸ z.2)
    have hB'ne : ∀ i, (B' i).Nonempty := by
      intro i
      by_cases hi : i = i₀
      · subst hi; obtain ⟨y, hyB, hyv⟩ := hne'; exact ⟨⟨y, hyv⟩, hyB⟩
      · obtain ⟨y, hyB⟩ := hne i
        exact ⟨⟨y, fun h => Set.disjoint_left.mp (hdisj i i₀ hi) hyB (h ▸ hi₀)⟩, hyB⟩
    refine ⟨B', hB'ne, ?_, ?_, ?_⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hx1 hx2; exact Set.disjoint_left.mp (hdisj i j hij) hx1 hx2
    · intro i
      have : Nonempty (B' i) := Set.nonempty_coe_sort.mpr (hB'ne i)
      refine ⟨fun a b => ?_⟩
      obtain ⟨p⟩ := (hconn i).preconnected ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩
      have lift : ∀ n : ℕ, ∀ {x y : B i} (q : (G.induce (B i)).Walk x y),
          q.length ≤ n → ∀ (hx : x.1 ≠ v) (hy : y.1 ≠ v),
          ((G.induce {z : V | z ≠ v}).induce (B' i)).Reachable
            ⟨⟨x.1, hx⟩, x.2⟩ ⟨⟨y.1, hy⟩, y.2⟩ := by
        intro n
        induction n with
        | zero =>
          intro x y q hlen hx hy
          cases q with
          | nil => exact SimpleGraph.Reachable.refl _
          | cons _ _ => simp at hlen
        | succ n ih =>
          intro x y q hlen hx hy
          cases q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons _ y1 _ hxy q1 =>
            by_cases hy1 : y1.1 = v
            · cases q1 with
              | nil => exact absurd hy1 hy
              | @cons _ t _ hyt q2 =>
                have htv : t.1 ≠ v := fun ht => G.ne_of_adj hyt (hy1.trans ht.symm)
                have hxN : x.1 ∈ G.neighborSet v := hy1 ▸ hxy.symm
                have htN : t.1 ∈ G.neighborSet v := hy1 ▸ hyt
                rw [hN] at hxN htN
                have hxt : ((G.induce {z : V | z ≠ v}).induce (B' i)).Reachable
                    ⟨⟨x.1, hx⟩, x.2⟩ ⟨⟨t.1, htv⟩, t.2⟩ := by
                  rcases hxN with hx_eq | hx_eq <;> rcases htN with ht_eq | ht_eq
                  · have : (⟨⟨x.1, hx⟩, x.2⟩ : B' i) = ⟨⟨t.1, htv⟩, t.2⟩ := by
                      ext; exact hx_eq.trans ht_eq.symm
                    rw [this]
                  · exact SimpleGraph.Adj.reachable (show G.Adj x.1 t.1 by rw [hx_eq, ht_eq]; exact huw)
                  · exact SimpleGraph.Adj.reachable (show G.Adj x.1 t.1 by rw [hx_eq, ht_eq]; exact huw.symm)
                  · have : (⟨⟨x.1, hx⟩, x.2⟩ : B' i) = ⟨⟨t.1, htv⟩, t.2⟩ := by
                      ext; exact hx_eq.trans ht_eq.symm
                    rw [this]
                have hlen2 : q2.length ≤ n := by simp at hlen; omega
                exact hxt.trans (ih q2 hlen2 htv hy)
            · have hstep : ((G.induce {z : V | z ≠ v}).induce (B' i)).Adj
                  ⟨⟨x.1, hx⟩, x.2⟩ ⟨⟨y1.1, hy1⟩, y1.2⟩ := hxy
              have hlen1 : q1.length ≤ n := by simp at hlen; omega
              exact (SimpleGraph.Adj.reachable hstep).trans (ih q1 hlen1 hy1 hy)
      exact lift p.length p le_rfl a.1.2 b.1.2
    · intro i j hij
      obtain ⟨x, hx, y, hy, hxy⟩ := hadj i j hij
      by_cases hxv : x = v
      · have hi : i = i₀ := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj i i₀ hne) (hxv ▸ hx) hi₀
        have hij0 : i₀ ≠ j := hi ▸ hij
        have hyv : y ≠ v := (G.ne_of_adj (hxv ▸ hxy)).symm
        have hyN : y ∈ G.neighborSet v := hxv ▸ hxy
        rw [hN] at hyN
        rcases hyN with hy_eq | hy_eq
        · have hu_not : u ∉ B i₀ := fun h => Set.disjoint_left.mp (hdisj i₀ j hij0) h (hy_eq ▸ hy)
          exact ⟨⟨w, hwv_ne⟩, hi ▸ huw_mem.resolve_left hu_not, ⟨y, hyv⟩, hy, hy_eq ▸ huw.symm⟩
        · have hw_not : w ∉ B i₀ := fun h => Set.disjoint_left.mp (hdisj i₀ j hij0) h (hy_eq ▸ hy)
          exact ⟨⟨u, huv_ne⟩, hi ▸ huw_mem.resolve_right hw_not, ⟨y, hyv⟩, hy, hy_eq ▸ huw⟩
      · by_cases hyv : y = v
        · have hj : j = i₀ := by
            by_contra hne
            exact Set.disjoint_left.mp (hdisj j i₀ hne) (hyv ▸ hy) hi₀
          have hij0 : i ≠ i₀ := hj ▸ hij
          have hxN : x ∈ G.neighborSet v := (hyv ▸ hxy).symm
          rw [hN] at hxN
          rcases hxN with hx_eq | hx_eq
          · have hu_not : u ∉ B i₀ := fun h => Set.disjoint_left.mp (hdisj i i₀ hij0) (hx_eq ▸ hx) h
            exact ⟨⟨x, hxv⟩, hx, ⟨w, hwv_ne⟩, hj ▸ huw_mem.resolve_left hu_not, hx_eq ▸ huw⟩
          · have hw_not : w ∉ B i₀ := fun h => Set.disjoint_left.mp (hdisj i i₀ hij0) (hx_eq ▸ hx) h
            exact ⟨⟨x, hxv⟩, hx, ⟨u, huv_ne⟩, hj ▸ huw_mem.resolve_right hw_not, hx_eq ▸ huw.symm⟩
        · exact ⟨⟨x, hxv⟩, hx, ⟨y, hyv⟩, hy, hxy⟩
  · push Not at hv
    refine ⟨B', ?_, ?_, ?_, ?_⟩
    · intro i; obtain ⟨y, hy⟩ := hne i; exact ⟨⟨y, fun h => hv i (h ▸ hy)⟩, hy⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hx1 hx2; exact Set.disjoint_left.mp (hdisj i j hij) hx1 hx2
    · intro i
      obtain ⟨y0, hy0⟩ := hne i
      have : Nonempty (B' i) := ⟨⟨⟨y0, fun h => hv i (h ▸ hy0)⟩, hy0⟩⟩
      refine ⟨fun a b => ?_⟩
      obtain ⟨p⟩ := (hconn i).preconnected ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩
      let f : (G.induce (B i)) →g ((G.induce {x : V | x ≠ v}).induce (B' i)) :=
        ⟨fun t => ⟨⟨t.1, fun h => hv i (h ▸ t.2)⟩, t.2⟩, fun h => h⟩
      exact ⟨p.map f⟩
    · intro i j hij
      obtain ⟨x, hx, y, hy, hxy⟩ := hadj i j hij
      exact ⟨⟨x, fun h => hv i (h ▸ hx)⟩, hx, ⟨y, fun h => hv j (h ▸ hy)⟩, hy, hxy⟩

private def addEdgeGraph {V : Type} (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ (a ≠ b ∧ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)))
  symm := ⟨fun _ _ h => by
    rcases h with h | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨hne.symm, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with h | ⟨hne, _⟩
    · exact G.loopless.irrefl _ h
    · exact hne rfl⟩

/-- Cut-set split of size `≤ 2` (`a` and `b` may be equal, in which case `addEdgeGraph G a a = G`). -/
private lemma hasK4Minor_cut_split {V : Type} [Fintype V]
    {G : SimpleGraph V} {a b : V}
    {C1 C2 : Set V}
    (hpart : ∀ x : V, x = a ∨ x = b ∨ x ∈ C1 ∨ x ∈ C2)
    (h1a : a ∉ C1) (h1b : b ∉ C1) (h2a : a ∉ C2) (h2b : b ∉ C2)
    (hdisj12 : Disjoint C1 C2)
    (hnoedge : ∀ x ∈ C1, ∀ y ∈ C2, ¬ G.Adj x y)
    (hK4 : HasK4Minor G) :
    HasK4Minor ((addEdgeGraph G a b).induce (C1 ∪ {a, b})) ∨
    HasK4Minor ((addEdgeGraph G a b).induce (C2 ∪ {a, b})) := by
  obtain ⟨B, hne, hdisj, hconn, hadj⟩ := hK4
  have hbag_side : ∀ i : Fin 4, a ∉ B i → b ∉ B i → B i ⊆ C1 ∨ B i ⊆ C2 := by
    intro i ha hb
    obtain ⟨x₀, hx₀⟩ := hne i
    have hx₀_side : x₀ ∈ C1 ∨ x₀ ∈ C2 := by
      rcases hpart x₀ with rfl | rfl | h | h
      · exact absurd hx₀ ha
      · exact absurd hx₀ hb
      · exact Or.inl h
      · exact Or.inr h
    rcases hx₀_side with hx₀1 | hx₀2
    · left
      intro y hy
      by_contra hy1
      obtain ⟨p⟩ := (hconn i).preconnected ⟨x₀, hx₀⟩ ⟨y, hy⟩
      obtain ⟨s, hs1, w, hw1, hsw⟩ :=
        walk_crosses_set {z : B i | z.1 ∈ C1} p hx₀1 hy1
      have hw_side : w.1 ∈ C2 := by
        rcases hpart w.1 with hwa | hwb | hwC1 | hwC2
        · exact absurd (hwa ▸ w.2) ha
        · exact absurd (hwb ▸ w.2) hb
        · exact absurd hwC1 hw1
        · exact hwC2
      exact hnoedge s.1 hs1 w.1 hw_side hsw
    · right
      intro y hy
      by_contra hy2
      obtain ⟨p⟩ := (hconn i).preconnected ⟨x₀, hx₀⟩ ⟨y, hy⟩
      obtain ⟨s, hs2, w, hw2, hsw⟩ :=
        walk_crosses_set {z : B i | z.1 ∈ C2} p hx₀2 hy2
      have hw_side : w.1 ∈ C1 := by
        rcases hpart w.1 with hwa | hwb | hwC1 | hwC2
        · exact absurd (hwa ▸ w.2) ha
        · exact absurd (hwb ▸ w.2) hb
        · exact hwC1
        · exact absurd hwC2 hw2
      exact hnoedge w.1 hw_side s.1 hs2 hsw.symm
  have hex_two : ∃ i j : Fin 4, i ≠ j ∧ a ∉ B i ∧ b ∉ B i ∧ a ∉ B j ∧ b ∉ B j := by
    let S : Finset (Fin 4) := Finset.univ.filter fun i => a ∉ B i ∧ b ∉ B i
    have hcard : 2 ≤ S.card := by
      have hbad : (Finset.univ.filter fun i : Fin 4 => a ∈ B i ∨ b ∈ B i).card ≤ 2 := by
        have hsub : (Finset.univ.filter fun i : Fin 4 => a ∈ B i ∨ b ∈ B i) ⊆
            (Finset.univ.filter fun i : Fin 4 => a ∈ B i) ∪
            (Finset.univ.filter fun i : Fin 4 => b ∈ B i) := by
          intro i hi; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
        have ha1 : (Finset.univ.filter fun i : Fin 4 => a ∈ B i).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro i hi j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
          by_contra hij
          exact Set.disjoint_left.mp (hdisj i j hij) hi hj
        have hb1 : (Finset.univ.filter fun i : Fin 4 => b ∈ B i).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro i hi j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
          by_contra hij
          exact Set.disjoint_left.mp (hdisj i j hij) hi hj
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
      have hcompl : S.card + (Finset.univ.filter fun i : Fin 4 => a ∈ B i ∨ b ∈ B i).card = 4 := by
        have hsum := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin 4))) (p := fun i => a ∈ B i ∨ b ∈ B i)
        have hS : S = Finset.univ.filter (fun i : Fin 4 => ¬ (a ∈ B i ∨ b ∈ B i)) := by
          ext i; simp [S, not_or]
        rw [hS, add_comm]
        exact hsum.trans (by decide)
      omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact ⟨i, j, hij, hi.1, hi.2, hj.1, hj.2⟩
  have project_to_side : ∀ (S1 S2 : Set V),
      (∀ x : V, x = a ∨ x = b ∨ x ∈ S1 ∨ x ∈ S2) →
      a ∉ S1 → b ∉ S1 → a ∉ S2 → b ∉ S2 →
      Disjoint S1 S2 →
      (∀ x ∈ S1, ∀ y ∈ S2, ¬ G.Adj x y) →
      (∃ i₀ j₀ : Fin 4, i₀ ≠ j₀ ∧ B i₀ ⊆ S1 ∧ B j₀ ⊆ S1) →
      HasK4Minor ((addEdgeGraph G a b).induce (S1 ∪ {a, b})) := by
    intro S1 S2 hp hs1a hs1b hs2a hs2b hd12 hne12 ⟨i₀, j₀, _, hBi₀, _⟩
    let U : Set V := S1 ∪ {a, b}
    let B' : Fin 4 → Set U := fun i => {x : U | x.1 ∈ B i}
    have hB'ne : ∀ i : Fin 4, (B' i).Nonempty := by
      intro i
      by_cases hi : i = i₀
      · subst hi; obtain ⟨x, hx⟩ := hne i; exact ⟨⟨x, Or.inl (hBi₀ hx)⟩, hx⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := hadj i i₀ hi
        have hxU : x ∈ U := by
          rcases hp x with rfl | rfl | h1 | h2
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl h1
          · exact absurd hxy.symm (hne12 y (hBi₀ hy) x h2)
        exact ⟨⟨x, hxU⟩, hx⟩
    refine ⟨B', hB'ne, ?_, ?_, ?_⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hx1 hx2; exact Set.disjoint_left.mp (hdisj i j hij) hx1 hx2
    · intro i
      have : Nonempty (B' i) := Set.nonempty_coe_sort.mpr (hB'ne i)
      refine ⟨fun x y => ?_⟩
      obtain ⟨p⟩ := (hconn i).preconnected ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
      have lift : ∀ n : ℕ, ∀ {u v : B i} (q : (G.induce (B i)).Walk u v),
          q.length ≤ n → ∀ (hu : u.1 ∈ U) (hv : v.1 ∈ U),
          (((addEdgeGraph G a b).induce U).induce (B' i)).Reachable
            ⟨⟨u.1, hu⟩, u.2⟩ ⟨⟨v.1, hv⟩, v.2⟩ := by
        intro n
        induction n with
        | zero =>
          intro u v q hlen hu hv
          cases q with
          | nil => exact SimpleGraph.Reachable.refl _
          | cons _ _ => simp at hlen
        | succ n ih =>
          intro u v q hlen hu hv
          cases q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons _ w _ huw q1 =>
            by_cases hwU : w.1 ∈ U
            · have hstep : (((addEdgeGraph G a b).induce U).induce (B' i)).Adj
                  ⟨⟨u.1, hu⟩, u.2⟩ ⟨⟨w.1, hwU⟩, w.2⟩ := Or.inl huw
              have hlen1 : q1.length ≤ n := by simp at hlen; omega
              exact (SimpleGraph.Adj.reachable hstep).trans (ih q1 hlen1 hwU hv)
            · have hw2 : w.1 ∈ S2 := by
                rcases hp w.1 with h | h | h | h
                · exact absurd (Or.inr (Or.inl h)) hwU
                · exact absurd (Or.inr (Or.inr h)) hwU
                · exact absurd (Or.inl h) hwU
                · exact h
              have hu_ab : u.1 = a ∨ u.1 = b := by
                rcases hp u.1 with h | h | h | h
                · exact Or.inl h
                · exact Or.inr h
                · exact absurd huw (hne12 u.1 h w.1 hw2)
                · rcases hu with h1 | h1
                  · exact absurd h (Set.disjoint_left.mp hd12 h1)
                  · exact h1
              have find_return : ∀ {z w_end : B i} (r : (G.induce (B i)).Walk z w_end),
                  w_end.1 ∈ U → z.1 ∈ S2 → ∃ (t : B i) (r' : (G.induce (B i)).Walk t w_end),
                    (t.1 = a ∨ t.1 = b) ∧ r'.length < r.length := by
                intro z w_end r
                induction r with
                | nil =>
                  intro hwe hz2
                  rcases hwe with h1 | h1
                  · exact absurd hz2 (Set.disjoint_left.mp hd12 h1)
                  · rcases h1 with h | h
                    · exact absurd (h ▸ hz2) hs2a
                    · exact absurd (h ▸ hz2) hs2b
                | @cons z z' w_end hzz' r1 ihr =>
                  intro hwe hz2
                  by_cases hz'U : z'.1 ∈ U
                  · have hz'_ab : z'.1 = a ∨ z'.1 = b := by
                      rcases hp z'.1 with h | h | h | h
                      · exact Or.inl h
                      · exact Or.inr h
                      · exact absurd hzz'.symm (hne12 z'.1 h z.1 hz2)
                      · rcases hz'U with h1 | h1
                        · exact absurd h (Set.disjoint_left.mp hd12 h1)
                        · exact h1
                    exact ⟨z', r1, hz'_ab, by simp⟩
                  · have hz'2 : z'.1 ∈ S2 := by
                      rcases hp z'.1 with h | h | h | h
                      · exact absurd (Or.inr (Or.inl h)) hz'U
                      · exact absurd (Or.inr (Or.inr h)) hz'U
                      · exact absurd (Or.inl h) hz'U
                      · exact h
                    obtain ⟨t, r', htab, hlt⟩ := ihr hwe hz'2
                    exact ⟨t, r', htab, by simp; omega⟩
              obtain ⟨t, r', htab, hlt⟩ := find_return q1 hv hw2
              have htU : t.1 ∈ U := Or.inr htab
              have hut : (((addEdgeGraph G a b).induce U).induce (B' i)).Reachable
                  ⟨⟨u.1, hu⟩, u.2⟩ ⟨⟨t.1, htU⟩, t.2⟩ := by
                by_cases hut_eq : u.1 = t.1
                · have : (⟨⟨u.1, hu⟩, u.2⟩ : B' i) = ⟨⟨t.1, htU⟩, t.2⟩ := by ext; exact hut_eq
                  rw [this]
                · have hpair : (u.1 = a ∧ t.1 = b) ∨ (u.1 = b ∧ t.1 = a) := by
                    rcases hu_ab with h1 | h1 <;> rcases htab with h2 | h2
                    · exact absurd (h1.trans h2.symm) hut_eq
                    · exact Or.inl ⟨h1, h2⟩
                    · exact Or.inr ⟨h1, h2⟩
                    · exact absurd (h1.trans h2.symm) hut_eq
                  exact SimpleGraph.Adj.reachable (Or.inr ⟨hut_eq, hpair⟩)
              have hlen' : r'.length ≤ n := by simp at hlen; omega
              exact hut.trans (ih r' hlen' htU hv)
      exact lift p.length p le_rfl x.1.2 y.1.2
    · intro i j hij
      obtain ⟨x, hx, y, hy, hxy⟩ := hadj i j hij
      by_cases hxU : x ∈ U
      · by_cases hyU : y ∈ U
        · exact ⟨⟨x, hxU⟩, hx, ⟨y, hyU⟩, hy, Or.inl hxy⟩
        · have hy2 : y ∈ S2 := by
            rcases hp y with h | h | h | h
            · exact absurd (Or.inr (Or.inl h)) hyU
            · exact absurd (Or.inr (Or.inr h)) hyU
            · exact absurd (Or.inl h) hyU
            · exact h
          have hx_ab : x = a ∨ x = b := by
            rcases hp x with h | h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd hxy (hne12 x h y hy2)
            · rcases hxU with h1 | h1
              · exact absurd h (Set.disjoint_left.mp hd12 h1)
              · exact h1
          obtain ⟨zU, hzB⟩ := hB'ne j
          obtain ⟨q⟩ := (hconn j).preconnected ⟨y, hy⟩ ⟨zU.1, hzB⟩
          obtain ⟨s, hs2, w, hw2, hsw⟩ :=
            walk_crosses_set {z : B j | z.1 ∈ S2} q hy2 (by
              rcases zU.2 with h1 | h1
              · exact Set.disjoint_left.mp hd12 h1
              · rcases h1 with h | h
                · exact fun hz => hs2a (h ▸ hz)
                · exact fun hz => hs2b (h ▸ hz))
          have hw_ab : w.1 = a ∨ w.1 = b := by
            rcases hp w.1 with h | h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd hsw.symm (hne12 w.1 h s.1 hs2)
            · exact absurd h hw2
          have hxw_ne : x ≠ w.1 := fun h =>
            Set.disjoint_left.mp (hdisj i j hij) hx (h ▸ w.2)
          have hpair : (x = a ∧ w.1 = b) ∨ (x = b ∧ w.1 = a) := by
            rcases hx_ab with h1 | h1 <;> rcases hw_ab with h2 | h2
            · exact absurd (h1.trans h2.symm) hxw_ne
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2⟩
            · exact absurd (h1.trans h2.symm) hxw_ne
          exact ⟨⟨x, hxU⟩, hx, ⟨w.1, Or.inr hw_ab⟩, w.2, Or.inr ⟨hxw_ne, hpair⟩⟩
      · have hx2 : x ∈ S2 := by
          rcases hp x with h | h | h | h
          · exact absurd (Or.inr (Or.inl h)) hxU
          · exact absurd (Or.inr (Or.inr h)) hxU
          · exact absurd (Or.inl h) hxU
          · exact h
        obtain ⟨z1, hz1⟩ := hB'ne i
        obtain ⟨q1⟩ := (hconn i).preconnected ⟨x, hx⟩ ⟨z1.1, hz1⟩
        obtain ⟨s1, hs1, w1, hw1, hsw1⟩ :=
          walk_crosses_set {z : B i | z.1 ∈ S2} q1 hx2 (by
            rcases z1.2 with h1 | h1
            · exact Set.disjoint_left.mp hd12 h1
            · rcases h1 with h | h
              · exact fun hz => hs2a (h ▸ hz)
              · exact fun hz => hs2b (h ▸ hz))
        have hw1_ab : w1.1 = a ∨ w1.1 = b := by
          rcases hp w1.1 with h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd hsw1.symm (hne12 w1.1 h s1.1 hs1)
          · exact absurd h hw1
        have hw2_ex : ∃ w2 : B j, w2.1 = a ∨ w2.1 = b := by
          by_cases hy2 : y ∈ S2
          · obtain ⟨z2, hz2⟩ := hB'ne j
            obtain ⟨q2⟩ := (hconn j).preconnected ⟨y, hy⟩ ⟨z2.1, hz2⟩
            obtain ⟨s2, hs2, w2, hw2, hsw2⟩ :=
              walk_crosses_set {z : B j | z.1 ∈ S2} q2 hy2 (by
                rcases z2.2 with h1 | h1
                · exact Set.disjoint_left.mp hd12 h1
                · rcases h1 with h | h
                  · exact fun hz => hs2a (h ▸ hz)
                  · exact fun hz => hs2b (h ▸ hz))
            refine ⟨w2, ?_⟩
            rcases hp w2.1 with h | h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd hsw2.symm (hne12 w2.1 h s2.1 hs2)
            · exact absurd h hw2
          · refine ⟨⟨y, hy⟩, ?_⟩
            rcases hp y with h | h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd hxy.symm (hne12 y h x hx2)
            · exact absurd h hy2
        obtain ⟨w2, hw2_ab⟩ := hw2_ex
        have hne12w : w1.1 ≠ w2.1 := fun h =>
          Set.disjoint_left.mp (hdisj i j hij) w1.2 (h ▸ w2.2)
        have hpair : (w1.1 = a ∧ w2.1 = b) ∨ (w1.1 = b ∧ w2.1 = a) := by
          rcases hw1_ab with h1 | h1 <;> rcases hw2_ab with h2 | h2
          · exact absurd (h1.trans h2.symm) hne12w
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact absurd (h1.trans h2.symm) hne12w
        exact ⟨⟨w1.1, Or.inr hw1_ab⟩, w1.2, ⟨w2.1, Or.inr hw2_ab⟩, w2.2, Or.inr ⟨hne12w, hpair⟩⟩
  obtain ⟨i, j, hij, hai, hbi, haj, hbj⟩ := hex_two
  rcases hbag_side i hai hbi with hi1 | hi2 <;> rcases hbag_side j haj hbj with hj1 | hj2
  · exact Or.inl (project_to_side C1 C2 hpart h1a h1b h2a h2b hdisj12 hnoedge ⟨i, j, hij, hi1, hj1⟩)
  · obtain ⟨u, hu, v, hv, huv⟩ := hadj i j hij
    exact absurd huv (hnoedge u (hi1 hu) v (hj2 hv))
  · obtain ⟨u, hu, v, hv, huv⟩ := hadj i j hij
    exact absurd huv.symm (hnoedge v (hj1 hv) u (hi2 hu))
  · exact Or.inr (project_to_side C2 C1
      (fun x => by rcases hpart x with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h)))
      h2a h2b h1a h1b hdisj12.symm (fun x hx y hy h => hnoedge y hy x hx h.symm)
      ⟨i, j, hij, hi2, hj2⟩)

/-- Helper: a 1-cut cannot exist in a vertex-minimal K4-minor graph. -/
private lemma no_one_cut_of_vertex_minimal_k4 {V : Type} [Fintype V]
    {M : SimpleGraph V}
    (hK4 : HasK4Minor M)
    (hmin : ∀ v : V, ¬ HasK4Minor (M.induce {x : V | x ≠ v}))
    (c : V) (C1 C2 : Set V)
    (hpart : ∀ x : V, x = c ∨ x ∈ C1 ∨ x ∈ C2)
    (h1c : c ∉ C1) (h2c : c ∉ C2)
    (hdisj12 : Disjoint C1 C2)
    (hnoedge : ∀ x ∈ C1, ∀ y ∈ C2, ¬ M.Adj x y)
    (hne1 : C1.Nonempty) (hne2 : C2.Nonempty) : False := by
  have heq : addEdgeGraph M c c = M := by
    ext x y; simp only [addEdgeGraph, or_iff_left_iff_imp]
    rintro ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact absurd rfl hne
  have hpart' : ∀ x : V, x = c ∨ x = c ∨ x ∈ C1 ∨ x ∈ C2 := fun x =>
    by rcases hpart x with h | h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))
  rcases hasK4Minor_cut_split (a := c) (b := c) hpart' h1c h1c h2c h2c hdisj12 hnoedge hK4 with h1 | h2
  · rw [heq] at h1
    obtain ⟨s, hs⟩ := hne2
    have hsub : C1 ∪ {c, c} ⊆ {x : V | x ≠ s} := by
      intro x hx heq_x; subst heq_x
      rcases hx with h | (rfl | rfl)
      · exact Set.disjoint_left.mp hdisj12 h hs
      · exact h2c hs
      · exact h2c hs
    let emb : (M.induce (C1 ∪ {c, c})) ↪g (M.induce {x : V | x ≠ s}) :=
      ⟨⟨fun x => ⟨x.1, hsub x.2⟩, fun _ _ h => Subtype.ext (congrArg Subtype.val h : _)⟩, Iff.rfl⟩
    exact hmin s (b1_minor_of_embedding emb h1)
  · rw [heq] at h2
    obtain ⟨s, hs⟩ := hne1
    have hsub : C2 ∪ {c, c} ⊆ {x : V | x ≠ s} := by
      intro x hx heq_x; subst heq_x
      rcases hx with h | (rfl | rfl)
      · exact Set.disjoint_left.mp hdisj12 hs h
      · exact h1c hs
      · exact h1c hs
    let emb : (M.induce (C2 ∪ {c, c})) ↪g (M.induce {x : V | x ≠ s}) :=
      ⟨⟨fun x => ⟨x.1, hsub x.2⟩, fun _ _ h => Subtype.ext (congrArg Subtype.val h : _)⟩, Iff.rfl⟩
    exact hmin s (b1_minor_of_embedding emb h2)

/-- Every vertex-minimal K4-minor graph with minimum degree at least 3 is 3-connected! -/
private lemma three_connected_of_vertex_minimal_k4 {V : Type} [Fintype V]
    {M : SimpleGraph V}
    (hdeg : ∀ v : V, 3 ≤ (M.neighborSet v).ncard)
    (hK4 : HasK4Minor M)
    (hmin : ∀ v : V, ¬ HasK4Minor (M.induce {x : V | x ≠ v})) :
    ∀ a b : V, (M.induce {x : V | x ≠ a ∧ x ≠ b}).Connected := by
  intro a b
  have hcard4 : 4 ≤ Fintype.card V := by
    obtain ⟨B, hne, _, _, _⟩ := hK4
    obtain ⟨v0, _⟩ := hne 0
    have h1 := hdeg v0
    have hsub : M.neighborSet v0 ⊆ {x : V | x ≠ v0} := fun x hx => (M.ne_of_adj hx).symm
    have h2 : (M.neighborSet v0).ncard ≤ ({x : V | x ≠ v0} : Set V).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    have h3 : ({x : V | x ≠ v0} : Set V).ncard = Fintype.card V - 1 := by
      have : ({x : V | x ≠ v0} : Set V) = ((Finset.univ.erase v0 : Finset V) : Set V) := by
        ext x; simp
      rw [this, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  have hne_ab : Nonempty {x : V | x ≠ a ∧ x ≠ b} := by
    have hlt : ({a, b} : Finset V).card < (Finset.univ : Finset V).card := by
      calc ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
        _ < Fintype.card V := by omega
        _ = (Finset.univ : Finset V).card := Finset.card_univ.symm
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact ⟨⟨x, hx.1, hx.2⟩⟩
  by_contra hnotconn
  rw [SimpleGraph.connected_iff_exists_forall_reachable] at hnotconn
  push Not at hnotconn
  obtain ⟨x₀⟩ := hne_ab
  obtain ⟨y₀, hy₀⟩ := hnotconn x₀
  let C1 : Set V := {x : V | ∃ hx : x ≠ a ∧ x ≠ b,
    (M.induce {z : V | z ≠ a ∧ z ≠ b}).Reachable x₀ ⟨x, hx⟩}
  let C2 : Set V := {x : V | ∃ hx : x ≠ a ∧ x ≠ b,
    ¬ (M.induce {z : V | z ≠ a ∧ z ≠ b}).Reachable x₀ ⟨x, hx⟩}
  have hx₀1 : x₀.1 ∈ C1 := ⟨x₀.2, SimpleGraph.Reachable.refl _⟩
  have hy₀2 : y₀.1 ∈ C2 := ⟨y₀.2, hy₀⟩
  have hpart : ∀ x : V, x = a ∨ x = b ∨ x ∈ C1 ∨ x ∈ C2 := by
    intro x
    by_cases hxa : x = a
    · exact Or.inl hxa
    · by_cases hxb : x = b
      · exact Or.inr (Or.inl hxb)
      · by_cases hr : (M.induce {z : V | z ≠ a ∧ z ≠ b}).Reachable x₀ ⟨x, hxa, hxb⟩
        · exact Or.inr (Or.inr (Or.inl ⟨⟨hxa, hxb⟩, hr⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨hxa, hxb⟩, hr⟩))
  have h1a : a ∉ C1 := fun ⟨⟨h, _⟩, _⟩ => h rfl
  have h1b : b ∉ C1 := fun ⟨⟨_, h⟩, _⟩ => h rfl
  have h2a : a ∉ C2 := fun ⟨⟨h, _⟩, _⟩ => h rfl
  have h2b : b ∉ C2 := fun ⟨⟨_, h⟩, _⟩ => h rfl
  have hdisj12 : Disjoint C1 C2 := by
    rw [Set.disjoint_left]
    rintro x ⟨_, hr1⟩ ⟨_, hr2⟩; exact hr2 hr1
  have hnoedge : ∀ x ∈ C1, ∀ y ∈ C2, ¬ M.Adj x y := by
    rintro x ⟨hx, hr1⟩ y ⟨hy, hr2⟩ hxy
    exact hr2 (hr1.trans (SimpleGraph.Adj.reachable hxy))
  by_cases hab : a = b
  · subst hab
    exact no_one_cut_of_vertex_minimal_k4 hK4 hmin a C1 C2
      (fun x => by rcases hpart x with h | h | h | h; exact Or.inl h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))
      h1a h2a hdisj12 hnoedge ⟨x₀.1, hx₀1⟩ ⟨y₀.1, hy₀2⟩
  · have kill_side : ∀ (S1 S2 : Set V),
        (∀ x : V, x = a ∨ x = b ∨ x ∈ S1 ∨ x ∈ S2) →
        a ∉ S1 → b ∉ S1 → a ∉ S2 → b ∉ S2 →
        Disjoint S1 S2 →
        (∀ x ∈ S1, ∀ y ∈ S2, ¬ M.Adj x y) →
        S2.Nonempty →
        HasK4Minor ((addEdgeGraph M a b).induce (S1 ∪ {a, b})) →
        False := by
      intro S1 S2 hp hs1a hs1b hs2a hs2b hd12 hne12 ⟨s₀, hs₀⟩ hK4_S1
      by_cases hbridge : ∃ (c₁ : S2) (c₂ : S2), M.Adj a c₁.1 ∧ M.Adj b c₂.1 ∧
          (M.induce S2).Reachable c₁ c₂
      · let P_len : ℕ → Prop := fun k =>
          ∃ (c₁ : S2) (c₂ : S2) (w : (M.induce S2).Walk c₁ c₂),
            M.Adj a c₁.1 ∧ M.Adj b c₂.1 ∧ w.length = k
        have hex_len : ∃ k, P_len k := by
          obtain ⟨c1, c2, ha1, hb2, ⟨w⟩⟩ := hbridge
          exact ⟨w.length, c1, c2, w, ha1, hb2, rfl⟩
        let k₀ := Nat.find hex_len
        obtain ⟨c₁, c₂, w, ha1, hb2, hwlen⟩ := Nat.find_spec hex_len
        have hex_z : ∃ z ∈ S2, ∀ t ∈ w.support, t.1 ≠ z := by
          by_contra hall
          push Not at hall
          by_cases hk0 : k₀ = 0
          · have hS2_eq : S2 = {c₁.1} := by
              ext z
              constructor
              · intro hz
                obtain ⟨t, ht, rfl⟩ := hall z hz
                cases w with
                | nil =>
                  simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ht
                  rw [Set.mem_singleton_iff, ht]
                | cons _ _ => simp at hwlen; omega
              · intro hz; rw [Set.mem_singleton_iff] at hz; exact hz ▸ c₁.2
            have hsub : M.neighborSet c₁.1 ⊆ {a, b} := by
              intro x hx
              rcases hp x with rfl | rfl | h1 | h2
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd hx.symm (hne12 x h1 c₁.1 c₁.2)
              · rw [hS2_eq, Set.mem_singleton_iff] at h2
                exact absurd h2 (M.ne_of_adj hx).symm
            have hle2 : (M.neighborSet c₁.1).ncard ≤ 2 :=
              (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_insert_le a {b}).trans (by simp))
            have := hdeg c₁.1
            omega
          · cases w with
            | nil => simp at hwlen; exact hk0 hwlen.symm
            | @cons _ c₁' _ hstep w' =>
              have hw'len : w'.length + 1 = k₀ := by simpa using hwlen
              have hnot_b : ¬ M.Adj c₁.1 b := by
                intro hcb
                have : P_len 0 := ⟨c₁, c₁, .nil, ha1, hcb.symm, rfl⟩
                have := Nat.find_min' hex_len this
                omega
              have hnot_later : ∀ t ∈ w'.support, t ≠ c₁' → ¬ M.Adj c₁.1 t.1 := by
                intro t ht htne hct
                have hlt : (w'.dropUntil t ht).length < w'.length := by
                  have hsum := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec w' ht)
                  rw [SimpleGraph.Walk.length_append] at hsum
                  have htk_pos : 0 < (w'.takeUntil t ht).length := by
                    cases w'.takeUntil t ht with
                    | nil => exact absurd rfl htne
                    | cons _ _ => simp
                  omega
                let w_short : (M.induce S2).Walk c₁ c₂ := SimpleGraph.Walk.cons hct (w'.dropUntil t ht)
                have hP : P_len w_short.length := ⟨c₁, c₂, w_short, ha1, hb2, rfl⟩
                have hmin_k : k₀ ≤ w_short.length := Nat.find_min' hex_len hP
                have hws : w_short.length = (w'.dropUntil t ht).length + 1 := rfl
                omega
              have hsub : M.neighborSet c₁.1 ⊆ {a, c₁'.1} := by
                intro x hx
                rcases hp x with rfl | rfl | h1 | h2
                · exact Or.inl rfl
                · exact absurd hx hnot_b
                · exact absurd hx.symm (hne12 x h1 c₁.1 c₁.2)
                · obtain ⟨t, ht, rfl⟩ := hall x h2
                  simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at ht
                  rcases ht with rfl | ht'
                  · exact absurd hx (M.loopless.irrefl _)
                  · by_cases htc : t = c₁'
                    · exact Or.inr (congrArg Subtype.val htc)
                    · exact absurd hx (hnot_later t ht' htc)
              have hle2 : (M.neighborSet c₁.1).ncard ≤ 2 :=
                (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_insert_le a {c₁'.1}).trans (by simp))
              have := hdeg c₁.1
              omega
        obtain ⟨z, hz2, hz_not⟩ := hex_z
        let Mz := M.induce {x : V | x ≠ z}
        have hz_not_U : ∀ x ∈ S1 ∪ {a, b}, x ≠ z := by
          intro x hx heq; subst heq
          rcases hx with h1 | (rfl | rfl)
          · exact Set.disjoint_left.mp hd12 h1 hz2
          · exact hs2a hz2
          · exact hs2b hz2
        let U' : Set {x : V | x ≠ z} := {x | x.1 ∈ S1 ∪ {a, b}}
        let C' : Set {x : V | x ≠ z} := {x | ∃ t ∈ w.support, t.1 = x.1}
        have huU' : (⟨a, hz_not_U a (Or.inr (Or.inl rfl))⟩ : {x : V | x ≠ z}) ∈ U' :=
          Or.inr (Or.inl rfl)
        have hvU' : (⟨b, hz_not_U b (Or.inr (Or.inr rfl))⟩ : {x : V | x ≠ z}) ∈ U' :=
          Or.inr (Or.inr rfl)
        have hdisjUC : Disjoint U' C' := by
          rw [Set.disjoint_left]
          rintro x hxU ⟨t, _, ht⟩
          have hx2 : x.1 ∈ S2 := ht ▸ t.2
          rcases hxU with h1 | (h | h)
          · exact Set.disjoint_left.mp hd12 h1 hx2
          · exact hs2a (h ▸ hx2)
          · exact hs2b (h ▸ hx2)
        have hC'conn : (Mz.induce C').Connected := by
          have hc1_mem : (⟨c₁.1, hz_not c₁ (w.start_mem_support)⟩ : {x : V | x ≠ z}) ∈ C' :=
            ⟨c₁, w.start_mem_support, rfl⟩
          have : Nonempty C' := ⟨⟨⟨c₁.1, hz_not c₁ w.start_mem_support⟩, hc1_mem⟩⟩
          have hreach : ∀ {t : S2} (ht : t ∈ w.support),
              (Mz.induce C').Reachable
                ⟨⟨c₁.1, hz_not c₁ w.start_mem_support⟩, hc1_mem⟩
                ⟨⟨t.1, hz_not t ht⟩, ⟨t, ht, rfl⟩⟩ := by
            intro t ht
            let p := w.takeUntil t ht
            have hp_sub : ∀ s ∈ p.support, s ∈ w.support := fun s hs =>
              SimpleGraph.Walk.support_takeUntil_subset_support w ht hs
            have hlift : ∀ {x y : S2} (q : (M.induce S2).Walk x y)
                (hq : ∀ s ∈ q.support, s ∈ w.support),
                (Mz.induce C').Reachable
                  ⟨⟨x.1, hz_not x (hq x q.start_mem_support)⟩, ⟨x, hq x q.start_mem_support, rfl⟩⟩
                  ⟨⟨y.1, hz_not y (hq y q.end_mem_support)⟩, ⟨y, hq y q.end_mem_support, rfl⟩⟩ := by
              intro x y q
              induction q with
              | nil => intro _; exact SimpleGraph.Reachable.refl _
              | @cons x y1 z1 hxy q1 ih =>
                intro hq
                have hq1 : ∀ s ∈ q1.support, s ∈ w.support := fun s hs =>
                  hq s (by simp [hs])
                have hstep : (Mz.induce C').Adj
                    ⟨⟨x.1, hz_not x (hq x (by simp))⟩, ⟨x, hq x (by simp), rfl⟩⟩
                    ⟨⟨y1.1, hz_not y1 (hq1 y1 q1.start_mem_support)⟩, ⟨y1, hq1 y1 q1.start_mem_support, rfl⟩⟩ := hxy
                exact (SimpleGraph.Adj.reachable hstep).trans (ih hq1)
            exact hlift p hp_sub
          refine ⟨fun x y => ?_⟩
          obtain ⟨tx, htx, hx_eq⟩ := x.2
          obtain ⟨ty, hty, hy_eq⟩ := y.2
          have rx := hreach htx
          have ry := hreach hty
          have hx' : (⟨⟨tx.1, hz_not tx htx⟩, ⟨tx, htx, rfl⟩⟩ : C') = x := by ext; exact hx_eq
          have hy' : (⟨⟨ty.1, hz_not ty hty⟩, ⟨ty, hty, rfl⟩⟩ : C') = y := by ext; exact hy_eq
          exact (hx' ▸ rx).symm.trans (hy' ▸ ry)
        have hK4_U' : HasK4Minor ({
            Adj := fun x y : U' => Mz.Adj x.1 y.1 ∨
              (x.1 = ⟨a, hz_not_U a (Or.inr (Or.inl rfl))⟩ ∧ y.1 = ⟨b, hz_not_U b (Or.inr (Or.inr rfl))⟩) ∨
              (x.1 = ⟨b, hz_not_U b (Or.inr (Or.inr rfl))⟩ ∧ y.1 = ⟨a, hz_not_U a (Or.inr (Or.inl rfl))⟩)
            symm := ⟨fun x y h => by
              rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl h.symm
              · exact Or.inr (Or.inr ⟨h2, h1⟩)
              · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
            loopless := ⟨fun x h => by
              rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Mz.loopless.irrefl _ h
              · exact hab (congrArg Subtype.val (h1.symm.trans h2))
              · exact hab (congrArg Subtype.val (h2.symm.trans h1))⟩ } : SimpleGraph U') := by
          let e : ((addEdgeGraph M a b).induce (S1 ∪ {a, b})) ≃g ({
            Adj := fun x y : U' => Mz.Adj x.1 y.1 ∨
              (x.1 = ⟨a, hz_not_U a (Or.inr (Or.inl rfl))⟩ ∧ y.1 = ⟨b, hz_not_U b (Or.inr (Or.inr rfl))⟩) ∨
              (x.1 = ⟨b, hz_not_U b (Or.inr (Or.inr rfl))⟩ ∧ y.1 = ⟨a, hz_not_U a (Or.inr (Or.inl rfl))⟩)
            symm := ⟨fun x y h => by
              rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl h.symm
              · exact Or.inr (Or.inr ⟨h2, h1⟩)
              · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
            loopless := ⟨fun x h => by
              rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Mz.loopless.irrefl _ h
              · exact hab (congrArg Subtype.val (h1.symm.trans h2))
              · exact hab (congrArg Subtype.val (h2.symm.trans h1))⟩ } : SimpleGraph U') :=
            { toFun := fun x => ⟨⟨x.1, hz_not_U x.1 x.2⟩, x.2⟩
              invFun := fun x => ⟨x.1.1, x.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_rel_iff' := by
                intro x y
                change (M.Adj x.1 y.1 ∨ _ ∨ _) ↔ (M.Adj x.1 y.1 ∨ (x.1 ≠ y.1 ∧ _))
                constructor
                · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
                  · exact Or.inl h
                  · have hx1 : x.1 = a := congrArg Subtype.val h1
                    have hy1 : y.1 = b := congrArg Subtype.val h2
                    exact Or.inr ⟨by rw [hx1, hy1]; exact hab, Or.inl ⟨hx1, hy1⟩⟩
                  · have hx1 : x.1 = b := congrArg Subtype.val h1
                    have hy1 : y.1 = a := congrArg Subtype.val h2
                    exact Or.inr ⟨by rw [hx1, hy1]; exact Ne.symm hab, Or.inr ⟨hx1, hy1⟩⟩
                · rintro (h | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
                  · exact Or.inl h
                  · exact Or.inr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
                  · exact Or.inr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩) }
          exact hasK4Minor_of_iso e hK4_S1
        have hK4_Mz : HasK4Minor Mz :=
          hasK4Minor_of_add_edge_via_comp U'
            ⟨a, hz_not_U a (Or.inr (Or.inl rfl))⟩ ⟨b, hz_not_U b (Or.inr (Or.inr rfl))⟩
            huU' hvU' (fun h => hab (congrArg Subtype.val h))
            C' hdisjUC hC'conn
            ⟨c₁.1, hz_not c₁ w.start_mem_support⟩ ⟨c₂.1, hz_not c₂ w.end_mem_support⟩
            ⟨c₁, w.start_mem_support, rfl⟩ ⟨c₂, w.end_mem_support, rfl⟩
            ha1 hb2 hK4_U'
        exact hmin z hK4_Mz
      · -- No path in S2 connects N(a)∩S2 to N(b)∩S2 => component K0 of s₀ in S2 has a 1-cut!
        let K0 : Set V := {x : V | ∃ hx : x ∈ S2, (M.induce S2).Reachable ⟨s₀, hs₀⟩ ⟨x, hx⟩}
        have hs₀K0 : s₀ ∈ K0 := ⟨hs₀, SimpleGraph.Reachable.refl _⟩
        have hK0_sub : K0 ⊆ S2 := fun _ ⟨h, _⟩ => h
        have hnot_both : ¬ ((∃ x ∈ K0, M.Adj a x) ∧ (∃ y ∈ K0, M.Adj b y)) := by
          rintro ⟨⟨x, ⟨hx2, hrx⟩, hax⟩, ⟨y, ⟨hy2, hry⟩, hby⟩⟩
          exact hbridge ⟨⟨x, hx2⟩, ⟨y, hy2⟩, hax, hby, hrx.symm.trans hry⟩
        have hex_cut : ∃ c d : V, c ≠ d ∧ c ∉ K0 ∧ d ∉ K0 ∧
            (∀ x ∈ K0, ∀ y, y ≠ c → y ∉ K0 → ¬ M.Adj x y) := by
          by_cases haK : ∃ x ∈ K0, M.Adj a x
          · have hbK : ¬ ∃ y ∈ K0, M.Adj b y := fun hb => hnot_both ⟨haK, hb⟩
            push Not at hbK
            refine ⟨a, b, hab, fun h => hs2a (hK0_sub h), fun h => hs2b (hK0_sub h), ?_⟩
            intro x hx y hyc hyK hxy
            rcases hp y with rfl | rfl | h1 | h2
            · exact hyc rfl
            · exact hbK x hx hxy.symm
            · exact hne12 y h1 x (hK0_sub hx) hxy.symm
            · exact hyK ⟨h2, hx.2.trans (SimpleGraph.Adj.reachable hxy)⟩
          · push Not at haK
            refine ⟨b, a, Ne.symm hab, fun h => hs2b (hK0_sub h), fun h => hs2a (hK0_sub h), ?_⟩
            intro x hx y hyc hyK hxy
            rcases hp y with rfl | rfl | h1 | h2
            · exact haK x hx hxy.symm
            · exact hyc rfl
            · exact hne12 y h1 x (hK0_sub hx) hxy.symm
            · exact hyK ⟨h2, hx.2.trans (SimpleGraph.Adj.reachable hxy)⟩
        obtain ⟨c, d, hcd, hcK0, hdK0, hcut⟩ := hex_cut
        let Rest : Set V := {y : V | y ≠ c ∧ y ∉ K0}
        exact no_one_cut_of_vertex_minimal_k4 hK4 hmin c K0 Rest
          (fun x => by
            by_cases hxc : x = c
            · exact Or.inl hxc
            · by_cases hxK : x ∈ K0
              · exact Or.inr (Or.inl hxK)
              · exact Or.inr (Or.inr ⟨hxc, hxK⟩))
          hcK0 (fun h => h.1 rfl)
          (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1)
          (fun x hx y hy => hcut x hx y hy.1 hy.2)
          ⟨s₀, hs₀K0⟩ ⟨d, Ne.symm hcd, hdK0⟩
    rcases hasK4Minor_cut_split hpart h1a h1b h2a h2b hdisj12 hnoedge hK4 with h1 | h2
    · exact kill_side C1 C2 hpart h1a h1b h2a h2b hdisj12 hnoedge ⟨y₀.1, hy₀2⟩ h1
    · exact kill_side C2 C1
        (fun x => by rcases hpart x with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h)))
        h2a h2b h1a h1b hdisj12.symm (fun x hx y hy h => hnoedge y hy x hx h.symm)
        ⟨x₀.1, hx₀1⟩ h2


private def IsMaxK4Free {V : Type} (T : SimpleGraph V) : Prop :=
  ¬ HasK4Minor T ∧ ∀ a b : V, a ≠ b → ¬ T.Adj a b → HasK4Minor (addEdgeGraph T a b)

private lemma exists_maxK4Free_ge {V : Type} [Fintype V] (K : SimpleGraph V) (hK : ¬ HasK4Minor K) :
    ∃ T : SimpleGraph V, K ≤ T ∧ IsMaxK4Free T := by
  let S : Finset (SimpleGraph V) := Finset.univ.filter fun G => K ≤ G ∧ ¬ HasK4Minor G
  have hSne : S.Nonempty := ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hK⟩⟩
  obtain ⟨T, hTS, hTmax⟩ := Finset.exists_max_image S (fun G => G.edgeFinset.card) hSne
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hTS
  refine ⟨T, hTS.1, hTS.2, fun a b hab hnab => ?_⟩
  by_contra hnoK4
  let T' := addEdgeGraph T a b
  have hle : T ≤ T' := fun _ _ h => Or.inl h
  have hT'S : T' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTS.1.trans hle, hnoK4⟩
  have hcard_le := hTmax T' hT'S
  have hlt : T.edgeFinset.card < T'.edgeFinset.card := by
    refine Finset.card_lt_card ⟨fun e he => ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono hle he
    · intro hsub
      have hmem : s(a, b) ∈ T'.edgeFinset := by
        rw [SimpleGraph.mem_edgeFinset]
        exact Or.inr ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
      have hmemT := hsub hmem
      rw [SimpleGraph.mem_edgeFinset] at hmemT
      exact hnab hmemT
  omega

/-- Every maximal K4-minor-free graph on `|V| ≥ 3` vertices is connected. -/
private lemma maxK4Free_connected {V : Type} [Fintype V] (hV : 3 ≤ Fintype.card V)
    {T : SimpleGraph V} (hT : IsMaxK4Free T) : T.Connected := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_contra hnot
  rw [SimpleGraph.connected_iff_exists_forall_reachable] at hnot
  push Not at hnot
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀, hw₀⟩ := hnot v₀
  have hne : v₀ ≠ w₀ := fun h => hw₀ (h ▸ SimpleGraph.Reachable.refl _)
  have hnad : ¬ T.Adj v₀ w₀ := fun h => hw₀ (SimpleGraph.Adj.reachable h)
  have hK4 := hT.2 v₀ w₀ hne hnad
  obtain ⟨B, hneB, hdisj, hconn, hadj⟩ := hK4
  let C1 : Set V := {x : V | T.Reachable v₀ x}
  let C2 : Set V := {x : V | ¬ T.Reachable v₀ x}
  have hv₀1 : v₀ ∈ C1 := SimpleGraph.Reachable.refl v₀
  have hw₀2 : w₀ ∈ C2 := hw₀
  have hcross : ∀ x ∈ C1, ∀ y ∈ C2, (addEdgeGraph T v₀ w₀).Adj x y → x = v₀ ∧ y = w₀ := by
    intro x hx y hy hxy
    rcases hxy with h | ⟨_, ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩⟩
    · exact absurd (hx.trans (SimpleGraph.Adj.reachable h)) hy
    · exact ⟨hx_eq, hy_eq⟩
    · exact absurd (hx_eq ▸ hx) hw₀2
  have hside_no_v0 : ∀ i : Fin 4, v₀ ∉ B i → B i ⊆ C1 ∨ B i ⊆ C2 := by
    intro i hv0
    obtain ⟨x₀, hx₀⟩ := hneB i
    by_cases hx1 : x₀ ∈ C1
    · left; intro y hy; by_contra hy1
      obtain ⟨p⟩ := (hconn i).preconnected ⟨x₀, hx₀⟩ ⟨y, hy⟩
      obtain ⟨s, hs1, w, hw1, hsw⟩ := walk_crosses_set {z : B i | z.1 ∈ C1} p hx1 hy1
      exact hv0 ((hcross s.1 hs1 w.1 hw1 hsw).1 ▸ s.2)
    · right; intro y hy; by_contra hy2
      obtain ⟨p⟩ := (hconn i).preconnected ⟨x₀, hx₀⟩ ⟨y, hy⟩
      obtain ⟨s, hs2, w, hw2, hsw⟩ := walk_crosses_set {z : B i | z.1 ∈ C2} p hx1 hy2
      have hw1 : w.1 ∈ C1 := not_not.mp hw2
      exact hv0 ((hcross w.1 hw1 s.1 hs2 hsw.symm).1 ▸ w.2)
  have hall_same : (∀ i : Fin 4, v₀ ∉ B i → B i ⊆ C1) ∨ (∀ i : Fin 4, v₀ ∉ B i → B i ⊆ C2) := by
    by_contra hboth; push Not at hboth
    obtain ⟨⟨i, hvi, hni1⟩, ⟨j, hvj, hnj2⟩⟩ := hboth
    have hi2 : B i ⊆ C2 := (hside_no_v0 i hvi).resolve_left hni1
    have hj1 : B j ⊆ C1 := (hside_no_v0 j hvj).resolve_right hnj2
    have hij : i ≠ j := by intro h; subst h; obtain ⟨x, hx⟩ := hneB i; exact hi2 hx (hj1 hx)
    obtain ⟨x, hx, y, hy, hxy⟩ := hadj j i hij.symm
    exact hvj ((hcross x (hj1 hx) y (hi2 hy) hxy).1 ▸ hx)
  rcases hall_same with hall1 | hall2
  · let B' : Fin 4 → Set V := fun i => B i ∩ C1
    have hB'ne : ∀ i, (B' i).Nonempty := by
      intro i; by_cases hv : v₀ ∈ B i
      · exact ⟨v₀, hv, hv₀1⟩
      · obtain ⟨x, hx⟩ := hneB i; exact ⟨x, hx, hall1 i hv hx⟩
    apply hT.1
    refine ⟨B', hB'ne, fun i j hij => (hdisj i j hij).mono Set.inter_subset_left Set.inter_subset_left, ?_, ?_⟩
    · intro i
      have : Nonempty (B' i) := Set.nonempty_coe_sort.mpr (hB'ne i)
      refine ⟨fun x y => ?_⟩
      obtain ⟨p⟩ := (hconn i).preconnected ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩
      have lift : ∀ n : ℕ, ∀ {u v : B i} (q : ((addEdgeGraph T v₀ w₀).induce (B i)).Walk u v),
          q.length ≤ n → ∀ (hu : u.1 ∈ C1) (hv : v.1 ∈ C1),
          (T.induce (B' i)).Reachable ⟨u.1, u.2, hu⟩ ⟨v.1, v.2, hv⟩ := by
        intro n; induction n with
        | zero => intro u v q hlen hu hv; cases q with | nil => exact SimpleGraph.Reachable.refl _ | cons _ _ => simp at hlen
        | succ n ih =>
          intro u v q hlen hu hv; cases q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons _ w _ huw q1 =>
            by_cases hw1 : w.1 ∈ C1
            · have hTadj : T.Adj u.1 w.1 := by
                rcases huw with h | ⟨_, ⟨_, hy_eq⟩ | ⟨hx_eq, _⟩⟩
                · exact h
                · exact absurd (hy_eq ▸ hw1) hw₀2
                · exact absurd (hx_eq ▸ hu) hw₀2
              exact (SimpleGraph.Adj.reachable (show (T.induce (B' i)).Adj ⟨u.1, u.2, hu⟩ ⟨w.1, w.2, hw1⟩ from hTadj)).trans
                (ih q1 (by simp at hlen; omega) hw1 hv)
            · have hu_eq : u.1 = v₀ := (hcross u.1 hu w.1 hw1 huw).1
              have find_ret : ∀ {z w_end : B i} (r : ((addEdgeGraph T v₀ w₀).induce (B i)).Walk z w_end),
                  w_end.1 ∈ C1 → z.1 ∈ C2 → ∃ (t : B i) (r' : ((addEdgeGraph T v₀ w₀).induce (B i)).Walk t w_end),
                    t.1 = v₀ ∧ r'.length < r.length := by
                intro z w_end r; induction r with
                | nil => intro hwe hz2; exact absurd hwe hz2
                | @cons z z' w_end hzz' r1 ihr =>
                  intro hwe hz2
                  by_cases hz'1 : z'.1 ∈ C1
                  · exact ⟨z', r1, (hcross z'.1 hz'1 z.1 hz2 hzz'.symm).1, by simp⟩
                  · obtain ⟨t, r', ht, hlt⟩ := ihr hwe hz'1
                    exact ⟨t, r', ht, by simp; omega⟩
              obtain ⟨t, r', ht, hlt⟩ := find_ret q1 hv hw1
              have hut : (⟨u.1, u.2, hu⟩ : B' i) = ⟨t.1, t.2, ht ▸ hv₀1⟩ := by
                ext; exact hu_eq.trans ht.symm
              rw [hut]
              exact ih r' (by simp at hlen; omega) (ht ▸ hv₀1) hv
      exact lift p.length p le_rfl x.2.2 y.2.2
    · intro i j hij
      obtain ⟨x, hx, y, hy, hxy⟩ := hadj i j hij
      by_cases hx1 : x ∈ C1
      · by_cases hy1 : y ∈ C1
        · have hTxy : T.Adj x y := by
            rcases hxy with h | ⟨_, ⟨_, hy_eq⟩ | ⟨hx_eq, _⟩⟩
            · exact h
            · exact absurd (hy_eq ▸ hy1) hw₀2
            · exact absurd (hx_eq ▸ hx1) hw₀2
          exact ⟨x, ⟨hx, hx1⟩, y, ⟨hy, hy1⟩, hTxy⟩
        · have := hcross x hx1 y hy1 hxy
          have hvj : v₀ ∉ B j := fun h => Set.disjoint_left.mp (hdisj i j hij) (this.1 ▸ hx) h
          exact absurd (hall1 j hvj hy) hy1
      · by_cases hy1 : y ∈ C1
        · have := hcross y hy1 x hx1 hxy.symm
          have hvi : v₀ ∉ B i := fun h => Set.disjoint_left.mp (hdisj i j hij) h (this.1 ▸ hy)
          exact absurd (hall1 i hvi hx) hx1
        · have hvi : v₀ ∈ B i := by by_contra h; exact hx1 (hall1 i h hx)
          have hvj : v₀ ∈ B j := by by_contra h; exact hy1 (hall1 j h hy)
          exact absurd hvj (Set.disjoint_left.mp (hdisj i j hij) hvi)
  · let B' : Fin 4 → Set V := fun i => B i ∩ C2
    have hB'ne : ∀ i, (B' i).Nonempty := by
      intro i; by_cases hv : v₀ ∈ B i
      · have hex_j : ∃ j : Fin 4, j ≠ i ∧ w₀ ∉ B j := by
          let S : Finset (Fin 4) := Finset.univ.filter fun j => j ≠ i ∧ w₀ ∉ B j
          have hSpos : 0 < S.card := by
            have h1 : (Finset.univ.filter fun j : Fin 4 => j = i ∨ w₀ ∈ B j).card ≤ 2 := by
              have hsub : (Finset.univ.filter fun j : Fin 4 => j = i ∨ w₀ ∈ B j) ⊆
                  {i} ∪ (Finset.univ.filter fun j : Fin 4 => w₀ ∈ B j) := by
                intro j hj; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
              have hw1 : (Finset.univ.filter fun j : Fin 4 => w₀ ∈ B j).card ≤ 1 := by
                rw [Finset.card_le_one]; intro a ha b hb
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                by_contra hab; exact Set.disjoint_left.mp (hdisj a b hab) ha hb
              exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by simp; omega))
            have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
              (p := fun j => j = i ∨ w₀ ∈ B j)
            have hS : S = Finset.univ.filter (fun j : Fin 4 => ¬ (j = i ∨ w₀ ∈ B j)) := by
              ext j; simp [S, not_or]
            rw [hS]
            have htot : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
            omega
          obtain ⟨j, hj⟩ := Finset.card_pos.mp hSpos
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨j, hj.1, hj.2⟩
        obtain ⟨j, hji, hwj⟩ := hex_j
        have hvj : v₀ ∉ B j := fun h => Set.disjoint_left.mp (hdisj i j hji.symm) hv h
        obtain ⟨x, hx, y, hy, hxy⟩ := hadj i j hji.symm
        have hy2 : y ∈ C2 := hall2 j hvj hy
        by_cases hx2 : x ∈ C2
        · exact ⟨x, hx, hx2⟩
        · have hx1 : x ∈ C1 := not_not.mp hx2
          exact absurd ((hcross x hx1 y hy2 hxy).2 ▸ hy) hwj
      · obtain ⟨x, hx⟩ := hneB i; exact ⟨x, hx, hall2 i hv hx⟩
    apply hT.1
    refine ⟨B', hB'ne, fun i j hij => (hdisj i j hij).mono Set.inter_subset_left Set.inter_subset_left, ?_, ?_⟩
    · intro i
      have : Nonempty (B' i) := Set.nonempty_coe_sort.mpr (hB'ne i)
      refine ⟨fun x y => ?_⟩
      obtain ⟨p⟩ := (hconn i).preconnected ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩
      have lift : ∀ n : ℕ, ∀ {u v : B i} (q : ((addEdgeGraph T v₀ w₀).induce (B i)).Walk u v),
          q.length ≤ n → ∀ (hu : u.1 ∈ C2) (hv : v.1 ∈ C2),
          (T.induce (B' i)).Reachable ⟨u.1, u.2, hu⟩ ⟨v.1, v.2, hv⟩ := by
        intro n; induction n with
        | zero => intro u v q hlen hu hv; cases q with | nil => exact SimpleGraph.Reachable.refl _ | cons _ _ => simp at hlen
        | succ n ih =>
          intro u v q hlen hu hv; cases q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons _ w _ huw q1 =>
            by_cases hw2 : w.1 ∈ C2
            · have hTadj : T.Adj u.1 w.1 := by
                rcases huw with h | ⟨_, ⟨hx_eq, _⟩ | ⟨_, hy_eq⟩⟩
                · exact h
                · exact absurd (hx_eq ▸ hu) (not_not.mpr hv₀1)
                · exact absurd (hy_eq ▸ hw2) (not_not.mpr hv₀1)
              exact (SimpleGraph.Adj.reachable (show (T.induce (B' i)).Adj ⟨u.1, u.2, hu⟩ ⟨w.1, w.2, hw2⟩ from hTadj)).trans
                (ih q1 (by simp at hlen; omega) hw2 hv)
            · have hw1 : w.1 ∈ C1 := not_not.mp hw2
              have hu_eq : u.1 = w₀ := (hcross w.1 hw1 u.1 hu huw.symm).2
              have find_ret : ∀ {z w_end : B i} (r : ((addEdgeGraph T v₀ w₀).induce (B i)).Walk z w_end),
                  w_end.1 ∈ C2 → z.1 ∈ C1 → ∃ (t : B i) (r' : ((addEdgeGraph T v₀ w₀).induce (B i)).Walk t w_end),
                    t.1 = w₀ ∧ r'.length < r.length := by
                intro z w_end r; induction r with
                | nil => intro hwe hz1; exact absurd hz1 hwe
                | @cons z z' w_end hzz' r1 ihr =>
                  intro hwe hz1
                  by_cases hz'2 : z'.1 ∈ C2
                  · exact ⟨z', r1, (hcross z.1 hz1 z'.1 hz'2 hzz').2, by simp⟩
                  · have hz'1 : z'.1 ∈ C1 := not_not.mp hz'2
                    obtain ⟨t, r', ht, hlt⟩ := ihr hwe hz'1
                    exact ⟨t, r', ht, by simp; omega⟩
              obtain ⟨t, r', ht, hlt⟩ := find_ret q1 hv hw1
              have hut : (⟨u.1, u.2, hu⟩ : B' i) = ⟨t.1, t.2, ht ▸ hw₀2⟩ := by
                ext; exact hu_eq.trans ht.symm
              rw [hut]
              exact ih r' (by simp at hlen; omega) (ht ▸ hw₀2) hv
      exact lift p.length p le_rfl x.2.2 y.2.2
    · intro i j hij
      obtain ⟨x, hx, y, hy, hxy⟩ := hadj i j hij
      by_cases hx2 : x ∈ C2
      · by_cases hy2 : y ∈ C2
        · have hTxy : T.Adj x y := by
            rcases hxy with h | ⟨_, ⟨hx_eq, _⟩ | ⟨_, hy_eq⟩⟩
            · exact h
            · exact absurd (hx_eq ▸ hx2) (not_not.mpr hv₀1)
            · exact absurd (hy_eq ▸ hy2) (not_not.mpr hv₀1)
          exact ⟨x, ⟨hx, hx2⟩, y, ⟨hy, hy2⟩, hTxy⟩
        · have hy1 : y ∈ C1 := not_not.mp hy2
          have := hcross y hy1 x hx2 hxy.symm
          obtain ⟨z, hzB, hz2⟩ := hB'ne j
          obtain ⟨p⟩ := (hconn j).preconnected ⟨y, hy⟩ ⟨z, hzB⟩
          obtain ⟨s, hs1, w, hw1, hsw⟩ := walk_crosses_set {t : B j | t.1 ∈ C1} p hy1 hz2
          have hw_eq := (hcross s.1 hs1 w.1 hw1 hsw).2
          exact absurd (hw_eq ▸ w.2) (Set.disjoint_left.mp (hdisj i j hij) (this.2 ▸ hx))
      · have hx1 : x ∈ C1 := not_not.mp hx2
        by_cases hy2 : y ∈ C2
        · have := hcross x hx1 y hy2 hxy
          obtain ⟨z, hzB, hz2⟩ := hB'ne i
          obtain ⟨p⟩ := (hconn i).preconnected ⟨x, hx⟩ ⟨z, hzB⟩
          obtain ⟨s, hs1, w, hw1, hsw⟩ := walk_crosses_set {t : B i | t.1 ∈ C1} p hx1 hz2
          have hw_eq := (hcross s.1 hs1 w.1 hw1 hsw).2
          exact absurd (this.2 ▸ hy) (Set.disjoint_left.mp (hdisj i j hij) (hw_eq ▸ w.2))
        · have hvi : v₀ ∈ B i := by by_contra h; exact hx2 (hall2 i h hx)
          have hvj : v₀ ∈ B j := by by_contra h; exact hy2 (hall2 j h hy)
          exact absurd hvj (Set.disjoint_left.mp (hdisj i j hij) hvi)

private lemma maxK4Free_min_deg_two {V : Type} [Fintype V] (hV : 3 ≤ Fintype.card V)
    {T : SimpleGraph V} (hT : IsMaxK4Free T) (v : V) :
    2 ≤ (T.neighborSet v).ncard := by
  have hconn := maxK4Free_connected hV hT
  by_contra hlt
  have hle1 : (T.neighborSet v).ncard ≤ 1 := by omega
  have hne : (T.neighborSet v).Nonempty := by
    have hlt1 : ({v} : Finset V).card < (Finset.univ : Finset V).card := by
      simp [Finset.card_univ]; omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt1
    obtain ⟨p⟩ := hconn.preconnected v w
    cases p with
    | nil => exact absurd (Finset.mem_singleton_self v) hw
    | @cons _ a _ hva _ => exact ⟨a, hva⟩
  obtain ⟨a, hva⟩ := hne
  have hN_eq : T.neighborSet v = {a} := by
    ext x; constructor
    · intro hx; by_contra hxa
      have h2 : 2 ≤ (T.neighborSet v).ncard := by
        have hsub : ({a, x} : Set V) ⊆ T.neighborSet v := by
          intro y hy; rcases hy with rfl | rfl; exact hva; exact hx
        calc 2 = ({a, x} : Set V).ncard := (Set.ncard_pair (Ne.symm hxa)).symm
          _ ≤ (T.neighborSet v).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
    · intro hx; rw [Set.mem_singleton_iff] at hx; exact hx ▸ hva
  have hex_b : ∃ b : V, b ≠ v ∧ T.Adj a b := by
    have hlt2 : ({v, a} : Finset V).card < (Finset.univ : Finset V).card := by
      calc ({v, a} : Finset V).card ≤ 2 := Finset.card_le_two
        _ < Fintype.card V := by omega
        _ = (Finset.univ : Finset V).card := Finset.card_univ.symm
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    obtain ⟨p⟩ := hconn.preconnected a w
    obtain ⟨s, hs, b, hb, hsb⟩ := walk_crosses_set ({v, a} : Set V) p (Or.inr rfl) (by
      rintro (rfl | rfl); exact hw.1 rfl; exact hw.2 rfl)
    have hbv : b ≠ v := fun h => hb (Or.inl h)
    rcases hs with hsv | hsa
    · have : b ∈ T.neighborSet v := hsv ▸ hsb
      rw [hN_eq, Set.mem_singleton_iff] at this
      exact absurd (Or.inr this) hb
    · exact ⟨b, hbv, hsa ▸ hsb⟩
  obtain ⟨b, hbv, hab⟩ := hex_b
  have hnb : ¬ T.Adj v b := by
    intro hvb
    have : b ∈ T.neighborSet v := hvb
    rw [hN_eq, Set.mem_singleton_iff] at this
    exact T.ne_of_adj hab this.symm
  have hK4 := hT.2 v b (Ne.symm hbv) hnb
  have hN' : (addEdgeGraph T v b).neighborSet v = {a, b} := by
    ext x; constructor
    · rintro (hx | ⟨_, ⟨_, rfl⟩ | ⟨hvb', _⟩⟩)
      · have : x ∈ T.neighborSet v := hx; rw [hN_eq, Set.mem_singleton_iff] at this; exact Or.inl this
      · exact Or.inr rfl
      · exact absurd hvb'.symm hbv
    · rintro (rfl | rfl)
      · exact Or.inl hva
      · exact Or.inr ⟨Ne.symm hbv, Or.inl ⟨rfl, rfl⟩⟩
  have hK4' := hasK4Minor_del_deg2_triangle hN' (Or.inl hab) hK4
  have heq : (addEdgeGraph T v b).induce {x : V | x ≠ v} = T.induce {x : V | x ≠ v} := by
    ext x y
    change (T.Adj x.1 y.1 ∨ (x.1 ≠ y.1 ∧ ((x.1 = v ∧ y.1 = b) ∨ (x.1 = b ∧ y.1 = v)))) ↔ T.Adj x.1 y.1
    constructor
    · rintro (h | ⟨_, ⟨hx, _⟩ | ⟨_, hy⟩⟩)
      · exact h
      · exact absurd hx x.2
      · exact absurd hy y.2
    · exact Or.inl
  rw [heq] at hK4'
  exact hT.1 (hasK4Minor_of_induce hK4')

private lemma maxK4Free_deg2_simplicial {V : Type} [Fintype V]
    {T : SimpleGraph V} (hT : IsMaxK4Free T) {v a b : V} (hab : a ≠ b)
    (hN : T.neighborSet v = {a, b}) :
    T.Adj a b ∧ IsMaxK4Free (T.induce {x : V | x ≠ v}) := by
  have hva : T.Adj v a := by
    have : a ∈ T.neighborSet v := by rw [hN]; exact Or.inl rfl
    exact this
  have hvb : T.Adj v b := by
    have : b ∈ T.neighborSet v := by rw [hN]; exact Or.inr rfl
    exact this
  have hadj : T.Adj a b := by
    by_contra hnab
    have hK4 := hT.2 a b hab hnab
    have hN' : (addEdgeGraph T a b).neighborSet v = {a, b} := by
      ext x; constructor
      · rintro (hx | ⟨_, ⟨hva', _⟩ | ⟨hvb', _⟩⟩)
        · exact hN ▸ (show x ∈ T.neighborSet v from hx)
        · exact absurd hva' (T.ne_of_adj hva)
        · exact absurd hvb' (T.ne_of_adj hvb)
      · intro hx; exact Or.inl (show x ∈ T.neighborSet v by rw [hN]; exact hx)
    have hK4_del := hasK4Minor_del_deg2_triangle hN' (Or.inr ⟨hab, Or.inl ⟨rfl, rfl⟩⟩) hK4
    have hav : a ≠ v := (T.ne_of_adj hva).symm
    have hbv : b ≠ v := (T.ne_of_adj hvb).symm
    have hCconn : (T.induce ({v} : Set V)).Connected := by
      have : Nonempty ({v} : Set V) := ⟨⟨v, rfl⟩⟩
      refine ⟨fun x y => ?_⟩
      have : x = y := Subtype.ext (x.2.trans y.2.symm)
      rw [this]
    have hK4_T := hasK4Minor_of_add_edge_via_comp {x : V | x ≠ v} a b hav hbv hab
      {v} (Set.disjoint_left.mpr fun x hx1 hx2 => hx1 hx2) hCconn v v rfl rfl hva.symm hvb.symm
      (by
        convert hK4_del using 1
        ext x y
        change (T.Adj x.1 y.1 ∨ (x.1 = a ∧ y.1 = b) ∨ (x.1 = b ∧ y.1 = a)) ↔
          (T.Adj x.1 y.1 ∨ (x.1 ≠ y.1 ∧ ((x.1 = a ∧ y.1 = b) ∨ (x.1 = b ∧ y.1 = a))))
        constructor
        · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
          · exact Or.inr ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
        · rintro (h | ⟨_, h'⟩); exact Or.inl h; exact Or.inr h')
    exact hT.1 hK4_T
  refine ⟨hadj, fun h => hT.1 (hasK4Minor_of_induce h), fun x y hxy hnxy => ?_⟩
  have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
  have hK4 := hT.2 x.1 y.1 hxy' hnxy
  have hN' : (addEdgeGraph T x.1 y.1).neighborSet v = {a, b} := by
    ext z; constructor
    · rintro (hz | ⟨_, ⟨hvx, _⟩ | ⟨hvy, _⟩⟩)
      · exact hN ▸ (show z ∈ T.neighborSet v from hz)
      · exact absurd hvx.symm x.2
      · exact absurd hvy.symm y.2
    · intro hz; exact Or.inl (show z ∈ T.neighborSet v by rw [hN]; exact hz)
  have hK4' := hasK4Minor_del_deg2_triangle hN' (Or.inl hadj) hK4
  convert hK4' using 1
  ext p q
  change (T.Adj p.1 q.1 ∨ (p ≠ q ∧ ((p = x ∧ q = y) ∨ (p = y ∧ q = x)))) ↔
    (T.Adj p.1 q.1 ∨ (p.1 ≠ q.1 ∧ ((p.1 = x.1 ∧ q.1 = y.1) ∨ (p.1 = y.1 ∧ q.1 = x.1))))
  simp [Subtype.ext_iff]

private lemma maxK4Free_two_nonadj_deg2 :
    ∀ n : ℕ, 4 ≤ n → ∀ (V : Type) [Fintype V], Fintype.card V = n →
      ∀ T : SimpleGraph V, IsMaxK4Free T →
      ∃ u w : V, u ≠ w ∧ ¬ T.Adj u w ∧
        (T.neighborSet u).ncard = 2 ∧ (T.neighborSet w).ncard = 2 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h4 V _ hcard T hT
    obtain ⟨v, hv_le⟩ := dirac_min_deg_le_two (by omega) T hT.1
    have hv_ge := maxK4Free_min_deg_two (by omega) hT v
    have hv2 : (T.neighborSet v).ncard = 2 := by omega
    obtain ⟨a, b, hab, hN⟩ := Set.ncard_eq_two.mp hv2
    obtain ⟨hadj_ab, hT'⟩ := maxK4Free_deg2_simplicial hT hab hN
    have hcard' : Fintype.card {x : V | x ≠ v} = n := by
      have : Fintype.card {x : V | x ≠ v} = (Finset.univ.erase v).card := by
        rw [Fintype.card_subtype]; congr 1; ext x; simp
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
    by_cases hn3 : n = 3
    · have hlt : ({v, a, b} : Finset V).card < (Finset.univ : Finset V).card := by
        calc ({v, a, b} : Finset V).card ≤ 3 :=
              (Finset.card_insert_le _ _).trans (by have := Finset.card_le_two (a := a) (b := b); omega)
          _ < Fintype.card V := by omega
          _ = (Finset.univ : Finset V).card := Finset.card_univ.symm
      obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      have hnc : ¬ T.Adj v c := by
        intro hvc; have : c ∈ T.neighborSet v := hvc; rw [hN] at this
        rcases this with h1 | h1; exact hc.2.1 h1; exact hc.2.2 h1
      have hc_sub : T.neighborSet c ⊆ {a, b} := by
        intro x hx
        by_contra hxab
        have hxv : x ≠ v := fun h => hnc (h ▸ hx.symm)
        have hxc : x ≠ c := (T.ne_of_adj hx).symm
        have hsub4 : ({v, a, b, c} : Finset V) = Finset.univ := by
          apply Finset.eq_univ_of_card
          have hva : v ≠ a := T.ne_of_adj ((SimpleGraph.mem_neighborSet T v a).mp (by rw [hN]; exact Or.inl rfl))
          have hvb : v ≠ b := T.ne_of_adj ((SimpleGraph.mem_neighborSet T v b).mp (by rw [hN]; exact Or.inr rfl))
          have hcv : v ≠ c := Ne.symm hc.1
          have hca : a ≠ c := Ne.symm hc.2.1
          have hcb : b ≠ c := Ne.symm hc.2.2
          rw [Finset.card_insert_of_notMem (by simp [hva, hvb, hcv]),
              Finset.card_insert_of_notMem (by simp [hab, hca]),
              Finset.card_insert_of_notMem (by simp [hcb]),
              Finset.card_singleton]
          omega
        have hxmem : x ∈ ({v, a, b, c} : Finset V) := by rw [hsub4]; exact Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
        rcases hxmem with rfl | rfl | rfl | rfl
        · exact hxv rfl
        · exact hxab (Or.inl rfl)
        · exact hxab (Or.inr rfl)
        · exact hxc rfl
      have hc_le : (T.neighborSet c).ncard ≤ 2 :=
        (Set.ncard_le_ncard hc_sub (Set.toFinite _)).trans ((Set.ncard_insert_le a {b}).trans (by simp))
      have hc_ge := maxK4Free_min_deg_two (by omega) hT c
      exact ⟨v, c, Ne.symm hc.1, hnc, hv2, by omega⟩
    · obtain ⟨x, y, hxy, hnxy, hx2, hy2⟩ := ih (by omega) {x : V | x ≠ v} hcard' (T.induce {x : V | x ≠ v}) hT'
      have hor : (x.1 ≠ a ∧ x.1 ≠ b) ∨ (y.1 ≠ a ∧ y.1 ≠ b) := by
        by_contra hboth; push Not at hboth
        have hxab : x.1 = a ∨ x.1 = b := by by_cases h : x.1 = a; exact Or.inl h; exact Or.inr (hboth.1 h)
        have hyab : y.1 = a ∨ y.1 = b := by by_cases h : y.1 = a; exact Or.inl h; exact Or.inr (hboth.2 h)
        rcases hxab with hxa | hxb <;> rcases hyab with hya | hyb
        · exact hxy (Subtype.ext (hxa.trans hya.symm))
        · exact hnxy (show T.Adj x.1 y.1 by rw [hxa, hyb]; exact hadj_ab)
        · exact hnxy (show T.Adj x.1 y.1 by rw [hxb, hya]; exact hadj_ab.symm)
        · exact hxy (Subtype.ext (hxb.trans hyb.symm))
      rcases hor with ⟨hxa, hxb⟩ | ⟨hya, hyb⟩
      · have hnvx : ¬ T.Adj v x.1 := by
          intro h; have : x.1 ∈ T.neighborSet v := h; rw [hN] at this
          rcases this with h1 | h1; exact hxa h1; exact hxb h1
        have hx2T : (T.neighborSet x.1).ncard = 2 := by
          have := theory_card_ncard_induce T v x
          simp only [show ¬ T.Adj x.1 v from fun h => hnvx h.symm, if_false, add_zero] at this
          omega
        exact ⟨v, x.1, Ne.symm x.2, hnvx, hv2, hx2T⟩
      · have hnvy : ¬ T.Adj v y.1 := by
          intro h; have : y.1 ∈ T.neighborSet v := h; rw [hN] at this
          rcases this with h1 | h1; exact hya h1; exact hyb h1
        have hy2T : (T.neighborSet y.1).ncard = 2 := by
          have := theory_card_ncard_induce T v y
          simp only [show ¬ T.Adj y.1 v from fun h => hnvy h.symm, if_false, add_zero] at this
          omega
        exact ⟨v, y.1, Ne.symm y.2, hnvy, hv2, hy2T⟩

private structure TwoPathDecomp {V : Type} (T : SimpleGraph V) (u w : V) where
  X : List V
  Y : List V
  hXne : X ≠ []
  hYne : Y ≠ []
  hnd : (u :: w :: (X ++ Y)).Nodup
  hcov : ∀ v : V, v = u ∨ v = w ∨ v ∈ X ∨ v ∈ Y
  huX : T.Adj u (X.head hXne)
  huY : T.Adj u (Y.head hYne)
  hwX : T.Adj w (X.getLast hXne)
  hwY : T.Adj w (Y.getLast hYne)
  hXchain : ∀ (i : ℕ) (h : i + 1 < X.length), T.Adj X[i] X[i + 1]
  hYchain : ∀ (j : ℕ) (h : j + 1 < Y.length), T.Adj Y[j] Y[j + 1]
  hNu : T.neighborSet u = {X.head hXne, Y.head hYne}
  hNw : T.neighborSet w = {X.getLast hXne, Y.getLast hYne}
  hXnoChord : ∀ (i j : ℕ) (hi : i < X.length) (hj : j < X.length),
    T.Adj X[i] X[j] → i + 1 = j ∨ j + 1 = i
  hYnoChord : ∀ (i j : ℕ) (hi : i < Y.length) (hj : j < Y.length),
    T.Adj Y[i] Y[j] → i + 1 = j ∨ j + 1 = i
  hXcut : ∀ (i : ℕ) (hi : i + 1 < X.length),
    ∃ (j : ℕ) (_ : j < Y.length),
      ∀ (a b : V),
        (a = u ∨ (∃ p, ∃ hp : p < X.length, p ≤ i ∧ a = X[p]) ∨ (∃ q, ∃ hq : q < Y.length, q < j ∧ a = Y[q])) →
        (b = w ∨ (∃ p, ∃ hp : p < X.length, i < p ∧ b = X[p]) ∨ (∃ q, ∃ hq : q < Y.length, j < q ∧ b = Y[q])) →
        T.Adj a b → a = X[i] ∧ b = X[i + 1]
  hYcut : ∀ (j : ℕ) (hj : j + 1 < Y.length),
    ∃ (i : ℕ) (_ : i < X.length),
      ∀ (a b : V),
        (a = u ∨ (∃ p, ∃ hp : p < X.length, p < i ∧ a = X[p]) ∨ (∃ q, ∃ hq : q < Y.length, q ≤ j ∧ a = Y[q])) →
        (b = w ∨ (∃ p, ∃ hp : p < X.length, i < p ∧ b = X[p]) ∨ (∃ q, ∃ hq : q < Y.length, j < q ∧ b = Y[q])) →
        T.Adj a b → a = Y[j] ∧ b = Y[j + 1]

private lemma exists_twoPathDecomp :
    ∀ n : ℕ, 4 ≤ n → ∀ (V : Type) [Fintype V], Fintype.card V = n →
      ∀ (T : SimpleGraph V) (u w : V), IsMaxK4Free T →
      u ≠ w → (T.neighborSet u).ncard = 2 → (T.neighborSet w).ncard = 2 →
      (∀ x : V, x ≠ u → x ≠ w → 3 ≤ (T.neighborSet x).ncard) →
      Nonempty (TwoPathDecomp T u w) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h4 V _ hcard T u w hT huw hu2 hw2 hge3
    obtain ⟨a, b, hab, hNu⟩ := Set.ncard_eq_two.mp hu2
    obtain ⟨hadj_ab, hT'⟩ := maxK4Free_deg2_simplicial hT hab hNu
    have hua : T.Adj u a := (SimpleGraph.mem_neighborSet T u a).mp (by rw [hNu]; exact Or.inl rfl)
    have hub : T.Adj u b := (SimpleGraph.mem_neighborSet T u b).mp (by rw [hNu]; exact Or.inr rfl)
    have hau : a ≠ u := (T.ne_of_adj hua).symm
    have hbu : b ≠ u := (T.ne_of_adj hub).symm
    have hnuw : ¬ T.Adj u w := by
      obtain ⟨x, y, hxy, hnxy, hx2, hy2⟩ := maxK4Free_two_nonadj_deg2 (n + 1) h4 V hcard T hT
      have hxu : x = u ∨ x = w := by by_contra h; push Not at h; have := hge3 x h.1 h.2; omega
      have hyu : y = u ∨ y = w := by by_contra h; push Not at h; have := hge3 y h.1 h.2; omega
      rcases hxu with rfl | rfl <;> rcases hyu with rfl | rfl
      · exact absurd rfl hxy
      · exact hnxy
      · exact fun h => hnxy h.symm
      · exact absurd rfl hxy
    have haw : a ≠ w := fun h => hnuw (h ▸ hua)
    have hbw : b ≠ w := fun h => hnuw (h ▸ hub)
    have hcard' : Fintype.card {x : V | x ≠ u} = n := by
      have : Fintype.card {x : V | x ≠ u} = (Finset.univ.erase u).card := by
        rw [Fintype.card_subtype]; congr 1; ext x; simp
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
    by_cases hn3 : n = 3
    · have hcov : ∀ v : V, v = u ∨ v = w ∨ v ∈ ([a] : List V) ∨ v ∈ ([b] : List V) := by
        intro v
        have h4s : ({u, w, a, b} : Finset V) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_insert_of_notMem (by simp [huw, hau.symm, hbu.symm]),
              Finset.card_insert_of_notMem (by simp [haw.symm, hbw.symm]),
              Finset.card_insert_of_notMem (by simp [hab]),
              Finset.card_singleton]
          omega
        have hv : v ∈ ({u, w, a, b} : Finset V) := by rw [h4s]; exact Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl (by simp)))
        · exact Or.inr (Or.inr (Or.inr (by simp)))
      have hNw : T.neighborSet w = {a, b} := by
        have hsub : T.neighborSet w ⊆ {a, b} := by
          intro x hx
          rcases hcov x with rfl | rfl | hx' | hx'
          · exact absurd hx.symm hnuw
          · exact absurd hx (T.loopless.irrefl _)
          · simp at hx'; exact Or.inl hx'
          · simp at hx'; exact Or.inr hx'
        exact Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hab]; omega) (Set.toFinite _)
      have hwa : T.Adj w a := (SimpleGraph.mem_neighborSet T w a).mp (by rw [hNw]; exact Or.inl rfl)
      have hwb : T.Adj w b := (SimpleGraph.mem_neighborSet T w b).mp (by rw [hNw]; exact Or.inr rfl)
      refine ⟨{
        X := [a], Y := [b]
        hXne := by simp, hYne := by simp
        hnd := by simp [huw, hau.symm, hbu.symm, haw.symm, hbw.symm, hab]
        hcov := hcov
        huX := hua, huY := hub, hwX := hwa, hwY := hwb
        hXchain := fun i hi => by simp at hi
        hYchain := fun j hj => by simp at hj
        hNu := by simpa using hNu
        hNw := by simpa using hNw
        hXnoChord := fun i j hi hj hadj => by
          simp at hi hj; subst hi; subst hj; exact absurd hadj (T.loopless.irrefl _)
        hYnoChord := fun i j hi hj hadj => by
          simp at hi hj; subst hi; subst hj; exact absurd hadj (T.loopless.irrefl _)
        hXcut := fun i hi => by simp at hi
        hYcut := fun j hj => by simp at hj
      }⟩
    · let T' := T.induce {x : V | x ≠ u}
      have hdeg_T' : ∀ x : {x : V | x ≠ u},
          (T'.neighborSet x).ncard + (if T.Adj x.1 u then 1 else 0) = (T.neighborSet x.1).ncard :=
        fun x => theory_card_ncard_induce T u x
      have hw2' : (T'.neighborSet ⟨w, huw.symm⟩).ncard = 2 := by
        have := hdeg_T' ⟨w, huw.symm⟩
        simp only [show ¬ T.Adj w u from fun h => hnuw h.symm, if_false, add_zero] at this
        omega
      have hge3_other : ∀ x : {x : V | x ≠ u}, x.1 ≠ a → x.1 ≠ b → x.1 ≠ w →
          3 ≤ (T'.neighborSet x).ncard := by
        intro x hxa hxb hxw
        have hnx : ¬ T.Adj x.1 u := by
          intro h; have : x.1 ∈ T.neighborSet u := h.symm; rw [hNu] at this
          rcases this with h1 | h1; exact hxa h1; exact hxb h1
        have h1 := hdeg_T' x
        simp only [hnx, if_false, add_zero] at h1
        have h2 := hge3 x.1 x.2 hxw
        omega
      have hnot_both : ¬ ((T'.neighborSet ⟨a, hau⟩).ncard = 2 ∧ (T'.neighborSet ⟨b, hbu⟩).ncard = 2) := by
        rintro ⟨ha2, hb2⟩
        obtain ⟨p, q, hpq, hNa⟩ := Set.ncard_eq_two.mp ha2
        obtain ⟨_, hT''⟩ := maxK4Free_deg2_simplicial hT' hpq hNa
        have hcard'' : 3 ≤ Fintype.card {x : {x : V | x ≠ u} | x ≠ ⟨a, hau⟩} := by
          have : Fintype.card {x : {x : V | x ≠ u} | x ≠ ⟨a, hau⟩} =
              (Finset.univ.erase (⟨a, hau⟩ : {x : V | x ≠ u})).card := by
            rw [Fintype.card_subtype]; congr 1; ext x; simp
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard']
          omega
        have hb_ge2 := maxK4Free_min_deg_two hcard'' hT'' ⟨⟨b, hbu⟩, fun h => hab (congrArg Subtype.val h).symm⟩
        have hb_drop := theory_card_ncard_induce T' ⟨a, hau⟩ ⟨⟨b, hbu⟩, fun h => hab (congrArg Subtype.val h).symm⟩
        have hab_T' : T'.Adj ⟨b, hbu⟩ ⟨a, hau⟩ := hadj_ab.symm
        simp only [hab_T', if_true] at hb_drop
        have hb_ge2' : 2 ≤ ((T'.induce {x : {x : V | x ≠ u} | x ≠ ⟨a, hau⟩}).neighborSet
            ⟨⟨b, hbu⟩, fun h => hab (congrArg Subtype.val h).symm⟩).ncard := hb_ge2
        omega
      have hor_ab : (T'.neighborSet ⟨a, hau⟩).ncard = 2 ∨ (T'.neighborSet ⟨b, hbu⟩).ncard = 2 := by
        obtain ⟨x, y, hxy, _, hx2, hy2⟩ := maxK4Free_two_nonadj_deg2 n (by omega) {x : V | x ≠ u} hcard' T' hT'
        by_cases hxw : x.1 = w
        · have hyw : y.1 ≠ w := fun h => hxy (Subtype.ext (hxw.trans h.symm))
          by_cases hya : y.1 = a
          · left; have : y = ⟨a, hau⟩ := Subtype.ext hya; rwa [← this]
          · by_cases hyb : y.1 = b
            · right; have : y = ⟨b, hbu⟩ := Subtype.ext hyb; rwa [← this]
            · have := hge3_other y hya hyb hyw; omega
        · by_cases hxa : x.1 = a
          · left; have : x = ⟨a, hau⟩ := Subtype.ext hxa; rwa [← this]
          · by_cases hxb : x.1 = b
            · right; have : x = ⟨b, hbu⟩ := Subtype.ext hxb; rwa [← this]
            · have := hge3_other x hxa hxb hxw; omega
      have extend_from : ∀ (u' b' : V) (hu'u : u' ≠ u) (hb'u : b' ≠ u) (hu'w : u' ≠ w)
          (hu'b' : u' ≠ b') (huu' : T.Adj u u') (hub' : T.Adj u b')
          (hu'b'_adj : T.Adj u' b') (hNu' : T.neighborSet u = {u', b'})
          (hu'2 : (T'.neighborSet ⟨u', hu'u⟩).ncard = 2)
          (hb'3 : 3 ≤ (T'.neighborSet ⟨b', hb'u⟩).ncard),
          Nonempty (TwoPathDecomp T u w) := by
        intro u' b' hu'u hb'u hu'w hu'b' huu' hub' hu'b'_adj hNu' hu'2 hb'3
        have hge3' : ∀ x : {x : V | x ≠ u}, x ≠ ⟨u', hu'u⟩ → x ≠ ⟨w, huw.symm⟩ →
            3 ≤ (T'.neighborSet x).ncard := by
          intro x hxu' hxw
          have hxu'_v : x.1 ≠ u' := fun h => hxu' (Subtype.ext h)
          have hxw_v : x.1 ≠ w := fun h => hxw (Subtype.ext h)
          by_cases hxb' : x.1 = b'
          · have : x = ⟨b', hb'u⟩ := Subtype.ext hxb'; rwa [this]
          · have hnx : ¬ T.Adj x.1 u := by
              intro h; have : x.1 ∈ T.neighborSet u := h.symm; rw [hNu'] at this
              rcases this with h1 | h1; exact hxu'_v h1; exact hxb' h1
            have h1 := hdeg_T' x; simp only [hnx, if_false, add_zero] at h1
            have h2 := hge3 x.1 x.2 hxw_v; omega
        obtain ⟨D0⟩ := ih (by omega) {x : V | x ≠ u} hcard' T' ⟨u', hu'u⟩ ⟨w, huw.symm⟩ hT'
          (fun h => hu'w (congrArg Subtype.val h)) hu'2 hw2' hge3'
        have hb'_mem : (⟨b', hb'u⟩ : {x : V | x ≠ u}) = D0.X.head D0.hXne ∨
            (⟨b', hb'u⟩ : {x : V | x ≠ u}) = D0.Y.head D0.hYne := by
          have : (⟨b', hb'u⟩ : {x : V | x ≠ u}) ∈ T'.neighborSet ⟨u', hu'u⟩ := hu'b'_adj
          rw [D0.hNu] at this; exact this
        have hex_D : ∃ D : TwoPathDecomp T' ⟨u', hu'u⟩ ⟨w, huw.symm⟩,
            D.Y.head D.hYne = ⟨b', hb'u⟩ := by
          rcases hb'_mem with hX | hY
          · refine ⟨{
              X := D0.Y, Y := D0.X, hXne := D0.hYne, hYne := D0.hXne
              hnd := by
                have h0 := D0.hnd
                simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at h0 ⊢
                refine ⟨⟨h0.1.1, h0.1.2.2, h0.1.2.1⟩, ⟨h0.2.1.2, h0.2.1.1⟩, ?_⟩
                rw [List.nodup_append] at h0 ⊢
                exact ⟨h0.2.2.2.1, h0.2.2.1, fun x hx y hy => Ne.symm (h0.2.2.2.2 y hy x hx)⟩
              hcov := fun v => by
                rcases D0.hcov v with h | h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inr h))
                · exact Or.inr (Or.inr (Or.inl h))
              huX := D0.huY, huY := D0.huX, hwX := D0.hwY, hwY := D0.hwX
              hXchain := D0.hYchain, hYchain := D0.hXchain
              hNu := by rw [D0.hNu, Set.pair_comm]
              hNw := by rw [D0.hNw, Set.pair_comm]
              hXnoChord := D0.hYnoChord, hYnoChord := D0.hXnoChord
              hXcut := fun i hi => by
                obtain ⟨j, hj, hcut⟩ := D0.hYcut i hi
                refine ⟨j, hj, fun p q hp hq hpq => hcut p q ?_ ?_ hpq⟩
                · rcases hp with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)
                · rcases hq with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)
              hYcut := fun j hj => by
                obtain ⟨i, hi, hcut⟩ := D0.hXcut j hj
                refine ⟨i, hi, fun p q hp hq hpq => hcut p q ?_ ?_ hpq⟩
                · rcases hp with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)
                · rcases hq with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)
            }, hX.symm⟩
          · exact ⟨D0, hY.symm⟩
        obtain ⟨D, hDY0⟩ := hex_D
        let X1 : List V := u' :: D.X.map Subtype.val
        let Y1 : List V := D.Y.map Subtype.val
        have hX1ne : X1 ≠ [] := List.cons_ne_nil _ _
        have hY1ne : Y1 ≠ [] := mt List.map_eq_nil_iff.mp D.hYne
        have hX1_head : X1.head hX1ne = u' := rfl
        have hY1_head : Y1.head hY1ne = b' := by simp only [Y1, List.head_map, hDY0]
        have hX1_last : X1.getLast hX1ne = (D.X.getLast D.hXne).1 := by
          have hne_map : D.X.map Subtype.val ≠ [] := mt List.map_eq_nil_iff.mp D.hXne
          simp only [X1, List.getLast_cons hne_map, List.getLast_map]
        have hY1_last : Y1.getLast hY1ne = (D.Y.getLast D.hYne).1 := by simp only [Y1, List.getLast_map]
        have hX1_len : X1.length = D.X.length + 1 := by simp [X1]
        have hY1_len : Y1.length = D.Y.length := by simp [Y1]
        have hX1_0 : ∀ h : 0 < X1.length, X1[0] = u' := fun _ => rfl
        have hX1_succ : ∀ (k : ℕ) (h : k + 1 < X1.length), X1[k + 1] = (D.X[k]'(by omega)).1 := fun k _ => by
          simp [X1]
        have hY1_get : ∀ (q : ℕ) (h : q < Y1.length), Y1[q] = (D.Y[q]'(by omega)).1 := fun q _ => by
          simp [Y1]
        have hDnd0 := D.hnd
        simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hDnd0
        have hndX : D.X.Nodup := (List.nodup_append.mp hDnd0.2.2).1
        have hndY : D.Y.Nodup := (List.nodup_append.mp hDnd0.2.2).2.1
        have hdisjXY := (List.nodup_append.mp hDnd0.2.2).2.2
        have hDnd_map : ((⟨u', hu'u⟩ : {x : V | x ≠ u}) :: ⟨w, huw.symm⟩ :: (D.X ++ D.Y)).map Subtype.val |>.Nodup :=
          D.hnd.map Subtype.val_injective
        simp only [List.map_cons, List.map_append] at hDnd_map
        have hnd1 : (u :: w :: (X1 ++ Y1)).Nodup := by
          rw [List.nodup_cons]
          refine ⟨?_, ?_⟩
          · simp only [List.mem_cons, List.mem_append, X1, Y1, not_or]
            refine ⟨huw, ⟨Ne.symm hu'u, ?_⟩, ?_⟩
            · intro h; obtain ⟨t, _, ht⟩ := List.mem_map.mp h; exact t.2 ht
            · intro h; obtain ⟨t, _, ht⟩ := List.mem_map.mp h; exact t.2 ht
          · simp only [X1, List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hDnd_map ⊢
            exact ⟨⟨Ne.symm hDnd_map.1.1, hDnd_map.2.1.1, hDnd_map.2.1.2⟩,
              ⟨hDnd_map.1.2.1, hDnd_map.1.2.2⟩, hDnd_map.2.2⟩
        have hcov1 : ∀ v : V, v = u ∨ v = w ∨ v ∈ X1 ∨ v ∈ Y1 := by
          intro v
          by_cases hvu : v = u
          · exact Or.inl hvu
          · rcases D.hcov ⟨v, hvu⟩ with h | h | h | h
            · exact Or.inr (Or.inr (Or.inl (by
                have hv' : v = u' := congrArg Subtype.val h
                simp [X1, hv'])))
            · exact Or.inr (Or.inl (congrArg Subtype.val h))
            · exact Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨v, hvu⟩, h, rfl⟩))))
            · exact Or.inr (Or.inr (Or.inr (List.mem_map.mpr ⟨⟨v, hvu⟩, h, rfl⟩)))
        -- Clean helper: any y in the right side of a cut is distinct from u, u', b'!
        have hright_props : ∀ (y : V),
            (y = w ∨ (∃ p, ∃ hp : p < X1.length, 0 < p ∧ y = X1[p]) ∨ (∃ q, ∃ hq : q < Y1.length, 0 < q ∧ y = Y1[q])) →
            y ≠ u ∧ y ≠ u' ∧ y ≠ b' := by
          intro y hy
          rcases hy with hyw | ⟨p, hp, hp0, rfl⟩ | ⟨q, hq, hq0, rfl⟩
          · refine ⟨hyw ▸ huw.symm, hyw ▸ hu'w.symm, fun h => ?_⟩
            have hwy : (⟨w, huw.symm⟩ : {x : V | x ≠ u}) = D.Y.head D.hYne := by rw [hDY0]; exact Subtype.ext (hyw.symm.trans h)
            exact hDnd0.2.1.2 (Eq.subst (motive := fun z => z ∈ D.Y) hwy.symm (List.head_mem D.hYne))
          · cases p with
            | zero => omega
            | succ k =>
              have hk : k < D.X.length := by omega
              rw [hX1_succ k hp]
              refine ⟨(D.X[k]).2, fun h => ?_, fun h => ?_⟩
              · have heq' : D.X[k] = (⟨u', hu'u⟩ : {x : V | x ≠ u}) := Subtype.ext h
                exact hDnd0.1.2.1 (Eq.subst (motive := fun z => z ∈ D.X) heq' (List.getElem_mem hk))
              · exact hdisjXY _ (List.getElem_mem hk) _ (List.head_mem D.hYne)
                  (by rw [hDY0]; exact Subtype.ext h)
          · have hq' : q < D.Y.length := by omega
            rw [hY1_get q hq]
            refine ⟨(D.Y[q]).2, fun h => ?_, fun h => ?_⟩
            · have heq' : D.Y[q] = (⟨u', hu'u⟩ : {x : V | x ≠ u}) := Subtype.ext h
              exact hDnd0.1.2.2 (Eq.subst (motive := fun z => z ∈ D.Y) heq' (List.getElem_mem hq'))
            · have hhd : D.Y.head D.hYne = D.Y[0]'(List.length_pos_iff.mpr D.hYne) := List.head_eq_getElem D.hYne
              have heq' : D.Y[q] = D.Y[0]'(List.length_pos_iff.mpr D.hYne) := by
                rw [← hhd, hDY0]; exact Subtype.ext h
              have := (List.Nodup.getElem_inj_iff hndY).mp heq'; omega
        refine ⟨{
          X := X1, Y := Y1, hXne := hX1ne, hYne := hY1ne, hnd := hnd1, hcov := hcov1
          huX := by rw [hX1_head]; exact huu'
          huY := by rw [hY1_head]; exact hub'
          hwX := by rw [hX1_last]; exact D.hwX
          hwY := by rw [hY1_last]; exact D.hwY
          hXchain := fun i hi => by
            cases i with
            | zero =>
              have h0 : 0 < D.X.length := by omega
              rw [hX1_0 (by omega), hX1_succ 0 hi]
              have hhd : D.X.head D.hXne = D.X[0] := List.head_eq_getElem D.hXne
              exact hhd ▸ D.huX
            | succ k =>
              have hk : k + 1 < D.X.length := by omega
              rw [hX1_succ k (by omega), hX1_succ (k + 1) hi]
              exact D.hXchain k hk
          hYchain := fun j hj => by
            have hj' : j + 1 < D.Y.length := by omega
            rw [hY1_get j (by omega), hY1_get (j + 1) hj]
            exact D.hYchain j hj'
          hNu := by rw [hX1_head, hY1_head]; exact hNu'
          hNw := by
            rw [hX1_last, hY1_last]
            ext z; constructor
            · intro hz
              have hzu : z ≠ u := fun h => hnuw (h ▸ hz.symm)
              have hz' : (⟨z, hzu⟩ : {x : V | x ≠ u}) ∈ T'.neighborSet ⟨w, huw.symm⟩ := hz
              rw [D.hNw] at hz'
              rcases hz' with h | h
              · exact Or.inl (congrArg Subtype.val h)
              · exact Or.inr (congrArg Subtype.val h)
            · rintro (rfl | rfl); exact D.hwX; exact D.hwY
          hXnoChord := fun i j hi hj hadj => by
            cases i with
            | zero =>
              cases j with
              | zero => exact absurd hadj (T.loopless.irrefl _)
              | succ k =>
                have hk : k < D.X.length := by omega
                rw [hX1_0 hi, hX1_succ k hj] at hadj
                have hmem : D.X[k] ∈ T'.neighborSet ⟨u', hu'u⟩ := hadj
                rw [D.hNu] at hmem
                rcases hmem with h1 | h1
                · have hhd : D.X.head D.hXne = D.X[0] := List.head_eq_getElem D.hXne
                  rw [hhd] at h1
                  have := (List.Nodup.getElem_inj_iff hndX).mp h1; omega
                · exact absurd h1 (hdisjXY _ (List.getElem_mem hk) _ (List.head_mem D.hYne))
            | succ k1 =>
              cases j with
              | zero =>
                have hk1 : k1 < D.X.length := by omega
                rw [hX1_succ k1 hi, hX1_0 hj] at hadj
                have hmem : D.X[k1] ∈ T'.neighborSet ⟨u', hu'u⟩ := hadj.symm
                rw [D.hNu] at hmem
                rcases hmem with h1 | h1
                · have hhd : D.X.head D.hXne = D.X[0] := List.head_eq_getElem D.hXne
                  rw [hhd] at h1
                  have := (List.Nodup.getElem_inj_iff hndX).mp h1; omega
                · exact absurd h1 (hdisjXY _ (List.getElem_mem hk1) _ (List.head_mem D.hYne))
              | succ k2 =>
                have hk1 : k1 < D.X.length := by omega
                have hk2 : k2 < D.X.length := by omega
                rw [hX1_succ k1 hi, hX1_succ k2 hj] at hadj
                have hres := D.hXnoChord k1 k2 hk1 hk2 hadj
                omega
          hYnoChord := fun i j hi hj hadj => by
            have hi' : i < D.Y.length := by omega
            have hj' : j < D.Y.length := by omega
            rw [hY1_get i hi, hY1_get j hj] at hadj
            exact D.hYnoChord i j hi' hj' hadj
          hXcut := fun i hi => by
            cases i with
            | zero =>
              refine ⟨0, by rw [hY1_len]; exact List.length_pos_iff.mpr D.hYne, fun x y hx hy hxy => ?_⟩
              obtain ⟨hyu, hyu', hyb'⟩ := hright_props y hy
              rcases hx with hxu_eq | ⟨p, hp, hp0, rfl⟩ | ⟨q, _, hq0, _⟩
              · have : y ∈ T.neighborSet u := hxu_eq ▸ hxy; rw [hNu'] at this
                rcases this with rfl | rfl; exact absurd rfl hyu'; exact absurd rfl hyb'
              · have hpz : p = 0 := by omega
                subst hpz
                rw [hX1_0 hp] at hxy ⊢
                have hmem : (⟨y, hyu⟩ : {x : V | x ≠ u}) ∈ T'.neighborSet ⟨u', hu'u⟩ := hxy
                rw [D.hNu] at hmem
                rcases hmem with h1 | h1
                · have hhd : D.X.head D.hXne = D.X[0]'(List.length_pos_iff.mpr D.hXne) := List.head_eq_getElem D.hXne
                  refine ⟨rfl, ?_⟩
                  rw [hX1_succ 0 hi, ← hhd]
                  exact congrArg Subtype.val h1
                · exact absurd (by rw [hDY0] at h1; exact congrArg Subtype.val h1) hyb'
              · omega
            | succ k =>
              have hk : k + 1 < D.X.length := by omega
              obtain ⟨j, hj, hcut⟩ := D.hXcut k hk
              refine ⟨j, by omega, fun x y hx hy hxy => ?_⟩
              have hy_r : y = w ∨ (∃ p, ∃ hp : p < X1.length, 0 < p ∧ y = X1[p]) ∨ (∃ q, ∃ hq : q < Y1.length, 0 < q ∧ y = Y1[q]) := by
                rcases hy with rfl | ⟨p, hp, hp0, rfl⟩ | ⟨q, hq, hq0, rfl⟩
                · exact Or.inl rfl
                · exact Or.inr (Or.inl ⟨p, hp, by omega, rfl⟩)
                · exact Or.inr (Or.inr ⟨q, hq, by omega, rfl⟩)
              obtain ⟨hyu, hyu', hyb'⟩ := hright_props y hy_r
              have hxu : x ≠ u := by
                intro h; have : y ∈ T.neighborSet u := h ▸ hxy; rw [hNu'] at this
                rcases this with rfl | rfl; exact hyu' rfl; exact hyb' rfl
              have hres := hcut ⟨x, hxu⟩ ⟨y, hyu⟩ (by
                rcases hx with rfl | ⟨p, hp, hp0, rfl⟩ | ⟨q, hq, hq0, rfl⟩
                · exact absurd rfl hxu
                · cases p with
                  | zero => exact Or.inl (Subtype.ext (hX1_0 hp))
                  | succ p' => exact Or.inr (Or.inl ⟨p', by omega, by omega, Subtype.ext (hX1_succ p' hp)⟩)
                · exact Or.inr (Or.inr ⟨q, by omega, hq0, Subtype.ext (hY1_get q hq)⟩)) (by
                rcases hy with rfl | ⟨p, hp, hp0, rfl⟩ | ⟨q, hq, hq0, rfl⟩
                · exact Or.inl rfl
                · cases p with
                  | zero => omega
                  | succ p' => exact Or.inr (Or.inl ⟨p', by omega, by omega, Subtype.ext (hX1_succ p' hp)⟩)
                · exact Or.inr (Or.inr ⟨q, by omega, hq0, Subtype.ext (hY1_get q hq)⟩)) hxy
              exact ⟨by rw [hX1_succ k (by omega)]; exact congrArg Subtype.val hres.1,
                by rw [hX1_succ (k + 1) hi]; exact congrArg Subtype.val hres.2⟩
          hYcut := fun j hj => by
            have hj' : j + 1 < D.Y.length := by omega
            obtain ⟨i, hi, hcut⟩ := D.hYcut j hj'
            refine ⟨i + 1, by omega, fun x y hx hy hxy => ?_⟩
            have hy_r : y = w ∨ (∃ p, ∃ hp : p < X1.length, 0 < p ∧ y = X1[p]) ∨ (∃ q, ∃ hq : q < Y1.length, 0 < q ∧ y = Y1[q]) := by
              rcases hy with rfl | ⟨p, hp, hp0, rfl⟩ | ⟨q, hq, hq0, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl ⟨p, hp, by omega, rfl⟩)
              · exact Or.inr (Or.inr ⟨q, hq, by omega, rfl⟩)
            obtain ⟨hyu, hyu', hyb'⟩ := hright_props y hy_r
            have hxu : x ≠ u := by
              intro h; have : y ∈ T.neighborSet u := h ▸ hxy; rw [hNu'] at this
              rcases this with rfl | rfl; exact hyu' rfl; exact hyb' rfl
            have hres := hcut ⟨x, hxu⟩ ⟨y, hyu⟩ (by
              rcases hx with rfl | ⟨p, hp, hp0, rfl⟩ | ⟨q, hq, hq0, rfl⟩
              · exact absurd rfl hxu
              · cases p with
                | zero => exact Or.inl (Subtype.ext (hX1_0 hp))
                | succ p' => exact Or.inr (Or.inl ⟨p', by omega, by omega, Subtype.ext (hX1_succ p' hp)⟩)
              · exact Or.inr (Or.inr ⟨q, by omega, hq0, Subtype.ext (hY1_get q hq)⟩)) (by
              rcases hy with rfl | ⟨p, hp, hp0, rfl⟩ | ⟨q, hq, hq0, rfl⟩
              · exact Or.inl rfl
              · cases p with
                | zero => omega
                | succ p' => exact Or.inr (Or.inl ⟨p', by omega, by omega, Subtype.ext (hX1_succ p' hp)⟩)
              · exact Or.inr (Or.inr ⟨q, by omega, hq0, Subtype.ext (hY1_get q hq)⟩)) hxy
            exact ⟨by rw [hY1_get j (by omega)]; exact congrArg Subtype.val hres.1,
              by rw [hY1_get (j + 1) hj]; exact congrArg Subtype.val hres.2⟩
        }⟩
      rcases hor_ab with ha2 | hb2
      · have hb_ge2 : 2 ≤ (T'.neighborSet ⟨b, hbu⟩).ncard := maxK4Free_min_deg_two (by omega) hT' ⟨b, hbu⟩
        have hb3 : 3 ≤ (T'.neighborSet ⟨b, hbu⟩).ncard := by
          by_contra hlt; exact hnot_both ⟨ha2, by omega⟩
        exact extend_from a b hau hbu haw hab hua hub hadj_ab hNu ha2 hb3
      · have ha_ge2 : 2 ≤ (T'.neighborSet ⟨a, hau⟩).ncard := maxK4Free_min_deg_two (by omega) hT' ⟨a, hau⟩
        have ha3 : 3 ≤ (T'.neighborSet ⟨a, hau⟩).ncard := by
          by_contra hlt; exact hnot_both ⟨by omega, hb2⟩
        exact extend_from b a hbu hau hbw hab.symm hub hua hadj_ab.symm (by rw [hNu, Set.pair_comm]) hb2 ha3


/-- Helper: connectivity of a slice `{L[p] | a ≤ p ∧ p ≤ b}` along a chain `L`. -/
private lemma list_slice_connected {V : Type} {G : SimpleGraph V} (L : List V)
    (hchain : ∀ (i : ℕ) (h : i + 1 < L.length), G.Adj L[i] L[i + 1])
    (a b : ℕ) (hab : a ≤ b) (hb : b < L.length) :
    (G.induce {x : V | ∃ p, ∃ hp : p < L.length, a ≤ p ∧ p ≤ b ∧ x = L[p]}).Connected := by
  let S : Set V := {x : V | ∃ p, ∃ hp : p < L.length, a ≤ p ∧ p ≤ b ∧ x = L[p]}
  have hstart : L[a]'(by omega) ∈ S := ⟨a, by omega, le_rfl, hab, rfl⟩
  have : Nonempty S := ⟨⟨L[a]'(by omega), hstart⟩⟩
  have hreach : ∀ (k : ℕ) (hka : a ≤ k) (hkb : k ≤ b),
      (G.induce S).Reachable ⟨L[a]'(by omega), hstart⟩ ⟨L[k]'(by omega), ⟨k, by omega, hka, hkb, rfl⟩⟩ := by
    intro k
    induction k with
    | zero =>
      intro hka hkb
      have ha0 : a = 0 := by omega
      subst ha0; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hka hkb
      by_cases hkeq : k + 1 = a
      · subst hkeq; exact SimpleGraph.Reachable.refl _
      · have hprev := ih (by omega) (by omega)
        have hstep : (G.induce S).Adj ⟨L[k]'(by omega), ⟨k, by omega, by omega, by omega, rfl⟩⟩
            ⟨L[k + 1]'(by omega), ⟨k + 1, by omega, hka, hkb, rfl⟩⟩ := hchain k (by omega)
        exact hprev.trans (SimpleGraph.Adj.reachable hstep)
  refine ⟨fun x y => ?_⟩
  obtain ⟨px, hpx, hpx1, hpx2, hx_eq⟩ := x.2
  obtain ⟨py, hpy, hpy1, hpy2, hy_eq⟩ := y.2
  have rx := hreach px hpx1 hpx2
  have ry := hreach py hpy1 hpy2
  have hx' : (⟨L[px], ⟨px, hpx, hpx1, hpx2, rfl⟩⟩ : S) = x := Subtype.ext hx_eq.symm
  have hy' : (⟨L[py], ⟨py, hpy, hpy1, hpy2, rfl⟩⟩ : S) = y := Subtype.ext hy_eq.symm
  exact (hx' ▸ rx).symm.trans (hy' ▸ ry)

/-- Top-level helper: build wheel conclusion from a length-1 side. -/
private lemma wheel_from_len1 {V : Type} [Fintype V]
    {M : SimpleGraph V} {u w hub : V} (R : List V)
    (huw_adj : M.Adj u w)
    (hdeg : ∀ v : V, 3 ≤ (M.neighborSet v).ncard)
    (hdegu : (M.neighborSet u).ncard = 3)
    (hdegw : (M.neighborSet w).ncard = 3)
    (hRlen : 2 ≤ R.length)
    (hndR : (hub :: u :: w :: R).Nodup)
    (hcovR : ∀ v : V, v = hub ∨ v = u ∨ v = w ∨ v ∈ R)
    (hMu_hub : M.Adj u hub) (hMw_hub : M.Adj w hub)
    (hMuR0 : M.Adj u (R[0]'(by omega))) (hMwRlast : M.Adj w (R[R.length - 1]'(by omega)))
    (hMRchain : ∀ (j : ℕ) (hj : j + 1 < R.length), M.Adj R[j] R[j + 1])
    (hMRnoChord : ∀ (i j : ℕ) (hi : i < R.length) (hj : j < R.length), M.Adj R[i] R[j] → i + 1 = j ∨ j + 1 = i)
    (hNu_only : M.neighborSet u = {w, hub, R[0]'(by omega)})
    (hNw_only : M.neighborSet w = {u, hub, R[R.length - 1]'(by omega)}) :
    ∃ h : V, 4 ≤ (M.neighborSet h).ncard ∧
      (∀ v : V, v ≠ h → M.Adj h v) ∧
      (M.induce {x : V | x ≠ h}).Connected ∧
      (∀ x : {x : V | x ≠ h}, ((M.induce {x : V | x ≠ h}).neighborSet x).ncard = 2) ∧
      (∀ r : V, r ≠ h → HasK4Minor ({
        Adj := fun a b : V => M.Adj a b ∧ ¬ ((a = h ∧ b = r) ∨ (a = r ∧ b = h))
        symm := ⟨fun _ _ ⟨hab, hnr⟩ => ⟨hab.symm, fun hp => hnr (hp.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩))⟩⟩
        loopless := ⟨fun _ ⟨ha, _⟩ => M.loopless.irrefl _ ha⟩ } : SimpleGraph V)) := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndR
  have hndR_list : R.Nodup := hndR.2.2.2
  have hR_adj_hub : ∀ (j : ℕ) (hj : j < R.length), M.Adj hub R[j] := by
    intro j hj
    by_contra hnh
    let prevV : V := if h0 : j = 0 then u else R[j - 1]'(by omega)
    let nextV : V := if hl : j + 1 = R.length then w else R[j + 1]'(by omega)
    have hsub : M.neighborSet R[j] ⊆ {prevV, nextV} := by
      intro z hz
      rcases hcovR z with hzh | hzu | hzw | hzR
      · exact absurd (hzh ▸ hz).symm hnh
      · have : R[j] ∈ M.neighborSet u := (hzu ▸ hz).symm
        rw [hNu_only] at this
        rcases this with h1 | h1 | h1
        · exact absurd (h1 ▸ List.getElem_mem hj) hndR.2.2.1
        · exact absurd (h1 ▸ List.getElem_mem hj) hndR.1.2.2
        · have hj0 : j = 0 := (List.Nodup.getElem_inj_iff hndR_list).mp h1
          left; rw [hzu]; simp [prevV, hj0]
      · have : R[j] ∈ M.neighborSet w := (hzw ▸ hz).symm
        rw [hNw_only] at this
        rcases this with h1 | h1 | h1
        · exact absurd (h1 ▸ List.getElem_mem hj) hndR.2.1.2
        · exact absurd (h1 ▸ List.getElem_mem hj) hndR.1.2.2
        · have hjl : j = R.length - 1 := (List.Nodup.getElem_inj_iff hndR_list).mp h1
          right; rw [hzw]; simp [nextV, show j + 1 = R.length by omega]
      · obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hzR
        rcases hMRnoChord j k hj hk (hk_eq ▸ hz) with h1 | h1
        · right; rw [← hk_eq]; simp [nextV, show ¬ (j + 1 = R.length) by omega]; congr 1; omega
        · left; rw [← hk_eq]; simp [prevV, show ¬ (j = 0) by omega]; congr 1; omega
    have hle2 : (M.neighborSet R[j]).ncard ≤ 2 :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by simp))
    have := hdeg R[j]; omega
  have hall_hub : ∀ v : V, v ≠ hub → M.Adj hub v := by
    intro v hvh
    rcases hcovR v with rfl | rfl | rfl | hvR
    · exact absurd rfl hvh
    · exact hMu_hub.symm
    · exact hMw_hub.symm
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvR
      exact hR_adj_hub j hj
  let C : List V := u :: (R ++ [w])
  have hCL : C.length = R.length + 2 := by simp [C]
  have hClen : 4 ≤ C.length := by omega
  have hCnd : C.Nodup := by
    simp only [C, List.nodup_cons, List.mem_append, List.mem_singleton, not_or]
    refine ⟨⟨hndR.2.1.2, hndR.2.1.1⟩, ?_⟩
    rw [List.nodup_append]
    exact ⟨hndR_list, List.nodup_singleton _, fun x hx y hy heq => by
      rw [List.mem_singleton.mp hy] at heq; exact hndR.2.2.1 (heq ▸ hx)⟩
  have hC_no_hub : hub ∉ C := by
    simp only [C, List.mem_cons, List.mem_append, not_or]
    exact ⟨hndR.1.1, hndR.1.2.2, hndR.1.2.1, List.not_mem_nil⟩
  have hC_cov : ∀ v : V, v ≠ hub ↔ v ∈ C := by
    intro v; constructor
    · intro hvh
      rcases hcovR v with rfl | rfl | rfl | hvR
      · exact absurd rfl hvh
      · simp [C]
      · simp [C]
      · simp [C, hvR]
    · intro hvC hvh; exact hC_no_hub (hvh ▸ hvC)
  have hC_adj : ∀ (i : ℕ) (hi : i < C.length), M.Adj C[i] (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi
    cases i with
    | zero =>
      have h1 : (0 + 1) % C.length = 1 := Nat.mod_eq_of_lt (by omega)
      have hleft : C[0]'(by omega) = u := rfl
      have hright : C[(0 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = R[0]'(by omega) := by
        trans C[1]'(by omega)
        · congr 1
        · simp only [C, List.getElem_cons_succ, List.getElem_append_left (show 0 < R.length by omega)]
      rw [hleft, hright]; exact hMuR0
    | succ k =>
      by_cases hk : k + 1 < R.length
      · have hmod : (k + 1 + 1) % C.length = k + 2 := Nat.mod_eq_of_lt (by omega)
        have hleft : C[k + 1] = R[k]'(by omega) := by
          simp only [C, List.getElem_cons_succ, List.getElem_append_left (show k < R.length by omega)]
        have hright : C[(k + 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = R[k + 1] := by
          trans C[k + 2]'(by omega)
          · congr 1
          · simp only [C, List.getElem_cons_succ, List.getElem_append_left hk]
        rw [hleft, hright]; exact hMRchain k hk
      · by_cases hkl : k + 1 = R.length
        · have hmod : (k + 1 + 1) % C.length = R.length + 1 := by
            rw [hkl]; exact Nat.mod_eq_of_lt (by omega)
          have hleft : C[k + 1] = R[R.length - 1]'(by omega) := by
            simp only [C, List.getElem_cons_succ, List.getElem_append_left (show k < R.length by omega)]
            congr 1; omega
          have hright : C[(k + 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = w := by
            trans C[R.length + 1]'(by omega)
            · congr 1
            · simp only [C, List.getElem_cons_succ, List.getElem_append_right (le_refl R.length),
                Nat.sub_self, List.getElem_singleton]
          rw [hleft, hright]; exact hMwRlast.symm
        · have hkw : k = R.length := by omega
          have hmod : (k + 1 + 1) % C.length = 0 := by rw [hkw, hCL]; exact Nat.mod_self _
          have hleft : C[k + 1] = w := by
            trans C[R.length + 1]'(by omega)
            · congr 1; omega
            · simp only [C, List.getElem_cons_succ, List.getElem_append_right (le_refl R.length),
                Nat.sub_self, List.getElem_singleton]
          have hright : C[(k + 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = u := by
            trans C[0]'(by omega)
            · congr 1
            · rfl
          rw [hleft, hright]; exact huw_adj.symm
  have hhub_deg : 4 ≤ (M.neighborSet hub).ncard := by
    have hset : M.neighborSet hub = {x : V | x ≠ hub} := by
      ext x; exact ⟨fun h => (M.ne_of_adj h).symm, hall_hub x⟩
    rw [hset]
    have hC_sub : (C.toFinset : Set V) ⊆ {x : V | x ≠ hub} := fun x hx =>
      (hC_cov x).mpr (List.mem_toFinset.mp hx)
    calc 4 ≤ C.length := hClen
      _ = C.toFinset.card := (List.toFinset_card_of_nodup hCnd).symm
      _ = (C.toFinset : Set V).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ ({x : V | x ≠ hub} : Set V).ncard := Set.ncard_le_ncard hC_sub (Set.toFinite _)
  have hMh_conn : (M.induce {x : V | x ≠ hub}).Connected := by
    have hne_c : Nonempty {x : V | x ≠ hub} := ⟨⟨u, Ne.symm hndR.1.1⟩⟩
    have hreach_C : ∀ (k : ℕ) (hk : k < C.length),
        (M.induce {x : V | x ≠ hub}).Reachable
          ⟨C[0]'(by omega), (hC_cov _).mpr (List.getElem_mem _)⟩
          ⟨C[k], (hC_cov _).mpr (List.getElem_mem hk)⟩ := by
      intro k
      induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hstep_adj := hC_adj k (by omega)
        have hmod : (k + 1) % C.length = k + 1 := Nat.mod_eq_of_lt hk
        have hstep : (M.induce {x : V | x ≠ hub}).Adj
            ⟨C[k]'(by omega), (hC_cov _).mpr (List.getElem_mem _)⟩
            ⟨C[k + 1], (hC_cov _).mpr (List.getElem_mem hk)⟩ := by
          simpa [hmod] using hstep_adj
        exact hprev.trans (SimpleGraph.Adj.reachable hstep)
    refine ⟨fun x y => ?_⟩
    obtain ⟨ix, hix, hx_eq⟩ := List.mem_iff_getElem.mp ((hC_cov x.1).mp x.2)
    obtain ⟨iy, hiy, hy_eq⟩ := List.mem_iff_getElem.mp ((hC_cov y.1).mp y.2)
    have rx := hreach_C ix hix
    have ry := hreach_C iy hiy
    have hx' : (⟨C[ix], (hC_cov _).mpr (List.getElem_mem hix)⟩ : {x : V | x ≠ hub}) = x := Subtype.ext hx_eq
    have hy' : (⟨C[iy], (hC_cov _).mpr (List.getElem_mem hiy)⟩ : {x : V | x ≠ hub}) = y := Subtype.ext hy_eq
    exact (hx' ▸ rx).symm.trans (hy' ▸ ry)
  have hMh_deg2 : ∀ x : {x : V | x ≠ hub}, ((M.induce {x : V | x ≠ hub}).neighborSet x).ncard = 2 := by
    intro x
    have hge2 : 2 ≤ ((M.induce {x : V | x ≠ hub}).neighborSet x).ncard := by
      have hdrop := theory_card_ncard_induce M hub x
      have hadj : M.Adj x.1 hub := (hall_hub x.1 x.2).symm
      simp only [hadj, if_true] at hdrop
      have := hdeg x.1; omega
    have hle2 : ((M.induce {x : V | x ≠ hub}).neighborSet x).ncard ≤ 2 := by
      have h3_le : (M.neighborSet x.1).ncard ≤ 3 := by
        rcases hcovR x.1 with h | h | h | hxR
        · exact absurd h x.2
        · rw [h, hdegu]
        · rw [h, hdegw]
        · obtain ⟨j, hj, hx_eq⟩ := List.mem_iff_getElem.mp hxR
          rw [← hx_eq]
          let prevV : V := if h0 : j = 0 then u else R[j - 1]'(by omega)
          let nextV : V := if hl : j + 1 = R.length then w else R[j + 1]'(by omega)
          have hsub : M.neighborSet R[j] ⊆ {hub, prevV, nextV} := by
            intro z hz
            rcases hcovR z with hzh | hzu | hzw | hzR
            · exact Or.inl hzh
            · have : R[j] ∈ M.neighborSet u := (hzu ▸ hz).symm; rw [hNu_only] at this
              rcases this with h1 | h1 | h1
              · exact absurd (h1 ▸ List.getElem_mem hj) hndR.2.2.1
              · exact absurd (h1 ▸ List.getElem_mem hj) hndR.1.2.2
              · have hj0 : j = 0 := (List.Nodup.getElem_inj_iff hndR_list).mp h1
                exact Or.inr (Or.inl (by rw [hzu]; simp [prevV, hj0]))
            · have : R[j] ∈ M.neighborSet w := (hzw ▸ hz).symm; rw [hNw_only] at this
              rcases this with h1 | h1 | h1
              · exact absurd (h1 ▸ List.getElem_mem hj) hndR.2.1.2
              · exact absurd (h1 ▸ List.getElem_mem hj) hndR.1.2.2
              · have hjl : j = R.length - 1 := (List.Nodup.getElem_inj_iff hndR_list).mp h1
                exact Or.inr (Or.inr (by rw [hzw]; simp [nextV, show j + 1 = R.length by omega]))
            · obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hzR
              rcases hMRnoChord j k hj hk (hk_eq ▸ hz) with h1 | h1
              · exact Or.inr (Or.inr (by rw [← hk_eq]; simp [nextV, show ¬ (j + 1 = R.length) by omega]; congr 1; omega))
              · exact Or.inr (Or.inl (by rw [← hk_eq]; simp [prevV, show ¬ (j = 0) by omega]; congr 1; omega))
          exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
            ((Set.ncard_insert_le _ _).trans ((Nat.add_le_add_right (Set.ncard_insert_le _ _) 1).trans (by simp)))
      have hdrop := theory_card_ncard_induce M hub x
      have hadj : M.Adj x.1 hub := (hall_hub x.1 x.2).symm
      simp only [hadj, if_true] at hdrop
      omega
    omega
  refine ⟨hub, hhub_deg, hall_hub, hMh_conn, hMh_deg2, fun r hrh => ?_⟩
  obtain ⟨ir, hir, hr_eq⟩ := List.mem_iff_getElem.mp ((hC_cov r).mp hrh)
  let L := C.length
  have hL4 : 4 ≤ L := hClen
  have hirL : ir < L := hir
  let c : Fin L → V := fun k => C[(ir + k.1) % L]'(Nat.mod_lt _ (by omega))
  have hc_inj : Function.Injective c := by
    intro k1 k2 heq
    have hmod : (ir + k1.1) % L = (ir + k2.1) % L := (List.Nodup.getElem_inj_iff hCnd).mp heq
    have h1 : k1.1 < L := k1.2
    have h2 : k2.1 < L := k2.2
    have hrem : ∀ t < L, (ir + t) % L = if ir + t < L then ir + t else ir + t - L := by
      intro t ht
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have hsplit : ir + t = (ir + t - L) + L := by omega
        calc (ir + t) % L = ((ir + t - L) + L) % L := congrArg (· % L) hsplit
          _ = (ir + t - L) % L := Nat.add_mod_right _ _
          _ = ir + t - L := Nat.mod_eq_of_lt (by omega)
    rw [hrem k1.1 h1, hrem k2.1 h2] at hmod
    ext
    split_ifs at hmod <;> omega
  have hc0 : c ⟨0, by omega⟩ = r := by
    have hmod0 : (ir + 0) % L = ir := by rw [Nat.add_zero]; exact Nat.mod_eq_of_lt hirL
    change C[(ir + 0) % L]'(Nat.mod_lt _ (by omega)) = r
    simpa only [hmod0] using hr_eq
  let Mdel : SimpleGraph V := {
    Adj := fun a b : V => M.Adj a b ∧ ¬ ((a = hub ∧ b = r) ∨ (a = r ∧ b = hub))
    symm := ⟨fun _ _ ⟨hab, hnr⟩ => ⟨hab.symm, fun hp => hnr (hp.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩))⟩⟩
    loopless := ⟨fun _ ⟨ha, _⟩ => M.loopless.irrefl _ ha⟩ }
  have hc_no_hub : ∀ k : Fin L, c k ≠ hub := fun k => (hC_cov _).mpr (List.getElem_mem _)
  have hc_adj : ∀ k : Fin L, Mdel.Adj (c k) (c ⟨(k.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
    intro k
    have hmod1 : (ir + (k.1 + 1) % L) % L = ((ir + k.1) % L + 1) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((ir + k.1) % L), Nat.mod_mod, ← Nat.add_mod, add_assoc]
    have hadj_M : M.Adj (c k) (c ⟨(k.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
      simpa only [c, hmod1] using hC_adj ((ir + k.1) % L) (Nat.mod_lt _ (by omega))
    exact ⟨hadj_M, by rintro (⟨h1, _⟩ | ⟨_, h2⟩); exact hc_no_hub _ h1; exact hc_no_hub _ h2⟩
  have hc_hub_adj : ∀ k : Fin L, k.1 ≠ 0 → Mdel.Adj hub (c k) := by
    intro k hk0
    have hne_r : c k ≠ r := by
      intro h; have := hc_inj (h.trans hc0.symm); exact hk0 (congrArg Fin.val this)
    exact ⟨hall_hub (c k) (hc_no_hub k), by
      rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · exact hne_r h2
      · exact hrh h1.symm⟩
  let B : Fin 4 → Set V := fun i =>
    match i with
    | 0 => {hub}
    | 1 => {c ⟨1, by omega⟩}
    | 2 => {c ⟨2, by omega⟩}
    | 3 => {x : V | ∃ k : Fin L, (k.1 = 0 ∨ 3 ≤ k.1) ∧ c k = x}
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact ⟨hub, rfl⟩
    · exact ⟨c ⟨1, by omega⟩, rfl⟩
    · exact ⟨c ⟨2, by omega⟩, rfl⟩
    · exact ⟨c ⟨0, by omega⟩, ⟨0, by omega⟩, Or.inl rfl, rfl⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hx1 hx2
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact hc_no_hub _ (hx2.symm.trans hx1)
    · exact hc_no_hub _ (hx2.symm.trans hx1)
    · obtain ⟨k, _, hk⟩ := hx2; exact hc_no_hub k (hk.trans hx1)
    · exact hc_no_hub _ (hx1.symm.trans hx2)
    · exact hij rfl
    · have hval : (1 : ℕ) = 2 := congrArg Fin.val (hc_inj (hx1.symm.trans hx2)); omega
    · obtain ⟨k, hk03, hk⟩ := hx2; have hval : k.1 = 1 := congrArg Fin.val (hc_inj (hk.trans hx1)); omega
    · exact hc_no_hub _ (hx1.symm.trans hx2)
    · have hval : (2 : ℕ) = 1 := congrArg Fin.val (hc_inj (hx1.symm.trans hx2)); omega
    · exact hij rfl
    · obtain ⟨k, hk03, hk⟩ := hx2; have hval : k.1 = 2 := congrArg Fin.val (hc_inj (hk.trans hx1)); omega
    · obtain ⟨k, _, hk⟩ := hx1; exact hc_no_hub k (hk.trans hx2)
    · obtain ⟨k, hk03, hk⟩ := hx1; have hval : k.1 = 1 := congrArg Fin.val (hc_inj (hk.trans hx2)); omega
    · obtain ⟨k, hk03, hk⟩ := hx1; have hval : k.1 = 2 := congrArg Fin.val (hc_inj (hk.trans hx2)); omega
    · exact hij rfl
  · intro i; fin_cases i
    · have : Nonempty (B 0) := ⟨⟨hub, rfl⟩⟩
      exact ⟨fun x y => by have : x = y := Subtype.ext (x.2.trans y.2.symm); rw [this]⟩
    · have : Nonempty (B 1) := ⟨⟨c ⟨1, by omega⟩, rfl⟩⟩
      exact ⟨fun x y => by have : x = y := Subtype.ext (x.2.trans y.2.symm); rw [this]⟩
    · have : Nonempty (B 2) := ⟨⟨c ⟨2, by omega⟩, rfl⟩⟩
      exact ⟨fun x y => by have : x = y := Subtype.ext (x.2.trans y.2.symm); rw [this]⟩
    · have h3_in : c ⟨3, by omega⟩ ∈ B 3 := ⟨⟨3, by omega⟩, Or.inr le_rfl, rfl⟩
      have : Nonempty (B 3) := ⟨⟨c ⟨3, by omega⟩, h3_in⟩⟩
      have hreach3 : ∀ (t : ℕ) (ht1 : 3 ≤ t) (ht2 : t < L),
          (Mdel.induce (B 3)).Reachable ⟨c ⟨3, by omega⟩, h3_in⟩
            ⟨c ⟨t, ht2⟩, ⟨⟨t, ht2⟩, Or.inr ht1, rfl⟩⟩ := by
        intro t; induction t with
        | zero => intro h; omega
        | succ t ih =>
          intro ht1 ht2
          by_cases ht3 : t + 1 = 3
          · have : (⟨c ⟨t + 1, ht2⟩, ⟨⟨t + 1, ht2⟩, Or.inr ht1, rfl⟩⟩ : B 3) = ⟨c ⟨3, by omega⟩, h3_in⟩ := by
              ext; simp [ht3]
            rw [this]
          · have hprev := ih (by omega) (by omega)
            have hmod : (t + 1) % L = t + 1 := Nat.mod_eq_of_lt ht2
            have hstep : (Mdel.induce (B 3)).Adj
                ⟨c ⟨t, by omega⟩, ⟨⟨t, by omega⟩, Or.inr (by dsimp only; omega), rfl⟩⟩
                ⟨c ⟨t + 1, ht2⟩, ⟨⟨t + 1, ht2⟩, Or.inr ht1, rfl⟩⟩ := by
              simpa [hmod] using hc_adj ⟨t, by omega⟩
            exact hprev.trans (SimpleGraph.Adj.reachable hstep)
      have hreach0 : (Mdel.induce (B 3)).Reachable ⟨c ⟨3, by omega⟩, h3_in⟩
          ⟨c ⟨0, by omega⟩, ⟨⟨0, by omega⟩, Or.inl rfl, rfl⟩⟩ := by
        have hlast := hreach3 (L - 1) (by omega) (by omega)
        have hmod : (L - 1 + 1) % L = 0 := by
          have : L - 1 + 1 = L := by omega
          rw [this]; exact Nat.mod_self L
        have hstep : (Mdel.induce (B 3)).Adj
            ⟨c ⟨L - 1, by omega⟩, ⟨⟨L - 1, by omega⟩, Or.inr (by dsimp only; omega), rfl⟩⟩
            ⟨c ⟨0, by omega⟩, ⟨⟨0, by omega⟩, Or.inl rfl, rfl⟩⟩ := by
          simpa [hmod] using hc_adj ⟨L - 1, by omega⟩
        exact hlast.trans (SimpleGraph.Adj.reachable hstep)
      refine ⟨fun x y => ?_⟩
      have hrx : (Mdel.induce (B 3)).Reachable ⟨c ⟨3, by omega⟩, h3_in⟩ x := by
        obtain ⟨kx, hkx, hx_eq⟩ := x.2
        rcases hkx with hk0 | hk3
        · have hkx0 : kx = ⟨0, by omega⟩ := Fin.ext hk0
          have hcx : c ⟨0, by omega⟩ = x.1 := by rw [← hkx0]; exact hx_eq
          have hx' : (⟨c ⟨0, by omega⟩, ⟨⟨0, by omega⟩, Or.inl rfl, rfl⟩⟩ : B 3) = x := Subtype.ext hcx
          exact hx' ▸ hreach0
        · have hx' : (⟨c ⟨kx.1, kx.2⟩, ⟨⟨kx.1, kx.2⟩, Or.inr hk3, rfl⟩⟩ : B 3) = x := Subtype.ext hx_eq
          exact hx' ▸ hreach3 kx.1 hk3 kx.2
      have hry : (Mdel.induce (B 3)).Reachable ⟨c ⟨3, by omega⟩, h3_in⟩ y := by
        obtain ⟨ky, hky, hy_eq⟩ := y.2
        rcases hky with hk0 | hk3
        · have hky0 : ky = ⟨0, by omega⟩ := Fin.ext hk0
          have hcy : c ⟨0, by omega⟩ = y.1 := by rw [← hky0]; exact hy_eq
          have hy' : (⟨c ⟨0, by omega⟩, ⟨⟨0, by omega⟩, Or.inl rfl, rfl⟩⟩ : B 3) = y := Subtype.ext hcy
          exact hy' ▸ hreach0
        · have hy' : (⟨c ⟨ky.1, ky.2⟩, ⟨⟨ky.1, ky.2⟩, Or.inr hk3, rfl⟩⟩ : B 3) = y := Subtype.ext hy_eq
          exact hy' ▸ hreach3 ky.1 hk3 ky.2
      exact hrx.symm.trans hry
  · intro i j hij
    have h01 : Mdel.Adj (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) := by
      simpa [Nat.mod_eq_of_lt (show 0 + 1 < L by omega)] using hc_adj ⟨0, by omega⟩
    have h12 : Mdel.Adj (c ⟨1, by omega⟩) (c ⟨2, by omega⟩) := by
      simpa [Nat.mod_eq_of_lt (show 1 + 1 < L by omega)] using hc_adj ⟨1, by omega⟩
    have h23 : Mdel.Adj (c ⟨2, by omega⟩) (c ⟨3, by omega⟩) := by
      simpa [Nat.mod_eq_of_lt (show 2 + 1 < L by omega)] using hc_adj ⟨2, by omega⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨hub, rfl, c ⟨1, by omega⟩, rfl, hc_hub_adj ⟨1, by omega⟩ (by dsimp only; omega)⟩
    · exact ⟨hub, rfl, c ⟨2, by omega⟩, rfl, hc_hub_adj ⟨2, by omega⟩ (by dsimp only; omega)⟩
    · exact ⟨hub, rfl, c ⟨3, by omega⟩, ⟨⟨3, by omega⟩, Or.inr le_rfl, rfl⟩, hc_hub_adj ⟨3, by omega⟩ (by dsimp only; omega)⟩
    · exact ⟨c ⟨1, by omega⟩, rfl, hub, rfl, (hc_hub_adj ⟨1, by omega⟩ (by dsimp only; omega)).symm⟩
    · exact absurd rfl hij
    · exact ⟨c ⟨1, by omega⟩, rfl, c ⟨2, by omega⟩, rfl, h12⟩
    · exact ⟨c ⟨1, by omega⟩, rfl, c ⟨0, by omega⟩, ⟨⟨0, by omega⟩, Or.inl rfl, rfl⟩, h01.symm⟩
    · exact ⟨c ⟨2, by omega⟩, rfl, hub, rfl, (hc_hub_adj ⟨2, by omega⟩ (by dsimp only; omega)).symm⟩
    · exact ⟨c ⟨2, by omega⟩, rfl, c ⟨1, by omega⟩, rfl, h12.symm⟩
    · exact absurd rfl hij
    · exact ⟨c ⟨2, by omega⟩, rfl, c ⟨3, by omega⟩, ⟨⟨3, by omega⟩, Or.inr le_rfl, rfl⟩, h23⟩
    · exact ⟨c ⟨3, by omega⟩, ⟨⟨3, by omega⟩, Or.inr le_rfl, rfl⟩, hub, rfl, (hc_hub_adj ⟨3, by omega⟩ (by dsimp only; omega)).symm⟩
    · exact ⟨c ⟨0, by omega⟩, ⟨⟨0, by omega⟩, Or.inl rfl, rfl⟩, c ⟨1, by omega⟩, rfl, h01⟩
    · exact ⟨c ⟨3, by omega⟩, ⟨⟨3, by omega⟩, Or.inr le_rfl, rfl⟩, c ⟨2, by omega⟩, rfl, h23.symm⟩
    · exact absurd rfl hij

/-- Top-level helper: no vertex in side `A` has 2 distinct neighbors in opposite side `B`
when `|A| >= 2, |B| >= 2`, `M.Adj u w`, and `∀ v, ¬ HasK4Minor (M - v)`. -/
private lemma no_two_chords {V : Type}
    {M : SimpleGraph V} {u w : V}
    (huw_adj : M.Adj u w)
    (hmin : ∀ v : V, ¬ HasK4Minor (M.induce {x : V | x ≠ v}))
    (A B : List V) (hA2 : 2 ≤ A.length) (hB2 : 2 ≤ B.length)
    (hndA : A.Nodup) (hndB : B.Nodup) (hdisjAB : ∀ x ∈ A, ∀ y ∈ B, x ≠ y)
    (huA : u ∉ A) (hwA : w ∉ A) (huB : u ∉ B) (hwB : w ∉ B)
    (hMuA0 : M.Adj u (A[0]'(by omega))) (hMwAl : M.Adj w (A[A.length - 1]'(by omega)))
    (hMuB0 : M.Adj u (B[0]'(by omega))) (hMwBl : M.Adj w (B[B.length - 1]'(by omega)))
    (hAch : ∀ (i : ℕ) (h : i + 1 < A.length), M.Adj A[i] A[i + 1])
    (hBch : ∀ (j : ℕ) (h : j + 1 < B.length), M.Adj B[j] B[j + 1])
    (p j k : ℕ) (hp : p < A.length) (hj : j < B.length) (hk : k < B.length) (hjk : j < k)
    (hadj1 : M.Adj A[p] B[j]) (hadj2 : M.Adj A[p] B[k]) : False := by
  by_cases hp0 : 0 < p
  · let z := A[0]'(by omega)
    have hne_z_u : u ≠ z := fun h => huA (h ▸ List.getElem_mem _)
    have hne_z_w : w ≠ z := fun h => hwA (h ▸ List.getElem_mem _)
    have hne_z_B : ∀ (q : ℕ) (hq : q < B.length), B[q] ≠ z := fun q hq h =>
      hdisjAB z (List.getElem_mem _) B[q] (List.getElem_mem hq) h.symm
    have hne_z_A : ∀ (r : ℕ) (hr : r < A.length), p ≤ r → A[r] ≠ z := fun r hr hpr h => by
      have := (List.Nodup.getElem_inj_iff hndA).mp h; omega
    let bags : Fin 4 → Set {x : V | x ≠ z} := fun i =>
      match i with
      | 0 => {x | x.1 = u ∨ x.1 = w}
      | 1 => {x | ∃ q, ∃ hq : q < B.length, q ≤ j ∧ x.1 = B[q]}
      | 2 => {x | ∃ r, ∃ hr : r < A.length, p ≤ r ∧ x.1 = A[r]}
      | 3 => {x | ∃ q, ∃ hq : q < B.length, j + 1 ≤ q ∧ x.1 = B[q]}
    apply hmin z
    refine ⟨bags, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact ⟨⟨u, hne_z_u⟩, Or.inl rfl⟩
      · exact ⟨⟨B[0]'(by omega), hne_z_B 0 (by omega)⟩, 0, by omega, Nat.zero_le _, rfl⟩
      · exact ⟨⟨A[p], hne_z_A p hp le_rfl⟩, p, hp, le_rfl, rfl⟩
      · exact ⟨⟨B[j + 1]'(by omega), hne_z_B (j + 1) (by omega)⟩, j + 1, by omega, le_rfl, rfl⟩
    · intro i1 i2 hne; rw [Set.disjoint_left]; intro x hx1 hx2
      fin_cases i1 <;> fin_cases i2
      · exact hne rfl
      · obtain ⟨q, hq, _, hxB⟩ := hx2; rcases hx1 with h | h
        · exact huB ((h.symm.trans hxB) ▸ List.getElem_mem hq)
        · exact hwB ((h.symm.trans hxB) ▸ List.getElem_mem hq)
      · obtain ⟨r, hr, _, hxA⟩ := hx2; rcases hx1 with h | h
        · exact huA ((h.symm.trans hxA) ▸ List.getElem_mem hr)
        · exact hwA ((h.symm.trans hxA) ▸ List.getElem_mem hr)
      · obtain ⟨q, hq, _, hxB⟩ := hx2; rcases hx1 with h | h
        · exact huB ((h.symm.trans hxB) ▸ List.getElem_mem hq)
        · exact hwB ((h.symm.trans hxB) ▸ List.getElem_mem hq)
      · obtain ⟨q, hq, _, hxB⟩ := hx1; rcases hx2 with h | h
        · exact huB ((h.symm.trans hxB) ▸ List.getElem_mem hq)
        · exact hwB ((h.symm.trans hxB) ▸ List.getElem_mem hq)
      · exact hne rfl
      · obtain ⟨q, hq, _, hxB⟩ := hx1; obtain ⟨r, hr, _, hxA⟩ := hx2
        exact hdisjAB _ (List.getElem_mem hr) _ (List.getElem_mem hq) (hxA.symm.trans hxB)
      · obtain ⟨q1, hq1, h1, hx1'⟩ := hx1; obtain ⟨q2, hq2, h2, hx2'⟩ := hx2
        have := (List.Nodup.getElem_inj_iff hndB).mp (hx1'.symm.trans hx2'); omega
      · obtain ⟨r, hr, _, hxA⟩ := hx1; rcases hx2 with h | h
        · exact huA ((h.symm.trans hxA) ▸ List.getElem_mem hr)
        · exact hwA ((h.symm.trans hxA) ▸ List.getElem_mem hr)
      · obtain ⟨r, hr, _, hxA⟩ := hx1; obtain ⟨q, hq, _, hxB⟩ := hx2
        exact hdisjAB _ (List.getElem_mem hr) _ (List.getElem_mem hq) (hxA.symm.trans hxB)
      · exact hne rfl
      · obtain ⟨r, hr, _, hxA⟩ := hx1; obtain ⟨q, hq, _, hxB⟩ := hx2
        exact hdisjAB _ (List.getElem_mem hr) _ (List.getElem_mem hq) (hxA.symm.trans hxB)
      · obtain ⟨q, hq, _, hxB⟩ := hx1; rcases hx2 with h | h
        · exact huB ((h.symm.trans hxB) ▸ List.getElem_mem hq)
        · exact hwB ((h.symm.trans hxB) ▸ List.getElem_mem hq)
      · obtain ⟨q1, hq1, h1, hx1'⟩ := hx1; obtain ⟨q2, hq2, h2, hx2'⟩ := hx2
        have := (List.Nodup.getElem_inj_iff hndB).mp (hx1'.symm.trans hx2'); omega
      · obtain ⟨q, hq, _, hxB⟩ := hx1; obtain ⟨r, hr, _, hxA⟩ := hx2
        exact hdisjAB _ (List.getElem_mem hr) _ (List.getElem_mem hq) (hxA.symm.trans hxB)
      · exact hne rfl
    · intro i; fin_cases i
      · have : Nonempty (bags 0) := ⟨⟨⟨u, hne_z_u⟩, Or.inl rfl⟩⟩
        refine ⟨fun x y => ?_⟩
        have hadj_uw : ((M.induce {x : V | x ≠ z}).induce (bags 0)).Adj
            ⟨⟨u, hne_z_u⟩, Or.inl rfl⟩ ⟨⟨w, hne_z_w⟩, Or.inr rfl⟩ := huw_adj
        rcases x.2 with hxu | hxw <;> rcases y.2 with hyu | hyw
        · have : x = y := by ext; exact hxu.trans hyu.symm
          rw [this]
        · have hx' : (⟨⟨u, hne_z_u⟩, Or.inl rfl⟩ : bags 0) = x := by ext; exact hxu.symm
          have hy' : (⟨⟨w, hne_z_w⟩, Or.inr rfl⟩ : bags 0) = y := by ext; exact hyw.symm
          exact hx' ▸ hy' ▸ SimpleGraph.Adj.reachable hadj_uw
        · have hx' : (⟨⟨w, hne_z_w⟩, Or.inr rfl⟩ : bags 0) = x := by ext; exact hxw.symm
          have hy' : (⟨⟨u, hne_z_u⟩, Or.inl rfl⟩ : bags 0) = y := by ext; exact hyu.symm
          exact hx' ▸ hy' ▸ SimpleGraph.Adj.reachable hadj_uw.symm
        · have : x = y := by ext; exact hxw.trans hyw.symm
          rw [this]
      · have hconn_B1 := list_slice_connected B hBch 0 j (Nat.zero_le _) hj
        let e : (M.induce {x : V | ∃ q, ∃ hq : q < B.length, 0 ≤ q ∧ q ≤ j ∧ x = B[q]}) ≃g
            ((M.induce {x : V | x ≠ z}).induce (bags 1)) :=
          { toFun := fun x => ⟨⟨x.1, by obtain ⟨q, hq, _, _, hx⟩ := x.2; exact hx ▸ hne_z_B q hq⟩,
              by obtain ⟨q, hq, _, hqj, hx⟩ := x.2; exact ⟨q, hq, hqj, hx⟩⟩
            invFun := fun x => ⟨x.1.1, by obtain ⟨q, hq, hqj, hx⟩ := x.2; exact ⟨q, hq, Nat.zero_le _, hqj, hx⟩⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
        exact e.connected_iff.mp hconn_B1
      · have hconn_A2 := list_slice_connected A hAch p (A.length - 1) (by omega) (by omega)
        let e : (M.induce {x : V | ∃ r, ∃ hr : r < A.length, p ≤ r ∧ r ≤ A.length - 1 ∧ x = A[r]}) ≃g
            ((M.induce {x : V | x ≠ z}).induce (bags 2)) :=
          { toFun := fun x => ⟨⟨x.1, by obtain ⟨r, hr, hpr, _, hx⟩ := x.2; exact hx ▸ hne_z_A r hr hpr⟩,
              by obtain ⟨r, hr, hpr, _, hx⟩ := x.2; exact ⟨r, hr, hpr, hx⟩⟩
            invFun := fun x => ⟨x.1.1, by obtain ⟨r, hr, hpr, hx⟩ := x.2; exact ⟨r, hr, hpr, by omega, hx⟩⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
        exact e.connected_iff.mp hconn_A2
      · have hconn_B3 := list_slice_connected B hBch (j + 1) (B.length - 1) (by omega) (by omega)
        let e : (M.induce {x : V | ∃ q, ∃ hq : q < B.length, j + 1 ≤ q ∧ q ≤ B.length - 1 ∧ x = B[q]}) ≃g
            ((M.induce {x : V | x ≠ z}).induce (bags 3)) :=
          { toFun := fun x => ⟨⟨x.1, by obtain ⟨q, hq, _, _, hx⟩ := x.2; exact hx ▸ hne_z_B q hq⟩,
              by obtain ⟨q, hq, hqj, _, hx⟩ := x.2; exact ⟨q, hq, hqj, hx⟩⟩
            invFun := fun x => ⟨x.1.1, by obtain ⟨q, hq, hqj, hx⟩ := x.2; exact ⟨q, hq, hqj, by omega, hx⟩⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
        exact e.connected_iff.mp hconn_B3
    · intro i1 i2 hne
      fin_cases i1 <;> fin_cases i2
      · exact absurd rfl hne
      · exact ⟨⟨u, hne_z_u⟩, Or.inl rfl, ⟨B[0]'(by omega), hne_z_B 0 (by omega)⟩, ⟨0, by omega, Nat.zero_le _, rfl⟩, hMuB0⟩
      · exact ⟨⟨w, hne_z_w⟩, Or.inr rfl, ⟨A[A.length - 1]'(by omega), hne_z_A _ (by omega) (by omega)⟩, ⟨A.length - 1, by omega, by omega, rfl⟩, hMwAl⟩
      · exact ⟨⟨w, hne_z_w⟩, Or.inr rfl, ⟨B[B.length - 1]'(by omega), hne_z_B _ (by omega)⟩, ⟨B.length - 1, by omega, by omega, rfl⟩, hMwBl⟩
      · exact ⟨⟨B[0]'(by omega), hne_z_B 0 (by omega)⟩, ⟨0, by omega, Nat.zero_le _, rfl⟩, ⟨u, hne_z_u⟩, Or.inl rfl, hMuB0.symm⟩
      · exact absurd rfl hne
      · exact ⟨⟨B[j], hne_z_B j hj⟩, ⟨j, hj, le_rfl, rfl⟩, ⟨A[p], hne_z_A p hp le_rfl⟩, ⟨p, hp, le_rfl, rfl⟩, hadj1.symm⟩
      · exact ⟨⟨B[j], hne_z_B j hj⟩, ⟨j, hj, le_rfl, rfl⟩, ⟨B[j + 1]'(by omega), hne_z_B (j + 1) (by omega)⟩, ⟨j + 1, by omega, le_rfl, rfl⟩, hBch j (by omega)⟩
      · exact ⟨⟨A[A.length - 1]'(by omega), hne_z_A _ (by omega) (by omega)⟩, ⟨A.length - 1, by omega, by omega, rfl⟩, ⟨w, hne_z_w⟩, Or.inr rfl, hMwAl.symm⟩
      · exact ⟨⟨A[p], hne_z_A p hp le_rfl⟩, ⟨p, hp, le_rfl, rfl⟩, ⟨B[j], hne_z_B j hj⟩, ⟨j, hj, le_rfl, rfl⟩, hadj1⟩
      · exact absurd rfl hne
      · exact ⟨⟨A[p], hne_z_A p hp le_rfl⟩, ⟨p, hp, le_rfl, rfl⟩, ⟨B[k], hne_z_B k hk⟩, ⟨k, hk, by omega, rfl⟩, hadj2⟩
      · exact ⟨⟨B[B.length - 1]'(by omega), hne_z_B _ (by omega)⟩, ⟨B.length - 1, by omega, by omega, rfl⟩, ⟨w, hne_z_w⟩, Or.inr rfl, hMwBl.symm⟩
      · exact ⟨⟨B[j + 1]'(by omega), hne_z_B (j + 1) (by omega)⟩, ⟨j + 1, by omega, le_rfl, rfl⟩, ⟨B[j], hne_z_B j hj⟩, ⟨j, hj, le_rfl, rfl⟩, (hBch j (by omega)).symm⟩
      · exact ⟨⟨B[k], hne_z_B k hk⟩, ⟨k, hk, by omega, rfl⟩, ⟨A[p], hne_z_A p hp le_rfl⟩, ⟨p, hp, le_rfl, rfl⟩, hadj2.symm⟩
      · exact absurd rfl hne
  · let z := A[A.length - 1]'(by omega)
    have hne_z_u : u ≠ z := fun h => huA (h ▸ List.getElem_mem _)
    have hne_z_w : w ≠ z := fun h => hwA (h ▸ List.getElem_mem _)
    have hne_z_B : ∀ (q : ℕ) (hq : q < B.length), B[q] ≠ z := fun q hq h =>
      hdisjAB z (List.getElem_mem _) B[q] (List.getElem_mem hq) h.symm
    have hne_z_A0 : A[0]'(by omega) ≠ z := fun h => by
      have := (List.Nodup.getElem_inj_iff hndA).mp h; omega
    have hpz : p = 0 := by omega
    subst hpz
    let bags : Fin 4 → Set {x : V | x ≠ z} := fun i =>
      match i with
      | 0 => {x | x.1 = u ∨ x.1 = w}
      | 1 => {x | ∃ q, ∃ hq : q < B.length, q ≤ k - 1 ∧ x.1 = B[q]}
      | 2 => {⟨A[0]'(by omega), hne_z_A0⟩}
      | 3 => {x | ∃ q, ∃ hq : q < B.length, k ≤ q ∧ x.1 = B[q]}
    apply hmin z
    refine ⟨bags, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact ⟨⟨u, hne_z_u⟩, Or.inl rfl⟩
      · exact ⟨⟨B[0]'(by omega), hne_z_B 0 (by omega)⟩, 0, by omega, Nat.zero_le _, rfl⟩
      · exact ⟨⟨A[0]'(by omega), hne_z_A0⟩, rfl⟩
      · exact ⟨⟨B[k], hne_z_B k hk⟩, k, hk, le_rfl, rfl⟩
    · intro i1 i2 hne; rw [Set.disjoint_left]; intro x hx1 hx2
      fin_cases i1 <;> fin_cases i2
      · exact hne rfl
      · obtain ⟨q, hq, _, hxB⟩ := hx2; rcases hx1 with h | h
        · exact huB ((h.symm.trans hxB) ▸ List.getElem_mem hq)
        · exact hwB ((h.symm.trans hxB) ▸ List.getElem_mem hq)
      · have hxA : x.1 = A[0]'(by omega) := congrArg Subtype.val hx2
        rcases hx1 with h | h
        · exact huA ((h.symm.trans hxA) ▸ List.getElem_mem _)
        · exact hwA ((h.symm.trans hxA) ▸ List.getElem_mem _)
      · obtain ⟨q, hq, _, hxB⟩ := hx2; rcases hx1 with h | h
        · exact huB ((h.symm.trans hxB) ▸ List.getElem_mem hq)
        · exact hwB ((h.symm.trans hxB) ▸ List.getElem_mem hq)
      · obtain ⟨q, hq, _, hxB⟩ := hx1; rcases hx2 with h | h
        · exact huB ((h.symm.trans hxB) ▸ List.getElem_mem hq)
        · exact hwB ((h.symm.trans hxB) ▸ List.getElem_mem hq)
      · exact hne rfl
      · obtain ⟨q, hq, _, hxB⟩ := hx1; have hxA : x.1 = A[0]'(by omega) := congrArg Subtype.val hx2
        exact hdisjAB _ (List.getElem_mem _) _ (List.getElem_mem hq) (hxA.symm.trans hxB)
      · obtain ⟨q1, hq1, h1, hx1'⟩ := hx1; obtain ⟨q2, hq2, h2, hx2'⟩ := hx2
        have := (List.Nodup.getElem_inj_iff hndB).mp (hx1'.symm.trans hx2'); omega
      · have hxA : x.1 = A[0]'(by omega) := congrArg Subtype.val hx1
        rcases hx2 with h | h
        · exact huA ((h.symm.trans hxA) ▸ List.getElem_mem _)
        · exact hwA ((h.symm.trans hxA) ▸ List.getElem_mem _)
      · have hxA : x.1 = A[0]'(by omega) := congrArg Subtype.val hx1; obtain ⟨q, hq, _, hxB⟩ := hx2
        exact hdisjAB _ (List.getElem_mem _) _ (List.getElem_mem hq) (hxA.symm.trans hxB)
      · exact hne rfl
      · have hxA : x.1 = A[0]'(by omega) := congrArg Subtype.val hx1; obtain ⟨q, hq, _, hxB⟩ := hx2
        exact hdisjAB _ (List.getElem_mem _) _ (List.getElem_mem hq) (hxA.symm.trans hxB)
      · obtain ⟨q, hq, _, hxB⟩ := hx1; rcases hx2 with h | h
        · exact huB ((h.symm.trans hxB) ▸ List.getElem_mem hq)
        · exact hwB ((h.symm.trans hxB) ▸ List.getElem_mem hq)
      · obtain ⟨q1, hq1, h1, hx1'⟩ := hx1; obtain ⟨q2, hq2, h2, hx2'⟩ := hx2
        have := (List.Nodup.getElem_inj_iff hndB).mp (hx1'.symm.trans hx2'); omega
      · obtain ⟨q, hq, _, hxB⟩ := hx1; have hxA : x.1 = A[0]'(by omega) := congrArg Subtype.val hx2
        exact hdisjAB _ (List.getElem_mem _) _ (List.getElem_mem hq) (hxA.symm.trans hxB)
      · exact hne rfl
    · intro i; fin_cases i
      · have : Nonempty (bags 0) := ⟨⟨⟨u, hne_z_u⟩, Or.inl rfl⟩⟩
        refine ⟨fun x y => ?_⟩
        have hadj_uw : ((M.induce {x : V | x ≠ z}).induce (bags 0)).Adj
            ⟨⟨u, hne_z_u⟩, Or.inl rfl⟩ ⟨⟨w, hne_z_w⟩, Or.inr rfl⟩ := huw_adj
        rcases x.2 with hxu | hxw <;> rcases y.2 with hyu | hyw
        · have : x = y := by ext; exact hxu.trans hyu.symm
          rw [this]
        · have hx' : (⟨⟨u, hne_z_u⟩, Or.inl rfl⟩ : bags 0) = x := by ext; exact hxu.symm
          have hy' : (⟨⟨w, hne_z_w⟩, Or.inr rfl⟩ : bags 0) = y := by ext; exact hyw.symm
          exact hx' ▸ hy' ▸ SimpleGraph.Adj.reachable hadj_uw
        · have hx' : (⟨⟨w, hne_z_w⟩, Or.inr rfl⟩ : bags 0) = x := by ext; exact hxw.symm
          have hy' : (⟨⟨u, hne_z_u⟩, Or.inl rfl⟩ : bags 0) = y := by ext; exact hyu.symm
          exact hx' ▸ hy' ▸ SimpleGraph.Adj.reachable hadj_uw.symm
        · have : x = y := by ext; exact hxw.trans hyw.symm
          rw [this]
      · have hconn_B1 := list_slice_connected B hBch 0 (k - 1) (Nat.zero_le _) (by omega)
        let e : (M.induce {x : V | ∃ q, ∃ hq : q < B.length, 0 ≤ q ∧ q ≤ k - 1 ∧ x = B[q]}) ≃g
            ((M.induce {x : V | x ≠ z}).induce (bags 1)) :=
          { toFun := fun x => ⟨⟨x.1, by obtain ⟨q, hq, _, _, hx⟩ := x.2; exact hx ▸ hne_z_B q hq⟩,
              by obtain ⟨q, hq, _, hqk, hx⟩ := x.2; exact ⟨q, hq, hqk, hx⟩⟩
            invFun := fun x => ⟨x.1.1, by obtain ⟨q, hq, hqk, hx⟩ := x.2; exact ⟨q, hq, Nat.zero_le _, hqk, hx⟩⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
        exact e.connected_iff.mp hconn_B1
      · have : Nonempty (bags 2) := ⟨⟨⟨A[0]'(by omega), hne_z_A0⟩, rfl⟩⟩
        exact ⟨fun x y => by have : x = y := Subtype.ext (x.2.trans y.2.symm); rw [this]⟩
      · have hconn_B3 := list_slice_connected B hBch k (B.length - 1) (by omega) (by omega)
        let e : (M.induce {x : V | ∃ q, ∃ hq : q < B.length, k ≤ q ∧ q ≤ B.length - 1 ∧ x = B[q]}) ≃g
            ((M.induce {x : V | x ≠ z}).induce (bags 3)) :=
          { toFun := fun x => ⟨⟨x.1, by obtain ⟨q, hq, _, _, hx⟩ := x.2; exact hx ▸ hne_z_B q hq⟩,
              by obtain ⟨q, hq, hqk, _, hx⟩ := x.2; exact ⟨q, hq, hqk, hx⟩⟩
            invFun := fun x => ⟨x.1.1, by obtain ⟨q, hq, hqk, hx⟩ := x.2; exact ⟨q, hq, hqk, by omega, hx⟩⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
        exact e.connected_iff.mp hconn_B3
    · intro i1 i2 hne
      have hstep_B : M.Adj (B[k - 1]'(by omega)) B[k] := by
        have hk1 : (k - 1) + 1 = k := by omega
        simpa only [hk1] using hBch (k - 1) (by omega)
      fin_cases i1 <;> fin_cases i2
      · exact absurd rfl hne
      · exact ⟨⟨u, hne_z_u⟩, Or.inl rfl, ⟨B[0]'(by omega), hne_z_B 0 (by omega)⟩, ⟨0, by omega, Nat.zero_le _, rfl⟩, hMuB0⟩
      · exact ⟨⟨u, hne_z_u⟩, Or.inl rfl, ⟨A[0]'(by omega), hne_z_A0⟩, rfl, hMuA0⟩
      · exact ⟨⟨w, hne_z_w⟩, Or.inr rfl, ⟨B[B.length - 1]'(by omega), hne_z_B _ (by omega)⟩, ⟨B.length - 1, by omega, by omega, rfl⟩, hMwBl⟩
      · exact ⟨⟨B[0]'(by omega), hne_z_B 0 (by omega)⟩, ⟨0, by omega, Nat.zero_le _, rfl⟩, ⟨u, hne_z_u⟩, Or.inl rfl, hMuB0.symm⟩
      · exact absurd rfl hne
      · exact ⟨⟨B[j], hne_z_B j hj⟩, ⟨j, hj, by omega, rfl⟩, ⟨A[0]'(by omega), hne_z_A0⟩, rfl, hadj1.symm⟩
      · exact ⟨⟨B[k - 1]'(by omega), hne_z_B (k - 1) (by omega)⟩, ⟨k - 1, by omega, le_rfl, rfl⟩, ⟨B[k], hne_z_B k hk⟩, ⟨k, hk, le_rfl, rfl⟩, hstep_B⟩
      · exact ⟨⟨A[0]'(by omega), hne_z_A0⟩, rfl, ⟨u, hne_z_u⟩, Or.inl rfl, hMuA0.symm⟩
      · exact ⟨⟨A[0]'(by omega), hne_z_A0⟩, rfl, ⟨B[j], hne_z_B j hj⟩, ⟨j, hj, by omega, rfl⟩, hadj1⟩
      · exact absurd rfl hne
      · exact ⟨⟨A[0]'(by omega), hne_z_A0⟩, rfl, ⟨B[k], hne_z_B k hk⟩, ⟨k, hk, le_rfl, rfl⟩, hadj2⟩
      · exact ⟨⟨B[B.length - 1]'(by omega), hne_z_B _ (by omega)⟩, ⟨B.length - 1, by omega, by omega, rfl⟩, ⟨w, hne_z_w⟩, Or.inr rfl, hMwBl.symm⟩
      · exact ⟨⟨B[k], hne_z_B k hk⟩, ⟨k, hk, le_rfl, rfl⟩, ⟨B[k - 1]'(by omega), hne_z_B (k - 1) (by omega)⟩, ⟨k - 1, by omega, le_rfl, rfl⟩, hstep_B.symm⟩
      · exact ⟨⟨B[k], hne_z_B k hk⟩, ⟨k, hk, le_rfl, rfl⟩, ⟨A[0]'(by omega), hne_z_A0⟩, rfl, hadj2.symm⟩
      · exact absurd rfl hne

/-- **Classification of M from TwoPathDecomp:** -/
private lemma classify_M_wheel_or_cubic {V : Type} [Fintype V]
    {M T : SimpleGraph V} {u w : V}
    (huw_adj : M.Adj u w)
    (hdeg : ∀ v : V, 3 ≤ (M.neighborSet v).ncard)
    (h3 : ∀ a b : V, (M.induce {x : V | x ≠ a ∧ x ≠ b}).Connected)
    (hmin : ∀ v : V, ¬ HasK4Minor (M.induce {x : V | x ≠ v}))
    (hle : ∀ x y : V, M.Adj x y → (x = u ∧ y = w) ∨ (x = w ∧ y = u) ∨ T.Adj x y)
    (D : TwoPathDecomp T u w) :
    (∀ v : V, (M.neighborSet v).ncard = 3) ∨
    (∃ h : V, 4 ≤ (M.neighborSet h).ncard ∧
      (∀ v : V, v ≠ h → M.Adj h v) ∧
      (M.induce {x : V | x ≠ h}).Connected ∧
      (∀ x : {x : V | x ≠ h}, ((M.induce {x : V | x ≠ h}).neighborSet x).ncard = 2) ∧
      (∀ r : V, r ≠ h → HasK4Minor ({
        Adj := fun a b : V => M.Adj a b ∧ ¬ ((a = h ∧ b = r) ∨ (a = r ∧ b = h))
        symm := ⟨fun _ _ ⟨hab, hnr⟩ => ⟨hab.symm, fun hp => hnr (hp.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩))⟩⟩
        loopless := ⟨fun _ ⟨ha, _⟩ => M.loopless.irrefl _ ha⟩ } : SimpleGraph V))) := by
  have huw : u ≠ w := M.ne_of_adj huw_adj
  have hnd0 := D.hnd
  simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnd0
  have hndX : D.X.Nodup := (List.nodup_append.mp hnd0.2.2).1
  have hndY : D.Y.Nodup := (List.nodup_append.mp hnd0.2.2).2.1
  have hdisjXY := (List.nodup_append.mp hnd0.2.2).2.2
  have hXpos : 0 < D.X.length := List.length_pos_iff.mpr D.hXne
  have hYpos : 0 < D.Y.length := List.length_pos_iff.mpr D.hYne
  have hNu_M : M.neighborSet u = {w, D.X.head D.hXne, D.Y.head D.hYne} := by
    have hsub : M.neighborSet u ⊆ {w, D.X.head D.hXne, D.Y.head D.hYne} := by
      intro x hx
      rcases hle u x hx with ⟨_, rfl⟩ | ⟨h1, _⟩ | hT
      · exact Or.inl rfl
      · exact absurd h1 huw
      · have : x ∈ T.neighborSet u := hT; rw [D.hNu] at this
        rcases this with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
    have hcard_le : ({w, D.X.head D.hXne, D.Y.head D.hYne} : Set V).ncard ≤ 3 :=
      (Set.ncard_insert_le _ _).trans ((Nat.add_le_add_right (Set.ncard_insert_le _ _) 1).trans (by simp))
    exact Set.eq_of_subset_of_ncard_le hsub (by have := hdeg u; omega) (Set.toFinite _)
  have hNw_M : M.neighborSet w = {u, D.X.getLast D.hXne, D.Y.getLast D.hYne} := by
    have hsub : M.neighborSet w ⊆ {u, D.X.getLast D.hXne, D.Y.getLast D.hYne} := by
      intro x hx
      rcases hle w x hx with ⟨h1, _⟩ | ⟨_, rfl⟩ | hT
      · exact absurd h1.symm huw
      · exact Or.inl rfl
      · have : x ∈ T.neighborSet w := hT; rw [D.hNw] at this
        rcases this with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
    have hcard_le : ({u, D.X.getLast D.hXne, D.Y.getLast D.hYne} : Set V).ncard ≤ 3 :=
      (Set.ncard_insert_le _ _).trans ((Nat.add_le_add_right (Set.ncard_insert_le _ _) 1).trans (by simp))
    exact Set.eq_of_subset_of_ncard_le hsub (by have := hdeg w; omega) (Set.toFinite _)
  have hMuX0 : M.Adj u (D.X.head D.hXne) := (SimpleGraph.mem_neighborSet M u _).mp (by rw [hNu_M]; exact Or.inr (Or.inl rfl))
  have hMuY0 : M.Adj u (D.Y.head D.hYne) := (SimpleGraph.mem_neighborSet M u _).mp (by rw [hNu_M]; exact Or.inr (Or.inr rfl))
  have hMwXlast : M.Adj w (D.X.getLast D.hXne) := (SimpleGraph.mem_neighborSet M w _).mp (by rw [hNw_M]; exact Or.inr (Or.inl rfl))
  have hMwYlast : M.Adj w (D.Y.getLast D.hYne) := (SimpleGraph.mem_neighborSet M w _).mp (by rw [hNw_M]; exact Or.inr (Or.inr rfl))
  have hdegu : (M.neighborSet u).ncard = 3 := by
    have h1 := hdeg u
    have h2 : (M.neighborSet u).ncard ≤ 3 := by
      rw [hNu_M]; exact (Set.ncard_insert_le _ _).trans ((Nat.add_le_add_right (Set.ncard_insert_le _ _) 1).trans (by simp))
    omega
  have hdegw : (M.neighborSet w).ncard = 3 := by
    have h1 := hdeg w
    have h2 : (M.neighborSet w).ncard ≤ 3 := by
      rw [hNw_M]; exact (Set.ncard_insert_le _ _).trans ((Nat.add_le_add_right (Set.ncard_insert_le _ _) 1).trans (by simp))
    omega
  have hMXchain : ∀ (i : ℕ) (hi : i + 1 < D.X.length), M.Adj D.X[i] D.X[i + 1] := by
    intro i hi
    by_contra hnot
    obtain ⟨j, hj, hcut⟩ := D.hXcut i hi
    have hu_ne_w : u ≠ w := huw
    have hu_ne_Yj : u ≠ D.Y[j] := fun h => hnd0.1.2.2 (Eq.subst (motive := fun z => z ∈ D.Y) h.symm (List.getElem_mem hj))
    have hX1_ne_w : D.X[i + 1] ≠ w := fun h => hnd0.2.1.1 (Eq.subst (motive := fun z => z ∈ D.X) h (List.getElem_mem hi))
    have hX1_ne_Yj : D.X[i + 1] ≠ D.Y[j] := hdisjXY _ (List.getElem_mem hi) _ (List.getElem_mem hj)
    let Lset : Set {x : V | x ≠ w ∧ x ≠ D.Y[j]} :=
      {z | z.1 = u ∨ (∃ p, ∃ hp : p < D.X.length, p ≤ i ∧ z.1 = D.X[p]) ∨
        (∃ q, ∃ hq : q < D.Y.length, q < j ∧ z.1 = D.Y[q])}
    have huL : (⟨u, hu_ne_w, hu_ne_Yj⟩ : {x : V | x ≠ w ∧ x ≠ D.Y[j]}) ∈ Lset := Or.inl rfl
    have hX1_notL : (⟨D.X[i + 1], hX1_ne_w, hX1_ne_Yj⟩ : {x : V | x ≠ w ∧ x ≠ D.Y[j]}) ∉ Lset := by
      rintro (h | ⟨p, hp, hpi, h⟩ | ⟨q, hq, _, h⟩)
      · exact hnd0.1.2.1 (Eq.subst (motive := fun z => z ∈ D.X) h (List.getElem_mem hi))
      · have := (List.Nodup.getElem_inj_iff hndX).mp h; omega
      · exact hdisjXY _ (List.getElem_mem hi) _ (List.getElem_mem hq) h
    obtain ⟨p⟩ := (h3 w D.Y[j]).preconnected ⟨u, hu_ne_w, hu_ne_Yj⟩ ⟨D.X[i + 1], hX1_ne_w, hX1_ne_Yj⟩
    obtain ⟨s, hsL, t, htL, hst⟩ := walk_crosses_set Lset p huL hX1_notL
    have htR : t.1 = w ∨ (∃ p, ∃ hp : p < D.X.length, i < p ∧ t.1 = D.X[p]) ∨
        (∃ q, ∃ hq : q < D.Y.length, j < q ∧ t.1 = D.Y[q]) := by
      rcases D.hcov t.1 with h | h | h | h
      · exact absurd (Or.inl h) htL
      · exact Or.inl h
      · obtain ⟨p, hp, hp_eq⟩ := List.mem_iff_getElem.mp h
        by_cases hpi : p ≤ i
        · exact absurd (Or.inr (Or.inl ⟨p, hp, hpi, hp_eq.symm⟩)) htL
        · exact Or.inr (Or.inl ⟨p, hp, by omega, hp_eq.symm⟩)
      · obtain ⟨q, hq, hq_eq⟩ := List.mem_iff_getElem.mp h
        by_cases hqj : q < j
        · exact absurd (Or.inr (Or.inr ⟨q, hq, hqj, hq_eq.symm⟩)) htL
        · by_cases hqe : q = j
          · exact absurd (hq_eq.symm.trans (by subst hqe; rfl)) t.2.2
          · exact Or.inr (Or.inr ⟨q, hq, by omega, hq_eq.symm⟩)
    have hTst : T.Adj s.1 t.1 := by
      rcases hle s.1 t.1 hst with ⟨_, htw⟩ | ⟨hsw, _⟩ | hT
      · exact absurd htw t.2.1
      · exact absurd hsw s.2.1
      · exact hT
    have ⟨hs_eq, ht_eq⟩ := hcut s.1 t.1 hsL htR hTst
    exact hnot (hs_eq ▸ ht_eq ▸ hst)
  have hMYchain : ∀ (j : ℕ) (hj : j + 1 < D.Y.length), M.Adj D.Y[j] D.Y[j + 1] := by
    intro j hj
    by_contra hnot
    obtain ⟨i, hi, hcut⟩ := D.hYcut j hj
    have hu_ne_w : u ≠ w := huw
    have hu_ne_Xi : u ≠ D.X[i] := fun h => hnd0.1.2.1 (Eq.subst (motive := fun z => z ∈ D.X) h.symm (List.getElem_mem hi))
    have hY1_ne_w : D.Y[j + 1] ≠ w := fun h => hnd0.2.1.2 (Eq.subst (motive := fun z => z ∈ D.Y) h (List.getElem_mem hj))
    have hY1_ne_Xi : D.Y[j + 1] ≠ D.X[i] := fun h => hdisjXY _ (List.getElem_mem hi) _ (List.getElem_mem hj) h.symm
    let Lset : Set {x : V | x ≠ w ∧ x ≠ D.X[i]} :=
      {z | z.1 = u ∨ (∃ p, ∃ hp : p < D.X.length, p < i ∧ z.1 = D.X[p]) ∨
        (∃ q, ∃ hq : q < D.Y.length, q ≤ j ∧ z.1 = D.Y[q])}
    have huL : (⟨u, hu_ne_w, hu_ne_Xi⟩ : {x : V | x ≠ w ∧ x ≠ D.X[i]}) ∈ Lset := Or.inl rfl
    have hY1_notL : (⟨D.Y[j + 1], hY1_ne_w, hY1_ne_Xi⟩ : {x : V | x ≠ w ∧ x ≠ D.X[i]}) ∉ Lset := by
      rintro (h | ⟨p, hp, _, h⟩ | ⟨q, hq, hqj, h⟩)
      · exact hnd0.1.2.2 (Eq.subst (motive := fun z => z ∈ D.Y) h (List.getElem_mem hj))
      · exact hdisjXY _ (List.getElem_mem hp) _ (List.getElem_mem hj) h.symm
      · have := (List.Nodup.getElem_inj_iff hndY).mp h; omega
    obtain ⟨p⟩ := (h3 w D.X[i]).preconnected ⟨u, hu_ne_w, hu_ne_Xi⟩ ⟨D.Y[j + 1], hY1_ne_w, hY1_ne_Xi⟩
    obtain ⟨s, hsL, t, htL, hst⟩ := walk_crosses_set Lset p huL hY1_notL
    have htR : t.1 = w ∨ (∃ p, ∃ hp : p < D.X.length, i < p ∧ t.1 = D.X[p]) ∨
        (∃ q, ∃ hq : q < D.Y.length, j < q ∧ t.1 = D.Y[q]) := by
      rcases D.hcov t.1 with h | h | h | h
      · exact absurd (Or.inl h) htL
      · exact Or.inl h
      · obtain ⟨p, hp, hp_eq⟩ := List.mem_iff_getElem.mp h
        by_cases hpi : p < i
        · exact absurd (Or.inr (Or.inl ⟨p, hp, hpi, hp_eq.symm⟩)) htL
        · by_cases hpe : p = i
          · exact absurd (hp_eq.symm.trans (by subst hpe; rfl)) t.2.2
          · exact Or.inr (Or.inl ⟨p, hp, by omega, hp_eq.symm⟩)
      · obtain ⟨q, hq, hq_eq⟩ := List.mem_iff_getElem.mp h
        by_cases hqj : q ≤ j
        · exact absurd (Or.inr (Or.inr ⟨q, hq, hqj, hq_eq.symm⟩)) htL
        · exact Or.inr (Or.inr ⟨q, hq, by omega, hq_eq.symm⟩)
    have hTst : T.Adj s.1 t.1 := by
      rcases hle s.1 t.1 hst with ⟨_, htw⟩ | ⟨hsw, _⟩ | hT
      · exact absurd htw t.2.1
      · exact absurd hsw s.2.1
      · exact hT
    have ⟨hs_eq, ht_eq⟩ := hcut s.1 t.1 hsL htR hTst
    exact hnot (hs_eq ▸ ht_eq ▸ hst)
  by_cases hX1 : D.X.length = 1
  · by_cases hY1 : D.Y.length = 1
    · left; intro v
      have hcard4 : Fintype.card V = 4 := by
        have htot : (u :: w :: (D.X ++ D.Y)).length = 4 := by simp [hX1, hY1]
        have heq : (u :: w :: (D.X ++ D.Y)).toFinset = Finset.univ := by
          ext z; simp only [List.mem_toFinset, Finset.mem_univ, iff_true, List.mem_cons, List.mem_append]
          exact D.hcov z
        rw [← Finset.card_univ, ← heq, List.toFinset_card_of_nodup D.hnd, htot]
      have hle3 : (M.neighborSet v).ncard ≤ 3 := by
        have hsub : M.neighborSet v ⊆ {x : V | x ≠ v} := fun x hx => (M.ne_of_adj hx).symm
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        have h3 : ({x : V | x ≠ v} : Set V).ncard = 3 := by
          have : ({x : V | x ≠ v} : Set V) = ((Finset.univ.erase v : Finset V) : Set V) := by ext; simp
          rw [this, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard4]
        omega
      have := hdeg v; omega
    · right
      have hX_eq : D.X = [D.X[0]] := List.length_eq_one_iff.mp hX1 |> fun ⟨a, ha⟩ => by simp [ha]
      have hXhd : D.X.head D.hXne = D.X[0] := List.head_eq_getElem D.hXne
      have hXlast : D.X.getLast D.hXne = D.X[0] := by simp [List.getLast_eq_getElem, hX1]
      have hYhd : D.Y.head D.hYne = D.Y[0] := List.head_eq_getElem D.hYne
      have hYlast : D.Y.getLast D.hYne = D.Y[D.Y.length - 1]'(by omega) := List.getLast_eq_getElem D.hYne
      refine wheel_from_len1 D.Y huw_adj hdeg hdegu hdegw (by omega) ?_ ?_ (hXhd ▸ hMuX0) (hXlast ▸ hMwXlast)
        (hYhd ▸ hMuY0) (hYlast ▸ hMwYlast) hMYchain ?_ (by rw [hNu_M, hXhd, hYhd]) (by rw [hNw_M, hXlast, hYlast])
      · have hX0u : D.X[0] ≠ u := fun h => hnd0.1.2.1 (Eq.subst (motive := fun z => z ∈ D.X) h (List.getElem_mem hXpos))
        have hX0w : D.X[0] ≠ w := fun h => hnd0.2.1.1 (Eq.subst (motive := fun z => z ∈ D.X) h (List.getElem_mem hXpos))
        have hX0Y : D.X[0] ∉ D.Y := fun h => hdisjXY _ (List.getElem_mem hXpos) _ h rfl
        simp only [List.nodup_cons, List.mem_cons, not_or]
        exact ⟨⟨hX0u, hX0w, hX0Y⟩, ⟨huw, hnd0.1.2.2⟩, ⟨hnd0.2.1.2, hndY⟩⟩
      · intro v; rcases D.hcov v with h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · rw [hX_eq, List.mem_singleton] at h; exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
      · intro i j hi hj hadj
        rcases hle D.Y[i] D.Y[j] hadj with ⟨h1, _⟩ | ⟨h1, _⟩ | hT
        · exact absurd (Eq.subst (motive := fun z => z ∈ D.Y) h1 (List.getElem_mem hi)) hnd0.1.2.2
        · exact absurd (Eq.subst (motive := fun z => z ∈ D.Y) h1 (List.getElem_mem hi)) hnd0.2.1.2
        · exact D.hYnoChord i j hi hj hT
  · by_cases hY1 : D.Y.length = 1
    · right
      have hY_eq : D.Y = [D.Y[0]] := List.length_eq_one_iff.mp hY1 |> fun ⟨a, ha⟩ => by simp [ha]
      have hYhd : D.Y.head D.hYne = D.Y[0] := List.head_eq_getElem D.hYne
      have hYlast : D.Y.getLast D.hYne = D.Y[0] := by simp [List.getLast_eq_getElem, hY1]
      have hXhd : D.X.head D.hXne = D.X[0] := List.head_eq_getElem D.hXne
      have hXlast : D.X.getLast D.hXne = D.X[D.X.length - 1]'(by omega) := List.getLast_eq_getElem D.hXne
      refine wheel_from_len1 D.X huw_adj hdeg hdegu hdegw (by omega) ?_ ?_ (hYhd ▸ hMuY0) (hYlast ▸ hMwYlast)
        (hXhd ▸ hMuX0) (hXlast ▸ hMwXlast) hMXchain ?_
        (by rw [hNu_M, hXhd, hYhd]; ext z; simp [or_comm])
        (by rw [hNw_M, hXlast, hYlast]; ext z; simp [or_comm])
      · have hY0u : D.Y[0] ≠ u := fun h => hnd0.1.2.2 (Eq.subst (motive := fun z => z ∈ D.Y) h (List.getElem_mem hYpos))
        have hY0w : D.Y[0] ≠ w := fun h => hnd0.2.1.2 (Eq.subst (motive := fun z => z ∈ D.Y) h (List.getElem_mem hYpos))
        have hY0X : D.Y[0] ∉ D.X := fun h => hdisjXY _ h _ (List.getElem_mem hYpos) rfl
        simp only [List.nodup_cons, List.mem_cons, not_or]
        exact ⟨⟨hY0u, hY0w, hY0X⟩, ⟨huw, hnd0.1.2.1⟩, ⟨hnd0.2.1.1, hndX⟩⟩
      · intro v; rcases D.hcov v with h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
        · rw [hY_eq, List.mem_singleton] at h; exact Or.inl h
      · intro i j hi hj hadj
        rcases hle D.X[i] D.X[j] hadj with ⟨h1, _⟩ | ⟨h1, _⟩ | hT
        · exact absurd (Eq.subst (motive := fun z => z ∈ D.X) h1 (List.getElem_mem hi)) hnd0.1.2.1
        · exact absurd (Eq.subst (motive := fun z => z ∈ D.X) h1 (List.getElem_mem hi)) hnd0.2.1.1
        · exact D.hXnoChord i j hi hj hT
    · have hX2 : 2 ≤ D.X.length := by omega
      have hY2 : 2 ≤ D.Y.length := by omega
      left; intro v
      have hge := hdeg v
      rcases D.hcov v with rfl | rfl | hvX | hvY
      · exact hdegu
      · exact hdegw
      · obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hvX
        let Ynb : Set V := {y : V | y ∈ D.Y ∧ M.Adj D.X[p] y}
        have hYnb_le1 : Ynb.ncard ≤ 1 := by
          rw [Set.ncard_le_one_iff (Set.toFinite _)]
          intro y1 y2 ⟨hy1Y, ha1⟩ ⟨hy2Y, ha2⟩
          obtain ⟨j1, hj1, rfl⟩ := List.mem_iff_getElem.mp hy1Y
          obtain ⟨j2, hj2, rfl⟩ := List.mem_iff_getElem.mp hy2Y
          by_contra hne
          have hne_idx : j1 ≠ j2 := fun h => hne (by subst h; rfl)
          have hXhd : D.X.head D.hXne = D.X[0] := List.head_eq_getElem D.hXne
          have hXlast : D.X.getLast D.hXne = D.X[D.X.length - 1]'(by omega) := List.getLast_eq_getElem D.hXne
          have hYhd : D.Y.head D.hYne = D.Y[0] := List.head_eq_getElem D.hYne
          have hYlast : D.Y.getLast D.hYne = D.Y[D.Y.length - 1]'(by omega) := List.getLast_eq_getElem D.hYne
          rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hlt
          · exact no_two_chords huw_adj hmin D.X D.Y hX2 hY2 hndX hndY hdisjXY hnd0.1.2.1 hnd0.2.1.1 hnd0.1.2.2 hnd0.2.1.2
              (hXhd ▸ hMuX0) (hXlast ▸ hMwXlast) (hYhd ▸ hMuY0) (hYlast ▸ hMwYlast) hMXchain hMYchain
              p j1 j2 hp hj1 hj2 hlt ha1 ha2
          · exact no_two_chords huw_adj hmin D.X D.Y hX2 hY2 hndX hndY hdisjXY hnd0.1.2.1 hnd0.2.1.1 hnd0.1.2.2 hnd0.2.1.2
              (hXhd ▸ hMuX0) (hXlast ▸ hMwXlast) (hYhd ▸ hMuY0) (hYlast ▸ hMwYlast) hMXchain hMYchain
              p j2 j1 hp hj2 hj1 hlt ha2 ha1
        let prevV : V := if h0 : p = 0 then u else D.X[p - 1]'(by omega)
        let nextV : V := if hl : p + 1 = D.X.length then w else D.X[p + 1]'(by omega)
        have hsub : M.neighborSet D.X[p] ⊆ Ynb ∪ {prevV, nextV} := by
          intro z hz
          rcases D.hcov z with hzu | hzw | hzX | hzY
          · have : D.X[p] ∈ M.neighborSet u := (hzu ▸ hz).symm; rw [hNu_M] at this
            rcases this with h1 | h1 | h1
            · exact absurd (Eq.subst (motive := fun x => x ∈ D.X) h1 (List.getElem_mem hp)) hnd0.2.1.1
            · have hXhd : D.X.head D.hXne = D.X[0] := List.head_eq_getElem D.hXne
              rw [hXhd] at h1
              have hp0 : p = 0 := (List.Nodup.getElem_inj_iff hndX).mp h1
              exact Or.inr (Or.inl (by rw [hzu]; simp [prevV, hp0]))
            · exact absurd h1 (hdisjXY _ (List.getElem_mem hp) _ (List.head_mem D.hYne))
          · have : D.X[p] ∈ M.neighborSet w := (hzw ▸ hz).symm; rw [hNw_M] at this
            rcases this with h1 | h1 | h1
            · exact absurd (Eq.subst (motive := fun x => x ∈ D.X) h1 (List.getElem_mem hp)) hnd0.1.2.1
            · have hXlast : D.X.getLast D.hXne = D.X[D.X.length - 1]'(by omega) := List.getLast_eq_getElem D.hXne
              rw [hXlast] at h1
              have hpl : p = D.X.length - 1 := (List.Nodup.getElem_inj_iff hndX).mp h1
              exact Or.inr (Or.inr (by rw [hzw]; simp [nextV, show p + 1 = D.X.length by omega]))
            · exact absurd h1 (hdisjXY _ (List.getElem_mem hp) _ (List.getLast_mem D.hYne))
          · obtain ⟨q, hq, hq_eq⟩ := List.mem_iff_getElem.mp hzX
            have hTadj : T.Adj D.X[p] D.X[q] := by
              rcases hle D.X[p] D.X[q] (hq_eq ▸ hz) with ⟨h1, _⟩ | ⟨h1, _⟩ | hT
              · exact absurd (Eq.subst (motive := fun x => x ∈ D.X) h1 (List.getElem_mem hp)) hnd0.1.2.1
              · exact absurd (Eq.subst (motive := fun x => x ∈ D.X) h1 (List.getElem_mem hp)) hnd0.2.1.1
              · exact hT
            rcases D.hXnoChord p q hp hq hTadj with h1 | h1
            · exact Or.inr (Or.inr (by rw [← hq_eq]; simp [nextV, show ¬ (p + 1 = D.X.length) by omega]; congr 1; omega))
            · exact Or.inr (Or.inl (by rw [← hq_eq]; simp [prevV, show ¬ (p = 0) by omega]; congr 1; omega))
          · exact Or.inl ⟨hzY, hz⟩
        have hle3 : (M.neighborSet D.X[p]).ncard ≤ 3 :=
          (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans
            (by have h2 : ({prevV, nextV} : Set V).ncard ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp); omega))
        omega
      · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hvY
        let Xnb : Set V := {x : V | x ∈ D.X ∧ M.Adj D.Y[q] x}
        have hXnb_le1 : Xnb.ncard ≤ 1 := by
          rw [Set.ncard_le_one_iff (Set.toFinite _)]
          intro x1 x2 ⟨hx1X, ha1⟩ ⟨hx2X, ha2⟩
          obtain ⟨j1, hj1, rfl⟩ := List.mem_iff_getElem.mp hx1X
          obtain ⟨j2, hj2, rfl⟩ := List.mem_iff_getElem.mp hx2X
          by_contra hne
          have hne_idx : j1 ≠ j2 := fun h => hne (by subst h; rfl)
          have hXhd : D.X.head D.hXne = D.X[0] := List.head_eq_getElem D.hXne
          have hXlast : D.X.getLast D.hXne = D.X[D.X.length - 1]'(by omega) := List.getLast_eq_getElem D.hXne
          have hYhd : D.Y.head D.hYne = D.Y[0] := List.head_eq_getElem D.hYne
          have hYlast : D.Y.getLast D.hYne = D.Y[D.Y.length - 1]'(by omega) := List.getLast_eq_getElem D.hYne
          rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hlt
          · exact no_two_chords huw_adj hmin D.Y D.X hY2 hX2 hndY hndX (fun x hx y hy => Ne.symm (hdisjXY y hy x hx))
              hnd0.1.2.2 hnd0.2.1.2 hnd0.1.2.1 hnd0.2.1.1
              (hYhd ▸ hMuY0) (hYlast ▸ hMwYlast) (hXhd ▸ hMuX0) (hXlast ▸ hMwXlast) hMYchain hMXchain
              q j1 j2 hq hj1 hj2 hlt ha1 ha2
          · exact no_two_chords huw_adj hmin D.Y D.X hY2 hX2 hndY hndX (fun x hx y hy => Ne.symm (hdisjXY y hy x hx))
              hnd0.1.2.2 hnd0.2.1.2 hnd0.1.2.1 hnd0.2.1.1
              (hYhd ▸ hMuY0) (hYlast ▸ hMwYlast) (hXhd ▸ hMuX0) (hXlast ▸ hMwXlast) hMYchain hMXchain
              q j2 j1 hq hj2 hj1 hlt ha2 ha1
        let prevV : V := if h0 : q = 0 then u else D.Y[q - 1]'(by omega)
        let nextV : V := if hl : q + 1 = D.Y.length then w else D.Y[q + 1]'(by omega)
        have hsub : M.neighborSet D.Y[q] ⊆ Xnb ∪ {prevV, nextV} := by
          intro z hz
          rcases D.hcov z with hzu | hzw | hzX | hzY
          · have : D.Y[q] ∈ M.neighborSet u := (hzu ▸ hz).symm; rw [hNu_M] at this
            rcases this with h1 | h1 | h1
            · exact absurd (Eq.subst (motive := fun x => x ∈ D.Y) h1 (List.getElem_mem hq)) hnd0.2.1.2
            · exact absurd h1.symm (hdisjXY _ (List.head_mem D.hXne) _ (List.getElem_mem hq))
            · have hYhd : D.Y.head D.hYne = D.Y[0] := List.head_eq_getElem D.hYne
              rw [hYhd] at h1
              have hq0 : q = 0 := (List.Nodup.getElem_inj_iff hndY).mp h1
              exact Or.inr (Or.inl (by rw [hzu]; simp [prevV, hq0]))
          · have : D.Y[q] ∈ M.neighborSet w := (hzw ▸ hz).symm; rw [hNw_M] at this
            rcases this with h1 | h1 | h1
            · exact absurd (Eq.subst (motive := fun x => x ∈ D.Y) h1 (List.getElem_mem hq)) hnd0.1.2.2
            · exact absurd h1.symm (hdisjXY _ (List.getLast_mem D.hXne) _ (List.getElem_mem hq))
            · have hYlast : D.Y.getLast D.hYne = D.Y[D.Y.length - 1]'(by omega) := List.getLast_eq_getElem D.hYne
              rw [hYlast] at h1
              have hql : q = D.Y.length - 1 := (List.Nodup.getElem_inj_iff hndY).mp h1
              exact Or.inr (Or.inr (by rw [hzw]; simp [nextV, show q + 1 = D.Y.length by omega]))
          · exact Or.inl ⟨hzX, hz⟩
          · obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp hzY
            have hTadj : T.Adj D.Y[q] D.Y[r] := by
              rcases hle D.Y[q] D.Y[r] (hr_eq ▸ hz) with ⟨h1, _⟩ | ⟨h1, _⟩ | hT
              · exact absurd (Eq.subst (motive := fun x => x ∈ D.Y) h1 (List.getElem_mem hq)) hnd0.1.2.2
              · exact absurd (Eq.subst (motive := fun x => x ∈ D.Y) h1 (List.getElem_mem hq)) hnd0.2.1.2
              · exact hT
            rcases D.hYnoChord q r hq hr hTadj with h1 | h1
            · exact Or.inr (Or.inr (by rw [← hr_eq]; simp [nextV, show ¬ (q + 1 = D.Y.length) by omega]; congr 1; omega))
            · exact Or.inr (Or.inl (by rw [← hr_eq]; simp [prevV, show ¬ (q = 0) by omega]; congr 1; omega))
        have hle3 : (M.neighborSet D.Y[q]).ncard ≤ 3 :=
          (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans
            (by have h2 : ({prevV, nextV} : Set V).ncard ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp); omega))
        omega


/-- A connected graph on `c` vertices has at least `c - 1` edges (induction on `c` or via spanning tree/walk, super short!). -/
private lemma card_edgeFinset_ge_card_sub_one {W : Type} [Fintype W] (G : SimpleGraph W)
    (hconn : G.Connected) : Fintype.card W ≤ G.edgeFinset.card + 1 := by
  -- Induction on number of vertices? Or grow a connected set `S` starting from `{v₀}`, adding 1 vertex + 1 new edge at each step!
  obtain ⟨v₀⟩ := hconn.nonempty
  -- Prove: for any finite nonempty S ⊆ univ, if S ≠ univ, there is an edge from S to Sᶜ.
  -- Thus by induction on k <= card W, there exist S : Finset W and E : Finset (Sym2 W)
  -- with S.card = k, E ⊆ G.edgeFinset, E.card + 1 = k, and all edges in E have both endpoints in S!
  have hbuild : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card W →
      ∃ (S : Finset W) (E : Finset (Sym2 W)),
        S.card = k ∧ E ⊆ G.edgeFinset ∧ E.card + 1 = k ∧
        ∀ e ∈ E, ∀ x ∈ e, x ∈ S := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro h1 hle
      by_cases hk0 : k = 0
      · subst hk0
        exact ⟨{v₀}, ∅, by simp, Finset.empty_subset _, by simp, fun e he => absurd he (Finset.notMem_empty _)⟩
      · obtain ⟨S, E, hSc, hEsub, hEc, hEin⟩ := ih (by omega) (by omega)
        have hlt : S.card < (Finset.univ : Finset W).card := by rw [Finset.card_univ]; omega
        obtain ⟨w, _, hwS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        obtain ⟨p⟩ := hconn.preconnected s₀ w
        obtain ⟨s, hs, t, ht, hst⟩ := walk_crosses_set (S : Set W) p hs₀ hwS
        have hnotE : s(s, t) ∉ E := fun hmem => ht (hEin _ hmem t (by simp))
        refine ⟨insert t S, insert s(s, t) E, ?_, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem ht, hSc]
        · exact Finset.insert_subset (SimpleGraph.mem_edgeFinset.mpr hst) hEsub
        · rw [Finset.card_insert_of_notMem hnotE]; omega
        · intro e he x hx
          rcases Finset.mem_insert.mp he with rfl | heE
          · simp only [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_insert_of_mem hs
            · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hEin e heE x hx)
  have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr hconn.nonempty
  obtain ⟨_, E, _, hEsub, hEc, _⟩ := hbuild (Fintype.card W) hpos le_rfl
  have hle := Finset.card_le_card hEsub
  omega

/-- A bare-path component `C` of `V2 G` in a 2-connected graph `G` with `δ ≥ 2` and `|V3 G| ≥ 2`
has EXACTLY TWO distinct neighbors `u ≠ w` in `V3 G`, each connected by a unique edge from `C`! -/
private lemma card_edgeSet_ge_card_sub_one {W : Type} [Fintype W] (G : SimpleGraph W)
    (hconn : G.Connected) : Fintype.card W ≤ G.edgeSet.ncard + 1 := by
  have h := card_edgeFinset_ge_card_sub_one G hconn
  have hE : G.edgeFinset.card = G.edgeSet.ncard := by
    simpa [SimpleGraph.coe_edgeFinset] using (Set.ncard_coe_finset G.edgeFinset).symm
  omega

private def V2 {V : Type} (G : SimpleGraph V) : Set V := {v : V | (G.neighborSet v).ncard = 2}
private def V3 {V : Type} (G : SimpleGraph V) : Set V := {v : V | 3 ≤ (G.neighborSet v).ncard}

private lemma bare_comp_endpoints {V : Type} [Fintype V]
    {G : SimpleGraph V}
    (hconn : G.Connected)
    (h2conn : ∀ c : V, (G.induce {x : V | x ≠ c}).Connected)
    (hmin2 : ∀ v : V, 2 ≤ (G.neighborSet v).ncard)
    (hV3_two : ∃ a b : V, a ≠ b ∧ a ∈ V3 G ∧ b ∈ V3 G)
    (v₀ : V2 G) :
    let C : Set V := {x : V | ∃ hx : x ∈ V2 G, (G.induce (V2 G)).Reachable v₀ ⟨x, hx⟩}
    let Bdy : Finset (V × V) := Finset.univ.filter fun p => p.1 ∈ C ∧ p.2 ∈ V3 G ∧ G.Adj p.1 p.2
    ∃ (c1 c2 u w : V), u ≠ w ∧ c1 ∈ C ∧ c2 ∈ C ∧ u ∈ V3 G ∧ w ∈ V3 G ∧
      G.Adj c1 u ∧ G.Adj c2 w ∧
      Bdy = {(c1, u), (c2, w)} ∧
      (G.induce C).Connected ∧
      (G.induce C).edgeSet.ncard + 1 = Fintype.card C := by
  intro C Bdy
  have hC_sub_V2 : C ⊆ V2 G := fun _ ⟨h, _⟩ => h
  have hv₀C : v₀.1 ∈ C := ⟨v₀.2, SimpleGraph.Reachable.refl _⟩
  have hC_conn : (G.induce C).Connected := by
    have : Nonempty C := ⟨⟨v₀.1, hv₀C⟩⟩
    have hreach : ∀ x : C, (G.induce C).Reachable ⟨v₀.1, hv₀C⟩ x := by
      intro x
      obtain ⟨hx2, ⟨p⟩⟩ := x.2
      have hlift : ∀ {a b : V2 G} (q : (G.induce (V2 G)).Walk a b)
          (hra : (G.induce (V2 G)).Reachable v₀ a),
          (G.induce C).Reachable ⟨a.1, a.2, hra⟩ ⟨b.1, b.2, hra.trans ⟨q⟩⟩ := by
        intro a b q; induction q with
        | nil => intro hra; exact SimpleGraph.Reachable.refl _
        | @cons a a' b haa' q1 ih =>
          intro hra
          have hra' : (G.induce (V2 G)).Reachable v₀ a' := hra.trans (SimpleGraph.Adj.reachable haa')
          have hstep : (G.induce C).Adj ⟨a.1, a.2, hra⟩ ⟨a'.1, a'.2, hra'⟩ := haa'
          exact (SimpleGraph.Adj.reachable hstep).trans (ih hra')
      exact hlift p (SimpleGraph.Reachable.refl v₀)
    exact ⟨fun x y => (hreach x).symm.trans (hreach y)⟩
  -- Every neighbor of x ∈ C lies in C or in V3 G!
  have hnb_C_or_V3 : ∀ x ∈ C, ∀ y : V, G.Adj x y → y ∈ C ∨ y ∈ V3 G := by
    intro x hx y hxy
    have hy2 := hmin2 y
    by_cases h3 : 3 ≤ (G.neighborSet y).ncard
    · exact Or.inr h3
    · have hyV2 : y ∈ V2 G := by change (G.neighborSet y).ncard = 2; omega
      exact Or.inl ⟨hyV2, hx.2.trans (SimpleGraph.Adj.reachable (show (G.induce (V2 G)).Adj ⟨x, hx.1⟩ ⟨y, hyV2⟩ from hxy))⟩
  -- Handshaking on C: 2 * |C| = 2 * |E(G[C])| + Bdy.card!
  have hhand : 2 * Fintype.card C = 2 * (G.induce C).edgeFinset.card + Bdy.card := by
    have hsum_in : ∑ x : C, ((G.induce C).neighborFinset x).card = 2 * (G.induce C).edgeFinset.card := by
      have := (G.induce C).sum_degrees_eq_twice_card_edges
      exact this
    have hsum_out : ∑ x : C, (Finset.univ.filter fun y : V => y ∈ V3 G ∧ G.Adj x.1 y).card = Bdy.card := by
      have hbi : Bdy.card = ∑ x : C, (Finset.univ.filter fun y : V => y ∈ V3 G ∧ G.Adj x.1 y).card := by
        have hEq : Bdy = Finset.univ.biUnion (fun x : C =>
            (Finset.univ.filter fun y : V => y ∈ V3 G ∧ G.Adj x.1 y).image (fun y => (x.1, y))) := by
          ext ⟨a, b⟩
          simp only [Bdy, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
          constructor
          · rintro ⟨ha, hb, hab⟩; exact ⟨⟨a, ha⟩, b, ⟨hb, hab⟩, rfl⟩
          · rintro ⟨x, b', ⟨hb', hab'⟩, heq⟩
            cases heq; exact ⟨x.2, hb', hab'⟩
        rw [hEq, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun x _ => Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
        · intro x _ y _ hxy
          rw [Function.onFun, Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
          exact hxy (Subtype.ext (congrArg Prod.fst heq).symm)
      exact hbi.symm
    have hper : ∀ x : C, ((G.induce C).neighborFinset x).card +
        (Finset.univ.filter fun y : V => y ∈ V3 G ∧ G.Adj x.1 y).card = 2 := by
      intro x
      have hdeg2 : (G.neighborFinset x.1).card = 2 := by
        have hnc : (G.neighborSet x.1).ncard = 2 := hC_sub_V2 x.2
        have : (G.neighborSet x.1).ncard = (G.neighborFinset x.1).card := by
          simpa [SimpleGraph.coe_neighborFinset] using Set.ncard_coe_finset (G.neighborFinset x.1)
        omega
      have hin_card : ((G.induce C).neighborFinset x).card =
          (Finset.univ.filter fun y : V => y ∈ C ∧ G.Adj x.1 y).card := by
        refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
        · intro y hy; simp only [SimpleGraph.mem_neighborFinset] at hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨y.2, hy⟩
        · intro y1 _ y2 _ h; exact Subtype.ext h
        · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact ⟨⟨y, hy.1⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hy.2, rfl⟩
      rw [hin_card, ← Finset.card_union_of_disjoint]
      · convert hdeg2 using 1
        congr 1; ext y
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro h; rcases hnb_C_or_V3 x.1 x.2 y h with hc | h3
          · exact Or.inl ⟨hc, h⟩
          · exact Or.inr ⟨h3, h⟩
      · rw [Finset.disjoint_left]
        intro y hy1 hy2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
        have h2 : (G.neighborSet y).ncard = 2 := hC_sub_V2 hy1.1
        have h3 : 3 ≤ (G.neighborSet y).ncard := hy2.1
        omega
    have hsum := Finset.sum_congr rfl (fun x (_ : x ∈ (Finset.univ : Finset C)) => hper x)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, hsum_in, hsum_out] at hsum
    omega
  have hedge_ge : Fintype.card C ≤ (G.induce C).edgeSet.ncard + 1 :=
    card_edgeSet_ge_card_sub_one (G.induce C) hC_conn
  have hBdy_le2 : Bdy.card ≤ 2 := by
    have hE_eq : (G.induce C).edgeFinset.card = (G.induce C).edgeSet.ncard := by
      simpa [SimpleGraph.coe_edgeFinset] using (Set.ncard_coe_finset (G.induce C).edgeFinset).symm
    omega
  have hBdy_ne0 : Bdy.card ≠ 0 := by
    intro h0
    obtain ⟨a, _, _, ha3, _⟩ := hV3_two
    have haC : a ∉ C := fun h => by have h2 : (G.neighborSet a).ncard = 2 := hC_sub_V2 h; have h3 : 3 ≤ (G.neighborSet a).ncard := ha3; omega
    obtain ⟨p⟩ := hconn.preconnected v₀.1 a
    obtain ⟨s, hsC, t, htC, hst⟩ := walk_crosses_set C p hv₀C haC
    have ht3 : t ∈ V3 G := (hnb_C_or_V3 s hsC t hst).resolve_left htC
    have hmem : (s, t) ∈ Bdy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsC, ht3, hst⟩
    have := Finset.card_pos.mpr ⟨(s, t), hmem⟩
    omega
  have hBdy_eq2 : Bdy.card = 2 := by omega
  obtain ⟨p1, p2, hp12, hBdy_eq⟩ := Finset.card_eq_two.mp hBdy_eq2
  have hp1 : p1 ∈ Bdy := hBdy_eq ▸ Finset.mem_insert_self _ _
  have hp2 : p2 ∈ Bdy := hBdy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Bdy, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
  have huw : p1.2 ≠ p2.2 := by
    intro heq
    -- Both boundary edges go to u = p1.2! So deleting u disconnects C from V3 G \ {u}!
    obtain ⟨a, b, hab, ha3, hb3⟩ := hV3_two
    have hex_other : ∃ z ∈ V3 G, z ≠ p1.2 := by
      by_cases h : a = p1.2
      · exact ⟨b, hb3, h ▸ hab.symm⟩
      · exact ⟨a, ha3, h⟩
    obtain ⟨z, hz3, hzu⟩ := hex_other
    have hv₀u : v₀.1 ≠ p1.2 := fun h => by
      have h2 : (G.neighborSet v₀.1).ncard = 2 := v₀.2
      have h3 : 3 ≤ (G.neighborSet p1.2).ncard := hp1.2.1
      rw [h] at h2; omega
    have hzC : z ∉ C := fun h => by
      have h2 : (G.neighborSet z).ncard = 2 := hC_sub_V2 h
      have h3 : 3 ≤ (G.neighborSet z).ncard := hz3
      omega
    obtain ⟨p⟩ := (h2conn p1.2).preconnected ⟨v₀.1, hv₀u⟩ ⟨z, hzu⟩
    obtain ⟨s, hsC, t, htC, hst⟩ := walk_crosses_set {x : {x : V | x ≠ p1.2} | x.1 ∈ C} p hv₀C hzC
    have ht3 : t.1 ∈ V3 G := (hnb_C_or_V3 s.1 hsC t.1 hst).resolve_left htC
    have hmem : (s.1, t.1) ∈ Bdy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsC, ht3, hst⟩
    rw [hBdy_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact t.2 (congrArg Prod.snd h1)
    · exact t.2 ((congrArg Prod.snd h2).trans heq.symm)
  have hE_card : (G.induce C).edgeSet.ncard + 1 = Fintype.card C := by
    have hE_eq : (G.induce C).edgeFinset.card = (G.induce C).edgeSet.ncard := by
      simpa [SimpleGraph.coe_edgeFinset] using (Set.ncard_coe_finset (G.induce C).edgeFinset).symm
    omega
  exact ⟨p1.1, p2.1, p1.2, p2.2, huw, hp1.1, hp2.1, hp1.2.1, hp2.2.1, hp1.2.2, hp2.2.2, hBdy_eq, hC_conn, hE_card⟩

/-- Every bag of a K4-minor model contains a vertex of degree ≥ 3 (so `4 ≤ |V3 G|`). -/
private lemma bag_has_v3 {V : Type} [Fintype V] {G : SimpleGraph V}
    {B : Fin 4 → Set V}
    (_hne : ∀ i, (B i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hconn : ∀ i, (G.induce (B i)).Connected)
    (hadj : ∀ i j, i ≠ j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v)
    (i : Fin 4) : ∃ x ∈ B i, x ∈ V3 G := by
  by_contra hall
  push Not at hall
  -- Every vertex in B i has degree ≤ 2!
  have hle2 : ∀ x : B i, (G.neighborFinset x.1).card ≤ 2 := by
    intro x
    have hlt : (G.neighborSet x.1).ncard < 3 := by
      have := hall x.1 x.2; change ¬ (3 ≤ (G.neighborSet x.1).ncard) at this; omega
    have hnc : (G.neighborSet x.1).ncard = (G.neighborFinset x.1).card := by
      simpa [SimpleGraph.coe_neighborFinset] using Set.ncard_coe_finset (G.neighborFinset x.1)
    omega
  -- Count pairs (x ∈ B i, y ∉ B i) with G.Adj x y: at least 3 (one for each j ≠ i)!
  let Out : Finset (V × V) := Finset.univ.filter fun p => p.1 ∈ B i ∧ p.2 ∉ B i ∧ G.Adj p.1 p.2
  have hOut_ge3 : 3 ≤ Out.card := by
    have hex : ∀ j : Fin 4, j ≠ i → ∃ p ∈ Out, p.2 ∈ B j := by
      intro j hj
      obtain ⟨x, hx, y, hy, hxy⟩ := hadj i j hj.symm
      have hy_not : y ∉ B i := fun h => Set.disjoint_left.mp (hdisj i j hj.symm) h hy
      exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hy_not, hxy⟩, hy⟩
    choose f hfO hfB using hex
    let g : {j : Fin 4 // j ≠ i} → V × V := fun j => f j.1 j.2
    have hinj : Function.Injective g := by
      intro j1 j2 heq; by_contra hne'
      have hne1 : j1.1 ≠ j2.1 := fun h => hne' (Subtype.ext h)
      exact Set.disjoint_left.mp (hdisj j1.1 j2.1 hne1) (hfB j1.1 j1.2)
        (congrArg Prod.snd heq ▸ hfB j2.1 j2.2)
    have hsub : (Finset.univ.image g) ⊆ Out := by
      intro p hp; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp; exact hfO j.1 j.2
    have hcard3 : (Finset.univ.image g).card = 3 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      fin_cases i <;> decide
    calc 3 = (Finset.univ.image g).card := hcard3.symm
      _ ≤ Out.card := Finset.card_le_card hsub
  -- Handshaking on B i: 2 * |E(G[B i])| + Out.card = ∑_{x ∈ B i} deg(x) ≤ 2 * |B i|!
  have hhand : 2 * (G.induce (B i)).edgeFinset.card + Out.card ≤ 2 * Fintype.card (B i) := by
    have hsum_in : ∑ x : B i, ((G.induce (B i)).neighborFinset x).card = 2 * (G.induce (B i)).edgeFinset.card := by
      exact (G.induce (B i)).sum_degrees_eq_twice_card_edges
    have hsum_out : ∑ x : B i, (Finset.univ.filter fun y : V => y ∉ B i ∧ G.Adj x.1 y).card = Out.card := by
      have hbi : Out.card = ∑ x : B i, (Finset.univ.filter fun y : V => y ∉ B i ∧ G.Adj x.1 y).card := by
        have hEq : Out = Finset.univ.biUnion (fun x : B i =>
            (Finset.univ.filter fun y : V => y ∉ B i ∧ G.Adj x.1 y).image (fun y => (x.1, y))) := by
          ext ⟨a, b⟩
          simp only [Out, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
          constructor
          · rintro ⟨ha, hb, hab⟩; exact ⟨⟨a, ha⟩, b, ⟨hb, hab⟩, rfl⟩
          · rintro ⟨x, b', ⟨hb', hab'⟩, heq⟩; cases heq; exact ⟨x.2, hb', hab'⟩
        rw [hEq, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun x _ => Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
        · intro x _ y _ hxy; rw [Function.onFun, Finset.disjoint_left]; intro p hp1 hp2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
          exact hxy (Subtype.ext (congrArg Prod.fst heq).symm)
      exact hbi.symm
    have hper : ∀ x : B i, ((G.induce (B i)).neighborFinset x).card +
        (Finset.univ.filter fun y : V => y ∉ B i ∧ G.Adj x.1 y).card ≤ 2 := by
      intro x
      have hin : ((G.induce (B i)).neighborFinset x).card =
          (Finset.univ.filter fun y : V => y ∈ B i ∧ G.Adj x.1 y).card := by
        refine Finset.card_bij (fun y _ => y.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro y hy; simp only [SimpleGraph.mem_neighborFinset] at hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨y.2, hy⟩
        · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact ⟨⟨y, hy.1⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hy.2, rfl⟩
      rw [hin, ← Finset.card_union_of_disjoint]
      · have hsub : (Finset.univ.filter fun y : V => y ∈ B i ∧ G.Adj x.1 y) ∪
            (Finset.univ.filter fun y : V => y ∉ B i ∧ G.Adj x.1 y) ⊆ G.neighborFinset x.1 := by
          intro y hy; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset] at hy ⊢
          rcases hy with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
        exact (Finset.card_le_card hsub).trans (hle2 x)
      · rw [Finset.disjoint_left]; intro y hy1 hy2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
        exact hy2.1 hy1.1
    have hsum := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset (B i))) => hper x)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, hsum_in, hsum_out] at hsum
    omega
  have hedge_ge : Fintype.card (B i) ≤ (G.induce (B i)).edgeSet.ncard + 1 :=
    card_edgeSet_ge_card_sub_one (G.induce (B i)) (hconn i)
  have hE1 : (G.induce (B i)).edgeFinset.card = (G.induce (B i)).edgeSet.ncard := by
    simpa [SimpleGraph.coe_edgeFinset] using (Set.ncard_coe_finset (G.induce (B i)).edgeFinset).symm
  omega

/-- Homeomorphic reduction graph `homeoGraph G` on `V3 G`:
two distinct vertices `u, w ∈ V3 G` are adjacent iff `G.Adj u w` OR there exists a bare-path
component of `V2 G` connecting `u` and `w`. -/
private def homeoGraph {V : Type} (G : SimpleGraph V) : SimpleGraph (V3 G) where
  Adj u w := u ≠ w ∧ (G.Adj u.1 w.1 ∨ ∃ (c1 c2 : V2 G),
    (G.induce (V2 G)).Reachable c1 c2 ∧ G.Adj u.1 c1.1 ∧ G.Adj w.1 c2.1)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.elim (fun ha => Or.inl ha.symm)
    (fun ⟨c1, c2, hr, h1, h2⟩ => Or.inr ⟨c2, c1, hr.symm, h2, h1⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- `HasK4Minor G → HasK4Minor (homeoGraph G)` for any 2-connected `G` with `δ ≥ 2`. -/
private lemma hasK4Minor_homeo_of {V : Type} [Fintype V]
    {G : SimpleGraph V}
    (_hconn : G.Connected)
    (_h2conn : ∀ c : V, (G.induce {x : V | x ≠ c}).Connected)
    (hmin2 : ∀ v : V, 2 ≤ (G.neighborSet v).ncard)
    (hK4 : HasK4Minor G) :
    HasK4Minor (homeoGraph G) := by
  obtain ⟨B, hne, hdisj, hconnB, hadj⟩ := hK4
  have hB3 : ∀ i : Fin 4, ∃ x ∈ B i, x ∈ V3 G := fun i => bag_has_v3 hne hdisj hconnB hadj i
  have hV3_two : ∃ a b : V, a ≠ b ∧ a ∈ V3 G ∧ b ∈ V3 G := by
    obtain ⟨a, haB, ha3⟩ := hB3 0
    obtain ⟨b, hbB, hb3⟩ := hB3 1
    exact ⟨a, b, fun h => Set.disjoint_left.mp (hdisj 0 1 (by decide)) haB (h ▸ hbB), ha3, hb3⟩
  let B' : Fin 4 → Set (V3 G) := fun i => {x : V3 G | x.1 ∈ B i}
  have hB'ne : ∀ i : Fin 4, (B' i).Nonempty := fun i => by
    obtain ⟨x, hxB, hx3⟩ := hB3 i; exact ⟨⟨x, hx3⟩, hxB⟩
  -- Key helper: any walk in G starting at a ∈ V2 G and ending in V3 G has a first V3 vertex t,
  -- and all vertices before t are reachable from a in G.induce (V2 G)!
  have walk_exit_V2 : ∀ {S : Set V} {a z : S} (q : (G.induce S).Walk a z)
      (ha2 : a.1 ∈ V2 G) (_ : z.1 ∈ V3 G),
      ∃ (c_last : V2 G) (t : S) (q' : (G.induce S).Walk t z),
        t.1 ∈ V3 G ∧ (G.induce (V2 G)).Reachable ⟨a.1, ha2⟩ c_last ∧
        G.Adj c_last.1 t.1 ∧ q'.length < q.length := by
    intro S a z q
    induction q with
    | nil =>
      intro ha2 hz3
      have h2 : (G.neighborSet _).ncard = 2 := ha2
      have h3 : 3 ≤ (G.neighborSet _).ncard := hz3
      omega
    | @cons a a' z haa' q1 ih =>
      intro ha2 hz3
      by_cases ha'3 : a'.1 ∈ V3 G
      · exact ⟨⟨a.1, ha2⟩, a', q1, ha'3, SimpleGraph.Reachable.refl _, haa', by simp⟩
      · have ha'2 : a'.1 ∈ V2 G := by
          have := hmin2 a'.1; change ¬ (3 ≤ (G.neighborSet a'.1).ncard) at ha'3
          change (G.neighborSet a'.1).ncard = 2; omega
        obtain ⟨c_last, t, q', ht3, hrc, hct, hlt⟩ := ih ha'2 hz3
        exact ⟨c_last, t, q', ht3, (SimpleGraph.Adj.reachable (show (G.induce (V2 G)).Adj ⟨a.1, ha2⟩ ⟨a'.1, ha'2⟩ from haa')).trans hrc,
          hct, by simp; omega⟩
  refine ⟨B', hB'ne, fun i j hij => Set.disjoint_left.mpr fun x h1 h2 => Set.disjoint_left.mp (hdisj i j hij) h1 h2, ?_, ?_⟩
  · -- Connectivity of B' i in homeoGraph G
    intro i
    have : Nonempty (B' i) := Set.nonempty_coe_sort.mpr (hB'ne i)
    refine ⟨fun x y => ?_⟩
    obtain ⟨p⟩ := (hconnB i).preconnected ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
    have lift : ∀ n : ℕ, ∀ {u v : B i} (q : (G.induce (B i)).Walk u v),
        q.length ≤ n → ∀ (hu : u.1 ∈ V3 G) (hv : v.1 ∈ V3 G),
        ((homeoGraph G).induce (B' i)).Reachable ⟨⟨u.1, hu⟩, u.2⟩ ⟨⟨v.1, hv⟩, v.2⟩ := by
      intro n; induction n with
      | zero => intro u v q hlen hu hv; cases q with | nil => exact SimpleGraph.Reachable.refl _ | cons _ _ => simp at hlen
      | succ n ih =>
        intro u v q hlen hu hv; cases q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons _ w _ huw q1 =>
          by_cases hw3 : w.1 ∈ V3 G
          · have hstep : ((homeoGraph G).induce (B' i)).Adj ⟨⟨u.1, hu⟩, u.2⟩ ⟨⟨w.1, hw3⟩, w.2⟩ :=
              ⟨fun h => G.ne_of_adj huw (congrArg (fun z : V3 G => z.1) h), Or.inl huw⟩
            exact (SimpleGraph.Adj.reachable hstep).trans (ih q1 (by simp at hlen; omega) hw3 hv)
          · have hw2 : w.1 ∈ V2 G := by
              have := hmin2 w.1; change ¬ (3 ≤ (G.neighborSet w.1).ncard) at hw3
              change (G.neighborSet w.1).ncard = 2; omega
            obtain ⟨c_last, t, q', ht3, hrc, hct, hlt⟩ := walk_exit_V2 q1 hw2 hv
            have hut : ((homeoGraph G).induce (B' i)).Reachable ⟨⟨u.1, hu⟩, u.2⟩ ⟨⟨t.1, ht3⟩, t.2⟩ := by
              by_cases hut_eq : u.1 = t.1
              · have : (⟨⟨u.1, hu⟩, u.2⟩ : B' i) = ⟨⟨t.1, ht3⟩, t.2⟩ := by ext; exact hut_eq
                rw [this]
              · exact SimpleGraph.Adj.reachable
                  ⟨fun h => hut_eq (congrArg (fun z : V3 G => z.1) h), Or.inr ⟨⟨w.1, hw2⟩, c_last, hrc, huw, hct.symm⟩⟩
            exact hut.trans (ih q' (by simp at hlen; omega) ht3 hv)
    exact lift p.length p le_rfl x.1.2 y.1.2
  · -- Adjacency between B' i and B' j in homeoGraph G!
    intro i j hij
    obtain ⟨x, hx, y, hy, hxy⟩ := hadj i j hij
    by_cases hx3 : x ∈ V3 G
    · by_cases hy3 : y ∈ V3 G
      · exact ⟨⟨x, hx3⟩, hx, ⟨y, hy3⟩, hy, ⟨fun h => G.ne_of_adj hxy (congrArg Subtype.val h), Or.inl hxy⟩⟩
      · -- x ∈ V3 G, y ∈ V2 G: walk in B j from y to some z ∈ B j ∩ V3 G!
        have hy2 : y ∈ V2 G := by
          have := hmin2 y; change ¬ (3 ≤ (G.neighborSet y).ncard) at hy3; change (G.neighborSet y).ncard = 2; omega
        obtain ⟨z, hzB, hz3⟩ := hB3 j
        obtain ⟨q⟩ := (hconnB j).preconnected ⟨y, hy⟩ ⟨z, hzB⟩
        obtain ⟨c_last, t, _, ht3, hrc, hct, _⟩ := walk_exit_V2 q hy2 hz3
        have hxt_ne : (⟨x, hx3⟩ : V3 G) ≠ ⟨t.1, ht3⟩ := fun h => by
          have heq : x = t.1 := congrArg Subtype.val h
          exact Set.disjoint_left.mp (hdisj i j hij) hx (heq ▸ t.2)
        exact ⟨⟨x, hx3⟩, hx, ⟨t.1, ht3⟩, t.2, ⟨hxt_ne, Or.inr ⟨⟨y, hy2⟩, c_last, hrc, hxy, hct.symm⟩⟩⟩
    · have hx2 : x ∈ V2 G := by
        have := hmin2 x; change ¬ (3 ≤ (G.neighborSet x).ncard) at hx3; change (G.neighborSet x).ncard = 2; omega
      obtain ⟨zx, hzxB, hzx3⟩ := hB3 i
      obtain ⟨qx⟩ := (hconnB i).preconnected ⟨x, hx⟩ ⟨zx, hzxB⟩
      obtain ⟨cx_last, tx, _, htx3, hrcx, hctx, _⟩ := walk_exit_V2 qx hx2 hzx3
      by_cases hy3 : y ∈ V3 G
      · have htxy_ne : (⟨tx.1, htx3⟩ : V3 G) ≠ ⟨y, hy3⟩ := fun h =>
          Set.disjoint_left.mp (hdisj i j hij) tx.2 (congrArg Subtype.val h ▸ hy)
        exact ⟨⟨tx.1, htx3⟩, tx.2, ⟨y, hy3⟩, hy, ⟨htxy_ne, Or.inr ⟨cx_last, ⟨x, hx2⟩, hrcx.symm, hctx.symm, hxy.symm⟩⟩⟩
      · have hy2 : y ∈ V2 G := by
          have := hmin2 y; change ¬ (3 ≤ (G.neighborSet y).ncard) at hy3; change (G.neighborSet y).ncard = 2; omega
        obtain ⟨zy, hzyB, hzy3⟩ := hB3 j
        obtain ⟨qy⟩ := (hconnB j).preconnected ⟨y, hy⟩ ⟨zy, hzyB⟩
        obtain ⟨cy_last, ty, _, hty3, hrcy, hcty, _⟩ := walk_exit_V2 qy hy2 hzy3
        have htxty_ne : (⟨tx.1, htx3⟩ : V3 G) ≠ ⟨ty.1, hty3⟩ := fun h =>
          Set.disjoint_left.mp (hdisj i j hij) tx.2 (congrArg Subtype.val h ▸ ty.2)
        have hstep_xy : (G.induce (V2 G)).Reachable ⟨x, hx2⟩ ⟨y, hy2⟩ := SimpleGraph.Adj.reachable hxy
        exact ⟨⟨tx.1, htx3⟩, tx.2, ⟨ty.1, hty3⟩, ty.2,
          ⟨htxty_ne, Or.inr ⟨cx_last, cy_last, (hrcx.symm.trans hstep_xy).trans hrcy, hctx.symm, hcty.symm⟩⟩⟩

/-- **Lifting a K4 minor from a subgraph `M' ≤ homeoGraph G` UP to `G.induce U`!**
Specifically, suppose `U : Set V` contains `V3 G`? Even more general:
Suppose `S : Set (V3 G)` and `M' : SimpleGraph S`, and for every edge `e = (u, w)` of `M'` we have
either `G.Adj u.1 w.1` OR a connected component `C` of `V2 G` (with `C ⊆ U`) touching `u` and `w`
(with `u.1 ∈ U`, `w.1 ∈ U`). Then `HasK4Minor M' → HasK4Minor (G.induce U)`!! -/
private lemma lift_k4_from_subhomeo {V : Type} [Fintype V]
    {G : SimpleGraph V}
    (hconn : G.Connected)
    (h2conn : ∀ c : V, (G.induce {x : V | x ≠ c}).Connected)
    (hmin2 : ∀ v : V, 2 ≤ (G.neighborSet v).ncard)
    (hV3_two : ∃ a b : V, a ≠ b ∧ a ∈ V3 G ∧ b ∈ V3 G)
    {U : Set V}
    {S : Set (V3 G)} (hSU : ∀ s : S, s.1.1 ∈ U)
    (M' : SimpleGraph S)
    (hroute : ∀ u w : S, M'.Adj u w →
      G.Adj u.1.1 w.1.1 ∨ ∃ (c1 c2 : V2 G),
        (G.induce (V2 G)).Reachable c1 c2 ∧
        (∀ z : V2 G, (G.induce (V2 G)).Reachable c1 z → z.1 ∈ U) ∧
        G.Adj u.1.1 c1.1 ∧ G.Adj w.1.1 c2.1)
    (hK4 : HasK4Minor M') :
    HasK4Minor (G.induce U) := by
  obtain ⟨B, hne, hdisj, hconnB, hadj⟩ := hK4
  -- Define for each v ∈ V2 G its unique pair of V3 endpoints (via bare_comp_endpoints):
  -- Even simpler: assign each vertex z ∈ V2 G ∩ U to bag `i : Fin 4` iff
  -- z's component C is contained in U AND has BOTH endpoints in S (or at least one in B i) —
  -- specifically: assign z ∈ V2 G to the SMALLEST `i : Fin 4` such that z's component C ⊆ U
  -- AND ∃ u ∈ B i, ∃ c ∈ C, G.Adj u.1.1 c!
  -- Wait: check disjointness! Because we pick the UNIQUE smallest `i : Fin 4` for the component of z,
  -- every vertex z ∈ V2 G belongs to AT MOST ONE bag!!
  -- Check connectivity of expanded bag B_exp i:
  --   - Every z ∈ V2 G in B_exp i is connected in C (contained in B_exp i since assignment depends ONLY on the component!)
  --     to some vertex u ∈ B i!
  --   - Every edge (u, w) inside B i in M': either G.Adj u w, OR routed through a component C ⊆ U touching u and w!
  --     Wait: what if C touches u ∈ B i and w ∈ B i? Then C's ONLY two V3 endpoints are u and w (both in B i!),
  --     so the smallest bag touched by C IS `i`!! Thus ALL of C is in B_exp i, connecting u and w inside B_exp i!!
  --   - Every edge (u, w) between B i and B j (i ≠ j) in M': either G.Adj u w, OR routed through C ⊆ U touching u and w!
  --     C's ONLY two V3 endpoints are u ∈ B i and w ∈ B j!
  --     So the smallest bag touched by C is `min i j` (either `i` or `j`)!
  --     If `i < j`: C ⊆ B_exp i, and C has an edge to w ∈ B j ⊆ B_exp j!
  --     If `j < i`: C ⊆ B_exp j, and C has an edge to u ∈ B i ⊆ B_exp i!
  -- OH!! MY!! GOD!! THAT ASSIGNMENT IS 100% CANONICAL AND COMPLETELY CLEAN!!
  let compOf : V2 G → Set V := fun v => {x : V | ∃ hx : x ∈ V2 G, (G.induce (V2 G)).Reachable v ⟨x, hx⟩}
  let touchesBag : V2 G → Fin 4 → Prop := fun v i =>
    (∀ z : V2 G, (G.induce (V2 G)).Reachable v z → z.1 ∈ U) ∧
    ∃ (u : S), u ∈ B i ∧ ∃ c : V2 G, (G.induce (V2 G)).Reachable v c ∧ G.Adj u.1.1 c.1
  -- touchesBag depends only on the component!
  have htb_congr : ∀ {v1 v2 : V2 G} (hr : (G.induce (V2 G)).Reachable v1 v2) (i : Fin 4),
      touchesBag v1 i ↔ touchesBag v2 i := by
    intro v1 v2 hr i
    simp only [touchesBag]
    constructor
    · rintro ⟨hU, u, hu, c, hrc, had⟩
      exact ⟨fun z hz => hU z (hr.trans hz), u, hu, c, hr.symm.trans hrc, had⟩
    · rintro ⟨hU, u, hu, c, hrc, had⟩
      exact ⟨fun z hz => hU z (hr.symm.trans hz), u, hu, c, hr.trans hrc, had⟩
  -- For any component touching u ∈ B i and w ∈ B j, the ONLY bags it can touch are i and j!
  have htb_only : ∀ {v c1 c2 : V2 G} {u w : S} {i j : Fin 4},
      u ∈ B i → w ∈ B j →
      (G.induce (V2 G)).Reachable v c1 → (G.induce (V2 G)).Reachable v c2 →
      G.Adj u.1.1 c1.1 → G.Adj w.1.1 c2.1 → u ≠ w →
      ∀ k : Fin 4, touchesBag v k → k = i ∨ k = j := by
    intro v c1 c2 u w i j hu hw hr1 hr2 ha1 ha2 huw k ⟨_, t, htB, c3, hr3, ha3⟩
    obtain ⟨_, _, e1, e2, _, _, _, _, _, _, _, hBdy, _, _⟩ :=
      bare_comp_endpoints hconn h2conn hmin2 hV3_two v
    have hmem : ∀ (c : V2 G) (x : V3 G), (G.induce (V2 G)).Reachable v c → G.Adj x.1 c.1 →
        x.1 = e1 ∨ x.1 = e2 := by
      intro c x hrc hxc
      have hm : (c.1, x.1) ∈ Finset.univ.filter (fun p : V × V => p.1 ∈ compOf v ∧ p.2 ∈ V3 G ∧ G.Adj p.1 p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c.2, hrc⟩, x.2, hxc.symm⟩
      rw [hBdy, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact Or.inl (congrArg Prod.snd h)
      · exact Or.inr (congrArg Prod.snd h)
    have hu_e := hmem c1 u.1 hr1 ha1
    have hw_e := hmem c2 w.1 hr2 ha2
    have ht_e := hmem c3 t.1 hr3 ha3
    have huw_v : u.1.1 ≠ w.1.1 := fun h => huw (Subtype.ext (Subtype.ext h))
    have ht_eq : t = u ∨ t = w := by
      rcases hu_e with hu1 | hu2 <;> rcases hw_e with hw1 | hw2
      · exact absurd (hu1.trans hw1.symm) huw_v
      · rcases ht_e with ht1 | ht2
        · exact Or.inl (Subtype.ext (Subtype.ext (ht1.trans hu1.symm)))
        · exact Or.inr (Subtype.ext (Subtype.ext (ht2.trans hw2.symm)))
      · rcases ht_e with ht1 | ht2
        · exact Or.inr (Subtype.ext (Subtype.ext (ht1.trans hw1.symm)))
        · exact Or.inl (Subtype.ext (Subtype.ext (ht2.trans hu2.symm)))
      · exact absurd (hu2.trans hw2.symm) huw_v
    rcases ht_eq with rfl | rfl
    · left; by_contra hki; exact Set.disjoint_left.mp (hdisj k i hki) htB hu
    · right; by_contra hkj; exact Set.disjoint_left.mp (hdisj k j hkj) htB hw
  -- Now define expanded bags on U!
  let B' : Fin 4 → Set U := fun i =>
    {x : U | (∃ u : S, u ∈ B i ∧ u.1.1 = x.1) ∨
      (∃ hx2 : x.1 ∈ V2 G, touchesBag ⟨x.1, hx2⟩ i ∧ ∀ k : Fin 4, touchesBag ⟨x.1, hx2⟩ k → i ≤ k)}
  have hB'ne : ∀ i : Fin 4, (B' i).Nonempty := by
    intro i; obtain ⟨u, hu⟩ := hne i
    exact ⟨⟨u.1.1, hSU u⟩, Or.inl ⟨u, hu, rfl⟩⟩
  refine ⟨B', hB'ne, ?_, ?_, ?_⟩
  · -- Disjointness
    intro i j hij
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases hx1 with ⟨u1, hu1, h1⟩ | ⟨hx2', hti, hmin_i⟩
    · rcases hx2 with ⟨u2, hu2, h2⟩ | ⟨hx2', _, _⟩
      · have heq : u1 = u2 := Subtype.ext (Subtype.ext (h1.trans h2.symm))
        exact Set.disjoint_left.mp (hdisj i j hij) hu1 (heq ▸ hu2)
      · have h3 : 3 ≤ (G.neighborSet x.1).ncard := h1 ▸ u1.1.2
        have h2 : (G.neighborSet x.1).ncard = 2 := hx2'
        omega
    · rcases hx2 with ⟨u2, _, h2⟩ | ⟨_, htj, hmin_j⟩
      · have h3 : 3 ≤ (G.neighborSet x.1).ncard := h2 ▸ u2.1.2
        have h2' : (G.neighborSet x.1).ncard = 2 := hx2'
        omega
      · exact hij (le_antisymm (hmin_i j htj) (hmin_j i hti))
  · -- Connectivity of each B' i in G.induce U!
    intro i
    have : Nonempty (B' i) := Set.nonempty_coe_sort.mpr (hB'ne i)
    -- Helper: two vertices of the same V2 component both in B' i are reachable in B' i!
    have hcomp_reach : ∀ {c1 c2 : V2 G} (hr : (G.induce (V2 G)).Reachable c1 c2)
        (hU1 : ∀ z : V2 G, (G.induce (V2 G)).Reachable c1 z → z.1 ∈ U)
        (hi1 : touchesBag c1 i ∧ ∀ k, touchesBag c1 k → i ≤ k),
        ((G.induce U).induce (B' i)).Reachable
          ⟨⟨c1.1, hU1 c1 (SimpleGraph.Reachable.refl _)⟩, Or.inr ⟨c1.2, hi1.1, hi1.2⟩⟩
          ⟨⟨c2.1, hU1 c2 hr⟩, Or.inr ⟨c2.2, (htb_congr hr i).mp hi1.1, fun k hk => hi1.2 k ((htb_congr hr k).mpr hk)⟩⟩ := by
      intro c1 c2 ⟨p⟩
      induction p with
      | nil => intro _ _; exact SimpleGraph.Reachable.refl _
      | @cons a a' b haa' q ih =>
        intro hU1 hi1
        have hr1 : (G.induce (V2 G)).Reachable a a' := SimpleGraph.Adj.reachable haa'
        have hstep : ((G.induce U).induce (B' i)).Adj
            ⟨⟨a.1, hU1 a (SimpleGraph.Reachable.refl _)⟩, Or.inr ⟨a.2, hi1.1, hi1.2⟩⟩
            ⟨⟨a'.1, hU1 a' hr1⟩, Or.inr ⟨a'.2, (htb_congr hr1 i).mp hi1.1, fun k hk => hi1.2 k ((htb_congr hr1 k).mpr hk)⟩⟩ := haa'
        have hrest := ih (fun z hz => hU1 z (hr1.trans hz))
          ⟨(htb_congr hr1 i).mp hi1.1, fun k hk => hi1.2 k ((htb_congr hr1 k).mpr hk)⟩
        exact (SimpleGraph.Adj.reachable hstep).trans hrest
    -- First show every two S-vertices u, w ∈ B i are reachable in B' i!
    have hS_reach : ∀ {a b : B i} (p : (M'.induce (B i)).Walk a b),
        ((G.induce U).induce (B' i)).Reachable
          ⟨⟨a.1.1.1, hSU a.1⟩, Or.inl ⟨a.1, a.2, rfl⟩⟩ ⟨⟨b.1.1.1, hSU b.1⟩, Or.inl ⟨b.1, b.2, rfl⟩⟩ := by
      intro a b p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a a' b haa' q ih =>
        have hstep : ((G.induce U).induce (B' i)).Reachable
            ⟨⟨a.1.1.1, hSU a.1⟩, Or.inl ⟨a.1, a.2, rfl⟩⟩
            ⟨⟨a'.1.1.1, hSU a'.1⟩, Or.inl ⟨a'.1, a'.2, rfl⟩⟩ := by
          rcases hroute a.1 a'.1 haa' with hadj_dir | ⟨c1, c2, hrc, hU1, ha1, ha'2⟩
          · exact SimpleGraph.Adj.reachable hadj_dir
          · have htb_i : touchesBag c1 i := ⟨hU1, a.1, a.2, c1, SimpleGraph.Reachable.refl _, ha1⟩
            have hmin_i : ∀ k, touchesBag c1 k → i ≤ k := by
              intro k hk
              have := htb_only a.2 a'.2 (SimpleGraph.Reachable.refl c1) hrc ha1 ha'2 (M'.ne_of_adj haa') k hk
              rcases this with rfl | rfl <;> exact le_rfl
            have hs1 : ((G.induce U).induce (B' i)).Adj
                ⟨⟨a.1.1.1, hSU a.1⟩, Or.inl ⟨a.1, a.2, rfl⟩⟩
                ⟨⟨c1.1, hU1 c1 (SimpleGraph.Reachable.refl _)⟩, Or.inr ⟨c1.2, htb_i, hmin_i⟩⟩ := ha1
            have hs2 : ((G.induce U).induce (B' i)).Adj
                ⟨⟨c2.1, hU1 c2 hrc⟩, Or.inr ⟨c2.2, (htb_congr hrc i).mp htb_i, fun k hk => hmin_i k ((htb_congr hrc k).mpr hk)⟩⟩
                ⟨⟨a'.1.1.1, hSU a'.1⟩, Or.inl ⟨a'.1, a'.2, rfl⟩⟩ := ha'2.symm
            exact ((SimpleGraph.Adj.reachable hs1).trans (hcomp_reach hrc hU1 ⟨htb_i, hmin_i⟩)).trans (SimpleGraph.Adj.reachable hs2)
        exact hstep.trans ih
    -- Every vertex of B' i is reachable from a fixed base u₀ ∈ B i!
    obtain ⟨u₀, hu₀⟩ := hne i
    have hto_base : ∀ x : B' i,
        ((G.induce U).induce (B' i)).Reachable ⟨⟨u₀.1.1, hSU u₀⟩, Or.inl ⟨u₀, hu₀, rfl⟩⟩ x := by
      intro x
      rcases x.2 with ⟨u, hu, hx_eq⟩ | ⟨hx2, hti, hmin_i⟩
      · have hx' : (⟨⟨u.1.1, hSU u⟩, Or.inl ⟨u, hu, rfl⟩⟩ : B' i) = x := by ext; exact hx_eq
        obtain ⟨p⟩ := (hconnB i).preconnected ⟨u₀, hu₀⟩ ⟨u, hu⟩
        exact hx' ▸ hS_reach p
      · obtain ⟨hUx, u, hu, c, hrc, hac⟩ := hti
        obtain ⟨p⟩ := (hconnB i).preconnected ⟨u₀, hu₀⟩ ⟨u, hu⟩
        have hr_u : ((G.induce U).induce (B' i)).Reachable
            ⟨⟨u₀.1.1, hSU u₀⟩, Or.inl ⟨u₀, hu₀, rfl⟩⟩ ⟨⟨u.1.1, hSU u⟩, Or.inl ⟨u, hu, rfl⟩⟩ := hS_reach p
        have hstep : ((G.induce U).induce (B' i)).Adj
            ⟨⟨u.1.1, hSU u⟩, Or.inl ⟨u, hu, rfl⟩⟩
            ⟨⟨c.1, hUx c hrc⟩, Or.inr ⟨c.2, (htb_congr hrc i).mp ⟨hUx, u, hu, c, hrc, hac⟩,
              fun k hk => hmin_i k ((htb_congr hrc k).mpr hk)⟩⟩ := hac
        have hr_cx := hcomp_reach hrc hUx ⟨⟨hUx, u, hu, c, hrc, hac⟩, hmin_i⟩
        have hx' : (⟨⟨x.1.1, hUx ⟨x.1.1, hx2⟩ (SimpleGraph.Reachable.refl _)⟩,
            Or.inr ⟨hx2, ⟨hUx, u, hu, c, hrc, hac⟩, hmin_i⟩⟩ : B' i) = x := by ext; rfl
        exact (hr_u.trans (SimpleGraph.Adj.reachable hstep)).trans
          (Eq.subst (motive := fun z => ((G.induce U).induce (B' i)).Reachable _ z) hx' hr_cx.symm)
    exact ⟨fun x y => (hto_base x).symm.trans (hto_base y)⟩
  · -- Adjacency between B' i and B' j (i ≠ j)!
    intro i j hij
    obtain ⟨u, hu, w, hw, huw⟩ := hadj i j hij
    rcases hroute u w huw with hdir | ⟨c1, c2, hrc, hU1, ha1, ha2⟩
    · exact ⟨⟨u.1.1, hSU u⟩, Or.inl ⟨u, hu, rfl⟩, ⟨w.1.1, hSU w⟩, Or.inl ⟨w, hw, rfl⟩, hdir⟩
    · have htb_i : touchesBag c1 i := ⟨hU1, u, hu, c1, SimpleGraph.Reachable.refl _, ha1⟩
      have htb_j : touchesBag c1 j := ⟨hU1, w, hw, c2, hrc, ha2⟩
      have honly := htb_only hu hw (SimpleGraph.Reachable.refl c1) hrc ha1 ha2 (M'.ne_of_adj huw)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · -- i < j: c1 and c2 are in B' i! Use edge c2 - w!
        have hmin_i : ∀ k, touchesBag c1 k → i ≤ k := fun k hk => by
          rcases honly k hk with rfl | rfl; exact le_rfl; exact hlt.le
        exact ⟨⟨c2.1, hU1 c2 hrc⟩,
          Or.inr ⟨c2.2, (htb_congr hrc i).mp htb_i, fun k hk => hmin_i k ((htb_congr hrc k).mpr hk)⟩,
          ⟨w.1.1, hSU w⟩, Or.inl ⟨w, hw, rfl⟩, ha2.symm⟩
      · -- j < i: c1 and c2 are in B' j! Use edge u - c1!
        have hmin_j : ∀ k, touchesBag c1 k → j ≤ k := fun k hk => by
          rcases honly k hk with rfl | rfl; exact hgt.le; exact le_rfl
        exact ⟨⟨u.1.1, hSU u⟩, Or.inl ⟨u, hu, rfl⟩,
          ⟨c1.1, hU1 c1 (SimpleGraph.Reachable.refl _)⟩, Or.inr ⟨c1.2, htb_j, hmin_j⟩, ha1⟩


/-- **Endgame 1 (Wheel contradiction):**
If `G - x` is connected and 2-regular and `3 ≤ deg_G(x)`, then `HasK4Minor G`. -/
private lemma hasK4Minor_of_card_cycle_deg_ge3 {V : Type} [Fintype V]
    {G : SimpleGraph V} {x : V}
    (hconn : (G.induce {u : V | u ≠ x}).Connected)
    (h2reg : ∀ u : {u : V | u ≠ x}, ((G.induce {u : V | u ≠ x}).neighborSet u).ncard = 2)
    (hdeg3 : 3 ≤ (G.neighborSet x).ncard) :
    HasK4Minor G := by
  let W := {u : V | u ≠ x}
  let C := G.induce {u : V | u ≠ x}
  have hneW : Nonempty W := hconn.nonempty
  have hdeg_C : ∀ v : W, 2 ≤ (C.neighborSet v).ncard := fun v => (h2reg v).ge
  obtain ⟨L, hL3, c, hc_inj, hc_adj⟩ := exists_cycle_of_min_deg_ge_two C hneW hdeg_C
  have hc_surj : Function.Surjective c := by
    intro y
    by_contra hy
    obtain ⟨p⟩ := hconn.preconnected (c ⟨0, by omega⟩) y
    obtain ⟨s, hs, t, ht, hst⟩ := walk_crosses_set (Set.range c) p ⟨⟨0, by omega⟩, rfl⟩ hy
    obtain ⟨i, rfl⟩ := hs
    let i_next : Fin L := ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
    let i_prev : Fin L := ⟨(i.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩
    have hnext_adj : C.Adj (c i) (c i_next) := hc_adj i
    have hprev_adj : C.Adj (c i) (c i_prev) := by
      have hmod : ((i.1 + L - 1) % L + 1) % L = i.1 := by
        have hi : i.1 < L := i.2
        have h1 : (i.1 + L - 1) % L + 1 = if i.1 = 0 then L else i.1 := by
          by_cases h0 : i.1 = 0
          · rw [if_pos h0, h0, Nat.zero_add, Nat.mod_eq_of_lt (show L - 1 < L by omega)]; omega
          · rw [if_neg h0]
            have : i.1 + L - 1 = (i.1 - 1) + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        rw [h1]; split_ifs with h0
        · rw [h0]; exact Nat.mod_self L
        · exact Nat.mod_eq_of_lt hi
      have hstep := hc_adj i_prev
      have heq : (⟨(i_prev.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := Fin.ext hmod
      exact (heq ▸ hstep).symm
    have hnp_ne : c i_next ≠ c i_prev := by
      intro h
      have heq : (i.1 + 1) % L = (i.1 + L - 1) % L := congrArg Fin.val (hc_inj h)
      have hi : i.1 < L := i.2
      by_cases h0 : i.1 = 0
      · rw [h0, Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at heq; omega
      · by_cases hl : i.1 + 1 = L
        · have h1 : (i.1 + 1) % L = 0 := by rw [hl]; exact Nat.mod_self L
          have h2 : (i.1 + L - 1) % L = i.1 - 1 := by
            have : i.1 + L - 1 = (i.1 - 1) + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at heq
          have h2 : (i.1 + L - 1) % L = i.1 - 1 := by
            have : i.1 + L - 1 = (i.1 - 1) + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
    have ht_ne_next : t ≠ c i_next := fun h => ht ⟨i_next, h.symm⟩
    have ht_ne_prev : t ≠ c i_prev := fun h => ht ⟨i_prev, h.symm⟩
    have hsub : ({t, c i_next, c i_prev} : Set W) ⊆ C.neighborSet (c i) := by
      rintro z (rfl | rfl | rfl); exact hst; exact hnext_adj; exact hprev_adj
    have hcard3 : ({t, c i_next, c i_prev} : Set W).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [ht_ne_next, ht_ne_prev]) (Set.toFinite _),
          Set.ncard_pair hnp_ne]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 : (C.neighborSet (c i)).ncard = 2 := h2reg (c i)
    omega
  let S_idx : Finset (Fin L) := Finset.univ.filter fun i => G.Adj x (c i).1
  have hS3 : 3 ≤ S_idx.card := by
    have hsub : G.neighborSet x ⊆ (S_idx.image (fun i : Fin L => (c i).1) : Set V) := by
      intro y hy
      have hyx : y ≠ x := (G.ne_of_adj hy).symm
      obtain ⟨i, hi⟩ := hc_surj ⟨y, hyx⟩
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, S_idx, Finset.mem_filter, Finset.mem_univ, true_and]
      have hci : (c i).1 = y := congrArg Subtype.val hi
      exact ⟨i, hci ▸ hy, hci⟩
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 : (S_idx.image (fun i : Fin L => (c i).1) : Set V).ncard ≤ S_idx.card := by
      rw [Set.ncard_coe_finset]; exact Finset.card_image_le
    omega
  obtain ⟨i1, hi1, i2, hi2, hi12⟩ := Finset.one_lt_card.mp (by omega : 1 < S_idx.card)
  have hrem : 0 < ((S_idx.erase i1).erase i2).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi12.symm, hi2⟩), Finset.card_erase_of_mem hi1]
    omega
  obtain ⟨i3, hi3_er⟩ := Finset.card_pos.mp hrem
  have hi32 : i3 ≠ i2 := (Finset.mem_erase.mp hi3_er).1
  have hi31 : i3 ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi3_er).2).1
  have hi3 : i3 ∈ S_idx := (Finset.mem_erase.mp (Finset.mem_erase.mp hi3_er).2).2
  have hex_ord : ∃ a b d : Fin L, a.1 < b.1 ∧ b.1 < d.1 ∧ a ∈ S_idx ∧ b ∈ S_idx ∧ d ∈ S_idx := by
    rcases lt_or_gt_of_ne (show i1.1 ≠ i2.1 from fun h => hi12 (Fin.ext h)) with h12 | h21
    · rcases lt_or_gt_of_ne (show i2.1 ≠ i3.1 from fun h => hi32 (Fin.ext h.symm)) with h23 | h32
      · exact ⟨i1, i2, i3, h12, h23, hi1, hi2, hi3⟩
      · rcases lt_or_gt_of_ne (show i1.1 ≠ i3.1 from fun h => hi31 (Fin.ext h.symm)) with h13 | h31
        · exact ⟨i1, i3, i2, h13, h32, hi1, hi3, hi2⟩
        · exact ⟨i3, i1, i2, h31, h12, hi3, hi1, hi2⟩
    · rcases lt_or_gt_of_ne (show i1.1 ≠ i3.1 from fun h => hi31 (Fin.ext h.symm)) with h13 | h31
      · exact ⟨i2, i1, i3, h21, h13, hi2, hi1, hi3⟩
      · rcases lt_or_gt_of_ne (show i2.1 ≠ i3.1 from fun h => hi32 (Fin.ext h.symm)) with h23 | h32
        · exact ⟨i2, i3, i1, h23, h31, hi2, hi3, hi1⟩
        · exact ⟨i3, i2, i1, h32, h21, hi3, hi2, hi1⟩
  obtain ⟨a, b, d, hab, hbd, haS, hbS, hdS⟩ := hex_ord
  have haL := a.2
  have hbL := b.2
  have hdL := d.2
  simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and] at haS hbS hdS
  let cV : Fin L → V := fun k => (c k).1
  have hcV_inj : Function.Injective cV := fun _ _ h => hc_inj (Subtype.ext h)
  have hcV_ne_x : ∀ k : Fin L, cV k ≠ x := fun k => (c k).2
  have hcV_adj : ∀ k : Fin L, G.Adj (cV k) (cV ⟨(k.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) := fun k => hc_adj k
  let B : Fin 4 → Set V := fun i =>
    match i with
    | 0 => {x}
    | 1 => {v : V | ∃ k : Fin L, a.1 ≤ k.1 ∧ k.1 ≤ b.1 - 1 ∧ cV k = v}
    | 2 => {v : V | ∃ k : Fin L, b.1 ≤ k.1 ∧ k.1 ≤ d.1 - 1 ∧ cV k = v}
    | 3 => {v : V | ∃ k : Fin L, (d.1 ≤ k.1 ∨ k.1 < a.1) ∧ cV k = v}
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact ⟨x, rfl⟩
    · exact ⟨cV a, a, le_rfl, by omega, rfl⟩
    · exact ⟨cV b, b, le_rfl, by omega, rfl⟩
    · exact ⟨cV d, d, Or.inl le_rfl, rfl⟩
  · intro i j hij; rw [Set.disjoint_left]; intro v hv1 hv2
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · obtain ⟨k, _, _, hk⟩ := hv2; exact hcV_ne_x k (hk.trans hv1)
    · obtain ⟨k, _, _, hk⟩ := hv2; exact hcV_ne_x k (hk.trans hv1)
    · obtain ⟨k, _, hk⟩ := hv2; exact hcV_ne_x k (hk.trans hv1)
    · obtain ⟨k, _, _, hk⟩ := hv1; exact hcV_ne_x k (hk.trans hv2)
    · exact hij rfl
    · obtain ⟨k1, h1a, h1b, hk1⟩ := hv1; obtain ⟨k2, h2b, h2d, hk2⟩ := hv2
      have : k1.1 = k2.1 := congrArg Fin.val (hcV_inj (hk1.trans hk2.symm)); omega
    · obtain ⟨k1, h1a, h1b, hk1⟩ := hv1; obtain ⟨k2, h2, hk2⟩ := hv2
      have : k1.1 = k2.1 := congrArg Fin.val (hcV_inj (hk1.trans hk2.symm)); omega
    · obtain ⟨k, _, _, hk⟩ := hv1; exact hcV_ne_x k (hk.trans hv2)
    · obtain ⟨k1, h1b, h1d, hk1⟩ := hv1; obtain ⟨k2, h2a, h2b, hk2⟩ := hv2
      have : k1.1 = k2.1 := congrArg Fin.val (hcV_inj (hk1.trans hk2.symm)); omega
    · exact hij rfl
    · obtain ⟨k1, h1b, h1d, hk1⟩ := hv1; obtain ⟨k2, h2, hk2⟩ := hv2
      have : k1.1 = k2.1 := congrArg Fin.val (hcV_inj (hk1.trans hk2.symm)); omega
    · obtain ⟨k, _, hk⟩ := hv1; exact hcV_ne_x k (hk.trans hv2)
    · obtain ⟨k1, h1, hk1⟩ := hv1; obtain ⟨k2, h2a, h2b, hk2⟩ := hv2
      have : k1.1 = k2.1 := congrArg Fin.val (hcV_inj (hk1.trans hk2.symm)); omega
    · obtain ⟨k1, h1, hk1⟩ := hv1; obtain ⟨k2, h2b, h2d, hk2⟩ := hv2
      have : k1.1 = k2.1 := congrArg Fin.val (hcV_inj (hk1.trans hk2.symm)); omega
    · exact hij rfl
  · intro i; fin_cases i
    · have : Nonempty (B 0) := ⟨⟨x, rfl⟩⟩
      exact ⟨fun u v => by have : u = v := Subtype.ext (u.2.trans v.2.symm); rw [this]⟩
    · exact cycle_arc_connected hL3 cV hcV_adj a.1 (b.1 - 1) (by omega) (by omega)
    · exact cycle_arc_connected hL3 cV hcV_adj b.1 (d.1 - 1) (by omega) (by omega)
    · have hd_in : cV d ∈ B 3 := ⟨d, Or.inl le_rfl, rfl⟩
      have : Nonempty (B 3) := ⟨⟨cV d, hd_in⟩⟩
      have hhi : (G.induce {v : V | ∃ k : Fin L, d.1 ≤ k.1 ∧ k.1 ≤ L - 1 ∧ cV k = v}).Connected :=
        cycle_arc_connected hL3 cV hcV_adj d.1 (L - 1) (by omega) (by omega)
      have hlast_in : cV ⟨L - 1, by omega⟩ ∈ B 3 :=
        ⟨⟨L - 1, by omega⟩, Or.inl (by dsimp only; omega), rfl⟩
      let embHi : (G.induce {v : V | ∃ k : Fin L, d.1 ≤ k.1 ∧ k.1 ≤ L - 1 ∧ cV k = v}) →g (G.induce (B 3)) :=
        ⟨fun t => ⟨t.1, by obtain ⟨k, hk1, _, hk⟩ := t.2; exact ⟨k, Or.inl hk1, hk⟩⟩, fun h => h⟩
      have hto_last : ∀ u : B 3, (G.induce (B 3)).Reachable u ⟨cV ⟨L - 1, by omega⟩, hlast_in⟩ := by
        intro ⟨u, ku, hku, hcu⟩
        subst hcu
        rcases hku with hge | hlt
        · obtain ⟨p⟩ := hhi.preconnected ⟨cV ku, ku, hge, by omega, rfl⟩
            ⟨cV ⟨L - 1, by omega⟩, ⟨L - 1, by omega⟩, by dsimp only; omega, le_rfl, rfl⟩
          exact ⟨p.map embHi⟩
        · have hlo : (G.induce {v : V | ∃ k : Fin L, 0 ≤ k.1 ∧ k.1 ≤ a.1 - 1 ∧ cV k = v}).Connected :=
            cycle_arc_connected hL3 cV hcV_adj 0 (a.1 - 1) (by omega) (by omega)
          let embLo : (G.induce {v : V | ∃ k : Fin L, 0 ≤ k.1 ∧ k.1 ≤ a.1 - 1 ∧ cV k = v}) →g (G.induce (B 3)) :=
            ⟨fun t => ⟨t.1, by obtain ⟨k, _, hk2, hk⟩ := t.2; exact ⟨k, Or.inr (by omega), hk⟩⟩, fun h => h⟩
          obtain ⟨p⟩ := hlo.preconnected ⟨cV ku, ku, Nat.zero_le _, by omega, rfl⟩
            ⟨cV ⟨0, by omega⟩, ⟨0, by omega⟩, le_rfl, by dsimp only; omega, rfl⟩
          have r1 : (G.induce (B 3)).Reachable ⟨cV ku, ku, Or.inr hlt, rfl⟩
              ⟨cV ⟨0, by omega⟩, ⟨0, by omega⟩, Or.inr (by dsimp only; omega), rfl⟩ := ⟨p.map embLo⟩
          have hadjL0 : G.Adj (cV ⟨L - 1, by omega⟩) (cV ⟨0, by omega⟩) := by
            have h := hcV_adj ⟨L - 1, by omega⟩
            have hm : (L - 1 + 1) % L = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
            have heq : (⟨(L - 1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ := Fin.ext hm
            exact heq ▸ h
          exact r1.trans (SimpleGraph.Adj.reachable hadjL0.symm)
      exact ⟨fun u v => (hto_last u).trans (hto_last v).symm⟩
  · intro i j hij
    have h12 : G.Adj (cV ⟨b.1 - 1, by omega⟩) (cV b) := by
      have hmod : ((b.1 - 1) + 1) % L = b.1 := by
        have : b.1 - 1 + 1 = b.1 := by omega
        rw [this]; exact Nat.mod_eq_of_lt b.2
      have h := hcV_adj ⟨b.1 - 1, by omega⟩
      have heq : (⟨((b.1 - 1) + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = b := Fin.ext hmod
      exact Eq.subst (motive := fun z => G.Adj (cV ⟨b.1 - 1, by omega⟩) (cV z)) heq h
    have h23 : G.Adj (cV ⟨d.1 - 1, by omega⟩) (cV d) := by
      have hmod : ((d.1 - 1) + 1) % L = d.1 := by
        have : d.1 - 1 + 1 = d.1 := by omega
        rw [this]; exact Nat.mod_eq_of_lt d.2
      have h := hcV_adj ⟨d.1 - 1, by omega⟩
      have heq : (⟨((d.1 - 1) + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = d := Fin.ext hmod
      exact Eq.subst (motive := fun z => G.Adj (cV ⟨d.1 - 1, by omega⟩) (cV z)) heq h
    have h31 : ∃ u ∈ B 3, G.Adj u (cV a) := by
      by_cases ha0 : a.1 = 0
      · refine ⟨cV ⟨L - 1, by omega⟩, ⟨⟨L - 1, by omega⟩, Or.inl (by dsimp only; omega), rfl⟩, ?_⟩
        have hmod : (L - 1 + 1) % L = a.1 := by
          have : L - 1 + 1 = L := by omega
          rw [this, ha0]; exact Nat.mod_self L
        have h := hcV_adj ⟨L - 1, by omega⟩
        have heq : (⟨(L - 1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = a := Fin.ext hmod
        exact Eq.subst (motive := fun z => G.Adj (cV ⟨L - 1, by omega⟩) (cV z)) heq h
      · refine ⟨cV ⟨a.1 - 1, by omega⟩, ⟨⟨a.1 - 1, by omega⟩, Or.inr (by dsimp only; omega), rfl⟩, ?_⟩
        have hmod : (a.1 - 1 + 1) % L = a.1 := by
          have : a.1 - 1 + 1 = a.1 := by omega
          rw [this]; exact Nat.mod_eq_of_lt a.2
        have h := hcV_adj ⟨a.1 - 1, by omega⟩
        have heq : (⟨(a.1 - 1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = a := Fin.ext hmod
        exact Eq.subst (motive := fun z => G.Adj (cV ⟨a.1 - 1, by omega⟩) (cV z)) heq h
    obtain ⟨u31, hu31B, hu31A⟩ := h31
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨x, rfl, cV a, ⟨a, le_rfl, by omega, rfl⟩, haS⟩
    · exact ⟨x, rfl, cV b, ⟨b, le_rfl, by omega, rfl⟩, hbS⟩
    · exact ⟨x, rfl, cV d, ⟨d, Or.inl le_rfl, rfl⟩, hdS⟩
    · exact ⟨cV a, ⟨a, le_rfl, by omega, rfl⟩, x, rfl, haS.symm⟩
    · exact absurd rfl hij
    · exact ⟨cV ⟨b.1 - 1, by omega⟩, ⟨⟨b.1 - 1, by omega⟩, by dsimp only; omega, le_rfl, rfl⟩,
        cV b, ⟨b, le_rfl, by omega, rfl⟩, h12⟩
    · exact ⟨cV a, ⟨a, le_rfl, by omega, rfl⟩, u31, hu31B, hu31A.symm⟩
    · exact ⟨cV b, ⟨b, le_rfl, by omega, rfl⟩, x, rfl, hbS.symm⟩
    · exact ⟨cV b, ⟨b, le_rfl, by omega, rfl⟩,
        cV ⟨b.1 - 1, by omega⟩, ⟨⟨b.1 - 1, by omega⟩, by dsimp only; omega, le_rfl, rfl⟩, h12.symm⟩
    · exact absurd rfl hij
    · exact ⟨cV ⟨d.1 - 1, by omega⟩, ⟨⟨d.1 - 1, by omega⟩, by dsimp only; omega, le_rfl, rfl⟩,
        cV d, ⟨d, Or.inl le_rfl, rfl⟩, h23⟩
    · exact ⟨cV d, ⟨d, Or.inl le_rfl, rfl⟩, x, rfl, hdS.symm⟩
    · exact ⟨u31, hu31B, cV a, ⟨a, le_rfl, by omega, rfl⟩, hu31A⟩
    · exact ⟨cV d, ⟨d, Or.inl le_rfl, rfl⟩,
        cV ⟨d.1 - 1, by omega⟩, ⟨⟨d.1 - 1, by omega⟩, by dsimp only; omega, le_rfl, rfl⟩, h23.symm⟩
    · exact absurd rfl hij

/-- Non-bridge edge count of a finite graph (an isomorphism invariant). -/
private noncomputable def nonBridgeCount {W : Type} [Fintype W] (G : SimpleGraph W) : ℕ :=
  (G.edgeFinset.filter fun e => ¬ G.IsBridge e).card

private lemma isBridge_map_iso {W1 W2 : Type} {G1 : SimpleGraph W1} {G2 : SimpleGraph W2}
    (e : G1 ≃g G2) (x : Sym2 W1) :
    G1.IsBridge x ↔ G2.IsBridge (Sym2.map e x) := by
  induction x using Sym2.ind with
  | _ a b =>
    simp only [Sym2.map_mk, SimpleGraph.isBridge_iff]
    constructor
    · intro hnr ⟨p⟩
      apply hnr
      let hom : (G2.deleteEdges {s(e a, e b)}) →g (G1.deleteEdges {s(a, b)}) :=
        { toFun := e.symm
          map_rel' := by
            intro u v huv
            rw [SimpleGraph.deleteEdges_adj] at huv ⊢
            refine ⟨e.symm.map_rel_iff.mpr huv.1, fun hmem => huv.2 ?_⟩
            rw [Set.mem_singleton_iff] at hmem ⊢
            have hmap := congrArg (Sym2.map e) hmem
            simp only [Sym2.map_mk, RelIso.apply_symm_apply] at hmap
            exact hmap }
      have hr : (G1.deleteEdges {s(a, b)}).Reachable (e.symm (e a)) (e.symm (e b)) := ⟨p.map hom⟩
      simpa using hr
    · intro hnr ⟨p⟩
      apply hnr
      let hom : (G1.deleteEdges {s(a, b)}) →g (G2.deleteEdges {s(e a, e b)}) :=
        { toFun := e
          map_rel' := by
            intro u v huv
            rw [SimpleGraph.deleteEdges_adj] at huv ⊢
            refine ⟨e.map_rel_iff.mpr huv.1, fun hmem => huv.2 ?_⟩
            rw [Set.mem_singleton_iff] at hmem ⊢
            exact Sym2.map.injective e.injective (by simpa using hmem) }
      exact ⟨p.map hom⟩

private lemma nonBridgeCount_iso {W1 W2 : Type} [Fintype W1] [Fintype W2]
    {G1 : SimpleGraph W1} {G2 : SimpleGraph W2} (e : G1 ≃g G2) :
    nonBridgeCount G1 = nonBridgeCount G2 := by
  unfold nonBridgeCount
  refine Finset.card_bij (fun x _ => Sym2.map e x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hx ⊢
    refine ⟨?_, fun hbr => hx.2 ((isBridge_map_iso e x).mpr hbr)⟩
    induction x using Sym2.ind with
    | _ a b => exact e.map_rel_iff.mpr hx.1
  · intro x1 _ x2 _ heq
    exact Sym2.map.injective e.injective heq
  · intro y hy
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hy
    refine ⟨Sym2.map e.symm y, ?_, by rw [Sym2.map_map]; simp⟩
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    refine ⟨?_, fun hbr => hy.2 ?_⟩
    · induction y using Sym2.ind with
      | _ a b => exact e.symm.map_rel_iff.mpr hy.1
    · have h1 := (isBridge_map_iso e (Sym2.map e.symm y)).mp hbr
      rw [Sym2.map_map] at h1; simpa using h1

/-- `phi3 G`: sum over degree-3 vertices `v` of `nonBridgeCount (G - v)`. -/
private noncomputable def phi3 {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∑ v ∈ Finset.univ.filter (fun v : V => (G.neighborSet v).ncard = 3),
    nonBridgeCount (G.induce {u : V | u ≠ v})

private lemma phi3_eq_of_sameDeck {V : Type} [Fintype V] (hV : 3 ≤ Fintype.card V)
    {G H : SimpleGraph V} (σ : V ≃ V)
    (hσ : ∀ v : V, Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ σ v}))) :
    phi3 G = phi3 H := by
  have hdeg := deg_eq hV σ hσ
  unfold phi3
  refine Finset.sum_bij (fun v _ => σ v) ?_ ?_ ?_ ?_
  · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [← hdeg v]; exact hv
  · intro v1 _ v2 _ h; exact σ.injective h
  · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨σ.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply w⟩
    have := hdeg (σ.symm w); rw [σ.apply_symm_apply] at this; exact this.trans hw
  · intro v _; exact nonBridgeCount_iso (hσ v).some

/-- Criterion for `G.IsBridge s(a, b)`: if `a ∈ S`, `b ∉ S`, and every edge between `S` and `Sᶜ`
equals `s(a, b)`, then `G.IsBridge s(a, b)`. -/
private lemma isBridge_of_unique_cut_edge {W : Type} {G : SimpleGraph W}
    {a b : W} (S : Set W) (ha : a ∈ S) (hb : b ∉ S)
    (huniq : ∀ u ∈ S, ∀ v, v ∉ S → G.Adj u v → u = a ∧ v = b) :
    G.IsBridge s(a, b) := by
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  obtain ⟨u, huS, v, hvS, huv⟩ := walk_crosses_set S p ha hb
  rw [SimpleGraph.deleteEdges_adj] at huv
  have ⟨hua, hvb⟩ := huniq u huS v hvS huv.1
  exact huv.2 (by rw [hua, hvb]; exact Set.mem_singleton _)

/-- Criterion for `¬ G.IsBridge s(a, b)`: if `a` and `b` are reachable in `G.deleteEdges {s(a, b)}`. -/
private lemma not_isBridge_of_alt_path {W : Type} {G : SimpleGraph W}
    {a b : W} (hr : (G.deleteEdges {s(a, b)}).Reachable a b) :
    ¬ G.IsBridge s(a, b) := by
  rw [SimpleGraph.isBridge_iff]; intro h; exact h hr


/-- In a finite connected graph with `|E| + 1 = |V|` (a tree), every edge is a bridge. -/
private lemma tree_all_bridges {W : Type} [Fintype W] {T : SimpleGraph W}
    (hconn : T.Connected) (hcard : T.edgeSet.ncard + 1 = Fintype.card W)
    {a b : W} (hab : T.Adj a b) :
    ¬ (T.deleteEdges {s(a, b)}).Reachable a b := by
  intro hr
  let T' := T.deleteEdges {s(a, b)}
  have hT'conn : T'.Connected := by
    have : Nonempty W := hconn.nonempty
    have hstep : ∀ x y : W, T.Adj x y → T'.Reachable x y := by
      intro x y hxy
      by_cases heq : s(x, y) = s(a, b)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hr
        · exact hr.symm
      · exact SimpleGraph.Adj.reachable (by rw [SimpleGraph.deleteEdges_adj]; exact ⟨hxy, by simpa using heq⟩)
    refine ⟨fun x y => ?_⟩
    obtain ⟨p⟩ := hconn.preconnected x y
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u v w huv q ih => exact (hstep u v huv).trans ih
  have hge := card_edgeSet_ge_card_sub_one T' hT'conn
  have hmem : s(a, b) ∈ T.edgeSet := hab
  have hdiff : T'.edgeSet.ncard + 1 = T.edgeSet.ncard := by
    have hEq : T'.edgeSet = T.edgeSet \ {s(a, b)} := by
      ext e; induction e using Sym2.ind with
      | _ u v => simp [T']
    rw [hEq]
    exact Set.ncard_sdiff_singleton_add_one hmem (Set.toFinite _)
  omega

/-- Any walk in `G` either avoids `s(a, b)` or reaches `a` or `b` before using `s(a, b)`. -/
private lemma walk_avoids_or_hits {W : Type} {G : SimpleGraph W} {a b x y : W}
    (p : G.Walk x y) :
    (G.deleteEdges {s(a, b)}).Reachable x y ∨
    (G.deleteEdges {s(a, b)}).Reachable x a ∨
    (G.deleteEdges {s(a, b)}).Reachable x b := by
  induction p with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons u v w huv q ih =>
    by_cases heq : s(u, v) = s(a, b)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl (SimpleGraph.Reachable.refl _))
      · exact Or.inr (Or.inr (SimpleGraph.Reachable.refl _))
    · have hadj : (G.deleteEdges {s(a, b)}).Adj u v := by
        rw [SimpleGraph.deleteEdges_adj]; exact ⟨huv, by simpa using heq⟩
      rcases ih with h | h | h
      · exact Or.inl ((SimpleGraph.Adj.reachable hadj).trans h)
      · exact Or.inr (Or.inl ((SimpleGraph.Adj.reachable hadj).trans h))
      · exact Or.inr (Or.inr ((SimpleGraph.Adj.reachable hadj).trans h))

/-- Uniqueness of the two boundary edges of a `V2` component. -/
private lemma v2_comp_bdy_endpoints {V : Type} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (h2conn : ∀ c : V, (G.induce {x : V | x ≠ c}).Connected)
    (hmin2 : ∀ v : V, 2 ≤ (G.neighborSet v).ncard)
    (hV3_two : ∃ a b : V, a ≠ b ∧ a ∈ V3 G ∧ b ∈ V3 G)
    {c1 c2 : V2 G} {u w : V3 G}
    (hr : (G.induce (V2 G)).Reachable c1 c2) (h1 : G.Adj u.1 c1.1) (h2 : G.Adj w.1 c2.1) (huw : u ≠ w)
    {c : V2 G} {x : V3 G} (hrc : (G.induce (V2 G)).Reachable c1 c) (hxc : G.Adj x.1 c.1) :
    (c = c1 ∧ x = u) ∨ (c = c2 ∧ x = w) := by
  obtain ⟨d1, d2, e1, e2, _, _, _, _, _, _, _, hBdy, _, _⟩ :=
    bare_comp_endpoints hconn h2conn hmin2 hV3_two c1
  have hm1 : (c1.1, u.1) ∈ ({(d1, e1), (d2, e2)} : Finset (V × V)) := by
    rw [← hBdy]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c1.2, SimpleGraph.Reachable.refl _⟩, u.2, h1.symm⟩
  have hm2 : (c2.1, w.1) ∈ ({(d1, e1), (d2, e2)} : Finset (V × V)) := by
    rw [← hBdy]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c2.2, hr⟩, w.2, h2.symm⟩
  have hmx : (c.1, x.1) ∈ ({(d1, e1), (d2, e2)} : Finset (V × V)) := by
    rw [← hBdy]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c.2, hrc⟩, x.2, hxc.symm⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hmx
  have huw_v : u.1 ≠ w.1 := fun h => huw (Subtype.ext h)
  rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
  · exact absurd ((congrArg Prod.snd h11).trans (congrArg Prod.snd h21).symm) huw_v
  · rcases hmx with hx1 | hx2
    · have hEq := hx1.trans h11.symm
      exact Or.inl ⟨Subtype.ext (congrArg Prod.fst hEq), Subtype.ext (congrArg Prod.snd hEq)⟩
    · have hEq := hx2.trans h22.symm
      exact Or.inr ⟨Subtype.ext (congrArg Prod.fst hEq), Subtype.ext (congrArg Prod.snd hEq)⟩
  · rcases hmx with hx1 | hx2
    · have hEq := hx1.trans h21.symm
      exact Or.inr ⟨Subtype.ext (congrArg Prod.fst hEq), Subtype.ext (congrArg Prod.snd hEq)⟩
    · have hEq := hx2.trans h12.symm
      exact Or.inl ⟨Subtype.ext (congrArg Prod.fst hEq), Subtype.ext (congrArg Prod.snd hEq)⟩
  · exact absurd ((congrArg Prod.snd h12).trans (congrArg Prod.snd h22).symm) huw_v

/-- Every incident edge `(x, z)` from `x ∈ V3 G` leads to a unique opposite `V3` endpoint `y ≠ x`. -/
private lemma bare_exit_of_adj {V : Type} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (h2conn : ∀ c : V, (G.induce {x : V | x ≠ c}).Connected)
    (hmin2 : ∀ v : V, 2 ≤ (G.neighborSet v).ncard)
    (hV3_two : ∃ a b : V, a ≠ b ∧ a ∈ V3 G ∧ b ∈ V3 G)
    (x : V3 G) (z : V) (hxz : G.Adj x.1 z) :
    ∃ (y : V3 G), y ≠ x ∧ (homeoGraph G).Adj x y ∧
      ((z = y.1 ∧ G.Adj x.1 y.1) ∨
       (∃ (hz2 : z ∈ V2 G) (c2 : V2 G),
         (G.induce (V2 G)).Reachable ⟨z, hz2⟩ c2 ∧ G.Adj y.1 c2.1 ∧
         ∀ (c : V2 G) (t : V3 G), (G.induce (V2 G)).Reachable ⟨z, hz2⟩ c → G.Adj t.1 c.1 →
           (c = ⟨z, hz2⟩ ∧ t = x) ∨ (c = c2 ∧ t = y))) := by
  by_cases hz3 : z ∈ V3 G
  · refine ⟨⟨z, hz3⟩, fun h => G.ne_of_adj hxz (congrArg Subtype.val h).symm,
      ⟨fun h => G.ne_of_adj hxz (congrArg Subtype.val h), Or.inl hxz⟩, Or.inl ⟨rfl, hxz⟩⟩
  · have hz2 : z ∈ V2 G := by
      have := hmin2 z; change ¬ (3 ≤ (G.neighborSet z).ncard) at hz3
      change (G.neighborSet z).ncard = 2; omega
    obtain ⟨d1, d2, e1, e2, he12, hd1, hd2, he1, he2, hde1, hde2, hBdy, _, _⟩ :=
      bare_comp_endpoints hconn h2conn hmin2 hV3_two ⟨z, hz2⟩
    have hm : (z, x.1) ∈ ({(d1, e1), (d2, e2)} : Finset (V × V)) := by
      rw [← hBdy]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hz2, SimpleGraph.Reachable.refl _⟩, x.2, hxz.symm⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2
    · have hxe1 : x.1 = e1 := congrArg Prod.snd h1
      have hne : (⟨e2, he2⟩ : V3 G) ≠ x := fun h => he12 (hxe1.symm.trans (congrArg Subtype.val h).symm)
      refine ⟨⟨e2, he2⟩, hne, ⟨hne.symm, Or.inr ⟨⟨z, hz2⟩, ⟨d2, hd2.1⟩, hd2.2, hxz, hde2.symm⟩⟩,
        Or.inr ⟨hz2, ⟨d2, hd2.1⟩, hd2.2, hde2.symm, fun c t hrc htc =>
          v2_comp_bdy_endpoints hconn h2conn hmin2 hV3_two hd2.2 hxz hde2.symm hne.symm hrc htc⟩⟩
    · have hxe2 : x.1 = e2 := congrArg Prod.snd h2
      have hne : (⟨e1, he1⟩ : V3 G) ≠ x := fun h => he12 ((congrArg Subtype.val h).trans hxe2)
      refine ⟨⟨e1, he1⟩, hne, ⟨hne.symm, Or.inr ⟨⟨z, hz2⟩, ⟨d1, hd1.1⟩, hd1.2, hxz, hde1.symm⟩⟩,
        Or.inr ⟨hz2, ⟨d1, hd1.1⟩, hd1.2, hde1.symm, fun c t hrc htc =>
          v2_comp_bdy_endpoints hconn h2conn hmin2 hV3_two hd1.2 hxz hde1.symm hne.symm hrc htc⟩⟩

/-- Full structural analysis of `M := homeoGraph H` for a vertex-minimal K4-minor graph `H` with `δ(H) = 2`. -/
private lemma homeo_H_structure {V : Type} [Fintype V]
    {H : SimpleGraph V}
    (hHK4 : HasK4Minor H)
    (hHmin : ∀ c : V, ¬ HasK4Minor (H.induce {u : V | u ≠ c}))
    (hHconn : H.Connected)
    (hH2conn : ∀ c : V, (H.induce {u : V | u ≠ c}).Connected)
    (hHmin2 : ∀ v : V, 2 ≤ (H.neighborSet v).ncard)
    (hHv2 : ∃ v : V, (H.neighborSet v).ncard = 2) :
    let M := homeoGraph H
    4 ≤ Fintype.card (V3 H) ∧
    (∃ a b : V, a ≠ b ∧ a ∈ V3 H ∧ b ∈ V3 H) ∧
    (∀ a b : V3 H, (M.induce {x : V3 H | x ≠ a ∧ x ≠ b}).Connected) ∧
    (∀ x : V3 H, (M.neighborSet x).ncard = (H.neighborSet x.1).ncard) ∧
    ((∀ x : V3 H, (M.neighborSet x).ncard = 3) ∨
     (∃ h : V3 H, 4 ≤ (M.neighborSet h).ncard ∧
       (∀ v : V3 H, v ≠ h → M.Adj h v) ∧
       (M.induce {x : V3 H | x ≠ h}).Connected ∧
       (∀ x : {x : V3 H | x ≠ h}, ((M.induce {x : V3 H | x ≠ h}).neighborSet x).ncard = 2) ∧
       (∀ r : V3 H, r ≠ h → HasK4Minor ({
         Adj := fun a b : V3 H => M.Adj a b ∧ ¬ ((a = h ∧ b = r) ∨ (a = r ∧ b = h))
         symm := ⟨fun _ _ ⟨hab, hnr⟩ => ⟨hab.symm, fun hp => hnr (hp.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩))⟩⟩
         loopless := ⟨fun _ ⟨ha, _⟩ => M.loopless.irrefl _ ha⟩ } : SimpleGraph (V3 H))))) := by
  intro M
  -- 1. 4 ≤ |V3 H| from bag_has_v3!
  obtain ⟨BH, hBHne, hBHdisj, hBHconn, hBHadj⟩ := hHK4
  have hB3 : ∀ i : Fin 4, ∃ x ∈ BH i, x ∈ V3 H := fun i => bag_has_v3 hBHne hBHdisj hBHconn hBHadj i
  choose fV hfB hf3 using hB3
  have hf_inj : Function.Injective (fun i : Fin 4 => (⟨fV i, hf3 i⟩ : V3 H)) := by
    intro i j heq; by_contra hij
    exact Set.disjoint_left.mp (hBHdisj i j hij) (hfB i)
      (Eq.subst (motive := fun z => z ∈ BH j) (congrArg Subtype.val heq).symm (hfB j))
  have hV3_4 : 4 ≤ Fintype.card (V3 H) := by
    have := Fintype.card_le_of_injective _ hf_inj
    simpa using this
  have hV3_two : ∃ a b : V, a ≠ b ∧ a ∈ V3 H ∧ b ∈ V3 H :=
    ⟨fV 0, fV 1, fun h => Set.disjoint_left.mp (hBHdisj 0 1 (by decide)) (hfB 0) (h ▸ hfB 1), hf3 0, hf3 1⟩
  have hMK4 : HasK4Minor M := hasK4Minor_homeo_of hHconn hH2conn hHmin2 ⟨BH, hBHne, hBHdisj, hBHconn, hBHadj⟩
  -- 2. M is vertex-minimal K4-minor!
  have hMmin : ∀ x : V3 H, ¬ HasK4Minor (M.induce {y : V3 H | y ≠ x}) := by
    intro x hK4x
    apply hHmin x.1
    refine lift_k4_from_subhomeo hHconn hH2conn hHmin2 hV3_two
      (U := {v : V | v ≠ x.1}) (S := {y : V3 H | y ≠ x})
      (fun s h => s.2 (Subtype.ext h)) (M.induce {y : V3 H | y ≠ x}) ?_ hK4x
    intro u w huw
    rcases huw.2 with hdir | ⟨c1, c2, hr, h1, h2⟩
    · exact Or.inl hdir
    · refine Or.inr ⟨c1, c2, hr, fun z _ hz => ?_, h1, h2⟩
      have h2' : (H.neighborSet z.1).ncard = 2 := z.2
      have h3' : 3 ≤ (H.neighborSet x.1).ncard := x.2
      rw [hz] at h2'; omega
  -- Helper: given a V2 component C₀ with endpoints {u, w}, any K4 minor of M' ≤ M that avoids using C₀ lifts to H - v₀!
  have hlift_avoid : ∀ (v₀ : V2 H) (u w : V3 H) (huw : u ≠ w)
      (c1 c2 : V2 H) (hr1 : (H.induce (V2 H)).Reachable v₀ c1) (hr2 : (H.induce (V2 H)).Reachable v₀ c2)
      (ha1 : H.Adj u.1 c1.1) (ha2 : H.Adj w.1 c2.1)
      (M' : SimpleGraph (V3 H))
      (hroute_uw : ∀ a b : V3 H, M'.Adj a b →
        ((a = u ∧ b = w) ∨ (a = w ∧ b = u)) →
        H.Adj a.1 b.1 ∨ ∃ (d1 d2 : V2 H), (H.induce (V2 H)).Reachable d1 d2 ∧
          ¬ (H.induce (V2 H)).Reachable v₀ d1 ∧ H.Adj a.1 d1.1 ∧ H.Adj b.1 d2.1)
      (hleM : M' ≤ M),
      ¬ HasK4Minor M' := by
    intro v₀ u w huw c1 c2 hr1 hr2 ha1 ha2 M' hroute_uw hleM hK4'
    apply hHmin v₀.1
    let eUniv : M' ≃g M'.induce (Set.univ : Set (V3 H)) :=
      { toFun := fun x => ⟨x, trivial⟩, invFun := fun x => x.1,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
    refine lift_k4_from_subhomeo hHconn hH2conn hHmin2 hV3_two
      (U := {x : V | x ≠ v₀.1}) (S := (Set.univ : Set (V3 H)))
      (fun s h => by have h3 : 3 ≤ (H.neighborSet s.1.1).ncard := s.1.2; have h2 : (H.neighborSet v₀.1).ncard = 2 := v₀.2; rw [h] at h3; omega)
      (M'.induce Set.univ) ?_ (hasK4Minor_of_iso eUniv hK4')
    intro a b hab
    by_cases heq : (a.1 = u ∧ b.1 = w) ∨ (a.1 = w ∧ b.1 = u)
    · rcases hroute_uw a.1 b.1 hab heq with hdir | ⟨d1, d2, hrd, hnotv, hd1, hd2⟩
      · exact Or.inl hdir
      · refine Or.inr ⟨d1, d2, hrd, fun z hrz hz => ?_, hd1, hd2⟩
        have hzv : z = v₀ := Subtype.ext hz
        exact hnotv (hzv ▸ hrz.symm)
    · rcases (hleM hab).2 with hdir | ⟨d1, d2, hrd, hd1, hd2⟩
      · exact Or.inl hdir
      · refine Or.inr ⟨d1, d2, hrd, fun z hrz hz => ?_, hd1, hd2⟩
        have hv_d1 : (H.induce (V2 H)).Reachable v₀ d1 :=
          (Subtype.ext hz.symm ▸ hrz.symm : (H.induce (V2 H)).Reachable v₀ d1)
        have hv_d2 : (H.induce (V2 H)).Reachable v₀ d2 := hv_d1.trans hrd
        have h_a := v2_comp_bdy_endpoints hHconn hH2conn hHmin2 hV3_two (hr1.symm.trans hr2) ha1 ha2 huw (hr1.symm.trans hv_d1) hd1
        have h_b := v2_comp_bdy_endpoints hHconn hH2conn hHmin2 hV3_two (hr1.symm.trans hr2) ha1 ha2 huw (hr1.symm.trans hv_d2) hd2
        have hab_ne : a.1 ≠ b.1 := (hleM hab).1
        rcases h_a with ⟨_, ha_u⟩ | ⟨_, ha_w⟩ <;> rcases h_b with ⟨_, hb_u⟩ | ⟨_, hb_w⟩
        · exact hab_ne (ha_u.trans hb_u.symm)
        · exact heq (Or.inl ⟨ha_u, hb_w⟩)
        · exact heq (Or.inr ⟨ha_w, hb_u⟩)
        · exact hab_ne (ha_w.trans hb_w.symm)
  -- 3. No direct edge over a bare path, and no two parallel bare paths!
  have hno_dir : ∀ (c1 c2 : V2 H) (u w : V3 H), u ≠ w →
      (H.induce (V2 H)).Reachable c1 c2 → H.Adj u.1 c1.1 → H.Adj w.1 c2.1 → ¬ H.Adj u.1 w.1 := by
    intro c1 c2 u w huw hr h1 h2 hdir
    exact hlift_avoid c1 u w huw c1 c2 (SimpleGraph.Reachable.refl _) hr h1 h2 M
      (fun a b _ h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl hdir; exact Or.inl hdir.symm)
      le_rfl hMK4
  have hno_par : ∀ (c1 c2 d1 d2 : V2 H) (u w : V3 H), u ≠ w →
      (H.induce (V2 H)).Reachable c1 c2 → (H.induce (V2 H)).Reachable d1 d2 →
      H.Adj u.1 c1.1 → H.Adj w.1 c2.1 → H.Adj u.1 d1.1 → H.Adj w.1 d2.1 →
      (H.induce (V2 H)).Reachable c1 d1 := by
    intro c1 c2 d1 d2 u w huw hrc hrd h1 h2 hd1 hd2
    by_contra hnr
    exact hlift_avoid c1 u w huw c1 c2 (SimpleGraph.Reachable.refl _) hrc h1 h2 M
      (fun a b _ h => by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨d1, d2, hrd, hnr, hd1, hd2⟩
        · exact Or.inr ⟨d2, d1, hrd.symm, fun h' => hnr (h'.trans hrd.symm), hd2, hd1⟩)
      le_rfl hMK4
  -- 4. Degree preservation: ∀ x : V3 H, (M.neighborSet x).ncard = (H.neighborSet x.1).ncard!
  have hM_deg_eq : ∀ x : V3 H, (M.neighborSet x).ncard = (H.neighborSet x.1).ncard := by
    intro x
    have h1 : (M.neighborSet x).ncard = (M.neighborFinset x).card := by
      simpa [SimpleGraph.coe_neighborFinset] using Set.ncard_coe_finset (M.neighborFinset x)
    have h2 : (H.neighborSet x.1).ncard = (H.neighborFinset x.1).card := by
      simpa [SimpleGraph.coe_neighborFinset] using Set.ncard_coe_finset (H.neighborFinset x.1)
    rw [h1, h2]
    symm
    have hex : ∀ z : V, z ∈ H.neighborFinset x.1 →
        ∃ y : V3 H, y ∈ M.neighborFinset x ∧
          ((z = y.1 ∧ H.Adj x.1 y.1) ∨
           (∃ (hz2 : z ∈ V2 H) (c2 : V2 H),
             (H.induce (V2 H)).Reachable ⟨z, hz2⟩ c2 ∧ H.Adj y.1 c2.1 ∧
             ∀ (c : V2 H) (t : V3 H), (H.induce (V2 H)).Reachable ⟨z, hz2⟩ c → H.Adj t.1 c.1 →
               (c = ⟨z, hz2⟩ ∧ t = x) ∨ (c = c2 ∧ t = y))) := by
      intro z hz
      obtain ⟨y, _, hxy, hcase⟩ := bare_exit_of_adj hHconn hH2conn hHmin2 hV3_two x z
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hz)
      exact ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy, hcase⟩
    choose f hfM hfcase using hex
    refine Finset.card_bij (fun z hz => f z hz) (fun z hz => hfM z hz) ?_ ?_
    · intro z1 hz1 z2 hz2 heq
      rcases hfcase z1 hz1 with ⟨h1, hdir1⟩ | ⟨hz1_2, c1_2, hr1, ha1, huniq1⟩
      · rcases hfcase z2 hz2 with ⟨h2, _⟩ | ⟨hz2_2, c2_2, hr2, ha2, _⟩
        · exact h1.trans ((congrArg Subtype.val heq).trans h2.symm)
        · exfalso
          have hne : x ≠ f z1 hz1 := fun h => H.ne_of_adj hdir1 (congrArg Subtype.val h)
          exact hno_dir ⟨z2, hz2_2⟩ c2_2 x (f z1 hz1) hne hr2
            ((SimpleGraph.mem_neighborFinset _ _ _).mp hz2) (heq ▸ ha2) hdir1
      · rcases hfcase z2 hz2 with ⟨_, hdir2⟩ | ⟨hz2_2, c2_2, hr2, ha2, _⟩
        · exfalso
          have hne : x ≠ f z2 hz2 := fun h => H.ne_of_adj hdir2 (congrArg Subtype.val h)
          exact hno_dir ⟨z1, hz1_2⟩ c1_2 x (f z2 hz2) hne hr1
            ((SimpleGraph.mem_neighborFinset _ _ _).mp hz1) (heq.symm ▸ ha1) hdir2
        · have hne : x ≠ f z1 hz1 := M.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp (hfM z1 hz1))
          have hreach := hno_par ⟨z1, hz1_2⟩ c1_2 ⟨z2, hz2_2⟩ c2_2 x (f z1 hz1) hne hr1 hr2
            ((SimpleGraph.mem_neighborFinset _ _ _).mp hz1) ha1
            ((SimpleGraph.mem_neighborFinset _ _ _).mp hz2) (heq ▸ ha2)
          rcases huniq1 ⟨z2, hz2_2⟩ x hreach ((SimpleGraph.mem_neighborFinset _ _ _).mp hz2) with ⟨hc, _⟩ | ⟨_, hfx⟩
          · exact (congrArg Subtype.val hc).symm
          · exact absurd hfx hne
    · intro y hy
      have hxy : M.Adj x y := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
      rcases hxy.2 with hdir | ⟨c1, c2, hr, ha1, ha2⟩
      · have hyH : y.1 ∈ H.neighborFinset x.1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hdir
        refine ⟨y.1, hyH, ?_⟩
        rcases hfcase y.1 hyH with ⟨h1, _⟩ | ⟨hy2, _, _, _, _⟩
        · exact Subtype.ext h1.symm
        · have h2' : (H.neighborSet y.1).ncard = 2 := hy2
          have h3' : 3 ≤ (H.neighborSet y.1).ncard := y.2
          omega
      · have hc1H : c1.1 ∈ H.neighborFinset x.1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr ha1
        refine ⟨c1.1, hc1H, ?_⟩
        rcases hfcase c1.1 hc1H with ⟨h1, _⟩ | ⟨hc1_2, d2, hrd, had, huniq⟩
        · have h2' : (H.neighborSet c1.1).ncard = 2 := c1.2
          have h3' : 3 ≤ (H.neighborSet (f c1.1 hc1H).1).ncard := (f c1.1 hc1H).2
          rw [h1] at h2'; omega
        · rcases huniq c2 y hr ha2 with ⟨_, hyx⟩ | ⟨_, hyf⟩
          · exact absurd hyx.symm hxy.1
          · exact hyf.symm
  have hMdeg3 : ∀ x : V3 H, 3 ≤ (M.neighborSet x).ncard := fun x => by rw [hM_deg_eq x]; exact x.2
  have hM3 : ∀ a b : V3 H, (M.induce {x : V3 H | x ≠ a ∧ x ≠ b}).Connected :=
    three_connected_of_vertex_minimal_k4 hMdeg3 hMK4 hMmin
  -- 5. Pick v₀ ∈ V2 H => edge u₀w₀ of M with ¬ HasK4Minor (M - u₀w₀)!
  obtain ⟨v₀, hv₀2⟩ := hHv2
  obtain ⟨c1, c2, u₀v, w₀v, huw_ne, hc1, hc2, hu₀3, hw₀3, ha1, ha2, _, _, _⟩ :=
    bare_comp_endpoints hHconn hH2conn hHmin2 hV3_two ⟨v₀, hv₀2⟩
  let u₀ : V3 H := ⟨u₀v, hu₀3⟩
  let w₀ : V3 H := ⟨w₀v, hw₀3⟩
  have huw0 : u₀ ≠ w₀ := fun h => huw_ne (congrArg Subtype.val h)
  have hMu0w0 : M.Adj u₀ w₀ := ⟨huw0, Or.inr ⟨⟨c1, hc1.1⟩, ⟨c2, hc2.1⟩, hc1.2.symm.trans hc2.2, ha1.symm, ha2.symm⟩⟩
  let K : SimpleGraph (V3 H) := M.deleteEdges {s(u₀, w₀)}
  have hK_noK4 : ¬ HasK4Minor K := by
    refine hlift_avoid ⟨v₀, hv₀2⟩ u₀ w₀ huw0 ⟨c1, hc1.1⟩ ⟨c2, hc2.1⟩ hc1.2 hc2.2 ha1.symm ha2.symm K ?_
      (SimpleGraph.deleteEdges_le _)
    intro a b hab heq
    rw [SimpleGraph.deleteEdges_adj] at hab
    exfalso; apply hab.2
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    exact heq
  -- 6. Extend K to maximal K4-minor-free T >= K, apply exists_twoPathDecomp + classify_M_wheel_or_cubic!
  obtain ⟨T, hKT, hTmax⟩ := exists_maxK4Free_ge K hK_noK4
  have hT_ge3 : ∀ x : V3 H, x ≠ u₀ → x ≠ w₀ → 3 ≤ (T.neighborSet x).ncard := by
    intro x hxu hxw
    have hsub : M.neighborSet x ⊆ T.neighborSet x := by
      intro y hy
      apply hKT
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hy, fun hmem => ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
      rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxu h1
      · exact hxw h1
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    have := hMdeg3 x; omega
  obtain ⟨a2, b2, hab2, _, ha2_deg, hb2_deg⟩ := maxK4Free_two_nonadj_deg2 (Fintype.card (V3 H)) hV3_4 (V3 H) rfl T hTmax
  have ha2_in : a2 = u₀ ∨ a2 = w₀ := by
    by_contra h; push Not at h; have := hT_ge3 a2 h.1 h.2; omega
  have hb2_in : b2 = u₀ ∨ b2 = w₀ := by
    by_contra h; push Not at h; have := hT_ge3 b2 h.1 h.2; omega
  have hu0_deg2 : (T.neighborSet u₀).ncard = 2 := by
    rcases ha2_in with rfl | rfl
    · exact ha2_deg
    · rcases hb2_in with rfl | rfl
      · exact hb2_deg
      · exact absurd rfl hab2
  have hw0_deg2 : (T.neighborSet w₀).ncard = 2 := by
    rcases ha2_in with rfl | rfl
    · rcases hb2_in with rfl | rfl
      · exact absurd rfl hab2
      · exact hb2_deg
    · exact ha2_deg
  obtain ⟨D⟩ := exists_twoPathDecomp (Fintype.card (V3 H)) hV3_4 (V3 H) rfl T u₀ w₀ hTmax huw0 hu0_deg2 hw0_deg2 hT_ge3
  have hle_MT : ∀ x y : V3 H, M.Adj x y → (x = u₀ ∧ y = w₀) ∨ (x = w₀ ∧ y = u₀) ∨ T.Adj x y := by
    intro x y hxy
    by_cases h : (x = u₀ ∧ y = w₀) ∨ (x = w₀ ∧ y = u₀)
    · rcases h with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)
    · refine Or.inr (Or.inr (hKT ?_))
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hxy, fun hmem => h ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem; exact hmem
  exact ⟨hV3_4, hV3_two, hM3, hM_deg_eq,
    classify_M_wheel_or_cubic hMu0w0 hMdeg3 hM3 hMmin hle_MT D⟩

/-- Wheel case contradiction: if `M = homeoGraph H` is a wheel of order `≥ 5` with every spoke
deletion keeping a K4 minor, then `SameDeck G H` forces `HasK4Minor G`. -/
private lemma wheel_contradiction {V : Type} [Fintype V] (hV : 5 ≤ Fintype.card V)
    {G H : SimpleGraph V}
    (hGnotK4 : ¬ HasK4Minor G)
    (hHmin : ∀ c : V, ¬ HasK4Minor (H.induce {u : V | u ≠ c}))
    (hHconn : H.Connected)
    (hH2conn : ∀ c : V, (H.induce {u : V | u ≠ c}).Connected)
    (hHmin2 : ∀ v : V, 2 ≤ (H.neighborSet v).ncard)
    (hV3_two : ∃ a b : V, a ≠ b ∧ a ∈ V3 H ∧ b ∈ V3 H)
    (hM_deg_eq : ∀ x : V3 H, ((homeoGraph H).neighborSet x).ncard = (H.neighborSet x.1).ncard)
    (σ : V ≃ V)
    (hσ : ∀ v : V, Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ σ v})))
    (hub : V3 H)
    (hhub_deg : 4 ≤ ((homeoGraph H).neighborSet hub).ncard)
    (hall_hub : ∀ v : V3 H, v ≠ hub → (homeoGraph H).Adj hub v)
    (hMh_deg2 : ∀ x : {x : V3 H | x ≠ hub}, (((homeoGraph H).induce {x : V3 H | x ≠ hub}).neighborSet x).ncard = 2)
    (hspoke : ∀ r : V3 H, r ≠ hub → HasK4Minor ({
      Adj := fun a b : V3 H => (homeoGraph H).Adj a b ∧ ¬ ((a = hub ∧ b = r) ∨ (a = r ∧ b = hub))
      symm := ⟨fun _ _ ⟨hab, hnr⟩ => ⟨hab.symm, fun hp => hnr (hp.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩))⟩⟩
      loopless := ⟨fun _ ⟨ha, _⟩ => (homeoGraph H).loopless.irrefl _ ha⟩ } : SimpleGraph (V3 H))) :
    False := by
  -- 1. No vertex of V2 H can be adjacent to hub.1!
  have hno_v2_hub : ∀ v : V2 H, ¬ H.Adj hub.1 v.1 := by
    intro v hhv
    obtain ⟨r, hrh, _, hcase⟩ := bare_exit_of_adj hHconn hH2conn hHmin2 hV3_two hub v.1 hhv
    rcases hcase with ⟨hv_eq, _⟩ | ⟨hv2, c2, hrc2, hrc2_adj, huniq⟩
    · have h2' : (H.neighborSet v.1).ncard = 2 := v.2
      have h3' : 3 ≤ (H.neighborSet r.1).ncard := r.2
      rw [hv_eq] at h2'; omega
    · let Mdel : SimpleGraph (V3 H) := {
        Adj := fun a b : V3 H => (homeoGraph H).Adj a b ∧ ¬ ((a = hub ∧ b = r) ∨ (a = r ∧ b = hub))
        symm := ⟨fun _ _ ⟨hab, hnr⟩ => ⟨hab.symm, fun hp => hnr (hp.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩))⟩⟩
        loopless := ⟨fun _ ⟨ha, _⟩ => (homeoGraph H).loopless.irrefl _ ha⟩ }
      have hK4_del : HasK4Minor Mdel := hspoke r hrh
      apply hHmin v.1
      let eU : Mdel ≃g Mdel.induce (Set.univ : Set (V3 H)) :=
        { toFun := fun x => ⟨x, trivial⟩, invFun := fun x => x.1,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
      refine lift_k4_from_subhomeo hHconn hH2conn hHmin2 hV3_two
        (U := {x : V | x ≠ v.1}) (S := (Set.univ : Set (V3 H)))
        (fun s h => by have h3 : 3 ≤ (H.neighborSet s.1.1).ncard := s.1.2; have h2 : (H.neighborSet v.1).ncard = 2 := v.2; rw [h] at h3; omega)
        (Mdel.induce Set.univ) ?_ (hasK4Minor_of_iso eU hK4_del)
      intro a b ⟨habM, hnot_hr⟩
      rcases habM.2 with hdir | ⟨d1, d2, hrd, hd1, hd2⟩
      · exact Or.inl hdir
      · refine Or.inr ⟨d1, d2, hrd, fun z hrz hz => ?_, hd1, hd2⟩
        have hv_d1 : (H.induce (V2 H)).Reachable ⟨v.1, hv2⟩ d1 :=
          (Subtype.ext hz.symm ▸ hrz.symm : (H.induce (V2 H)).Reachable ⟨v.1, hv2⟩ d1)
        have hv_d2 : (H.induce (V2 H)).Reachable ⟨v.1, hv2⟩ d2 := hv_d1.trans hrd
        have ha_e := huniq d1 a.1 hv_d1 hd1
        have hb_e := huniq d2 b.1 hv_d2 hd2
        rcases ha_e with ⟨_, ha_h⟩ | ⟨_, ha_r⟩ <;> rcases hb_e with ⟨_, hb_h⟩ | ⟨_, hb_r⟩
        · exact habM.1 (ha_h.trans hb_h.symm)
        · exact hnot_hr (Or.inl ⟨ha_h, hb_r⟩)
        · exact hnot_hr (Or.inr ⟨ha_r, hb_h⟩)
        · exact habM.1 (ha_r.trans hb_r.symm)
  -- 2. Therefore H - hub.1 is connected and 2-regular, and deg_H(hub.1) >= 4!
  have hH_h_2reg : ∀ y : {u : V | u ≠ hub.1}, ((H.induce {u : V | u ≠ hub.1}).neighborSet y).ncard = 2 := by
    intro y
    by_cases hy3 : y.1 ∈ V3 H
    · let y3 : V3 H := ⟨y.1, hy3⟩
      have hyh : y3 ≠ hub := fun h => y.2 (congrArg Subtype.val h)
      have hMy : (homeoGraph H).Adj hub y3 := hall_hub y3 hyh
      have hHy_hub : H.Adj y.1 hub.1 := by
        rcases hMy.2 with hdir | ⟨c1, _, _, hc1, _⟩
        · exact hdir.symm
        · exact absurd hc1 (hno_v2_hub c1)
      have hdeg_My : ((homeoGraph H).neighborSet y3).ncard = 3 := by
        have hdrop := theory_card_ncard_induce (homeoGraph H) hub ⟨y3, hyh⟩
        have hadj : (homeoGraph H).Adj y3 hub := hMy.symm
        simp only [hadj, if_true] at hdrop
        have h2 := hMh_deg2 ⟨y3, hyh⟩
        omega
      have hdeg_Hy : (H.neighborSet y.1).ncard = 3 := by rw [← hM_deg_eq y3, hdeg_My]
      have hdropH := theory_card_ncard_induce H hub.1 y
      simp only [hHy_hub, if_true] at hdropH
      omega
    · have hy2 : y.1 ∈ V2 H := by
        have := hHmin2 y.1; change ¬ (3 ≤ (H.neighborSet y.1).ncard) at hy3
        change (H.neighborSet y.1).ncard = 2; omega
      have hnh : ¬ H.Adj y.1 hub.1 := fun h => hno_v2_hub ⟨y.1, hy2⟩ h.symm
      have hdropH := theory_card_ncard_induce H hub.1 y
      simp only [hnh, if_false] at hdropH
      have h2' : (H.neighborSet y.1).ncard = 2 := hy2
      omega
  -- 3. Transfer to G - (σ.symm hub.1) via SameDeck!
  let x := σ.symm hub.1
  have hσx : σ x = hub.1 := σ.apply_symm_apply hub.1
  have hdeg_Gx : 3 ≤ (G.neighborSet x).ncard := by
    have hdeq := deg_eq (by omega) σ hσ x
    rw [hdeq, hσx, ← hM_deg_eq hub]; omega
  obtain ⟨e0⟩ := hσ x
  have hcard_iso : Nonempty ((G.induce {u : V | u ≠ x}) ≃g (H.induce {u : V | u ≠ hub.1})) := by
    rw [hσx] at e0; exact ⟨e0⟩
  obtain ⟨e⟩ := hcard_iso
  have hGx_conn : (G.induce {u : V | u ≠ x}).Connected := e.connected_iff.mpr (hH2conn hub.1)
  have hGx_2reg : ∀ u : {u : V | u ≠ x}, ((G.induce {u : V | u ≠ x}).neighborSet u).ncard = 2 := by
    intro u
    have hbij : ((G.induce {u : V | u ≠ x}).neighborSet u).ncard =
        ((H.induce {u : V | u ≠ hub.1}).neighborSet (e u)).ncard := by
      have hEq : e '' ((G.induce {u : V | u ≠ x}).neighborSet u) =
          (H.induce {u : V | u ≠ hub.1}).neighborSet (e u) := by
        ext w; simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
        constructor
        · rintro ⟨z, hz, rfl⟩; exact e.map_rel_iff.mpr hz
        · intro hw; exact ⟨e.symm w, e.map_rel_iff.mp (by simpa using hw), by simp⟩
      rw [← hEq, Set.ncard_image_of_injective _ e.injective]
    rw [hbij]; exact hH_h_2reg (e u)
  exact hGnotK4 (hasK4Minor_of_card_cycle_deg_ge3 hGx_conn hGx_2reg hdeg_Gx)

/-- Predicate: `e` survives in `K - v` and is NOT a bridge of `K - v`. -/
private def NonBridgeInDel {V : Type} (K : SimpleGraph V) (v : V) (e : Sym2 V) : Prop :=
  ∃ (a b : V) (ha : a ≠ v) (hb : b ≠ v),
    e = s(a, b) ∧ K.Adj a b ∧ ¬ (K.induce {u : V | u ≠ v}).IsBridge s(⟨a, ha⟩, ⟨b, hb⟩)

/-- Double-sum rewrite of `phi3 K` as a sum over `e ∈ K.edgeFinset`. -/
private lemma phi3_eq_sum_edges {V : Type} [Fintype V] (K : SimpleGraph V) :
    phi3 K = ∑ e ∈ K.edgeFinset,
      ((Finset.univ.filter fun v : V => (K.neighborSet v).ncard = 3).filter fun v => NonBridgeInDel K v e).card := by
  unfold phi3
  have hper : ∀ v : V, nonBridgeCount (K.induce {u : V | u ≠ v}) =
      (K.edgeFinset.filter fun e => NonBridgeInDel K v e).card := by
    intro v
    unfold nonBridgeCount
    refine Finset.card_bij (fun e' _ => Sym2.map Subtype.val e') ?_ ?_ ?_
    · intro e' he'
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he' ⊢
      induction e' using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk]
        exact ⟨he'.1, a.1, b.1, a.2, b.2, rfl, he'.1, he'.2⟩
    · intro e1 _ e2 _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      obtain ⟨a, b, ha, hb, rfl, hab, hnbr⟩ := he.2
      exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩),
        Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hab, hnbr⟩, rfl⟩
  let V3F : Finset V := Finset.univ.filter fun v : V => (K.neighborSet v).ncard = 3
  calc ∑ v ∈ V3F, nonBridgeCount (K.induce {u : V | u ≠ v})
      = ∑ v ∈ V3F, (K.edgeFinset.filter fun e => NonBridgeInDel K v e).card :=
        Finset.sum_congr rfl fun v _ => hper v
    _ = ∑ v ∈ V3F, ∑ e ∈ K.edgeFinset, if NonBridgeInDel K v e then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.card_filter]
    _ = ∑ e ∈ K.edgeFinset, ∑ v ∈ V3F, if NonBridgeInDel K v e then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ K.edgeFinset, (V3F.filter fun v => NonBridgeInDel K v e).card := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.card_filter]

/-- Lower bound for `phi3 H` when `M = homeoGraph H` is 3-connected and 3-regular. -/
private lemma phi3_H_lower_bound {V : Type} [Fintype V]
    {H : SimpleGraph V}
    (hHconn : H.Connected)
    (hH2conn : ∀ c : V, (H.induce {u : V | u ≠ c}).Connected)
    (hHmin2 : ∀ v : V, 2 ≤ (H.neighborSet v).ncard)
    (hV3_two : ∃ a b : V, a ≠ b ∧ a ∈ V3 H ∧ b ∈ V3 H)
    (hM3 : ∀ a b : V3 H, ((homeoGraph H).induce {x : V3 H | x ≠ a ∧ x ≠ b}).Connected)
    (hM_deg_eq : ∀ x : V3 H, ((homeoGraph H).neighborSet x).ncard = (H.neighborSet x.1).ncard)
    (hM3reg : ∀ x : V3 H, ((homeoGraph H).neighborSet x).ncard = 3) :
    ((Finset.univ.filter fun v : V => (H.neighborSet v).ncard = 3).card - 2) * H.edgeFinset.card ≤ phi3 H := by
  let M := homeoGraph H
  let V3F : Finset V := Finset.univ.filter fun v : V => (H.neighborSet v).ncard = 3
  have hV3_eq : ∀ v : V, v ∈ V3F ↔ v ∈ V3 H := by
    intro v; simp only [V3F, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; change 3 ≤ (H.neighborSet v).ncard; omega
    · intro h; have h1 := hM_deg_eq ⟨v, h⟩; have h2 := hM3reg ⟨v, h⟩; rw [← h1]; exact h2
  rw [phi3_eq_sum_edges H]
  -- Helper: in M - v, u and w are reachable without using s(u, w)!
  have hM_alt : ∀ (v u w : V3 H) (huv : u ≠ v) (hwv : w ≠ v) (huw : u ≠ w),
      ((M.induce {x : V3 H | x ≠ v}).deleteEdges {s(⟨u, huv⟩, ⟨w, hwv⟩)}).Reachable ⟨u, huv⟩ ⟨w, hwv⟩ := by
    intro v u w huv hwv huw
    have hdeg_u : 2 ≤ ((M.induce {x : V3 H | x ≠ v}).neighborSet ⟨u, huv⟩).ncard := by
      have hdrop := theory_card_ncard_induce M v ⟨u, huv⟩
      have h3 : (M.neighborSet u).ncard = 3 := hM3reg u
      dsimp only at hdrop
      split_ifs at hdrop <;> omega
    have hex_z : ∃ z : {x : V3 H | x ≠ v}, (M.induce {x : V3 H | x ≠ v}).Adj ⟨u, huv⟩ z ∧ z ≠ ⟨w, hwv⟩ := by
      by_contra h; push Not at h
      have hsub : (M.induce {x : V3 H | x ≠ v}).neighborSet ⟨u, huv⟩ ⊆ {⟨w, hwv⟩} := fun z hz => h z hz
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      simp only [Set.ncard_singleton] at hle; omega
    obtain ⟨z, huz, hzw⟩ := hex_z
    have hzu : z.1 ≠ u := (M.ne_of_adj huz).symm
    obtain ⟨q⟩ := (hM3 v u).preconnected ⟨z.1, z.2, hzu⟩ ⟨w, hwv, huw.symm⟩
    let emb : (M.induce {x : V3 H | x ≠ v ∧ x ≠ u}) →g
        ((M.induce {x : V3 H | x ≠ v}).deleteEdges {s(⟨u, huv⟩, ⟨w, hwv⟩)}) :=
      { toFun := fun t => ⟨t.1, t.2.1⟩
        map_rel' := by
          intro p1 p2 hp
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨hp, fun hmem => ?_⟩
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
          rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact p1.2.2 (congrArg Subtype.val h1)
          · exact p2.2.2 (congrArg Subtype.val h2) }
    have hstep : ((M.induce {x : V3 H | x ≠ v}).deleteEdges {s(⟨u, huv⟩, ⟨w, hwv⟩)}).Adj ⟨u, huv⟩ z := by
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨huz, fun hmem => ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
      rcases hmem with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hzw h2
      · exact huw (congrArg Subtype.val h1)
    exact (SimpleGraph.Adj.reachable hstep).trans ⟨q.map emb⟩
  -- For every e ∈ H.edgeFinset, show V3F.card - 2 ≤ (V3F.filter (NonBridgeInDel H · e)).card!
  have hper_e : ∀ e ∈ H.edgeFinset, V3F.card - 2 ≤ (V3F.filter fun v => NonBridgeInDel H v e).card := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := SimpleGraph.mem_edgeFinset.mp he
      -- Helper to lift an M-walk avoiding v and s(u, w) into (H - v).deleteEdges {s(a, b)}!
      have hlift_walk : ∀ (v u w : V3 H) (ha : a ≠ v.1) (hb : b ≠ v.1)
          (huv : u ≠ v) (hwv : w ≠ v) (huw : u ≠ w)
          (havoid_dir : ∀ p q : V3 H, s(p, q) ≠ s(u, w) → s(p.1, q.1) ≠ s(a, b))
          (havoid_v2 : ∀ p q : V3 H, ∀ c1 c2 : V2 H, s(p, q) ≠ s(u, w) →
            (H.induce (V2 H)).Reachable c1 c2 → H.Adj p.1 c1.1 → H.Adj q.1 c2.1 →
            (∀ z : V2 H, (H.induce (V2 H)).Reachable c1 z → z.1 ≠ a ∧ z.1 ≠ b)),
          ((H.induce {x : V | x ≠ v.1}).deleteEdges {s(⟨a, ha⟩, ⟨b, hb⟩)}).Reachable
            ⟨u.1, fun h => huv (Subtype.ext h)⟩ ⟨w.1, fun h => hwv (Subtype.ext h)⟩ := by
        intro v u w ha hb huv hwv huw havoid_dir havoid_v2
        obtain ⟨q⟩ := hM_alt v u w huv hwv huw
        let Hdel := (H.induce {x : V | x ≠ v.1}).deleteEdges {s(⟨a, ha⟩, ⟨b, hb⟩)}
        have hstep : ∀ p1 p2 : {x : V3 H | x ≠ v},
            ((M.induce {x : V3 H | x ≠ v}).deleteEdges {s(⟨u, huv⟩, ⟨w, hwv⟩)}).Adj p1 p2 →
            Hdel.Reachable ⟨p1.1.1, fun h => p1.2 (Subtype.ext h)⟩ ⟨p2.1.1, fun h => p2.2 (Subtype.ext h)⟩ := by
          intro p1 p2 hp
          rw [SimpleGraph.deleteEdges_adj] at hp
          have hne_uw : s(p1.1, p2.1) ≠ s(u, w) := by
            intro h; apply hp.2; rw [Sym2.eq_iff] at h; rw [Set.mem_singleton_iff, Sym2.eq_iff]
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
            · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
          rcases hp.1.2 with hdir | ⟨c1, c2, hrc, hc1, hc2⟩
          · refine SimpleGraph.Adj.reachable ?_
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨hdir, fun hmem => havoid_dir p1.1 p2.1 hne_uw ?_⟩
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem; rw [Sym2.eq_iff]
            rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
            · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
          · have hnot_v : ∀ z : V2 H, z.1 ≠ v.1 := fun z h => by
              have h2' : (H.neighborSet z.1).ncard = 2 := z.2
              have h3' : 3 ≤ (H.neighborSet v.1).ncard := v.2
              rw [h] at h2'; omega
            have hnot_ab := havoid_v2 p1.1 p2.1 c1 c2 hne_uw hrc hc1 hc2
            have he1 : Hdel.Adj ⟨p1.1.1, fun h => p1.2 (Subtype.ext h)⟩ ⟨c1.1, hnot_v c1⟩ := by
              rw [SimpleGraph.deleteEdges_adj]
              refine ⟨hc1, fun hmem => ?_⟩
              rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
              have hc1_ab := hnot_ab c1 (SimpleGraph.Reachable.refl _)
              rcases hmem with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact hc1_ab.2 (congrArg Subtype.val h2)
              · exact hc1_ab.1 (congrArg Subtype.val h2)
            have he2 : Hdel.Adj ⟨c2.1, hnot_v c2⟩ ⟨p2.1.1, fun h => p2.2 (Subtype.ext h)⟩ := by
              rw [SimpleGraph.deleteEdges_adj]
              refine ⟨hc2.symm, fun hmem => ?_⟩
              rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
              have hc2_ab := hnot_ab c2 hrc
              rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hc2_ab.1 (congrArg Subtype.val h1)
              · exact hc2_ab.2 (congrArg Subtype.val h1)
            have hmid : Hdel.Reachable ⟨c1.1, hnot_v c1⟩ ⟨c2.1, hnot_v c2⟩ := by
              obtain ⟨r⟩ := hrc
              have hlift_r : ∀ {x y : V2 H} (r' : (H.induce (V2 H)).Walk x y),
                  (H.induce (V2 H)).Reachable c1 x → Hdel.Reachable ⟨x.1, hnot_v x⟩ ⟨y.1, hnot_v y⟩ := by
                intro x y r'; induction r' with
                | nil => intro _; exact SimpleGraph.Reachable.refl _
                | @cons x1 x2 x3 hx12 r1 ih =>
                  intro hrx1
                  have hstep_x : Hdel.Adj ⟨x1.1, hnot_v x1⟩ ⟨x2.1, hnot_v x2⟩ := by
                    rw [SimpleGraph.deleteEdges_adj]
                    refine ⟨hx12, fun hmem => ?_⟩
                    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
                    have hx1_ab := hnot_ab x1 hrx1
                    rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact hx1_ab.1 (congrArg Subtype.val h1)
                    · exact hx1_ab.2 (congrArg Subtype.val h1)
                  exact (SimpleGraph.Adj.reachable hstep_x).trans (ih (hrx1.trans (SimpleGraph.Adj.reachable hx12)))
              exact hlift_r r (SimpleGraph.Reachable.refl _)
            exact ((SimpleGraph.Adj.reachable he1).trans hmid).trans (SimpleGraph.Adj.reachable he2)
        have hlift_q : ∀ {a1 a2 : {x : V3 H | x ≠ v}}
            (q' : ((M.induce {x : V3 H | x ≠ v}).deleteEdges {s(⟨u, huv⟩, ⟨w, hwv⟩)}).Walk a1 a2),
            Hdel.Reachable ⟨a1.1.1, fun h => a1.2 (Subtype.ext h)⟩ ⟨a2.1.1, fun h => a2.2 (Subtype.ext h)⟩ := by
          intro a1 a2 q'
          induction q' with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons p1 p2 p3 hp q1 ih => exact (hstep p1 p2 hp).trans ih
        exact hlift_q q
      -- Now split into Case A (both a, b ∈ V3 H) vs Case B (one of a, b is in V2 H)!
      have hcard_sub2 : ∀ u w : V3 H, (∀ v : V3 H, v ≠ u → v ≠ w → NonBridgeInDel H v.1 s(a, b)) →
          V3F.card - 2 ≤ (V3F.filter fun v => NonBridgeInDel H v s(a, b)).card := by
        intro u w hgood
        have hsub : (V3F.erase u.1).erase w.1 ⊆ V3F.filter fun v => NonBridgeInDel H v s(a, b) := by
          intro v hv
          have hvw : v ≠ w.1 := (Finset.mem_erase.mp hv).1
          have hvu : v ≠ u.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          have hvF : v ∈ V3F := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
          exact Finset.mem_filter.mpr ⟨hvF, hgood ⟨v, (hV3_eq v).mp hvF⟩ (fun h => hvu (congrArg Subtype.val h)) (fun h => hvw (congrArg Subtype.val h))⟩
        have h1 := Finset.card_le_card hsub
        have h2 : V3F.card - 2 ≤ ((V3F.erase u.1).erase w.1).card := by
          have ha1 := Finset.card_erase_le (s := V3F) (a := u.1)
          have hge1 : V3F.card - 1 ≤ (V3F.erase u.1).card := by
            by_cases hm : u.1 ∈ V3F
            · rw [Finset.card_erase_of_mem hm]
            · rw [Finset.erase_eq_of_notMem hm]; omega
          have hge2 : (V3F.erase u.1).card - 1 ≤ ((V3F.erase u.1).erase w.1).card := by
            by_cases hm : w.1 ∈ V3F.erase u.1
            · rw [Finset.card_erase_of_mem hm]
            · rw [Finset.erase_eq_of_notMem hm]; omega
          omega
        omega
      -- Helper for Case B when x₀ ∈ {a, b} is in V2 H!
      have hcase_v2 : ∀ (x₀ y₀ : V), s(a, b) = s(x₀, y₀) → H.Adj x₀ y₀ → x₀ ∈ V2 H →
          V3F.card - 2 ≤ (V3F.filter fun v => NonBridgeInDel H v s(a, b)).card := by
        intro x₀ y₀ hsym hxy hx₀2
        obtain ⟨c1, c2, u_v, w_v, huw_v, hc1, hc2, hu3, hw3, ha1, ha2, hBdy, hC_conn, _⟩ :=
          bare_comp_endpoints hHconn hH2conn hHmin2 hV3_two ⟨x₀, hx₀2⟩
        let u : V3 H := ⟨u_v, hu3⟩
        let w : V3 H := ⟨w_v, hw3⟩
        have huw : u ≠ w := fun h => huw_v (congrArg Subtype.val h)
        let C : Set V := {x : V | ∃ hx : x ∈ V2 H, (H.induce (V2 H)).Reachable ⟨x₀, hx₀2⟩ ⟨x, hx⟩}
        have hx₀C : x₀ ∈ C := ⟨hx₀2, SimpleGraph.Reachable.refl _⟩
        refine hcard_sub2 u w fun v hvu hvw => ?_
        have hx₀_v : x₀ ≠ v.1 := fun h => by
          have h2' : (H.neighborSet x₀).ncard = 2 := hx₀2
          have h3' : 3 ≤ (H.neighborSet v.1).ncard := v.2
          rw [h] at h2'; omega
        have hy₀_v : y₀ ≠ v.1 := by
          intro h
          have hm : (x₀, y₀) ∈ ({(c1, u_v), (c2, w_v)} : Finset (V × V)) := by
            rw [← hBdy]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀C, h ▸ v.2, hxy⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2
          · exact hvu (Subtype.ext (h.symm.trans (congrArg Prod.snd h1)))
          · exact hvw (Subtype.ext (h.symm.trans (congrArg Prod.snd h2)))
        refine ⟨x₀, y₀, hx₀_v, hy₀_v, hsym, hxy, not_isBridge_of_alt_path ?_⟩
        let Hdel := (H.induce {x : V | x ≠ v.1}).deleteEdges {s(⟨x₀, hx₀_v⟩, ⟨y₀, hy₀_v⟩)}
        -- Lift M-walk from u to w into Hdel!
        have huw_alt : Hdel.Reachable ⟨u.1, fun h => hvu (Subtype.ext h.symm)⟩ ⟨w.1, fun h => hvw (Subtype.ext h.symm)⟩ := by
          obtain ⟨q⟩ := hM_alt v u w hvu.symm hvw.symm huw
          have hstep : ∀ p1 p2 : {x : V3 H | x ≠ v},
              ((M.induce {x : V3 H | x ≠ v}).deleteEdges {s(⟨u, hvu.symm⟩, ⟨w, hvw.symm⟩)}).Adj p1 p2 →
              Hdel.Reachable ⟨p1.1.1, fun h => p1.2 (Subtype.ext h)⟩ ⟨p2.1.1, fun h => p2.2 (Subtype.ext h)⟩ := by
            intro p1 p2 hp
            rw [SimpleGraph.deleteEdges_adj] at hp
            have hne_uw : s(p1.1, p2.1) ≠ s(u, w) := by
              intro h; apply hp.2; rw [Sym2.eq_iff] at h; rw [Set.mem_singleton_iff, Sym2.eq_iff]
              rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
              · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
            rcases hp.1.2 with hdir | ⟨d1, d2, hrd, hd1, hd2⟩
            · refine SimpleGraph.Adj.reachable ?_
              rw [SimpleGraph.deleteEdges_adj]
              refine ⟨hdir, fun hmem => ?_⟩
              rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
              have h2' : (H.neighborSet x₀).ncard = 2 := hx₀2
              rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩
              · have h3' : 3 ≤ (H.neighborSet p1.1.1).ncard := p1.1.2
                have heq1 : p1.1.1 = x₀ := congrArg Subtype.val h1
                rw [heq1] at h3'; omega
              · have h3' : 3 ≤ (H.neighborSet p2.1.1).ncard := p2.1.2
                have heq2 : p2.1.1 = x₀ := congrArg Subtype.val h2
                rw [heq2] at h3'; omega
            · have hnot_C : ∀ z : V2 H, (H.induce (V2 H)).Reachable d1 z → z.1 ∉ C := by
                intro z hrz hzC
                have hx_d1 : (H.induce (V2 H)).Reachable ⟨x₀, hx₀2⟩ d1 := hzC.2.trans hrz.symm
                have hx_d2 : (H.induce (V2 H)).Reachable ⟨x₀, hx₀2⟩ d2 := hx_d1.trans hrd
                have h_p1 := v2_comp_bdy_endpoints (u := u) (w := w) (x := p1.1) hHconn hH2conn hHmin2 hV3_two
                  (hc1.2.symm.trans hc2.2) ha1.symm ha2.symm huw (hc1.2.symm.trans hx_d1) hd1
                have h_p2 := v2_comp_bdy_endpoints (u := u) (w := w) (x := p2.1) hHconn hH2conn hHmin2 hV3_two
                  (hc1.2.symm.trans hc2.2) ha1.symm ha2.symm huw (hc1.2.symm.trans hx_d2) hd2
                rcases h_p1 with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases h_p2 with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact hp.1.1 (h1.trans h2.symm)
                · exact hne_uw (by rw [h1, h2])
                · exact hne_uw (by rw [h1, h2, Sym2.eq_swap])
                · exact hp.1.1 (h1.trans h2.symm)
              have hnot_v : ∀ z : V2 H, z.1 ≠ v.1 := fun z h => by
                have h2' : (H.neighborSet z.1).ncard = 2 := z.2; have h3' : 3 ≤ (H.neighborSet v.1).ncard := v.2
                rw [h] at h2'; omega
              have hnot_x₀ : ∀ z : V2 H, (H.induce (V2 H)).Reachable d1 z → z.1 ≠ x₀ := fun z hrz hz =>
                hnot_C z hrz (hz ▸ hx₀C)
              have he1 : Hdel.Adj ⟨p1.1.1, fun h => p1.2 (Subtype.ext h)⟩ ⟨d1.1, hnot_v d1⟩ := by
                rw [SimpleGraph.deleteEdges_adj]
                refine ⟨hd1, fun hmem => ?_⟩
                rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
                rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩
                · have h3' : 3 ≤ (H.neighborSet p1.1.1).ncard := p1.1.2; have h2' : (H.neighborSet x₀).ncard = 2 := hx₀2
                  have heq1 : p1.1.1 = x₀ := congrArg Subtype.val h1
                  rw [heq1] at h3'; omega
                · exact hnot_x₀ d1 (SimpleGraph.Reachable.refl _) (congrArg Subtype.val h2)
              have he2 : Hdel.Adj ⟨d2.1, hnot_v d2⟩ ⟨p2.1.1, fun h => p2.2 (Subtype.ext h)⟩ := by
                rw [SimpleGraph.deleteEdges_adj]
                refine ⟨hd2.symm, fun hmem => ?_⟩
                rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
                rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact hnot_x₀ d2 hrd (congrArg Subtype.val h1)
                · have h3' : 3 ≤ (H.neighborSet p2.1.1).ncard := p2.1.2; have h2' : (H.neighborSet x₀).ncard = 2 := hx₀2
                  have heq2 : p2.1.1 = x₀ := congrArg Subtype.val h2
                  rw [heq2] at h3'; omega
              have hmid : Hdel.Reachable ⟨d1.1, hnot_v d1⟩ ⟨d2.1, hnot_v d2⟩ := by
                obtain ⟨r⟩ := hrd
                have hlift_r : ∀ {z1 z2 : V2 H} (r' : (H.induce (V2 H)).Walk z1 z2),
                    (H.induce (V2 H)).Reachable d1 z1 → Hdel.Reachable ⟨z1.1, hnot_v z1⟩ ⟨z2.1, hnot_v z2⟩ := by
                  intro z1 z2 r'; induction r' with
                  | nil => intro _; exact SimpleGraph.Reachable.refl _
                  | @cons z1 z2 z3 hz12 r1 ih =>
                    intro hrz1
                    have hstep_z : Hdel.Adj ⟨z1.1, hnot_v z1⟩ ⟨z2.1, hnot_v z2⟩ := by
                      rw [SimpleGraph.deleteEdges_adj]
                      refine ⟨hz12, fun hmem => ?_⟩
                      rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
                      rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩
                      · exact hnot_x₀ z1 hrz1 (congrArg Subtype.val h1)
                      · exact hnot_x₀ z2 (hrz1.trans (SimpleGraph.Adj.reachable hz12)) (congrArg Subtype.val h2)
                    exact (SimpleGraph.Adj.reachable hstep_z).trans (ih (hrz1.trans (SimpleGraph.Adj.reachable hz12)))
                exact hlift_r r (SimpleGraph.Reachable.refl _)
              exact ((SimpleGraph.Adj.reachable he1).trans hmid).trans (SimpleGraph.Adj.reachable he2)
          have hlift_q : ∀ {a1 a2 : {x : V3 H | x ≠ v}}
              (q' : ((M.induce {x : V3 H | x ≠ v}).deleteEdges {s(⟨u, hvu.symm⟩, ⟨w, hvw.symm⟩)}).Walk a1 a2),
              Hdel.Reachable ⟨a1.1.1, fun h => a1.2 (Subtype.ext h)⟩ ⟨a2.1.1, fun h => a2.2 (Subtype.ext h)⟩ := by
            intro a1 a2 q'
            induction q' with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons p1 p2 p3 hp q1 ih => exact (hstep p1 p2 hp).trans ih
          exact hlift_q q
        have hC_not_v : ∀ z ∈ C, z ≠ v.1 := fun z hz h => by
          have h2' : (H.neighborSet z).ncard = 2 := hz.1; have h3' : 3 ≤ (H.neighborSet v.1).ncard := v.2
          rw [h] at h2'; omega
        -- Split on whether y₀ ∈ V3 H or y₀ ∈ C!
        by_cases hy3 : y₀ ∈ V3 H
        · -- y₀ ∈ {u_v, w_v}! Every edge inside C avoids s(x₀, y₀), and the OTHER boundary edge avoids s(x₀, y₀)!
          have hC_in_Hdel : ∀ z1 z2 : C, Hdel.Reachable ⟨z1.1, hC_not_v z1.1 z1.2⟩ ⟨z2.1, hC_not_v z2.1 z2.2⟩ := by
            intro z1 z2
            obtain ⟨r⟩ := hC_conn.preconnected z1 z2
            let embC : (H.induce C) →g Hdel :=
              { toFun := fun t => ⟨t.1, hC_not_v t.1 t.2⟩
                map_rel' := by
                  intro t1 t2 ht
                  rw [SimpleGraph.deleteEdges_adj]
                  refine ⟨ht, fun hmem => ?_⟩
                  rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
                  have h3' : 3 ≤ (H.neighborSet y₀).ncard := hy3
                  rcases hmem with ⟨_, h2⟩ | ⟨h1, _⟩
                  · have h2' : (H.neighborSet t2.1).ncard = 2 := t2.2.1
                    have heq2 : t2.1 = y₀ := congrArg Subtype.val h2
                    rw [heq2] at h2'; omega
                  · have h2' : (H.neighborSet t1.1).ncard = 2 := t1.2.1
                    have heq1 : t1.1 = y₀ := congrArg Subtype.val h1
                    rw [heq1] at h2'; omega }
            exact ⟨r.map embC⟩
          have hm : (x₀, y₀) ∈ ({(c1, u_v), (c2, w_v)} : Finset (V × V)) := by
            rw [← hBdy]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀C, hy3, hxy⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2
          · have hy_u : y₀ = u.1 := congrArg Prod.snd h1
            have hc2w : Hdel.Adj ⟨c2, hC_not_v c2 hc2⟩ ⟨w.1, fun h => hvw (Subtype.ext h.symm)⟩ := by
              rw [SimpleGraph.deleteEdges_adj]
              refine ⟨ha2, fun hmem => ?_⟩
              rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
              rcases hmem with ⟨_, h2'⟩ | ⟨h1', _⟩
              · exact huw_v (hy_u.symm.trans (congrArg Subtype.val h2').symm)
              · have h2c : (H.neighborSet c2).ncard = 2 := hc2.1; have h3y : 3 ≤ (H.neighborSet y₀).ncard := hy3
                have heq1 : c2 = y₀ := congrArg Subtype.val h1'
                rw [heq1] at h2c; omega
            have hr1 := hC_in_Hdel ⟨x₀, hx₀C⟩ ⟨c2, hc2⟩
            have hy_eq : (⟨u.1, fun h => hvu (Subtype.ext h.symm)⟩ : {x : V | x ≠ v.1}) = ⟨y₀, hy₀_v⟩ := Subtype.ext hy_u.symm
            exact (hr1.trans (SimpleGraph.Adj.reachable hc2w)).trans (hy_eq ▸ huw_alt.symm)
          · have hy_w : y₀ = w.1 := congrArg Prod.snd h2
            have hc1u : Hdel.Adj ⟨c1, hC_not_v c1 hc1⟩ ⟨u.1, fun h => hvu (Subtype.ext h.symm)⟩ := by
              rw [SimpleGraph.deleteEdges_adj]
              refine ⟨ha1, fun hmem => ?_⟩
              rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
              rcases hmem with ⟨_, h2'⟩ | ⟨h1', _⟩
              · exact huw_v ((congrArg Subtype.val h2').trans hy_w)
              · have h2c : (H.neighborSet c1).ncard = 2 := hc1.1; have h3y : 3 ≤ (H.neighborSet y₀).ncard := hy3
                have heq1 : c1 = y₀ := congrArg Subtype.val h1'
                rw [heq1] at h2c; omega
            have hr1 := hC_in_Hdel ⟨x₀, hx₀C⟩ ⟨c1, hc1⟩
            have hy_eq : (⟨w.1, fun h => hvw (Subtype.ext h.symm)⟩ : {x : V | x ≠ v.1}) = ⟨y₀, hy₀_v⟩ := Subtype.ext hy_w.symm
            exact (hr1.trans (SimpleGraph.Adj.reachable hc1u)).trans (hy_eq ▸ huw_alt)
        · -- y₀ ∈ C!
          have hy2 : y₀ ∈ V2 H := by
            have := hHmin2 y₀; change ¬ (3 ≤ (H.neighborSet y₀).ncard) at hy3
            change (H.neighborSet y₀).ncard = 2; omega
          have hy₀C : y₀ ∈ C := ⟨hy2, SimpleGraph.Adj.reachable (show (H.induce (V2 H)).Adj ⟨x₀, hx₀2⟩ ⟨y₀, hy2⟩ from hxy)⟩
          let Cdel := (H.induce C).deleteEdges {s(⟨x₀, hx₀C⟩, ⟨y₀, hy₀C⟩)}
          let embCdel : Cdel →g Hdel :=
            { toFun := fun t => ⟨t.1, hC_not_v t.1 t.2⟩
              map_rel' := by
                intro t1 t2 ht; rw [SimpleGraph.deleteEdges_adj] at ht ⊢
                refine ⟨ht.1, fun hmem => ht.2 ?_⟩
                rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem ⊢
                rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨Subtype.ext (show t1.1 = x₀ from congrArg Subtype.val h1),
                    Subtype.ext (show t2.1 = y₀ from congrArg Subtype.val h2)⟩
                · exact Or.inr ⟨Subtype.ext (show t1.1 = y₀ from congrArg Subtype.val h1),
                    Subtype.ext (show t2.1 = x₀ from congrArg Subtype.val h2)⟩ }
          by_cases hC_reach : Cdel.Reachable ⟨x₀, hx₀C⟩ ⟨y₀, hy₀C⟩
          · obtain ⟨r⟩ := hC_reach; exact ⟨r.map embCdel⟩
          · -- Every z ∈ C reaches x₀ or y₀ in Cdel!
            have hhit : ∀ z : C, Cdel.Reachable z ⟨x₀, hx₀C⟩ ∨ Cdel.Reachable z ⟨y₀, hy₀C⟩ := by
              intro z
              obtain ⟨p⟩ := hC_conn.preconnected z ⟨x₀, hx₀C⟩
              rcases walk_avoids_or_hits (a := (⟨x₀, hx₀C⟩ : C)) (b := ⟨y₀, hy₀C⟩) p with h | h | h
              · exact Or.inl h
              · exact Or.inl h
              · exact Or.inr h
            -- c1 and c2 CANNOT both reach x₀, and CANNOT both reach y₀ (else H is not 2-connected)!
            have hnot_both : ∀ (p q : C), p = ⟨x₀, hx₀C⟩ ∧ q = ⟨y₀, hy₀C⟩ ∨ p = ⟨y₀, hy₀C⟩ ∧ q = ⟨x₀, hx₀C⟩ →
                ¬ (Cdel.Reachable ⟨c1, hc1⟩ p ∧ Cdel.Reachable ⟨c2, hc2⟩ p) := by
              intro p q hpq ⟨h1p, h2p⟩
              have hpq_ne : ¬ Cdel.Reachable p q := by
                rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hC_reach
                · exact fun h => hC_reach h.symm
              have hp_not_q : q.1 ≠ p.1 := fun h => hpq_ne (Subtype.ext h.symm ▸ SimpleGraph.Reachable.refl _)
              have hu_not_p : u.1 ≠ p.1 := fun h => by
                have h3' : 3 ≤ (H.neighborSet u.1).ncard := u.2; have h2' : (H.neighborSet p.1).ncard = 2 := p.2.1
                rw [h] at h3'; omega
              obtain ⟨walk⟩ := (hH2conn p.1).preconnected ⟨q.1, hp_not_q⟩ ⟨u.1, hu_not_p⟩
              let S_q : Set {z : V | z ≠ p.1} := {z | ∃ hz : z.1 ∈ C, Cdel.Reachable q ⟨z.1, hz⟩}
              have hq_in : (⟨q.1, hp_not_q⟩ : {z : V | z ≠ p.1}) ∈ S_q := ⟨q.2, SimpleGraph.Reachable.refl _⟩
              have hu_out : (⟨u.1, hu_not_p⟩ : {z : V | z ≠ p.1}) ∉ S_q := by
                rintro ⟨huC, _⟩; have h3' : 3 ≤ (H.neighborSet u.1).ncard := u.2; have h2' : (H.neighborSet u.1).ncard = 2 := huC.1; omega
              obtain ⟨s, hs, t, ht, hst⟩ := walk_crosses_set S_q walk hq_in hu_out
              obtain ⟨hsC, hqs⟩ := hs
              by_cases ht3 : t.1 ∈ V3 H
              · have hm : (s.1, t.1) ∈ ({(c1, u_v), (c2, w_v)} : Finset (V × V)) := by
                  rw [← hBdy]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsC, ht3, hst⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with h1 | h2
                · have hs_eq : (⟨s.1, hsC⟩ : C) = ⟨c1, hc1⟩ := Subtype.ext (congrArg Prod.fst h1)
                  exact hpq_ne (h1p.symm.trans (hs_eq ▸ hqs.symm))
                · have hs_eq : (⟨s.1, hsC⟩ : C) = ⟨c2, hc2⟩ := Subtype.ext (congrArg Prod.fst h2)
                  exact hpq_ne (h2p.symm.trans (hs_eq ▸ hqs.symm))
              · have ht2 : t.1 ∈ V2 H := by
                  have := hHmin2 t.1; change ¬ (3 ≤ (H.neighborSet t.1).ncard) at ht3
                  change (H.neighborSet t.1).ncard = 2; omega
                have htC : t.1 ∈ C := ⟨ht2, hsC.2.trans (SimpleGraph.Adj.reachable (show (H.induce (V2 H)).Adj ⟨s.1, hsC.1⟩ ⟨t.1, ht2⟩ from hst))⟩
                apply ht; refine ⟨htC, hqs.trans (SimpleGraph.Adj.reachable ?_)⟩
                rw [SimpleGraph.deleteEdges_adj]
                refine ⟨hst, fun hmem => ?_⟩
                rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
                rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact s.2 (congrArg Subtype.val h1)
                  · exact t.2 (congrArg Subtype.val h2)
                · rcases hmem with ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact t.2 (congrArg Subtype.val h2)
                  · exact s.2 (congrArg Subtype.val h1)
            have hc1u : Hdel.Adj ⟨c1, hC_not_v c1 hc1⟩ ⟨u.1, fun h => hvu (Subtype.ext h.symm)⟩ := by
              rw [SimpleGraph.deleteEdges_adj]
              refine ⟨ha1, fun hmem => ?_⟩
              rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
              have h3' : 3 ≤ (H.neighborSet u.1).ncard := u.2
              rcases hmem with ⟨_, h2⟩ | ⟨_, h2⟩
              · have h2' : (H.neighborSet y₀).ncard = 2 := hy2
                have heq2 : u.1 = y₀ := congrArg Subtype.val h2
                rw [← heq2] at h2'; omega
              · have h2' : (H.neighborSet x₀).ncard = 2 := hx₀2
                have heq2 : u.1 = x₀ := congrArg Subtype.val h2
                rw [← heq2] at h2'; omega
            have hc2w : Hdel.Adj ⟨c2, hC_not_v c2 hc2⟩ ⟨w.1, fun h => hvw (Subtype.ext h.symm)⟩ := by
              rw [SimpleGraph.deleteEdges_adj]
              refine ⟨ha2, fun hmem => ?_⟩
              rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
              have h3' : 3 ≤ (H.neighborSet w.1).ncard := w.2
              rcases hmem with ⟨_, h2⟩ | ⟨_, h2⟩
              · have h2' : (H.neighborSet y₀).ncard = 2 := hy2
                have heq2 : w.1 = y₀ := congrArg Subtype.val h2
                rw [← heq2] at h2'; omega
              · have h2' : (H.neighborSet x₀).ncard = 2 := hx₀2
                have heq2 : w.1 = x₀ := congrArg Subtype.val h2
                rw [← heq2] at h2'; omega
            rcases hhit ⟨c1, hc1⟩ with h1x | h1y <;> rcases hhit ⟨c2, hc2⟩ with h2x | h2y
            · exact absurd ⟨h1x, h2x⟩ (hnot_both ⟨x₀, hx₀C⟩ ⟨y₀, hy₀C⟩ (Or.inl ⟨rfl, rfl⟩))
            · obtain ⟨r1⟩ := h1x; obtain ⟨r2⟩ := h2y
              have hA : Hdel.Reachable ⟨x₀, hx₀_v⟩ ⟨c1, hC_not_v c1 hc1⟩ := ⟨r1.reverse.map embCdel⟩
              have hB : Hdel.Reachable ⟨c2, hC_not_v c2 hc2⟩ ⟨y₀, hy₀_v⟩ := ⟨r2.map embCdel⟩
              exact ((hA.trans (SimpleGraph.Adj.reachable hc1u)).trans huw_alt).trans
                ((SimpleGraph.Adj.reachable hc2w.symm).trans hB)
            · obtain ⟨r1⟩ := h1y; obtain ⟨r2⟩ := h2x
              have hA : Hdel.Reachable ⟨x₀, hx₀_v⟩ ⟨c2, hC_not_v c2 hc2⟩ := ⟨r2.reverse.map embCdel⟩
              have hB : Hdel.Reachable ⟨c1, hC_not_v c1 hc1⟩ ⟨y₀, hy₀_v⟩ := ⟨r1.map embCdel⟩
              exact ((hA.trans (SimpleGraph.Adj.reachable hc2w)).trans huw_alt.symm).trans
                ((SimpleGraph.Adj.reachable hc1u.symm).trans hB)
            · exact absurd ⟨h1y, h2y⟩ (hnot_both ⟨y₀, hy₀C⟩ ⟨x₀, hx₀C⟩ (Or.inr ⟨rfl, rfl⟩))
      by_cases ha3 : a ∈ V3 H
      · by_cases hb3 : b ∈ V3 H
        · -- Case A: both a, b ∈ V3 H!
          let u : V3 H := ⟨a, ha3⟩
          let w : V3 H := ⟨b, hb3⟩
          have huw : u ≠ w := fun h => H.ne_of_adj hab (congrArg Subtype.val h)
          refine hcard_sub2 u w fun v hvu hvw => ?_
          have ha_v : a ≠ v.1 := fun h => hvu (Subtype.ext h.symm)
          have hb_v : b ≠ v.1 := fun h => hvw (Subtype.ext h.symm)
          refine ⟨a, b, ha_v, hb_v, rfl, hab, not_isBridge_of_alt_path ?_⟩
          exact hlift_walk v u w ha_v hb_v hvu.symm hvw.symm huw
            (fun p q hne heq => hne (by
              rw [Sym2.eq_iff] at heq ⊢
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
              · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩))
            (fun _ _ _ _ _ _ _ _ z _ =>
              ⟨fun h => by have h2' : (H.neighborSet z.1).ncard = 2 := z.2; have h3' : 3 ≤ (H.neighborSet a).ncard := ha3; rw [h] at h2'; omega,
               fun h => by have h2' : (H.neighborSet z.1).ncard = 2 := z.2; have h3' : 3 ≤ (H.neighborSet b).ncard := hb3; rw [h] at h2'; omega⟩)
        · have hb2 : b ∈ V2 H := by
            have := hHmin2 b; change ¬ (3 ≤ (H.neighborSet b).ncard) at hb3
            change (H.neighborSet b).ncard = 2; omega
          exact hcase_v2 b a Sym2.eq_swap hab.symm hb2
      · have ha2 : a ∈ V2 H := by
          have := hHmin2 a; change ¬ (3 ≤ (H.neighborSet a).ncard) at ha3
          change (H.neighborSet a).ncard = 2; omega
        exact hcase_v2 a b rfl hab ha2
  calc (V3F.card - 2) * H.edgeFinset.card
      = ∑ _e ∈ H.edgeFinset, (V3F.card - 2) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ e ∈ H.edgeFinset, (V3F.filter fun v => NonBridgeInDel H v e).card := Finset.sum_le_sum hper_e

/-- Upper bound for `phi3 G` when `G` is 2-connected, K4-minor-free, all degrees in `{2, 3}`, and `4 ≤ |V3 G|`. -/
private lemma phi3_G_upper_bound {V : Type} [Fintype V]
    {G : SimpleGraph V}
    (hGnotK4 : ¬ HasK4Minor G)
    (hGconn : G.Connected)
    (hG2conn : ∀ c : V, (G.induce {u : V | u ≠ c}).Connected)
    (hGdeg23 : ∀ v : V, (G.neighborSet v).ncard = 2 ∨ (G.neighborSet v).ncard = 3)
    (hV3_4 : 4 ≤ Fintype.card (V3 G)) :
    phi3 G + 1 ≤ ((Finset.univ.filter fun v : V => (G.neighborSet v).ncard = 3).card - 2) * G.edgeFinset.card := by
  have hGmin2 : ∀ v : V, 2 ≤ (G.neighborSet v).ncard := fun v => by rcases hGdeg23 v with h | h <;> omega
  let V3F : Finset V := Finset.univ.filter fun v : V => (G.neighborSet v).ncard = 3
  have hV3_eq : ∀ v : V, v ∈ V3F ↔ v ∈ V3 G := by
    intro v; simp only [V3F, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hGdeg23 v with h | h <;> exact ⟨fun h3 => by change 3 ≤ _; omega, fun h3 => by change 3 ≤ _ at h3; omega⟩
  have hV3F_card : V3F.card = Fintype.card (V3 G) := by
    have : Fintype.card (V3 G) = (Finset.univ.filter fun v : V => v ∈ V3 G).card := Fintype.card_subtype _
    rw [this]; congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hV3_eq v
  have hm4 : 4 ≤ V3F.card := by omega
  have hV3_two : ∃ a b : V, a ≠ b ∧ a ∈ V3 G ∧ b ∈ V3 G := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < V3F.card)
    exact ⟨a, b, hab, (hV3_eq a).mp ha, (hV3_eq b).mp hb⟩
  -- Part 1: For EVERY edge e ∈ G.edgeFinset, ∃ u ≠ w ∈ V3F both failing NonBridgeInDel!
  have hper_e_fail : ∀ e ∈ G.edgeFinset, ∃ u w : V, u ≠ w ∧ u ∈ V3F ∧ w ∈ V3F ∧
      ¬ NonBridgeInDel G u e ∧ ¬ NonBridgeInDel G w e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
      have hfail_direct : ∀ x y : V, s(a, b) = s(x, y) → ¬ NonBridgeInDel G x s(a, b) := by
        intro x y hsym ⟨a', b', ha', hb', heq, _, _⟩
        have h := hsym.symm.trans heq
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact ha' h1.symm
        · exact hb' h1.symm
      have hfail_v2 : ∀ x₀ y₀ : V, s(a, b) = s(x₀, y₀) → G.Adj x₀ y₀ → x₀ ∈ V2 G →
          ∃ u w : V, u ≠ w ∧ u ∈ V3F ∧ w ∈ V3F ∧
            ¬ NonBridgeInDel G u s(a, b) ∧ ¬ NonBridgeInDel G w s(a, b) := by
        intro x₀ y₀ hsym hxy hx₀2
        obtain ⟨c1, c2, u, w, huw, hc1, hc2, hu3, hw3, ha1, ha2, hBdy, hC_conn, hC_tree⟩ :=
          bare_comp_endpoints hGconn hG2conn hGmin2 hV3_two ⟨x₀, hx₀2⟩
        let C : Set V := {x : V | ∃ hx : x ∈ V2 G, (G.induce (V2 G)).Reachable ⟨x₀, hx₀2⟩ ⟨x, hx⟩}
        have hx₀C : x₀ ∈ C := ⟨hx₀2, SimpleGraph.Reachable.refl _⟩
        -- Helper: deleting one endpoint (u_del) makes s(x₀, y₀) fail NonBridgeInDel!
        have hfail_end : ∀ (u_del w_keep c_keep : V),
            u_del ∈ V3 G → w_keep ∈ V3 G → u_del ≠ w_keep → c_keep ∈ C → G.Adj c_keep w_keep →
            (∀ c ∈ C, ∀ t ∈ V3 G, G.Adj c t → t ≠ u_del → c = c_keep ∧ t = w_keep) →
            ¬ NonBridgeInDel G u_del s(a, b) := by
          intro u_del w_keep c_keep hu_del hw_keep huw_dk hc_keep hck_adj huniq_keep
          rintro ⟨a', b', ha', hb', heq, hab', hnbr⟩
          have hsym' : s(x₀, y₀) = s(a', b') := hsym.symm.trans heq
          have hx₀_ne : x₀ ≠ u_del := fun h => by
            have h2' : (G.neighborSet x₀).ncard = 2 := hx₀2; have h3' : 3 ≤ (G.neighborSet u_del).ncard := hu_del
            rw [h] at h2'; omega
          have hy₀_ne : y₀ ≠ u_del := by
            rw [Sym2.eq_iff] at hsym'
            rcases hsym' with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hb'; exact ha'
          have hbridge_xy : (G.induce {v : V | v ≠ u_del}).IsBridge s(⟨x₀, hx₀_ne⟩, ⟨y₀, hy₀_ne⟩) → False := by
            intro hbr; apply hnbr
            have hEq : s(⟨a', ha'⟩, ⟨b', hb'⟩) = (s(⟨x₀, hx₀_ne⟩, ⟨y₀, hy₀_ne⟩) : Sym2 {v : V | v ≠ u_del}) := by
              rw [Sym2.eq_iff] at hsym' ⊢
              rcases hsym' with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩
              · exact Or.inr ⟨Subtype.ext h2.symm, Subtype.ext h1.symm⟩
            exact hEq ▸ hbr
          apply hbridge_xy
          by_cases hy3 : y₀ ∈ V3 G
          · have ⟨hx_ck, hy_wk⟩ := huniq_keep x₀ hx₀C y₀ hy3 hxy hy₀_ne
            refine isBridge_of_unique_cut_edge {z : {v : V | v ≠ u_del} | z.1 ∈ C} hx₀C
              (fun h => by have h2' : (G.neighborSet y₀).ncard = 2 := h.1; have h3' : 3 ≤ (G.neighborSet y₀).ncard := hy3; omega) ?_
            intro p hp q hq hpq
            have hq3 : q.1 ∈ V3 G := by
              by_contra hq3
              have hq2 : q.1 ∈ V2 G := by
                have := hGmin2 q.1; change ¬ (3 ≤ (G.neighborSet q.1).ncard) at hq3
                change (G.neighborSet q.1).ncard = 2; omega
              exact hq ⟨hq2, hp.2.trans (SimpleGraph.Adj.reachable (show (G.induce (V2 G)).Adj ⟨p.1, hp.1⟩ ⟨q.1, hq2⟩ from hpq))⟩
            have ⟨hp_ck, hq_wk⟩ := huniq_keep p.1 hp q.1 hq3 hpq q.2
            exact ⟨Subtype.ext (hp_ck.trans hx_ck.symm), Subtype.ext (hq_wk.trans hy_wk.symm)⟩
          · have hy2 : y₀ ∈ V2 G := by
              have := hGmin2 y₀; change ¬ (3 ≤ (G.neighborSet y₀).ncard) at hy3
              change (G.neighborSet y₀).ncard = 2; omega
            have hy₀C : y₀ ∈ C := ⟨hy2, SimpleGraph.Adj.reachable (show (G.induce (V2 G)).Adj ⟨x₀, hx₀2⟩ ⟨y₀, hy2⟩ from hxy)⟩
            let T' := (G.induce C).deleteEdges {s(⟨x₀, hx₀C⟩, ⟨y₀, hy₀C⟩)}
            have hnot_xy : ¬ T'.Reachable ⟨x₀, hx₀C⟩ ⟨y₀, hy₀C⟩ :=
              tree_all_bridges hC_conn hC_tree (show (G.induce C).Adj ⟨x₀, hx₀C⟩ ⟨y₀, hy₀C⟩ from hxy)
            -- Either c_keep does NOT reach x₀ in T', or c_keep does NOT reach y₀ in T'!
            by_cases hcx : T'.Reachable ⟨c_keep, hc_keep⟩ ⟨x₀, hx₀C⟩
            · have hcy : ¬ T'.Reachable ⟨c_keep, hc_keep⟩ ⟨y₀, hy₀C⟩ := fun h => hnot_xy (hcx.symm.trans h)
              -- Cut set S = {z ∈ C | T'.Reachable y₀ z}! Notice y₀ ∈ S, x₀ ∉ S, c_keep ∉ S!
              have hbr_yx : (G.induce {v : V | v ≠ u_del}).IsBridge s(⟨y₀, hy₀_ne⟩, ⟨x₀, hx₀_ne⟩) := by
                refine isBridge_of_unique_cut_edge
                  {z : {v : V | v ≠ u_del} | ∃ hz : z.1 ∈ C, T'.Reachable ⟨y₀, hy₀C⟩ ⟨z.1, hz⟩}
                  ⟨hy₀C, SimpleGraph.Reachable.refl _⟩
                  (by rintro ⟨_, hr⟩; exact hnot_xy hr.symm) ?_
                intro p ⟨hpC, hpy⟩ q hq hpq
                by_cases hq3 : q.1 ∈ V3 G
                · have ⟨hp_ck, _⟩ := huniq_keep p.1 hpC q.1 hq3 hpq q.2
                  have hpeq : (⟨p.1, hpC⟩ : C) = ⟨c_keep, hc_keep⟩ := Subtype.ext hp_ck
                  exfalso; exact hcy (hpeq ▸ hpy.symm)
                · have hq2 : q.1 ∈ V2 G := by
                    have := hGmin2 q.1; change ¬ (3 ≤ (G.neighborSet q.1).ncard) at hq3
                    change (G.neighborSet q.1).ncard = 2; omega
                  have hqC : q.1 ∈ C := ⟨hq2, hpC.2.trans (SimpleGraph.Adj.reachable (show (G.induce (V2 G)).Adj ⟨p.1, hpC.1⟩ ⟨q.1, hq2⟩ from hpq))⟩
                  have heq_e : s((⟨p.1, hpC⟩ : C), ⟨q.1, hqC⟩) = s(⟨x₀, hx₀C⟩, ⟨y₀, hy₀C⟩) := by
                    by_contra hne
                    exact hq ⟨hqC, hpy.trans (SimpleGraph.Adj.reachable (by rw [SimpleGraph.deleteEdges_adj]; exact ⟨hpq, by simpa using hne⟩))⟩
                  rw [Sym2.eq_iff] at heq_e
                  rcases heq_e with ⟨h1, _⟩ | ⟨h1, h2⟩
                  · exfalso; exact hnot_xy ((h1 ▸ hpy : T'.Reachable ⟨y₀, hy₀C⟩ ⟨x₀, hx₀C⟩).symm)
                  · exact ⟨Subtype.ext (show p.1 = y₀ from congrArg Subtype.val h1),
                      Subtype.ext (show q.1 = x₀ from congrArg Subtype.val h2)⟩
              simpa [Sym2.eq_swap] using hbr_yx
            · refine isBridge_of_unique_cut_edge
                {z : {v : V | v ≠ u_del} | ∃ hz : z.1 ∈ C, T'.Reachable ⟨x₀, hx₀C⟩ ⟨z.1, hz⟩}
                ⟨hx₀C, SimpleGraph.Reachable.refl _⟩
                (by rintro ⟨_, hr⟩; exact hnot_xy hr) ?_
              intro p ⟨hpC, hpx⟩ q hq hpq
              by_cases hq3 : q.1 ∈ V3 G
              · have ⟨hp_ck, _⟩ := huniq_keep p.1 hpC q.1 hq3 hpq q.2
                have hpeq : (⟨p.1, hpC⟩ : C) = ⟨c_keep, hc_keep⟩ := Subtype.ext hp_ck
                exfalso; exact hcx (hpeq ▸ hpx.symm)
              · have hq2 : q.1 ∈ V2 G := by
                  have := hGmin2 q.1; change ¬ (3 ≤ (G.neighborSet q.1).ncard) at hq3
                  change (G.neighborSet q.1).ncard = 2; omega
                have hqC : q.1 ∈ C := ⟨hq2, hpC.2.trans (SimpleGraph.Adj.reachable (show (G.induce (V2 G)).Adj ⟨p.1, hpC.1⟩ ⟨q.1, hq2⟩ from hpq))⟩
                have heq_e : s((⟨p.1, hpC⟩ : C), ⟨q.1, hqC⟩) = s(⟨x₀, hx₀C⟩, ⟨y₀, hy₀C⟩) := by
                  by_contra hne
                  exact hq ⟨hqC, hpx.trans (SimpleGraph.Adj.reachable (by rw [SimpleGraph.deleteEdges_adj]; exact ⟨hpq, by simpa using hne⟩))⟩
                rw [Sym2.eq_iff] at heq_e
                rcases heq_e with ⟨h1, h2⟩ | ⟨h1, _⟩
                · exact ⟨Subtype.ext (show p.1 = x₀ from congrArg Subtype.val h1),
                    Subtype.ext (show q.1 = y₀ from congrArg Subtype.val h2)⟩
                · exfalso; exact hnot_xy (h1 ▸ hpx)
        refine ⟨u, w, huw, (hV3_eq u).mpr hu3, (hV3_eq w).mpr hw3, ?_, ?_⟩
        · refine hfail_end u w c2 hu3 hw3 huw hc2 ha2 fun c hc t ht hct htu => ?_
          have hm : (c, t) ∈ ({(c1, u), (c2, w)} : Finset (V × V)) := by
            rw [← hBdy]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, ht, hct⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2
          · exact absurd (congrArg Prod.snd h1) htu
          · exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
        · refine hfail_end w u c1 hw3 hu3 huw.symm hc1 ha1 fun c hc t ht hct htw => ?_
          have hm : (c, t) ∈ ({(c1, u), (c2, w)} : Finset (V × V)) := by
            rw [← hBdy]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, ht, hct⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2
          · exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
          · exact absurd (congrArg Prod.snd h2) htw
      by_cases ha3 : a ∈ V3 G
      · by_cases hb3 : b ∈ V3 G
        · exact ⟨a, b, G.ne_of_adj hab, (hV3_eq a).mpr ha3, (hV3_eq b).mpr hb3,
            hfail_direct a b rfl, hfail_direct b a Sym2.eq_swap⟩
        · have hb2 : b ∈ V2 G := by
            have := hGmin2 b; change ¬ (3 ≤ (G.neighborSet b).ncard) at hb3
            change (G.neighborSet b).ncard = 2; omega
          exact hfail_v2 b a Sym2.eq_swap hab.symm hb2
      · have ha2 : a ∈ V2 G := by
          have := hGmin2 a; change ¬ (3 ≤ (G.neighborSet a).ncard) at ha3
          change (G.neighborSet a).ncard = 2; omega
        exact hfail_v2 a b rfl hab ha2
  -- Part 2: Find a special edge e₀ ∈ G.edgeFinset failing at 3 distinct V3F vertices!
  let S := homeoGraph G
  have hS_noK4 : ¬ HasK4Minor S := by
    intro hSK4
    let eU : S ≃g S.induce (Set.univ : Set (V3 G)) :=
      { toFun := fun x => ⟨x, trivial⟩, invFun := fun x => x.1,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
    have hGK4_u : HasK4Minor (G.induce (Set.univ : Set V)) :=
      lift_k4_from_subhomeo hGconn hG2conn hGmin2 hV3_two (U := Set.univ) (S := Set.univ)
        (fun _ => trivial) (S.induce Set.univ)
        (fun u w huw => by
          rcases huw.2 with hdir | ⟨c1, c2, hr, h1, h2⟩
          · exact Or.inl hdir
          · exact Or.inr ⟨c1, c2, hr, fun _ _ => trivial, h1, h2⟩)
        (hasK4Minor_of_iso eU hSK4)
    let eG : G.induce (Set.univ : Set V) ≃g G :=
      { toFun := fun x => x.1, invFun := fun x => ⟨x, trivial⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
    exact hGnotK4 (hasK4Minor_of_iso eG hGK4_u)
  obtain ⟨x, hx_S_le2⟩ := dirac_min_deg_le_two (by omega : 3 ≤ Fintype.card (V3 G)) S hS_noK4
  -- Exit map for neighbors of any v : V3 G!
  have hexit_all : ∀ (v : V3 G) (z : V), G.Adj v.1 z →
      ∃ (y : V3 G), y ≠ v ∧ S.Adj v y ∧
        ((z = y.1 ∧ G.Adj v.1 y.1) ∨
         (∃ (hz2 : z ∈ V2 G) (c2 : V2 G),
           (G.induce (V2 G)).Reachable ⟨z, hz2⟩ c2 ∧ G.Adj y.1 c2.1 ∧
           ∀ (c : V2 G) (t : V3 G), (G.induce (V2 G)).Reachable ⟨z, hz2⟩ c → G.Adj t.1 c.1 →
             (c = ⟨z, hz2⟩ ∧ t = v) ∨ (c = c2 ∧ t = y))) :=
    fun v z h => bare_exit_of_adj hGconn hG2conn hGmin2 hV3_two v z h
  -- For x: 3 neighbors in G, at most 2 neighbors in S => 2 distinct neighbors z1 ≠ z2 of x have the SAME exit y!
  have hx_deg3 : (G.neighborFinset x.1).card = 3 := by
    have h3 : (G.neighborSet x.1).ncard = 3 := (Finset.mem_filter.mp ((hV3_eq x.1).mpr x.2)).2
    have hnc : (G.neighborSet x.1).ncard = (G.neighborFinset x.1).card := by
      simpa [SimpleGraph.coe_neighborFinset] using Set.ncard_coe_finset (G.neighborFinset x.1)
    omega
  have hx_S_card : (S.neighborFinset x).card ≤ 2 := by
    have hnc : (S.neighborSet x).ncard = (S.neighborFinset x).card := by
      simpa [SimpleGraph.coe_neighborFinset] using Set.ncard_coe_finset (S.neighborFinset x)
    omega
  choose exF hex_ne hex_S hex_case using fun (v : V3 G) (z : V) (hz : z ∈ G.neighborFinset v.1) =>
    hexit_all v z ((SimpleGraph.mem_neighborFinset _ _ _).mp hz)
  let fx : V → V3 G := fun z => if h : z ∈ G.neighborFinset x.1 then exF x z h else x
  have hfx_maps : Set.MapsTo fx (G.neighborFinset x.1) (S.neighborFinset x) := by
    intro z hz; rw [Finset.mem_coe] at hz; simp only [Finset.mem_coe, fx, dif_pos hz]
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (hex_S x z hz)
  obtain ⟨z1, hz1, z2, hz2, hz12, hfx12⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by omega) hfx_maps
  simp only [fx, dif_pos hz1, dif_pos hz2] at hfx12
  let y : V3 G := exF x z1 hz1
  have hyx : y ≠ x := hex_ne x z1 hz1
  have hfx2 : exF x z2 hz2 = y := hfx12.symm
  -- Pick the 3rd neighbor z3 of x.1!
  have hz3_pos : 0 < ((G.neighborFinset x.1).erase z1 |>.erase z2).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz12.symm, hz2⟩), Finset.card_erase_of_mem hz1]; omega
  obtain ⟨z3, hz3_er⟩ := Finset.card_pos.mp hz3_pos
  have hz32 : z3 ≠ z2 := (Finset.mem_erase.mp hz3_er).1
  have hz31 : z3 ≠ z1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz3_er).2).1
  have hz3 : z3 ∈ G.neighborFinset x.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz3_er).2).2
  have hx_nbs : ∀ z : V, G.Adj x.1 z → z = z1 ∨ z = z2 ∨ z = z3 := by
    intro z hz
    have hsub : ({z1, z2, z3} : Finset V) ⊆ G.neighborFinset x.1 := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl; exact hz1; exact hz2; exact hz3
    have hcard3 : ({z1, z2, z3} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hz12, hz31.symm]), Finset.card_pair hz32.symm]
    have hEq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem : z ∈ ({z1, z2, z3} : Finset V) := hEq ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hz
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  let a : V3 G := exF x z3 hz3
  have hax : a ≠ x := hex_ne x z3 hz3
  -- Helper: V2 component of a vertex z (empty if z ∉ V2 G)!
  let compZ : V → Set V := fun z =>
    {v : V | ∃ (hv2 : v ∈ V2 G) (hz2 : z ∈ V2 G), (G.induce (V2 G)).Reachable ⟨z, hz2⟩ ⟨v, hv2⟩}
  -- Helper: any edge leaving compZ z (where z ∈ N(u) with exit e) goes only to u.1 or e.1!
  have hcompZ_out : ∀ (u : V3 G) (z : V) (hz : z ∈ G.neighborFinset u.1) (p : V) (hp : p ∈ compZ z)
      (q : V) (hpq : G.Adj p q) (hq : q ∉ compZ z), q = u.1 ∨ q = (exF u z hz).1 := by
    intro u z hz p ⟨hp2, hz2, hrp⟩ q hpq hq
    by_cases hq3 : q ∈ V3 G
    · rcases hex_case u z hz with ⟨hz_eq, _⟩ | ⟨hz2', c2, _, _, huniq⟩
      · have h2' : (G.neighborSet z).ncard = 2 := hz2; have h3' : 3 ≤ (G.neighborSet (exF u z hz).1).ncard := (exF u z hz).2
        rw [hz_eq] at h2'; omega
      · rcases huniq ⟨p, hp2⟩ ⟨q, hq3⟩ hrp hpq.symm with ⟨_, hqu⟩ | ⟨_, hqe⟩
        · exact Or.inl (congrArg Subtype.val hqu)
        · exact Or.inr (congrArg Subtype.val hqe)
    · have hq2 : q ∈ V2 G := by
        have := hGmin2 q; change ¬ (3 ≤ (G.neighborSet q).ncard) at hq3
        change (G.neighborSet q).ncard = 2; omega
      exact absurd ⟨hq2, hz2, hrp.trans (SimpleGraph.Adj.reachable (show (G.induce (V2 G)).Adj ⟨p, hp2⟩ ⟨q, hq2⟩ from hpq))⟩ hq
  -- Helper: z ∈ compZ z ∨ z = (exF u z hz).1!
  have hz_in_or_eq : ∀ (u : V3 G) (z : V) (hz : z ∈ G.neighborFinset u.1),
      z ∈ compZ z ∨ z = (exF u z hz).1 := by
    intro u z hz
    rcases hex_case u z hz with ⟨h1, _⟩ | ⟨hz2, _, _, _, _⟩
    · exact Or.inr h1
    · exact Or.inl ⟨hz2, hz2, SimpleGraph.Reachable.refl _⟩
  -- 1. Prove a ≠ y!
  have hay : a ≠ y := by
    intro hay_eq
    let B0 : Set V := {v : V | v = x.1 ∨ v ∈ compZ z1 ∨ v ∈ compZ z2 ∨ v ∈ compZ z3}
    -- Pick t ∈ V3F \ {x.1, y.1} (nonempty since V3F.card >= 4)!
    have ht_pos : 0 < ((V3F.erase x.1).erase y.1).card := by
      have h1 : V3F.card - 2 ≤ ((V3F.erase x.1).erase y.1).card := by
        have ha1 : V3F.card - 1 ≤ (V3F.erase x.1).card := by
          rw [Finset.card_erase_of_mem ((hV3_eq x.1).mpr x.2)]
        have ha2 : (V3F.erase x.1).card - 1 ≤ ((V3F.erase x.1).erase y.1).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h => hyx (Subtype.ext h), (hV3_eq y.1).mpr y.2⟩)]
        omega
      omega
    obtain ⟨t, ht_er⟩ := Finset.card_pos.mp ht_pos
    have hty : t ≠ y.1 := (Finset.mem_erase.mp ht_er).1
    have htx : t ≠ x.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht_er).2).1
    have ht3 : t ∈ V3 G := (hV3_eq t).mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht_er).2).2
    have hxy_v : x.1 ≠ y.1 := fun h => hyx (Subtype.ext h.symm)
    obtain ⟨walk⟩ := (hG2conn y.1).preconnected ⟨x.1, hxy_v⟩ ⟨t, hty⟩
    have hxB0 : (⟨x.1, hxy_v⟩ : {v : V | v ≠ y.1}) ∈ {v : {v : V | v ≠ y.1} | v.1 ∈ B0} := Or.inl rfl
    have htB0 : (⟨t, hty⟩ : {v : V | v ≠ y.1}) ∉ {v : {v : V | v ≠ y.1} | v.1 ∈ B0} := by
      rintro (h | ⟨ht2, _, _⟩ | ⟨ht2, _, _⟩ | ⟨ht2, _, _⟩)
      · exact htx h
      · have h2' : (G.neighborSet t).ncard = 2 := ht2; have h3' : 3 ≤ (G.neighborSet t).ncard := ht3; omega
      · have h2' : (G.neighborSet t).ncard = 2 := ht2; have h3' : 3 ≤ (G.neighborSet t).ncard := ht3; omega
      · have h2' : (G.neighborSet t).ncard = 2 := ht2; have h3' : 3 ≤ (G.neighborSet t).ncard := ht3; omega
    obtain ⟨p, hp, q, hq, hpq⟩ := walk_crosses_set {v : {v : V | v ≠ y.1} | v.1 ∈ B0} walk hxB0 htB0
    rcases hp with hpx | hp1 | hp2 | hp3
    · rcases hx_nbs q.1 (hpx ▸ hpq) with h1 | h2 | h3
      · rcases hz_in_or_eq x z1 hz1 with h | h
        · exact hq (Or.inr (Or.inl (h1 ▸ h)))
        · exact q.2 (h1.trans h)
      · rcases hz_in_or_eq x z2 hz2 with h | h
        · exact hq (Or.inr (Or.inr (Or.inl (h2 ▸ h))))
        · exact q.2 (h2.trans (h.trans (congrArg Subtype.val hfx2)))
      · rcases hz_in_or_eq x z3 hz3 with h | h
        · exact hq (Or.inr (Or.inr (Or.inr (h3 ▸ h))))
        · exact q.2 (h3.trans (h.trans (congrArg Subtype.val hay_eq)))
    · rcases hcompZ_out x z1 hz1 p.1 hp1 q.1 hpq (fun h => hq (Or.inr (Or.inl h))) with h | h
      · exact hq (Or.inl h)
      · exact q.2 h
    · rcases hcompZ_out x z2 hz2 p.1 hp2 q.1 hpq (fun h => hq (Or.inr (Or.inr (Or.inl h)))) with h | h
      · exact hq (Or.inl h)
      · exact q.2 (h.trans (congrArg Subtype.val hfx2))
    · rcases hcompZ_out x z3 hz3 p.1 hp3 q.1 hpq (fun h => hq (Or.inr (Or.inr (Or.inr h)))) with h | h
      · exact hq (Or.inl h)
      · exact q.2 (h.trans (congrArg Subtype.val hay_eq))
  -- 2. Find the two distinct neighbors y_end1, y_end2 of y.1 coming from the two x-y bare paths!
  have hy_end_ex : ∀ (z : V) (hz : z ∈ G.neighborFinset x.1), exF x z hz = y →
      ∃ w ∈ G.neighborFinset y.1, (w = x.1 ∧ z = y.1) ∨ (w ∈ compZ z ∧ w ∈ V2 G) := by
    intro z hz hxy_eq
    rcases hex_case x z hz with ⟨hz_y, hdir⟩ | ⟨hz2, c2, hrc2, hc2y, _⟩
    · exact ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr (hxy_eq ▸ hdir.symm),
        Or.inl ⟨rfl, hz_y.trans (congrArg Subtype.val hxy_eq)⟩⟩
    · exact ⟨c2.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr (hxy_eq ▸ hc2y),
        Or.inr ⟨⟨c2.2, hz2, hrc2⟩, c2.2⟩⟩
  obtain ⟨y1, hy1_nb, hy1_c⟩ := hy_end_ex z1 hz1 rfl
  obtain ⟨y2, hy2_nb, hy2_c⟩ := hy_end_ex z2 hz2 hfx2
  have hy12 : y1 ≠ y2 := by
    intro heq
    rcases hy1_c with ⟨hy1x, hz1y⟩ | ⟨⟨_, hz1_2, hr1⟩, hy1_2⟩ <;>
    rcases hy2_c with ⟨hy2x, hz2y⟩ | ⟨⟨_, hz2_2, hr2⟩, hy2_2⟩
    · exact hz12 (hz1y.trans hz2y.symm)
    · have h3' : 3 ≤ (G.neighborSet x.1).ncard := x.2; have h2' : (G.neighborSet y2).ncard = 2 := hy2_2
      rw [← heq, hy1x] at h2'; omega
    · have h3' : 3 ≤ (G.neighborSet x.1).ncard := x.2; have h2' : (G.neighborSet y1).ncard = 2 := hy1_2
      rw [heq, hy2x] at h2'; omega
    · -- Both y1 ∈ compZ z1 and y1 = y2 ∈ compZ z2 => z1 and z2 are in the SAME V2 component!
      have hy_eq : (⟨y1, hy1_2⟩ : V2 G) = ⟨y2, hy2_2⟩ := Subtype.ext heq
      have hreach12 : (G.induce (V2 G)).Reachable ⟨z1, hz1_2⟩ ⟨z2, hz2_2⟩ :=
        hr1.trans (hy_eq.symm ▸ hr2.symm)
      rcases hex_case x z1 hz1 with ⟨h1, _⟩ | ⟨_, _, _, _, huniq1⟩
      · have h2' : (G.neighborSet z1).ncard = 2 := hz1_2
        have h3' : 3 ≤ (G.neighborSet (exF x z1 hz1).1).ncard := (exF x z1 hz1).2
        rw [h1] at h2'; omega
      · rcases huniq1 ⟨z2, hz2_2⟩ x hreach12 ((SimpleGraph.mem_neighborFinset _ _ _).mp hz2) with ⟨hc, _⟩ | ⟨_, hxy'⟩
        · exact hz12 (congrArg Subtype.val hc).symm
        · exact hyx hxy'.symm
  -- Pick the 3rd neighbor w3 of y.1!
  have hy_deg3 : (G.neighborFinset y.1).card = 3 := by
    have h3 : (G.neighborSet y.1).ncard = 3 := (Finset.mem_filter.mp ((hV3_eq y.1).mpr y.2)).2
    have hnc : (G.neighborSet y.1).ncard = (G.neighborFinset y.1).card := by
      simpa [SimpleGraph.coe_neighborFinset] using Set.ncard_coe_finset (G.neighborFinset y.1)
    omega
  have hw3_pos : 0 < ((G.neighborFinset y.1).erase y1 |>.erase y2).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy12.symm, hy2_nb⟩), Finset.card_erase_of_mem hy1_nb]; omega
  obtain ⟨w3, hw3_er⟩ := Finset.card_pos.mp hw3_pos
  have hw32 : w3 ≠ y2 := (Finset.mem_erase.mp hw3_er).1
  have hw31 : w3 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw3_er).2).1
  have hw3 : w3 ∈ G.neighborFinset y.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw3_er).2).2
  have hy_nbs : ∀ w : V, G.Adj y.1 w → w = y1 ∨ w = y2 ∨ w = w3 := by
    intro w hw
    have hsub : ({y1, y2, w3} : Finset V) ⊆ G.neighborFinset y.1 := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl; exact hy1_nb; exact hy2_nb; exact hw3
    have hcard3 : ({y1, y2, w3} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hy12, hw31.symm]), Finset.card_pair hw32.symm]
    have hEq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem : w ∈ ({y1, y2, w3} : Finset V) := hEq ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hw
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  let b : V3 G := exF y w3 hw3
  have hby : b ≠ y := hex_ne y w3 hw3
  -- Prove b ≠ x!
  have hbx : b ≠ x := by
    intro hbx_eq
    rcases hex_case y w3 hw3 with ⟨hw_b, hdir⟩ | ⟨hw3_2, c_x, hrcx, hcx_adj, huniq_w⟩
    · have hw_x : w3 = x.1 := hw_b.trans (congrArg Subtype.val hbx_eq)
      have hdir' : G.Adj y.1 b.1 := hdir
      have hy_adj_x : G.Adj x.1 y.1 := (hbx_eq ▸ hdir').symm
      rcases hx_nbs y.1 hy_adj_x with h | h | h
      · rcases hy1_c with ⟨hy1x, _⟩ | ⟨⟨_, hz1_2, _⟩, _⟩
        · exact hw31 (hw_x.trans hy1x.symm)
        · have h2' : (G.neighborSet z1).ncard = 2 := hz1_2; have h3' : 3 ≤ (G.neighborSet y.1).ncard := y.2
          rw [← h] at h2'; omega
      · rcases hy2_c with ⟨hy2x, _⟩ | ⟨⟨_, hz2_2, _⟩, _⟩
        · exact hw32 (hw_x.trans hy2x.symm)
        · have h2' : (G.neighborSet z2).ncard = 2 := hz2_2; have h3' : 3 ≤ (G.neighborSet y.1).ncard := y.2
          rw [← h] at h2'; omega
      · rcases hex_case x z3 hz3 with ⟨h1, _⟩ | ⟨hz3_2, _, _, _, _⟩
        · exact hay (Subtype.ext (h1.symm.trans h.symm))
        · have h2' : (G.neighborSet z3).ncard = 2 := hz3_2; have h3' : 3 ≤ (G.neighborSet y.1).ncard := y.2
          rw [← h] at h2'; omega
    · have hcx_adj' : G.Adj b.1 c_x.1 := hcx_adj
      have hcx_nb : G.Adj x.1 c_x.1 := hbx_eq ▸ hcx_adj'
      rcases hx_nbs c_x.1 hcx_nb with h1 | h2 | h3
      · rcases hy1_c with ⟨_, hz1y⟩ | ⟨⟨hy1_2, hz1_2, hr1⟩, _⟩
        · have h2' : (G.neighborSet c_x.1).ncard = 2 := c_x.2; have h3' : 3 ≤ (G.neighborSet y.1).ncard := y.2
          rw [h1, hz1y] at h2'; omega
        · have hceq : c_x = ⟨z1, hz1_2⟩ := Subtype.ext h1
          have hreach : (G.induce (V2 G)).Reachable ⟨w3, hw3_2⟩ ⟨y1, hy1_2⟩ :=
            hrcx.trans (hceq.symm ▸ hr1)
          rcases huniq_w ⟨y1, hy1_2⟩ y hreach ((SimpleGraph.mem_neighborFinset _ _ _).mp hy1_nb) with ⟨hc, _⟩ | ⟨_, hby'⟩
          · exact hw31 (congrArg Subtype.val hc).symm
          · exact hby hby'.symm
      · rcases hy2_c with ⟨_, hz2y⟩ | ⟨⟨hy2_2, hz2_2, hr2⟩, _⟩
        · have h2' : (G.neighborSet c_x.1).ncard = 2 := c_x.2; have h3' : 3 ≤ (G.neighborSet y.1).ncard := y.2
          rw [h2, hz2y] at h2'; omega
        · have hceq : c_x = ⟨z2, hz2_2⟩ := Subtype.ext h2
          have hreach : (G.induce (V2 G)).Reachable ⟨w3, hw3_2⟩ ⟨y2, hy2_2⟩ :=
            hrcx.trans (hceq.symm ▸ hr2)
          rcases huniq_w ⟨y2, hy2_2⟩ y hreach ((SimpleGraph.mem_neighborFinset _ _ _).mp hy2_nb) with ⟨hc, _⟩ | ⟨_, hby'⟩
          · exact hw32 (congrArg Subtype.val hc).symm
          · exact hby hby'.symm
      · rcases hex_case x z3 hz3 with ⟨hz3_a, _⟩ | ⟨hz3_2, c3, hrc3, hc3a, _⟩
        · have h2' : (G.neighborSet c_x.1).ncard = 2 := c_x.2
          have h3' : 3 ≤ (G.neighborSet (exF x z3 hz3).1).ncard := (exF x z3 hz3).2
          rw [h3, hz3_a] at h2'; omega
        · have hceq : c_x = ⟨z3, hz3_2⟩ := Subtype.ext h3
          have hreach : (G.induce (V2 G)).Reachable ⟨w3, hw3_2⟩ c3 := hrcx.trans (hceq.symm ▸ hrc3)
          rcases huniq_w c3 a hreach hc3a with ⟨_, hay'⟩ | ⟨_, hba'⟩
          · exact hay hay'
          · exact hax (hba'.trans hbx_eq)
  -- Prove b ≠ a!
  have hba : b ≠ a := by
    intro hba_eq
    let B1 : Set V := {v : V | v = x.1 ∨ v = y.1 ∨ v ∈ compZ z1 ∨ v ∈ compZ z2 ∨ v ∈ compZ z3 ∨ v ∈ compZ w3}
    -- Pick t ∈ V3F \ {x.1, y.1, a.1} (nonempty since V3F.card >= 4)!
    have ht_pos : 0 < (((V3F.erase x.1).erase y.1).erase a.1).card := by
      have h1 : (V3F.erase x.1).card = V3F.card - 1 := Finset.card_erase_of_mem ((hV3_eq x.1).mpr x.2)
      have h2 : ((V3F.erase x.1).erase y.1).card = (V3F.erase x.1).card - 1 :=
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h => hyx (Subtype.ext h), (hV3_eq y.1).mpr y.2⟩)
      have h3 : (((V3F.erase x.1).erase y.1).erase a.1).card = ((V3F.erase x.1).erase y.1).card - 1 :=
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h => hay (Subtype.ext h),
          Finset.mem_erase.mpr ⟨fun h => hax (Subtype.ext h), (hV3_eq a.1).mpr a.2⟩⟩)
      omega
    obtain ⟨t, ht_er⟩ := Finset.card_pos.mp ht_pos
    have hta : t ≠ a.1 := (Finset.mem_erase.mp ht_er).1
    have hty : t ≠ y.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht_er).2).1
    have htx : t ≠ x.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht_er).2).2).1
    have ht3 : t ∈ V3 G := (hV3_eq t).mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht_er).2).2).2
    have hxa_v : x.1 ≠ a.1 := fun h => hax (Subtype.ext h.symm)
    obtain ⟨walk⟩ := (hG2conn a.1).preconnected ⟨x.1, hxa_v⟩ ⟨t, hta⟩
    have hxB1 : (⟨x.1, hxa_v⟩ : {v : V | v ≠ a.1}) ∈ {v : {v : V | v ≠ a.1} | v.1 ∈ B1} := Or.inl rfl
    have htB1 : (⟨t, hta⟩ : {v : V | v ≠ a.1}) ∉ {v : {v : V | v ≠ a.1} | v.1 ∈ B1} := by
      rintro (h | h | ⟨ht2, _, _⟩ | ⟨ht2, _, _⟩ | ⟨ht2, _, _⟩ | ⟨ht2, _, _⟩)
      · exact htx h
      · exact hty h
      · have h2' : (G.neighborSet t).ncard = 2 := ht2; have h3' : 3 ≤ (G.neighborSet t).ncard := ht3; omega
      · have h2' : (G.neighborSet t).ncard = 2 := ht2; have h3' : 3 ≤ (G.neighborSet t).ncard := ht3; omega
      · have h2' : (G.neighborSet t).ncard = 2 := ht2; have h3' : 3 ≤ (G.neighborSet t).ncard := ht3; omega
      · have h2' : (G.neighborSet t).ncard = 2 := ht2; have h3' : 3 ≤ (G.neighborSet t).ncard := ht3; omega
    obtain ⟨p, hp, q, hq, hpq⟩ := walk_crosses_set {v : {v : V | v ≠ a.1} | v.1 ∈ B1} walk hxB1 htB1
    rcases hp with hpx | hpy | hp1 | hp2 | hp3 | hpw
    · rcases hx_nbs q.1 (hpx ▸ hpq) with h1 | h2 | h3
      · rcases hz_in_or_eq x z1 hz1 with h | h
        · exact hq (Or.inr (Or.inr (Or.inl (h1 ▸ h))))
        · exact hq (Or.inr (Or.inl (h1.trans h)))
      · rcases hz_in_or_eq x z2 hz2 with h | h
        · exact hq (Or.inr (Or.inr (Or.inr (Or.inl (h2 ▸ h)))))
        · exact hq (Or.inr (Or.inl (h2.trans (h.trans (congrArg Subtype.val hfx2)))))
      · rcases hz_in_or_eq x z3 hz3 with h | h
        · exact hq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h3 ▸ h))))))
        · exact q.2 (h3.trans h)
    · rcases hy_nbs q.1 (hpy ▸ hpq) with h1 | h2 | h3
      · rcases hy1_c with ⟨h1', _⟩ | ⟨h1', _⟩
        · exact hq (Or.inl (h1.trans h1'))
        · exact hq (Or.inr (Or.inr (Or.inl (h1 ▸ h1'))))
      · rcases hy2_c with ⟨h2', _⟩ | ⟨h2', _⟩
        · exact hq (Or.inl (h2.trans h2'))
        · exact hq (Or.inr (Or.inr (Or.inr (Or.inl (h2 ▸ h2')))))
      · rcases hz_in_or_eq y w3 hw3 with h | h
        · exact hq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h3 ▸ h))))))
        · exact q.2 (h3.trans (h.trans (congrArg Subtype.val hba_eq)))
    · rcases hcompZ_out x z1 hz1 p.1 hp1 q.1 hpq (fun h => hq (Or.inr (Or.inr (Or.inl h)))) with h | h
      · exact hq (Or.inl h)
      · exact hq (Or.inr (Or.inl h))
    · rcases hcompZ_out x z2 hz2 p.1 hp2 q.1 hpq (fun h => hq (Or.inr (Or.inr (Or.inr (Or.inl h))))) with h | h
      · exact hq (Or.inl h)
      · exact hq (Or.inr (Or.inl (h.trans (congrArg Subtype.val hfx2))))
    · rcases hcompZ_out x z3 hz3 p.1 hp3 q.1 hpq (fun h => hq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) with h | h
      · exact hq (Or.inl h)
      · exact q.2 h
    · rcases hcompZ_out y w3 hw3 p.1 hpw q.1 hpq (fun h => hq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) with h | h
      · exact hq (Or.inr (Or.inl h))
      · exact q.2 (h.trans (congrArg Subtype.val hba_eq))
  -- 3. Edge e₀ = s(y.1, w3) fails NonBridgeInDel at y.1, b.1, AND a.1 (3 distinct elements of V3F)!
  let e₀ : Sym2 V := s(y.1, w3)
  have he₀_mem : e₀ ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hw3)
  have hfail_a : ¬ NonBridgeInDel G a.1 e₀ := by
    let Blob : Set V := {v : V | v = x.1 ∨ v = y.1 ∨ v ∈ compZ z1 ∨ v ∈ compZ z2 ∨ v ∈ compZ z3}
    have hw3_not_Blob : w3 ∉ Blob := by
      rintro (hwx | hwy | ⟨hw2, hz1_2, hr1⟩ | ⟨hw2, hz2_2, hr2⟩ | ⟨hw2, hz3_2, hr3⟩)
      · rcases hex_case y w3 hw3 with ⟨hw_b, _⟩ | ⟨hw2, _, _, _, _⟩
        · exact hbx (Subtype.ext (hw_b.symm.trans hwx))
        · have h2' : (G.neighborSet w3).ncard = 2 := hw2; have h3' : 3 ≤ (G.neighborSet x.1).ncard := x.2
          rw [hwx] at h2'; omega
      · exact G.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hw3) hwy.symm
      · rcases hex_case x z1 hz1 with ⟨h1, _⟩ | ⟨_, _, _, _, huniq1⟩
        · have h2' : (G.neighborSet z1).ncard = 2 := hz1_2
          have h3' : 3 ≤ (G.neighborSet (exF x z1 hz1).1).ncard := (exF x z1 hz1).2
          rw [h1] at h2'; omega
        · rcases huniq1 ⟨w3, hw2⟩ y hr1 ((SimpleGraph.mem_neighborFinset _ _ _).mp hw3) with ⟨_, hyx'⟩ | ⟨hc, _⟩
          · exact hyx hyx'
          · rcases hy1_c with ⟨_, hz1y⟩ | ⟨⟨_, _, hr1'⟩, _⟩
            · have h2' : (G.neighborSet z1).ncard = 2 := hz1_2; have h3' : 3 ≤ (G.neighborSet y.1).ncard := y.2
              rw [hz1y] at h2'; omega
            · rcases huniq1 ⟨y1, _⟩ y hr1' ((SimpleGraph.mem_neighborFinset _ _ _).mp hy1_nb) with ⟨_, hyx'⟩ | ⟨hc', _⟩
              · exact hyx hyx'
              · exact hw31 (congrArg Subtype.val (hc.trans hc'.symm))
      · rcases hex_case x z2 hz2 with ⟨h1, _⟩ | ⟨_, _, _, _, huniq2⟩
        · have h2' : (G.neighborSet z2).ncard = 2 := hz2_2
          have h3' : 3 ≤ (G.neighborSet (exF x z2 hz2).1).ncard := (exF x z2 hz2).2
          rw [h1] at h2'; omega
        · rcases huniq2 ⟨w3, hw2⟩ y hr2 ((SimpleGraph.mem_neighborFinset _ _ _).mp hw3) with ⟨_, hyx'⟩ | ⟨hc, _⟩
          · exact hyx hyx'
          · rcases hy2_c with ⟨_, hz2y⟩ | ⟨⟨_, _, hr2'⟩, _⟩
            · have h2' : (G.neighborSet z2).ncard = 2 := hz2_2; have h3' : 3 ≤ (G.neighborSet y.1).ncard := y.2
              rw [hz2y] at h2'; omega
            · rcases huniq2 ⟨y2, _⟩ y hr2' ((SimpleGraph.mem_neighborFinset _ _ _).mp hy2_nb) with ⟨_, hyx'⟩ | ⟨hc', _⟩
              · exact hyx hyx'
              · exact hw32 (congrArg Subtype.val (hc.trans hc'.symm))
      · rcases hex_case x z3 hz3 with ⟨h1, _⟩ | ⟨_, _, _, _, huniq3⟩
        · have h2' : (G.neighborSet z3).ncard = 2 := hz3_2
          have h3' : 3 ≤ (G.neighborSet (exF x z3 hz3).1).ncard := (exF x z3 hz3).2
          rw [h1] at h2'; omega
        · rcases huniq3 ⟨w3, hw2⟩ y hr3 ((SimpleGraph.mem_neighborFinset _ _ _).mp hw3) with ⟨_, hyx'⟩ | ⟨_, hya'⟩
          · exact hyx hyx'
          · exact hay hya'.symm
    rintro ⟨a', b', ha', hb', heq, _, hnbr⟩
    have hy_ne_a : y.1 ≠ a.1 := fun h => hay (Subtype.ext h.symm)
    have hw3_ne_a : w3 ≠ a.1 := by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hb'; exact ha'
    have hbr : (G.induce {v : V | v ≠ a.1}).IsBridge s(⟨y.1, hy_ne_a⟩, ⟨w3, hw3_ne_a⟩) := by
      refine isBridge_of_unique_cut_edge {v : {u : V | u ≠ a.1} | v.1 ∈ Blob} (Or.inr (Or.inl rfl)) hw3_not_Blob ?_
      intro p hp q hq hpq
      rcases hp with hpx | hpy | hp1 | hp2 | hp3
      · rcases hx_nbs q.1 (hpx ▸ hpq) with h1 | h2 | h3
        · rcases hz_in_or_eq x z1 hz1 with h | h
          · exact absurd (Or.inr (Or.inr (Or.inl (h1 ▸ h)))) hq
          · exact absurd (Or.inr (Or.inl (h1.trans h))) hq
        · rcases hz_in_or_eq x z2 hz2 with h | h
          · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl (h2 ▸ h))))) hq
          · exact absurd (Or.inr (Or.inl (h2.trans (h.trans (congrArg Subtype.val hfx2))))) hq
        · rcases hz_in_or_eq x z3 hz3 with h | h
          · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (h3 ▸ h))))) hq
          · exact absurd (h3.trans h) q.2
      · rcases hy_nbs q.1 (hpy ▸ hpq) with h1 | h2 | h3
        · rcases hy1_c with ⟨hy1x, _⟩ | ⟨hy1c, _⟩
          · exact absurd (Or.inl (h1.trans hy1x)) hq
          · exact absurd (Or.inr (Or.inr (Or.inl (h1 ▸ hy1c)))) hq
        · rcases hy2_c with ⟨hy2x, _⟩ | ⟨hy2c, _⟩
          · exact absurd (Or.inl (h2.trans hy2x)) hq
          · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl (h2 ▸ hy2c))))) hq
        · exact ⟨Subtype.ext hpy, Subtype.ext h3⟩
      · rcases hcompZ_out x z1 hz1 p.1 hp1 q.1 hpq (fun h => hq (Or.inr (Or.inr (Or.inl h)))) with h | h
        · exact absurd (Or.inl h) hq
        · exact absurd (Or.inr (Or.inl h)) hq
      · rcases hcompZ_out x z2 hz2 p.1 hp2 q.1 hpq (fun h => hq (Or.inr (Or.inr (Or.inr (Or.inl h))))) with h | h
        · exact absurd (Or.inl h) hq
        · exact absurd (Or.inr (Or.inl (h.trans (congrArg Subtype.val hfx2)))) hq
      · rcases hcompZ_out x z3 hz3 p.1 hp3 q.1 hpq (fun h => hq (Or.inr (Or.inr (Or.inr (Or.inr h))))) with h | h
        · exact absurd (Or.inl h) hq
        · exact absurd h q.2
    apply hnbr
    have hEq : s(⟨a', ha'⟩, ⟨b', hb'⟩) = (s(⟨y.1, hy_ne_a⟩, ⟨w3, hw3_ne_a⟩) : Sym2 {v : V | v ≠ a.1}) := by
      rw [Sym2.eq_iff] at heq ⊢
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩
      · exact Or.inr ⟨Subtype.ext h2.symm, Subtype.ext h1.symm⟩
    exact hEq ▸ hbr
  -- Also e₀ = s(y.1, w3) fails NonBridgeInDel at y.1 and b.1 (which are both distinct from a.1 and each other)!
  have hfail_y : ¬ NonBridgeInDel G y.1 e₀ := by
    rintro ⟨a', b', ha', hb', heq, _, _⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ha' h1.symm
    · exact hb' h1.symm
  have hfail_b : ¬ NonBridgeInDel G b.1 e₀ := by
    rintro ⟨a', b', ha', hb', heq, _, hnbr⟩
    rcases hex_case y w3 hw3 with ⟨hw_b, _⟩ | ⟨hw3_2, _, _, _, huniq_w⟩
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hb' (h2.symm.trans hw_b)
      · exact ha' (h2.symm.trans hw_b)
    · have hy_ne_b : y.1 ≠ b.1 := fun h => hby (Subtype.ext h.symm)
      have hw3_ne_b : w3 ≠ b.1 := fun h => by
        have h2' : (G.neighborSet w3).ncard = 2 := hw3_2; have h3' : 3 ≤ (G.neighborSet b.1).ncard := b.2
        rw [h] at h2'; omega
      have hbr : (G.induce {v : V | v ≠ b.1}).IsBridge s(⟨w3, hw3_ne_b⟩, ⟨y.1, hy_ne_b⟩) := by
        refine isBridge_of_unique_cut_edge {v : {u : V | u ≠ b.1} | v.1 ∈ compZ w3}
          ⟨hw3_2, hw3_2, SimpleGraph.Reachable.refl _⟩
          (by rintro ⟨hy2, _, _⟩; have h2' : (G.neighborSet y.1).ncard = 2 := hy2; have h3' : 3 ≤ (G.neighborSet y.1).ncard := y.2; omega) ?_
        intro p ⟨hp2, _, hrp⟩ q hq hpq
        have hq3 : q.1 ∈ V3 G := by
          by_contra hq3
          have hq2 : q.1 ∈ V2 G := by
            have := hGmin2 q.1; change ¬ (3 ≤ (G.neighborSet q.1).ncard) at hq3
            change (G.neighborSet q.1).ncard = 2; omega
          exact hq ⟨hq2, hw3_2, hrp.trans (SimpleGraph.Adj.reachable (show (G.induce (V2 G)).Adj ⟨p.1, hp2⟩ ⟨q.1, hq2⟩ from hpq))⟩
        rcases huniq_w ⟨p.1, hp2⟩ ⟨q.1, hq3⟩ hrp hpq.symm with ⟨hpc, hqy⟩ | ⟨_, hqb⟩
        · exact ⟨Subtype.ext (show p.1 = w3 from congrArg Subtype.val hpc),
            Subtype.ext (show q.1 = y.1 from congrArg Subtype.val hqy)⟩
        · exact absurd (show q.1 = b.1 from congrArg Subtype.val hqb) q.2
      apply hnbr
      have hEq : s(⟨a', ha'⟩, ⟨b', hb'⟩) = (s(⟨w3, hw3_ne_b⟩, ⟨y.1, hy_ne_b⟩) : Sym2 {v : V | v ≠ b.1}) := by
        rw [Sym2.eq_iff] at heq ⊢
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩
        · exact Or.inl ⟨Subtype.ext h2.symm, Subtype.ext h1.symm⟩
      exact hEq ▸ hbr
  -- Part 3: Sum over all e ∈ G.edgeFinset!
  rw [phi3_eq_sum_edges G]
  have hbound_all : ∀ e ∈ G.edgeFinset, (V3F.filter fun v => NonBridgeInDel G v e).card ≤ V3F.card - 2 := by
    intro e he
    obtain ⟨u, w, huw, huF, hwF, hfu, hfw⟩ := hper_e_fail e he
    have hsub : (V3F.filter fun v => NonBridgeInDel G v e) ⊆ (V3F.erase u).erase w := by
      intro v hv
      simp only [Finset.mem_filter] at hv
      refine Finset.mem_erase.mpr ⟨fun h => hfw (h ▸ hv.2), Finset.mem_erase.mpr ⟨fun h => hfu (h ▸ hv.2), hv.1⟩⟩
    have hle := Finset.card_le_card hsub
    have hcard_er : ((V3F.erase u).erase w).card = V3F.card - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huw.symm, hwF⟩), Finset.card_erase_of_mem huF]; omega
    omega
  have hbound_e0 : (V3F.filter fun v => NonBridgeInDel G v e₀).card + 1 ≤ V3F.card - 2 := by
    have hsub : (V3F.filter fun v => NonBridgeInDel G v e₀) ⊆ ((V3F.erase y.1).erase b.1).erase a.1 := by
      intro v hv
      simp only [Finset.mem_filter] at hv
      exact Finset.mem_erase.mpr ⟨fun h => hfail_a (h ▸ hv.2),
        Finset.mem_erase.mpr ⟨fun h => hfail_b (h ▸ hv.2),
          Finset.mem_erase.mpr ⟨fun h => hfail_y (h ▸ hv.2), hv.1⟩⟩⟩
    have hle := Finset.card_le_card hsub
    have hcard_er : (((V3F.erase y.1).erase b.1).erase a.1).card = V3F.card - 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h => hba (Subtype.ext h.symm),
            Finset.mem_erase.mpr ⟨fun h => hay (Subtype.ext h), (hV3_eq a.1).mpr a.2⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h => hby (Subtype.ext h), (hV3_eq b.1).mpr b.2⟩),
          Finset.card_erase_of_mem ((hV3_eq y.1).mpr y.2)]
      omega
    omega
  have hsum_split := (Finset.add_sum_erase G.edgeFinset
    (fun e => (V3F.filter fun v => NonBridgeInDel G v e).card) he₀_mem).symm
  have hrest_le : ∑ e ∈ G.edgeFinset.erase e₀, (V3F.filter fun v => NonBridgeInDel G v e).card ≤
      (V3F.card - 2) * (G.edgeFinset.card - 1) := by
    calc ∑ e ∈ G.edgeFinset.erase e₀, (V3F.filter fun v => NonBridgeInDel G v e).card
        ≤ ∑ _e ∈ G.edgeFinset.erase e₀, (V3F.card - 2) :=
          Finset.sum_le_sum fun e he => hbound_all e (Finset.mem_of_mem_erase he)
      _ = (G.edgeFinset.erase e₀).card * (V3F.card - 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (V3F.card - 2) * (G.edgeFinset.card - 1) := by rw [Finset.card_erase_of_mem he₀_mem, mul_comm]
  have hE_pos : 1 ≤ G.edgeFinset.card := Finset.card_pos.mpr ⟨e₀, he₀_mem⟩
  have hmul : (V3F.card - 2) + (V3F.card - 2) * (G.edgeFinset.card - 1) = (V3F.card - 2) * G.edgeFinset.card := by
    calc (V3F.card - 2) + (V3F.card - 2) * (G.edgeFinset.card - 1)
        = (V3F.card - 2) * (1 + (G.edgeFinset.card - 1)) := by ring
      _ = (V3F.card - 2) * G.edgeFinset.card := by congr 1; omega
  change (∑ e ∈ G.edgeFinset, (V3F.filter fun v => NonBridgeInDel G v e).card) + 1 ≤ (V3F.card - 2) * G.edgeFinset.card
  omega

/-- Main theorem `H3` inside `H3Proof`. -/
private theorem main_H3 : OMA.R_mse_23945_c2_R1.H3 := by
  intro V _ hV G H hGnotK4 hHK4 hHmin hGconn hHconn hG2conn hH2conn _ hHmin2 hHv2 ⟨σ, hσ⟩
  obtain ⟨hV3_4, hV3_two, hM3, hM_deg_eq, hcases⟩ :=
    homeo_H_structure hHK4 hHmin hHconn hH2conn hHmin2 hHv2
  rcases hcases with hcubic | ⟨hub, hhub_deg, hall_hub, _, hMh_deg2, hspoke⟩
  · -- Cubic branch: compare `phi3 G = phi3 H`!
    have hHdeg23 : ∀ v : V, (H.neighborSet v).ncard = 2 ∨ (H.neighborSet v).ncard = 3 := by
      intro v
      by_cases hv3 : v ∈ V3 H
      · right; rw [← hM_deg_eq ⟨v, hv3⟩]; exact hcubic ⟨v, hv3⟩
      · left; have := hHmin2 v; change ¬ (3 ≤ (H.neighborSet v).ncard) at hv3; omega
    have hGdeg23 : ∀ v : V, (G.neighborSet v).ncard = 2 ∨ (G.neighborSet v).ncard = 3 := by
      intro v; rw [deg_eq (by omega) σ hσ v]; exact hHdeg23 (σ v)
    have hV3G_card : Fintype.card (V3 G) = Fintype.card (V3 H) := by
      refine Fintype.card_congr
        { toFun := fun x => ⟨σ x.1, by change 3 ≤ _; rw [← deg_eq (by omega) σ hσ x.1]; exact x.2⟩
          invFun := fun y => ⟨σ.symm y.1, by
            change 3 ≤ _; rw [deg_eq (by omega) σ hσ (σ.symm y.1), σ.apply_symm_apply]; exact y.2⟩
          left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (σ.apply_symm_apply y.1) }
    have hV3F_eq : (Finset.univ.filter fun v : V => (G.neighborSet v).ncard = 3).card =
        (Finset.univ.filter fun v : V => (H.neighborSet v).ncard = 3).card := by
      refine Finset.card_bij (fun v _ => σ v) ?_ (fun _ _ _ _ h => σ.injective h) ?_
      · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [← deg_eq (by omega) σ hσ v]; exact hv
      · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨σ.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply w⟩
        rw [deg_eq (by omega) σ hσ (σ.symm w), σ.apply_symm_apply]; exact hw
    have hE_eq : G.edgeFinset.card = H.edgeFinset.card := by
      have hG : G.edgeFinset.card = G.edgeSet.ncard := by
        simpa [SimpleGraph.coe_edgeFinset] using (Set.ncard_coe_finset G.edgeFinset).symm
      have hH : H.edgeFinset.card = H.edgeSet.ncard := by
        simpa [SimpleGraph.coe_edgeFinset] using (Set.ncard_coe_finset H.edgeFinset).symm
      rw [hG, hH]; exact edges_eq (by omega) σ hσ
    have hphi_eq : phi3 G = phi3 H := phi3_eq_of_sameDeck (by omega) σ hσ
    have hlow := phi3_H_lower_bound hHconn hH2conn hHmin2 hV3_two hM3 hM_deg_eq hcubic
    have hup := phi3_G_upper_bound hGnotK4 hGconn hG2conn hGdeg23 (by omega)
    rw [hV3F_eq, hE_eq, hphi_eq] at hup
    omega
  · -- Wheel branch!
    exact wheel_contradiction hV hGnotK4 hHmin hHconn hH2conn hHmin2 hV3_two hM_deg_eq σ hσ
      hub hhub_deg hall_hub hMh_deg2 hspoke


end H3Proof

theorem OMA.solution : OMA.R_mse_23945_c2_R1.H3 :=
  H3Proof.main_H3
