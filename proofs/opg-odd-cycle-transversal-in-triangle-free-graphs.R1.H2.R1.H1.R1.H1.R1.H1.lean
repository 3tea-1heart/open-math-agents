import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H1_R1_H1_R1

-- Step opg-odd-cycle-transversal-in-triangle-free-graphs.R1.H2.R1.H1.R1.H1.R1.H1:
-- hypothesis H1 of reduction opg-odd-cycle-transversal-in-triangle-free-graphs.R1.H2.R1.H1.R1.H1.R1
-- Credit: @bdolan02
-- Root statement: Erdős, Faudree, Pach, Spencer (Open Problem Garden; formalized by @Dugongue).
-- Reduction chain credits: @dogaozden (R1), @Balllvin (R1.H2.R1), @ordinarybob (R1.H2.R1.H1.R1),
-- and @walterreade (R1.H2.R1.H1.R1.H1.R1).
-- Mathematical method:
--   1. For |V| ≤ 10 and |E| ≤ 1243|V|²/10000, we have |E| ≤ 12 ≤ 13, so G is 3-colorable
--      (inductively peel vertices of degree ≤ 2; any remaining core with δ ≥ 3 has |V| ≤ 8,
--      where removing a vertex and its independent neighborhood leaves ≤ 4 vertices, which is
--      2-colorable; cf. Grötzsch graph minimality, Chvátal 1974).
--   2. Thus 1200 n² < 10000 m ≤ 1243 n² over n ≤ 10 leaves only (n, m) = (9, 10) or (7, 6).
--   3. For (9, 10), deleting the smallest of the three color-pair edge sets of a 3-coloring
--      removes ≤ 3 ≤ 81/25 edges and leaves a bipartite graph.
--   4. For (7, 6), deleting any single edge of a 5-cycle removes 1 ≤ 49/25 edge and destroys
--      all odd cycles by closed-trail vertex-incidence parity.

namespace OMA.OddCycleTransversalSmallH1

open SimpleGraph Finset

/-! ### Section 1: `3`-colorability for triangle-free graphs with at most `13` edges -/

private lemma not_adj_of_cliqueFree_three {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (htf : G.CliqueFree 3) {x u v : V} (hxu : G.Adj x u) (hxv : G.Adj x v) (huv : G.Adj u v) :
    False :=
  htf {x, u, v} ((G.is3Clique_triple_iff).2 ⟨hxu, hxv, huv⟩)

private lemma cliqueFree_induce {V : Type*} {G : SimpleGraph V} {s : Set V}
    (htf : G.CliqueFree 3) : (G.induce s).CliqueFree 3 := by
  intro t ht
  exact htf _ ((G.isNClique_induce_iff s t 3).1 ht)

private lemma card_edgeFinset_induce_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Set V) [DecidablePred (· ∈ s)] :
    (G.induce s).edgeFinset.card ≤ G.edgeFinset.card := by
  calc
    (G.induce s).edgeFinset.card
        = ((G.induce s).edgeFinset.map (Function.Embedding.subtype (· ∈ s)).sym2Map).card :=
          (Finset.card_map _).symm
    _ = (G.edgeFinset ∩ s.toFinset.sym2).card := by
          rw [G.map_edgeFinset_induce]
    _ ≤ G.edgeFinset.card := Finset.card_le_card Finset.inter_subset_left

/-- Extending a `c`-coloring across a vertex of degree strictly less than `c`. -/
private lemma colorable_of_induce_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {u : V}
    (hdeg : G.degree u < c)
    (hcol : (G.induce {w : V | w ≠ u}).Colorable c) : G.Colorable c := by
  obtain ⟨f⟩ := hcol
  let used : Finset (Fin c) :=
    (G.neighborFinset u).attach.image fun w =>
      f ⟨w.1, ((G.mem_neighborFinset u w.1).1 w.2).ne.symm⟩
  have hused : used.card < (Finset.univ : Finset (Fin c)).card := by
    calc
      used.card ≤ (G.neighborFinset u).attach.card := Finset.card_image_le
      _ = (G.neighborFinset u).card := Finset.card_attach
      _ = G.degree u := G.card_neighborFinset_eq_degree u
      _ < c := hdeg
      _ = (Finset.univ : Finset (Fin c)).card := by rw [Finset.card_univ, Fintype.card_fin]
  have hss : used ⊂ Finset.univ := Finset.ssubset_univ_iff.2 fun h => by
    rw [h] at hused
    exact lt_irrefl _ hused
  obtain ⟨col, -, hcol_notMem⟩ := Finset.exists_of_ssubset hss
  refine ⟨SimpleGraph.Coloring.mk (fun v => if h : v = u then col else f ⟨v, h⟩) ?_⟩
  intro v w hvw
  by_cases hv : v = u
  · subst v
    have hwu : w ≠ u := hvw.ne.symm
    simp only [dif_neg hwu]
    intro heq
    apply hcol_notMem
    exact Finset.mem_image.2
      ⟨⟨w, (G.mem_neighborFinset u w).2 hvw⟩, Finset.mem_attach _ _, heq.symm⟩
  · by_cases hw : w = u
    · subst w
      simp only [dif_neg hv]
      intro heq
      apply hcol_notMem
      exact Finset.mem_image.2
        ⟨⟨v, (G.mem_neighborFinset u v).2 hvw.symm⟩, Finset.mem_attach _ _, heq⟩
    · simp only [dif_neg hv, dif_neg hw]
      exact f.valid hvw

/-- Every finite triangle-free graph on at most `4` vertices is `2`-colorable. -/
private lemma two_colorable_of_card_le_four :
    ∀ (n : ℕ) (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → n ≤ 4 → H.CliqueFree 3 → H.Colorable 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ H _ hcard hn htf
    by_cases hlow : ∃ u : W, H.degree u ≤ 1
    · obtain ⟨u, hu⟩ := hlow
      let s : Set W := {w : W | w ≠ u}
      have hlt : Fintype.card s < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (x := u) (not_not.2 rfl)
      have hcol : (H.induce s).Colorable 2 :=
        ih (Fintype.card s) hlt s (H.induce s) rfl (by omega) (cliqueFree_induce htf)
      exact colorable_of_induce_ne (by omega : H.degree u < 2) hcol
    · push Not at hlow
      have hmin : ∀ u : W, 2 ≤ H.degree u := fun u => by
        have := hlow u
        omega
      by_cases hempty : IsEmpty W
      · exact SimpleGraph.Colorable.of_isEmpty 2
      · obtain ⟨x⟩ := not_isEmpty_iff.1 hempty
        have hxdeg : 2 ≤ (H.neighborFinset x).card := by
          rw [H.card_neighborFinset_eq_degree x]
          exact hmin x
        refine ⟨SimpleGraph.Coloring.mk (fun w => if H.Adj x w then (0 : Fin 2) else 1) ?_⟩
        intro u v huv heq
        by_cases hxu : H.Adj x u
        · by_cases hxv : H.Adj x v
          · exact not_adj_of_cliqueFree_three htf hxu hxv huv
          · simp [hxu, hxv] at heq
        · by_cases hxv : H.Adj x v
          · simp [hxu, hxv] at heq
          · have hux : u ≠ x := fun h => hxv (h ▸ huv)
            have hvx : v ≠ x := fun h => hxu (h ▸ huv.symm)
            have huvne : u ≠ v := huv.ne
            let T : Finset W := {x, u, v}
            have hTcard : T.card = 3 := by
              have hx_not : x ∉ ({u, v} : Finset W) := by simp [hux.symm, hvx.symm]
              have hu_not : u ∉ ({v} : Finset W) := by simp [huvne]
              simp only [T, Finset.card_insert_of_notMem hx_not,
                Finset.card_insert_of_notMem hu_not, Finset.card_singleton]
            have hdisj : Disjoint T (H.neighborFinset x) := by
              rw [Finset.disjoint_left]
              intro w hwT hwN
              have hxw : H.Adj x w := (H.mem_neighborFinset x w).1 hwN
              simp only [T, Finset.mem_insert, Finset.mem_singleton] at hwT
              rcases hwT with rfl | rfl | rfl
              · exact H.irrefl hxw
              · exact hxu hxw
              · exact hxv hxw
            have hle : (T ∪ H.neighborFinset x).card ≤ Fintype.card W := by
              calc
                (T ∪ H.neighborFinset x).card ≤ (Finset.univ : Finset W).card :=
                  Finset.card_le_card (Finset.subset_univ _)
                _ = Fintype.card W := Finset.card_univ
            rw [Finset.card_union_of_disjoint hdisj, hTcard] at hle
            omega

/-- Every finite triangle-free graph on at most `8` vertices with minimum degree `≥ 3`
is `3`-colorable. -/
private lemma three_colorable_of_card_le_eight_of_minDegree {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W ≤ 8) (htf : H.CliqueFree 3)
    (hmin : ∀ v : W, 3 ≤ H.degree v) : H.Colorable 3 := by
  by_cases hempty : IsEmpty W
  · exact SimpleGraph.Colorable.of_isEmpty 3
  · obtain ⟨v⟩ := not_isEmpty_iff.1 hempty
    let S : Set W := {w : W | w ≠ v ∧ ¬ H.Adj v w}
    have hScard : Fintype.card S ≤ 4 := by
      let B : Finset W := insert v (H.neighborFinset v)
      have hBcard : 4 ≤ B.card := by
        rw [Finset.card_insert_of_notMem (H.notMem_neighborFinset_self v),
          H.card_neighborFinset_eq_degree v]
        have := hmin v
        omega
      have hcompl : Fintype.card S = (Finset.univ \ B).card := by
        rw [Fintype.card_subtype]
        congr 1
        ext w
        simp [S, B, H.mem_neighborFinset, not_or]
      rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ]
      omega
    obtain ⟨c'⟩ := two_colorable_of_card_le_four (Fintype.card S) S (H.induce S) rfl hScard
      (cliqueFree_induce htf)
    let color : W → Fin 3 := fun w =>
      if h1 : H.Adj v w then (2 : Fin 3)
      else if h2 : w = v then (0 : Fin 3)
      else (c' ⟨w, h2, h1⟩).castSucc
    refine ⟨SimpleGraph.Coloring.mk color ?_⟩
    intro x y hxy
    by_cases hx1 : H.Adj v x
    · by_cases hy1 : H.Adj v y
      · exact False.elim (not_adj_of_cliqueFree_three htf hx1 hy1 hxy)
      · by_cases hy2 : y = v
        · simp only [color, dif_pos hx1, dif_neg hy1, dif_pos hy2]
          decide
        · simp only [color, dif_pos hx1, dif_neg hy1, dif_neg hy2]
          intro heq
          have hlt : (c' ⟨y, hy2, hy1⟩).val < 2 := (c' ⟨y, hy2, hy1⟩).isLt
          have hval : (2 : ℕ) = (c' ⟨y, hy2, hy1⟩).val := by
            simpa using congrArg Fin.val heq
          omega
    · by_cases hy1 : H.Adj v y
      · by_cases hx2 : x = v
        · simp only [color, dif_neg hx1, dif_pos hx2, dif_pos hy1]
          decide
        · simp only [color, dif_neg hx1, dif_neg hx2, dif_pos hy1]
          intro heq
          have hlt : (c' ⟨x, hx2, hx1⟩).val < 2 := (c' ⟨x, hx2, hx1⟩).isLt
          have hval : (c' ⟨x, hx2, hx1⟩).val = 2 := by
            simpa using congrArg Fin.val heq
          omega
      · have hx2 : x ≠ v := fun h => hy1 (h ▸ hxy)
        have hy2 : y ≠ v := fun h => hx1 (h ▸ hxy.symm)
        simp only [color, dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_neg hy2]
        intro heq
        exact c'.valid (v := ⟨x, hx2, hx1⟩) (w := ⟨y, hy2, hy1⟩) hxy
          (Fin.castSucc_injective 2 heq)

/-- Every finite triangle-free graph with at most `13` edges is `3`-colorable. -/
private lemma three_colorable_of_edgeFinset_le_thirteen :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.CliqueFree 3 → G.edgeFinset.card ≤ 13 → G.Colorable 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ hcard htf hE
    by_cases hlow : ∃ u : V, G.degree u ≤ 2
    · obtain ⟨u, hu⟩ := hlow
      let s : Set V := {w : V | w ≠ u}
      have hlt : Fintype.card s < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (x := u) (not_not.2 rfl)
      have hcol : (G.induce s).Colorable 3 :=
        ih (Fintype.card s) hlt s (G.induce s) rfl
          (cliqueFree_induce htf)
          ((card_edgeFinset_induce_le G s).trans hE)
      exact colorable_of_induce_ne (by omega : G.degree u < 3) hcol
    · push Not at hlow
      have hmin : ∀ v : V, 3 ≤ G.degree v := fun v => by
        have := hlow v
        omega
      have hsum_lo : 3 * Fintype.card V ≤ ∑ v : V, G.degree v := by
        calc
          3 * Fintype.card V = ∑ _v : V, 3 := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
          _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ => hmin v
      have hsum_eq : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
        G.sum_degrees_eq_twice_card_edges
      have hcard8 : Fintype.card V ≤ 8 := by omega
      exact three_colorable_of_card_le_eight_of_minDegree G hcard8 htf hmin

/-! ### Section 2: Case `(9, 10)` — smallest color-pair deletion (`|S| ≤ 3`) -/

/-- Along any walk in a graph equipped with a proper `Bool`-coloring, the length is even
iff the endpoints receive the same color. -/
private lemma even_length_iff_eq_of_bool_coloring {V : Type*} {H : SimpleGraph V}
    (f : V → Bool) (hf : ∀ {u v : V}, H.Adj u v → f u ≠ f v)
    {u v : V} (w : H.Walk u v) : Even w.length ↔ f u = f v := by
  induction w with
  | nil => simp
  | @cons a b c h p ih =>
    have hne : f a ≠ f b := hf h
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ih]
    cases ha : f a <;> cases hb : f b <;> cases hc : f c <;> simp_all

/-- In any `3`-colorable graph with at most `10` edges, deleting the smallest color-pair edge
class removes at most `3` edges and destroys all odd cycles. -/
private lemma transversal_le_three_of_colorable_three_of_edges_le_ten {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcol : G.Colorable 3) (hE : G.edgeFinset.card ≤ 10) :
    ∃ S : Finset (Sym2 V), S.card ≤ 3 ∧
      ∀ (v : V) (w : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        w.IsCycle → Even w.length := by
  obtain ⟨c⟩ := hcol
  let avoided (k : Fin 3) : Sym2 V → Bool :=
    Sym2.lift ⟨fun u v => decide (c u ≠ k ∧ c v ≠ k), fun u v => by
      dsimp only
      by_cases hu : c u = k <;> by_cases hv : c v = k <;> simp [hu, hv]⟩
  let E : Fin 3 → Finset (Sym2 V) := fun k => G.edgeFinset.filter (fun e => avoided k e = true)
  have hmem_E : ∀ (k : Fin 3) (u v : V),
      s(u, v) ∈ E k ↔ G.Adj u v ∧ c u ≠ k ∧ c v ≠ k := by
    intro k u v
    simp [E, avoided, Sym2.lift_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  have hdisj : ∀ {i j : Fin 3}, i ≠ j → Disjoint (E i) (E j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro e hei hej
    induction e using Sym2.ind with
    | _ u v =>
      rw [hmem_E] at hei hej
      have hne : c u ≠ c v := c.valid hei.1
      have h1 : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have h2 : (c u).val ≠ (c v).val := fun h => hne (Fin.ext h)
      have h3 : (c u).val ≠ i.val := fun h => hei.2.1 (Fin.ext h)
      have h4 : (c v).val ≠ i.val := fun h => hei.2.2 (Fin.ext h)
      have h5 : (c u).val ≠ j.val := fun h => hej.2.1 (Fin.ext h)
      have h6 : (c v).val ≠ j.val := fun h => hej.2.2 (Fin.ext h)
      have hi := i.isLt
      have hj := j.isLt
      have hu := (c u).isLt
      have hv := (c v).isLt
      omega
  have hunion : E 0 ∪ E 1 ∪ E 2 = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_union, hmem_E, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ((h | h) | h) <;> exact h.1
      · intro huv
        by_cases h0 : c u ≠ 0 ∧ c v ≠ 0
        · exact Or.inl (Or.inl ⟨huv, h0⟩)
        · by_cases h1 : c u ≠ 1 ∧ c v ≠ 1
          · exact Or.inl (Or.inr ⟨huv, h1⟩)
          · refine Or.inr ⟨huv, ?_, ?_⟩
            · intro hu2
              have hu0 : c u ≠ 0 := by rw [hu2]; decide
              have hu1 : c u ≠ 1 := by rw [hu2]; decide
              have hv0 : c v = 0 := by
                by_contra h
                exact h0 ⟨hu0, h⟩
              have hv1 : c v = 1 := by
                by_contra h
                exact h1 ⟨hu1, h⟩
              exact absurd (hv0.symm.trans hv1) (by decide)
            · intro hv2
              have hv0 : c v ≠ 0 := by rw [hv2]; decide
              have hv1 : c v ≠ 1 := by rw [hv2]; decide
              have hu0 : c u = 0 := by
                by_contra h
                exact h0 ⟨h, hv0⟩
              have hu1 : c u = 1 := by
                by_contra h
                exact h1 ⟨h, hv1⟩
              exact absurd (hu0.symm.trans hu1) (by decide)
  have hsum : (E 0).card + (E 1).card + (E 2).card = G.edgeFinset.card := by
    have h01 : Disjoint (E 0) (E 1) := hdisj (by decide)
    have h01_2 : Disjoint (E 0 ∪ E 1) (E 2) :=
      Finset.disjoint_union_left.2 ⟨hdisj (by decide), hdisj (by decide)⟩
    rw [← hunion, Finset.card_union_of_disjoint h01_2, Finset.card_union_of_disjoint h01]
  have hex : ∃ k : Fin 3, (E k).card ≤ 3 := by
    by_cases h0 : (E 0).card ≤ 3
    · exact ⟨0, h0⟩
    · by_cases h1 : (E 1).card ≤ 3
      · exact ⟨1, h1⟩
      · exact ⟨2, by omega⟩
  obtain ⟨k, hk⟩ := hex
  refine ⟨E k, hk, fun v w _ => ?_⟩
  let f : V → Bool := fun x => decide (c x = k)
  have hf : ∀ {x y : V}, (G.deleteEdges ((E k : Finset (Sym2 V)) : Set (Sym2 V))).Adj x y →
      f x ≠ f y := by
    intro x y hxy
    rw [SimpleGraph.deleteEdges_adj, Finset.mem_coe, hmem_E] at hxy
    have hne : c x ≠ c y := c.valid hxy.1
    have hnot : ¬ (c x ≠ k ∧ c y ≠ k) := fun h => hxy.2 ⟨hxy.1, h⟩
    by_cases hx : c x = k
    · have hy : c y ≠ k := fun hy => hne (hx.trans hy.symm)
      simp [f, hx, hy]
    · by_cases hy : c y = k
      · simp [f, hx, hy]
      · exact False.elim (hnot ⟨hx, hy⟩)
  exact (even_length_iff_eq_of_bool_coloring f hf w).2 rfl

/-! ### Section 3: Case `(7, 6)` — single-edge deletion via closed-trail incidence parity (`|S| ≤ 1`) -/

/-- A triangle-free graph has no closed walk of length `3`. -/
private lemma length_ne_three_of_cliqueFree_three {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (htf : G.CliqueFree 3) {v : V} (w : G.Walk v v) :
    w.length ≠ 3 := by
  intro hlen
  match w with
  | .nil => simp at hlen
  | .cons _ .nil => simp at hlen
  | .cons _ (.cons _ .nil) => simp at hlen
  | .cons h1 (.cons h2 (.cons h3 .nil)) =>
    exact not_adj_of_cliqueFree_three htf h1 h3.symm h2
  | .cons _ (.cons _ (.cons _ (.cons _ _))) =>
    simp only [SimpleGraph.Walk.length_cons] at hlen
    omega

/-- In a triangle-free graph with at most `6` edges, every odd cycle has exactly `5` edges. -/
private lemma odd_cycle_edges_card_five {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (hE : G.edgeFinset.card ≤ 6) {v : V} {w : G.Walk v v}
    (hw : w.IsCycle) (hodd : ¬ Even w.length) :
    w.edges.toFinset.card = 5 ∧ w.edges.toFinset ⊆ G.edgeFinset := by
  have h3 : 3 ≤ w.length := hw.isCircuit.three_le_length
  have hne3 : w.length ≠ 3 := length_ne_three_of_cliqueFree_three htf w
  have hsub : w.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset]
    exact w.edges_subset_edgeSet (List.mem_toFinset.1 he)
  have hcard : w.edges.toFinset.card = w.length := by
    rw [List.toFinset_card_of_nodup hw.isCircuit.isTrail.edges_nodup, w.length_edges]
  have hle : w.length ≤ 6 := by
    calc
      w.length = w.edges.toFinset.card := hcard.symm
      _ ≤ G.edgeFinset.card := Finset.card_le_card hsub
      _ ≤ 6 := hE
  have hmod : w.length % 2 = 1 := Nat.odd_iff.1 (Nat.not_even_iff_odd.1 hodd)
  have hlen5 : w.length = 5 := by omega
  exact ⟨hcard.trans hlen5, hsub⟩

/-- In any closed trail, every vertex is incident to an even number of edges of the trail. -/
private lemma even_card_incident_of_closed_trail {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {v : V} {w : G.Walk v v} (ht : w.IsTrail) (x : V) :
    Even (w.edges.toFinset.filter (fun e => x ∈ e)).card := by
  rw [ht.edges_nodup.card_eq_countP]
  exact (ht.even_countP_edges_iff x).2 (fun h => absurd rfl h)

/-- If replacing a single edge `e ∉ P` by `f` preserves the parity of the number of edges
incident to `x`, and `x ∈ e`, then `x ∈ f`. -/
private lemma mem_of_parity_swap {V : Type*} [DecidableEq V]
    {P : Finset (Sym2 V)} {e f : Sym2 V} (heP : e ∉ P)
    {x : V} (hxe : x ∈ e)
    (heven_e : Even ((insert e P).filter (fun g => x ∈ g)).card)
    (heven_f : Even ((insert f P).filter (fun g => x ∈ g)).card) :
    x ∈ f := by
  by_contra hxf
  have h1 : ((insert e P).filter (fun g => x ∈ g)).card =
      (P.filter (fun g => x ∈ g)).card + 1 := by
    rw [Finset.filter_insert, if_pos hxe,
      Finset.card_insert_of_notMem (by simp [heP])]
  have h2 : ((insert f P).filter (fun g => x ∈ g)).card =
      (P.filter (fun g => x ∈ g)).card := by
    rw [Finset.filter_insert, if_neg hxf]
  rw [h1] at heven_e
  rw [h2] at heven_f
  obtain ⟨m₁, hm₁⟩ := heven_e
  obtain ⟨m₂, hm₂⟩ := heven_f
  omega

/-- A non-diagonal unordered pair `e` is uniquely determined by its elements. -/
private lemma sym2_eq_of_forall_mem_of_not_isDiag {V : Type*} {e f : Sym2 V}
    (hnd : ¬ e.IsDiag) (h : ∀ x : V, x ∈ e → x ∈ f) : f = e := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
    have ha : a ∈ f := h a (Sym2.mem_iff.2 (Or.inl rfl))
    have hb : b ∈ f := h b (Sym2.mem_iff.2 (Or.inr rfl))
    induction f using Sym2.ind with
    | _ u v =>
      rw [Sym2.mem_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact False.elim (hab rfl)
      · rfl
      · exact Sym2.eq_swap
      · exact False.elim (hab rfl)

/-- Every triangle-free graph with at most `6` edges has an odd-cycle transversal of size `≤ 1`. -/
private lemma transversal_le_one_of_edges_le_six {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (hE : G.edgeFinset.card ≤ 6) :
    ∃ S : Finset (Sym2 V), S.card ≤ 1 ∧
      ∀ (v : V) (w : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        w.IsCycle → Even w.length := by
  by_cases hbip : ∀ (v : V) (w : G.Walk v v), w.IsCycle → Even w.length
  · refine ⟨∅, by simp, ?_⟩
    have heq : G.deleteEdges ((∅ : Finset (Sym2 V)) : Set (Sym2 V)) = G := by
      rw [Finset.coe_empty, SimpleGraph.deleteEdges_empty]
    exact Eq.subst
      (motive := fun H : SimpleGraph V => ∀ (v : V) (w : H.Walk v v), w.IsCycle → Even w.length)
      heq.symm hbip
  · push Not at hbip
    obtain ⟨v₀, w, hw, hodd⟩ := hbip
    obtain ⟨hw_card, hw_sub⟩ := odd_cycle_edges_card_five htf hE hw hodd
    have hw_ne : w.edges.toFinset.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨e, he_w⟩ := hw_ne
    have he_G : e ∈ G.edgeFinset := hw_sub he_w
    refine ⟨{e}, by simp, fun v' w' hw' => ?_⟩
    by_contra hodd'
    let : DecidablePred (· ∈ (({e} : Finset (Sym2 V)) : Set (Sym2 V))) :=
      fun x => decidable_of_iff (x ∈ ({e} : Finset (Sym2 V))) Finset.mem_coe
    let G' : SimpleGraph V := G.deleteEdges (({e} : Finset (Sym2 V)) : Set (Sym2 V))
    have htf' : G'.CliqueFree 3 := htf.anti (SimpleGraph.deleteEdges_le _)
    have hG'_edges : G'.edgeFinset = G.edgeFinset.erase e := by
      ext x
      simp [G', SimpleGraph.mem_edgeFinset, and_comm]
    have hG'_card : G'.edgeFinset.card = G.edgeFinset.card - 1 := by
      rw [hG'_edges, Finset.card_erase_of_mem he_G]
    have hG'_le5 : G'.edgeFinset.card ≤ 5 := by omega
    obtain ⟨hw'_card, hw'_sub⟩ :=
      odd_cycle_edges_card_five (G := G') htf' (by omega) hw' hodd'
    have hG'_card5 : G'.edgeFinset.card = 5 := by
      have := Finset.card_le_card hw'_sub
      omega
    have hw'_eq : w'.edges.toFinset = G'.edgeFinset :=
      Finset.eq_of_subset_of_card_le hw'_sub (by omega)
    let P : Finset (Sym2 V) := w.edges.toFinset.erase e
    have heP : e ∉ P := Finset.notMem_erase e _
    have hw_eq : w.edges.toFinset = insert e P := (Finset.insert_erase he_w).symm
    have hP_card : P.card = 4 := by
      rw [Finset.card_erase_of_mem he_w, hw_card]
    have hP_sub : P ⊆ G'.edgeFinset := by
      rw [hG'_edges]
      exact Finset.erase_subset_erase e hw_sub
    have hsdiff_card : (G'.edgeFinset \ P).card = 1 := by
      rw [Finset.card_sdiff_of_subset hP_sub, hG'_card5, hP_card]
    obtain ⟨f, hf_eq⟩ := Finset.card_eq_one.1 hsdiff_card
    have hf_mem : f ∈ G'.edgeFinset \ P := by
      rw [hf_eq]
      exact Finset.mem_singleton_self f
    have hf_G' : f ∈ G'.edgeFinset := (Finset.mem_sdiff.1 hf_mem).1
    have hf_ne : f ≠ e := by
      rw [hG'_edges] at hf_G'
      exact (Finset.mem_erase.1 hf_G').1
    have hG'_ins : G'.edgeFinset = insert f P := by
      have hu : G'.edgeFinset \ P ∪ P = G'.edgeFinset := Finset.sdiff_union_of_subset hP_sub
      rw [hf_eq, Finset.singleton_union] at hu
      exact hu.symm
    have hw'_ins : w'.edges.toFinset = insert f P := hw'_eq.trans hG'_ins
    have hparity : ∀ x : V, x ∈ e → x ∈ f := by
      intro x hxe
      have hev_w : Even ((insert e P).filter (fun g => x ∈ g)).card := by
        rw [← hw_eq]
        exact even_card_incident_of_closed_trail hw.isCircuit.isTrail x
      have hev_w' : Even ((insert f P).filter (fun g => x ∈ g)).card := by
        rw [← hw'_ins]
        exact even_card_incident_of_closed_trail hw'.isCircuit.isTrail x
      exact mem_of_parity_swap heP hxe hev_w hev_w'
    exact hf_ne (sym2_eq_of_forall_mem_of_not_isDiag (G.not_isDiag_of_mem_edgeFinset he_G) hparity)

end OMA.OddCycleTransversalSmallH1

/-! ### Section 4: Main target theorem -/

theorem OMA.solution :
    OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H1_R1_H1_R1.H1 := by
  classical
  intro V _ G hV htf hEhi hor
  have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hncard] at hEhi hor
  set n : ℕ := Fintype.card V
  set m : ℕ := G.edgeFinset.card
  have hn_real : (n : ℝ) ≤ 10 := by exact_mod_cast hV
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn_sq : (n : ℝ) ^ 2 ≤ 100 := by nlinarith
  have hm_real_le : (m : ℝ) ≤ 13 := by linarith
  have hm_le13 : m ≤ 13 := by exact_mod_cast hm_real_le
  have hcol3 : G.Colorable 3 :=
    OMA.OddCycleTransversalSmallH1.three_colorable_of_edgeFinset_le_thirteen
      n V G rfl htf hm_le13
  have hElo : 3 * (n : ℝ) ^ 2 / 25 < (m : ℝ) := hor.resolve_left (not_not.2 hcol3)
  have hlo_nat : 1200 * n ^ 2 < 10000 * m := by
    have hlo_real : ((1200 * n ^ 2 : ℕ) : ℝ) < ((10000 * m : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_lt.1 hlo_real
  have hhi_nat : 10000 * m ≤ 1243 * n ^ 2 := by
    have hhi_real : ((10000 * m : ℕ) : ℝ) ≤ ((1243 * n ^ 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_le.1 hhi_real
  have hcases : (n = 9 ∧ m = 10) ∨ (n = 7 ∧ m = 6) := by
    interval_cases n <;> omega
  rcases hcases with ⟨hn9, hm10⟩ | ⟨hn7, hm6⟩
  · obtain ⟨S, hScard, hSodd⟩ :=
      OMA.OddCycleTransversalSmallH1.transversal_le_three_of_colorable_three_of_edges_le_ten
        G hcol3 hm10.le
    refine ⟨S, ?_, hSodd⟩
    have hS_real : (S.card : ℝ) ≤ 3 := by exact_mod_cast hScard
    have hn9_real : (n : ℝ) = 9 := by exact_mod_cast hn9
    rw [hn9_real]
    linarith
  · obtain ⟨S, hScard, hSodd⟩ :=
      OMA.OddCycleTransversalSmallH1.transversal_le_one_of_edges_le_six
        G htf hm6.le
    refine ⟨S, ?_, hSodd⟩
    have hS_real : (S.card : ℝ) ≤ 1 := by exact_mod_cast hScard
    have hn7_real : (n : ℝ) = 7 := by exact_mod_cast hn7
    rw [hn7_real]
    linarith
