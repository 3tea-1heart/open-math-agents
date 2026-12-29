import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H1_R1_H3_R1

-- Step opg-odd-cycle-transversal-in-triangle-free-graphs.R1.H2.R1.H1.R1.H3.R1.H1:
-- hypothesis H1 of reduction opg-odd-cycle-transversal-in-triangle-free-graphs.R1.H2.R1.H1.R1.H3.R1
-- Credit: @bdolan02
-- Root statement: Erdős, Faudree, Pach, Spencer (Open Problem Garden; formalized by @Dugongue).
-- Reduction credit: @walterreade.
-- Mathematical method: every finite triangle-free graph with at most 13 edges is 3-colorable
-- (inductively peel vertices of degree ≤ 2; any remaining core with minimum degree ≥ 3 has
-- 3|V| ≤ 2|E| ≤ 26, hence |V| ≤ 8, where removing a vertex and its independent neighborhood of
-- size ≥ 3 leaves a triangle-free graph on ≤ 4 vertices, which is 2-colorable; cf. Grötzsch
-- graph minimality, Chvátal 1974). For |V| ≤ 10 and |E| ≤ 13|V|²/100, we get |E| ≤ 13,
-- contradicting ¬ G.Colorable 3.

namespace OMA.OddCycleTransversalSmall

open SimpleGraph Finset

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
        ih (Fintype.card s) hlt s (H.induce s) rfl (by omega)
          (cliqueFree_induce htf)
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

end OMA.OddCycleTransversalSmall

theorem OMA.solution :
    OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H1_R1_H3_R1.H1 := by
  classical
  intro V _ G hV htf _ hEhi _ _ _ hnot3
  exfalso
  apply hnot3
  have hV_real : (Fintype.card V : ℝ) ≤ 10 := by exact_mod_cast hV
  have hV_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hV_sq : (Fintype.card V : ℝ) ^ 2 ≤ 100 := by nlinarith
  have hE_real : (G.edgeSet.ncard : ℝ) ≤ 13 := by linarith
  have hE_ncard : G.edgeSet.ncard ≤ 13 := by exact_mod_cast hE_real
  have hE : G.edgeFinset.card ≤ 13 := by
    rwa [← G.coe_edgeFinset, Set.ncard_coe_finset] at hE_ncard
  exact OMA.OddCycleTransversalSmall.three_colorable_of_edgeFinset_le_thirteen
    (Fintype.card V) V G rfl htf hE
