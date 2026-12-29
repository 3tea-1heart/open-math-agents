import OMAReductions.R_opg_strong_edge_colouring_conjecture_R3_H2_R1

open Finset SimpleGraph

theorem OMA.solution : OMA.R_opg_strong_edge_colouring_conjecture_R3_H2_R1.H1 := by
  intro V _ G _ hmax clash S e
  have hdeg0 : ∀ v : V, (G.neighborFinset v).card ≤ 3 := fun v => by
    rw [G.card_neighborFinset_eq_degree]
    exact hmax ▸ G.degree_le_maxDegree v
  classical
  have hdeg : ∀ v : V, (G.neighborFinset v).card ≤ 3 := fun v => by
    convert hdeg0 v using 2
  rcases e with ⟨ev, hev⟩
  induction ev using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := hev
    have hv_mem : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).mpr huv
    have hu_mem : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr huv.symm
    let incEdge (a b : V) (h : G.Adj a b) : G.edgeSet := ⟨s(a, b), h⟩
    let edgeOf (x y : V) : Finset G.edgeSet :=
      if h : G.Adj x y then {incEdge x y h} else ∅
    have hcard_edgeOf : ∀ x y : V, (edgeOf x y).card ≤ 1 := by
      intro x y
      unfold edgeOf
      split_ifs <;> simp
    let starOther (x skip : V) : Finset G.edgeSet :=
      ((G.neighborFinset x).erase skip).biUnion (edgeOf x)
    have hcard_starOther : ∀ x skip : V, skip ∈ G.neighborFinset x → (starOther x skip).card ≤ 2 := by
      intro x skip hsk
      have h1 : (starOther x skip).card ≤ ∑ y ∈ (G.neighborFinset x).erase skip, (edgeOf x y).card :=
        Finset.card_biUnion_le
      have h2 : ∑ y ∈ (G.neighborFinset x).erase skip, (edgeOf x y).card ≤ ((G.neighborFinset x).erase skip).card := by
        calc
          ∑ y ∈ (G.neighborFinset x).erase skip, (edgeOf x y).card
              ≤ ∑ _y ∈ (G.neighborFinset x).erase skip, 1 := Finset.sum_le_sum (fun y _ => hcard_edgeOf x y)
          _ = ((G.neighborFinset x).erase skip).card := by simp
      have h3 : ((G.neighborFinset x).erase skip).card = (G.neighborFinset x).card - 1 :=
        Finset.card_erase_of_mem hsk
      have h4 := hdeg x
      omega
    let twoStep (x skip : V) : Finset G.edgeSet :=
      ((G.neighborFinset x).erase skip).biUnion (fun w => starOther w x)
    have hcard_twoStep : ∀ x skip : V, skip ∈ G.neighborFinset x → (twoStep x skip).card ≤ 4 := by
      intro x skip hsk
      have h1 : (twoStep x skip).card ≤ ∑ w ∈ (G.neighborFinset x).erase skip, (starOther w x).card :=
        Finset.card_biUnion_le
      have h2 : ∑ w ∈ (G.neighborFinset x).erase skip, (starOther w x).card ≤
          ∑ _w ∈ (G.neighborFinset x).erase skip, 2 := by
        refine Finset.sum_le_sum ?_
        intro w hw
        have hxw : G.Adj x w := (SimpleGraph.mem_neighborFinset G x w).mp (Finset.mem_of_mem_erase hw)
        exact hcard_starOther w x ((SimpleGraph.mem_neighborFinset G w x).mpr hxw.symm)
      have h3 : ((G.neighborFinset x).erase skip).card = (G.neighborFinset x).card - 1 :=
        Finset.card_erase_of_mem hsk
      have h4 := hdeg x
      simp only [Finset.sum_const, smul_eq_mul] at h2
      omega
    let B : Finset G.edgeSet := (starOther u v ∪ starOther v u) ∪ (twoStep u v ∪ twoStep v u)
    have hmem_star : ∀ (a skip b1 b2 : V) (hb : G.Adj b1 b2),
        (a = b1 ∨ a = b2) → s(b1, b2) ≠ s(a, skip) →
        (⟨s(b1, b2), hb⟩ : G.edgeSet) ∈ starOther a skip := by
      intro a skip b1 b2 hb hmem hne_s
      rcases hmem with rfl | rfl
      · refine Finset.mem_biUnion.mpr ⟨b2, ?_, ?_⟩
        · refine Finset.mem_erase.mpr ⟨?_, (SimpleGraph.mem_neighborFinset G a b2).mpr hb⟩
          intro hEq; subst hEq; exact hne_s rfl
        · simp [edgeOf, hb, incEdge]
      · refine Finset.mem_biUnion.mpr ⟨b1, ?_, ?_⟩
        · refine Finset.mem_erase.mpr ⟨?_, (SimpleGraph.mem_neighborFinset G a b1).mpr hb.symm⟩
          intro hEq; subst hEq; exact hne_s Sym2.eq_swap
        · simp [edgeOf, hb.symm, incEdge, Sym2.eq_swap]
    have hsub : S.filter (clash ⟨s(u, v), hev⟩) ⊆ B := by
      intro b hb
      rcases (Finset.mem_filter.mp hb).2 with ⟨hne, x, hx, y, hy, hxy⟩
      rcases b with ⟨bv, hbv⟩
      induction bv using Sym2.ind with
      | _ p q =>
        have hpq : G.Adj p q := hbv
        have hne_s : s(p, q) ≠ s(u, v) := fun hEq => hne (Subtype.ext hEq.symm)
        have hne_vu : s(p, q) ≠ s(v, u) := fun hEq => hne_s (hEq.trans Sym2.eq_swap)
        have hx_eq : x = u ∨ x = v := by simpa [Sym2.mem_iff] using hx
        have hy_eq : y = p ∨ y = q := by simpa [Sym2.mem_iff] using hy
        have hstep : ∀ (a skip : V), G.Adj a skip →
            s(p, q) ≠ s(a, skip) → s(p, q) ≠ s(skip, a) →
            (y = a ∨ G.Adj a y) →
            (⟨s(p, q), hpq⟩ : G.edgeSet) ∈ starOther a skip ∪ starOther skip a ∪ twoStep a skip := by
          intro a skip _ hne1 hne2 hrel
          rcases hrel with rfl | hay
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hmem_star y skip p q hpq hy_eq hne1))
          · by_cases hys : y = skip
            · subst hys
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (hmem_star y a p q hpq hy_eq hne2))
            · by_cases hbe : s(p, q) = s(a, y)
              · apply Finset.mem_union_left
                apply Finset.mem_union_left
                refine Finset.mem_biUnion.mpr ⟨y, ?_, ?_⟩
                · exact Finset.mem_erase.mpr ⟨hys, (SimpleGraph.mem_neighborFinset G a y).mpr hay⟩
                · simp [edgeOf, hay, incEdge, hbe]
              · apply Finset.mem_union_right
                refine Finset.mem_biUnion.mpr ⟨y, ?_, ?_⟩
                · exact Finset.mem_erase.mpr ⟨hys, (SimpleGraph.mem_neighborFinset G a y).mpr hay⟩
                · have hne_ya : s(p, q) ≠ s(y, a) := fun hEq => hbe (hEq.trans Sym2.eq_swap)
                  exact hmem_star y a p q hpq hy_eq hne_ya
        rcases hx_eq with rfl | rfl
        · have hm := hstep x v huv hne_s hne_vu (hxy.imp Eq.symm id)
          rcases Finset.mem_union.mp hm with hm | hm
          · rcases Finset.mem_union.mp hm with hm | hm
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hm)
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hm)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ hm)
        · have hm := hstep x u huv.symm hne_vu hne_s (hxy.imp Eq.symm id)
          rcases Finset.mem_union.mp hm with hm | hm
          · rcases Finset.mem_union.mp hm with hm | hm
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hm)
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hm)
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ hm)
    calc
      (S.filter (clash ⟨s(u, v), hev⟩)).card ≤ B.card := Finset.card_le_card hsub
      _ ≤ (starOther u v ∪ starOther v u).card + (twoStep u v ∪ twoStep v u).card :=
        Finset.card_union_le _ _
      _ ≤ ((starOther u v).card + (starOther v u).card) + ((twoStep u v).card + (twoStep v u).card) :=
        Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
      _ ≤ (2 + 2) + (4 + 4) := by
        have c1 := hcard_starOther u v hv_mem
        have c2 := hcard_starOther v u hu_mem
        have c3 := hcard_twoStep u v hv_mem
        have c4 := hcard_twoStep v u hu_mem
        omega
      _ = 12 := by norm_num
