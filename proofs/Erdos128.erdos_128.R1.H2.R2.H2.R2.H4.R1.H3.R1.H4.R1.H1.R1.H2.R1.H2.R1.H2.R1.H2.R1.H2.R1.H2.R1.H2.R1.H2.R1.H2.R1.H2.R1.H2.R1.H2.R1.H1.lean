import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Recolor a quota subset and average its cross-degree sum. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G Z q T
  dsimp only
  intro bound f hf i j hij U hU hle hfill
  let B (k : Fin 3) := Finset.univ.filter (fun x => x ∉ Z ∧ f x = k)
  change U ⊆ B j at hU
  change (B i).card ≤ q at hle
  change q ≤ (B i).card + U.card at hfill
  let A := B i
  let r := q - A.card
  let w (x : V) := (A.filter (G.Adj x)).card
  have avg (W : Finset V) (k : ℕ) (hk : k ≤ W.card) :
      ∃ C ⊆ W, C.card = k ∧ W.card * (∑ x ∈ C, w x) ≤ k * (∑ x ∈ W, w x) := by
    induction W using Finset.strongInduction with
    | H W ih =>
      by_cases heq : k = W.card
      · exact ⟨W, Finset.Subset.refl W, heq.symm, by rw [heq]⟩
      have hW : W.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image W w hW
      let W' := W.erase x
      have hc : W.card = W'.card + 1 := by
        dsimp [W']
        rw [Finset.card_erase_of_mem hx]
        omega
      obtain ⟨C, hC, hcard, havg⟩ :=
        ih W' (Finset.erase_ssubset hx) (by omega)
      refine ⟨C, hC.trans (Finset.erase_subset x W), hcard, ?_⟩
      by_cases hzero : W'.card = 0
      · have hempty : C = ∅ := Finset.card_eq_zero.mp (by omega)
        simp [hempty]
      have hsum : (∑ y ∈ W, w y) = (∑ y ∈ W', w y) + w x :=
        (Finset.sum_erase_add W w hx).symm
      have hsumle : (∑ y ∈ W', w y) ≤ W'.card * w x := by
        simpa only [Finset.sum_const, smul_eq_mul] using
          (Finset.sum_le_sum fun y (hy : y ∈ W') => hmax y (Finset.mem_of_mem_erase hy))
      apply Nat.le_of_mul_le_mul_left (c := W'.card) _ (by omega)
      rw [hc, hsum]
      nlinarith only [havg,
        Nat.mul_le_mul_left W'.card havg, Nat.mul_le_mul_left k hsumle]
  have edges (C : Finset V) (hC : C ⊆ B j) (hcard : C.card = r) :
      T ≤ ∑ x ∈ C, w x := by
    have hAcol (x : V) (hx : x ∈ A) : x ∉ Z ∧ f x = i :=
      (Finset.mem_filter.mp hx).2
    have hCcol (x : V) (hx : x ∈ C) : x ∉ Z ∧ f x = j :=
      (Finset.mem_filter.mp (hC hx)).2
    have hdisj : Disjoint A C := Finset.disjoint_left.mpr fun x hxa hxc =>
      hij ((hAcol x hxa).2.symm.trans (hCcol x hxc).2)
    let F (x : V) : Fin 4 := if x ∈ C then 3 else (f x).castSucc
    have hthree (a : Fin 3) : a.castSucc ≠ (3 : Fin 4) := by
      intro h
      have hval := congrArg Fin.val h
      change a.val = 3 at hval
      omega
    have hF (x y : V) (hxy : G.Adj x y) : F x ≠ F y := by
      by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
      · exact (hf x y hxy ((hCcol x hx).2.trans (hCcol y hy).2.symm)).elim
      · simpa [F, hx, hy, eq_comm] using hthree (f y)
      · simpa [F, hx, hy] using hthree (f x)
      · intro h
        simp only [F, hx, hy, if_false] at h
        exact hf x y hxy (Fin.castSucc_injective _ h)
    let M : Finset (Fin 4) := {i.castSucc, 3}
    have hp : j.castSucc ∉ M := by
      simp only [M, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hij (Fin.castSucc_injective _ h.symm), hthree j⟩
    have hS : Finset.univ.filter (fun x => x ∉ Z ∧ F x ∈ M) = A ∪ C := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hx : x ∈ C
      · simp [F, M, hx, (hCcol x hx).1]
      · simp only [F, M, hx, if_false, Finset.mem_insert, Finset.mem_singleton,
          hthree, or_false]
        constructor
        · rintro ⟨hn, heq⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hn, Fin.castSucc_injective _ heq⟩
        · intro ha
          exact ⟨(hAcol x ha).1, congrArg Fin.castSucc (hAcol x ha).2⟩
    have hb := bound F hF M j.castSucc hp
    rw [hS] at hb
    have hq : (A ∪ C).card = q := by
      rw [Finset.card_union_of_disjoint hdisj, hcard]
      change A.card ≤ q at hle
      change A.card + (q - A.card) = q
      omega
    let S : Set V := ↑(A ∪ C)
    let J := G.induce S
    let instS : Fintype S := Fintype.ofFinite S
    let L := A.subtype (· ∈ S)
    let R := C.subtype (· ∈ S)
    have hbip : J.IsBipartiteWith (L : Set S) (R : Set S) := by
      constructor
      · apply Set.disjoint_left.mpr
        intro x hx hy
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_subtype.mp hx) (Finset.mem_subtype.mp hy)
      · intro x y hxy
        have hx : x.val ∈ A ∨ x.val ∈ C := Finset.mem_union.mp x.property
        have hy : y.val ∈ A ∨ y.val ∈ C := Finset.mem_union.mp y.property
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact (hf _ _ hxy ((hAcol _ hx).2.trans (hAcol _ hy).2.symm)).elim
        · exact Or.inl ⟨Finset.mem_subtype.mpr hx, Finset.mem_subtype.mpr hy⟩
        · exact Or.inr ⟨Finset.mem_subtype.mpr hx, Finset.mem_subtype.mpr hy⟩
        · exact (hf _ _ hxy ((hCcol _ hx).2.trans (hCcol _ hy).2.symm)).elim
    have hdegree (x : S) (hx : x ∈ R) : J.degree x = w x.val := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        J.isBipartiteWith_neighborFinset' hbip hx]
      have heq : L.filter (fun y => J.Adj y x) = (A.filter (G.Adj x.val)).subtype (· ∈ S) := by
        ext y
        simp [L, J, G.adj_comm]
      rw [heq, Finset.card_subtype]
      change _ = (A.filter (G.Adj x.val)).card
      congr 1
      ext y
      simp only [Finset.mem_filter, S, Finset.mem_coe, Finset.mem_union]
      tauto
    have hsum : (∑ x ∈ R, J.degree x) = ∑ x ∈ C, w x := by
      rw [Finset.sum_congr rfl hdegree, Finset.sum_subtype_eq_sum_filter]
      congr 1
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_coe, Finset.mem_union]
      tauto
    have he : J.edgeSet.ncard = J.edgeFinset.card := by
      rw [← J.coe_edgeFinset, Set.ncard_coe_finset]
    calc
      T ≤ J.edgeSet.ncard := hb hq
      _ = J.edgeFinset.card := he
      _ = ∑ x ∈ R, J.degree x := (J.isBipartiteWith_sum_degrees_eq_card_edges' hbip).symm
      _ = ∑ x ∈ C, w x := hsum
  have hr : r ≤ U.card := by
    change q - (B i).card ≤ U.card
    omega
  obtain ⟨C, hC, hcard, havg⟩ := avg U r hr
  rw [Nat.mul_comm T U.card]
  exact (Nat.mul_le_mul_left U.card (edges C (hC.trans hU) hcard)).trans havg
