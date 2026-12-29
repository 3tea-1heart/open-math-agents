import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1_H1_R2_H1_R1_H1_R1

/-!
Double-counting proof that a C4-free bipartite graph on at most 10 vertices
with 3 vertices of degree 2 in one part and all other vertices of degree 3
cannot exist.
-/

namespace OMA.Erdos64Bip10NoCommon

open SimpleGraph Finset

private lemma mk_c4 {V : Type} {G : SimpleGraph V}
    {y1 y2 a1 a2 : V}
    (hy : y1 ≠ y2) (ha : a1 ≠ a2)
    (h11 : G.Adj y1 a1) (h21 : G.Adj a1 y2)
    (h22 : G.Adj y2 a2) (h12 : G.Adj a2 y1)
    (hya1 : y1 ≠ a2) (hya2 : y2 ≠ a1) (hy1a1 : y1 ≠ a1) (hy2a2 : y2 ≠ a2) :
    ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length = 4 := by
  let c : G.Walk y1 y1 :=
    Walk.cons h11 (Walk.cons h21 (Walk.cons h22 (Walk.cons h12 Walk.nil)))
  refine ⟨y1, c, ?_, rfl⟩
  rw [Walk.isCycle_def]
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · change ([s(y1, a1), s(a1, y2), s(y2, a2), s(a2, y1)] : List (Sym2 V)).Nodup
    simp [List.nodup_cons, hy, ha, hya1, hy1a1, hy2a2,
      Ne.symm hy, Ne.symm hya1, Ne.symm hya2, Ne.symm hy1a1]
  · simp [c]
  · change ([a1, y2, a2, y1] : List V).Nodup
    simp [ha, hy2a2, Ne.symm hy, Ne.symm hya1, Ne.symm hya2, Ne.symm hy1a1]

end OMA.Erdos64Bip10NoCommon

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R2_H1_R1_H1_R1.H1 := by
  classical
  intro V G _ _ _ T hcard hT hdeg _ hbip hnoC4 _
  exfalso
  obtain ⟨f, hf_adj, hf_T⟩ := hbip
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨t0, ht0⟩ := hTne
  let c0 : Bool := f t0
  let A : Finset V := Finset.univ.filter (fun v => f v = c0)
  let B : Finset V := Finset.univ.filter (fun v => f v ≠ c0)
  have hTA : T ⊆ A := by
    intro x hx
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hf_T x hx t0 ht0
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
    exact hxB hxA
  have hunionAB : A ∪ B = Finset.univ := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em (f x = c0)
  have hcardAB : A.card + B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisjAB, hunionAB, Finset.card_univ]
  have hA_nb : ∀ x ∈ A, G.neighborFinset x ⊆ B := by
    intro x hx y hy
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [SimpleGraph.mem_neighborFinset] at hy
    intro hfy
    exact hf_adj x y hy (hx.trans hfy.symm)
  have hB_nb : ∀ y ∈ B, G.neighborFinset y ⊆ A := by
    intro y hy x hx
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [SimpleGraph.mem_neighborFinset] at hx
    have hne := hf_adj y x hx
    cases hfy : f y <;> cases hfx : f x <;> cases hc0 : c0 <;> simp_all
  have hsum_eq : ∑ x ∈ A, G.degree x = ∑ y ∈ B, G.degree y := by
    have hL : ∑ x ∈ A, G.degree x = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_filter]
      have hfilt : B.filter (fun y => G.Adj x y) = G.neighborFinset x := by
        ext y
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨fun h => h.2, fun h => ⟨hA_nb x hx (by simpa [SimpleGraph.mem_neighborFinset] using h), h⟩⟩
      rw [hfilt, Finset.sum_const, smul_eq_mul, mul_one]
    have hR : ∑ y ∈ B, G.degree y = ∑ y ∈ B, ∑ x ∈ A, if G.Adj x y then 1 else 0 := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_filter]
      have hfilt : A.filter (fun x => G.Adj x y) = G.neighborFinset y := by
        ext x
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨fun h => h.2.symm, fun h => ⟨hB_nb y hy (by simpa [SimpleGraph.mem_neighborFinset] using h), h.symm⟩⟩
      rw [hfilt, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hL, hR, Finset.sum_comm]
  have hsumB : ∑ y ∈ B, G.degree y = 3 * B.card := by
    have hdegB : ∀ y ∈ B, G.degree y = 3 := by
      intro y hy
      have hyT : y ∉ T := fun h => Finset.disjoint_left.mp hdisjAB (hTA h) hy
      simp [hdeg y, hyT]
    rw [Finset.sum_congr rfl hdegB, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsumA : (∑ x ∈ A, G.degree x) + T.card = 3 * A.card := by
    have hTsum : ∑ x ∈ A, (if x ∈ T then (1 : ℕ) else 0) = T.card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hTA h, h⟩⟩
    rw [← hTsum, ← Finset.sum_add_distrib]
    have h3 : ∀ x ∈ A, G.degree x + (if x ∈ T then 1 else 0) = 3 := by
      intro x _
      by_cases hx : x ∈ T <;> simp [hdeg x, hx]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]
  have hAeq : A.card = B.card + 1 := by omega
  have hAge3 : 3 ≤ A.card := by
    have := Finset.card_le_card hTA
    omega
  have hdisj_pairs : (B : Set V).PairwiseDisjoint (fun y => (G.neighborFinset y).powersetCard 2) := by
    intro y1 hy1 y2 hy2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro P hP1 hP2
    rw [Finset.mem_powersetCard] at hP1 hP2
    obtain ⟨a1, a2, ha12, rfl⟩ := Finset.card_eq_two.mp hP1.2
    have ha1_1 : G.Adj y1 a1 := by simpa [SimpleGraph.mem_neighborFinset] using hP1.1 (by simp)
    have ha2_1 : G.Adj y1 a2 := by simpa [SimpleGraph.mem_neighborFinset] using hP1.1 (by simp)
    have ha1_2 : G.Adj y2 a1 := by simpa [SimpleGraph.mem_neighborFinset] using hP2.1 (by simp)
    have ha2_2 : G.Adj y2 a2 := by simpa [SimpleGraph.mem_neighborFinset] using hP2.1 (by simp)
    have ha1A : a1 ∈ A := hB_nb y1 hy1 (by simpa [SimpleGraph.mem_neighborFinset] using ha1_1)
    have ha2A : a2 ∈ A := hB_nb y1 hy1 (by simpa [SimpleGraph.mem_neighborFinset] using ha2_1)
    have hne_BA : ∀ y ∈ B, ∀ a ∈ A, y ≠ a := fun y hy a ha heq =>
      Finset.disjoint_left.mp hdisjAB (heq ▸ ha) hy
    exact hnoC4 (OMA.Erdos64Bip10NoCommon.mk_c4 hne ha12 ha1_1 ha1_2.symm ha2_2 ha2_1.symm
      (hne_BA y1 hy1 a2 ha2A) (hne_BA y2 hy2 a1 ha1A)
      (hne_BA y1 hy1 a1 ha1A) (hne_BA y2 hy2 a2 ha2A))
  have hsub : B.biUnion (fun y => (G.neighborFinset y).powersetCard 2) ⊆ A.powersetCard 2 := by
    intro P hP
    rw [Finset.mem_biUnion] at hP
    obtain ⟨y, hy, hPy⟩ := hP
    rw [Finset.mem_powersetCard] at hPy ⊢
    exact ⟨hPy.1.trans (hB_nb y hy), hPy.2⟩
  have hle_choose : 3 * B.card ≤ Nat.choose A.card 2 := by
    calc 3 * B.card
        = ∑ y ∈ B, ((G.neighborFinset y).powersetCard 2).card := by
          have h3 : ∀ y ∈ B, ((G.neighborFinset y).powersetCard 2).card = 3 := by
            intro y hy
            rw [Finset.card_powersetCard, SimpleGraph.card_neighborFinset_eq_degree]
            have hyT : y ∉ T := fun h => Finset.disjoint_left.mp hdisjAB (hTA h) hy
            simp [hdeg y, hyT]
          rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = (B.biUnion (fun y => (G.neighborFinset y).powersetCard 2)).card :=
          (Finset.card_biUnion hdisj_pairs).symm
      _ ≤ (A.powersetCard 2).card := Finset.card_le_card hsub
      _ = Nat.choose A.card 2 := Finset.card_powersetCard 2 A
  have hBcases : B.card = 2 ∨ B.card = 3 ∨ B.card = 4 := by omega
  rcases hBcases with hB | hB | hB <;> rw [hAeq, hB] at hle_choose <;>
    simp [Nat.choose] at hle_choose
