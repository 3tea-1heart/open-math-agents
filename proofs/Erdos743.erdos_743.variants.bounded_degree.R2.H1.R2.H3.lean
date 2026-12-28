import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2

-- Step Erdos743.erdos_743.variants.bounded_degree.R2.H1.R2.H3: hypothesis H3 of reduction Erdos743.erdos_743.variants.bounded_degree.R2.H1.R2
-- Credit: @istamenkovic
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373818

/- Exact-size extension for @bigdegenenergy's bounded degree reduction.
   See Joos, Kim, Kühn and Osthus, arXiv:1606.03953 for the tree packing theorem.
   The argument here only uses the residual minimum degree and the edge budget. -/
open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2

-- Keep the clique as a finset until the cycle is laid out in its canonical order.
private lemma spare_cycle {n a : ℕ} (H : SimpleGraph (Fin n)) (D : Finset (Fin n))
    (hn : 0 < n) (hb : 4 * D.card ≤ n) (hd : ∀ v, 17 * n ≤ 20 * H.degree v)
    (ha : a + 3 ≤ 5) :
    ∃ P : SimpleGraph (Fin n), P ≤ H ∧ P.edgeFinset.card = a + 3 ∧
      ∀ v, P.degree v = 0 ∨ (P.degree v = 2 ∧ v ∉ D) := by
  have pick (k : ℕ) (hk : k ≤ 5) :
      ∃ S : Finset (Fin n), S.card = k ∧ Disjoint S D ∧ H.IsClique (S : Set (Fin n)) := by
    induction k with
    | zero => exact ⟨∅, rfl, by simp, by rw [coe_empty]; exact isClique_empty⟩
    | succ k ih =>
      obtain ⟨S, hs, safe, cl⟩ := ih (by omega)
      have bound : 20 * (∑ v ∈ S, (n - H.degree v)) ≤ 4 * (3 * n) := by
        rw [mul_sum]
        have b := sum_le_card_nsmul S (fun v => 20 * (n - H.degree v)) (3 * n)
          (fun v _ => by have := hd v; omega)
        rw [smul_eq_mul] at b
        exact b.trans (Nat.mul_le_mul_right _ (by omega))
      obtain ⟨w, hw, adj⟩ := fresh_vertex H S D (by omega)
      have hnew : w ∉ S := fun h => (adj w h).ne rfl
      refine ⟨insert w S, by rw [card_insert_of_notMem hnew, hs], disjoint_insert_left.mpr ⟨hw, safe⟩, ?_⟩
      rw [coe_insert]
      exact cl.insert fun v hv _ => (adj v hv).symm
  obtain ⟨S, hs, safe, cl⟩ := pick _ ha
  let f := (S.orderEmbOfFin hs).toEmbedding
  have mem (i) : f i ∈ S := S.orderEmbOfFin_mem hs i
  refine ⟨(cycleGraph (a+3)).map f, ?_, ?_, ?_⟩
  · intro u v huv
    obtain ⟨i, j, hij, rfl, rfl⟩ := (map_adj f _ u v).mp huv
    exact cl (mem i) (mem j) (f.injective.ne hij.ne)
  · refine Eq.trans ?_ ((card_edgeFinset_map f (cycleGraph (a+3))).trans ?_)
    · exact edge_count_congr rfl
    have h := (cycleGraph (a+3)).sum_degrees_eq_twice_card_edges
    simp only [cycleGraph_degree_three_le, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul] at h
    omega
  · intro v
    by_cases hv : v ∈ ((cycleGraph (a+3)).map f).support
    · rw [support_map] at hv
      obtain ⟨i, _, rfl⟩ := hv
      refine Or.inr ⟨?_, Finset.disjoint_left.mp safe (mem i)⟩
      have deg (V : Type) (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
          G.degree v = (G.neighborSet v).ncard := (Set.ncard_eq_toFinset_card' _).symm
      rw [deg, neighborSet_map, Set.ncard_image_of_injective _ f.injective, ← deg]
      exact cycleGraph_degree_three_le
    · left
      rwa [degree_eq_zero_iff_notMem_support]

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2.H3 := by
  intro n c m _ hc hn hm G B hB hd hb he hgap
  induction m using Nat.strong_induction_on with
  | h m ih =>
    -- If a triangle would still leave room for a cycle, reserve it for the last step.
    obtain ⟨A, hA, bound, even, lo, hi⟩ :
        ∃ A : SimpleGraph (Fin n), A ≤ G ∧ (∀ v, A.degree v ≤ c) ∧
          (∀ v, Even ((G \ A)ᶜ.degree v)) ∧
          A.edgeFinset.card + 3 ≤ m ∧ m ≤ A.edgeFinset.card + 5 := by
      by_cases big : B.edgeFinset.card + 6 ≤ m
      · obtain ⟨A, hA, count, b, e⟩ := ih (m - 3) (by omega) (by omega) (by omega)
        exact ⟨A, hA, b, e, by omega, by omega⟩
      · exact ⟨B, hB, hb, he, hgap, by omega⟩
    let D := univ.filter fun v => c - 1 ≤ A.degree v
    have few : 4 * D.card ≤ n := by
      have h := card_nsmul_le_sum D (fun v => A.degree v) (c - 1)
        (fun v hv => (mem_filter.mp hv).2)
      rw [smul_eq_mul] at h
      have est := (h.trans (sum_le_sum_of_subset (subset_univ D))).trans
        A.sum_degrees_eq_twice_card_edges.le
      apply Nat.le_of_mul_le_mul_left _ (show 0 < c - 1 by omega)
      rw [show (c-1) * (4 * D.card) = 4 * (D.card * (c-1)) by ring]
      omega
    let a := m - A.edgeFinset.card - 3
    obtain ⟨P, hp, count, degrees⟩ := spare_cycle (a := a) (G \ A) D (by omega) few (by
      intro v
      have h := degree_difference hA v
      have h' := hd v
      have h'' := bound v
      refine le_trans (b := 20 * (G \ A).degree v) (by omega) ?_
      exact Nat.mul_le_mul_left 20 (le_of_eq (degree_congr v rfl))) (by unfold a; omega)
    have dis : Disjoint A P := disjoint_sdiff_self_right.mono_right hp
    have sub : A ⊔ P ≤ G := sup_le hA (hp.trans sdiff_le)
    refine ⟨A ⊔ P, sub, ?_, ?_, ?_⟩
    · refine Eq.trans ?_ ((edge_count_union dis).trans ?_)
      · exact edge_count_congr rfl
      unfold a at count
      omega
    · intro v
      rw [degree_union dis]
      rcases degrees v with h | ⟨h, safe⟩
      · simpa [h] using bound v
      · have : ¬ c - 1 ≤ A.degree v := fun hv => safe (mem_filter.mpr ⟨mem_univ _, hv⟩)
        omega
    · intro v
      have e := even v
      rw [degree_compl_difference hA] at e
      rw [degree_compl_difference sub, degree_union dis, ← Nat.add_assoc]
      apply e.add
      rcases degrees v with h | ⟨h, _⟩ <;> simp [h]
