import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R3_H1_R1

-- Credit: @bennybuoy
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/282386

open Finset SimpleGraph
open scoped Classical

private lemma mapped_bound {k n : ℕ} (G : SimpleGraph (Fin k)) (f : Fin k ↪ Fin n)
    (x : Fin n) : (G.map f).degree x ≤ G.maxDegree := by
  by_cases hx : x ∈ (G.map f).support
  · rw [support_map] at hx
    obtain ⟨a, _, rfl⟩ := hx
    have deg (V : Type) (H : SimpleGraph V) (v : V) [Fintype (H.neighborSet v)] :
        H.degree v = (H.neighborSet v).ncard := (Set.ncard_eq_toFinset_card' _).symm
    rw [deg, neighborSet_map, Set.ncard_image_of_injective _ f.injective, ← deg]
    exact G.degree_le_maxDegree a
  · rw [((G.map f).degree_eq_zero_iff_notMem_support x).mpr hx]
    exact Nat.zero_le _

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R3_H1_R1.H1 := by
  intro d
  refine ⟨1, ?_⟩
  intro n hn T hT
  let m := Nat.sqrt n
  have hm : 1 ≤ m := Nat.le_sqrt.mpr hn
  -- Give each tree its own row in an m by m grid. Injectivity of the
  -- grid embedding separates the rows without any endpoint arithmetic.
  let grid : Fin m × Fin m ↪ Fin n :=
    finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (Nat.sqrt_le n))
  let f : (k : Set.Icc 2 n) → Fin k ↪ Fin n := fun k =>
    if hk : k.val ≤ m then
      ⟨fun i => grid (⟨k.val - 1, by have := k.property.1; omega⟩, Fin.castLE hk i),
        fun _ _ h => (Fin.castLEEmb hk).injective (congrArg Prod.snd (grid.injective h))⟩
    else Fin.castLEEmb k.property.2
  let A := fun k : Set.Icc 2 n => (T k).map (f k)
  have sep : ∀ k l : Set.Icc 2 n, k.val < l.val → l.val ≤ m →
      Disjoint (A k).edgeSet (A l).edgeSet := by
    intro k l hkl hl
    apply Set.disjoint_left.mpr
    intro e he he'
    induction e
    rw [mem_edgeSet, map_adj] at he he'
    obtain ⟨a, _, _, ha, _⟩ := he
    obtain ⟨b, _, _, hb, _⟩ := he'
    have eq := ha.trans hb.symm
    simp only [f, dif_pos (hkl.le.trans hl), dif_pos hl, Function.Embedding.coeFn_mk] at eq
    have h := congrArg (fun z : Fin m × Fin m => z.1.val) (grid.injective eq)
    change k.val - 1 = l.val - 1 at h
    have := k.property.1
    omega
  have pack : ∀ r, 1 ≤ r → r ≤ m → ∃ B : SimpleGraph (Fin n),
      (∀ x, B.degree x ≤ d * r) ∧ B.edgeSet.ncard = r.choose 2 ∧
      ∀ e, e ∈ B.edgeSet ↔ ∃ k : Set.Icc 2 n, k.val ≤ r ∧ e ∈ (A k).edgeSet := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base =>
      intro _
      refine ⟨⊥, by simp, by simp, ?_⟩
      intro e
      simp only [edgeSet_bot, Set.notMem_empty, false_iff]
      rintro ⟨k, hk, _⟩
      have := k.property.1
      omega
    | succ r hr ih =>
      intro h
      obtain ⟨B, hd, hc, he⟩ := ih (by omega)
      let l : Set.Icc 2 n := ⟨r + 1, by exact ⟨by omega, h.trans (Nat.sqrt_le_self n)⟩⟩
      obtain ⟨ht, hb⟩ := hT l ⟨l.property.1, h⟩
      have dis : Disjoint B.edgeSet (A l).edgeSet := by
        apply Set.disjoint_left.mpr
        intro e he₁ he₂
        obtain ⟨k, hk, ha⟩ := (he e).mp he₁
        exact Set.disjoint_left.mp (sep k l (Nat.lt_succ_of_le hk) h) ha he₂
      refine ⟨B ⊔ A l, ?_, ?_, ?_⟩
      · intro x
        rw [← card_neighborFinset_eq_degree, neighborFinset_sup, Nat.mul_succ]
        exact (card_union_le _ _).trans (Nat.add_le_add (hd x) ((mapped_bound (T l) (f l) x).trans hb))
      · have ha : (A l).edgeSet.ncard + 1 = r + 1 := by
          unfold A
          rw [edgeSet_map, Set.ncard_image_of_injective _ (f l).sym2Map.injective]
          have tree := ht.card_edgeFinset
          rw [Fintype.card_fin, edgeFinset, ← Set.ncard_eq_toFinset_card'] at tree
          exact tree
        rw [edgeSet_sup, Set.ncard_union_eq dis, hc, Nat.add_right_cancel ha,
          Nat.choose_succ_succ r 1, Nat.choose_one_right, Nat.add_comm]
      · intro e
        rw [edgeSet_sup, Set.mem_union, he]
        constructor
        · rintro (⟨k, hk, ha⟩ | ha)
          · exact ⟨k, by omega, ha⟩
          · exact ⟨l, le_rfl, ha⟩
        · rintro ⟨k, hk, ha⟩
          by_cases hkr : k.val ≤ r
          · exact Or.inl ⟨k, hkr, ha⟩
          · have eq : k = l := Subtype.ext (show k.val = r + 1 by omega)
            exact Or.inr (eq ▸ ha)
  obtain ⟨B, hd, hc, he⟩ := pack m hm le_rfl
  refine ⟨B, fun k => f k, B.maxDegree_le_of_forall_degree_le _ hd, ?_, ?_, sep⟩
  · exact (Set.ncard_eq_toFinset_card' B.edgeSet).symm.trans hc
  · exact fun k hk => ⟨(f k).injective, fun {e} ha => (he e).mpr ⟨k, hk, ha⟩⟩
