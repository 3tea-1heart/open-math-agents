import OMAReductions.R_Erdos644_erdos_644_parts_ii_R3

-- Step Erdos644.erdos_644.parts.ii.R3.H1: hypothesis H1 of reduction Erdos644.erdos_644.parts.ii.R3
-- Credit: @amp2600
-- H1 := ∀ r : ℕ, 3 ≤ r →   let f (k : ℕ) := ((Hypergraph.subfamilyTransversalBound k r 2).toNat : ℝ)   Monotone f ∧ ∀ C : ℝ, ∃ n : ℕ, 0 < n ∧ C < f n

open Finset Hypergraph Erdos644

-- In a larger uniformity, allow extra copies of any member of an edge.
-- Keep a base copy of every vertex for lifting local transversals.
private theorem pad_mono {k l r : ℕ} (h : k ≤ l) (hr : 3 ≤ r) :
    subfamilyTransversalBound k r 2 ≤ subfamilyTransversalBound l r 2 := by
  classical
  unfold subfamilyTransversalBound
  refine le_iInf fun b => le_iInf fun hb => iInf_le_of_le b (iInf_le_of_le ?_ le_rfl)
  intro V F hu hl
  let base (x : V) := (x, (0 : ℕ))
  let proj (s : Finset (V × ℕ)) := s.image Prod.fst
  let G : Set (Finset (V × ℕ)) := {s | s.card = l ∧ proj s ∈ F ∧ ∀ x ∈ proj s, base x ∈ s}
  have hu' : ∀ s ∈ G, s.card = l := fun _ hs => hs.1
  have hl' : ∀ E : Finset (Finset (V × ℕ)), (↑E : Set _) ⊆ G → E.card ≤ r →
      (E : Set (Finset (V × ℕ))).HasFiniteTransversal 2 := by
    intro E he hc
    obtain ⟨S, hS, hit⟩ := hl (E.image proj) (by
      intro e hmem
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hmem
      exact (he hs).2.1) (card_image_le.trans hc)
    refine ⟨S.image base, card_image_le.trans hS, ?_⟩
    intro s hs
    obtain ⟨x, hx, hx'⟩ := hit (proj s) (mem_image_of_mem _ hs)
    exact ⟨base x, mem_image_of_mem _ hx, (he hs).2.2 x hx'⟩
  obtain ⟨T, hT, hit⟩ := hb _ G hu' hl'
  refine ⟨proj T, card_image_le.trans hT, ?_⟩
  intro e he
  obtain ⟨S, _, hS⟩ := hl {e} (by simpa using he) (by simp; omega)
  obtain ⟨x, _, hx⟩ := hS e (by simp)
  let extra (i : ℕ) := (x, i + 1)
  let s := e.image base ∪ (range (l - k)).image extra
  have hs : proj s = e := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      rcases mem_union.mp hz with hz|hz
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
        exact hv
      · obtain ⟨v, _, rfl⟩ := mem_image.mp hz
        exact hx
    · exact fun hy => mem_image.mpr ⟨base y, mem_union_left _ (mem_image_of_mem _ hy), rfl⟩
  have hd : Disjoint (e.image base) ((range (l-k)).image extra) := by
    simp [disjoint_left, base, extra]
  have hcard : s.card = l := by
    unfold s
    rw [card_union_of_disjoint hd, card_image_of_injective _ (show Function.Injective base by
      intro u v; simp [base]), card_image_of_injective _ (show Function.Injective extra by
      intro u v; simp [extra]), card_range, hu e he]
    omega
  have hg : s ∈ G := by
    refine ⟨hcard, by rwa [hs], ?_⟩
    rw [hs]
    exact fun y hy => mem_union_left _ (mem_image_of_mem _ hy)
  obtain ⟨z, hzt, hzs⟩ := hit s hg
  exact ⟨z.1, mem_image_of_mem _ hzt, hs ▸ (show z.1 ∈ proj s from mem_image_of_mem _ hzs)⟩

-- As suggested in R3, use all k-sets. Each small subfamily has a common point.
private theorem lower644 (r d : ℕ) (hd : 0 < d) :
    ((d + 1 : ℕ) : ℕ∞) ≤ subfamilyTransversalBound (r*d) r 2 := by
  classical
  unfold subfamilyTransversalBound
  refine le_iInf fun b => le_iInf fun hb => ?_
  let V := Fin (r*d+d)
  let F : Set (Finset V) := {e | e.card = r*d}
  have hu : ∀ e ∈ F, e.card = r*d := fun _ he => he
  have hv : Fintype.card V = r*d+d := Fintype.card_fin _
  have hl : ∀ E : Finset (Finset V), (↑E : Set _) ⊆ F → E.card ≤ r →
      (E : Set (Finset V)).HasFiniteTransversal 2 := by
    intro E he hc
    let U := E.biUnion fun e => eᶜ
    have hc' : U.card ≤ r*d :=
      (card_biUnion_le_card_mul E (fun e => eᶜ) d (by
        intro e hem
        rw [card_compl, hv, hu e (he hem)]
        omega)).trans (Nat.mul_le_mul_right _ hc)
    have pos : 0 < Uᶜ.card := by rw [card_compl, hv]; omega
    obtain ⟨x, hx⟩ := card_pos.mp pos
    refine ⟨{x}, by simp, fun e hem => ⟨x, by simp, ?_⟩⟩
    by_contra h
    exact mem_compl.mp hx (mem_biUnion.mpr ⟨e, hem, mem_compl.mpr h⟩)
  obtain ⟨T, hT, hit⟩ := hb _ F hu hl
  suffices d+1 ≤ b by exact_mod_cast this
  by_contra! h
  obtain ⟨e, he, hec⟩ := exists_subset_card_eq (show r*d ≤ Tᶜ.card by rw [card_compl, hv]; omega)
  obtain ⟨x, hx, hxe⟩ := hit e hec
  exact mem_compl.mp (he hxe) hx

theorem OMA.solution : OMA.R_Erdos644_erdos_644_parts_ii_R3.H1 := by
  intro r hr
  constructor
  · intro k l h
    exact Nat.cast_le.mpr (ENat.toNat_le_toNat (pad_mono h hr) (transversalBound_lt_top l r hr).ne)
  · intro C
    obtain ⟨d, hd⟩ := exists_nat_gt (max C 0)
    have hd' : 0 < d := by exact_mod_cast lt_of_le_of_lt (le_max_right C 0) hd
    refine ⟨r*d, ?_, ?_⟩
    · positivity
    · have h := ENat.toNat_le_toNat (lower644 r d hd') (transversalBound_lt_top (r*d) r hr).ne
      rw [ENat.toNat_natCast] at h
      exact (lt_of_le_of_lt (le_max_left C 0) hd).trans_le (Nat.cast_le.mpr (by omega : d ≤ _))
