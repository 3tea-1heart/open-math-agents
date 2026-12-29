import OMAStatements.S_mo_151567

namespace Mo151567

open Function Set Submodule

private theorem actualOrder_eq_columnOrder {k n : ℕ} (M : Fin n → Vec k) :
    actualOrder M = columnOrder M := by
  classical
  rw [actualOrder, columnOrder, Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    fun s (p : Equiv.Perm (Fin n)) => ∀ j, M (p j) = rowAct s (M j)), Nat.card_sigma, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  let σ : Vec k ≃ Vec k := s.arrowCongr (.refl _)
  change Nat.card {p : Equiv.Perm (Fin n) // ∀ j, M (p j) = σ (M j)} =
    (if ∀ v, fiberSize M (σ v) = fiberSize M v then 1 else 0) * _
  split_ifs with hc
  · obtain ⟨q, hq⟩ : ∃ q : Equiv.Perm (Fin n), ∀ j, M (q j) = σ (M j) := by
      refine ⟨.ofFiberEquiv (f := σ ∘ M) (g := M) fun c => Nonempty.some ?_, Equiv.ofFiberEquiv_map _⟩
      obtain ⟨v, rfl⟩ := σ.surjective c
      simp only [comp_apply, σ.injective.eq_iff]
      exact Finite.card_eq.1 (hc v).symm
    rw [one_mul, Nat.card_congr ((Equiv.mulRight q⁻¹).subtypeEquiv
      (q := fun r : Equiv.Perm (Fin n) => M ∘ r = M) fun p =>
        ((funext_iff.trans q.surjective.forall).trans (forall_congr' fun j => by simp [hq])).symm)]
    refine (DomMulAct.stabilizer_ncard M).trans ?_
    simp [fiberSize, ← Nat.card_coe_set_eq, Fintype.card_subtype]
  · rw [zero_mul]
    refine Nat.card_eq_zero.2 (.inl ⟨fun ⟨p, hp⟩ => hc fun v =>
      (Nat.card_congr (p.subtypeEquiv fun j => ?_)).symm⟩)
    rw [hp, σ.injective.eq_iff]

private abbrev F := ZMod 2

private def pivot {k n : ℕ} (M : Fin n → Vec k) (j : Fin n) : Prop :=
  M j ∉ span F (M '' Iio j)

private theorem prefixSpan {k n : ℕ} (M : Fin n → Vec k) (j : Fin n) :
    M j ∈ span F (M '' {i | i ≤ j ∧ pivot M i}) := by
  induction j using WellFoundedLT.induction with | _ j ih => ?_
  by_cases hp : pivot M j
  · exact subset_span ⟨j, ⟨le_rfl, hp⟩, rfl⟩
  refine span_le.2 ?_ (not_not.1 hp)
  rintro _ ⟨i, hi, rfl⟩
  exact span_mono (image_mono (by exact fun _ h => ⟨h.1.trans (le_of_lt hi), h.2⟩)) (ih i hi)

private theorem pivotIndep {k n : ℕ} (M : Fin n → Vec k) :
    LinearIndepOn F M {j | pivot M j} := by
  classical
  have cut (s : Finset (Fin n)) : (∀ j ∈ s, pivot M j) → LinearIndepOn F M s := by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.forall_mem_insert, Finset.coe_insert]
      exact fun h => (ih h.2).insert fun hm => h.1 (span_mono (image_mono ha) hm)
  simpa using cut {j | pivot M j} (by simp)

private theorem coordinates_pivot {k n : ℕ} {M : Fin n → Vec k} (b : Frame M) (i : Fin k) :
    coordinates b (M (b.val i)) = Pi.single i 1 := by
  simpa [coordinates] using (Module.Basis.mk b.2.1 b.2.2.ge).equiv_apply i (Pi.basisFun F (Fin k)) (.refl _)

private theorem pivots {k n : ℕ} (e : CoordinateChange k) {A : Fin n → Vec k} {g : Fin k → Fin n}
    (h1 : ∀ i, e (A (g i)) = Pi.single i 1) (h2 : ∀ j i, e (A j) i ≠ 0 → g i ≤ j) :
    range g = {j | pivot A j} := by
  ext j
  constructor
  · rintro ⟨i, rfl⟩ hmem
    have : span F (A '' Iio (g i)) ≤ ((LinearMap.proj i).comp e.toLinearMap).ker :=
      span_le.2 (by
        rintro _ ⟨a, ha, rfl⟩
        exact by_contra fun hne => (h2 a i hne).not_gt ha)
    simpa [h1] using this hmem
  · intro hp
    by_contra hnot
    apply hp
    rw [← ((Pi.basisFun F (Fin k)).map e.symm).sum_repr (A j)]
    refine sum_mem fun i _ => ?_
    by_cases hi : e (A j) i = 0
    · simp [hi]
    exact smul_mem _ _ (subset_span ⟨g i, lt_of_le_of_ne (h2 j i hi) fun he => hnot ⟨i, he⟩,
      by simp [← h1]⟩)

private theorem compatible_pivots {k n : ℕ} {M : Fin n → Vec k} {b : Frame M}
    {p : Equiv.Perm (Fin n)} (h : compatible b p) :
    range (p.symm ∘ b.val) = {j | pivot (M ∘ p) j} :=
  pivots (coordinates b) (fun i => by simp [coordinates_pivot])
    fun j i hj => by simpa using h.2 (p j) i hj

private theorem rref_iff {k n : ℕ} {M : Fin n → Vec k} (hM : span F (range M) = ⊤)
    {p : Equiv.Perm (Fin n)} {b : Frame M} (hb : compatible b p) (e : CoordinateChange k) :
    (matrixOf (e ∘ M ∘ p)).IsReducedRowEchelon ↔ e = coordinates b := by
  refine ⟨fun h => ?_, ?_⟩
  · have hnonzero i : matrixOf (e ∘ M ∘ p) i ≠ 0 := fun hz => by
      have := LinearMap.ext_on_range hM (f := (LinearMap.proj i).comp e.toLinearMap) (g := 0)
        fun j => by simpa [matrixOf] using congrFun hz (p.symm j)
      simpa using LinearMap.congr_fun this (e.symm (Pi.single i 1))
    choose g hg using fun i => Matrix.row_ne_zero_iff_exists_isLeadingEntry.1 (hnonzero i)
    have he i : e (M (p (g i))) = Pi.single i 1 := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simpa [matrixOf] using h.eq_one (hg j)
      · simpa [matrixOf, hj] using h.eq_zero_of_ne_of_isLeadingEntry hj (hg i)
    have hgb : g = p.symm ∘ b.val := by
      refine (StrictMono.range_inj (fun i j hij => ?_) hb.1).1 <|
        (pivots e (A := M ∘ p) he fun j i hj => le_of_not_gt fun hlt => hj ((hg i).1 j hlt)).trans
          (compatible_pivots hb).symm
      by_contra! hj
      exact (hg j).2 (h.isRowEchelon hij fun a ha => (hg i).1 a (ha.trans_le hj))
    refine ((Module.Basis.mk b.2.1 b.2.2.ge).ext' fun i => ?_).symm
    simpa [coordinates_pivot, hgb] using (he i).symm
  · rintro rfl
    have hlead i : (matrixOf (coordinates b ∘ M ∘ p)).IsLeadingEntry i (p.symm (b.val i)) :=
      ⟨fun j hj => by_contra fun hne => hj.not_ge (by simpa using hb.2 (p j) i hne),
        by simp [matrixOf, coordinates_pivot]⟩
    refine ⟨fun i₁ i₂ hi j hz => by_contra fun hne => ?_, fun i c hc => ?_, fun i₁ i₂ c hlt hc => ?_⟩
    · exact (hlead i₁).2 (hz _ ((hb.1 hi).trans_le (by simpa using hb.2 (p j) i₂ hne)))
    · simp [matrixOf, hc.unique (hlead i), coordinates_pivot]
    · simp [matrixOf, hc.unique (hlead i₂), coordinates_pivot, hlt.ne]

end Mo151567

open Mo151567 Function Set Submodule in
theorem OMA.solution : type_of% @OMA.S_mo_151567.main := by
  intro k n M hM
  classical
  have hex (p : Equiv.Perm (Fin n)) : ∃ b : Frame M, compatible b p := by
    let A := M ∘ p
    have hA : span F (range A) = ⊤ := (p.surjective.range_comp M).symm ▸ hM
    have hsp : span F (A '' {j | pivot A j}) = ⊤ := by
      rw [← top_le_iff, ← hA, span_le]
      rintro _ ⟨j, rfl⟩
      exact span_mono (image_mono fun _ h => h.2) (prefixSpan A j)
    let s := {j | pivot A j}.toFinset
    have hsc : s.card = k := by
      rw [toFinset_card, ← finrank_span_eq_card (pivotIndep A), ← image_eq_range, hsp, finrank_top,
        Module.finrank_fin_fun]
    let g := s.orderEmbOfFin hsc
    have hg : range g = {j | pivot A j} := by simp [g, s]
    let b : Frame M := ⟨p ∘ g, (linearIndepOn_range_iff g.injective A).1 (hg ▸ pivotIndep A),
      show span F (range (A ∘ g)) = ⊤ by rwa [range_comp, hg]⟩
    let d := Module.Basis.mk b.2.1 b.2.2.ge
    refine ⟨b, by simpa [b, comp_def] using g.strictMono, fun j i hne => ?_⟩
    have : M j ∈ span F (d '' {u | g u ≤ p.symm j}) := by
      refine span_mono ?_ (show M j ∈ span F (A '' {a | a ≤ p.symm j ∧ pivot A a}) by
        simpa [A] using prefixSpan A (p.symm j))
      rintro _ ⟨a, ⟨ha, hv⟩, rfl⟩
      obtain ⟨u, rfl⟩ : a ∈ range g := hg.ge hv
      exact ⟨u, ha, by simp [d, b, A]⟩
    simpa [b] using d.mem_span_image.1 this (Finsupp.mem_support_iff.2 hne)
  choose f hf using hex
  have hk b p : compatible b p ↔ f p = b := ⟨fun h => Subtype.ext <| funext fun i => p.symm.injective <|
    congrFun (((hf p).1.range_inj h.1).1 <| (compatible_pivots (hf p)).trans (compatible_pivots h).symm) i,
    fun h => h ▸ hf p⟩
  have hr p : reducedOrder M p = chartOrder (f p) := by
    simp only [reducedOrder, rref_iff hM (hf p), Finset.sum_ite_eq', Finset.mem_univ, if_true,
      actualOrder_eq_columnOrder]
    have : fiberSize (coordinates (f p) ∘ M ∘ p) = fiberSize (coordinates (f p) ∘ M) :=
      funext fun v => Nat.card_congr (p.subtypeEquiv fun _ => Iff.rfl)
    simp only [chartOrder, columnOrder, this]
  have hs (g : ℕ → ℕ) : ∑ p, g (reducedOrder M p) = ∑ b : Frame M, weight b * g (chartOrder b) := by
    simp only [hr, ← Fintype.sum_fiberwise' f fun b => g (chartOrder b), weight, hk,
      Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  refine ⟨by simp only [actualOrder_eq_columnOrder], le_antisymm (Finset.sup_le fun p _ => ?_)
    (Finset.sup_le fun b _ => ?_), fun p => ?_, fun r => ?_, hs id⟩
  · exact Finset.le_sup_of_le (Finset.mem_univ (f p))
      ((hr p).trans (if_neg (Nat.card_ne_zero.2 ⟨⟨⟨p, hf p⟩⟩, inferInstance⟩)).symm).le
  · split_ifs with h
    · exact bot_le
    obtain ⟨⟨p, hp⟩⟩ := (Nat.card_ne_zero.1 h).1
    exact Finset.le_sup_of_le (Finset.mem_univ p) (by rw [hr, (hk b p).1 hp])
  · simp only [rref_iff hM (hf p), existsUnique_eq]
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    exact (hs fun t => if t = r then 1 else 0).trans (by simp)
