-- Credit: @GusEllerm

import OMAReductions.R_mo_240215_R2

namespace OMA_mo_240215_R2_H1

open Set TopologicalSpace OMA.S_mo_240215
open scoped Classical

private lemma exists_isOpen_closure_subset {Z : Type*} [TopologicalSpace Z] [NormalSpace Z]
    {K U : Set Z} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ M : Set Z, IsOpen M ∧ K ⊆ M ∧ closure M ⊆ U := by
  obtain ⟨M, N, hM, hN, hKM, hUcN, hdisj⟩ :=
    normal_separation hK hU.isClosed_compl (Set.disjoint_compl_right_iff_subset.mpr hKU)
  refine ⟨M, hM, hKM, ?_⟩
  have hsub : M ⊆ Nᶜ := hdisj.subset_compl_right
  refine (closure_minimal hsub hN.isClosed_compl).trans ?_
  intro x hx
  by_contra hxU
  exact hx (hUcN hxU)

private lemma coveringDimensionLE_same_index {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (hdim : CoveringDimensionLE X n) (U : Fin k → Set X)
    (ho : ∀ i, IsOpen (U i)) (hc : (⋃ i, U i) = Set.univ) :
    ∃ W : Fin k → Set X, (∀ i, IsOpen (W i)) ∧ (⋃ i, W i) = Set.univ ∧
      (∀ i, W i ⊆ U i) ∧ ∀ x : X, (Finset.univ.filter fun i => x ∈ W i).card ≤ n + 1 := by
  classical
  obtain ⟨m, V, hVo, hVc, href, hord⟩ := hdim k U ho hc
  choose φ hφ using href
  refine ⟨fun i => ⋃ (j : Fin m) (_ : φ j = i), V j, ?_, ?_, ?_, ?_⟩
  · intro i
    exact isOpen_iUnion fun j => isOpen_iUnion fun _ => hVo j
  · apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃ j, V j := by rw [hVc]; trivial
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨φ j, Set.mem_iUnion₂.mpr ⟨j, rfl, hj⟩⟩
  · intro i x hx
    obtain ⟨j, rfl, hj⟩ := Set.mem_iUnion₂.mp hx
    exact hφ j hj
  · intro x
    have hsub : (Finset.univ.filter fun i => x ∈ ⋃ (j : Fin m) (_ : φ j = i), V j) ⊆
        (Finset.univ.filter fun j : Fin m => x ∈ V j).image φ := by
      intro i hi
      rw [Finset.mem_filter] at hi
      obtain ⟨j, rfl, hj⟩ := Set.mem_iUnion₂.mp hi.2
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
    calc (Finset.univ.filter fun i => x ∈ ⋃ (j : Fin m) (_ : φ j = i), V j).card
        ≤ ((Finset.univ.filter fun j : Fin m => x ∈ V j).image φ).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter fun j : Fin m => x ∈ V j).card := Finset.card_image_le
      _ = Nat.card {j : Fin m // x ∈ V j} := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      _ ≤ n + 1 := hord x

private lemma finite_closed_shrinking {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {k : ℕ} (U : Fin k → Set X) (ho : ∀ i, IsOpen (U i)) (hc : (⋃ i, U i) = Set.univ) :
    ∃ C : Fin k → Set X, (∀ i, IsClosed (C i)) ∧ (∀ i, C i ⊆ U i) ∧ (⋃ i, C i) = Set.univ := by
  classical
  suffices ∀ m : ℕ, m ≤ k →
      ∃ T : Fin k → Set X,
        (∀ i : Fin k, IsOpen (T i)) ∧
        (∀ i : Fin k, i.val < m → closure (T i) ⊆ U i) ∧
        (∀ i : Fin k, m ≤ i.val → T i = U i) ∧
        (⋃ i, T i) = Set.univ by
    obtain ⟨T, _, hcl, _, hcov⟩ := this k le_rfl
    refine ⟨fun i => closure (T i), fun _ => isClosed_closure, fun i => hcl i i.isLt, ?_⟩
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃ i, T i := by rw [hcov]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i, subset_closure hi⟩
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨U, ho, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, hc⟩
  | succ m ih =>
    intro hmk
    obtain ⟨T, hTo, hTcl, hTeq, hTcov⟩ := ih (Nat.le_of_succ_le hmk)
    let idx : Fin k := ⟨m, hmk⟩
    let rest : Set X := ⋃ (j : Fin k) (_ : j ≠ idx), T j
    have hrest : IsOpen rest := isOpen_iUnion fun j => isOpen_iUnion fun _ => hTo j
    have hsub : restᶜ ⊆ U idx := by
      intro x hx
      have hmem : x ∈ ⋃ j, T j := by rw [hTcov]; trivial
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
      by_cases hji : j = idx
      · rw [hji, hTeq idx le_rfl] at hj
        exact hj
      · exact False.elim (hx (Set.mem_iUnion₂.mpr ⟨j, hji, hj⟩))
    obtain ⟨M, hMo, hKM, hMcl⟩ := exists_isOpen_closure_subset hrest.isClosed_compl (ho idx) hsub
    refine ⟨Function.update T idx M, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = idx
      · subst h; simp [hMo]
      · simp [h, hTo i]
    · intro i hi
      by_cases h : i = idx
      · subst h; simp [hMcl]
      · have hilt : i.val < m := by
          have hne : i.val ≠ m := fun he => h (Fin.ext he)
          omega
        simp [h, hTcl i hilt]
    · intro i hi
      have hne : i ≠ idx := fun h => by
        have : i.val = m := congrArg Fin.val h
        omega
      simp [hne, hTeq i (Nat.le_of_succ_le hi)]
    · apply Set.eq_univ_of_forall
      intro x
      by_cases hx : x ∈ rest
      · obtain ⟨j, hji, hj⟩ := Set.mem_iUnion₂.mp hx
        refine Set.mem_iUnion.mpr ⟨j, ?_⟩
        simp [hji, hj]
      · refine Set.mem_iUnion.mpr ⟨idx, ?_⟩
        simp [hKM hx]

private lemma coveringDimensionLE_closed_subset {Z : Type*} [TopologicalSpace Z] {n : ℕ}
    {F E : Set Z} (hFE : E ⊆ F) (hEc : IsClosed E) (hdim : CoveringDimensionLE F n) :
    CoveringDimensionLE E n := by
  let S : Set F := Subtype.val ⁻¹' E
  have hSc : IsClosed S := hEc.preimage continuous_subtype_val
  have hSdim : CoveringDimensionLE S n := by
    intro k U ho hc
    cases k with
    | zero =>
      refine ⟨0, U, ho, hc, fun j => ⟨j, Subset.rfl⟩, ?_⟩
      intro x
      have hx : x ∈ ⋃ i, U i := by rw [hc]; trivial
      obtain ⟨i, _⟩ := Set.mem_iUnion.mp hx
      exact Fin.elim0 i
    | succ k =>
      choose W hWo hWe using fun i => isOpen_induced_iff.mp (ho i)
      have hcov : (⋃ i, W i ∪ Sᶜ) = Set.univ := by
        apply Set.eq_univ_of_forall
        intro x
        by_cases hx : x ∈ S
        · have hm : (⟨x, hx⟩ : S) ∈ ⋃ i, U i := by rw [hc]; trivial
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm
          rw [← hWe i] at hi
          exact Set.mem_iUnion.mpr ⟨i, Or.inl hi⟩
        · exact Set.mem_iUnion.mpr ⟨0, Or.inr hx⟩
      obtain ⟨m, V, hVo, hVc, href, hord⟩ :=
        hdim _ _ (fun i => (hWo i).union hSc.isOpen_compl) hcov
      refine ⟨m, fun j => Subtype.val ⁻¹' V j, fun j => (hVo j).preimage continuous_subtype_val,
        by rw [← preimage_iUnion, hVc, preimage_univ], ?_, fun x => hord x.val⟩
      intro j
      obtain ⟨i, hi⟩ := href j
      refine ⟨i, ?_⟩
      rw [← hWe i]
      exact fun x hx => (hi hx).resolve_right (fun h => h x.property)
  let e : E ≃ₜ S :=
    { toFun := fun x => ⟨⟨x.val, hFE x.property⟩, x.property⟩
      invFun := fun y => ⟨y.val.val, y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        (continuous_subtype_val.subtype_mk (fun x => hFE x.property)).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  intro k U ho hc
  obtain ⟨m, V, hVo, hVc, href, hord⟩ := hSdim k (fun i => e.symm ⁻¹' U i)
    (fun i => (ho i).preimage e.symm.continuous)
    (by rw [← preimage_iUnion, hc, preimage_univ])
  refine ⟨m, fun j => e ⁻¹' V j, fun j => (hVo j).preimage e.continuous,
    by rw [← preimage_iUnion, hVc, preimage_univ], ?_, fun x => hord (e x)⟩
  intro j
  obtain ⟨i, hi⟩ := href j
  exact ⟨i, fun x hx => by simpa using hi hx⟩

private lemma metric_swelling {Z : Type*} [MetricSpace Z] {k n : ℕ}
    (C H : Fin k → Set Z) (hC : ∀ i, IsClosed (C i)) (hH : ∀ i, IsOpen (H i))
    (hCH : ∀ i, C i ⊆ H i)
    (hord : ∀ x : Z, (Finset.univ.filter fun i => x ∈ C i).card ≤ n + 1) :
    ∃ O : Fin k → Set Z, (∀ i, IsOpen (O i)) ∧ (∀ i, C i ⊆ O i) ∧ (∀ i, O i ⊆ H i) ∧
      ∀ x : Z, (Finset.univ.filter fun i => x ∈ O i).card ≤ n + 1 := by
  classical
  let Bad (i : Fin k) :=
    {s : Finset (Fin k) // i ∈ s ∧ (∀ j ∈ s, (C j).Nonempty) ∧ (⋂ j ∈ s, C j) = ∅}
  let O (i : Fin k) : Set Z :=
    if (C i).Nonempty then
      H i ∩ ⋂ s : Bad i, ⋃ j ∈ s.val, {x : Z | Metric.infDist x (C i) < Metric.infDist x (C j)}
    else ∅
  refine ⟨O, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [O]
    split_ifs
    · refine (hH i).inter (isOpen_iInter_of_finite fun s => ?_)
      refine isOpen_biUnion fun j _ => ?_
      exact isOpen_lt (Metric.continuous_infDist_pt (C i)) (Metric.continuous_infDist_pt (C j))
    · exact isOpen_empty
  · intro i x hx
    have hne : (C i).Nonempty := ⟨x, hx⟩
    dsimp only [O]
    rw [if_pos hne]
    refine ⟨hCH i hx, Set.mem_iInter.mpr fun s => ?_⟩
    have hnotall : ¬ ∀ j ∈ s.val, x ∈ C j := by
      intro hall
      have hxinter : x ∈ ⋂ j ∈ s.val, C j := Set.mem_biInter hall
      rw [s.property.2.2] at hxinter
      exact hxinter
    push Not at hnotall
    obtain ⟨j, hj, hxnot⟩ := hnotall
    refine Set.mem_biUnion hj ?_
    change Metric.infDist x (C i) < Metric.infDist x (C j)
    rw [Metric.infDist_zero_of_mem hx]
    refine lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm ?_)
    intro hzero
    have hmemcl : x ∈ closure (C j) :=
      (Metric.mem_closure_iff_infDist_zero (s.property.2.1 j hj)).mpr hzero
    rw [(hC j).closure_eq] at hmemcl
    exact hxnot hmemcl
  · intro i
    dsimp only [O]
    split_ifs
    · exact Set.inter_subset_left
    · exact Set.empty_subset _
  · intro x
    by_contra hgt
    push Not at hgt
    let s : Finset (Fin k) := Finset.univ.filter fun i => x ∈ O i
    have hsgt : n + 1 < s.card := hgt
    have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
    have hCne : ∀ j ∈ s, (C j).Nonempty := by
      intro j hj
      have hxO : x ∈ O j := (Finset.mem_filter.mp hj).2
      dsimp only [O] at hxO
      by_contra hnot
      rw [if_neg hnot] at hxO
      exact hxO
    have hinter : (⋂ j ∈ s, C j) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro y hy
      have hsub : s ⊆ Finset.univ.filter fun j => y ∈ C j := by
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.mem_iInter₂.mp hy j hj⟩
      have hle := (Finset.card_le_card hsub).trans (hord y)
      omega
    obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun j => Metric.infDist x (C j)) hsne
    have hxO : x ∈ O i₀ := (Finset.mem_filter.mp hi₀).2
    dsimp only [O] at hxO
    rw [if_pos (hCne i₀ hi₀)] at hxO
    have hmem := Set.mem_iInter.mp hxO.2 ⟨s, hi₀, hCne, hinter⟩
    obtain ⟨j, hj, hlt⟩ := Set.mem_iUnion₂.mp hmem
    exact not_lt_of_ge (hmax j hj) hlt

private structure Stage (Z : Type*) (k : ℕ) where
  G : Fin k → Set Z
  W : Set Z
  A : Set Z

private structure GoodStage {Z : Type*} [TopologicalSpace Z] {k : ℕ}
    (F : ℕ → Set Z) (U : Fin k → Set Z) (n : ℕ) (r : ℕ) (st : Stage Z k) : Prop where
  G_open : ∀ i, IsOpen (st.G i)
  G_cover : (⋃ i, st.G i) = Set.univ
  G_sub : ∀ i, st.G i ⊆ U i
  W_open : IsOpen st.W
  A_open : IsOpen st.A
  A_cl_sub : closure st.A ⊆ st.W
  F_sub_A : ∀ q < r, F q ⊆ st.A
  W_ord : ∀ x ∈ st.W, (Finset.univ.filter fun i => x ∈ st.G i).card ≤ n + 1

private structure StepRel {Z : Type*} {k : ℕ} (st st' : Stage Z k) : Prop where
  A_mono : st.A ⊆ st'.A
  G_anti : ∀ i, st'.G i ⊆ st.G i
  G_stable : ∀ i, ∀ x ∈ st.A, x ∈ st'.G i ↔ x ∈ st.G i

private lemma stage_step {Z : Type*} [MetricSpace Z] {k n : ℕ}
    (F : ℕ → Set Z) (hFc : ∀ r, IsClosed (F r)) (hFdim : ∀ r, CoveringDimensionLE (F r) n)
    (U : Fin k → Set Z) (r : ℕ) (st : Stage Z k) (hg : GoodStage F U n r st) :
    ∃ st' : Stage Z k, GoodStage F U n (r + 1) st' ∧ StepRel st st' := by
  classical
  let E : Set Z := F r \ st.W
  have hEc : IsClosed E := (hFc r).sdiff hg.W_open
  have hEdim : CoveringDimensionLE E n :=
    coveringDimensionLE_closed_subset Set.sdiff_subset hEc (hFdim r)
  have hEcov : (⋃ i : Fin k, (Subtype.val : E → Z) ⁻¹' st.G i) = Set.univ := by
    rw [← Set.preimage_iUnion, hg.G_cover, Set.preimage_univ]
  obtain ⟨V', hV'o, hV'c, hV'sub, hV'ord⟩ :=
    coveringDimensionLE_same_index hEdim (fun i => (Subtype.val : E → Z) ⁻¹' st.G i)
      (fun i => (hg.G_open i).preimage continuous_subtype_val) hEcov
  obtain ⟨C', hC'c, hC'sub, hC'cov⟩ := finite_closed_shrinking V' hV'o hV'c
  let C : Fin k → Set Z := fun i => Subtype.val '' C' i
  have hCc : ∀ i, IsClosed (C i) := fun i => hEc.isClosedMap_subtype_val _ (hC'c i)
  have hCsubE : ∀ i, C i ⊆ E := by
    intro i x hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.property
  have hCsubG : ∀ i, C i ⊆ st.G i := by
    intro i x hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hV'sub i (hC'sub i hy)
  have hCsubH : ∀ i, C i ⊆ st.G i \ closure st.A := by
    intro i x hx
    refine ⟨hCsubG i hx, fun hcl => ?_⟩
    exact (hCsubE i hx).2 (hg.A_cl_sub hcl)
  have hEsubC : E ⊆ ⋃ i, C i := by
    intro x hx
    have hm : (⟨x, hx⟩ : E) ∈ ⋃ i, C' i := by rw [hC'cov]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm
    exact Set.mem_iUnion.mpr ⟨i, ⟨⟨x, hx⟩, hi, rfl⟩⟩
  have hCord : ∀ x : Z, (Finset.univ.filter fun i => x ∈ C i).card ≤ n + 1 := by
    intro x
    by_cases hx : x ∈ E
    · have hsub : (Finset.univ.filter fun i => x ∈ C i) ⊆
          (Finset.univ.filter fun i => (⟨x, hx⟩ : E) ∈ V' i) := by
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        obtain ⟨y, hy, hyx⟩ := hi.2
        have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
        subst hy_eq
        exact ⟨Finset.mem_univ _, hC'sub i hy⟩
      exact (Finset.card_le_card hsub).trans (hV'ord ⟨x, hx⟩)
    · have hempty : (Finset.univ.filter fun i => x ∈ C i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ hmem
        exact hx (hCsubE i hmem)
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  obtain ⟨O, hOo, hCO, hOH, hOord⟩ := metric_swelling C (fun i => st.G i \ closure st.A)
    hCc (fun i => (hg.G_open i).inter isClosed_closure.isOpen_compl) hCsubH hCord
  have hOcov : IsOpen (⋃ i, O i) := isOpen_iUnion hOo
  have hEsubO : E ⊆ ⋃ i, O i := hEsubC.trans (Set.iUnion_mono hCO)
  obtain ⟨M, hMo, hEM, hMcl⟩ := exists_isOpen_closure_subset hEc hOcov hEsubO
  let G' : Fin k → Set Z := fun i => (st.G i \ closure M) ∪ O i
  let W' : Set Z := st.W ∪ M
  have hW'o : IsOpen W' := hg.W_open.union hMo
  have hAFr_c : IsClosed (closure st.A ∪ F r) := isClosed_closure.union (hFc r)
  have hAFr_sub : closure st.A ∪ F r ⊆ W' := by
    rintro x (hx | hx)
    · exact Or.inl (hg.A_cl_sub hx)
    · by_cases hxw : x ∈ st.W
      · exact Or.inl hxw
      · exact Or.inr (hEM ⟨hx, hxw⟩)
  obtain ⟨A', hA'o, hAFr_A', hA'cl⟩ := exists_isOpen_closure_subset hAFr_c hW'o hAFr_sub
  refine ⟨⟨G', W', A'⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, hW'o, hA'o, hA'cl, ?_, ?_⟩
    · intro i
      exact ((hg.G_open i).inter isClosed_closure.isOpen_compl).union (hOo i)
    · apply Set.eq_univ_of_forall
      intro x
      by_cases hxm : x ∈ closure M
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hMcl hxm)
        exact Set.mem_iUnion.mpr ⟨i, Or.inr hi⟩
      · have hx : x ∈ ⋃ i, st.G i := by rw [hg.G_cover]; trivial
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨i, Or.inl ⟨hi, hxm⟩⟩
    · intro i x hx
      rcases hx with ⟨hG, _⟩ | hO
      · exact hg.G_sub i hG
      · exact hg.G_sub i (hOH i hO).1
    · intro q hq
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | rfl
      · exact (hg.F_sub_A q hlt).trans (subset_closure.trans (Set.subset_union_left.trans hAFr_A'))
      · exact Set.subset_union_right.trans hAFr_A'
    · intro x hx
      by_cases hxm : x ∈ closure M
      · have hsub : (Finset.univ.filter fun i => x ∈ G' i) ⊆
            (Finset.univ.filter fun i => x ∈ O i) := by
          intro i hi
          rw [Finset.mem_filter] at hi ⊢
          rcases hi.2 with ⟨_, hnm⟩ | hO
          · exact False.elim (hnm hxm)
          · exact ⟨Finset.mem_univ _, hO⟩
        simpa using (Finset.card_le_card hsub).trans (hOord x)
      · have hxw : x ∈ st.W := by
          rcases hx with hxw | hxm'
          · exact hxw
          · exact False.elim (hxm (subset_closure hxm'))
        have hsub : (Finset.univ.filter fun i => x ∈ G' i) ⊆
            (Finset.univ.filter fun i => x ∈ st.G i) := by
          intro i hi
          rw [Finset.mem_filter] at hi ⊢
          rcases hi.2 with ⟨hG, _⟩ | hO
          · exact ⟨Finset.mem_univ _, hG⟩
          · exact ⟨Finset.mem_univ _, (hOH i hO).1⟩
        simpa using (Finset.card_le_card hsub).trans (hg.W_ord x hxw)
  · refine ⟨subset_closure.trans (Set.subset_union_left.trans hAFr_A'), ?_, ?_⟩
    · intro i x hx
      rcases hx with ⟨hG, _⟩ | hO
      · exact hG
      · exact (hOH i hO).1
    · intro i x hxA
      have hxm : x ∉ closure M := by
        intro hcl
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hMcl hcl)
        exact (hOH j hj).2 (subset_closure hxA)
      constructor
      · rintro (⟨hG, _⟩ | hO)
        · exact hG
        · exact (hOH i hO).1
      · intro hG
        exact Or.inl ⟨hG, hxm⟩

private lemma countable_sum_nat {Z : Type*} [MetricSpace Z] {n : ℕ}
    (F : ℕ → Set Z) (hFc : ∀ r, IsClosed (F r)) (hFcov : (⋃ r, F r) = Set.univ)
    (hFdim : ∀ r, CoveringDimensionLE (F r) n) : CoveringDimensionLE Z n := by
  classical
  intro k U hUo hUcov
  let P (r : ℕ) := {st : Stage Z k // GoodStage F U n r st}
  have h0 : GoodStage F U n 0 ⟨U, ∅, ∅⟩ :=
    ⟨hUo, hUcov, fun _ => Set.Subset.rfl, isOpen_empty, isOpen_empty, by simp,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => False.elim h⟩
  let next (r : ℕ) (p : P r) : {q : P (r + 1) // StepRel p.val q.val} :=
    let h := stage_step F hFc hFdim U r p.val p.property
    ⟨⟨Classical.choose h, (Classical.choose_spec h).1⟩, (Classical.choose_spec h).2⟩
  let seq : ∀ r : ℕ, P r := Nat.rec ⟨⟨U, ∅, ∅⟩, h0⟩ (fun r p => (next r p).val)
  have hstep : ∀ r, StepRel (seq r).val (seq (r + 1)).val := fun r => (next r (seq r)).property
  have hA_mono : ∀ {r s}, r ≤ s → (seq r).val.A ⊆ (seq s).val.A := by
    intro r s hrs
    induction hrs with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ih.trans (hstep _).A_mono
  have hG_stable : ∀ {r s}, r ≤ s → ∀ i, ∀ x ∈ (seq r).val.A,
      x ∈ (seq s).val.G i ↔ x ∈ (seq r).val.G i := by
    intro r s hrs i x hx
    induction hrs with
    | refl => rfl
    | @step m hm ih =>
      have hxm : x ∈ (seq m).val.A := hA_mono hm hx
      exact ((hstep m).G_stable i x hxm).trans ih
  let V : Fin k → Set Z := fun i => ⋃ r : ℕ, (seq r).val.G i ∩ (seq r).val.A
  refine ⟨k, V, ?_, ?_, ?_, ?_⟩
  · intro i
    exact isOpen_iUnion fun r => ((seq r).property.G_open i).inter (seq r).property.A_open
  · apply Set.eq_univ_of_forall
    intro x
    have hxF : x ∈ ⋃ r, F r := by rw [hFcov]; trivial
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hxF
    have hxA : x ∈ (seq (r + 1)).val.A := (seq (r + 1)).property.F_sub_A r (Nat.lt_succ_self r) hr
    have hxG : x ∈ ⋃ i, (seq (r + 1)).val.G i := by rw [(seq (r + 1)).property.G_cover]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxG
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨r + 1, hi, hxA⟩⟩
  · intro i
    refine ⟨i, ?_⟩
    intro x hx
    obtain ⟨r, hG, _⟩ := Set.mem_iUnion.mp hx
    exact (seq r).property.G_sub i hG
  · intro x
    have hex : ∃ r : ℕ, x ∈ (seq r).val.A := by
      have hxF : x ∈ ⋃ r, F r := by rw [hFcov]; trivial
      obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hxF
      exact ⟨r + 1, (seq (r + 1)).property.F_sub_A r (Nat.lt_succ_self r) hr⟩
    let r₀ := Nat.find hex
    have hr₀ : x ∈ (seq r₀).val.A := Nat.find_spec hex
    have hmin : ∀ r < r₀, x ∉ (seq r).val.A := fun r hr => Nat.find_min hex hr
    have heqv : ∀ i, x ∈ V i ↔ x ∈ (seq r₀).val.G i := by
      intro i
      constructor
      · intro hxV
        obtain ⟨r, hG, hA⟩ := Set.mem_iUnion.mp hxV
        have hle : r₀ ≤ r := by
          by_contra hlt
          exact hmin r (Nat.lt_of_not_ge hlt) hA
        exact (hG_stable hle i x hr₀).mp hG
      · intro hG
        exact Set.mem_iUnion.mpr ⟨r₀, hG, hr₀⟩
    have hcard : Nat.card {i : Fin k // x ∈ V i} =
        (Finset.univ.filter fun i => x ∈ (seq r₀).val.G i).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext i
      simp [heqv i]
    rw [hcard]
    exact (seq r₀).property.W_ord x ((seq r₀).property.A_cl_sub (subset_closure hr₀))

end OMA_mo_240215_R2_H1

theorem OMA.solution : OMA.R_mo_240215_R2.H1 := by
  intro Z _ _ _ ι _ F n hFc hFcov hFdim
  letI : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · intro k U hUo hUcov
    refine ⟨k, U, hUo, hUcov, fun j => ⟨j, Set.Subset.rfl⟩, ?_⟩
    intro x
    have hx : x ∈ ⋃ i, F i := by rw [hFcov]; trivial
    obtain ⟨i, _⟩ := Set.mem_iUnion.mp hx
    exact False.elim (IsEmpty.false i)
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    refine OMA_mo_240215_R2_H1.countable_sum_nat (fun r => F (e r)) (fun r => hFc (e r)) ?_
      (fun r => hFdim (e r))
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃ i, F i := by rw [hFcov]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨r, rfl⟩ := he i
    exact Set.mem_iUnion.mpr ⟨r, hi⟩
