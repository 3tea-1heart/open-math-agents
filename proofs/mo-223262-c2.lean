import OMAStatements.S_mo_223262_c2

namespace OMA.P_mo_223262_c2

open OMA.S_mo_223262_c2 Cardinal Topology Set

lemma transport (κ : Cardinal.{0}) {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (g : Y ≃ₜ Z) (h : CharacterAtLeast κ Y) : CharacterAtLeast κ Z := by
  intro z B hB
  have h1 : (𝓝 (g.symm z)).HasBasis (fun U => U ∈ (fun s => g ⁻¹' s) '' B) id := by
    have h2 := hB.comap g
    rw [g.comap_nhds_eq z] at h2
    refine ⟨fun t => ?_⟩
    rw [h2.mem_iff]
    simp
  exact (h _ _ h1).trans mk_image_le

lemma large (κ : Cardinal.{0}) (hκ : ℵ₀ < κ) (I : Type) (X : I → Type)
    [∀ i, TopologicalSpace (X i)] [∀ i, T1Space (X i)] [∀ i, Nontrivial (X i)]
    (hI : #I = κ) : CharacterAtLeast κ (∀ i, X i) := by
  classical
  intro y B hB
  by_contra hlt
  rw [not_le] at hlt
  have key : ∀ U : B, ∃ F : Set I, F.Finite ∧ ∀ z : ∀ i, X i, (∀ i ∈ F, z i = y i) → z ∈ U.1 := by
    intro U
    have hU : U.1 ∈ 𝓝 y := hB.mem_of_mem U.2
    rw [nhds_pi, Filter.mem_pi] at hU
    obtain ⟨F, hF, t, ht, hsub⟩ := hU
    refine ⟨F, hF, fun z hz => hsub fun i hi => ?_⟩
    rw [hz i hi]
    exact mem_of_mem_nhds (ht i)
  choose F hF hsub using key
  have hcard : #(⋃ U : B, F U) < κ := by
    refine (mk_iUnion_le _).trans_lt ?_
    refine mul_lt_of_lt hκ.le hlt ?_
    refine lt_of_le_of_lt (ciSup_le' fun U => ?_) hκ
    exact (hF U).lt_aleph0.le
  have hne : ∃ i, i ∉ ⋃ U : B, F U := by
    by_contra hall
    push Not at hall
    rw [eq_univ_of_forall hall, mk_univ, hI] at hcard
    exact lt_irrefl _ hcard
  obtain ⟨i, hi⟩ := hne
  obtain ⟨p, hp⟩ := exists_ne (y i)
  have hN : {z : ∀ i, X i | z i ≠ p} ∈ 𝓝 y :=
    (isOpen_ne.preimage (continuous_apply i)).mem_nhds hp.symm
  obtain ⟨U, hU, hUN⟩ := hB.mem_iff.1 hN
  have h1 : Function.update y i p ∈ U := by
    refine hsub ⟨U, hU⟩ _ fun j hj => ?_
    have : j ≠ i := by
      rintro rfl
      exact hi (mem_iUnion.2 ⟨_, hj⟩)
    simp [this]
  exact hUN h1 (by simp)

lemma small (μ κ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ) (hκ : μ < κ) (I : Type) (X : I → Type)
    [∀ i, TopologicalSpace (X i)] [∀ i, FirstCountableTopology (X i)] [∀ i, Nontrivial (X i)]
    (hI : #I = μ) : ¬ CharacterAtLeast κ (∀ i, X i) := by
  classical
  intro h
  let y : ∀ i, X i := fun i => Classical.arbitrary (X i)
  have hb : ∀ i, ∃ s : ℕ → Set (X i), (𝓝 (y i)).HasAntitoneBasis s :=
    fun i => (𝓝 (y i)).exists_antitone_basis
  choose s hs using hb
  let f : Finset I × ℕ → Set (∀ i, X i) := fun q => (q.1 : Set I).pi fun i => s i q.2
  have hB : (𝓝 y).HasBasis (fun U => U ∈ range f) id := by
    refine ⟨fun t => ⟨fun ht => ?_, ?_⟩⟩
    · rw [nhds_pi, Filter.mem_pi] at ht
      obtain ⟨F, hF, u, hu, hsub⟩ := ht
      choose n hn using fun i => (hs i).mem_iff.1 (hu i)
      refine ⟨_, ⟨(hF.toFinset, hF.toFinset.sup n), rfl⟩, fun z hz => hsub fun i hi => ?_⟩
      have hi' : i ∈ hF.toFinset := by simpa using hi
      exact hn i ((hs i).antitone (Finset.le_sup hi') (hz i (by simpa using hi)))
    · rintro ⟨_, ⟨q, rfl⟩, hsub⟩
      exact Filter.mem_of_superset
        (set_pi_mem_nhds q.1.finite_toSet fun i _ => (hs i).mem q.2) hsub
  have h1 := h y _ hB
  have : Infinite I := by rw [infinite_iff, hI]; exact hμ
  have h2 : #(range f) ≤ μ := by
    refine mk_range_le.trans ?_
    rw [mk_prod, lift_id, lift_id, mk_finset_of_infinite, hI, mk_nat]
    exact (mul_aleph0_eq hμ).le
  exact absurd (h1.trans h2) (not_le.2 hκ)

lemma homeo (α β : Ordinal.{0}) (h : α < β) :
    ∃ (I J : Type) (X : I → Type) (Y : J → Type)
      (_ : ∀ i, TopologicalSpace (X i)) (_ : ∀ j, TopologicalSpace (Y j)),
      #I = ℵ_ β ∧ #J = ℵ_ α ∧
      (∀ i, CompactSpace (X i) ∧ T2Space (X i) ∧ Nontrivial (X i)) ∧
      (∀ j, CompactSpace (Y j) ∧ T2Space (Y j) ∧ Nontrivial (Y j)) ∧
      Nonempty ((∀ i, X i) ≃ₜ (∀ j, Y j)) := by
  let I : Type := (ℵ_ β).out
  let J : Type := (ℵ_ α).out
  have hI : #I = ℵ_ β := mk_out _
  have hJ : #J = ℵ_ α := mk_out _
  have hne : Nonempty I := by
    rw [← mk_ne_zero_iff, hI]
    exact (aleph_pos β).ne'
  have he : Nonempty (I ≃ J × I) := by
    rw [← Cardinal.eq, mk_prod, lift_id, lift_id, hI, hJ, aleph_mul_aleph, max_eq_right h.le]
  obtain ⟨e⟩ := he
  refine ⟨I, J, fun _ => Bool, fun _ => I → Bool, fun _ => inferInstance, fun _ => inferInstance,
    hI, hJ, fun _ => ⟨inferInstance, inferInstance, inferInstance⟩,
    fun _ => ⟨inferInstance, inferInstance, inferInstance⟩, ⟨?_⟩⟩
  exact (Homeomorph.piCongrLeft (Y := fun _ : J × I => Bool) e).trans Homeomorph.piCurry

end OMA.P_mo_223262_c2

open OMA.P_mo_223262_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_223262_c2.main := by
  intro α β hα hαβ
  refine ⟨?_, ?_, homeo α β hαβ⟩
  · rintro Y Z _ _ ⟨g⟩
    exact ⟨transport _ g, transport _ g.symm⟩
  · intro I X _ _ _ _
    exact ⟨large _ (Cardinal.aleph0_lt_aleph.2 (hα.trans hαβ)) I X,
      small _ _ (Cardinal.aleph0_le_aleph α) (Cardinal.aleph_lt_aleph.2 hαβ) I X⟩
