import OMAReductions.R_mo_233002_R1_H2_R1_H2_R1

-- Credit: @ordinarybob

theorem OMA.solution : OMA.R_mo_233002_R1_H2_R1_H2_R1.H1 := by
  intro A B _ _ f hfin
  letI : TopologicalSpace B := ⊥
  haveI : DiscreteTopology B := ⟨rfl⟩
  let shift : A → (A → B) → (A → B) := fun g u s => (u g)⁻¹ * u (g * s)
  have hshift_comp : ∀ (g₁ g₂ : A) (u : A → B),
      shift g₂ (shift g₁ u) = shift (g₁ * g₂) u := by
    intro g₁ g₂ u
    funext s
    simp only [shift, mul_assoc]
    group
  have hshift_cont : ∀ g : A, Continuous (shift g) := by
    intro g
    refine continuous_pi fun s => ?_
    have hmul : Continuous (fun p : B × B => p.1⁻¹ * p.2) := continuous_of_discreteTopology
    change Continuous ((fun p : B × B => p.1⁻¹ * p.2) ∘ fun u : A → B => (u g, u (g * s)))
    exact hmul.comp ((continuous_apply g).prodMk (continuous_apply (g * s)))
  let F : A → Set B := fun s => Set.range fun x : A => (f x)⁻¹ * f (x * s)
  let Box : Set (A → B) := Set.pi Set.univ F
  have hBox_compact : IsCompact Box :=
    isCompact_univ_pi fun s => (hfin s).isCompact
  have hBox_closed : IsClosed Box :=
    isClosed_set_pi fun s _ => isClosed_discrete (F s)
  let orbit : Set (A → B) := Set.range fun g : A => shift g f
  have horbit_sub : orbit ⊆ Box := by
    rintro _ ⟨g, rfl⟩ s _
    exact ⟨g, rfl⟩
  let X : Set (A → B) := closure orbit
  have hX_closed : IsClosed X := isClosed_closure
  have hX_sub : X ⊆ Box := closure_minimal horbit_sub hBox_closed
  have hX_compact : IsCompact X := hBox_compact.of_isClosed_subset hX_closed hX_sub
  have hX_ne : X.Nonempty := ⟨shift 1 f, subset_closure ⟨1, rfl⟩⟩
  have hX_inv : ∀ g : A, ∀ u ∈ X, shift g u ∈ X := by
    intro g u hu
    have hmem : shift g u ∈ shift g '' closure orbit := ⟨u, hu, rfl⟩
    have hcl : shift g '' closure orbit ⊆ closure (shift g '' orbit) :=
      image_closure_subset_closure_image (hshift_cont g)
    have himg : shift g '' orbit ⊆ orbit := by
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a * g, (hshift_comp a g f).symm⟩
    exact closure_mono himg (hcl hmem)
  have happrox : ∀ u ∈ X, ∀ P : Set A, P.Finite →
      ∃ g : A, ∀ x ∈ P, u x = (f g)⁻¹ * f (g * x) := by
    intro u hu P hP
    let U : Set (A → B) := ⋂ x ∈ P, (fun v : A → B => v x) ⁻¹' {u x}
    have hU_open : IsOpen U :=
      hP.isOpen_biInter fun x _ => (isOpen_discrete {u x}).preimage (continuous_apply x)
    have huU : u ∈ U := by
      simp [U]
    obtain ⟨v, hvU, g, rfl⟩ := mem_closure_iff.mp hu U hU_open huU
    refine ⟨g, fun x hx => ?_⟩
    simp only [U, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] at hvU
    exact (hvU x hx).symm
  let ℱ : Set (Set (A → B)) :=
    {Y | Y ⊆ X ∧ Y.Nonempty ∧ IsClosed Y ∧ ∀ g : A, ∀ u ∈ Y, shift g u ∈ Y}
  have hX_mem : X ∈ ℱ := ⟨Set.Subset.rfl, hX_ne, hX_closed, hX_inv⟩
  have hchain : ∀ c ⊆ ℱ, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ lb ∈ ℱ, ∀ Y ∈ c, lb ⊆ Y := by
    intro c hc hch hne
    refine ⟨⋂₀ c, ⟨?_, ?_, ?_, ?_⟩, fun Y hY => Set.sInter_subset_of_mem hY⟩
    · obtain ⟨Y₀, hY₀⟩ := hne
      exact (Set.sInter_subset_of_mem hY₀).trans (hc hY₀).1
    · have : Nonempty c := hne.to_subtype
      have hdir : DirectedOn (· ⊇ ·) c := by
        intro Y₁ hY₁ Y₂ hY₂
        rcases hch.total hY₁ hY₂ with h12 | h21
        · exact ⟨Y₁, hY₁, Set.Subset.rfl, h12⟩
        · exact ⟨Y₂, hY₂, h21, Set.Subset.rfl⟩
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hdir
        (fun Y hY => (hc hY).2.1)
        (fun Y hY => hX_compact.of_isClosed_subset (hc hY).2.2.1 (hc hY).1)
        (fun Y hY => (hc hY).2.2.1)
    · exact isClosed_sInter fun Y hY => (hc hY).2.2.1
    · intro g u hu Y hY
      exact (hc hY).2.2.2 g u (hu Y hY)
  obtain ⟨M, _, hM_min⟩ := zorn_superset_nonempty ℱ hchain X hX_mem
  have hM_mem : M ∈ ℱ := hM_min.prop
  rcases hM_mem with ⟨hM_sub, hM_ne, hM_closed, hM_inv⟩
  have hM_compact : IsCompact M := hX_compact.of_isClosed_subset hM_closed hM_sub
  obtain ⟨h, hhM⟩ := hM_ne
  have hhX : h ∈ X := hM_sub hhM
  have hh1 : h 1 = 1 := by
    obtain ⟨g, hg⟩ := happrox h hhX {1} (Set.finite_singleton 1)
    have h1 := hg 1 rfl
    rw [mul_one, inv_mul_cancel] at h1
    exact h1
  have hshift1 : shift 1 h = h := by
    funext s
    simp only [shift, hh1, inv_one, one_mul]
  refine ⟨h, happrox h hhX, ?_⟩
  intro P hP
  let U : Set (A → B) := ⋂ x ∈ P, (fun v : A → B => v x) ⁻¹' {h x}
  have hU_open : IsOpen U :=
    hP.isOpen_biInter fun x _ => (isOpen_discrete {h x}).preimage (continuous_apply x)
  have hhU : h ∈ U := by
    simp [U]
  have hcover : M ⊆ ⋃ k : A, (shift k) ⁻¹' U := by
    let W : Set (A → B) := M \ ⋃ k : A, (shift k) ⁻¹' U
    have hW_sub : W ⊆ M := Set.sdiff_subset
    have hW_closed : IsClosed W :=
      hM_closed.sdiff (isOpen_iUnion fun k => hU_open.preimage (hshift_cont k))
    have hW_inv : ∀ g : A, ∀ u ∈ W, shift g u ∈ W := by
      intro g u hu
      refine ⟨hM_inv g u hu.1, ?_⟩
      intro hmem
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
      apply hu.2
      refine Set.mem_iUnion.mpr ⟨g * k, ?_⟩
      simpa only [Set.mem_preimage, hshift_comp] using hk
    by_contra hnot
    obtain ⟨w, hwM, hwn⟩ := Set.not_subset.mp hnot
    have hW_mem : W ∈ ℱ := ⟨hW_sub.trans hM_sub, ⟨w, hwM, hwn⟩, hW_closed, hW_inv⟩
    have hMW : M ⊆ W := hM_min.2 hW_mem hW_sub
    have hhW : h ∈ W := hMW hhM
    apply hhW.2
    refine Set.mem_iUnion.mpr ⟨1, ?_⟩
    simpa only [Set.mem_preimage, hshift1] using hhU
  obtain ⟨K, hK⟩ := hM_compact.elim_finite_subcover
    (fun k : A => (shift k) ⁻¹' U)
    (fun k => hU_open.preimage (hshift_cont k))
    hcover
  refine ⟨(K : Set A), K.finite_toSet, ?_⟩
  intro g
  have hghM : shift g h ∈ M := hM_inv g h hhM
  have hmem := hK hghM
  simp only [Set.mem_iUnion, Set.mem_preimage] at hmem
  obtain ⟨k, hkK, hkU⟩ := hmem
  refine ⟨k, hkK, fun x hx => ?_⟩
  rw [hshift_comp g k h] at hkU
  simp only [U, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] at hkU
  exact (hkU x hx).symm
