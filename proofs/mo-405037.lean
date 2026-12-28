import OMAStatements.S_mo_405037

section
open CategoryTheory Limits Triangulated Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    (t : TStructure C)

/-- g induces an isomorphism on cohomology in degree i. -/
abbrev HI (i : ℤ) {X Y : C} (g : X ⟶ Y) : Prop := IsIso ((t.truncGELE i i).map g)

lemma HI.comp {i : ℤ} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : HI t i f) (hg : HI t i g) :
    HI t i (f ≫ g) := by
  unfold HI at *
  rw [Functor.map_comp]
  infer_instance

/-- A map with a one-sided inverse is an isomorphism on cohomology iff that inverse is. -/
lemma HI.inv {i : ℤ} {X Y : C} {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X) :
    HI t i f ↔ HI t i g := by
  have := (t.truncGELE i i).congr_map h
  rw [Functor.map_comp] at this
  exact ⟨fun _ => IsIso.of_isIso_fac_left this, fun _ => IsIso.of_isIso_fac_right this⟩

lemma HI.tri₁ {i : ℤ} (T : Triangle C) (hT : T ∈ distTriang C) (h : t.IsGE T.obj₃ (i + 1)) :
    HI t i T.mor₁ :=
  have := t.isIso₁_truncLE_map_of_isGE T hT i _ rfl h
  (t.truncGE i).map_isIso ((t.truncLE i).map T.mor₁)

lemma HI.tri₂ {i : ℤ} (T : Triangle C) (hT : T ∈ distTriang C) (h : t.IsLE T.obj₁ (i - 1)) :
    HI t i T.mor₂ :=
  have := t.isIso₂_truncGE_map_of_isLE T hT (i - 1) i (by lia) h
  (NatIso.isIso_map_iff (t.truncGELEIsoLEGE i i) T.mor₂).2
    ((t.truncLE i).map_isIso ((t.truncGE i).map T.mor₂))

lemma HI.shift₁ {i : ℤ} (j : ℤ) (T : Triangle C) (hT : T ∈ distTriang C)
    (h : t.IsGE T.obj₃ (i + 2 * j + 1)) : HI t i (T.mor₁⟦2 * j⟧') := by
  have h' : (2 * j).negOnePow • T.mor₁⟦2 * j⟧' = T.mor₁⟦2 * j⟧' := by
    rw [Int.negOnePow_two_mul, one_smul]
  have := HI.tri₁ t _ (T.shift_distinguished hT (2 * j))
    (t.isGE_shift T.obj₃ (i + 2 * j + 1) (2 * j) (i + 1))
  rwa [← h']

lemma HI.shift₂ {i : ℤ} (j : ℤ) (T : Triangle C) (hT : T ∈ distTriang C)
    (h : t.IsLE T.obj₁ (i + 2 * j - 1)) : HI t i (T.mor₂⟦2 * j⟧') := by
  have h' : (2 * j).negOnePow • T.mor₂⟦2 * j⟧' = T.mor₂⟦2 * j⟧' := by
    rw [Int.negOnePow_two_mul, one_smul]
  have := HI.tri₂ t _ (T.shift_distinguished hT (2 * j))
    (t.isLE_shift T.obj₁ (i + 2 * j - 1) (2 * j) (i - 1))
  rwa [← h']

/-- The canonical zigzag for objects concentrated in degree m. -/
lemma pure_iso (m : ℤ) (X : C) [t.IsLE X m] [t.IsGE X m] :
    Nonempty (X ≅ (t.truncGELE m m).obj X) :=
  ⟨(asIso ((t.truncLEι m).app X)).symm ≪≫ asIso ((t.truncGEπ m).app ((t.truncLE m).obj X))⟩

lemma isIso_of_HI (m : ℤ) {X Y : C} [t.IsLE X m] [t.IsGE X m] [t.IsLE Y m] [t.IsGE Y m]
    (f : X ⟶ Y) (h : HI t m f) : IsIso f := by
  have : IsIso ((t.truncGE m).map ((t.truncLE m).map f)) := h
  have : IsIso ((t.truncLE m).map f) :=
    IsIso.of_isIso_fac_right ((t.truncGEπ m).naturality ((t.truncLE m).map f))
  exact IsIso.of_isIso_fac_left ((t.truncLEι m).naturality f).symm

/-- K is the direct sum of the objects X i for i in S. -/
def Dec (S : Finset ℤ) (X : ℤ → C) (K : C) : Prop :=
  ∃ (a : ∀ i, X i ⟶ K) (b : ∀ i, K ⟶ X i), (∀ i ∈ S, a i ≫ b i = 𝟙 _) ∧
    (∀ i j, i ≠ j → a i ≫ b j = 0) ∧ ∀ (Z : C) (f g : Z ⟶ K), (∀ i ∈ S, f ≫ b i = g ≫ b i) → f = g

lemma Dec.single {m : ℤ} {X : ℤ → C} {K : C} (h : Nonempty (K ≅ X m)) : Dec {m} X K := by
  obtain ⟨e⟩ := h
  exact ⟨fun i => if h : i = m then eqToHom (by rw [h]) ≫ e.inv else 0,
    fun i => if h : i = m then e.hom ≫ eqToHom (by rw [h]) else 0, by simp,
    fun i j hij => by dsimp only; split_ifs <;> simp_all, fun Z f g h => by simpa using h m (by simp)⟩

lemma Dec.iso {S : Finset ℤ} {X X' : ℤ → C} {K : C} (h : Dec S X K)
    (e : ∀ i ∈ S, Nonempty (X i ≅ X' i)) : Dec S X' K := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  have e : ∀ i, i ∈ S → (X i ≅ X' i) := fun i hi => (e i hi).some
  exact ⟨fun i => if h : i ∈ S then (e i h).inv ≫ a i else 0,
    fun i => if h : i ∈ S then b i ≫ (e i h).hom else 0,
    fun i hi => by simp [hi, reassoc_of% h1 i hi],
    fun i j hij => by dsimp only; split_ifs <;> simp [reassoc_of% h2 i j hij],
    fun Z f g h => h3 Z f g fun i hi => by simpa [hi] using h i hi⟩

lemma Dec.add {S S' : Finset ℤ} {X : ℤ → C} {K P Q : C} (e : K ≅ P ⊞ Q) (hd : Disjoint S S')
    (hP : Dec S X P) (hQ : Dec S' X Q) : Dec (S ∪ S') X K := by
  obtain ⟨a, b, h1, h2, h3⟩ := hP
  obtain ⟨a', b', h1', h2', h3'⟩ := hQ
  refine ⟨fun i => if i ∈ S then a i ≫ biprod.inl ≫ e.inv else a' i ≫ biprod.inr ≫ e.inv,
    fun i => if i ∈ S then e.hom ≫ biprod.fst ≫ b i else e.hom ≫ biprod.snd ≫ b' i,
    fun i hi => ?_, fun i j hij => ?_, fun Z f g h => ?_⟩
  · by_cases h : i ∈ S <;> simp [h]
    · exact h1 i h
    · exact h1' i (by simpa [h] using hi)
  · by_cases h : i ∈ S <;> by_cases h' : j ∈ S <;> simp [h, h', h2 i j hij, h2' i j hij]
  · rw [← cancel_mono e.hom]
    ext
    · exact h3 _ _ _ fun i hi => by simpa [hi] using h i (by simp [hi])
    · exact h3' _ _ _ fun i hi => by
        simpa [Finset.disjoint_right.1 hd hi] using h i (by simp [hi])

lemma Dec.toIso {S : Finset ℤ} {X : ℤ → C} {K : C} (h : Dec S X K) :
    Nonempty (K ≅ ⨁ fun i : S => X i) := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  have H : biproduct.desc (fun i : S => a i) ≫ biproduct.lift (fun i : S => b i) = 𝟙 _ := by
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
    by_cases hij : i = j
    · subst hij
      rw [h1 i i.2, biproduct.ι_π_self]
    · rw [h2 i j (fun h => hij (Subtype.ext h)), biproduct.ι_π_ne _ hij]
  exact ⟨⟨_, _, h3 _ _ _ fun i hi => by
    simpa using biproduct.lift (fun i : S => b i) ≫= H =≫ biproduct.π (fun i : S => X i) ⟨i, hi⟩,
    H⟩⟩

lemma deligne (n : ℕ) : ∀ K : C, t.IsGE K (-n) → t.IsLE K n →
    (∀ i : ℕ, i ≤ n → ∃ ℓ : K ⟶ K⟦(2 * i : ℤ)⟧, HI t (-i) ℓ) →
    Dec (Finset.Icc (-n : ℤ) n) (fun i => (t.truncGELE i i).obj K) K := by
  induction n with
  | zero =>
    intro K h1 h2 _
    simp at h1 h2 ⊢
    exact Dec.single (pure_iso t 0 K)
  | succ n ih =>
    intro K hge hle hL
    obtain ⟨ℓ, hℓ⟩ := hL (n + 1) le_rfl
    let m : ℤ := ((n + 1 : ℕ) : ℤ)
    have hm : m = n + 1 := by simp [m]
    -- the first truncation triangle B → K → K₁
    let T₁ := (t.triangleLEGE (-m) (-n) (by lia)).obj K
    have hT₁ : T₁ ∈ distTriang C := t.triangleLEGE_distinguished _ _ _ K
    let B := (t.truncLE (-m)).obj K
    let K₁ := (t.truncGE (-n)).obj K
    let ι : B ⟶ K := (t.truncLEι (-m)).app K
    let g : K ⟶ K₁ := (t.truncGEπ (-n)).app K
    -- the second truncation triangle K₂ → K₁ → D
    let T₂ := (t.triangleLEGE n m hm.symm).obj K₁
    have hT₂ : T₂ ∈ distTriang C := t.triangleLEGE_distinguished _ _ _ K₁
    let K₂ := (t.truncLE n).obj K₁
    let D := (t.truncGE m).obj K₁
    let ι' : K₂ ⟶ K₁ := (t.truncLEι n).app K₁
    let g' : K₁ ⟶ D := (t.truncGEπ m).app K₁
    -- the Lefschetz map between the extreme pieces
    let θ := ι ≫ (ℓ ≫ g⟦2 * m⟧') ≫ g'⟦2 * m⟧'
    have : t.IsGE (D⟦2 * m⟧) (-m) := t.isGE_shift D m _ (-m)
    have : t.IsLE (D⟦2 * m⟧) (-m) := t.isLE_shift D m _ (-m)
    have hθ : IsIso θ := isIso_of_HI t (-m) θ (HI.comp t (HI.tri₁ t T₁ hT₁ (t.isGE_of_ge K₁ _ (-n)))
      (HI.comp t (HI.comp t hℓ (HI.shift₂ t _ T₁ hT₁ (t.isLE_of_le B (-m) _)))
        (HI.shift₂ t _ T₂ hT₂ (t.isLE_of_le K₂ n _))))
    -- both triangles split
    have mι : Mono ι := mono_of_mono_fac (rfl : ι ≫ _ = θ)
    have eg' : Epi g' := (shiftFunctor C (2 * m)).epi_of_epi_map
      (epi_of_epi_fac (Category.assoc ι _ _ : _ = θ))
    have z₁ := Triangle.mor₃_eq_zero_of_mono₁ T₁ hT₁ mι
    have z₂ := Triangle.mor₃_eq_zero_of_epi₂ T₂ hT₂ eg'
    obtain ⟨e₁, -⟩ := exists_iso_binaryBiproduct_of_distTriang T₁ hT₁ z₁
    obtain ⟨e₂, -⟩ := exists_iso_binaryBiproduct_of_distTriang T₂ hT₂ z₂
    have : Epi g := Triangle.epi₂ T₁ hT₁ z₁
    have : Mono ι' := Triangle.mono₁ T₂ hT₂ z₂
    have := isSplitEpi_of_epi g
    have := isSplitMono_of_mono ι'
    -- cohomology of the pieces
    have Hg : ∀ i : ℤ, -n ≤ i → HI t i g := fun i hi =>
      HI.tri₂ t T₁ hT₁ (t.isLE_of_le B (-m) _)
    have Hι' : ∀ i : ℤ, i ≤ n → HI t i ι' := fun i hi =>
      HI.tri₁ t T₂ hT₂ (t.isGE_of_ge D _ m)
    have Hu : ∀ i : ℤ, -n ≤ i → i ≤ n → HI t i (ι' ≫ section_ g) := fun i h1 h2 =>
      HI.comp t (Hι' i h2) ((HI.inv t (IsSplitEpi.id g)).2 (Hg i h1))
    have dec₂ := ih K₂ inferInstance inferInstance fun i hi => by
      obtain ⟨k, hk⟩ := hL i (by lia)
      exact ⟨(ι' ≫ section_ g) ≫ k ≫ g⟦(2 * i : ℤ)⟧' ≫ retraction (ι'⟦(2 * i : ℤ)⟧'),
        HI.comp t (Hu _ (by lia) (by lia)) (HI.comp t hk (HI.comp t
          (HI.shift₂ t _ T₁ hT₁ (t.isLE_of_le B (-m) _))
          ((HI.inv t (IsSplitMono.id (ι'⟦(2 * i : ℤ)⟧'))).1 (HI.shift₁ t _ T₂ hT₂ (t.isGE_of_ge D _ m)))))⟩
    have dec₂' : Dec (Finset.Icc (-n : ℤ) n) (fun i => (t.truncGELE i i).obj K) K₂ :=
      Dec.iso dec₂ fun i hi => by
        rw [Finset.mem_Icc] at hi
        have := Hu i hi.1 hi.2
        exact ⟨asIso ((t.truncGELE i i).map (ι' ≫ section_ g))⟩
    have decD : Dec {m} (fun i => (t.truncGELE i i).obj K) D := by
      obtain ⟨e⟩ := pure_iso t m D
      have : HI t m (g ≫ g') := HI.comp t (Hg m (by lia)) (HI.tri₂ t T₂ hT₂ (t.isLE_of_le K₂ n _))
      exact Dec.single ⟨e ≪≫ (asIso ((t.truncGELE m m).map (g ≫ g'))).symm⟩
    have decB : Dec {-m} (fun i => (t.truncGELE i i).obj K) B := by
      obtain ⟨e⟩ := pure_iso t (-m) B
      have : HI t (-m) ι := HI.tri₁ t T₁ hT₁ (t.isGE_of_ge K₁ _ (-n))
      exact Dec.single ⟨e ≪≫ asIso ((t.truncGELE (-m) (-m)).map ι)⟩
    rw [show Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
      {-m} ∪ (Finset.Icc (-n : ℤ) n ∪ {m}) by ext; simp; lia]
    exact Dec.add e₁ (by simp; lia) decB (Dec.add e₂ (by simp; lia) dec₂' decD)
end

theorem OMA.solution : type_of% @OMA.S_mo_405037.main := by
  intro C _ _ _ _ _ _ _ t K n h1 h2 h
  exact Dec.toIso (deligne t n K h1 h2 fun i _ => h i)
