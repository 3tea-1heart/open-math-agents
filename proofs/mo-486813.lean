import OMAStatements.S_mo_486813

open CategoryTheory CategoryTheory.Limits OMA.S_mo_486813

section Helpers

private lemma pointwise_implies_rightKan
    {A B D : Type} [SmallCategory A] [SmallCategory B] [SmallCategory D]
    (i : A ⥤ B) (F : A ⥤ D) (R : B ⥤ D) (α : i ⋙ R ⟶ F)
    (hpw : IsPointwiseRightKan i F R α) :
    IsRightKan i F R α := by
  intro R' β
  have hlim : ∀ b : B, IsLimit (pointwiseCone i F R α b) := fun b => Classical.choice (hpw b)
  let coneFor : ∀ b : B, Cone (StructuredArrow.proj b i ⋙ F) := fun b =>
    { pt := R'.obj b
      π :=
        { app := fun f => R'.map f.hom ≫ β.app f.right
          naturality := by
            intro f g h
            change 𝟙 (R'.obj b) ≫ (R'.map g.hom ≫ β.app g.right) =
              (R'.map f.hom ≫ β.app f.right) ≫ F.map h.right
            rw [Category.id_comp, Category.assoc]
            have hnat : β.app f.right ≫ F.map h.right = R'.map (i.map h.right) ≫ β.app g.right :=
              (β.naturality h.right).symm
            rw [hnat, ← Category.assoc, ← R'.map_comp]
            have hw : f.hom ≫ i.map h.right = g.hom := by simp [h.w]
            rw [hw] } }
  let liftb : ∀ b : B, R'.obj b ⟶ R.obj b := fun b => (hlim b).lift (coneFor b)
  let τ : R' ⟶ R :=
    { app := liftb
      naturality := by
        intro b₁ b₂ u
        apply (hlim b₂).hom_ext
        intro f
        have h1 : liftb b₂ ≫ (R.map f.hom ≫ α.app f.right) =
            R'.map f.hom ≫ β.app f.right := (hlim b₂).fac (coneFor b₂) f
        let f' : StructuredArrow b₁ i := StructuredArrow.mk (u ≫ f.hom)
        have h2 : liftb b₁ ≫ (R.map (u ≫ f.hom) ≫ α.app f.right) =
            R'.map (u ≫ f.hom) ≫ β.app f.right := (hlim b₁).fac (coneFor b₁) f'
        change (R'.map u ≫ liftb b₂) ≫ (R.map f.hom ≫ α.app f.right) =
            (liftb b₁ ≫ R.map u) ≫ (R.map f.hom ≫ α.app f.right)
        rw [Category.assoc, h1, Category.assoc, ← Category.assoc (R.map u), ← R.map_comp,
          h2, R'.map_comp, Category.assoc] }
  refine ⟨τ, ?_, ?_⟩
  · ext a
    change liftb (i.obj a) ≫ α.app a = β.app a
    let f₀ : StructuredArrow (i.obj a) i := StructuredArrow.mk (𝟙 (i.obj a))
    have hfac : liftb (i.obj a) ≫ (R.map (𝟙 (i.obj a)) ≫ α.app a) =
        R'.map (𝟙 (i.obj a)) ≫ β.app a := (hlim (i.obj a)).fac (coneFor (i.obj a)) f₀
    rw [R.map_id, R'.map_id, Category.id_comp, Category.id_comp] at hfac
    exact hfac
  · intro τ' hτ'
    ext b
    apply (hlim b).hom_ext
    intro f
    have hfac : liftb b ≫ (R.map f.hom ≫ α.app f.right) =
        R'.map f.hom ≫ β.app f.right := (hlim b).fac (coneFor b) f
    change τ'.app b ≫ (R.map f.hom ≫ α.app f.right) =
        liftb b ≫ (R.map f.hom ≫ α.app f.right)
    rw [hfac, ← Category.assoc, ← τ'.naturality f.hom, Category.assoc]
    have happ := congrArg (fun η : i ⋙ R' ⟶ F => η.app f.right) hτ'
    dsimp at happ
    rw [happ]

private lemma rightKan_iso_of_isRightKan
    {A B D : Type} [SmallCategory A] [SmallCategory B] [SmallCategory D]
    (i : A ⥤ B) (F : A ⥤ D) (R₁ R₂ : B ⥤ D) (α₁ : i ⋙ R₁ ⟶ F) (α₂ : i ⋙ R₂ ⟶ F)
    (h₁ : IsRightKan i F R₁ α₁) (h₂ : IsRightKan i F R₂ α₂) :
    Nonempty (R₁ ≅ R₂) := by
  obtain ⟨u, hu, _⟩ := h₂ R₁ α₁
  obtain ⟨v, hv, _⟩ := h₁ R₂ α₂
  have huv : u ≫ v = 𝟙 R₁ := by
    obtain ⟨_, _, huniq⟩ := h₁ R₁ α₁
    have hcomp : Functor.whiskerLeft i (u ≫ v) ≫ α₁ = α₁ := by
      rw [Functor.whiskerLeft_comp, Category.assoc, hv, hu]
    have hid : Functor.whiskerLeft i (𝟙 R₁) ≫ α₁ = α₁ := by simp
    exact (huniq (u ≫ v) hcomp).trans (huniq (𝟙 R₁) hid).symm
  have hvu : v ≫ u = 𝟙 R₂ := by
    obtain ⟨_, _, huniq⟩ := h₂ R₂ α₂
    have hcomp : Functor.whiskerLeft i (v ≫ u) ≫ α₂ = α₂ := by
      rw [Functor.whiskerLeft_comp, Category.assoc, hu, hv]
    have hid : Functor.whiskerLeft i (𝟙 R₂) ≫ α₂ = α₂ := by simp
    exact (huniq (v ≫ u) hcomp).trans (huniq (𝟙 R₂) hid).symm
  exact ⟨{ hom := u, inv := v, hom_inv_id := huv, inv_hom_id := hvu }⟩

private lemma pointwise_comp_preserves
    {A B C D : Type} [SmallCategory A] [SmallCategory B] [SmallCategory C] [SmallCategory D]
    (i : A ⥤ B) (F₀ : A ⥤ C) (U : C ⥤ D) (R₀ : B ⥤ C) (α₀ : i ⋙ R₀ ⟶ F₀)
    (hpw : IsPointwiseRightKan i F₀ R₀ α₀)
    (hU : ∀ b : B, PreservesLimitsOfShape (StructuredArrow b i) U) :
    IsPointwiseRightKan i (F₀ ⋙ U) (R₀ ⋙ U) (Functor.whiskerRight α₀ U) := by
  intro b
  have : PreservesLimitsOfShape (StructuredArrow b i) U := hU b
  have hlim₀ : IsLimit (pointwiseCone i F₀ R₀ α₀ b) := Classical.choice (hpw b)
  have hlimU : IsLimit (U.mapCone (pointwiseCone i F₀ R₀ α₀ b)) := isLimitOfPreserves U hlim₀
  let iso : U.mapCone (pointwiseCone i F₀ R₀ α₀ b) ≅
      pointwiseCone i (F₀ ⋙ U) (R₀ ⋙ U) (Functor.whiskerRight α₀ U) b :=
    Cone.ext (Iso.refl _) (by
      intro f
      change U.map (R₀.map f.hom ≫ α₀.app f.right) =
        𝟙 (U.obj (R₀.obj b)) ≫ (U.map (R₀.map f.hom) ≫ U.map (α₀.app f.right))
      rw [Category.id_comp, U.map_comp])
  exact ⟨IsLimit.ofIsoLimit hlimU iso⟩

private lemma preimage_colimit_closed
    {J E D : Type} [SmallCategory J] [SmallCategory E] [SmallCategory D]
    (Q : Eᵒᵖ ⥤ D) [PreservesLimitsOfShape Jᵒᵖ Q]
    (P : D → Prop)
    (hP : ∀ (K : Jᵒᵖ ⥤ D) (c : Cone K), IsLimit c → (∀ j, P (K.obj j)) → P c.pt)
    (K : J ⥤ E) (c : Cocone K) (hc : IsColimit c)
    (hK : ∀ j, P (Q.obj (Opposite.op (K.obj j)))) :
    P (Q.obj (Opposite.op c.pt)) := by
  have hlim_op : IsLimit c.op := hc.op
  have hlim_Q : IsLimit (Q.mapCone c.op) := isLimitOfPreserves Q hlim_op
  exact hP (K.op ⋙ Q) (Q.mapCone c.op) hlim_Q (fun j => hK j.unop)

private lemma no_inj_cardinal_to_small (X : Type 0) :
    ¬ ∃ φ : Cardinal.{0} → X, Function.Injective φ := by
  rintro ⟨φ, hφ⟩
  classical
  let g : X → Cardinal.{0} := fun x =>
    if h : ∃ c : Cardinal.{0}, φ c = x then Classical.choose h else 0
  have hg : ∀ c : Cardinal.{0}, g (φ c) = c := by
    intro c
    have hex : ∃ c' : Cardinal.{0}, φ c' = φ c := ⟨c, rfl⟩
    dsimp only [g]
    rw [dif_pos hex]
    exact hφ (Classical.choose_spec hex)
  let M : Cardinal.{0} := Order.succ (Cardinal.sum g)
  have hle : M ≤ Cardinal.sum g := by
    rw [← hg M]
    exact Cardinal.le_sum g (φ M)
  exact not_lt_of_ge hle (Order.lt_succ (Cardinal.sum g))

private lemma no_inj_type_to_small (X : Type 0) :
    ¬ ∃ φ : Type 0 → X, Function.Injective φ := by
  rintro ⟨φ, hφ⟩
  apply no_inj_cardinal_to_small X
  refine ⟨fun c => φ (Quotient.out c), ?_⟩
  intro c₁ c₂ h
  have hout := hφ h
  have h1 : Cardinal.mk (Quotient.out c₁) = c₁ := Cardinal.mk_out c₁
  have h2 : Cardinal.mk (Quotient.out c₂) = c₂ := Cardinal.mk_out c₂
  rw [← h1, ← h2, hout]

private lemma no_inj_type_bool_to_small (X : Type 0) :
    ¬ ∃ φ : (Type 0 → Bool) → X, Function.Injective φ := by
  rintro ⟨φ, hφ⟩
  apply no_inj_cardinal_to_small X
  classical
  let emb : Cardinal.{0} → (Type 0 → Bool) := fun c T => decide (Cardinal.mk T = c)
  have hemb : Function.Injective emb := by
    intro c₁ c₂ h
    have hval := congrFun h (Quotient.out c₁)
    have ht : emb c₁ (Quotient.out c₁) = true := by
      simp [emb, Cardinal.mk_out]
    rw [ht] at hval
    have hc : Cardinal.mk (Quotient.out c₁) = c₂ := of_decide_eq_true hval.symm
    rwa [Cardinal.mk_out] at hc
  exact ⟨φ ∘ emb, hφ.comp hemb⟩

private lemma freyd_products_thin (C : Type 1) [Category.{0, 1} C]
    (hprod : HasProductsOfType C (Type 0)) :
    ∀ (X Y : C), Subsingleton (X ⟶ Y) := by
  intro X Y
  refine ⟨fun f g => ?_⟩
  by_contra hne
  obtain ⟨P, π, huniv⟩ := hprod (fun _ : Type 0 => Y)
  let Φ : (Type 0 → Bool) → (X ⟶ P) := fun s =>
    (huniv X (fun i => if s i then f else g)).choose
  have hΦ_spec : ∀ s i, Φ s ≫ π i = if s i then f else g := fun s =>
    (huniv X (fun i => if s i then f else g)).choose_spec.1
  have hinj : Function.Injective Φ := by
    intro s₁ s₂ hs
    funext i
    have h1 := hΦ_spec s₁ i
    have h2 := hΦ_spec s₂ i
    rw [hs] at h1
    have heq : (if s₁ i then f else g) = (if s₂ i then f else g) := h1.symm.trans h2
    cases hs1 : s₁ i <;> cases hs2 : s₂ i <;> simp [hs1, hs2] at heq ⊢
    · exact absurd heq.symm hne
    · exact absurd heq hne
  exact no_inj_type_bool_to_small (X ⟶ P) ⟨Φ, hinj⟩

private lemma freyd_coproducts_thin (C : Type 1) [Category.{0, 1} C]
    (hcoprod : HasCoproductsOfType C (Type 0)) :
    ∀ (X Y : C), Subsingleton (X ⟶ Y) := by
  intro X Y
  refine ⟨fun f g => ?_⟩
  by_contra hne
  obtain ⟨S, ι, huniv⟩ := hcoprod (fun _ : Type 0 => X)
  let Φ : (Type 0 → Bool) → (S ⟶ Y) := fun s =>
    (huniv Y (fun i => if s i then f else g)).choose
  have hΦ_spec : ∀ s i, ι i ≫ Φ s = if s i then f else g := fun s =>
    (huniv Y (fun i => if s i then f else g)).choose_spec.1
  have hinj : Function.Injective Φ := by
    intro s₁ s₂ hs
    funext i
    have h1 := hΦ_spec s₁ i
    have h2 := hΦ_spec s₂ i
    rw [hs] at h1
    have heq : (if s₁ i then f else g) = (if s₂ i then f else g) := h1.symm.trans h2
    cases hs1 : s₁ i <;> cases hs2 : s₂ i <;> simp [hs1, hs2] at heq ⊢
    · exact absurd heq.symm hne
    · exact absurd heq hne
  exact no_inj_type_bool_to_small (S ⟶ Y) ⟨Φ, hinj⟩

private lemma large_prod_not_locally_small :
    ∃ X Y : LargeSetProd, ¬ Small.{0} (LargeSetProdHom X Y) := by
  refine ⟨fun _ => Unit, fun _ => Bool, ?_⟩
  intro hsmall
  let e := equivShrink.{0} (LargeSetProdHom (fun _ => Unit) (fun _ => Bool))
  apply no_inj_type_bool_to_small (Shrink.{0} (LargeSetProdHom (fun _ => Unit) (fun _ => Bool)))
  refine ⟨fun s => e (fun i _ => s i), ?_⟩
  intro s₁ s₂ h
  have h' := e.injective h
  funext i
  exact congrFun (congrFun h' i) ()

private lemma large_prod_no_small_separating (A : Type 0) (G : A → LargeSetProd) :
    ¬ IsSeparatingFamily A G := by
  intro hsep
  classical
  -- A coordinate i is "solely supported by a" if G a i is nonempty and G a j is empty for all j ≠ i.
  let supported : Type 0 → Prop := fun i =>
    ∃ a : A, Nonempty (G a i) ∧ ∀ j : Type 0, j ≠ i → IsEmpty (G a j)
  have hex_not_supported : ∃ i₀ : Type 0, ¬ supported i₀ := by
    by_contra hall
    push Not at hall
    choose φ hφ using hall
    apply no_inj_type_to_small A
    refine ⟨φ, ?_⟩
    intro i₁ i₂ h
    by_contra hne
    have hne1 := (hφ i₁).1
    have hemp2 := (hφ i₂).2 i₁ hne
    rw [← h] at hemp2
    exact hemp2.false (Classical.choice hne1)
  obtain ⟨i₀, hi₀⟩ := hex_not_supported
  let X : LargeSetProd := fun i => if i = i₀ then Unit else Empty
  let Y : LargeSetProd := fun i => if i = i₀ then Bool else Empty
  let f : LargeSetProdHom X Y := fun i x =>
    if h : i = i₀ then cast (by simp [Y, h]) true
    else Empty.elim (cast (by simp [X, h]) x)
  let g : LargeSetProdHom X Y := fun i x =>
    if h : i = i₀ then cast (by simp [Y, h]) false
    else Empty.elim (cast (by simp [X, h]) x)
  have hfg : f = g := by
    apply hsep X Y f g
    intro a h
    funext i x
    by_cases hi : i = i₀
    · subst hi
      have hne_i : Nonempty (G a i) := ⟨x⟩
      have hnot_all : ¬ ∀ j : Type 0, j ≠ i → IsEmpty (G a j) := by
        intro hall
        exact hi₀ ⟨a, hne_i, hall⟩
      push Not at hnot_all
      obtain ⟨j, hji, hjne⟩ := hnot_all
      have y : X j := h j (Classical.choice hjne)
      exact Empty.elim (cast (by simp [X, hji]) y)
    · exact Empty.elim (cast (by simp [X, hi]) (h i x))
  have hval := congrFun (congrFun hfg i₀) (cast (by simp [X]) ())
  have hf_val : f i₀ (cast (by simp [X]) ()) = cast (by simp [Y]) true := by
    simp [f]
  have hg_val : g i₀ (cast (by simp [X]) ()) = cast (by simp [Y]) false := by
    simp [g]
  rw [hf_val, hg_val] at hval
  have h' := congrArg (cast (show Y i₀ = Bool by simp [Y])) hval
  simp at h'

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_486813.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B C D _ _ _ _ i F₀ U R₀ α₀ hpw hU
    have hpwU := pointwise_comp_preserves i F₀ U R₀ α₀ hpw hU
    have hrkU := pointwise_implies_rightKan i (F₀ ⋙ U) (R₀ ⋙ U) (Functor.whiskerRight α₀ U) hpwU
    refine ⟨hpwU, hrkU, ?_⟩
    intro R α hrk
    exact rightKan_iso_of_isRightKan i (F₀ ⋙ U) R (R₀ ⋙ U) α (Functor.whiskerRight α₀ U) hrk hrkU
  · intro J E D _ _ _ Q _ P hP K c hc hK
    exact preimage_colimit_closed Q P hP K c hc hK
  · intro C _ h
    rcases h with hprod | hcoprod
    · exact freyd_products_thin C hprod
    · exact freyd_coproducts_thin C hcoprod
  · exact ⟨large_prod_not_locally_small, large_prod_no_small_separating⟩
