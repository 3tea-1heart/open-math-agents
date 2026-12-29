import OMAStatements.S_mo_197907

namespace OMA.S_mo_197907

open CategoryTheory Simplicial MorphismProperty
open SSet.modelCategoryQuillen

variable {n : ℕ}

private lemma hom_ext {X Y : Strat n} {f g : X ⟶ Y} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

private lemma underlying_eq {X Y : Strat n} {f g : X ⟶ Y} (h : f = g) : f.1 = g.1 :=
  congrArg (fun t : X ⟶ Y ↦ t.1) h

/-- 最小的 n-平凡标记。 -/
private def minimal (n : ℕ) (X : SSet.{0}) : Strat n where
  obj := X
  thin k := {x | x ∈ X.degenerate k ∨ n < k}
  vertices := by ext x; simp
  degen _ := fun _ hx ↦ Or.inl hx
  high _ h _ := Or.inr h

private def fromMin {A : SSet.{0}} {X : Strat n} (f : A ⟶ X.obj) : minimal n A ⟶ X :=
  ⟨f, by
    rintro k x (hx | hk)
    · exact X.degen k (SSet.degenerate_app_apply hx f)
    · exact X.high k hk _⟩

private lemma cof_eq (n : ℕ) : cof n = monomorphisms (Strat n) := by
  ext X Y i
  change Mono i.1 ↔ Mono i
  constructor
  · intro hi
    refine ⟨fun g h e ↦ hom_ext ?_⟩
    exact Mono.right_cancellation (f := i.1) g.1 h.1 (underlying_eq e)
  · intro hi
    refine ⟨fun g h e ↦ ?_⟩
    exact underlying_eq (Mono.right_cancellation (f := i)
      (fromMin (X := X) g) (fromMin (X := X) h) (hom_ext e))

/-- 标准单形的边界有限，因此可以对边界包含族应用小对象论证。 -/
private lemma simplicial_factorization :
    HasFunctorialFactorization (monomorphisms SSet.{0}) I.rlp := by
  let _ := Cardinal.fact_isRegular_aleph0.{0}
  let _ := Cardinal.orderBotAleph0OrdToType.{0}
  let _ : IsSmall.{0} I.{0} := isSmall_ofHoms (fun k : ℕ ↦ ∂Δ[k].ι)
  let _ : IsCardinalForSmallObjectArgument I.{0} Cardinal.aleph0.{0} := {
    preservesColimit := by
      intro A B X Y i hi f hf
      obtain ⟨k⟩ := hi
      infer_instance }
  let _ : HasSmallObjectArgument.{0} I.{0} :=
    ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩
  have h : I.{0}.rlp.llp ≤ monomorphisms SSet.{0} := by
    rw [llp_rlp_of_hasSmallObjectArgument.{0}, retracts_le_iff,
      transfiniteCompositions_le_iff, pushouts_le_iff, coproducts_le_iff]
    exact I_le_monomorphisms
  exact ⟨⟨(functorialFactorizationData I.rlp.llp I.rlp).ofLE h le_rfl⟩⟩

/-- 通过分解的第二个映射拉回标记，使其自动反射标记。 -/
private def induced {Z : SSet.{0}} {Y : Strat n} (p : Z ⟶ Y.obj) : Strat n where
  obj := Z
  thin k := (p.app _) ⁻¹' Y.thin k
  vertices := by simp [Y.vertices]
  degen k := fun _ hx ↦ Y.degen k (SSet.degenerate_app_apply hx p)
  high k hk _ := Y.high k hk _

private def underlying (n : ℕ) : Strat n ⥤ SSet.{0} where
  obj X := X.obj
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma preserves_induced {X Y : Strat n} {Z : SSet.{0}}
    (p : Z ⟶ Y.obj) (f : X ⟶ Y) (i : X.obj ⟶ Z) (w : i ≫ p = f.1) :
    ∀ k, ∀ x ∈ X.thin k, i.app _ x ∈ (induced (Y := Y) p).thin k := by
  intro k x hx
  change (i ≫ p).app _ x ∈ Y.thin k
  rw [w]
  exact f.2 k x hx

/-- 底层分解的自然性保证中间对象之间的映射也保持拉回的标记。 -/
private lemma strat_factorization (n : ℕ) :
    HasFunctorialFactorization (cof n) (trivFib n) := by
  obtain ⟨⟨D⟩⟩ := simplicial_factorization
  let U := (underlying n).mapArrow
  let M : Arrow (Strat n) ⥤ Strat n := {
    obj a := induced (Y := a.right) (D.p.app (U.obj a))
    map {a b} φ := ⟨D.Z.map (U.map φ), by
      intro k x hx
      change (D.Z.map (U.map φ) ≫ D.p.app (U.obj b)).app _ x ∈ b.right.thin k
      rw [D.p.naturality (U.map φ)]
      exact φ.right.2 k _ hx⟩
    map_id a := hom_ext ((U ⋙ D.Z).map_id a)
    map_comp φ ψ := hom_ext ((U ⋙ D.Z).map_comp φ ψ) }
  let i : Arrow.leftFunc ⟶ M := {
    app a := ⟨D.i.app (U.obj a), preserves_induced (D.p.app (U.obj a))
      a.hom (D.i.app (U.obj a)) (D.fac_app (f := U.obj a))⟩
    naturality _ _ φ := hom_ext (D.i.naturality (U.map φ)) }
  let p : M ⟶ Arrow.rightFunc := {
    app a := ⟨D.p.app (U.obj a), fun _ _ hx ↦ hx⟩
    naturality _ _ φ := hom_ext (D.p.naturality (U.map φ)) }
  exact ⟨⟨{
    Z := M
    i := i
    p := p
    fac := NatTrans.ext (funext fun a ↦ hom_ext (D.fac_app (f := U.obj a)))
    hi := fun a ↦ D.hi (U.obj a)
    hp := fun a ↦ ⟨D.hp (U.obj a), fun _ _ hx ↦ hx⟩ }⟩⟩

/-- 若 p 反射标记，则底层提升沿 p 保持标记。 -/
private lemma right_lifts (n : ℕ) : trivFib n ≤ (cof n).rlp := by
  intro X Y p hp A B i hi
  have h : (monomorphisms SSet.{0}).rlp p.1 := by
    rw [SSet.rlp_monomorphisms]
    exact hp.1
  have : HasLiftingProperty i.1 p.1 := h _ hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  have s : CommSq f.1 i.1 p.1 g.1 := ⟨underlying_eq sq.w⟩
  refine CommSq.HasLift.mk' {
    l := ⟨s.lift, ?_⟩
    fac_left := hom_ext s.fac_left
    fac_right := hom_ext s.fac_right }
  intro k x hx
  apply hp.2
  change (s.lift ≫ p.1).app _ x ∈ Y.thin k
  rw [s.fac_right]
  exact g.2 k x hx

/-- 在最小标记的标准单形上再标记唯一的最高维非退化单形。 -/
private def markedSimplex (n k : ℕ) : Strat n where
  obj := Δ[k + 1]
  thin d := {x | x ∈ (minimal n Δ[k + 1]).thin d ∨
    (d = k + 1 ∧ HEq x (SSet.yonedaEquiv.{0} (𝟙 Δ[k + 1])))}
  vertices := by
    ext x
    constructor
    · rintro (hx | ⟨h, _⟩)
      · rw [(minimal n Δ[k + 1]).vertices] at hx
        exact hx
      · exact (Nat.zero_ne_add_one k h).elim
    · exact fun h ↦ False.elim h
  degen d := fun _ hx ↦ Or.inl ((minimal n Δ[k + 1]).degen d hx)
  high d h x := Or.inl ((minimal n Δ[k + 1]).high d h x)

private def markTop (n k : ℕ) :
    minimal n Δ[k + 1] ⟶ markedSimplex n k :=
  ⟨𝟙 _, fun _ _ hx ↦ Or.inl hx⟩

private def withTop {Y : Strat n} {k : ℕ} (y : Y.obj _⦋k + 1⦌)
    (hy : y ∈ Y.thin (k + 1)) : markedSimplex n k ⟶ Y :=
  ⟨SSet.yonedaEquiv.symm y, by
    rintro d x (hx | ⟨hd, hx⟩)
    · exact (fromMin (X := Y) (SSet.yonedaEquiv.symm y)).2 d x hx
    · subst d
      cases eq_of_heq hx
      exact Eq.mpr (congrArg (fun z ↦ z ∈ Y.thin (k + 1))
        (SSet.yonedaEquiv_symm_app_id (X := Y.obj) (n := k + 1) y)) hy⟩

private def minMap (n : ℕ) {A B : SSet.{0}} (i : A ⟶ B) :
    minimal n A ⟶ minimal n B :=
  fromMin (X := minimal n B) i

private def generators (n : ℕ) : ℕ ⊕ Fin n → Arrow (Strat n) :=
  Sum.elim (fun k : ℕ ↦ Arrow.mk (minMap n ∂Δ[k].ι))
    (fun k : Fin n ↦ Arrow.mk (markTop n k.val))

private def genClass (n : ℕ) : MorphismProperty (Strat n) :=
  ofHoms (fun k ↦ (generators n k).hom)

private lemma generators_cof (n : ℕ) : genClass n ≤ cof n := by
  rintro _ _ _ ⟨k⟩
  cases k with
  | inl k => exact (inferInstance : Mono (SSet.boundary.{0} k).ι)
  | inr k => exact (inferInstance : Mono (𝟙 (Δ[k.val + 1] : SSet.{0})))

private lemma lift_min {A B : SSet.{0}} {X Y : Strat n} (i : A ⟶ B) (p : X ⟶ Y)
    (h : HasLiftingProperty (minMap n i) p) : HasLiftingProperty i p.1 := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  have s : CommSq (fromMin (X := X) f) (minMap n i) p (fromMin (X := Y) g) :=
    ⟨hom_ext sq.w⟩
  have := h.sq_hasLift s
  exact CommSq.HasLift.mk' {
    l := s.lift.1
    fac_left := underlying_eq s.fac_left
    fac_right := underlying_eq s.fac_right }

/-- 检测标记反射只需对最高维单形应用提升性质。 -/
private lemma lift_mark {X Y : Strat n} (p : X ⟶ Y) (k : ℕ)
    (h : HasLiftingProperty (markTop n k) p)
    (x : X.obj _⦋k + 1⦌) (hx : p.1.app _ x ∈ Y.thin (k + 1)) :
    x ∈ X.thin (k + 1) := by
  let f := fromMin (X := X) (SSet.yonedaEquiv.symm x)
  let g := withTop (Y := Y) (p.1.app _ x) hx
  have s : CommSq f (markTop n k) p g := by
    refine ⟨hom_ext ?_⟩
    change SSet.yonedaEquiv.symm x ≫ p.1 = 𝟙 _ ≫ SSet.yonedaEquiv.symm (p.1.app _ x)
    rw [Category.id_comp, SSet.yonedaEquiv_symm_comp]
  have := h.sq_hasLift s
  have e : s.lift.1 = SSet.yonedaEquiv.symm x := by
    exact (Category.id_comp s.lift.1).symm.trans (underlying_eq s.fac_left)
  have ht := s.lift.2 (k + 1) (SSet.yonedaEquiv (𝟙 Δ[k + 1])) (Or.inr ⟨rfl, HEq.rfl⟩)
  rw [e] at ht
  exact Eq.mp (congrArg (fun z ↦ z ∈ X.thin (k + 1))
    (SSet.yonedaEquiv_symm_app_id (X := X.obj) (n := k + 1) x)) ht

private lemma generators_detect (n : ℕ) : (genClass n).rlp ≤ trivFib n := by
  intro X Y p hp
  have lifts (t : ℕ ⊕ Fin n) : HasLiftingProperty (generators n t).hom p := by
    apply hp
    rw [genClass, ofHoms_iff]
    exact ⟨t, rfl⟩
  constructor
  · rintro _ _ _ ⟨k⟩
    exact lift_min ∂Δ[k].ι p (lifts (.inl k))
  · intro k x hx
    cases k with
    | zero => rw [Y.vertices] at hx; exact False.elim hx
    | succ k =>
      by_cases hk : k < n
      · exact lift_mark p k (lifts (.inr ⟨k, hk⟩)) x hx
      · exact X.high _ (by omega) x

end OMA.S_mo_197907

open CategoryTheory MorphismProperty OMA.S_mo_197907

theorem OMA.solution : type_of% @OMA.S_mo_197907.main := by
  intro n
  have h₁ := right_lifts n
  have h₂ := antitone_rlp (generators_cof n)
  have h₃ := generators_detect n
  have hr := le_antisymm (h₂.trans h₃) h₁
  have hf := strat_factorization n
  have hs : (cof n).IsStableUnderRetracts := by rw [cof_eq]; infer_instance
  have hl : (trivFib n).llp = cof n :=
    llp_eq_of_le_llp_of_hasFactorization_of_isStableUnderRetracts
      (fun _ _ i hi _ _ p hp ↦ h₁ p hp i hi)
  exact ⟨cof_eq n, ⟨hr, hl, inferInstance⟩, hf,
    generators n, le_antisymm h₃ (h₁.trans h₂)⟩
