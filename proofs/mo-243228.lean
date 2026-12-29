import OMAStatements.S_mo_243228
import Mathlib
-- Credit: @pankajarm
section
open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal OMA.S_mo_243228

def Dcs : SimplexCategory ⥤ Type where
  obj n := (.mk 0 ⟶ n) × Bool
  map f := ↾fun p => (p.1 ≫ f, p.2)

def Rdata : RealizationData Dcs where
  R := (evaluation _ _).obj (.op (.mk 0)) ⋙ tensorRight Bool
  ι X := ⟨fun _ => ↾fun p => (X.map p.2.1.op p.1, p.2.2),
    fun _ => by ext p; exact congrArg (·, p.2.2) (X.map_comp_apply _ _ _).symm⟩
  isCoend X _ c' := by
    refine ⟨↾fun p => c'.ι (.mk 0) (p.1, 𝟙 _, p.2), fun n => ?_, fun g hg => ?_⟩
    · ext p
      exact (congrArg (fun g => g (p.1, 𝟙 _, p.2.2)) (c'.dinatural p.2.1) :).trans
        (congrArg (c'.ι n) (Prod.ext rfl (Prod.ext (Category.id_comp _) rfl)))
    · ext
      simp [← hg]
  map_ι α _ := by ext p; exact congrArg (·, p.2.2) (NatTrans.naturality_apply α _ _)

instance Rlax : Rdata.R.LaxMonoidal where
  ε := ↾fun _ => ((), true)
  μ _ _ := ↾fun p => ((p.1.1, p.2.1), p.1.2 && p.2.2)
  associativity _ _ _ := by ext; exact Prod.ext rfl (Bool.and_assoc ..)
  right_unitality _ := by ext; exact Prod.ext rfl (Bool.and_true _).symm

variable {V₁ V₂ : Type*} [Category V₁] [Category V₂] [MonoidalCategory V₁] [MonoidalCategory V₂]

theorem coend_ext {X : SimplexCategoryᵒᵖ ⥤ V₁} {D : SimplexCategory ⥤ V₁} {W Z : V₁}
    {c : TensorCowedge X D W} (hc : IsTensorCoend c) (f g : W ⟶ Z)
    (h : ∀ n, c.ι n ≫ f = c.ι n ≫ g) : f = g :=
  (hc Z ⟨fun n => c.ι n ≫ f, fun u => (reassoc_of% c.dinatural u) f⟩).unique (fun _ => rfl)
    fun n => (h n).symm

theorem tau_spec {D₁ : SimplexCategory ⥤ V₁} {D₂ : SimplexCategory ⥤ V₂}
    (F : V₁ ⥤ V₂) [F.LaxMonoidal] (φ : D₁ ⋙ F ≅ D₂)
    (R₁ : RealizationData D₁) (R₂ : RealizationData D₂) (X : SimplexCategoryᵒᵖ ⥤ V₁)
    (n : SimplexCategory) :
    (R₂.ι (X ⋙ F)).ι n ≫ (comparisonNatTrans F φ R₁ R₂).app X = (comparisonCowedge F φ R₁ X).ι n :=
  (R₂.isCoend _ _ (comparisonCowedge F φ R₁ X)).choose_spec.1 n

variable [SymmetricCategory V₁] [SymmetricCategory V₂]

theorem part1 {D₁ : SimplexCategory ⥤ V₁} {D₂ : SimplexCategory ⥤ V₂}
    (C₁ : CosimplicialComonoid D₁) (C₂ : CosimplicialComonoid D₂)
    (R₁ : RealizationData D₁) (R₂ : RealizationData D₂)
    [R₁.R.Monoidal] [R₂.R.Monoidal]
    (h₁ : IsInducedOplax C₁ R₁) (h₂ : IsInducedOplax C₂ R₂)
    (F : V₁ ⥤ V₂) [F.LaxBraided] (φ : D₁ ⋙ F ≅ D₂)
    (hc : ComonoidCompat F φ C₁ C₂) :
    NatTrans.IsMonoidal (comparisonNatTrans F φ R₁ R₂) := by
  constructor <;> simp only [comp_ε, comp_μ, Category.assoc]
  · refine (Functor.Monoidal.εIso _).eq_inv_comp.mp (coend_ext (R₂.isCoend _) _ _ fun n => ?_)
    rw [reassoc_of% R₂.map_ι, whiskeringRight_ε_app]
    erw [tau_spec, reassoc_of% h₂.eta_spec n]
    dsimp [comparisonCowedge]
    erw [(Functor.Monoidal.εIso _).comp_inv_eq.mp (h₁.eta_spec n), Category.assoc, F.map_comp,
      ← μ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hc.counit_compat,
      MonoidalCategory.whiskerLeft_comp_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      F.map_comp, ← left_unitality_assoc, ← leftUnitor_naturality_assoc]
    rfl
  · intro X Y
    refine (Functor.Monoidal.μIso _ _ _).eq_inv_comp.mp (coend_ext (R₂.isCoend _) _ _ fun n => ?_)
    rw [reassoc_of% R₂.map_ι, whiskeringRight_μ_app]
    erw [tau_spec, reassoc_of% h₂.delta_spec (X ⋙ F) (Y ⋙ F) n, Category.assoc, Category.assoc,
      tensorHom_comp_tensorHom_assoc,
      tau_spec, tau_spec]
    dsimp [comparisonCowedge]
    rw [(Functor.Monoidal.μIso _ _ _).comp_inv_eq.mp (h₁.delta_spec X Y n)]
    erw [Category.assoc, Category.assoc, F.map_comp, ← μ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      hc.comul_compat, MonoidalCategory.whiskerLeft_comp_assoc,
      MonoidalCategory.whiskerLeft_comp_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      ← tensorHom_def_assoc, F.map_comp, ← tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc,
      tensorμ_natural_right_assoc]
    simp only [← tensorHom_comp_tensorHom, Category.assoc, F.map_comp]
    rw [μ_natural_assoc]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_243228.main := by
  refine ⟨part1, ⟨_, Rdata, Rlax,
      NatIso.ofComponents fun _ => ((Equiv.refl _).prodCongr Equiv.boolNot).toIso, fun h => ?_⟩,
    fun R₁ R₂ _ _ h₁ h₂ F _ φ hu hp => part1 _ _ R₁ R₂ h₁ h₂ F φ ⟨fun _ => (hu _).elim _ _, fun n => ?_⟩⟩
  · exact nomatch (congrArg (fun g => (g ()).2) h.unit).symm.trans <|
      congrArg (fun g => (g ((), 𝟙 _, true)).2) (tau_spec (𝟭 _) _ Rdata Rdata (𝟙_ _) (.mk 0))
  · apply (hp _ _).1 <;> simp [cartesianComonoid, (hp _ _).2, ← F.map_comp]

end
