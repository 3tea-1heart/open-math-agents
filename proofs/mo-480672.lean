import OMAStatements.S_mo_480672
import Mathlib

section
open OMA.S_mo_480672 CategoryTheory TensorProduct
universe u

section general
variable {C E : Type*} [Category C] [Category E] {p : E ⥤ C} {P : E → Prop}

lemma lift_iff {a b : E} (f : p.obj a ⟶ p.obj b) (φ : a ⟶ b) : p.IsHomLift f φ ↔ f = p.map φ :=
  ⟨fun _ => IsHomLift.eq_of_isHomLift p f φ, fun h => h ▸ inferInstance⟩

lemma all_cocart (x y : Core p P) (φ : x ⟶ y) : (Core.proj p P).IsStronglyCocartesian ((Core.proj p P).map φ) φ where
  universal_property' {z} (g : p.obj y.obj ⟶ p.obj z.obj) ψ hψ := by
    have h1 : p.map φ.1 ≫ g = p.map ψ.1 := (lift_iff _ ψ).1 hψ
    have := φ.2
    have := ψ.2
    obtain ⟨χ, ⟨h2, h3⟩, h4⟩ := Functor.IsStronglyCocartesian.universal_property p (p.map φ.1) φ.1 g _ h1.symm ψ.1
    have : p.IsStronglyCocartesian (p.map φ.1 ≫ g) (φ.1 ≫ χ) := by rw [h1, h3]; exact ψ.2
    have : p.IsStronglyCocartesian g χ := Functor.IsStronglyCocartesian.of_comp p (f := p.map φ.1) (φ := φ.1)
    have h5 := IsHomLift.eq_of_isHomLift p g χ
    exact ⟨⟨χ, h5 ▸ this⟩, ⟨(lift_iff _ _).2 h5, Subtype.ext h3⟩, fun χ' h =>
      Subtype.ext (h4 _ ⟨(lift_iff _ _).2 ((lift_iff (p := Core.proj p P) _ _).1 h.1), congrArg Subtype.val h.2⟩)⟩
end general

variable {n : ℕ} {A : Type u} [CommRing A] {L L' : Type u} [AddCommGroup L] [Module A L] [AddCommGroup L'] [Module A L']

lemma good_equiv {f : L →ₗ[A] (Fin (n + 1) → A)} {f' : L' →ₗ[A] (Fin (n + 1) → A)} (e : L ≃ₗ[A] L') (he : ∀ l, f' (e l) = f l) (hf : Good n f) : Good n f' := by
  obtain ⟨⟨g, hg⟩, h1, h2⟩ := hf
  refine ⟨⟨e.toLinearMap ∘ₗ g, LinearMap.ext fun l => ?_⟩, .of_equiv e, fun q => Module.rankAtStalk_eq_of_equiv e ▸ h2 q⟩
  obtain ⟨l, rfl⟩ := e.surjective l
  simp [he, show g (f l) = l from LinearMap.congr_fun hg l]

lemma good_inj {f : L →ₗ[A] (Fin (n + 1) → A)} (hf : Good n f) : Function.Injective f :=
  let ⟨⟨_, hg⟩, _⟩ := hf
  Function.LeftInverse.injective fun l => LinearMap.congr_fun hg l

lemma good_range {f : L →ₗ[A] (Fin (n + 1) → A)} (hf : Good n f) : Good n (LinearMap.range f).subtype :=
  good_equiv (.ofInjective f (good_inj hf)) (fun _ => rfl) hf

def sm {ι : Type} {B : Type u} [CommRing B] (φ : A →+* B) : (ι → A) →ₛₗ[φ] (ι → B) where
  toFun v i := φ (v i)
  map_add' _ _ := funext fun _ => map_add φ _ _
  map_smul' _ _ := funext fun _ => map_mul φ _ _

variable (B : Type u) [CommRing B] [Algebra A B]

noncomputable def bc (f : L →ₗ[A] (Fin (n + 1) → A)) : B ⊗[A] L →ₗ[B] (Fin (n + 1) → B) :=
  (TensorProduct.piScalarRight A B B (Fin (n + 1))).toLinearMap ∘ₗ f.baseChange B

lemma bc_good {f : L →ₗ[A] (Fin (n + 1) → A)} (hf : Good n f) : Good n (bc B f) := by
  obtain ⟨⟨g, hg⟩, h1, h2⟩ := hf
  have := Module.Finite.of_surjective g (Function.LeftInverse.surjective fun l => LinearMap.congr_fun hg l)
  refine ⟨⟨g.baseChange B ∘ₗ (TensorProduct.piScalarRight A B B (Fin (n + 1))).symm.toLinearMap, LinearMap.ext fun x => ?_⟩, inferInstance, fun q => ?_⟩
  · simp only [bc, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hg]
    simp
  · rw [Module.rankAtStalk_baseChange]; exact h2 _

lemma bc_range (f : L →ₗ[A] (Fin (n + 1) → A)) : LinearMap.range (bc B f) = .span B (sm (algebraMap A B) '' LinearMap.range f) := by
  rw [show bc B f = ((Algebra.linearMap A B).compLeft _ ∘ₗ f).liftBaseChange B by ext; simp [bc, Algebra.algebraMap_eq_smul_one],
    LinearMap.range_liftBaseChange, LinearMap.range_comp]
  rfl

def XX (n : ℕ) : CommRingCat.{u} ⥤ Type u where
  obj A := {N : Submodule A (Fin (n + 1) → A) // Good n N.subtype}
  map {_ B} φ := ↾ fun N => ⟨.span _ (sm φ.hom '' N.1), by
    letI := φ.hom.toAlgebra
    have := good_range (bc_good B N.2)
    rwa [bc_range, Submodule.range_subtype] at this⟩
  map_id A := ConcreteCategory.hom_ext _ _ fun N => Subtype.ext <| by simp [sm]
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun N => Subtype.ext <| by
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ((Submodule.image_span_subset_span _ _).trans_eq (by rw [Set.image_image]; rfl)))
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨v, hv, rfl⟩, rfl⟩

lemma pext {x y : Pair.{u} n} {f g : Pair.Hom x y} (h1 : f.base = g.base) (h2 : f.top = g.top) : f = g := by
  cases f; cases g; cases h1; cases h2; rfl

section lift
variable (A B : CommRingCat.{u}) (L : ModuleCat.{u} A) (m : L →ₗ[A] (Fin (n + 1) → A)) [Algebra A B]

noncomputable abbrev bcP : Pair.{u} n := ⟨B, ModuleCat.of B (B ⊗[A] L), bc B m⟩

noncomputable def bcH : (⟨A, L, m⟩ : Pair.{u} n) ⟶ bcP A B L m where
  base := CommRingCat.ofHom (algebraMap A B)
  top := (TensorProduct.mk A B L 1).toAddMonoidHom
  smul a l := (TensorProduct.tmul_smul a (1 : B) l).trans (algebraMap_smul B a _).symm
  comm l i := by
    change bc B m ((1 : B) ⊗ₜ[A] l) i = algebraMap A B (m l i)
    simp [bc, Algebra.algebraMap_eq_smul_one]

lemma bcH_cocart : (Pair.proj n).IsStronglyCocartesian ((Pair.proj n).map (bcH A B L m)) (bcH A B L m) where
  universal_property' {z} (g : B ⟶ z.ring) ψ hψ := by
    have h1 := (lift_iff _ ψ).1 hψ
    have h : ∀ a : A, g.hom (algebraMap A B a) = ψ.base.hom a := fun a => congrArg (fun k : A ⟶ z.ring => k.hom a) h1
    letI := g.hom.toAlgebra
    letI := Module.compHom z.mod g.hom
    letI := Module.compHom z.mod ψ.base.hom
    have : IsScalarTower A B z.mod := ⟨fun a b x => by
      change g.hom (a • b) • x = ψ.base.hom a • g.hom b • x
      rw [Algebra.smul_def, map_mul, h, mul_smul]⟩
    let F : B ⊗[A] L →ₗ[B] z.mod := LinearMap.liftBaseChange B ⟨ψ.top.toAddHom, ψ.smul⟩
    refine ⟨⟨g, F.toAddMonoidHom, F.map_smul, fun (x : B ⊗[A] L) i => ?_⟩,
      ⟨(lift_iff (p := Pair.proj n) _ _).2 rfl, pext h1 (AddMonoidHom.ext fun l => one_smul B (ψ.top l))⟩, fun χ ⟨h2, h3⟩ => ?_⟩
    · induction x with
      | zero => simp
      | tmul c l =>
        show z.map (g.hom c • ψ.top l) i = g.hom (bc B m (c ⊗ₜ l) i)
        simp [bc, Algebra.smul_def, ψ.comm, h, mul_comm]
      | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
    · have h2 : χ.base = g := ((lift_iff _ χ).1 h2).symm
      refine pext h2 (AddMonoidHom.ext fun (x : B ⊗[A] L) => ?_)
      induction x with
      | zero => simp
      | tmul b l =>
        subst h3
        have h4 : χ.top (b • (1 : B) ⊗ₜ[A] l) = _ := χ.smul b _
        rwa [TensorProduct.smul_tmul', smul_eq_mul, mul_one, h2] at h4
      | add x y hx hy => simp only [map_add, hx, hy]
end lift

theorem OMA.solution : type_of% @OMA.S_mo_480672.main := by
  refine ⟨fun p P h1 h2 => ⟨fun x b f => ?_, all_cocart, fun b x y φ => ?_⟩,
    fun n => ⟨fun ⟨A, L, m⟩ _ B f => ?_, fun ⟨A, L, m⟩ ⟨B, L', m'⟩ φ hφ hx => ?_⟩,
    fun n => ⟨⟨XX n, fun _ => .refl _, fun _ _ _ _ => rfl⟩, fun A _ L L' _ _ _ _ f f' hf hf' =>
      ⟨good_range hf, ⟨fun h => ?_, fun ⟨e, he⟩ => ?_⟩, fun e e' h h' => LinearEquiv.ext fun l => good_inj hf' ((h l).trans (h' l).symm)⟩⟩⟩
  · obtain ⟨y, φ, hφ⟩ := h1 x.obj x.prop b f
    change p.obj x.obj ⟶ b at f
    obtain rfl := IsHomLift.codomain_eq p f φ
    obtain rfl := (lift_iff f φ).1 hφ.1
    let Φ : x ⟶ ⟨y, h2 _ _ φ hφ x.prop⟩ := ⟨φ, hφ⟩
    exact ⟨_, Φ, all_cocart _ _ Φ⟩
  · have := φ.2
    have : IsIso ((Core.proj p P).map φ.1) := by rw [IsHomLift.fac' (Core.proj p P) (𝟙 b) φ.1]; infer_instance
    have := all_cocart _ _ φ.1
    have := Functor.IsStronglyCocartesian.isIso_of_base_isIso (Core.proj p P) ((Core.proj p P).map φ.1) φ.1
    exact ⟨⟨inv φ.1, inferInstance⟩, Subtype.ext (IsIso.hom_inv_id φ.1), Subtype.ext (IsIso.inv_hom_id φ.1)⟩
  · change A ⟶ B at f
    letI := f.hom.toAlgebra
    exact ⟨_, _, bcH_cocart A B L m⟩
  · letI := φ.base.hom.toAlgebra
    have : (Pair.proj n).IsStronglyCocartesian ((Pair.proj n).map φ) (bcH A B L m) := bcH_cocart A B L m
    let e := Functor.IsCocartesian.codomainUniqueUpToIso (Pair.proj n) ((Pair.proj n).map φ) (bcH A B L m) φ
    have he : (Pair.proj n).IsHomLift (𝟙 B) e.hom := Functor.IsCocartesian.map_isHomLift (Pair.proj n) ((Pair.proj n).map φ) (bcH A B L m) φ
    have h4 : 𝟙 B = e.hom.base := (lift_iff _ _).1 he
    have h3 : ∀ b : B, e.hom.base.hom b = b := fun b => by rw [← h4]; rfl
    let E : B ⊗[A] L ≃ₗ[B] L' :=
      { e.hom.top with
        map_smul' := fun b x => (e.hom.smul b x).trans (congrArg (· • e.hom.top x) (h3 b))
        invFun := e.inv.top
        left_inv := fun x => congrArg (Pair.Hom.top · x) e.hom_inv_id
        right_inv := fun x => congrArg (Pair.Hom.top · x) e.inv_hom_id }
    exact good_equiv E (fun x => funext fun i => (e.hom.comm x i).trans (h3 _)) (bc_good B hx)
  · exact ⟨(LinearEquiv.ofInjective f (good_inj hf)).trans ((LinearEquiv.ofEq _ _ h).trans (LinearEquiv.ofInjective f' (good_inj hf')).symm),
      fun l => by simp⟩
  · rw [show f = f' ∘ₗ e.toLinearMap from (LinearMap.ext he).symm, LinearEquiv.range_comp]
end
