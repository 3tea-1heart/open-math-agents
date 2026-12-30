import OMAStatements.S_mo_307279_c2

open AlgebraicGeometry CategoryTheory Limits

namespace OMA.P_mo_307279_c2

lemma summand_of_split {C : Type*} [Category C] [Abelian C] {X Y : C} (i : X ⟶ Y) (r : Y ⟶ X)
    (h : i ≫ r = 𝟙 X) : ∃ N : C, Nonempty (Y ≅ X ⊞ N) := by
  have : IsSplitMono i := ⟨⟨⟨r, h⟩⟩⟩
  exact ⟨cokernel i, ⟨biprod.uniqueUpToIso _ _
    (isBilimitBinaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel i))⟩⟩

/-- The structure sheaf as a module. -/
noncomputable abbrev OO (X : Scheme.{0}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- The global sections of a sheaf of modules on `Spec A`, as an `A`-module. -/
noncomputable def glob {A : CommRingCat.{0}} (M : (Spec A).Modules) : ModuleCat A :=
  (modulesSpecToSheaf.obj M).presheaf.obj (.op ⊤)

/-- A retract on global sections gives a direct summand. -/
lemma summand_of_glob {A : CommRingCat.{0}} (M : (Spec A).Modules) [IsIso M.fromTildeΓ]
    (i : ModuleCat.of A A ⟶ glob M) (r : glob M ⟶ ModuleCat.of A A) (hir : i ≫ r = 𝟙 _) :
    ∃ N : (Spec A).Modules, Nonempty (M ≅ OO (Spec A) ⊞ N) := by
  let t : tilde (ModuleCat.of A A) ≅ OO (Spec A) := tildeSelf
  let c : tilde (glob M) ≅ M := (asIso M.fromTildeΓ :)
  refine summand_of_split (C := (Spec A).Modules) (t.inv ≫ tilde.map i ≫ c.hom)
    (c.inv ≫ tilde.map r ≫ t.hom) ?_
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← tilde.map_comp_assoc, hir, tilde.map_id, Category.id_comp, Iso.inv_hom_id]

section
variable {A B : CommRingCat.{0}} (φ : A ⟶ B)

/-- The pushforward of the structure sheaf along `Spec B → Spec A`. -/
noncomputable abbrev push : (Spec A).Modules :=
  (Scheme.Modules.pushforward (Spec.map φ)).obj (OO (Spec B))

/-- Global sections of the pushforward are global functions on `Spec B`. -/
noncomputable def toFun (x : glob (push φ)) : Γ(Spec B, ⊤) := x

/-- The global function one. -/
noncomputable def one : glob (push φ) := (1 : Γ(Spec B, ⊤))

lemma toFun_add (x y : glob (push φ)) : toFun φ (x + y) = toFun φ x + toFun φ y := rfl

lemma toFun_smul (a : A) (x : glob (push φ)) :
    toFun φ (a • x) = (Scheme.ΓSpecIso B).inv.hom (φ.hom a) * toFun φ x := by
  have h2 : (Spec.map φ).appTop.hom ((Scheme.ΓSpecIso A).inv.hom a) =
      (Scheme.ΓSpecIso B).inv.hom (φ.hom a) :=
    congr($(Scheme.ΓSpecIso_inv_naturality φ).hom a).symm
  have h5 : toFun φ (a • x) = (Spec.map φ).appTop.hom
      (((Spec A).presheaf.map (𝟙 (Opposite.op (⊤ : (Spec A).Opens)))).hom
      ((Scheme.ΓSpecIso A).inv.hom a)) * toFun φ x := rfl
  rw [h5, CategoryTheory.Functor.map_id, CommRingCat.hom_id, RingHom.id_apply, h2]

end

/-- An `A`-linear retraction of `A → B` splits `𝒪` off the pushforward along `Spec B → Spec A`. -/
lemma split_of_retraction {A B : CommRingCat.{0}} (φ : A ⟶ B)
    (ρ : B →+ A) (hρ : ∀ a b, ρ (φ.hom a * b) = a * ρ b) (h1 : ρ 1 = 1) :
    ∃ N : (Spec A).Modules, Nonempty (push φ ≅ OO (Spec A) ⊞ N) := by
  have : IsIso (OO (Spec B)).fromTildeΓ :=
    inferInstanceAs (IsIso (Scheme.Modules.fromTildeΓ (SheafOfModules.unit (Spec B).ringCatSheaf)))
  have : IsIso (push φ).fromTildeΓ := isIso_fromTildeΓ_pushforward φ (OO (Spec B))
  let r : glob (push φ) →ₗ[A] A :=
    { toFun := fun x => ρ ((Scheme.ΓSpecIso B).hom.hom (toFun φ x))
      map_add' := fun x y => by rw [toFun_add, map_add, map_add]
      map_smul' := fun a x => by
        have h4 : (Scheme.ΓSpecIso B).hom.hom ((Scheme.ΓSpecIso B).inv.hom (φ.hom a)) = φ.hom a :=
          congr($((Scheme.ΓSpecIso B).inv_hom_id).hom (φ.hom a))
        rw [toFun_smul, map_mul, h4, hρ, RingHom.id_apply, smul_eq_mul] }
  have hr : r (one φ) = 1 := by
    have : (Scheme.ΓSpecIso B).hom.hom (toFun φ (one φ)) = 1 := map_one (Scheme.ΓSpecIso B).hom.hom
    change ρ ((Scheme.ΓSpecIso B).hom.hom (toFun φ (one φ))) = 1
    rw [this, h1]
  let i : A →ₗ[A] glob (push φ) := LinearMap.toSpanSingleton A (glob (push φ)) (one φ)
  refine summand_of_glob (push φ) (ModuleCat.ofHom (Y := glob (push φ)) i)
    (ModuleCat.ofHom (X := glob (push φ)) r) ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change r ((1 : A) • one φ) = 1
  rw [one_smul, hr]

/-- The Reynolds operator. -/
lemma exists_reynolds (G R : Type) [Group G] [Finite G] [CommRing R] [Algebra ℂ R]
    [MulSemiringAction G R] [SMulCommClass G ℂ R] :
    ∃ ρ : R →ₗ[FixedPoints.subalgebra ℂ R G] FixedPoints.subalgebra ℂ R G, ρ 1 = 1 := by
  classical
  have := Fintype.ofFinite G
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨{ toFun := fun x => ⟨(Fintype.card G : ℂ)⁻¹ • ∑ g : G, g • x, ?_⟩
            map_add' := ?_
            map_smul' := ?_ }, ?_⟩
  · intro h
    rw [smul_comm, Finset.smul_sum]
    congr 1
    simp_rw [← mul_smul]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun _ => rfl)
  · intro x y
    ext
    simp [Finset.sum_add_distrib]
  · intro a x
    ext
    have : ∀ g : G, g • ((a : R) * x) = a * g • x := fun g => by
      rw [smul_mul', a.2 g]
    simp [Algebra.smul_def, this, ← Finset.mul_sum, mul_left_comm]
  · ext
    simp [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hc]

end OMA.P_mo_307279_c2

theorem OMA.solution : type_of% @OMA.S_mo_307279_c2.main := by
  intro G _ _ _ _
  obtain ⟨ρ, h⟩ := OMA.P_mo_307279_c2.exists_reynolds G OMA.S_mo_307279_c2.Poly
  exact OMA.P_mo_307279_c2.split_of_retraction (CommRingCat.ofHom (algebraMap
    (FixedPoints.subalgebra ℂ OMA.S_mo_307279_c2.Poly G) OMA.S_mo_307279_c2.Poly)) ρ.toAddMonoidHom
    (fun a b => by
      have := ρ.map_smul a b
      rwa [Algebra.smul_def, smul_eq_mul] at this) h
