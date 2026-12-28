import OMAStatements.S_mo_306899

section

open OMA.S_mo_306899

variable {G : Type} [Group G]

private lemma artin_ext {A B : ArtinRep G} {f g : ArtinHom A B}
    (h : ∀ v, f.toLinearMap v = g.toLinearMap v) : f = g := by
  cases f; cases g
  congr
  exact LinearMap.ext h

private abbrev Idx (A : ArtinTate G) (n : ℕ) :=
  {i : Fin A.summands.length // (A.summands.get i).2 = n}

private abbrev F_obj (A : ArtinTate G) : GradedRep G where
  deg n :=
    { V := ∀ i : Idx A n, (A.summands.get i.1).1.V
      addCommGroup := inferInstance
      module := inferInstance
      ρ :=
        { toFun := fun g => LinearMap.pi fun i => (A.summands.get i.1).1.ρ g ∘ₗ LinearMap.proj i
          map_one' := by ext; simp
          map_mul' := fun _ _ => by ext; simp } }
  finiteSupport := ⟨Finset.univ.sup (fun i => (A.summands.get i).2) + 1, fun n hn =>
    ⟨fun _ _ => funext fun ⟨i, hi⟩ => by
      have := Finset.le_sup (f := fun i => (A.summands.get i).2) (Finset.mem_univ i)
      omega⟩⟩

private noncomputable def F_map {A B : ArtinTate G} (f : ArtinTateHom A B) :
    GradedHom (F_obj A) (F_obj B) where
  hom _ := ⟨LinearMap.pi fun j => LinearMap.lsum ℚ _ ℚ fun i => (f.entry i.1 j.1).toLinearMap,
    fun g v => funext fun j => by simp [F_obj, ArtinHom.comm]⟩

private lemma F_bij (A B : ArtinTate G) : Function.Bijective (@F_map G _ A B) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun φ => ⟨fun i j =>
    if h : (A.summands.get i).2 = (B.summands.get j).2 then
      ⟨LinearMap.proj (R := ℚ) (⟨j, h.symm⟩ : Idx B _) ∘ₗ (φ.hom (A.summands.get i).2).toLinearMap ∘ₗ
        LinearMap.single ℚ (fun k : Idx A (A.summands.get i).2 => (A.summands.get k.1).1.V) ⟨i, rfl⟩,
        fun g x => by
          have := Pi.single_op (fun k : Idx A (A.summands.get i).2 => (A.summands.get k.1).1.ρ g)
            (fun _ => map_zero _) ⟨i, rfl⟩ x
          exact congrFun ((congrArg (φ.hom _).toLinearMap this).trans ((φ.hom _).comm g _)) _⟩
    else 0, fun _ _ h => dif_neg h⟩, fun f => ?_, fun φ => ?_⟩
  · cases f with
    | mk f hf =>
      dsimp only
      congr
      funext i j
      by_cases h : (A.summands.get i).2 = (B.summands.get j).2
      · rw [dif_pos h]
        exact artin_ext fun x => LinearMap.lsum_piSingle ..
      · rw [dif_neg h, hf i j h]
  · refine congrArg GradedHom.mk (funext fun n => artin_ext fun v => funext fun ⟨j, hj⟩ => ?_)
    conv_rhs => rw [← Finset.univ_sum_single v, map_sum, Finset.sum_apply]
    refine (LinearMap.sum_apply ..).trans (Finset.sum_congr rfl fun ⟨i, hi⟩ _ => ?_)
    subst hi
    exact congrArg (fun t : ArtinHom _ _ => t.toLinearMap (v ⟨i, rfl⟩)) (dif_pos hj.symm)

private noncomputable def G_obj (X : GradedRep G) : ArtinTate G :=
  ⟨(List.range X.finiteSupport.choose).map fun n => (X.deg n, n)⟩

private lemma counit (X : GradedRep G) (n : ℕ) :
    ∃ f : ArtinHom ((F_obj (G_obj X)).deg n) (X.deg n), Function.Bijective f.toLinearMap := by
  have key : ∀ j : Idx (G_obj X) n, j.1.1 = n := fun j => by
    have := j.2
    rw [List.get_eq_getElem] at this
    simpa [G_obj] using this
  have len : (G_obj X).summands.length = X.finiteSupport.choose := by simp [G_obj]
  by_cases h : n < X.finiteSupport.choose
  · let i : Idx (G_obj X) n := ⟨⟨n, len ▸ h⟩, by simp [G_obj]⟩
    have : Unique (Idx (G_obj X) n) := ⟨⟨i⟩, fun j => Subtype.ext (Fin.ext (key j))⟩
    rw [← show ((G_obj X).summands.get i.1).1 = X.deg n by simp [i, G_obj]]
    exact ⟨⟨LinearMap.proj i, fun _ _ => rfl⟩, fun _ _ h => funext fun j => Subsingleton.elim i j ▸ h,
      fun y => ⟨Pi.single i y, Pi.single_eq_same ..⟩⟩
  · have := X.finiteSupport.choose_spec n (le_of_not_gt h)
    have : IsEmpty (Idx (G_obj X) n) := ⟨fun j => h (key j ▸ len ▸ j.1.2)⟩
    exact ⟨0, fun _ _ _ => funext isEmptyElim, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

private lemma exists_inv {A B : ArtinRep G} (f : ArtinHom A B) (h : Function.Bijective f.toLinearMap) :
    ∃ g : ArtinHom B A, (∀ v, f.toLinearMap (g.toLinearMap v) = v) ∧
      ∀ v, g.toLinearMap (f.toLinearMap v) = v := by
  let e := LinearEquiv.ofBijective f.toLinearMap h
  exact ⟨⟨e.symm, fun x v => e.symm_apply_eq.2
    ((f.comm x _).trans (congrArg _ (e.apply_symm_apply v))).symm⟩,
    e.apply_symm_apply, e.symm_apply_apply⟩

theorem OMA.solution : type_of% @OMA.S_mo_306899.main := by
  intro G _
  choose u hu using @counit G _
  choose w h1 h2 using fun X n => exists_inv (u X n) (hu X n)
  let G_map (X Y : GradedRep G) : GradedHom X Y ≃ ArtinTateHom (G_obj X) (G_obj Y) :=
    Equiv.trans
      { toFun := fun φ => ⟨fun n => (w Y n).comp ((φ.hom n).comp (u X n))⟩
        invFun := fun φ => ⟨fun n => (u Y n).comp ((φ.hom n).comp (w X n))⟩
        left_inv := fun _ => congrArg GradedHom.mk
          (funext fun _ => artin_ext fun _ => by simp [ArtinHom.comp, h1])
        right_inv := fun _ => congrArg GradedHom.mk
          (funext fun _ => artin_ext fun _ => by simp [ArtinHom.comp, h2]) }
      (Equiv.ofBijective _ (F_bij _ _)).symm
  exact ⟨F_obj, G_obj, F_map, G_map _ _, F_bij, fun X Y => (G_map X Y).bijective, fun X =>
    ⟨⟨u X⟩, ⟨w X⟩, fun n => artin_ext (h1 X n), fun n => artin_ext (h2 X n)⟩⟩

end
