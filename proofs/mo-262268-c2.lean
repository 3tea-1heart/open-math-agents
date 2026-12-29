import OMAStatements.S_mo_262268_c2

namespace OMA.P_mo_262268_c2

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory Opposite MonoidalCategory
open scoped MonObj LaurentPolynomial
open OMA.S_mo_262268_c2

universe u

variable {k : Type u} [Field k]

/-- structure map of global sections -/
noncomputable def str (T : Sch k) : k →+* Γ(T.left, ⊤) :=
  (T.hom.appTop.hom).comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

/-- pullback of functions -/
noncomputable def pb {T T' : Sch k} (f : T' ⟶ T) : Γ(T.left, ⊤) →+* Γ(T'.left, ⊤) :=
  f.left.appTop.hom

lemma pb_comp {T T' T'' : Sch k} (f : T' ⟶ T) (g : T'' ⟶ T') (a : Γ(T.left, ⊤)) :
    pb (g ≫ f) a = pb g (pb f a) := by
  unfold pb
  rw [Over.comp_left, Scheme.Hom.comp_appTop]
  rfl

lemma pb_id {T : Sch k} (a : Γ(T.left, ⊤)) : pb (𝟙 T) a = a := by
  simp [pb]

lemma pb_str {T T' : Sch k} (f : T' ⟶ T) : (pb f).comp (str T) = str T' := by
  ext a
  change f.left.appTop.hom (T.hom.appTop.hom _) = T'.hom.appTop.hom _
  rw [← Over.w f, Scheme.Hom.comp_appTop]
  rfl

lemma pb_str_apply {T T' : Sch k} (f : T' ⟶ T) (a : k) : pb f (str T a) = str T' a :=
  congr($(pb_str f) a)

section aff
variable (A : Type u) [CommRing A] [Algebra k A]

noncomputable abbrev aff : Sch k := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))

variable {A}

noncomputable def coordHom {T : Sch k} (f : T ⟶ aff (k := k) A) : A →+* Γ(T.left, ⊤) :=
  (pb f).comp (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom

lemma coordHom_comp {T T' : Sch k} (f : T ⟶ aff (k := k) A) (g : T' ⟶ T) :
    coordHom (g ≫ f) = (pb g).comp (coordHom f) := by
  ext a
  change pb (g ≫ f) _ = pb g (pb f _)
  rw [pb_comp]

lemma str_aff (a : k) : str (aff (k := k) A) a =
    (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom (algebraMap k A a) := by
  have := congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k A))) a)
  exact this.symm

lemma coordHom_algebraMap {T : Sch k} (f : T ⟶ aff (k := k) A) (a : k) :
    coordHom f (algebraMap k A a) = str T a := by
  rw [← pb_str_apply f, str_aff]; rfl

lemma coordHom_injective {T : Sch k} {f g : T ⟶ aff (k := k) A} (h : coordHom f = coordHom g) :
    f = g := by
  ext1
  have : IsAffine (aff (k := k) A).left := inferInstanceAs (IsAffine (Spec _))
  apply ext_of_isAffine
  ext a
  have := congr($h ((Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom a))
  simpa [coordHom, pb] using this

lemma coordHom_surjective {T : Sch k} (φ : A →+* Γ(T.left, ⊤))
    (h : ∀ a, φ (algebraMap k A a) = str T a) : ∃ f : T ⟶ aff (k := k) A, coordHom f = φ := by
  have h' : (φ.comp (algebraMap k A)) = str T := RingHom.ext h
  refine ⟨Over.homMk (T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) ?_, ?_⟩
  · have h2 : CommRingCat.ofHom (algebraMap k A) ≫ CommRingCat.ofHom φ =
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ T.hom.appTop := by
      ext a; exact h a
    dsimp
    rw [Category.assoc, ← Spec.map_comp, h2, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
    simp
  · ext a
    simp [coordHom, pb]

end aff

/-! ### the multiplicative group -/

variable (k) in
noncomputable abbrev Gm : Sch k := aff (k := k) k[T;T⁻¹]

lemma isUnit_T : IsUnit (LaurentPolynomial.T 1 : k[T;T⁻¹]) := LaurentPolynomial.isUnit_T 1

noncomputable def eG {T : Sch k} (f : T ⟶ Gm k) : (Γ(T.left, ⊤))ˣ :=
  Units.map (coordHom f).toMonoidHom isUnit_T.unit

lemma eG_val {T : Sch k} (f : T ⟶ Gm k) : (eG f : Γ(T.left, ⊤)) = coordHom f (LaurentPolynomial.T 1) :=
  rfl

lemma eG_comp {T T' : Sch k} (f : T ⟶ Gm k) (g : T' ⟶ T) :
    eG (g ≫ f) = Units.map (pb g).toMonoidHom (eG f) := by
  ext; simp [eG_val, coordHom_comp]

lemma eG_injective {T : Sch k} {f g : T ⟶ Gm k} (h : eG f = eG g) : f = g := by
  apply coordHom_injective
  refine IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial k)) ?_
  apply Polynomial.ringHom_ext
  · intro a
    have h1 := coordHom_algebraMap f a
    have h2 := coordHom_algebraMap g a
    simpa using h1.trans h2.symm
  · simpa [eG_val] using congr(($h).val)

lemma eG_surjective {T : Sch k} (u : (Γ(T.left, ⊤))ˣ) : ∃ f : T ⟶ Gm k, eG f = u := by
  obtain ⟨f, hf⟩ := coordHom_surjective (T := T) (LaurentPolynomial.eval₂ (str T) u) (by
    intro a; simp)
  exact ⟨f, by ext; simp [eG_val, hf]⟩

noncomputable def eGe (T : Sch k) : (T ⟶ Gm k) ≃ (Γ(T.left, ⊤))ˣ :=
  Equiv.ofBijective eG ⟨fun _ _ h => eG_injective h, eG_surjective⟩

noncomputable def GmF : (Sch k)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (Γ(T.unop.left, ⊤))ˣ
  map f := GrpCat.ofHom (Units.map (pb f.unop).toMonoidHom)
  map_id T := by ext u; simp [pb_id]
  map_comp f g := by ext u; simp [pb_comp]

noncomputable def GmRep : (GmF (k := k) ⋙ forget _).RepresentableBy (Gm k) where
  homEquiv {T} := eGe T
  homEquiv_comp f g := eG_comp g f

noncomputable instance : GrpObj (Gm k) := GrpObj.ofRepresentableBy _ _ GmRep

lemma eG_mul {T : Sch k} (f g : T ⟶ Gm k) : eG (f * g) = eG f * eG g := by
  have h : eG (μ[Gm k]) = eG (fst (Gm k) (Gm k)) * eG (snd (Gm k) (Gm k)) :=
    (eGe (k := k) _).apply_symm_apply _
  rw [Hom.mul_def, eG_comp, h, map_mul, ← eG_comp, ← eG_comp, lift_fst, lift_snd]

lemma eG_one {T : Sch k} : eG (1 : T ⟶ Gm k) = 1 := by
  have := eG_mul (1 : T ⟶ Gm k) 1
  simpa using this

/-! ### SL2 -/
variable (k) in
noncomputable def detI : Ideal (MvPolynomial (Fin 2 × Fin 2) k) :=
  Ideal.span {(MvPolynomial.X (0,0) * MvPolynomial.X (1,1) - MvPolynomial.X (0,1) * MvPolynomial.X (1,0) - 1)}

variable (k) in
abbrev SLA : Type u := MvPolynomial (Fin 2 × Fin 2) k ⧸ detI k

variable (k) in
noncomputable abbrev SL : Sch k := aff (k := k) (SLA k)

noncomputable def eX {T : Sch k} (f : T ⟶ SL k) : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤) :=
  Matrix.of fun i j => coordHom f (Ideal.Quotient.mk _ (MvPolynomial.X (i, j)))

lemma eX_comp {T T' : Sch k} (f : T ⟶ SL k) (g : T' ⟶ T) :
    eX (g ≫ f) = (eX f).map (pb g) := by
  ext i j; simp [eX, coordHom_comp]

lemma eX_det {T : Sch k} (f : T ⟶ SL k) : (eX f).det = 1 := by
  rw [Matrix.det_fin_two, ← sub_eq_zero]
  simp only [eX, Matrix.of_apply]
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_sub, ← map_sub,
    ← map_one (coordHom f), ← map_one (Ideal.Quotient.mk (detI k)), ← map_sub, ← map_sub]
  have h0 : (MvPolynomial.X (0,0) * MvPolynomial.X (1,1) - MvPolynomial.X (0,1) * MvPolynomial.X (1,0) - 1 :
    MvPolynomial (Fin 2 × Fin 2) k) ∈ detI k := Ideal.subset_span rfl
  rw [Ideal.Quotient.eq_zero_iff_mem.2 h0, map_zero]

lemma eX_injective {T : Sch k} {f g : T ⟶ SL k} (h : eX f = eX g) : f = g := by
  apply coordHom_injective
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    exact (coordHom_algebraMap f a).trans (coordHom_algebraMap g a).symm
  · rintro ⟨i, j⟩
    exact congr($h i j)

lemma eX_surjective {T : Sch k} (M : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) (hM : M.det = 1) :
    ∃ f : T ⟶ SL k, eX f = M := by
  obtain ⟨f, hf⟩ := coordHom_surjective (T := T) (A := SLA k)
    (Ideal.Quotient.lift (detI k) (MvPolynomial.eval₂Hom (str T) fun p => M p.1 p.2) (by
      intro a ha
      rw [← RingHom.mem_ker]
      revert a
      change detI k ≤ _
      rw [detI, Ideal.span_le, Set.singleton_subset_iff]
      rw [Matrix.det_fin_two] at hM
      simp [RingHom.mem_ker, hM])) (by
    intro a
    change (Ideal.Quotient.lift _ _ _) (Ideal.Quotient.mk _ (MvPolynomial.C a)) = _
    simp)
  exact ⟨f, by ext i j; simp [eX, hf]⟩

def tor {R : Type*} [CommRing R] (u : Rˣ) : Matrix (Fin 2) (Fin 2) R := !![(u : R), 0; 0, (↑u⁻¹ : R)]

lemma tor_det {R : Type*} [CommRing R] (u : Rˣ) : (tor u).det = 1 := by
  simp [tor, Matrix.det_fin_two]

lemma tor_mul {R : Type*} [CommRing R] (u v : Rˣ) : tor (u * v) = tor u * tor v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tor, Matrix.mul_apply, mul_comm]

lemma tor_one {R : Type*} [CommRing R] : tor (1 : Rˣ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tor]

lemma tor_map {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (u : Rˣ) :
    (tor u).map f = tor (Units.map f.toMonoidHom u) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tor, ← map_inv]

noncomputable def act : Gm k ⊗ SL k ⟶ SL k :=
  (eX_surjective (tor (eG (fst (Gm k) (SL k))) * eX (snd (Gm k) (SL k))) (by
    rw [Matrix.det_mul, tor_det, eX_det, one_mul])).choose

lemma eX_act : eX (act (k := k)) = tor (eG (fst (Gm k) (SL k))) * eX (snd (Gm k) (SL k)) :=
  (eX_surjective (tor (eG (fst (Gm k) (SL k))) * eX (snd (Gm k) (SL k))) (by
    rw [Matrix.det_mul, tor_det, eX_det, one_mul])).choose_spec

lemma eX_comp_act {T : Sch k} (f : T ⟶ Gm k ⊗ SL k) :
    eX (f ≫ act) = tor (eG (f ≫ fst _ _)) * eX (f ≫ snd _ _) := by
  rw [eX_comp, eX_act, Matrix.map_mul, tor_map, ← eG_comp, ← eX_comp]

noncomputable instance : ModObj (Gm k) (SL k) where
  smul := act
  one_smul := by
    apply eX_injective
    change eX ((η[Gm k] ▷ SL k) ≫ act) = eX (λ_ (SL k)).hom
    rw [eX_comp_act, whiskerRight_fst, whiskerRight_snd]
    have h : fst (𝟙_ (Sch k)) (SL k) ≫ η[Gm k] = 1 := by
      rw [Hom.one_def]; congr 1
    rw [h, eG_one, tor_one, one_mul, leftUnitor_hom]
  mul_smul := by
    apply eX_injective
    change eX ((μ[Gm k] ▷ SL k) ≫ act) = eX ((α_ (Gm k) (Gm k) (SL k)).hom ≫ (Gm k ◁ act) ≫ act)
    rw [eX_comp_act, ← Category.assoc, eX_comp_act, whiskerRight_fst, whiskerRight_snd,
      Category.assoc, Category.assoc, whiskerLeft_fst, whiskerLeft_snd, ← Category.assoc _ _ act,
      eX_comp_act, ← Matrix.mul_assoc, ← tor_mul, ← eG_mul]
    have h1 : fst (Gm k ⊗ Gm k) (SL k) ≫ μ[Gm k] =
        ((α_ (Gm k) (Gm k) (SL k)).hom ≫ fst (Gm k) (Gm k ⊗ SL k)) *
          (((α_ (Gm k) (Gm k) (SL k)).hom ≫ snd (Gm k) (Gm k ⊗ SL k)) ≫ fst (Gm k) (SL k)) := by
      rw [Hom.mul_def]
      congr 1
      ext1 <;> simp
    rw [h1]
    congr 2
    simp

lemma eX_smul {T : Sch k} (g : T ⟶ Gm k) (x : T ⟶ SL k) : eX (g • x) = tor (eG g) * eX x := by
  rw [Hom.smul_def]
  refine (eX_comp_act _).trans ?_
  simp

/-! ### freeness -/

lemma free_act {T : Sch k} {g g' : T ⟶ Gm k} {x : T ⟶ SL k} (h : g • x = g' • x) : g = g' := by
  have h1 := congr(eX $h)
  rw [eX_smul, eX_smul] at h1
  have h2 : tor (eG g) = tor (eG g') := by
    have := congr($h1 * (eX x).adjugate)
    simpa [Matrix.mul_assoc, Matrix.mul_adjugate, eX_det] using this
  apply eG_injective
  ext
  simpa [tor] using congr($h2 0 0)

/-! ### representability forces an equivariant map to `Gm` -/

lemma key (hF : (orbitFunctor (Gm k) (SL k)).IsRepresentable) :
    ∃ g : SL k ⟶ Gm k, ∀ (T : Sch k) (h : T ⟶ Gm k) (p : T ⟶ SL k),
      p ≫ g = ((h • p) ≫ g) * h := by
  obtain ⟨Z, ⟨r⟩⟩ := hF
  obtain ⟨s, hs⟩ := Quotient.exists_rep (r.homEquiv (𝟙 Z))
  let e : Quotient (orbitSetoid (Gm k) (SL k) (SL k)) := Quotient.mk _ (𝟙 _)
  let π : SL k ⟶ Z := r.homEquiv.symm e
  have hπ : r.homEquiv π = e := r.homEquiv.apply_symm_apply _
  have h1 : (Quotient.mk (orbitSetoid (Gm k) (SL k) (SL k)) (π ≫ s)) = e := by
    rw [← hπ, r.homEquiv_eq, ← hs]
    rfl
  obtain ⟨g, hg⟩ := Quotient.exact h1
  refine ⟨g, fun T h p => ?_⟩
  have h2 : p ≫ π = (h • p) ≫ π := by
    apply r.homEquiv.injective
    rw [r.homEquiv_comp, r.homEquiv_comp, hπ]
    refine Quotient.sound (s := orbitSetoid (Gm k) (SL k) T) ?_
    refine ⟨h⁻¹, ?_⟩
    simp
  have h3 := congr($h2 ≫ s)
  rw [Category.assoc, Category.assoc, hg, ModObj.comp_smul, ModObj.comp_smul, Category.comp_id,
    Category.comp_id, ← mul_smul] at h3
  exact free_act h3

/-! ### functions on the affine line -/
variable (k) in
noncomputable abbrev pt : Sch k := Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable (k) in
noncomputable abbrev A1 : Sch k := aff (k := k) (Polynomial k)

lemma str_pt_bij : Function.Bijective (str (pt k)) := by
  have : str (pt k) = (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom := by
    ext a; simp [str]
  rw [this]
  exact (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.bijective

noncomputable def tt : Γ((A1 k).left, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv.hom Polynomial.X

noncomputable def ev (c : k) : pt k ⟶ A1 k :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c))) (by
    dsimp
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [← Spec.map_id]
    congr 1
    ext a; simp)

lemma ev_tt (c : k) : pb (ev c) tt = str (pt k) c := by
  have := congr($(Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (Polynomial.evalRingHom c))) Polynomial.X)
  have h2 : pb (ev c) tt = (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
      (Polynomial.eval c Polynomial.X) := this.symm
  rw [h2, Polynomial.eval_X]
  simp [str]

lemma unit_A1 (u : (Γ((A1 k).left, ⊤))ˣ) : ∃ a : k, (u : Γ((A1 k).left, ⊤)) = str (A1 k) a := by
  let e := (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).commRingCatIsoToRingEquiv
  obtain ⟨a, -, ha⟩ := Polynomial.isUnit_iff.1 (u.isUnit.map e)
  refine ⟨a, ?_⟩
  rw [str_aff]
  apply e.injective
  rw [← ha]
  exact (e.apply_symm_apply _).symm

/-- moving along an affine line does not change the value of a map to `Gm` -/
lemma line (g : SL k ⟶ Gm k) (P : Matrix (Fin 2) (Fin 2) Γ((A1 k).left, ⊤)) (hP : P.det = 1)
    (x y : pt k ⟶ SL k) (a b : k) (hx : eX x = P.map (pb (ev a))) (hy : eX y = P.map (pb (ev b))) :
    x ≫ g = y ≫ g := by
  obtain ⟨p, hp⟩ := eX_surjective P hP
  have h1 : x = ev a ≫ p := eX_injective (by rw [hx, eX_comp, hp])
  have h2 : y = ev b ≫ p := eX_injective (by rw [hy, eX_comp, hp])
  obtain ⟨c, hc⟩ := unit_A1 (eG (p ≫ g))
  apply eG_injective
  rw [h1, h2, Category.assoc, Category.assoc, eG_comp _ (ev a), eG_comp _ (ev b)]
  ext
  change pb (ev a) (eG (p ≫ g)).val = pb (ev b) (eG (p ≫ g)).val
  rw [hc, pb_str_apply, pb_str_apply]

noncomputable def stm (T : Sch k) (M : Matrix (Fin 2) (Fin 2) k) : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤) :=
  M.map (str T)

lemma line' (g : SL k ⟶ Gm k) (M N : Matrix (Fin 2) (Fin 2) k) (hM : M.det = 1)
    (hN : ∀ c : k, (1 + c • N).det = 1) (hN' : N 0 0 = 0 ∧ N 1 1 = 0 ∧ N 0 1 * N 1 0 = 0)
    (c : k) (x y : pt k ⟶ SL k) (hx : eX x = stm _ M) (hy : eX y = stm _ (M * (1 + c • N))) :
    x ≫ g = y ≫ g := by
  have hev (d : k) : (stm (A1 k) M * (1 + tt (k := k) • stm (A1 k) N)).map (pb (ev (k := k) d)) =
      stm _ (M * (1 + d • N)) := by
    have p1 (a : k) : pb (ev d) (str (A1 k) a) = str (pt k) a := pb_str_apply _ a
    have p2 : pb (ev d) tt = str (pt k) d := ev_tt d
    have p3 (i j : Fin 2) : pb (ev d) ((1 : Matrix (Fin 2) (Fin 2) Γ((A1 k).left, ⊤)) i j) =
        (1 : Matrix (Fin 2) (Fin 2) Γ((pt k).left, ⊤)) i j := by
      rw [Matrix.one_apply, Matrix.one_apply]; split_ifs
      · exact map_one _
      · exact map_zero _
    have p4 (i j : Fin 2) : str (pt k) ((1 : Matrix (Fin 2) (Fin 2) k) i j) =
        (1 : Matrix (Fin 2) (Fin 2) Γ((pt k).left, ⊤)) i j := by
      rw [Matrix.one_apply, Matrix.one_apply]; split_ifs
      · exact map_one _
      · exact map_zero _
    ext i j
    simp only [stm, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, map_add, map_mul, p1, p2, p3, p4]
  refine line g (stm _ M * (1 + tt (k := k) • stm _ N)) ?_ x y 0 c ?_ ?_
  · have h1 : (stm (A1 k) M).det = 1 := by
      rw [stm, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hM, map_one]
    have h3 := congr(str (A1 k) $(hN'.2.2))
    rw [map_mul, map_zero] at h3
    have h0 : 1 + tt (k := k) • stm (A1 k) N =
        !![1, tt (k := k) * str (A1 k) (N 0 1); tt (k := k) * str (A1 k) (N 1 0), 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [stm, hN'.1, hN'.2.1]
    rw [Matrix.det_mul, h1, one_mul, h0, Matrix.det_fin_two_of]
    linear_combination -(tt (k := k) * tt) * h3
  · rw [hx, hev]; simp
  · rw [hy, hev]

/-- the value of a map `SL₂ ⟶ Gm` is the same at `1` and at `diag(c, c⁻¹)` -/
lemma torus_const (g : SL k ⟶ Gm k) (c : k) (hc : c ≠ 0) (x y : pt k ⟶ SL k)
    (hx : eX x = 1) (hy : eX y = stm _ !![c, 0; 0, c⁻¹]) : x ≫ g = y ≫ g := by
  have step (N : Matrix (Fin 2) (Fin 2) k) (hN' : N 0 0 = 0 ∧ N 1 1 = 0 ∧ N 0 1 * N 1 0 = 0)
      (d : k) (M : Matrix (Fin 2) (Fin 2) k) (hM : M.det = 1)
      (z : pt k ⟶ SL k) (hz : eX z = stm _ M) (hzz : x ≫ g = z ≫ g) :
      (M * (1 + d • N)).det = 1 ∧ ∃ w : pt k ⟶ SL k, eX w = stm _ (M * (1 + d • N)) ∧ x ≫ g = w ≫ g := by
    have hN (e : k) : (1 + e • N).det = 1 := by
      have h0 : 1 + e • N = !![1, e * N 0 1; e * N 1 0, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hN'.1, hN'.2.1]
      rw [h0, Matrix.det_fin_two_of]
      linear_combination -(e * e) * hN'.2.2
    have h1 : (M * (1 + d • N)).det = 1 := by rw [Matrix.det_mul, hM, hN, one_mul]
    obtain ⟨w, hw⟩ := eX_surjective (T := pt k) (stm _ (M * (1 + d • N))) (by
      rw [stm, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h1, map_one])
    exact ⟨h1, w, hw, hzz.trans (line' g M N hM hN hN' d z w hz hw)⟩
  let U : Matrix (Fin 2) (Fin 2) k := !![0, 1; 0, 0]
  let L : Matrix (Fin 2) (Fin 2) k := !![0, 0; 1, 0]
  have hU : U 0 0 = 0 ∧ U 1 1 = 0 ∧ U 0 1 * U 1 0 = 0 := by simp [U]
  have hL : L 0 0 = 0 ∧ L 1 1 = 0 ∧ L 0 1 * L 1 0 = 0 := by simp [L]
  obtain ⟨d1, z1, e1, q1⟩ := step U hU c 1 (by simp) x (by rw [hx]; simp [stm]) rfl
  obtain ⟨d2, z2, e2, q2⟩ := step L hL (-c⁻¹) _ d1 z1 e1 q1
  obtain ⟨d3, z3, e3, q3⟩ := step U hU c _ d2 z2 e2 q2
  obtain ⟨d4, z4, e4, q4⟩ := step U hU (-1) _ d3 z3 e3 q3
  obtain ⟨d5, z5, e5, q5⟩ := step L hL 1 _ d4 z4 e4 q4
  obtain ⟨d6, z6, e6, q6⟩ := step U hU (-1) _ d5 z5 e5 q5
  have : z6 = y := by
    apply eX_injective
    rw [e6, hy]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, L, Matrix.mul_apply, Fin.sum_univ_two, hc]
  rw [q6, this]

lemma not_rep [Infinite k] : ¬ (orbitFunctor (Gm k) (SL k)).IsRepresentable := by
  intro hF
  obtain ⟨g, hg⟩ := key hF
  obtain ⟨c, hc⟩ := (Set.toFinite ({0, 1} : Set k)).exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
  obtain ⟨x, hx⟩ := eX_surjective (T := pt k) 1 (by simp)
  let u : (Γ((pt k).left, ⊤))ˣ := Units.map (str (pt k)).toMonoidHom (Units.mk0 c hc.1)
  obtain ⟨h, hh⟩ := eG_surjective (T := pt k) u
  have h1 := hg _ h x
  rw [← torus_const g c hc.1 x (h • x) hx (by
    rw [eX_smul, hx, hh, mul_one, ← tor_map]
    rfl)] at h1
  have h2 : h = 1 := by simpa using h1
  rw [h2, eG_one] at hh
  have h3 := congr(($hh).val)
  exact hc.2 (str_pt_bij.1 (by simpa [u] using h3.symm))

/-! ### `Gm` is reductive -/

lemma SL_ft : LocallyOfFiniteType (SL k).hom := by
  change LocallyOfFiniteType (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact (RingHom.finiteType_algebraMap).2 (inferInstanceAs (Algebra.FiniteType k (SLA k)))

lemma Gm_smooth : Smooth (Gm k).hom := by
  have h2 : Algebra.Smooth (Polynomial k) k[T;T⁻¹] :=
    Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial k)
  have h1 : IsScalarTower k (Polynomial k) k[T;T⁻¹] :=
    IsScalarTower.of_algebraMap_eq fun x => by simp
  have h0 : Algebra.Smooth k (Polynomial k) := ⟨inferInstance, inferInstance⟩
  have h3 : Algebra.Smooth k k[T;T⁻¹] := Algebra.Smooth.comp k (Polynomial k) _
  change Smooth (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact (RingHom.smooth_algebraMap).2 h3

lemma Gm_connected : ConnectedSpace (Gm k).left := by
  change ConnectedSpace (PrimeSpectrum k[T;T⁻¹])
  infer_instance

lemma Gm_reductive [IsAlgClosed k] : IsReductive (Gm k) where
  affine := inferInstanceAs (IsAffine (Spec _))
  smooth := Gm_smooth
  connected := Gm_connected
  radical H _ i _ hi _ hred _ huni := by
    have hft : LocallyOfFiniteType (Gm k).hom := by
      have := Gm_smooth (k := k)
      infer_instance
    have hHft : LocallyOfFiniteType H.hom := by
      rw [← Over.w i]; infer_instance
    let M : Matrix (Fin 1) (Fin 1) Γ(H.left, ⊤) := Matrix.of fun _ _ => (eG i).val
    have hpm {T : Sch k} (x : T ⟶ H) : pullMatrix M x = Matrix.of fun _ _ => (eG (x ≫ i)).val := by
      ext a b
      rw [eG_comp]; rfl
    have hM : IsRepresentation H M := by
      intro T
      constructor
      · rw [hpm, show (1 : T ⟶ H) ≫ i = 1 from (IsMonHom.monoidHom i T).map_one, eG_one]
        ext a b
        rw [Subsingleton.elim a b, Matrix.one_apply_eq]; rfl
      · intro x y
        rw [hpm, hpm, hpm, show (x * y) ≫ i = (x ≫ i) * (y ≫ i) from
          (IsMonHom.monoidHom i T).map_mul x y, eG_mul]
        ext a b; simp [Matrix.mul_apply]
    have hpts (h : pt k ⟶ H) : h ≫ i = 1 := by
      have h1 := huni 1 M hM h
      rw [hpm] at h1
      apply eG_injective
      rw [eG_one]
      ext
      obtain ⟨n, hn⟩ := h1
      have h2 : (Matrix.of fun _ _ => (eG (h ≫ i)).val : Matrix (Fin 1) (Fin 1) _) - 1 =
          Matrix.scalar (Fin 1) ((eG (h ≫ i)).val - 1) := by
        ext a b
        rw [Subsingleton.elim a b]; simp
      rw [h2, ← map_pow] at hn
      have h3 : ((eG (h ≫ i)).val - 1) ^ n = 0 := by simpa using congr($hn 0 0)
      obtain ⟨c, hc⟩ := str_pt_bij.2 ((eG (h ≫ i)).val - 1)
      rw [← hc, ← map_pow] at h3
      have h4 : c = 0 := eq_zero_of_pow_eq_zero (str_pt_bij.1 (h3.trans (map_zero _).symm))
      rw [h4, map_zero] at hc
      rw [Units.val_one]
      exact (sub_eq_zero.1 hc.symm)
    have hi1 : i = 1 := by
      ext1
      have hsep : IsSeparated (Gm k).hom := inferInstanceAs (IsSeparated (Spec.map _))
      have : LocallyOfFiniteType (i.left ≫ (Gm k).hom) := by rw [Over.w i]; exact hHft
      refine ext_of_apply_eq (K := k) (Gm k).hom Set.univ isOpen_univ.isLocallyClosed
        dense_univ ?_ ?_
      · intro x _ hx
        obtain ⟨⟨q, hq⟩, hqx⟩ := (pointEquivClosedPoint H.hom).surjective ⟨x, hx⟩
        have hqx' : q (IsLocalRing.closedPoint k) = x := congr(($hqx).1)
        let h : pt k ⟶ H := Over.homMk q hq
        have e1 : h ≫ i = h ≫ (1 : H ⟶ Gm k) :=
          (hpts h).trans (MonObj.comp_one h).symm
        have e2 : i.left (q (IsLocalRing.closedPoint k)) =
            (1 : H ⟶ Gm k).left (q (IsLocalRing.closedPoint k)) :=
          congr(($e1).left (IsLocalRing.closedPoint k))
        rwa [hqx'] at e2
      · rw [Over.w, Over.w]
    have hmono : Mono i := by
      have : Mono i.left := inferInstance
      exact Over.mono_of_mono_left i
    have h1 : (1 : H ⟶ H) = 𝟙 H := by
      rw [← cancel_mono i, show (1 : H ⟶ H) ≫ i = 1 from (IsMonHom.monoidHom i H).map_one,
        Category.id_comp, ← hi1]
    have hiso : IsIso (toUnit H) := ⟨η[H], by rw [← Hom.one_def, h1], toUnit_unique _ _⟩
    have h2 : IsIso ((Over.forget _).map (toUnit H)) := inferInstance
    have h3 : (Over.forget _).map (toUnit H) = H.hom := by
      have := Over.w (toUnit H)
      simp
    rwa [h3] at h2

end OMA.P_mo_262268_c2

open OMA.P_mo_262268_c2 OMA.S_mo_262268_c2 CategoryTheory AlgebraicGeometry in
open scoped MonObj in
theorem OMA.solution : type_of% @OMA.S_mo_262268_c2.main := by
  intro k _ _
  refine ⟨Gm k, SL k, inferInstance, inferInstance, Gm_reductive,
    inferInstanceAs (AlgebraicGeometry.IsAffine (AlgebraicGeometry.Spec _)), ?_, ?_, not_rep⟩
  · exact SL_ft
  · intro T g x h
    exact free_act (h.trans (one_smul _ x).symm)
