import OMAStatements.S_mo_216330

open CategoryTheory HomologicalComplex
open OMA.S_mo_216330

namespace OMA.S_mo_216330

variable {R : Type} [CommRing R]
abbrev Ch (R : Type) [CommRing R] := CochainComplex (ModuleCat.{0} R) ℤ

lemma step_d (C : Ch R) (a : R) (i : ℤ) (x : C.X i) (y : C.X (i + 1)) :
    ((koszulStep C a).d i (i + 1)).hom (x, y) =
      ((C.d i (i + 1)).hom x + a • y, -(C.d (i + 1) (i + 1 + 1)).hom y) := by
  have h := CochainComplex.of_d (fun j : ℤ => ModuleCat.of R (C.X j × C.X (j + 1)))
    (fun j => ModuleCat.ofHom (koszulD C a j)) i
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (x, y)

lemma exact_iff (C : Ch R) (i : ℤ) :
    C.ExactAt (i + 1) ↔ ∀ x : C.X (i + 1), (C.d (i + 1) (i + 1 + 1)).hom x = 0 →
      ∃ y : C.X i, (C.d i (i + 1)).hom y = x := by
  rw [C.exactAt_iff' i (i + 1) (i + 1 + 1) ((ComplexShape.up ℤ).prev_eq' rfl)
    ((ComplexShape.up ℤ).next_eq' rfl), ShortComplex.moduleCat_exact_iff]
  rfl

/-- 在锥中先消去第二个坐标，再利用原复形的正合性。 -/
lemma step_exact (C : Ch R) (a : R) (i : ℤ) (h : C.ExactAt (i + 1))
    (reg : ∀ y : C.X (i + 1 + 1), (C.d (i + 1 + 1) (i + 1 + 1 + 1)).hom y = 0 →
      (∃ x : C.X (i + 1), (C.d (i + 1) (i + 1 + 1)).hom x = a • y) →
      ∃ z : C.X (i + 1), (C.d (i + 1) (i + 1 + 1)).hom z = y) :
    (koszulStep C a).ExactAt (i + 1) := by
  rw [exact_iff]
  rintro ⟨x, y⟩ hxy
  rw [step_d] at hxy
  have hx : (C.d (i + 1) (i + 1 + 1)).hom x + a • y = 0 := congrArg Prod.fst hxy
  have hy : -(C.d (i + 1 + 1) (i + 1 + 1 + 1)).hom y = 0 := congrArg Prod.snd hxy
  obtain ⟨z, hz⟩ := reg y (neg_eq_zero.mp hy) ⟨-x, by
    rw [map_neg, eq_neg_of_add_eq_zero_left hx, neg_neg]⟩
  obtain ⟨u, hu⟩ := (exact_iff C i).mp h (x + a • z) (by
    rw [map_add, map_smul, hz, hx])
  refine ⟨(u, -z), ?_⟩
  rw [step_d, hu, map_neg, hz, neg_neg, smul_neg, add_neg_cancel_right]

lemma tensor_acyclic (rs : List R) (C : Ch R) (h : C.Acyclic) :
    (koszulTensor rs C).Acyclic := by
  induction rs generalizing C with
  | nil => exact h
  | cons a rs ih =>
    apply ih (koszulStep C a)
    intro j
    obtain ⟨i, rfl⟩ : ∃ i : ℤ, j = i + 1 := ⟨j - 1, by omega⟩
    apply step_exact C a i (h _)
    exact fun y hy _ => (exact_iff C (i + 1)).mp (h _) y hy

noncomputable abbrev stalk (M : ModuleCat.{0} R) : Ch R :=
  (single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj M

noncomputable abbrev K (rs : List R) : Ch R :=
  koszulTensor rs (stalk (ModuleCat.of R R))

lemma K_append (rs : List R) (a : R) : K (rs ++ [a]) = koszulStep (K rs) a := by
  simp only [K, koszulTensor, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma size_bound (rs : List R) (i : ℤ) :
    Module.Free R ((K rs).X i) ∧ Module.Finite R ((K rs).X i) ∧
      (i < -(rs.length : ℤ) ∨ 0 < i → Subsingleton ((K rs).X i)) := by
  induction rs using List.reverseRecOn generalizing i with
  | nil =>
    change Module.Free R ((stalk (ModuleCat.of R R)).X i) ∧
      Module.Finite R ((stalk (ModuleCat.of R R)).X i) ∧
      (i < -(([] : List R).length : ℤ) ∨ 0 < i → Subsingleton ((stalk (ModuleCat.of R R)).X i))
    by_cases hi : i = 0
    · subst i
      unfold stalk
      rw [single_obj_X_self]
      exact ⟨inferInstance, inferInstance, by simp⟩
    · have : Subsingleton ((stalk (ModuleCat.of R R)).X i) :=
        ModuleCat.isZero_iff_subsingleton.mp (isZero_single_obj_X _ _ _ _ hi)
      exact ⟨inferInstance, inferInstance, fun _ => inferInstance⟩
  | append_singleton rs a ih =>
    rw [K_append]
    obtain ⟨f, g, b⟩ := ih i
    obtain ⟨f', g', b'⟩ := ih (i + 1)
    change Module.Free R ((K rs).X i × (K rs).X (i + 1)) ∧
      Module.Finite R ((K rs).X i × (K rs).X (i + 1)) ∧
      (i < -((rs ++ [a]).length : ℤ) ∨ 0 < i →
        Subsingleton ((K rs).X i × (K rs).X (i + 1)))
    refine ⟨inferInstance, inferInstance, fun hi => ?_⟩
    simp only [List.length_append, List.length_singleton] at hi
    have := b (by omega)
    have := b' (by omega)
    infer_instance

/-- 记录零次项的坐标和边界理想。 -/
def Presents (C : Ch R) (I : Ideal R) : Prop :=
  ∃ e : C.X 0 ≃ₗ[R] R, ∀ x : C.X 0,
    e x ∈ I ↔ ∃ u : C.X (-1), (C.d (-1) 0).hom u = x

lemma presents_step (C : Ch R) (I : Ideal R) (a : R) (h : Presents C I)
    (ht : Subsingleton (C.X 1)) : Presents (koszulStep C a) (I ⊔ Ideal.span {a}) := by
  obtain ⟨e, he⟩ := h
  let _ : Unique (C.X 1) := uniqueOfSubsingleton 0
  let p : (C.X 0 × C.X 1) ≃ₗ[R] R := LinearEquiv.prodUnique.trans e
  have d (u : C.X (-1)) (v : C.X 0) :
      ((koszulStep C a).d (-1) 0).hom (u, v) =
        ((C.d (-1) 0).hom u + a • v, -(C.d 0 1).hom v) :=
    step_d C a (-1) u v
  refine ⟨p, ?_⟩
  rintro ⟨x, t⟩
  change e x ∈ I ⊔ Ideal.span {a} ↔
    ∃ z : C.X (-1) × C.X 0, ((koszulStep C a).d (-1) 0).hom z = (x, t)
  rw [sup_comm, Ideal.mem_span_singleton_sup]
  constructor
  · rintro ⟨r, b, hb, hr⟩
    obtain ⟨v, rfl⟩ := e.surjective r
    obtain ⟨w, rfl⟩ := e.surjective b
    obtain ⟨u, hu⟩ := (he w).mp hb
    refine ⟨(u, v), ?_⟩
    rw [d, hu]
    apply Prod.ext _ (Subsingleton.elim _ _)
    change w + a • v = x
    apply e.injective
    rw [map_add, map_smul, smul_eq_mul, add_comm, mul_comm a, hr]
  · rintro ⟨⟨u, v⟩, huv⟩
    rw [d] at huv
    have hx : (C.d (-1) 0).hom u + a • v = x := congrArg Prod.fst huv
    refine ⟨e v, e ((C.d (-1) 0).hom u), (he _).mpr ⟨u, rfl⟩, ?_⟩
    rw [← hx, map_add, map_smul, smul_eq_mul, mul_comm a, add_comm]

lemma presents_K (rs : List R) : Presents (K rs) (Ideal.ofList rs) := by
  induction rs using List.reverseRecOn with
  | nil =>
    rw [Ideal.ofList_nil]
    change Presents (stalk (ModuleCat.of R R)) ⊥
    let e : (stalk (ModuleCat.of R R)).X 0 ≃ₗ[R] R :=
      (singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of R R)).toLinearEquiv
    refine ⟨e, fun x => ?_⟩
    rw [Submodule.mem_bot, map_eq_zero_iff e e.injective]
    constructor
    · rintro rfl
      exact ⟨0, map_zero _⟩
    · rintro ⟨u, hu⟩
      exact hu.symm
  | append_singleton rs a ih =>
    rw [K_append, Ideal.ofList_append, Ideal.ofList_singleton]
    exact presents_step _ _ a ih ((size_bound rs 1).2.2 (Or.inr (by decide)))

open RingTheory.Sequence

/-- 添加正则元时，零次上同调上的单射性消去可能出现的 -1 次上同调。 -/
lemma K_exact (rs : List R) (hr : IsWeaklyRegular R rs) (j : ℤ) (hj : j ≠ 0) :
    (K rs).ExactAt j := by
  induction rs using List.reverseRecOn generalizing j with
  | nil => exact exactAt_single_obj (ComplexShape.up ℤ) 0 (ModuleCat.of R R) j hj
  | append_singleton rs a ih =>
    rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff] at hr
    obtain ⟨hr, ha⟩ := hr
    rw [Ideal.smul_eq_mul, Ideal.mul_top] at ha
    rw [K_append]
    obtain ⟨i, rfl⟩ : ∃ i : ℤ, j = i + 1 := ⟨j - 1, by omega⟩
    apply step_exact (K rs) a i (ih hr _ hj)
    by_cases hz : i + 1 + 1 = 0
    · have hi : i = -2 := by omega
      subst i
      obtain ⟨e, he⟩ := presents_K rs
      intro y _ hy
      apply (he y).mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply ha.right_eq_zero_of_smul
      change a • (Ideal.ofList rs).mkQ (e y) = 0
      rw [← map_smul, ← map_smul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((he _).mpr hy)
    · exact fun y hy _ => (exact_iff (K rs) (i + 1)).mp (ih hr _ hz) y hy

lemma augmentation (C : Ch R) (I : Ideal R) (h : Presents C I)
    (ht : Subsingleton (C.X 1)) (hex : ∀ i : ℤ, i ≠ 0 → C.ExactAt i) :
    ∃ π : C ⟶ stalk (ModuleCat.of R (R ⧸ I)),
      QuasiIso π ∧ ∃ e : C.X 0 ≃ₗ[R] R, ∀ x : C.X 0,
        (singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of R (R ⧸ I))).hom (π.f 0 x) =
          Ideal.Quotient.mk I (e x) := by
  obtain ⟨e, he⟩ := h
  let M := ModuleCat.of R (R ⧸ I)
  let f : C.X 0 ⟶ M := ModuleCat.ofHom (I.mkQ.comp e.toLinearMap)
  have hf : ∀ i : ℤ, (ComplexShape.up ℤ).Rel i 0 → C.d i 0 ≫ f = 0 := by
    intro i hi
    change i + 1 = 0 at hi
    have : i = -1 := by omega
    subst i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro u
    change Ideal.Quotient.mk I (e ((C.d (-1) 0).hom u)) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((he _).mpr ⟨u, rfl⟩)
  let π : C ⟶ stalk M := mkHomToSingle f hf
  let s := singleObjXSelf (ComplexShape.up ℤ) 0 M
  have hπ (x : C.X 0) : s.hom (π.f 0 x) = Ideal.Quotient.mk I (e x) := by
    unfold π s
    rw [mkHomToSingle_f, ModuleCat.comp_apply, ModuleCat.hom_inv_apply]
    rfl
  refine ⟨π, ?_, e, hπ⟩
  rw [quasiIso_iff]
  intro i
  by_cases hi : i = 0
  · subst i
    have h₁ : C.d 0 1 = 0 :=
      (ModuleCat.isZero_iff_subsingleton.mpr ht).eq_of_tgt _ _
    rw [quasiIsoAt_iff' π (-1) 0 1
      ((ComplexShape.up ℤ).prev_eq' (ComplexShape.up_mk (-1) 0 (by decide)))
      ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk 0 1 (by decide)))]
    let α := (shortComplexFunctor' (ModuleCat.{0} R) (ComplexShape.up ℤ) (-1) 0 1).map π
    apply (ShortComplex.quasiIso_iff_of_zeros' α h₁ rfl rfl).mpr
    constructor
    · rw [ShortComplex.moduleCat_exact_iff]
      change ∀ x : C.X 0, π.f 0 x = 0 → ∃ u : C.X (-1), (C.d (-1) 0).hom u = x
      intro x hx
      apply (he x).mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [← hπ x, hx]
      exact map_zero s.hom.hom
    · change Epi (π.f 0)
      rw [ModuleCat.epi_iff_surjective]
      intro y
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (s.hom y : R ⧸ I)
      obtain ⟨x, rfl⟩ := e.surjective r
      exact ⟨x, s.toLinearEquiv.injective ((hπ x).trans hr)⟩
  · exact (quasiIsoAt_iff_exactAt π i (hex i hi)).mpr
      (exactAt_single_obj (ComplexShape.up ℤ) 0 M i hi)

end OMA.S_mo_216330

theorem OMA.solution : type_of% @OMA.S_mo_216330.main := by
  intro R inst rs
  refine ⟨tensor_acyclic rs, size_bound rs, fun hr => ?_⟩
  exact augmentation (K rs) (Ideal.ofList rs) (presents_K rs)
    ((size_bound rs 1).2.2 (Or.inr (by decide))) (K_exact rs hr)
