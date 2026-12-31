import OMAStatements.S_mo_332874_c2
namespace OMA.P_mo_332874_c2
open CategoryTheory OMA.S_mo_332874_c2
section modalg
variable {R A : Type} [Semiring R] (a : (A →₀ R) → A)

theorem alg_eq (_h1 : ∀ x, a (Finsupp.single x 1) = x)
    (h2 : ∀ F : (A →₀ R) →₀ R, a (F.mapDomain a) = a (F.sum fun f r => r • f)) :
    (∀ f g, a (Finsupp.single (a f) 1 + Finsupp.single (a g) 1) = a (f + g)) ∧
    (∀ (r : R) f, a (Finsupp.single (a f) r) = a (r • f)) := by
  constructor
  · intro f g
    have := h2 (Finsupp.single f 1 + Finsupp.single g 1)
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul])] at this
    simpa using this
  · intro r f
    have := h2 (Finsupp.single f r)
    rw [Finsupp.mapDomain_single, Finsupp.sum_single_index (by simp)] at this
    exact this

/-- the additive monoid of an algebra -/
noncomputable abbrev algAdd (h1 : ∀ x, a (Finsupp.single x 1) = x)
    (h2 : ∀ F : (A →₀ R) →₀ R, a (F.mapDomain a) = a (F.sum fun f r => r • f)) :
    AddCommMonoid A :=
  letI : Zero A := ⟨a 0⟩
  letI : Add A := ⟨fun x y => a (Finsupp.single x 1 + Finsupp.single y 1)⟩
  have h0 : (0 : A) = a 0 := rfl
  have hA : ∀ x y : A, x + y = a (Finsupp.single x 1 + Finsupp.single y 1) := fun _ _ => rfl
  have key : ∀ f g, a f + a g = a (f + g) := (alg_eq a h1 h2).1
  { add_assoc := fun x y z => by
      rw [← h1 x, ← h1 y, ← h1 z]; simp only [key, add_assoc]
    zero_add := fun x => by
      rw [← h1 x, h0]; simp only [key, zero_add]
    add_zero := fun x => by
      rw [← h1 x, h0]; simp only [key, add_zero]
    add_comm := fun x y => by
      rw [← h1 x, ← h1 y]; simp only [key, add_comm]
    nsmul := nsmulRec }

/-- the module of an algebra -/
noncomputable abbrev algMod (h1 : ∀ x, a (Finsupp.single x 1) = x)
    (h2 : ∀ F : (A →₀ R) →₀ R, a (F.mapDomain a) = a (F.sum fun f r => r • f)) :
    letI := algAdd a h1 h2
    Module R A :=
  letI := algAdd a h1 h2
  letI : SMul R A := ⟨fun r x => a (Finsupp.single x r)⟩
  have h0 : (0 : A) = a 0 := rfl
  have key : ∀ f g, a f + a g = a (f + g) := (alg_eq a h1 h2).1
  have ks : ∀ (r : R) f, r • a f = a (r • f) := (alg_eq a h1 h2).2
  { one_smul := fun x => by rw [← h1 x, ks, one_smul]
    mul_smul := fun r s x => by rw [← h1 x]; simp only [ks, mul_smul]
    smul_zero := fun r => by rw [h0, ks, smul_zero]
    smul_add := fun r x y => by rw [← h1 x, ← h1 y]; simp only [ks, key, smul_add]
    add_smul := fun r s x => by rw [← h1 x]; simp only [ks, key, add_smul]
    zero_smul := fun x => by rw [← h1 x, ks, zero_smul, h0] }

theorem alg_sum (h1 : ∀ x, a (Finsupp.single x 1) = x)
    (h2 : ∀ F : (A →₀ R) →₀ R, a (F.mapDomain a) = a (F.sum fun f r => r • f)) :
    letI := algAdd a h1 h2
    letI := algMod a h1 h2
    ∀ f : A →₀ R, (f.sum fun x r => r • x) = a f := by
  let _ := algAdd a h1 h2
  let _ := algMod a h1 h2
  let L : (A →₀ R) →ₗ[R] A :=
    { toFun := a
      map_add' := fun f g => ((alg_eq a h1 h2).1 f g).symm
      map_smul' := fun r f => ((alg_eq a h1 h2).2 r f).symm }
  intro f
  have : Finsupp.linearCombination R (id : A → A) = L := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    exact (Finsupp.linearCombination_single R 1 x).trans ((one_smul R x).trans (h1 x).symm)
  exact congrArg (fun T => T f) this
end modalg


theorem lin_of_sum {R A B : Type} [Semiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid B]
    [Module R B] (f : A → B)
    (h : ∀ v : A →₀ R, f (v.sum fun x r => r • x) = (v.mapDomain f).sum fun x r => r • x) :
    ∃ L : A →ₗ[R] B, ∀ x, L x = f x := by
  refine ⟨{ toFun := f, map_add' := fun x y => ?_, map_smul' := fun r x => ?_ }, fun _ => rfl⟩
  · have := h (Finsupp.single x 1 + Finsupp.single y 1)
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul]),
      Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul])] at this
    simpa using this
  · have := h (Finsupp.single x r)
    rw [Finsupp.mapDomain_single, Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp)] at this
    simpa using this

theorem C_unit (X : Type) (x : X) :
    (ModuleCat.adj.{0} ℂ).unit.app X x = (Finsupp.single x 1 : X →₀ ℂ) := by
  simp [ModuleCat.adj, ModuleCat.freeMk]
  try rfl
theorem C_counit (M : ModuleCat.{0} ℂ) (f : M →₀ ℂ) :
    (forget (ModuleCat.{0} ℂ)).map ((ModuleCat.adj.{0} ℂ).counit.app M) f = f.sum fun x r => r • x := by
  simp [ModuleCat.adj, ModuleCat.freeDesc]
  rfl

theorem monC : (Monad.comparison (ModuleCat.adj.{0} ℂ)).IsEquivalence where
  full := ⟨fun {M N} f => by
    let g : M → N := fun x => f.f x
    have h : ∀ v : M →₀ ℂ, g (v.sum fun x r => r • x) = (v.mapDomain g).sum fun x r => r • x := by
      intro v
      have h3 := congrArg (fun k => k v) f.h
      exact ((congrArg g (C_counit M v)).symm.trans h3.symm).trans (C_counit N (v.mapDomain g))
    obtain ⟨L, hL⟩ := lin_of_sum g h
    refine ⟨ModuleCat.ofHom L, ?_⟩
    ext x
    exact hL x⟩
  essSurj := ⟨fun X => by
    let a : (X.A →₀ ℂ) → X.A := fun f => X.a f
    have h1 : ∀ x, a (Finsupp.single x 1) = x := fun x =>
      (congrArg a (C_unit X.A x)).symm.trans (congrArg (fun k => k x) X.unit)
    have h2 : ∀ F : (X.A →₀ ℂ) →₀ ℂ, a (F.mapDomain a) = a (F.sum fun f r => r • f) := fun F =>
      ((congrArg a (C_counit ((ModuleCat.free ℂ).obj X.A) F)).symm.trans
        (congrArg (fun k => k F) X.assoc)).symm
    let _ := algAdd a h1 h2
    let _ := algMod a h1 h2
    let _ : AddCommGroup X.A := Module.addCommMonoidToAddCommGroup ℂ
    refine ⟨ModuleCat.of ℂ X.A, ⟨Monad.Algebra.isoMk (Iso.refl _) ?_⟩⟩
    ext f
    exact ((congrArg a (Finsupp.mapDomain_id (v := f))).trans (alg_sum a h1 h2 f).symm).trans (C_counit (ModuleCat.of ℂ X.A) f).symm⟩

theorem S_unit {R : Type} [Semiring R] (X : Type) (x : X) :
    (adj R).unit.app X x = (Finsupp.single x 1 : X →₀ R) := by
  simp [adj]
  try rfl
theorem S_counit {R : Type} [Semiring R] (M : SemimoduleCat.{0} R) (f : M →₀ R) :
    (underlying R).map ((adj R).counit.app M) f = f.sum fun x r => r • x := by
  simp [adj]
  rfl

theorem monS {R : Type} [Semiring R] : (Monad.comparison (adj R)).IsEquivalence where
  full := ⟨fun {M N} f => by
    let g : M → N := fun x => f.f x
    have h : ∀ v : M →₀ R, g (v.sum fun x r => r • x) = (v.mapDomain g).sum fun x r => r • x := by
      intro v
      have h3 := congrArg (fun k => k v) f.h
      exact ((congrArg g (S_counit M v)).symm.trans h3.symm).trans (S_counit N (v.mapDomain g))
    obtain ⟨L, hL⟩ := lin_of_sum g h
    refine ⟨SemimoduleCat.ofHom L, ?_⟩
    ext x
    exact hL x⟩
  essSurj := ⟨fun X => by
    let a : (X.A →₀ R) → X.A := fun f => X.a f
    have h1 : ∀ x, a (Finsupp.single x 1) = x := fun x =>
      (congrArg a (S_unit X.A x)).symm.trans (congrArg (fun k => k x) X.unit)
    have h2 : ∀ F : (X.A →₀ R) →₀ R, a (F.mapDomain a) = a (F.sum fun f r => r • f) := fun F =>
      ((congrArg a (S_counit ((free R).obj X.A) F)).symm.trans
        (congrArg (fun k => k F) X.assoc)).symm
    let _ := algAdd a h1 h2
    let _ := algMod a h1 h2

    refine ⟨SemimoduleCat.of R X.A, ⟨Monad.Algebra.isoMk (Iso.refl _) ?_⟩⟩
    ext f
    exact ((congrArg a (Finsupp.mapDomain_id (v := f))).trans (alg_sum a h1 h2 f).symm).trans (S_counit (SemimoduleCat.of R X.A) f).symm⟩
end OMA.P_mo_332874_c2
namespace OMA.P_mo_332874_c2
open CategoryTheory OMA.S_mo_332874_c2 MvPolynomial

section abstractLaw
variable {C : Type*} [Category C] (T S : C ⥤ C)
  (eT : ∀ X, X ⟶ T.obj X) (mT : ∀ X, T.obj (T.obj X) ⟶ T.obj X)
  (eS : ∀ X, X ⟶ S.obj X) (mS : ∀ X, S.obj (S.obj X) ⟶ S.obj X)
  (d : ∀ X, T.obj (S.obj X) ⟶ S.obj (T.obj X))

/-- composite multiplication -/
def mm (X : C) : S.obj (T.obj (S.obj (T.obj X))) ⟶ S.obj (T.obj X) :=
  S.map (d (T.obj X)) ≫ mS (T.obj (T.obj X)) ≫ S.map (mT X)

theorem re {X Y Z : C} {f g : X ⟶ Y} (h : f = g) (z : Y ⟶ Z) : f ≫ z = g ≫ z := by rw [h]

theorem mm_nat (Tn : ∀ {X Y : C} (f : X ⟶ Y), T.map (T.map f) ≫ mT Y = mT X ≫ T.map f)
    (Sn : ∀ {X Y : C} (f : X ⟶ Y), S.map (S.map f) ≫ mS Y = mS X ≫ S.map f)
    (dn : ∀ {X Y : C} (f : X ⟶ Y), T.map (S.map f) ≫ d Y = d X ≫ S.map (T.map f))
    {X Y : C} (f : X ⟶ Y) :
    S.map (T.map (S.map (T.map f))) ≫ mm T S mT mS d Y = mm T S mT mS d X ≫ S.map (T.map f) := by
  have Sn' : ∀ {X Y Z : C} (f : X ⟶ Y) (z : S.obj Y ⟶ Z),
      S.map (S.map f) ≫ mS Y ≫ z = mS X ≫ S.map f ≫ z := fun f z => by
    simpa only [Category.assoc] using re (Sn f) z
  unfold mm
  rw [← Category.assoc, ← S.map_comp, dn, S.map_comp]
  simp only [Category.assoc]
  rw [Sn', ← S.map_comp, Tn, S.map_comp]

theorem mm_assoc (Sn : ∀ {X Y : C} (f : X ⟶ Y), S.map (S.map f) ≫ mS Y = mS X ≫ S.map f)
    (dn : ∀ {X Y : C} (f : X ⟶ Y), T.map (S.map f) ≫ d Y = d X ≫ S.map (T.map f))
    (Ta : ∀ X, T.map (mT X) ≫ mT X = mT (T.obj X) ≫ mT X)
    (Sa : ∀ X, S.map (mS X) ≫ mS X = mS (S.obj X) ≫ mS X)
    (ml : ∀ X, mT (S.obj X) ≫ d X = T.map (d X) ≫ d (T.obj X) ≫ S.map (mT X))
    (mr : ∀ X, T.map (mS X) ≫ d X = d (S.obj X) ≫ S.map (d X) ≫ mS (T.obj X)) (X : C) :
    S.map (T.map (mm T S mT mS d X)) ≫ mm T S mT mS d X =
      mm T S mT mS d (S.obj (T.obj X)) ≫ mm T S mT mS d X := by
  have Sn' : ∀ {X Y Z : C} (f : X ⟶ Y) (z : S.obj Y ⟶ Z),
      S.map (S.map f) ≫ mS Y ≫ z = mS X ≫ S.map f ≫ z := fun f z => by
    simpa only [Category.assoc] using re (Sn f) z
  have dn' : ∀ {X Y Z : C} (f : X ⟶ Y) (z : S.obj (T.obj Y) ⟶ Z),
      T.map (S.map f) ≫ d Y ≫ z = d X ≫ S.map (T.map f) ≫ z := fun f z => by
    simpa only [Category.assoc] using re (dn f) z
  have Sa' : ∀ {X Z : C} (z : S.obj X ⟶ Z),
      S.map (mS X) ≫ mS X ≫ z = mS (S.obj X) ≫ mS X ≫ z := fun z => by
    simpa only [Category.assoc] using re (Sa _) z
  have mr' : ∀ {X Z : C} (z : S.obj (T.obj X) ⟶ Z),
      T.map (mS X) ≫ d X ≫ z = d (S.obj X) ≫ S.map (d X) ≫ mS (T.obj X) ≫ z := fun z => by
    simpa only [Category.assoc] using re (mr _) z
  have h1 : T.map (mm T S mT mS d X) ≫ d (T.obj X) =
      d (T.obj (S.obj (T.obj X))) ≫ S.map (T.map (d (T.obj X))) ≫ S.map (d (T.obj (T.obj X))) ≫
        mS _ ≫ S.map (T.map (mT X)) := by
    unfold mm
    simp only [T.map_comp, Category.assoc]
    rw [dn, mr', dn']
  have h2 : ∀ {Z : C} (z : S.obj (S.obj (T.obj (T.obj X))) ⟶ Z),
      S.map (mT (S.obj (T.obj X))) ≫ S.map (d (T.obj X)) ≫ z =
      S.map (T.map (d (T.obj X))) ≫ S.map (d (T.obj (T.obj X))) ≫
        S.map (S.map (mT (T.obj X))) ≫ z := fun z => by
    rw [← Category.assoc, ← S.map_comp, ml]
    simp only [S.map_comp, Category.assoc]
  have lhs : S.map (T.map (mm T S mT mS d X)) ≫ mm T S mT mS d X =
      S.map (T.map (mm T S mT mS d X) ≫ d (T.obj X)) ≫ mS (T.obj (T.obj X)) ≫ S.map (mT X) := by
    rw [S.map_comp, Category.assoc]
    rfl
  rw [lhs, h1]
  unfold mm
  simp only [S.map_comp, Category.assoc]
  rw [h2]
  simp only [Sn', Sa']
  rw [← S.map_comp, ← S.map_comp, Ta]

theorem mm_left (Se : ∀ {X Y : C} (f : X ⟶ Y), f ≫ eS Y = eS X ≫ S.map f)
    (Tl : ∀ X, eT (T.obj X) ≫ mT X = 𝟙 _) (Sl : ∀ X, eS (S.obj X) ≫ mS X = 𝟙 _)
    (ul : ∀ X, eT (S.obj X) ≫ d X = S.map (eT X)) (X : C) :
    (eT (S.obj (T.obj X)) ≫ eS _) ≫ mm T S mT mS d X = 𝟙 _ := by
  unfold mm
  have : eS (T.obj (S.obj (T.obj X))) ≫ S.map (d (T.obj X)) ≫ mS (T.obj (T.obj X)) ≫ S.map (mT X)
      = d (T.obj X) ≫ S.map (mT X) := by
    rw [← Category.assoc, ← Se, Category.assoc, ← Category.assoc (eS _), Sl, Category.id_comp]
  rw [Category.assoc, this, ← Category.assoc, ul, ← S.map_comp, Tl, S.map_id]

theorem mm_right (Tr : ∀ X, T.map (eT X) ≫ mT X = 𝟙 _) (Sr : ∀ X, S.map (eS X) ≫ mS X = 𝟙 _)
    (ur : ∀ X, T.map (eS X) ≫ d X = eS (T.obj X)) (X : C) :
    S.map (T.map (eT X ≫ eS (T.obj X))) ≫ mm T S mT mS d X = 𝟙 _ := by
  unfold mm
  rw [← Category.assoc, ← S.map_comp, T.map_comp, Category.assoc, ur, S.map_comp,
    Category.assoc, ← Category.assoc (S.map (eS _)), Sr, Category.id_comp, ← S.map_comp, Tr,
    S.map_id]
end abstractLaw

theorem composite {C : Type*} [Category C] {T S : Monad C} (l : DistributiveLaw T S) :
    l.MakesCompositeMonad := by
  let P : Monad C :=
    { toFunctor := T.toFunctor ⋙ S.toFunctor
      η := { app := fun X => T.η.app X ≫ S.η.app (T.obj X)
             naturality := fun X Y f => by
              have h1 : f ≫ T.η.app Y = T.η.app X ≫ T.map f := T.η.naturality f
              have h2 : T.map f ≫ S.η.app (T.obj Y) = S.η.app (T.obj X) ≫ S.map (T.map f) :=
                S.η.naturality (T.map f)
              exact (Category.assoc _ _ _).symm.trans ((re h1 _).trans
                ((Category.assoc _ _ _).trans ((congrArg (fun t => T.η.app X ≫ t) h2).trans
                  (Category.assoc _ _ _).symm))) }
      μ := { app := mm T.toFunctor S.toFunctor (fun X => T.μ.app X) (fun X => S.μ.app X)
                (fun X => l.law.app X)
             naturality := fun X Y f => mm_nat T.toFunctor S.toFunctor _ _ _
                (fun f => T.μ.naturality f) (fun f => S.μ.naturality f)
                (fun f => l.law.naturality f) f }
      assoc := mm_assoc T.toFunctor S.toFunctor _ _ _ (fun f => S.μ.naturality f)
                (fun f => l.law.naturality f) T.assoc S.assoc l.mul_left l.mul_right
      left_unit := mm_left T.toFunctor S.toFunctor (fun X => T.η.app X) _ (fun X => S.η.app X) _ _
                (fun f => S.η.naturality f) T.left_unit S.left_unit l.unit_left
      right_unit := mm_right T.toFunctor S.toFunctor (fun X => T.η.app X) _ (fun X => S.η.app X) _ _
                T.right_unit S.right_unit l.unit_right }
  refine ⟨P, Iso.refl _, fun X => ?_, fun X => ?_⟩
  · exact Category.comp_id _
  · change P.μ.app X ≫ 𝟙 _ = P.map (𝟙 _) ≫ 𝟙 _ ≫ _
    rw [Category.comp_id, P.map_id]
    exact ((Category.id_comp _).trans (Category.id_comp _)).symm
end OMA.P_mo_332874_c2
namespace OMA.P_mo_332874_c2
open CategoryTheory OMA.S_mo_332874_c2 MvPolynomial

/-- coefficients -/
noncomputable def co {X : Type} : MvPolynomial X ℂ ≃ₗ[ℂ] ((X →₀ ℕ) →₀ ℂ) :=
  AddMonoidAlgebra.coeffLinearEquiv ℂ

theorem co_mon {X : Type} (m : X →₀ ℕ) (r : ℂ) : co (monomial m r) = Finsupp.single m r := rfl
theorem co_symm {X : Type} (m : X →₀ ℕ) (r : ℂ) : co.symm (Finsupp.single m r) = monomial m r := rfl

theorem mon_ind {X : Type} {Q : MvPolynomial X ℂ → Prop} (h0 : Q 0)
    (ha : ∀ p q, Q p → Q q → Q (p + q)) (hm : ∀ m r, Q (monomial m r)) (p) : Q p := by
  obtain ⟨v, rfl⟩ := co.symm.surjective p
  induction v using Finsupp.induction_linear with
  | zero => simpa using h0
  | add f g hf hg => simpa using ha _ _ hf hg
  | single m r => exact hm m r

/-- linear form -/
noncomputable def L {X : Type} : (X →₀ ℂ) →ₗ[ℂ] MvPolynomial X ℂ :=
  Finsupp.linearCombination ℂ (MvPolynomial.X : X → MvPolynomial X ℂ)
/-- total weight -/
noncomputable def s {X : Type} : (X →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ (fun _ => (1 : ℂ))
/-- value at one -/
noncomputable def ep {X : Type} : MvPolynomial X ℂ →ₐ[ℂ] ℂ := aeval (fun _ => (1 : ℂ))

theorem L_single {X : Type} (x : X) (r : ℂ) : L (Finsupp.single x r) = r • MvPolynomial.X x := by
  simp [L]
theorem s_single {X : Type} (x : X) (r : ℂ) : s (Finsupp.single x r) = r := by simp [s]
theorem ep_X {X : Type} (x : X) : ep (MvPolynomial.X x) = 1 := by simp [ep]
theorem ep_C {X : Type} (r : ℂ) : ep (C r : MvPolynomial X ℂ) = r := by simp [ep]
theorem ep_mon {X : Type} (m : X →₀ ℕ) (r : ℂ) : ep (monomial m r) = r := by
  simp [ep, aeval_monomial]
theorem ep_L {X : Type} (u : X →₀ ℂ) : ep (L u) = s u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single x r => simp [L_single, s_single, ep_X]

/-- the affine change -/
noncomputable def phi {X : Type} (c : ℂ) (w : MvPolynomial X ℂ) : MvPolynomial X ℂ :=
  w + C (c * (ep w - 1))
/-- the changed linear form -/
noncomputable def psi {X : Type} (c : ℂ) (u : X →₀ ℂ) : MvPolynomial X ℂ := phi c (L u)
/-- the changed product -/
noncomputable def E {X : Type} (c : ℂ) (f : (X →₀ ℂ) →₀ ℕ) : MvPolynomial X ℂ :=
  f.prod fun u n => psi c u ^ n
/-- the law -/
noncomputable def lam {X : Type} (c c' : ℂ) (f : (X →₀ ℂ) →₀ ℕ) : (X →₀ ℕ) →₀ ℂ :=
  co (phi c' (E c f))

theorem ep_phi {X : Type} (c : ℂ) (w : MvPolynomial X ℂ) :
    ep (phi c w) = ep w + c * (ep w - 1) := by simp [phi]

theorem phi_phi {X : Type} {c c' : ℂ} (h : c + c' + c * c' = 0) (w : MvPolynomial X ℂ) :
    phi c (phi c' w) = w := by
  rw [phi, ep_phi, phi, add_assoc, ← C_add]
  have : c' * (ep w - 1) + c * (ep w + c' * (ep w - 1) - 1) = 0 := by
    linear_combination (ep w - 1) * h
  rw [this]; simp

theorem phi_one {X : Type} (c : ℂ) (w : MvPolynomial X ℂ) (h : ep w = 1) : phi c w = w := by
  simp [phi, h]

theorem map_phi {X Y : Type} (k : MvPolynomial X ℂ →ₐ[ℂ] MvPolynomial Y ℂ)
    (hk : ∀ p, ep (k p) = ep p) (c : ℂ) (w) : k (phi c w) = phi c (k w) := by
  rw [phi, phi, hk, map_add]
  congr 1
  exact k.commutes _

theorem psi_single {X : Type} (c : ℂ) (x : X) : psi c (Finsupp.single x 1) = MvPolynomial.X x := by
  rw [psi, L_single, one_smul, phi_one _ _ (ep_X x)]

theorem E_single {X : Type} (c : ℂ) (u : X →₀ ℂ) (n : ℕ) : E c (Finsupp.single u n) = psi c u ^ n := by
  simp [E]
theorem E_map {X Y : Type} (c : ℂ) (g : Y → (X →₀ ℂ)) (f : Y →₀ ℕ) :
    E c (f.mapDomain g) = f.prod fun y n => psi c (g y) ^ n :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
theorem map_E {X Y : Type} (c : ℂ) (k : MvPolynomial X ℂ →ₐ[ℂ] MvPolynomial Y ℂ) (f) :
    k (E c f) = f.prod fun u n => k (psi c u) ^ n := by
  simp only [E, Finsupp.prod, map_prod, map_pow]
theorem E_sum {X : Type} (c : ℂ) (F : ((X →₀ ℂ) →₀ ℕ) →₀ ℕ) :
    E c (F.sum fun f n => n • f) = F.prod fun f n => E c f ^ n := by
  have ha : ∀ f g : (X →₀ ℂ) →₀ ℕ, E c (f + g) = E c f * E c g := fun f g =>
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
  have h0 : E c (0 : (X →₀ ℂ) →₀ ℕ) = 1 := by simp [E]
  have hn : ∀ (n : ℕ) (f : (X →₀ ℂ) →₀ ℕ), E c (n • f) = E c f ^ n := by
    intro n f
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [succ_nsmul, ha, ih, pow_succ]
  induction F using Finsupp.induction_linear with
  | zero => simp [h0]
  | add f g hf hg =>
    rw [Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul]), ha, hf, hg,
      Finsupp.prod_add_index' (by simp) (by intros; simp [pow_add])]
  | single f n => simp [hn]

theorem co_map {X Y : Type} (k : MvPolynomial X ℂ →ₐ[ℂ] MvPolynomial Y ℂ)
    (h : (X →₀ ℕ) → (Y →₀ ℕ)) (H : ∀ m, k (monomial m 1) = monomial (h m) 1) (p) :
    (co p).mapDomain h = co (k p) := by
  induction p using mon_ind with
  | h0 => simp
  | ha p q hp hq => simp [Finsupp.mapDomain_add, hp, hq]
  | hm m r =>
    have : (monomial m r : MvPolynomial X ℂ) = r • monomial m 1 := by simp [smul_monomial]
    rw [co_mon, Finsupp.mapDomain_single, this, map_smul, H, smul_monomial]
    simp [co_mon]

theorem lam_nat {X Y : Type} (c c' : ℂ) (g : X → Y) (f : (X →₀ ℂ) →₀ ℕ) :
    lam c c' (f.mapDomain (Finsupp.mapDomain g)) =
      (lam c c' f).mapDomain (Finsupp.mapDomain g) := by
  have he : ∀ p : MvPolynomial X ℂ, ep (rename g p) = ep p := by
    intro p; simp [ep, aeval_rename, Function.comp_def]
  have hL : ∀ u : X →₀ ℂ, rename g (L u) = L (u.mapDomain g) := by
    intro u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [Finsupp.mapDomain_add, hf, hg]
    | single x r => simp [L_single]
  rw [lam, lam, co_map (rename g) _ (fun m => rename_monomial g m 1), map_phi _ he, map_E, E_map]
  simp only [psi, map_phi _ he, hL]

theorem lam_unit_left {X : Type} {c c' : ℂ} (h : c' + c + c' * c = 0) (u : X →₀ ℂ) :
    lam c c' (Finsupp.single u 1) = u.mapDomain (fun x => Finsupp.single x 1) := by
  rw [lam, E_single, pow_one, psi, phi_phi h]
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [Finsupp.mapDomain_add, hf, hg]
  | single x r =>
    rw [L_single, Finsupp.mapDomain_single, MvPolynomial.X, smul_monomial, co_mon]
    simp

theorem lam_unit_right {X : Type} (c c' : ℂ) (m : X →₀ ℕ) :
    lam c c' (m.mapDomain (fun x => Finsupp.single x 1)) = Finsupp.single m 1 := by
  rw [lam, E_map]
  simp only [psi_single]
  have : (m.prod fun y n => (MvPolynomial.X y : MvPolynomial X ℂ) ^ n) = monomial m 1 := by
    rw [monomial_eq]; simp
  rw [this, phi_one _ _ (ep_mon m 1), co_mon]

theorem lam_mul_left {X : Type} {c c' : ℂ} (h : c + c' + c * c' = 0)
    (F : ((X →₀ ℂ) →₀ ℕ) →₀ ℕ) :
    lam c c' (F.sum fun f n => n • f) =
      (lam c c' (F.mapDomain (lam c c'))).mapDomain (fun G => G.sum fun f n => n • f) := by
  let k : MvPolynomial (X →₀ ℕ) ℂ →ₐ[ℂ] MvPolynomial X ℂ := aeval (fun m => monomial m 1)
  have hk : ∀ G : (X →₀ ℕ) →₀ ℕ, k (monomial G 1) = monomial (G.sum fun f n => n • f) 1 := by
    intro G
    simp only [k, aeval_monomial, map_one, one_mul]
    induction G using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul]),
        Finsupp.prod_add_index' (by simp) (by intros; simp only [pow_add]), hf, hg, monomial_mul, one_mul]
    | single f n => simp [monomial_pow]
  have he : ∀ p, ep (k p) = ep p := by
    intro p
    have : (ep.comp k) = ep := by
      apply MvPolynomial.algHom_ext
      intro m
      simp [k, ep_mon, ep_X]
    exact congrArg (fun t => t p) this
  have hL : ∀ w : MvPolynomial X ℂ, k (L (co w)) = w := by
    intro w
    induction w using mon_ind with
    | h0 => simp
    | ha p q hp hq => simp [hp, hq]
    | hm m r => simp [co_mon, L_single, k, smul_monomial]
  rw [lam, E_sum, lam, co_map k _ hk, map_phi _ he, map_E,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp only [psi, map_phi _ he, lam, hL, phi_phi h]

theorem kC {X Y : Type} (g : Y → MvPolynomial X ℂ) (r : ℂ) : aeval g (C r : MvPolynomial Y ℂ) = C r :=
  (aeval g).commutes r

theorem smulC {X : Type} (a b : ℂ) : a • (C b : MvPolynomial X ℂ) = C (a * b) := by
  rw [smul_eq_C_mul, C_mul]

theorem nu {X : Type} (c c' : ℂ) (p : MvPolynomial (X →₀ ℂ) ℂ) :
    ((co p).sum fun G r => r • lam c c' G) =
      co (aeval (psi c) p + C (c' * (ep (aeval (psi c) p : MvPolynomial X ℂ) - ep p))) := by
  induction p using mon_ind with
  | h0 => simp
  | ha p q hp hq =>
    rw [map_add, Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul]), hp, hq, ← map_add]
    congr 1
    rw [map_add, map_add, map_add, add_add_add_comm, ← C_add]
    congr 2
    ring
  | hm m r =>
    have h1 : aeval (psi c) (monomial m r) = r • E c m := by
      rw [Algebra.smul_def]; exact aeval_monomial _ _ _
    rw [co_mon, Finsupp.sum_single_index (by simp), h1, ep_mon, lam, ← map_smul]
    congr 1
    rw [phi, smul_add, map_smul, smulC, smul_eq_mul]
    congr 2
    ring

theorem k_L {X : Type} (c : ℂ) (U : (X →₀ ℂ) →₀ ℂ) : aeval (psi c) (L U) =
    L (U.sum fun u r => r • u) + C (c * (s (U.sum fun u r => r • u) - s U)) := by
  induction U using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul]), map_add, map_add, hf, hg,
      map_add, map_add, map_add, add_add_add_comm, ← C_add]
    congr 2
    ring
  | single u r =>
    rw [L_single, Finsupp.sum_single_index (by simp), map_smul, map_smul, map_smul, s_single,
      aeval_X, psi, phi, ep_L, smul_add, smulC, smul_eq_mul]
    congr 2
    ring

theorem k_psi {X : Type} (c : ℂ) (U : (X →₀ ℂ) →₀ ℂ) :
    aeval (psi c) (psi c U) = psi c (U.sum fun u r => r • u) := by
  rw [psi, phi, map_add, kC, k_L, ep_L, psi, phi, ep_L, add_assoc, ← C_add]
  congr 2
  ring

theorem lam_mul_right {X : Type} (c c' : ℂ) (F : ((X →₀ ℂ) →₀ ℂ) →₀ ℕ) :
    lam c c' (F.mapDomain (fun U => U.sum fun u r => r • u)) =
      ((lam c c' F).mapDomain (lam c c')).sum fun u r => r • u := by
  have hE : aeval (psi c) (E c F) = E c (F.mapDomain (fun U => U.sum fun u r => r • u)) := by
    rw [map_E, E_map]; simp only [k_psi]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul]), lam, lam, nu, ← hE]
  refine congrArg co ?_
  rw [phi, phi, map_add, kC, map_add, map_add, ep_C, ep_C, add_assoc, ← C_add]
  congr 2
  ring
end OMA.P_mo_332874_c2
namespace OMA.P_mo_332874_c2
open CategoryTheory OMA.S_mo_332874_c2 MvPolynomial

theorem MC_mu (X : Type) (F : (X →₀ ℂ) →₀ ℂ) :
    MC.μ.app X F = (F.sum fun f r => r • f : X →₀ ℂ) := C_counit ((ModuleCat.free ℂ).obj X) F
theorem MN_mu (X : Type) (F : (X →₀ ℕ) →₀ ℕ) :
    MN.μ.app X F = (F.sum fun f r => r • f : X →₀ ℕ) := S_counit ((free ℕ).obj X) F
theorem MC_eta (X : Type) : (MC.η.app X : X → (X →₀ ℂ)) = fun x => Finsupp.single x 1 :=
  funext fun x => C_unit X x
theorem MN_eta (X : Type) : (MN.η.app X : X → (X →₀ ℕ)) = fun x => Finsupp.single x 1 :=
  funext fun x => S_unit X x
theorem MC_map {X Y : Type} (g : X ⟶ Y) (f : X →₀ ℂ) : MC.map g f = f.mapDomain g := rfl
theorem MN_map {X Y : Type} (g : X ⟶ Y) (f : X →₀ ℕ) : MN.map g f = f.mapDomain g := rfl

/-- the law as a transformation -/
noncomputable def lawApp (c c' : ℂ) (X : Type) : MN.obj (MC.obj X) ⟶ MC.obj (MN.obj X) :=
  ↾(fun f : (X →₀ ℂ) →₀ ℕ => (lam c c' f : (X →₀ ℕ) →₀ ℂ))

/-- the family of laws -/
noncomputable def theLaw (c c' : ℂ) (h : c + c' + c * c' = 0) : DistributiveLaw MN MC where
  law :=
    { app := lawApp c c'
      naturality := fun X Y g => by
        ext f
        exact lam_nat c c' g f }
  unit_left X := by
    ext u
    have h1 := lam_unit_left (X := X) (c := c) (c' := c') (by linear_combination h) u
    have h2 : MN.η.app (MC.obj X) u = (Finsupp.single u 1 : (X →₀ ℂ) →₀ ℕ) :=
      congrFun (MN_eta (X →₀ ℂ)) u
    have h3 : MC.map (MN.η.app X) u = Finsupp.mapDomain (fun x => Finsupp.single x 1) u :=
      congrArg (fun g => Finsupp.mapDomain g u) (MN_eta X)
    exact (congrArg (lam c c') h2).trans (h1.trans h3.symm)
  unit_right X := by
    ext m
    have h1 := lam_unit_right (X := X) c c' m
    have h2 : MN.map (MC.η.app X) m = Finsupp.mapDomain (fun x => Finsupp.single x 1) m :=
      congrArg (fun g => Finsupp.mapDomain g m) (MC_eta X)
    have h3 : MC.η.app (MN.obj X) m = (Finsupp.single m 1 : (X →₀ ℕ) →₀ ℂ) :=
      congrFun (MC_eta (X →₀ ℕ)) m
    exact (congrArg (lam c c') h2).trans (h1.trans h3.symm)
  mul_left X := by
    ext F
    have h1 := lam_mul_left (X := X) h F
    have h2 : (MN.μ.app X : ((X →₀ ℕ) →₀ ℕ) → (X →₀ ℕ)) =
        fun G : (X →₀ ℕ) →₀ ℕ => (G.sum fun f n => n • f : X →₀ ℕ) :=
      funext fun G => MN_mu X G
    exact (congrArg (lam c c') (MN_mu (X →₀ ℂ) F)).trans (h1.trans
      (congrArg (fun g => Finsupp.mapDomain g (lam c c' (F.mapDomain (lam c c')))) h2).symm)
  mul_right X := by
    ext F
    have h1 := lam_mul_right (X := X) c c' F
    have h2 : (MC.μ.app X : ((X →₀ ℂ) →₀ ℂ) → (X →₀ ℂ)) =
        fun G : (X →₀ ℂ) →₀ ℂ => (G.sum fun f n => n • f : X →₀ ℂ) :=
      funext fun G => MC_mu X G
    exact (congrArg (lam c c') (congrArg (fun g => Finsupp.mapDomain g F) h2)).trans (h1.trans
      (MC_mu (X →₀ ℕ) ((lam c c' F).mapDomain (lam c c'))).symm)

theorem law_zero {X : Type} (f : (X →₀ ℂ) →₀ ℕ) (m : X →₀ ℕ) :
    lam 0 0 f m = (multiplyOut f).coeff m := by
  have h0 : ∀ w : MvPolynomial X ℂ, phi 0 w = w := fun w => by simp [phi]
  have hL : ∀ u : X →₀ ℂ, L u = u.sum fun x a => C a * MvPolynomial.X x := fun u => by
    simp only [L, Finsupp.linearCombination_apply, smul_eq_C_mul]
  have : E 0 f = multiplyOut f := by
    simp only [E, multiplyOut, psi, h0, hL]
  rw [lam, h0, this]
  rfl

theorem fam_inj (c c' : ℂ) (h : c + c' + c * c' = 0) :
    lam c c' (Finsupp.single (0 : Unit →₀ ℂ) 2) 0 = c := by
  have h1 : phi c' (E c (Finsupp.single (0 : Unit →₀ ℂ) 2)) = C c := by
    have h0 : phi c (0 : MvPolynomial Unit ℂ) = C (-c) := by simp [phi]
    rw [E_single, psi, map_zero, h0, ← C_pow, phi, ep_C, ← C_add]
    refine congrArg C ?_
    linear_combination (c - 1) * h
  rw [lam, h1]
  change (co (monomial 0 c)) 0 = c
  rw [co_mon, Finsupp.single_eq_same]

theorem inf : Infinite (DistributiveLaw MN MC) := by
  have hc : ∀ n : ℕ, (n : ℂ) + (-(n : ℂ) / (n + 1)) + n * (-(n : ℂ) / (n + 1)) = 0 := fun n => by
    have : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    field_simp
    ring
  refine Infinite.of_injective (fun n : ℕ => theLaw n (-(n : ℂ) / (n + 1)) (hc n)) ?_
  intro a b hab
  have h1 : lam (X := Unit) a (-(a : ℂ) / (a + 1)) = lam b (-(b : ℂ) / (b + 1)) :=
    congrArg (fun l : DistributiveLaw MN MC =>
      ((l.law.app Unit : _ → _) : ((Unit →₀ ℂ) →₀ ℕ) → ((Unit →₀ ℕ) →₀ ℂ))) hab
  have h2 := fam_inj a _ (hc a)
  rw [h1, fam_inj b _ (hc b)] at h2
  exact_mod_cast h2.symm
end OMA.P_mo_332874_c2

theorem OMA.solution : type_of% @OMA.S_mo_332874_c2.main := by
  refine ⟨⟨⟨_, ModuleCat.adj ℂ, OMA.P_mo_332874_c2.monC⟩⟩,
    ⟨⟨_, OMA.S_mo_332874_c2.adj ℕ, OMA.P_mo_332874_c2.monS⟩⟩,
    ⟨OMA.P_mo_332874_c2.theLaw 0 0 (by simp), fun X f m => OMA.P_mo_332874_c2.law_zero f m,
      OMA.P_mo_332874_c2.composite _⟩, OMA.P_mo_332874_c2.inf⟩
