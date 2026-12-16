import OMAStatements.S_mo_282255
import Mathlib

open OMA.S_mo_282255 CategoryTheory AlgebraicTopology
open scoped TensorProduct Simplicial

universe u
namespace OMA

def Tw (A : Type*) (_p : ℕ) := A

def unTw {A : Type*} {p : ℕ} (a : Tw A p) : A := a

instance {A : Type*} [CommRing A] {p : ℕ} : CommRing (Tw A p) := ‹CommRing A›

instance {A : Type*} [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p] :
    Algebra A (Tw A p) := (Fr (A := A) p).toAlgebra

instance (priority := 10) {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (p : ℕ) :
    Algebra (Tw A p) B := ‹Algebra A B›

instance {R S C : Type*} [CommRing R] [CommRing S] [CommRing C] [Algebra R S] [Algebra S C] :
    Algebra S (RestrictScalars R S C) := ‹Algebra S C›

instance {R S C : Type*} [CommRing R] [CommRing S] [CommRing C] [Algebra R S] [Algebra S C] :
    IsScalarTower R S (RestrictScalars R S C) := IsScalarTower.of_algebraMap_eq' rfl

def pPower {S : Type*} [CommRing S] (p : ℕ) [hp : Fact p.Prime] (h : (p : S) = 0) : S →+* S where
  toFun x := x ^ p
  map_zero' := zero_pow hp.out.ne_zero
  map_one' := one_pow p
  map_mul' x y := mul_pow x y p
  map_add' x y := by simpa [h] using (Commute.all x y).add_pow_prime_pow_eq' hp.out 1

section
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (p : ℕ) [Fact p.Prime] [CharP A p]

def powAlg : B →ₐ[A] RestrictScalars A (Tw A p) B :=
  { (show B →+* RestrictScalars A (Tw A p) B from
      pPower p (show (p : B) = 0 by rw [← map_natCast (algebraMap A B), CharP.cast_eq_zero, map_zero])) with
    commutes' := fun a => (map_pow (algebraMap A B) a p).symm }

def relAux : Tw A p ⊗[A] B →ₐ[Tw A p] RestrictScalars A (Tw A p) B :=
  @Algebra.TensorProduct.lift A (Tw A p) (Tw A p) B (RestrictScalars A (Tw A p) B)
    _ _ _ _ _ (Algebra.id _) _ _ _ _ _ _ _
    (Algebra.ofId (Tw A p) _) (powAlg p) (fun _ _ => Commute.all ..)

def rel : Tw A p ⊗[A] B →ₐ[Tw A p] B := relAux p

lemma rel_tmul (a : Tw A p) (b : B) : rel p (a ⊗ₜ[A] b) = algebraMap A B (unTw a) * b ^ p := by
  have e := @Algebra.TensorProduct.lift_tmul A (Tw A p) (Tw A p) B (RestrictScalars A (Tw A p) B)
    _ _ _ _ _ (Algebra.id _) _ _ _ _ _ _ _
    (Algebra.ofId (Tw A p) _) (powAlg p) (fun _ _ => Commute.all ..) a b
  exact e

lemma rel_comp : (Algebra.TensorProduct.includeRight (R := A) (A := Tw A p) (B := B)).toRingHom.comp (rel p).toRingHom =
    pPower p (show (p : Tw A p ⊗[A] B) = 0 by rw [← map_natCast (algebraMap A _), CharP.cast_eq_zero, map_zero]) := by
  apply RingHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    change (1 : Tw A p) ⊗ₜ[A] rel p (a ⊗ₜ[A] b) = (a ⊗ₜ[A] b) ^ p
    rw [rel_tmul, Algebra.TensorProduct.tmul_pow, ← Algebra.smul_def, ← TensorProduct.smul_tmul]
    congr 1
    change Fr p (unTw a) * (1 : A) = _
    exact mul_one _
end

lemma pPower_comap {S : Type*} [CommRing S] (q : ℕ) [hq : Fact q.Prime] (h : (q : S) = 0)
    (P : PrimeSpectrum S) : PrimeSpectrum.comap (pPower q h) P = P := by
  apply PrimeSpectrum.ext
  ext x
  change x ^ q ∈ P.asIdeal ↔ x ∈ P.asIdeal
  exact ⟨fun hx => P.isPrime.mem_of_pow_mem _ hx, fun hx => Ideal.pow_mem_of_mem _ hx _ hq.out.pos⟩

lemma bij_of_powers {T S : Type*} [CommRing T] [CommRing S] [Algebra T S] [Algebra.Etale T S]
    [IsNoetherianRing S] [Module.FaithfullyFlat T S]
    (q : ℕ) [Fact q.Prime] (h : (q : S) = 0) (H : ∀ s : S, ∃ t : T, algebraMap T S t = s ^ q) :
    Function.Bijective (algebraMap T S) := by
  let μ := Algebra.TensorProduct.lmul' T (S := S)
  let ι : S →ₐ[T] S ⊗[T] S := Algebra.TensorProduct.includeRight
  let il : S →ₐ[T] S ⊗[T] S := Algebra.TensorProduct.includeLeft
  let I := RingHom.ker μ.toRingHom
  have eqp : (pPower q (show (q : S ⊗[T] S) = 0 by rw [← map_natCast ι, h, map_zero])) =
      ι.toRingHom.comp ((pPower q h).comp μ.toRingHom) := by
    apply RingHom.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      change (a ⊗ₜ[T] b)^q = (1 : S) ⊗ₜ[T] ((a*b)^q)
      obtain ⟨t, ht⟩ := H a
      rw [Algebra.TensorProduct.tmul_pow, mul_pow, ← ht, ← Algebra.smul_def, ← TensorProduct.smul_tmul]
      simp [Algebra.smul_def]
  have hn : IsNilpotent I := by
    have : IsNoetherianRing (S ⊗[T] S) := Algebra.FiniteType.isNoetherianRing S _
    obtain ⟨n, hn⟩ := IsNoetherianRing.isNilpotent_nilradical (S ⊗[T] S)
    have le : I ≤ nilradical (S ⊗[T] S) := by
      intro z hz
      refine mem_nilradical.mpr ⟨q, ?_⟩
      change μ z = 0 at hz
      have e := DFunLike.congr_fun eqp z
      simpa [RingHom.comp_apply, hz, pPower, (Fact.out : q.Prime).ne_zero] using e
    exact ⟨n, le_antisymm (hn ▸ pow_le_pow_left' le n) bot_le⟩
  have e : il = ι := Algebra.FormallyUnramified.ext I hn (fun x => by
    rw [Ideal.Quotient.eq]
    change μ (il x - ι x) = 0
    simp [μ, il, ι])
  apply Module.FaithfullyFlat.bijective_of_tensorProduct (S := S) (T := S)
  change Function.Bijective il
  have he (s : S) : s ⊗ₜ[T] (1 : S) = (1 : S) ⊗ₜ[T] s := DFunLike.congr_fun e s
  refine ⟨fun x y hxy => ?_, fun z => ⟨μ z, ?_⟩⟩
  · simpa [μ, il] using congrArg μ hxy
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul a b =>
      change (a*b) ⊗ₜ[T] (1 : S) = a ⊗ₜ[T] b
      rw [← show (a ⊗ₜ[T] (1 : S)) * (b ⊗ₜ[T] (1 : S)) = (a*b) ⊗ₜ[T] (1 : S) by simp,
        he b, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

lemma rel_bij {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (p : ℕ) [Fact p.Prime] [CharP A p]
    [IsNoetherianRing A] [Algebra.Etale A B] : Function.Bijective (rel (A := A) (B := B) p) := by
  let T := Tw A p ⊗[A] B
  let f := rel (A := A) (B := B) p
  let : Algebra T B := f.toRingHom.toAlgebra
  have : IsScalarTower (Tw A p) T B := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  have : Algebra.Etale (Tw A p) B := ‹Algebra.Etale A B›
  have : Algebra.Etale (Tw A p) T := Algebra.Etale.baseChange A B (Tw A p)
  have : Algebra.Etale T B := Algebra.Etale.of_restrictScalars (Tw A p) T B
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  have : Module.FaithfullyFlat T B := by
    rw [← RingHom.faithfullyFlat_algebraMap_iff, RingHom.FaithfullyFlat.iff_flat_and_comap_surjective,
      RingHom.flat_algebraMap_iff]
    refine ⟨inferInstance, fun P => ?_⟩
    let g : B →+* T := Algebra.TensorProduct.includeRight.toRingHom
    refine ⟨PrimeSpectrum.comap g P, ?_⟩
    change PrimeSpectrum.comap f.toRingHom (PrimeSpectrum.comap g P) = P
    rw [← PrimeSpectrum.comap_comp_apply]
    exact (congrArg (fun h => PrimeSpectrum.comap h P) (rel_comp (A := A) (B := B) p)).trans (pPower_comap p _ P)
  change Function.Bijective (algebraMap T B)
  apply bij_of_powers p (by rw [← map_natCast (algebraMap A B), CharP.cast_eq_zero, map_zero])
  intro b
  refine ⟨(1 : Tw A p) ⊗ₜ[A] b, ?_⟩
  change rel p ((1 : Tw A p) ⊗ₜ[A] b) = _
  rw [rel_tmul]
  change algebraMap A B 1 * b ^ p = b ^ p
  simp

instance {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (ModuleCat.extendScalars f).Additive where
  map_add {X Y} g h := by
    apply ModuleCat.hom_ext
    let : Algebra R S := f.toAlgebra
    exact (g.hom).baseChange_add (A := S) h.hom

lemma extendsHomology {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (hf : f.Flat) :
    (ModuleCat.extendScalars.{u} f).PreservesHomology := by
  refine ((Functor.exact_tfae (ModuleCat.extendScalars.{u} f)).out 1 2).mp ?_
  intro C hC
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hC ⊢
  let : Module R S := f.toModule
  have : Module.Flat R S := hf
  exact Module.Flat.lTensor_exact S hC

noncomputable def alternIso {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (X : CosimplicialObject C) (Y : CosimplicialObject D)
    (iso : ∀ t, F.obj (X.obj t) ≅ Y.obj t)
    (hn : ∀ {t s} (f : t ⟶ s), F.map (X.map f) ≫ (iso s).hom = (iso t).hom ≫ Y.map f) :
    ((F.mapHomologicalComplex _).obj ((alternatingCofaceMapComplex C).obj X)) ≅
      (alternatingCofaceMapComplex D).obj Y := by
  refine HomologicalComplex.Hom.isoOfComponents (fun n => iso ⦋n⦌) ?_
  intro i j h
  have hij : j = i + 1 := h.symm
  subst j
  symm
  change F.map ((AlternatingCofaceMapComplex.obj X).d i (i + 1)) ≫ _ = _ ≫
    (AlternatingCofaceMapComplex.obj Y).d i (i + 1)
  simp only [AlternatingCofaceMapComplex.obj, CochainComplex.of_d, AlternatingCofaceMapComplex.objD,
    Functor.map_sum, Functor.map_zsmul, Preadditive.sum_comp, Preadditive.comp_sum,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  exact Finset.sum_congr rfl fun j _ => congrArg _ (hn (SimplexCategory.δ j))

section
variable {A : Type u} [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]

noncomputable def bcTmul (M : ModuleCat.{u} A) (a : A) (b : M) : (ModuleCat.extendScalars (Fr p)).obj M :=
  TensorProduct.tmul A (show (ModuleCat.restrictScalars (Fr p)).obj (ModuleCat.of A A) from a) b

noncomputable def prodEquiv {ι : Type} [Fintype ι] (D : ι → Type u) [∀ i, CommRing (D i)]
    [∀ i, Algebra A (D i)] (E : ∀ i, (Tw A p ⊗[A] D i) ≃ₗ[Tw A p] D i) :
    (ModuleCat.extendScalars (Fr (A := A) p)).obj (ModuleCat.of A (∀ i, D i)) ≅ ModuleCat.of A (∀ i, D i) := by
  classical
  let e := (TensorProduct.piRight A (Tw A p) (Tw A p) D).trans (LinearEquiv.piCongrRight E)
  exact LinearEquiv.toModuleIso e

lemma prodEquiv_tmul {ι : Type} [Fintype ι] (D : ι → Type u) [∀ i, CommRing (D i)]
    [∀ i, Algebra A (D i)] (E : ∀ i, (Tw A p ⊗[A] D i) ≃ₗ[Tw A p] D i)
    (a : A) (b : ∀ i, D i) (i : ι) :
    (prodEquiv p D E).hom (bcTmul p (ModuleCat.of A (∀ i, D i)) a b) i = E i ((show Tw A p from a) ⊗ₜ[A] b i) := rfl

variable {B : Type u} [CommRing B] [Algebra A B] {n : ℕ} (x : Fin n → A)

lemma natural (e : ∀ t : SimplexCategory,
    (ModuleCat.extendScalars (Fr (A := A) p)).obj ((cechSections (B := B) x).obj t) ≅ (cechSections (B := B) x).obj t)
    (he : ∀ (t : SimplexCategory) (a : A) (b : ∀ j : Fin (t.len + 1) → Fin n, Chart (B := B) x j) (j : Fin (t.len + 1) → Fin n),
      (e t).hom (bcTmul p ((cechSections (B := B) x).obj t) a b) j = a • (b j) ^ p)
    {t s : SimplexCategory} (f : t ⟶ s) :
    (ModuleCat.extendScalars (Fr (A := A) p)).map ((cechSections (B := B) x).map f) ≫ (e s).hom =
        (e t).hom ≫ (cechSections (B := B) x).map f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => erw [map_zero, map_zero]
  | add x y hx hy => erw [map_add, map_add, hx, hy]
  | tmul a b =>
    funext j
    change (e s).hom (bcTmul p ((cechSections (B := B) x).obj s) a ((cechSections (B := B) x).map f b)) j =
      restrictChart x f j ((e t).hom (bcTmul p ((cechSections (B := B) x).obj t) a b) (j ∘ f.toOrderHom))
    erw [he, he]
    let g := restrictChart (B := B) x f j
    let b₀ := b (j ∘ f.toOrderHom)
    change (show A from a) • (g b₀) ^ p = g ((show A from a) • b₀ ^ p)
    exact (congrArg (fun z => (show A from a) • z) (map_pow g b₀ p).symm).trans (g.toLinearMap.map_smul a (b₀ ^ p)).symm
end
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_282255.main := by
  intros A B _ _ _ p _ _ _ _ n x cov flat et k
  let F := ModuleCat.extendScalars (Fr (A := A) p)
  let X := cechSections (B := B) x
  let E (t : SimplexCategory) (j : Fin (t.len + 1) → Fin n) :
      (Tw A p ⊗[A] Chart (B := B) x j) ≃ₗ[Tw A p] Chart (B := B) x j := by
    letI := et t.len j
    exact LinearEquiv.ofBijective (rel (A := A) (B := Chart (B := B) x j) p).toLinearMap (rel_bij p)
  let e (t : SimplexCategory) : F.obj (X.obj t) ≅ X.obj t :=
    prodEquiv (A := A) p (fun j : Fin (t.len + 1) → Fin n => Chart (B := B) x j) (E t)
  have he (t : SimplexCategory) (a : A) (b : ∀ j : Fin (t.len + 1) → Fin n, Chart (B := B) x j)
      (j : Fin (t.len + 1) → Fin n) : (e t).hom (bcTmul p (X.obj t) a b) j = a • (b j)^p := by
    refine (prodEquiv_tmul (A := A) p (fun l : Fin (t.len + 1) → Fin n => Chart (B := B) x l) (E t) a b j).trans ?_
    exact (rel_tmul p (show Tw A p from a) (b j)).trans (Algebra.smul_def a _).symm
  let iso : (F.mapHomologicalComplex _).obj (cech (B := B) x) ≅ cech (B := B) x :=
    alternIso F X X e (fun f => natural p x e he f)
  have : F.PreservesHomology := extendsHomology (Fr p) flat
  exact ⟨(((cech (B := B) x).sc (k + 1)).mapHomologyIso F).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ (k + 1)).mapIso iso⟩
