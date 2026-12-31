import OMAStatements.S_mo_362373_c2
import Mathlib

open scoped TensorProduct MatrixGroups
open OMA.S_mo_362373_c2

namespace OMA.P_mo_362373_c2

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- `σ ⊗ id` -/
abbrev sg (A : Type u) [Ring A] [Algebra k A] (σ : K ≃ₐ[k] K) : K ⊗[k] A →ₐ[k] K ⊗[k] A :=
  Algebra.TensorProduct.map (σ : K →ₐ[k] K) (AlgHom.id k A)

lemma sg_smul (A : Type u) [Ring A] [Algebra k A] (σ : K ≃ₐ[k] K) (c : K) (x : K ⊗[k] A) :
    sg A σ (c • x) = σ c • sg A σ x := by
  induction x with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul r a => simp [TensorProduct.smul_tmul']

lemma sg_mul (A : Type u) [Ring A] [Algebra k A] (σ τ : K ≃ₐ[k] K) (x : K ⊗[k] A) :
    sg A (σ * τ) x = sg A σ (sg A τ x) := by
  induction x with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
  | tmul r a => simp

lemma sg_one (A : Type u) [Ring A] [Algebra k A] (x : K ⊗[k] A) :
    sg A (1 : K ≃ₐ[k] K) x = x := by
  induction x with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy]
  | tmul r a => simp

abbrev cj {n : ℕ} (g : GL (Fin n) K) (X : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  g.1 * X * g⁻¹.1

lemma cj_mul {n : ℕ} (g h : GL (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    cj (g * h) X = cj g (cj h X) := by
  simp only [cj, mul_inv_rev, Units.val_mul, mul_assoc]

lemma cj_map {n : ℕ} (σ : K ≃ₐ[k] K) (g : GL (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    (cj g X).map σ = cj (Matrix.GeneralLinearGroup.map (σ : K →+* K) g) (X.map σ) := by
  have h : ∀ Y : Matrix (Fin n) (Fin n) K, Y.map σ = (σ : K →+* K).mapMatrix Y := fun Y => rfl
  simp only [cj, h, map_mul]
  rfl

lemma mk_eq_of_cj {n : ℕ} {g h : GL (Fin n) K} (H : ∀ X, cj g X = cj h X) :
    Matrix.ProjGenLinGroup.mk g = Matrix.ProjGenLinGroup.mk h := by
  refine QuotientGroup.eq.2 (Subgroup.mem_center_iff.2 fun x => ?_)
  have h1 : g * x * g⁻¹ = h * x * h⁻¹ := Units.ext (H x.1)
  calc x * (g⁻¹ * h) = g⁻¹ * (g * x * g⁻¹) * h := by group
    _ = g⁻¹ * h * x := by rw [h1]; group

lemma cj_of_mk_eq {n : ℕ} {g h : GL (Fin n) K}
    (H : Matrix.ProjGenLinGroup.mk g = Matrix.ProjGenLinGroup.mk h) (X) : cj g X = cj h X := by
  obtain ⟨u, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.1 H
  rw [cj_mul]
  congr 1
  have : (Matrix.GeneralLinearGroup.scalar (Fin n) u).1 * X =
      X * (Matrix.GeneralLinearGroup.scalar (Fin n) u).1 := by
    simpa using (Matrix.scalar_commute (n := Fin n) u.1 (fun r => mul_comm _ _) X).eq
  rw [cj, this, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

lemma cj_surj {n : ℕ} (f : Matrix (Fin n) (Fin n) K ≃ₐ[K] Matrix (Fin n) (Fin n) K) :
    ∃ g : GL (Fin n) K, ∀ X, f X = cj g X := by
  let L : Matrix (Fin n) (Fin n) K ≃ₐ[K] Module.End K (Fin n → K) := Matrix.toLinAlgEquiv'
  obtain ⟨T, hT⟩ := ((L.symm.trans f).trans L).eq_linearEquivConjAlgEquiv
  let u : (Module.End K (Fin n → K))ˣ := LinearMap.GeneralLinearGroup.ofLinearEquiv T
  refine ⟨Units.map L.symm.toMonoidHom u, fun X => L.injective ?_⟩
  have h := DFunLike.congr_fun hT (L X)
  simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at h
  rw [h]
  have h2 : L (cj (Units.map L.symm.toMonoidHom u) X) = u.1 * L X * u⁻¹.1 := by
    rw [cj, map_mul, map_mul, ← map_inv]
    congr 1
    · congr 1
      exact L.apply_symm_apply _
    · exact L.apply_symm_apply _
  rw [h2]
  rfl

/-- `a` is the cocycle attached to `φ`. -/
def Rel {n : ℕ} {A : Type u} [Ring A] [Algebra k A]
    (φ : Matrix (Fin n) (Fin n) K ≃ₐ[K] K ⊗[k] A) (a : (K ≃ₐ[k] K) → PGL(n, K)) : Prop :=
  ∀ σ : K ≃ₐ[k] K, ∃ g : GL (Fin n) K, a σ = Matrix.ProjGenLinGroup.mk g ∧
      ∀ X : Matrix (Fin n) (Fin n) K, sg A σ (φ X) = φ (cj g (X.map σ))

lemma map_symm_map {n : ℕ} (σ : K ≃ₐ[k] K) (X : Matrix (Fin n) (Fin n) K) :
    (X.map σ.symm).map σ = X := by ext i j; simp

lemma exists_rel {n : ℕ} {A : Type u} [Ring A] [Algebra k A]
    (φ : Matrix (Fin n) (Fin n) K ≃ₐ[K] K ⊗[k] A) :
    ∃ a : Cocycle k K n, Rel φ a.1 := by
  have h : ∀ σ : K ≃ₐ[k] K, ∃ g : GL (Fin n) K,
      ∀ X : Matrix (Fin n) (Fin n) K, sg A σ (φ X) = φ (cj g (X.map σ)) := by
    intro σ
    let e : Matrix (Fin n) (Fin n) K ≃ₐ[k] Matrix (Fin n) (Fin n) K :=
      ((σ.symm.mapMatrix.trans (φ.restrictScalars k)).trans
        (Algebra.TensorProduct.congr σ AlgEquiv.refl)).trans (φ.symm.restrictScalars k)
    have he : ∀ X, e X = φ.symm (sg A σ (φ (X.map σ.symm))) := fun X => rfl
    have hr : ∀ r : K, e (algebraMap K _ r) = algebraMap K _ r := by
      intro r
      have h1 : (algebraMap K (Matrix (Fin n) (Fin n) K) r).map σ.symm =
          algebraMap K (Matrix (Fin n) (Fin n) K) (σ.symm r) := by
        ext i j
        by_cases hij : i = j <;> simp [Matrix.algebraMap_matrix_apply, hij]
      rw [he, h1, φ.commutes, AlgEquiv.symm_apply_eq, φ.commutes]
      simp [Algebra.TensorProduct.algebraMap_apply]
    obtain ⟨g, hg⟩ := cj_surj (AlgEquiv.ofRingEquiv (f := e.toRingEquiv) hr)
    refine ⟨g, fun X => ?_⟩
    rw [← hg]
    change _ = φ (e _)
    rw [he, AlgEquiv.apply_symm_apply]
    congr 2
    ext i j; simp
  choose g hg using h
  refine ⟨⟨fun σ => Matrix.ProjGenLinGroup.mk (g σ), fun σ τ => ?_⟩, fun σ => ⟨g σ, rfl, hg σ⟩⟩
  refine (mk_eq_of_cj (h := g σ * Matrix.GeneralLinearGroup.map (σ : K →+* K) (g τ))
    fun X => ?_).trans (map_mul Matrix.ProjGenLinGroup.mk _ _)
  rw [← map_symm_map (σ * τ) X]
  apply φ.injective
  rw [← hg, sg_mul, hg, hg, cj_map, cj_mul]
  rfl

lemma Rel.eq {n : ℕ} {A : Type u} [Ring A] [Algebra k A]
    {φ : Matrix (Fin n) (Fin n) K ≃ₐ[K] K ⊗[k] A} {a : (K ≃ₐ[k] K) → PGL(n, K)} (h : Rel φ a)
    {σ : K ≃ₐ[k] K} {g : GL (Fin n) K} (hg : a σ = Matrix.ProjGenLinGroup.mk g) (X) :
    sg A σ (φ X) = φ (cj g (X.map σ)) := by
  obtain ⟨g', hg', h'⟩ := h σ
  rw [h', cj_of_mk_eq (hg'.symm.trans hg)]

/-- conjugation as an algebra automorphism -/
def cjE {n : ℕ} (c : GL (Fin n) K) :
    Matrix (Fin n) (Fin n) K ≃ₐ[K] Matrix (Fin n) (Fin n) K :=
  MulSemiringAction.toAlgEquiv (G := ConjAct (GL (Fin n) K)) K (Matrix (Fin n) (Fin n) K)
    (ConjAct.toConjAct c)

lemma cjE_apply {n : ℕ} (c : GL (Fin n) K) (X) : cjE c X = cj c X := rfl

lemma rel_twist {n : ℕ} {A : Type u} [Ring A] [Algebra k A]
    {φ : Matrix (Fin n) (Fin n) K ≃ₐ[K] K ⊗[k] A} {a b : Cocycle k K n} (h : Rel φ a.1)
    (hab : Cohomologous k K n a b) :
    ∃ φ' : Matrix (Fin n) (Fin n) K ≃ₐ[K] K ⊗[k] A, Rel φ' b.1 := by
  obtain ⟨c, hc⟩ := hab
  obtain ⟨c, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective c
  refine ⟨(cjE c).trans φ, fun σ => ?_⟩
  obtain ⟨g, hg, h'⟩ := h σ
  refine ⟨c⁻¹ * g * Matrix.GeneralLinearGroup.map (σ : K →+* K) c, ?_, fun X => ?_⟩
  · rw [hc, hg, map_mul, map_mul, map_inv]; rfl
  · rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, cjE_apply, cjE_apply, h', cj_map,
      ← cj_mul, ← cj_mul]
    congr 2
    group

lemma rel_cohom {n : ℕ} {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    {φ : Matrix (Fin n) (Fin n) K ≃ₐ[K] K ⊗[k] A} {ψ : Matrix (Fin n) (Fin n) K ≃ₐ[K] K ⊗[k] B}
    {a b : Cocycle k K n} (ha : Rel φ a.1) (hb : Rel ψ b.1) (e : A ≃ₐ[k] B) :
    Cohomologous k K n b a := by
  let E : K ⊗[k] A ≃ₐ[K] K ⊗[k] B := Algebra.TensorProduct.congr AlgEquiv.refl e
  have hE : ∀ σ x, E (sg A σ x) = sg B σ (E x) := by
    intro σ x
    induction x with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r a => simp [E]
  obtain ⟨c, hc⟩ := cj_surj ((φ.trans E).trans ψ.symm)
  have hc' : ∀ X, E (φ X) = ψ (cj c X) := by
    intro X
    rw [← hc]; simp
  refine ⟨Matrix.ProjGenLinGroup.mk c, fun σ => ?_⟩
  obtain ⟨g, hg, h1⟩ := ha σ
  obtain ⟨h, hh, h2⟩ := hb σ
  rw [hg, hh]
  have : Matrix.ProjGenLinGroup.mk (c * g) = Matrix.ProjGenLinGroup.mk
      (h * Matrix.GeneralLinearGroup.map (σ : K →+* K) c) := by
    refine mk_eq_of_cj fun X => ?_
    rw [← map_symm_map σ X]
    apply ψ.injective
    rw [cj_mul, ← hc', ← h1, hE, hc', h2, cj_map, cj_mul]
  rw [map_mul, map_mul] at this
  rw [mul_assoc, eq_inv_mul_iff_mul_eq, this]
  rfl

lemma cohom_symm {n : ℕ} {a b : Cocycle k K n} (h : Cohomologous k K n a b) :
    Cohomologous k K n b a := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c⁻¹, fun σ => ?_⟩
  rw [hc, map_inv]; group

lemma cohom_trans {n : ℕ} {a b d : Cocycle k K n} (h : Cohomologous k K n a b)
    (h' : Cohomologous k K n b d) : Cohomologous k K n a d := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c * c', fun σ => ?_⟩
  rw [hc', hc, map_mul]; group

lemma cohom_equiv (n : ℕ) : Equivalence (Cohomologous k K n) :=
  ⟨fun a => ⟨1, fun σ => by simp⟩, cohom_symm, cohom_trans⟩

section descent

variable [FiniteDimensional k K] [IsGalois k K]
variable {V : Type u} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  (T : (K ≃ₐ[k] K) → V →+ V) (hT : ∀ σ (c : K) v, T σ (c • v) = σ c • T σ v)
  (F : Submodule k V)

include hT in
lemma descent_span (h1 : ∀ v, T 1 v = v) (hm : ∀ σ τ v, T (σ * τ) v = T σ (T τ v))
    (hF : ∀ v, (∀ σ, T σ v = v) → v ∈ F) : Submodule.span K (F : Set V) = ⊤ := by
  classical
  by_contra hne
  obtain ⟨v, hv⟩ : ∃ v, v ∉ Submodule.span K (F : Set V) := by
    by_contra hcon
    push Not at hcon
    exact hne (Submodule.eq_top_iff'.2 hcon)
  obtain ⟨l, hl, hle⟩ := Submodule.exists_le_ker_of_notMem hv
  have hz : ∀ c : K, ∑ σ : K ≃ₐ[k] K, l (T σ v) * σ c = 0 := by
    intro c
    have hmem : ∑ σ : K ≃ₐ[k] K, T σ (c • v) ∈ F := by
      refine hF _ fun τ => ?_
      rw [map_sum]
      simp_rw [← hm]
      exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl
    have h0 : l (∑ σ : K ≃ₐ[k] K, T σ (c • v)) = 0 := hle (Submodule.subset_span hmem)
    rw [map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hT, map_smul, smul_eq_mul, mul_comm]
  have hli := (linearIndependent_monoidHom K K).comp
    (fun σ : K ≃ₐ[k] K => ((σ : K →+* K) : K →* K)) (by
      intro σ τ h
      ext x
      exact DFunLike.congr_fun h x)
  have := Fintype.linearIndependent_iff.1 hli (fun σ => l (T σ v)) (by
    ext c
    simpa using hz c) 1
  rw [h1] at this
  exact hl this

include hT in
lemma descent_li (hF : ∀ v ∈ F, ∀ σ, T σ v = v) {ι : Type u} (f : ι → V) (hf : ∀ i, f i ∈ F)
    (h : LinearIndependent k f) : LinearIndependent K f := by
  classical
  rw [linearIndependent_iff'] at h ⊢
  intro s c hc i hi
  have key : ∀ d : K, Algebra.trace k K (d * c i) = 0 := by
    intro d
    refine h s (fun j => Algebra.trace k K (d * c j)) ?_ i hi
    have h2 : ∀ σ : K ≃ₐ[k] K, ∑ j ∈ s, σ (d * c j) • f j = 0 := by
      intro σ
      have := congrArg (T σ) (congrArg (d • ·) hc)
      simp only [Finset.smul_sum, smul_zero, map_zero, map_sum, smul_smul, hT] at this
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => by rw [hF _ (hf j)]
    calc ∑ j ∈ s, Algebra.trace k K (d * c j) • f j
        = ∑ j ∈ s, ∑ σ : K ≃ₐ[k] K, σ (d * c j) • f j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← algebraMap_smul K, trace_eq_sum_automorphisms, Finset.sum_smul]
      _ = 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_eq_zero fun σ _ => h2 σ
  refine (traceForm_nondegenerate k K).1 (c i) fun d => ?_
  rw [Algebra.traceForm_apply, mul_comm]
  exact key d

end descent

section split

lemma inclR_inj (A : Type u) [Ring A] [Algebra k A] :
    Function.Injective fun a : A => (1 : K) ⊗ₜ[k] a :=
  Algebra.TensorProduct.includeRight_injective (R := k) (A := K) (B := A)
    (algebraMap k K).injective

lemma sg_repr {A : Type u} [Ring A] [Algebra k A] {ι : Type*} (b : Module.Basis ι k A)
    (σ : K ≃ₐ[k] K) (x : K ⊗[k] A) (i : ι) :
    (Algebra.TensorProduct.basis K b).repr (sg A σ x) i =
      σ ((Algebra.TensorProduct.basis K b).repr x i) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul r a => simp [Algebra.TensorProduct.basis_repr_tmul]

variable [FiniteDimensional k K] [IsGalois k K]

lemma fixed_tmul {A : Type u} [Ring A] [Algebra k A] {x : K ⊗[k] A}
    (h : ∀ σ : K ≃ₐ[k] K, sg A σ x = x) : ∃ a : A, x = 1 ⊗ₜ a := by
  let b := Module.Free.chooseBasis k A
  let B := Algebra.TensorProduct.basis K b
  have hc : ∀ i, ∃ r : k, algebraMap k K r = B.repr x i := by
    intro i
    have := (IsGalois.mem_bot_iff_fixed (F := k) (B.repr x i)).2 fun σ => by
      rw [← sg_repr, h]
    exact IntermediateField.mem_bot.1 this
  choose r hr using hc
  refine ⟨∑ i ∈ (B.repr x).support, r i • b i, ?_⟩
  conv_lhs => rw [← B.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hr, algebraMap_smul, TensorProduct.tmul_smul, Algebra.TensorProduct.basis_apply]

lemma split_simple {n : ℕ} (hn : 0 < n) {A : Type u} [Ring A] [Algebra k A]
    (φ : Matrix (Fin n) (Fin n) K ≃ₐ[K] K ⊗[k] A) : IsSimpleRing A := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hs : IsSimpleRing (K ⊗[k] A) := IsSimpleRing.of_ringEquiv φ.toRingEquiv inferInstance
  have : Nontrivial A := by
    by_contra hA
    rw [not_nontrivial_iff_subsingleton] at hA
    exact not_subsingleton (K ⊗[k] A) inferInstance
  refine isSimpleRing_iff_isTwoSided_imp.2 ⟨inferInstance, fun I hI => ?_⟩
  by_cases hI' : I = ⊤
  · exact Or.inr hI'
  left
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI'
  have : Nontrivial (K ⊗[k] (A ⧸ I)) := (inclR_inj (k := k) (K := K) (A ⧸ I)).nontrivial
  let f : K ⊗[k] A →ₐ[K] K ⊗[k] (A ⧸ I) :=
    Algebra.TensorProduct.map (AlgHom.id K K) (Ideal.Quotient.mkₐ k I)
  have hf : Function.Injective f := f.toRingHom.injective
  refine (Submodule.eq_bot_iff _).2 fun a ha => ?_
  apply inclR_inj (k := k) (K := K) A
  apply hf
  simp [f, Ideal.Quotient.eq_zero_iff_mem.2 ha]

lemma split_central {n : ℕ} {A : Type u} [Ring A] [Algebra k A] [Nontrivial A]
    (φ : Matrix (Fin n) (Fin n) K ≃ₐ[K] K ⊗[k] A) : Algebra.IsCentral k A := by
  have hs : Algebra.IsCentral K (K ⊗[k] A) := Algebra.IsCentral.of_algEquiv K _ _ φ
  refine ⟨fun x hx => ?_⟩
  have h1 : (1 : K) ⊗ₜ[k] x ∈ Subalgebra.center K (K ⊗[k] A) := by
    refine Subalgebra.mem_center_iff.2 fun y => ?_
    induction y with
    | zero => simp
    | add y z hy hz => rw [add_mul, mul_add, hy, hz]
    | tmul r a => simp [Subalgebra.mem_center_iff.1 hx a]
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (hs.out h1)
  have : Nontrivial (K ⊗[k] A) := (inclR_inj (k := k) (K := K) A).nontrivial
  have h2 : c ∈ (⊥ : IntermediateField k K) := by
    refine (IsGalois.mem_bot_iff_fixed c).2 fun σ => ?_
    apply (algebraMap K (K ⊗[k] A)).injective
    calc algebraMap K (K ⊗[k] A) (σ c) = sg A σ (algebraMap K (K ⊗[k] A) c) := by
          rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply]
          simp
      _ = algebraMap K (K ⊗[k] A) c := by rw [hc]; simp
  obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 h2
  refine Algebra.mem_bot.2 ⟨r, ?_⟩
  apply inclR_inj (k := k) (K := K) A
  simp only
  rw [← hc, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one (A := A),
    TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one]
  rfl

lemma mkCSA {n : ℕ} (hn : 0 < n) {A : Type u} [Ring A] [Algebra k A] [FiniteDimensional k A]
    (φ : Matrix (Fin n) (Fin n) K ≃ₐ[K] K ⊗[k] A) :
    ∃ C : SplitCSA k K n, Nonempty (C.1 ≃ₐ[k] A) := by
  have := split_simple hn φ
  have := split_central φ
  exact ⟨⟨{ AlgCat.of k A with }, ⟨φ.symm⟩⟩, ⟨AlgEquiv.refl⟩⟩

/-- injectivity -/
lemma rel_iso {n : ℕ} {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    {φ : Matrix (Fin n) (Fin n) K ≃ₐ[K] K ⊗[k] A} {ψ : Matrix (Fin n) (Fin n) K ≃ₐ[K] K ⊗[k] B}
    {a : (K ≃ₐ[k] K) → PGL(n, K)} (ha : Rel φ a) (hb : Rel ψ a) : Nonempty (A ≃ₐ[k] B) := by
  let E : K ⊗[k] A ≃ₐ[K] K ⊗[k] B := φ.symm.trans ψ
  have hE : ∀ σ x, E (sg A σ x) = sg B σ (E x) := by
    intro σ x
    obtain ⟨X, rfl⟩ := φ.surjective x
    obtain ⟨g, hg, h1⟩ := ha σ
    rw [h1]
    simp only [E, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    rw [hb.eq hg]
  have hone : ∀ (A : Type u) [Ring A] [Algebra k A] (σ : K ≃ₐ[k] K) (a : A),
      sg A σ (1 ⊗ₜ a) = 1 ⊗ₜ a := by intros; simp
  have h1 : ∀ a : A, ∃ b : B, E (1 ⊗ₜ a) = 1 ⊗ₜ b := fun a =>
    fixed_tmul fun σ => by rw [← hE, hone]
  have h2 : ∀ b : B, ∃ a : A, E.symm (1 ⊗ₜ b) = 1 ⊗ₜ a := fun b =>
    fixed_tmul fun σ => by
      apply E.injective
      rw [hE, AlgEquiv.apply_symm_apply, hone]
  let iA : A →ₐ[k] K ⊗[k] A := Algebra.TensorProduct.includeRight
  let iB : B →ₐ[k] K ⊗[k] B := Algebra.TensorProduct.includeRight
  let eA := AlgEquiv.ofInjective iA (inclR_inj A)
  let eB := AlgEquiv.ofInjective iB (inclR_inj B)
  have hr : iA.range.map ((E.restrictScalars k : K ⊗[k] A ≃ₐ[k] K ⊗[k] B) :
      K ⊗[k] A →ₐ[k] K ⊗[k] B) = iB.range := by
    ext y
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      obtain ⟨b, hb⟩ := h1 a
      exact ⟨b, hb.symm⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨a, ha⟩ := h2 b
      refine ⟨_, ⟨a, rfl⟩, ?_⟩
      change E (1 ⊗ₜ a) = 1 ⊗ₜ b
      rw [← ha, AlgEquiv.apply_symm_apply]
  exact ⟨((eA.trans ((E.restrictScalars k).subalgebraMap iA.range)).trans
    (Subalgebra.equivOfEq _ _ hr)).trans eB.symm⟩

/-- surjectivity -/
lemma exists_alg {n : ℕ} (a : Cocycle k K n) :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : FiniteDimensional k A)
      (φ : Matrix (Fin n) (Fin n) K ≃ₐ[K] K ⊗[k] A), Rel φ a.1 := by
  choose g hg using fun σ => Matrix.ProjGenLinGroup.mk_surjective (a.1 σ)
  let T : (K ≃ₐ[k] K) → Matrix (Fin n) (Fin n) K →ₐ[k] Matrix (Fin n) (Fin n) K := fun σ =>
    ((cjE (g σ)).toAlgHom.restrictScalars k).comp (σ.mapMatrix.toAlgHom)
  have hTd : ∀ σ X, T σ X = cj (g σ) (X.map σ) := fun σ X => rfl
  have hT : ∀ σ (c : K) v, T σ (c • v) = σ c • T σ v := by
    intro σ c v
    have : (c • v).map σ = σ c • v.map σ := by ext i j; simp
    rw [hTd, this, ← cjE_apply, map_smul, cjE_apply, ← hTd]
  have hm : ∀ σ τ v, T (σ * τ) v = T σ (T τ v) := by
    intro σ τ v
    rw [hTd, hTd, hTd, cj_map, ← cj_mul]
    refine (cj_of_mk_eq ?_ _).trans rfl
    rw [hg, a.2, map_mul, hg, ← hg τ]
    rfl
  have h1 : ∀ v, T 1 v = v := by
    intro v
    have hinj : Function.Injective (T 1) := by
      intro x y hxy
      have h3 : cjE (g 1) (x.map (1 : K ≃ₐ[k] K)) = cjE (g 1) (y.map (1 : K ≃ₐ[k] K)) := hxy
      have h4 := (cjE (g 1)).injective h3
      ext i j
      exact congrFun (congrFun h4 i) j
    apply hinj
    rw [← hm, one_mul]
  let F : Subalgebra k (Matrix (Fin n) (Fin n) K) :=
    ⨅ σ, AlgHom.equalizer (T σ) (AlgHom.id k _)
  have hF : ∀ v, v ∈ F ↔ ∀ σ, T σ v = v := by
    intro v
    simp only [F, Algebra.mem_iInf, AlgHom.mem_equalizer, AlgHom.id_apply]
  have : FiniteDimensional k (Matrix (Fin n) (Fin n) K) :=
    FiniteDimensional.trans k K (Matrix (Fin n) (Fin n) K)
  let μ : K ⊗[k] F →ₐ[K] Matrix (Fin n) (Fin n) K :=
    Algebra.TensorProduct.lift (Algebra.ofId K _) F.val fun c x => Algebra.commutes c _
  have hμ : ∀ (c : K) (x : F), μ (c ⊗ₜ x) = c • (x : Matrix (Fin n) (Fin n) K) := by
    intro c x
    rw [Algebra.smul_def]
    exact Algebra.TensorProduct.lift_tmul _ _ _ _ _
  have hinj : Function.Injective μ := by
    let b := Module.Free.chooseBasis k F
    let B := Algebra.TensorProduct.basis K b
    have hli : LinearIndependent K fun i => ((b i : F) : Matrix (Fin n) (Fin n) K) := by
      refine descent_li (fun σ => (T σ).toAddMonoidHom) hT (Subalgebra.toSubmodule F)
        (fun v hv => (hF v).1 hv) _ (fun i => (b i).2) ?_
      exact b.linearIndependent.map' (Subalgebra.toSubmodule F).subtype
        (Submodule.ker_subtype _)
    refine (injective_iff_map_eq_zero μ).2 fun x hx => ?_
    have h5 : Finsupp.linearCombination K
        (fun i => ((b i : F) : Matrix (Fin n) (Fin n) K)) (B.repr x) = 0 := by
      have h6 := Finsupp.apply_linearCombination K μ.toLinearMap B (B.repr x)
      rw [B.linearCombination_repr] at h6
      rw [← hx]
      refine Eq.trans ?_ h6.symm
      congr 2
      ext1 i
      simp [B, hμ]
    have h7 := linearIndependent_iff.1 hli _ h5
    exact B.repr.map_eq_zero_iff.1 h7
  have hsurj : Function.Surjective μ := by
    have hsp := descent_span (fun σ => (T σ).toAddMonoidHom) hT (Subalgebra.toSubmodule F)
      h1 hm (fun v hv => (hF v).2 hv)
    have : Submodule.span K ((Subalgebra.toSubmodule F : Submodule k _) : Set _) ≤
        LinearMap.range μ.toLinearMap := by
      refine Submodule.span_le.2 fun x hx => ⟨1 ⊗ₜ ⟨x, hx⟩, ?_⟩
      exact (hμ 1 ⟨x, hx⟩).trans (one_smul K x)
    rw [hsp, top_le_iff, LinearMap.range_eq_top] at this
    exact this
  let e := AlgEquiv.ofBijective μ ⟨hinj, hsurj⟩
  have he : ∀ σ x, e (sg F σ x) = T σ (e x) := by
    intro σ x
    change μ _ = T σ (μ x)
    induction x with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r x =>
      rw [hμ, hT, (hF _).1 x.2]
      simp [hμ]
  refine ⟨F, inferInstance, inferInstance, inferInstance, e.symm, fun σ => ⟨g σ, (hg σ).symm, fun X => ?_⟩⟩
  apply e.injective
  rw [he, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, hTd]

end split

lemma cj_add {n : ℕ} (g : GL (Fin n) K) (X Y : Matrix (Fin n) (Fin n) K) :
    cj g (X + Y) = cj g X + cj g Y := by
  simp only [cj, mul_add, add_mul]

lemma rel_tensor {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {A B : Type u} [Ring A] [Algebra k A]
    [Ring B] [Algebra k B]
    {φ : Matrix (Fin m) (Fin m) K ≃ₐ[K] K ⊗[k] A} {ψ : Matrix (Fin n) (Fin n) K ≃ₐ[K] K ⊗[k] B}
    {a : Cocycle k K m} {b : Cocycle k K n} (ha : Rel φ a.1) (hb : Rel ψ b.1) :
    ∃ χ : Matrix (Fin (m * n)) (Fin (m * n)) K ≃ₐ[K] K ⊗[k] (A ⊗[k] B),
      Rel χ (kronCocycle k K m n a b).1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let iA : K ⊗[k] A →ₐ[K] K ⊗[k] (A ⊗[k] B) :=
    Algebra.TensorProduct.map (AlgHom.id K K) Algebra.TensorProduct.includeLeft
  let iB : K ⊗[k] B →ₐ[K] K ⊗[k] (A ⊗[k] B) :=
    Algebra.TensorProduct.map (AlgHom.id K K) Algebra.TensorProduct.includeRight
  have hcomm : ∀ x y, Commute (iA x) (iB y) := by
    intro x y
    induction x with
    | zero => simp
    | add x z hx hz => rw [map_add]; exact hx.add_left hz
    | tmul r a =>
      induction y with
      | zero => simp
      | add y z hy hz => rw [map_add]; exact hy.add_right hz
      | tmul s b => simp [iA, iB, Commute, SemiconjBy, mul_comm]
  have hsA : ∀ σ x, sg (A ⊗[k] B) σ (iA x) = iA (sg A σ x) := by
    intro σ x
    induction x with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r a => simp [iA]
  have hsB : ∀ σ x, sg (A ⊗[k] B) σ (iB x) = iB (sg B σ x) := by
    intro σ x
    induction x with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r a => simp [iB]
  let Φ : Matrix (Fin m) (Fin m) K ⊗[K] Matrix (Fin n) (Fin n) K →ₐ[K] K ⊗[k] (A ⊗[k] B) :=
    Algebra.TensorProduct.lift (iA.comp φ.toAlgHom) (iB.comp ψ.toAlgHom) fun x y => hcomm _ _
  have hΦ : ∀ X Y, Φ (X ⊗ₜ Y) = iA (φ X) * iB (ψ Y) := by
    intro X Y; exact Algebra.TensorProduct.lift_tmul _ _ _ _ _
  let ρ : Matrix (Fin m) (Fin m) K ⊗[K] Matrix (Fin n) (Fin n) K ≃ₐ[K]
      Matrix (Fin (m * n)) (Fin (m * n)) K :=
    (Matrix.kroneckerAlgEquiv (Fin m) (Fin n) K).trans
      (Matrix.reindexAlgEquiv K K finProdFinEquiv)
  have hρ : ∀ X Y, ρ (X ⊗ₜ Y) =
      Matrix.reindexAlgEquiv K K finProdFinEquiv (Matrix.kronecker X Y) := by
    intro X Y
    rfl
  have hN : Nonempty (Fin (m * n)) := ⟨⟨0, Nat.mul_pos hm hn⟩⟩
  have hs : IsSimpleRing (Matrix (Fin m) (Fin m) K ⊗[K] Matrix (Fin n) (Fin n) K) :=
    IsSimpleRing.of_ringEquiv ρ.symm.toRingEquiv inferInstance
  have : Nontrivial (K ⊗[k] (A ⊗[k] B)) := by
    have : Nontrivial (K ⊗[k] A) := φ.symm.toEquiv.nontrivial
    have : Nontrivial (K ⊗[k] B) := ψ.symm.toEquiv.nontrivial
    have : Nontrivial A := by
      by_contra hA
      rw [not_nontrivial_iff_subsingleton] at hA
      exact not_subsingleton (K ⊗[k] A) inferInstance
    have : Nontrivial B := by
      by_contra hA
      rw [not_nontrivial_iff_subsingleton] at hA
      exact not_subsingleton (K ⊗[k] B) inferInstance
    infer_instance
  have hinj : Function.Injective Φ := Φ.toRingHom.injective
  have hsurj : Function.Surjective Φ := by
    intro z
    induction z with
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add _ _ _⟩
    | tmul r z =>
      induction z with
      | zero => exact ⟨0, by simp⟩
      | add x y hx hy =>
        obtain ⟨x, hx⟩ := hx
        obtain ⟨y, hy⟩ := hy
        exact ⟨x + y, by rw [map_add, hx, hy, TensorProduct.tmul_add]⟩
      | tmul a b =>
        refine ⟨φ.symm (r ⊗ₜ a) ⊗ₜ ψ.symm (1 ⊗ₜ b), ?_⟩
        rw [hΦ, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
        simp [iA, iB]
  let e := AlgEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  have hkr : ∀ (g : GL (Fin m) K) (h : GL (Fin n) K) X Y,
      ρ (cj g X ⊗ₜ cj h Y) = cj (kronGL K m n (g, h)) (ρ (X ⊗ₜ Y)) := by
    intro g h X Y
    have h1 : cj g X ⊗ₜ[K] cj h Y = (g.1 ⊗ₜ[K] h.1) * (X ⊗ₜ Y) * (g⁻¹.1 ⊗ₜ[K] h⁻¹.1) := by
      simp only [cj, Algebra.TensorProduct.tmul_mul_tmul]
    rw [h1, map_mul, map_mul, cj, ← map_inv, Prod.inv_mk]
    rfl
  have hmap : ∀ (σ : K ≃ₐ[k] K) X Y, ρ (X.map σ ⊗ₜ Y.map σ) = (ρ (X ⊗ₜ Y)).map σ := by
    intro σ X Y
    rw [hρ, hρ]
    ext i j
    simp [Matrix.kronecker]
  refine ⟨ρ.symm.trans e, fun σ => ?_⟩
  obtain ⟨g, hg, h1⟩ := ha σ
  obtain ⟨h, hh, h2⟩ := hb σ
  refine ⟨kronGL K m n (g, h), ?_, fun X => ?_⟩
  · change kronPGL K m n (a.1 σ, b.1 σ) = _
    rw [hg, hh]; rfl
  obtain ⟨z, rfl⟩ := ρ.surjective X
  have h3 : ∀ w, (ρ.symm.trans e) (ρ w) = Φ w := by
    intro w
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]; rfl
  induction z with
  | zero =>
    have : (0 : Matrix (Fin (m * n)) (Fin (m * n)) K).map σ = 0 := by ext i j; simp
    simp [cj, this]
  | add x y hx hy =>
    have : (ρ x + ρ y).map σ = (ρ x).map σ + (ρ y).map σ := by ext i j; simp
    rw [map_add, map_add, map_add, hx, hy, this, cj_add, map_add]
  | tmul X Y =>
    rw [h3, hΦ, map_mul, hsA, hsB, h1, h2, ← hmap, ← hkr, h3, hΦ]

lemma pos_of_split {n : ℕ} (A : SplitCSA k K n) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exfalso
    have h1 : Nontrivial (K ⊗[k] A.1) := (inclR_inj (k := k) (K := K) A.1).nontrivial
    have h2 : Nontrivial (Matrix (Fin 0) (Fin 0) K) := A.2.some.symm.toEquiv.nontrivial
    exact not_subsingleton (Matrix (Fin 0) (Fin 0) K) inferInstance
  · exact h

end OMA.P_mo_362373_c2

open OMA.P_mo_362373_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_362373_c2.main := by
  intro k K _ _ _ _ _
  choose a0 ha0 using fun (n : ℕ) (A : SplitCSA k K n) => exists_rel A.2.some.symm
  have hmk : ∀ (n : ℕ) (a b : Cocycle k K n),
      Quot.mk (Cohomologous k K n) a = Quot.mk _ b ↔ Cohomologous k K n a b :=
    fun n a b => (cohom_equiv n).quot_mk_eq_iff a b
  have hiso : ∀ n : ℕ, Equivalence fun A B : SplitCSA k K n => Nonempty (A.1 ≃ₐ[k] B.1) :=
    fun n => ⟨fun A => ⟨AlgEquiv.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩
  have htens : ∀ (m n : ℕ) (A : SplitCSA k K m) (B : SplitCSA k K n),
      ∃ C : SplitCSA k K (m * n), Nonempty (C.1 ≃ₐ[k] A.1 ⊗[k] B.1) := by
    intro m n A B
    obtain ⟨χ, -⟩ := rel_tensor (pos_of_split A) (pos_of_split B) (ha0 m A) (ha0 n B)
    exact mkCSA (Nat.mul_pos (pos_of_split A) (pos_of_split B)) χ
  choose tC htC using htens
  let θ : ∀ n : ℕ, CSAK k K n → H1 k K n := fun n =>
    Quot.lift (fun A => Quot.mk _ (a0 n A)) fun A B h =>
      Quot.sound (cohom_symm (rel_cohom (ha0 n A) (ha0 n B) h.some))
  let t : ∀ m n : ℕ, CSAK k K m → CSAK k K n → CSAK k K (m * n) := fun m n =>
    Quot.map₂ (tC m n)
      (fun A B B' h => ⟨((htC m n A B).some.trans
        (Algebra.TensorProduct.congr AlgEquiv.refl h.some)).trans (htC m n A B').some.symm⟩)
      (fun A A' B h => ⟨((htC m n A B).some.trans
        (Algebra.TensorProduct.congr h.some AlgEquiv.refl)).trans (htC m n A' B).some.symm⟩)
  have hbij : ∀ n : ℕ, 0 < n → Function.Bijective (θ n) := by
    intro n hn
    constructor
    · intro x y hxy
      obtain ⟨A, rfl⟩ := Quot.exists_rep x
      obtain ⟨B, rfl⟩ := Quot.exists_rep y
      obtain ⟨φ, hφ⟩ := rel_twist (ha0 n A) ((hmk n _ _).1 hxy)
      exact Quot.sound (rel_iso hφ (ha0 n B))
    · intro x
      obtain ⟨a, rfl⟩ := Quot.exists_rep x
      obtain ⟨A, _, _, _, φ, hφ⟩ := exists_alg a
      obtain ⟨C, ⟨e⟩⟩ := mkCSA hn φ
      exact ⟨Quot.mk _ C, Quot.sound (cohom_symm (rel_cohom (ha0 n C) hφ e))⟩
  have hsq : ∀ (m n : ℕ) x y, kronH1 k K m n (θ m x) (θ n y) = θ (m * n) (t m n x y) := by
    intro m n x y
    obtain ⟨A, rfl⟩ := Quot.exists_rep x
    obtain ⟨B, rfl⟩ := Quot.exists_rep y
    obtain ⟨χ, hχ⟩ := rel_tensor (pos_of_split A) (pos_of_split B) (ha0 m A) (ha0 n B)
    exact Quot.sound (rel_cohom (ha0 (m * n) (tC m n A B)) hχ (htC m n A B).some)
  refine ⟨θ, t, ?_, hbij, ?_, ?_⟩
  · intro n A a
    refine (hmk n (a0 n A) a).trans ⟨fun h => rel_twist (ha0 n A) h, ?_⟩
    rintro ⟨φ, hφ⟩
    exact cohom_symm (rel_cohom (φ := A.2.some.symm) (ψ := φ) (ha0 n A) hφ AlgEquiv.refl)
  · intro m n A B C
    refine ((hiso (m * n)).quot_mk_eq_iff (tC m n A B) C).trans ⟨?_, ?_⟩
    · rintro ⟨e⟩
      exact ⟨e.symm.trans (htC m n A B).some⟩
    · rintro ⟨e⟩
      exact ⟨(htC m n A B).some.trans e.symm⟩
  · intro m n hm hn f
    constructor
    · intro h
      funext x y
      obtain ⟨x, rfl⟩ := (hbij m hm).2 x
      obtain ⟨y, rfl⟩ := (hbij n hn).2 y
      rw [h, hsq]
    · rintro rfl
      exact hsq m n
