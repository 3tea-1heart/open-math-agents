import OMAStatements.S_mo_238530

open scoped Manifold
open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_238530

noncomputable section

variable {E H P : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] [TopologicalSpace P] [ChartedSpace H P]
  (I : ModelWithCorners ℂ E H) (ρ : ℂˣ → P → P) (R : P → P → Prop)

-- 伸缩两倍的拉回算子在 n 次部分上的特征值是 2^n。
private lemma independentPieces : iSupIndep (piece I ρ R) := by
  let t : ℂˣ := Units.mk0 2 (by norm_num)
  let D : Module.End ℂ (P → ℂ) :=
    { toFun := fun f p ↦ f (ρ t p)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective (fun n : ℕ ↦ (2 : ℂ) ^ n) := by
    intro i j hij
    apply (pow_right_strictMono₀ (show (1 : ℕ) < 2 by decide)).injective
    change (2 : ℂ) ^ i = (2 : ℂ) ^ j at hij
    change (2 : ℕ) ^ i = (2 : ℕ) ^ j
    exact_mod_cast hij
  have hind := D.eigenspaces_iSupIndep.comp hinj
  let u := (sectionRing I ρ R).val
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hind ⊢
  intro s f hf hsum i hi
  have hz : ∑ j ∈ s, u (f j) = 0 := by rw [← map_sum, hsum, map_zero]
  apply Subtype.ext
  refine hind s (fun j ↦ u (f j)) ?_ hz i hi
  intro j hj
  apply Module.End.mem_eigenspace_iff.mpr
  exact funext (hf j hj t)

-- 由生成元的权重证明所有齐次部分张成整个截面环。
private abbrev grading : GradedAlgebra (piece I ρ R) := by
  let A := sectionRing I ρ R
  let M := piece I ρ R
  letI : SetLike.GradedMonoid M := {
    one_mem := by
      intro t p
      change (1 : ℂ) = (t : ℂ) ^ 0 * 1
      rw [pow_zero, one_mul]
    mul_mem := by
      intro i j f g hf hg t p
      change f.val (ρ t p) * g.val (ρ t p) = (t : ℂ) ^ (i+j) * (f.val p * g.val p)
      rw [hf t p, hg t p, pow_add, mul_mul_mul_comm] }
  refine (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (A := M) (independentPieces I ρ R) ?_).gradedAlgebra
  rw [Submodule.iSup_eq_toSubmodule_range]
  let S := (DirectSum.coeAlgHom M).range
  have h : A ≤ S.map A.val := by
    apply Algebra.adjoin_le
    intro f hf
    obtain ⟨n, hn⟩ := hf.2.2
    let g : A := ⟨f, Algebra.subset_adjoin hf⟩
    let w : M n := ⟨g, hn⟩
    exact ⟨g, ⟨_, DirectSum.coeAlgHom_of M n w⟩, rfl⟩
  apply top_unique
  intro f _
  obtain ⟨g, hg, he⟩ := h f.property
  have hgf : g = f := Subtype.ext he
  exact hgf ▸ hg

private lemma holomorphic (f : sectionRing I ρ R) :
    MDifferentiable I 𝓘(ℂ, ℂ) f.val := by
  refine Algebra.adjoin_induction (p := fun g _ ↦ MDifferentiable I 𝓘(ℂ, ℂ) g)
    (fun _ hg ↦ hg.1) ?_ (fun _ _ _ _ ha hb ↦ ha.add hb)
    (fun _ _ _ _ ha hb ↦ ha.mul hb) f.property
  intro r
  exact mdifferentiable_const (c := r)

variable {F K Q : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace K] [TopologicalSpace Q] [ChartedSpace K Q]
  (J : ModelWithCorners ℂ F K) (σ : ℂˣ → Q → Q) (T : Q → Q → Prop)

-- 全纯且与伸缩相容的映射给出截面环的拉回。
private def pull (h : Q → P) (hd : MDifferentiable J I h)
    (he : ∀ t q, h (σ t q) = ρ t (h q))
    (hr : ∀ p q, T p q → R (h p) (h q)) :
    sectionRing I ρ R →ₐ[ℂ] sectionRing J σ T := by
  let φ : (P → ℂ) →ₐ[ℂ] (Q → ℂ) :=
    { toFun := fun f ↦ f ∘ h
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have hle : sectionRing I ρ R ≤ (sectionRing J σ T).comap φ := by
    apply Algebra.adjoin_le
    rintro f ⟨hf, hglue, n, hn⟩
    change f ∘ h ∈ sectionRing J σ T
    refine Algebra.subset_adjoin ⟨hf.comp hd, fun p q hpq ↦ hglue _ _ (hr p q hpq), n, ?_⟩
    intro t q
    change f (h (σ t q)) = (t : ℂ) ^ n * f (h q)
    rw [he, hn]
  exact (φ.comp (sectionRing I ρ R).val).codRestrict _ (fun f ↦ hle f.property)

end

section

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  {𝒜 : ℕ → Submodule ℂ A} {ℬ : ℕ → Submodule ℂ B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

open HomogeneousIdeal

private lemma irrelevant_le_image (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒜)
    (h : ∀ y, f (g y) = y) :
    irrelevant ℬ ≤ (irrelevant 𝒜).map f := by
  apply (irrelevant_le ℬ).mpr
  intro i hi y hy
  have hm : g y ∈ irrelevant 𝒜 := mem_irrelevant_of_mem 𝒜 hi (g.map_mem hy)
  change y ∈ Ideal.map f (irrelevant 𝒜).toIdeal
  rw [← h y]
  exact Ideal.mem_map_of_mem f hm

private lemma projIso (e : A ≃ₐ[ℂ] B) (h : ∀ n x, e x ∈ ℬ n ↔ x ∈ 𝒜 n) :
    Nonempty (Proj ℬ ≅ Proj 𝒜) := by
  let f : 𝒜 →+*ᵍ ℬ := ⟨e.toRingEquiv.toRingHom, fun {n x} hx ↦ (h n x).mpr hx⟩
  let g : ℬ →+*ᵍ 𝒜 := ⟨e.symm.toRingEquiv.toRingHom, fun {n y} hy ↦
    (h n (e.symm y)).mp (by simpa only [e.apply_symm_apply] using hy)⟩
  have hfg : ∀ y, f (g y) = y := e.apply_symm_apply
  have hgf : ∀ x, g (f x) = x := e.symm_apply_apply
  have hf := irrelevant_le_image f g hfg
  have hg := irrelevant_le_image g f hgf
  refine ⟨⟨Proj.map f hf, Proj.map g hg, ?_, ?_⟩⟩
  · have he : f.comp g = GradedRingHom.id ℬ := GradedRingHom.ext hfg
    rw [← Proj.map_comp]
    simp only [he, Proj.map_id]
  · have he : g.comp f = GradedRingHom.id 𝒜 := GradedRingHom.ext hgf
    rw [← Proj.map_comp]
    simp only [he, Proj.map_id]

end

end OMA.S_mo_238530

open OMA.S_mo_238530

theorem OMA.solution : type_of% @OMA.S_mo_238530.main := by
  intro V E _ _ _ _ _ X U _ _ _ _ _ _ _ Γ I J ρ σ R T
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let u := pull I ρ R J σ T Prod.snd mdifferentiable_snd (fun _ _ ↦ rfl)
    (fun _ _ h ↦ h.2)
  let v := pull J σ T I ρ R (fun p ↦ (x₀, p))
    (mdifferentiable_const.prodMk mdifferentiable_id) (fun _ _ ↦ rfl)
    (fun _ _ h ↦ ⟨rfl, h⟩)
  have hvu : Function.LeftInverse v u := fun _ ↦ rfl
  -- 固定一个标架 p 后，截面在紧连通因子 X 上的系数是常数。
  have huv : Function.RightInverse v u := by
    intro g
    apply Subtype.ext
    funext ⟨x, p⟩
    have hd : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, ℂ) (fun y ↦ g.val (y, p)) :=
      (holomorphic J σ T g).comp (mdifferentiable_id.prodMk mdifferentiable_const)
    exact hd.apply_eq_of_compactSpace x₀ x
  let e := AlgEquiv.ofBijective u ⟨hvu.injective, huv.surjective⟩
  have hw : ∀ n f, e f ∈ piece J σ T n ↔ f ∈ piece I ρ R n := by
    intro n f
    exact ⟨fun h t p ↦ h t (x₀, p), fun h t q ↦ h t q.2⟩
  let a := grading I ρ R
  let b := grading J σ T
  exact ⟨⟨e, fun _ _ _ ↦ rfl, hw⟩, ⟨a, b, projIso e hw⟩⟩
