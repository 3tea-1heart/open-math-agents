import OMAStatements.S_fontaine_mazur_conjecture

open OMA.S_fontaine_mazur_conjecture

namespace ArtinRealization

private theorem continuous_tate_inv (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (r : ℤ) :
    Continuous fun g => (↑((tateCharacter K p r g)⁻¹) : PadicAlgCl p) := by
  exact (continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp
    (PadicInt.isOpenEmbedding_coe.continuous.comp
      (Units.continuous_val.comp
        (((cyclotomicCharacter.continuous p K (AlgebraicClosure K)).zpow r).inv)))

variable {E G V : Type} [Field E] [Group G] [AddCommGroup V] [Module E V]

private def untwist (ρ : Representation E G V) (χ : G →* Eˣ) :
    Representation E G V where
  toFun g := (χ g)⁻¹ • ρ g
  map_one' := by simp
  map_mul' g h := by
    ext v
    rw [map_mul, map_mul, mul_inv_rev]
    simp only [LinearMap.smul_apply, Module.End.mul_apply, mul_smul, Units.smul_def, map_smul]

/-- 有限像在逐点收敛拓扑中离散，故单位元的原像是开集。 -/
private theorem open_kernel [TopologicalSpace G] [TopologicalSpace V] [T1Space V]
    (ψ : Representation E G V) (hc : ∀ v, Continuous fun g => ψ g v)
    (hf : (Set.range fun g v => ψ g v).Finite) :
    IsOpen (ψ.ker : Set G) := by
  let f : G → V → V := fun g v => ψ g v
  have he : (ψ.ker : Set G) = f ⁻¹' (Set.range f \ {id})ᶜ := by
    ext g
    change ψ g = 1 ↔ ¬ (f g ∈ Set.range f ∧ f g ∉ ({id} : Set (V → V)))
    rw [and_iff_right (Set.mem_range_self g), Set.mem_singleton_iff, not_not]
    constructor
    · intro h
      funext v
      change ψ g v = v
      rw [h, Module.End.one_apply]
    · intro h
      exact LinearMap.ext (congrFun h)
  rw [he]
  exact (hf.sdiff (t := {id})).isClosed.isOpen_compl.preimage (continuous_pi hc)

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

/-- 用核的固定域，使两个自同构在该域上一致时诱导相同的算子。 -/
private theorem field_of_kernel (ψ : Representation E Gal(Ω/K) V)
    (ho : IsOpen (ψ.ker : Set Gal(Ω/K))) :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ IsGalois K L ∧
      ∀ a b : Gal(Ω/K), (∀ y : L, a y = b y) → ψ a = ψ b := by
  let H : ClosedSubgroup Gal(Ω/K) := ⟨ψ.ker, ψ.ker.isClosed_of_isOpen ho⟩
  let L := IntermediateField.fixedField ψ.ker
  have hL : L.fixingSubgroup = ψ.ker := InfiniteGalois.fixingSubgroup_fixedField H
  have hfg := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L).mp (by
    rw [hL]
    exact ⟨ho, ψ.normal_ker⟩)
  refine ⟨L, hfg.1, hfg.2, ?_⟩
  intro a b hab
  rw [ψ.eq_iff, ← hL, IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  have h : a y = b y := hab ⟨y, hy⟩
  rw [AlgEquiv.mul_apply, h, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

private theorem exists_lifts (L : IntermediateField K Ω) :
    ∃ σ : (L →ₐ[K] Ω) → Gal(Ω/K), ∀ x (y : L), σ x y = x y := by
  refine ⟨fun x => AlgEquiv.ofBijective (x.liftNormal Ω)
    (AlgHom.normal_bijective K Ω Ω _), ?_⟩
  intro x y
  exact (x.liftNormal_commutes Ω y).trans (RingHom.id_apply _)

private theorem map_unit_apply {X : Type} (i : V →ₗ[E] (X → E)) (u : Eˣ) (v : V) (x : X) :
    i (u • v) x = u • i v x :=
  congrFun (i.map_smul (u : E) v) x

/-- 矩阵系数给出等变映射。它在某一点非零，故不可约性迫使核为零。 -/
private theorem embed [Nontrivial V]
    (ρ : Representation E Gal(Ω/K) V) (χ : Gal(Ω/K) →* Eˣ)
    (hirr : ρ.IsIrreducible) (ho : IsOpen ((untwist ρ χ).ker : Set Gal(Ω/K))) :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ IsGalois K L ∧
      ∃ i : V →ₗ[E] ((L →ₐ[K] Ω) → E), Function.Injective i ∧
        ∀ g v x, i (ρ g v) x = χ g • i v ((g⁻¹).toAlgHom.comp x) := by
  let ψ := untwist ρ χ
  obtain ⟨L, hfin, hgal, hres⟩ := field_of_kernel ψ ho
  obtain ⟨σ, hσ⟩ := exists_lifts L
  obtain ⟨w, hw⟩ := exists_ne (0 : V)
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero E hw
  let i : V →ₗ[E] ((L →ₐ[K] Ω) → E) :=
    LinearMap.pi fun x => ℓ.comp (ψ (σ x)⁻¹)
  have hcoord (v : V) (x : L →ₐ[K] Ω) : i v x = ℓ (ψ (σ x)⁻¹ v) := rfl
  have he (g : Gal(Ω/K)) (v : V) (x : L →ₐ[K] Ω) :
      i (ψ g v) x = i v ((g⁻¹).toAlgHom.comp x) := by
    have hs : ψ (σ ((g⁻¹).toAlgHom.comp x)) = ψ (g⁻¹ * σ x) := by
      apply hres
      intro y
      rw [hσ, AlgEquiv.mul_apply, hσ]
      rfl
    rw [hcoord, hcoord]
    apply congrArg ℓ
    symm
    rw [ψ.inv_apply_eq_iff, hs, map_mul, Module.End.mul_apply,
        ψ.self_inv_apply, ψ.inv_self_apply]
  have he' (g : Gal(Ω/K)) (v : V) (x : L →ₐ[K] Ω) :
      i (ρ g v) x = χ g • i v ((g⁻¹).toAlgHom.comp x) := by
    rw [← he g v x]
    change i (ρ g v) x = χ g • i ((χ g)⁻¹ • ρ g v) x
    rw [map_unit_apply, smul_inv_smul]
  refine ⟨L, hfin, hgal, i, ?_, he'⟩
  let W : Subrepresentation ρ := {
    toSubmodule := LinearMap.ker i
    apply_mem_toSubmodule := by
      intro g v hv
      change i v = 0 at hv
      change i (ρ g v) = 0
      funext x
      rw [he', hv, Pi.zero_apply, smul_zero, Pi.zero_apply] }
  rcases eq_bot_or_eq_top W with h | h
  · exact LinearMap.ker_eq_bot.mp (congrArg Subrepresentation.toSubmodule h)
  · have hmem : ψ (σ L.val) w ∈ W := by
      rw [h]
      exact Submodule.mem_top
    have hz : i (ψ (σ L.val) w) = 0 := hmem
    apply False.elim
    apply hℓ
    have hx := congrFun hz L.val
    rwa [hcoord, ψ.inv_self_apply, Pi.zero_apply] at hx

/-- 反向只用到几何点有限。解扭后的算子完全由点集上的置换决定。 -/
private theorem finite_of_embedding {X : Type} [Finite X]
    (ρ : Representation E G V) (χ : G →* Eˣ) (act : G → X → X)
    (i : V →ₗ[E] (X → E)) (hi : Function.Injective i)
    (he : ∀ g v x, i (ρ g v) x = χ g • i v (act g x)) :
    (Set.range fun g v => (χ g)⁻¹ • ρ g v).Finite := by
  let F : (X → X) → V → V := fun t v => Function.invFun i (fun x => i v (t x))
  apply (Set.finite_range F).subset
  rintro _ ⟨g, rfl⟩
  refine ⟨act g, ?_⟩
  funext v
  have h : (fun x => i v (act g x)) = i ((χ g)⁻¹ • ρ g v) := by
    funext x
    rw [map_unit_apply, he, inv_smul_smul]
  unfold F
  rw [h, Function.leftInverse_invFun hi]

end ArtinRealization

open ArtinRealization

theorem OMA.solution : type_of% @OMA.S_fontaine_mazur_conjecture.main := by
  intro K _ _ p _ n _ ρ hc hirr r
  let χ := tateCharacter K p r
  constructor
  · intro hf
    apply embed ρ χ hirr
    apply open_kernel (untwist ρ χ) _ hf
    intro v
    exact (continuous_tate_inv K p r).smul (hc v)
  · rintro ⟨L, hfin, _, i, hi, he⟩
    exact finite_of_embedding ρ χ (fun g (x : L →ₐ[K] AlgebraicClosure K) =>
      (g⁻¹).toAlgHom.comp x) i hi he
