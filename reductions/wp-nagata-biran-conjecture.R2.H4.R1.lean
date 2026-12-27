import OMAReductions.R_wp_nagata_biran_conjecture_R2
/-!
Adapted under Apache License 2.0 from:
OpenAI, openai/math (https://github.com/openai/math,
commit 0364b3e0, license Apache-2.0),
paths lean/OAI/AlgebraicGeometry/Seshadri/*.lean.
-/

namespace OAI
section -- MOD 0: OAI.AlgebraicGeometry.Seshadri.Cohomology.AffineDenominators
section
noncomputable section
section
noncomputable section
universe u
open TopCat AlgebraicGeometry TopologicalSpace CategoryTheory Opposite
open PrimeSpectrum
namespace MaximalSeshadri.AffineDenominators
variable {R : CommRingCat.{u}} (M : (Spec R).Modules)
public def s_p0_basicOpen (element : R) : (Spec R).Opens := PrimeSpectrum.basicOpen element
lemma s_p0_basicOpen_mul (left right : R) :
    s_p0_basicOpen (left * right) = s_p0_basicOpen left ⊓ s_p0_basicOpen right :=
  PrimeSpectrum.basicOpen_mul left right
lemma s_p0_basicOpen_mul_le_left (left right : R) :
    s_p0_basicOpen (left * right) ≤ s_p0_basicOpen left :=
  PrimeSpectrum.basicOpen_mul_le_left left right
lemma s_p0_basicOpen_mul_le_right (left right : R) :
    s_p0_basicOpen (left * right) ≤ s_p0_basicOpen right :=
  PrimeSpectrum.basicOpen_mul_le_right left right
lemma s_p0_moduleIsSheaf :
    CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology (Spec R)) M.presheaf :=
  M.isSheaf
public structure Aux (V : (Spec R).Opens) where
  existence (f : R) (hf : s_p0_basicOpen f ≤ V) (s : Γ(M, s_p0_basicOpen f)) :
    ∃ (n : ℕ) (t : Γ(M, V)), M.presheaf.map (homOfLE hf).op t = f ^ n • s
  uniqueness (f : R) (hf : s_p0_basicOpen f ≤ V) (t : Γ(M, V)) :
    M.presheaf.map (.op <| homOfLE hf) t = (0 : Γ(M, s_p0_basicOpen f)) →
    ∃ (n : ℕ), f ^ n • t = 0
lemma Aux.of_le {M : (Spec R).Modules} {V : (Spec R).Opens} (g : R) (hg : s_p0_basicOpen g ≤ V)
    (hV : Aux M V) :
    Aux M (s_p0_basicOpen g) where
  existence f hfg s := by
    obtain ⟨n, t, ht⟩ := hV.existence f (le_trans hfg hg) s
    use n, M.presheaf.map (homOfLE hg).op t
    simp [← M.presheaf.map_comp_apply, ← op_comp, homOfLE_comp, ht]
  uniqueness f hfg t ht := by
    obtain ⟨n, t', ht'⟩ := hV.existence g hg t
    obtain ⟨m, hm⟩ := hV.uniqueness _ (le_trans hfg hg) t' <| by
      rw [← homOfLE_comp hfg hg, op_comp, M.presheaf.map_comp_apply, ht', M.map_smul_Spec, ht]
      simp
    refine ⟨m, ((M.isSMulRegular_of_le_basicOpen (U := s_p0_basicOpen g) (f := g)
      le_rfl).pow n).right_eq_zero_of_smul ?_⟩
    simp [smul_comm, ← ht', ← M.map_smul_Spec, hm]
lemma Aux.of_eq_iSup_basicOpen {M : (Spec R).Modules} (V : (Spec R).Opens)
    {ι : Type*} [Finite ι] (g : ι → R) (hg : V = ⨆ i, s_p0_basicOpen (g i))
    (h₁ : ∀ (i : ι), Aux M (s_p0_basicOpen (g i))) :
    Aux M V := by
  have h₂ (i j : ι) : Aux M (s_p0_basicOpen (g i * g j)) :=
    .of_le _ (s_p0_basicOpen_mul_le_left _ _) (h₁ i)
  have hgle (i : ι) : s_p0_basicOpen (g i) ≤ V := by rw [hg]; exact le_iSup_of_le _ le_rfl
  have hug (i : ι) (m : ℕ) :
      IsUnit (algebraMap R (Module.End R Γ(M, s_p0_basicOpen (g i))) (g i ^ m)) := by
    rw [map_pow]
    exact (Scheme.Modules.isUnit_algebraMap_end_of_le_basicOpen (g i) le_rfl).pow m
  refine ⟨fun f hf s ↦ ?_, fun f hf t hs ↦ ?_⟩
  · have hfgi (i : ι) : s_p0_basicOpen (f * g i) ≤ s_p0_basicOpen (g i) := s_p0_basicOpen_mul_le_right f (g i)
    let s' (i : ι) : Γ(M, s_p0_basicOpen (f * g i)) :=
      M.presheaf.map (homOfLE <| s_p0_basicOpen_mul_le_left f (g i)).op s
    obtain ⟨N, t, ht⟩ : ∃ (N : ℕ) (t : ∀ i, Γ(M, s_p0_basicOpen (g i))),
        ∀ i, f ^ N • s' i = M.presheaf.map (homOfLE (s_p0_basicOpen_mul_le_right f (g i))).op (t i) := by
      have (i : ι) : ∃ (n : ℕ) (t : Γ(M, s_p0_basicOpen (g i))),
          f ^ n • s' i = M.presheaf.map (homOfLE (hfgi i)).op t := by
        obtain ⟨n, t', ht'⟩ := (h₁ i).existence (f * g i) (hfgi i) (s' i)
        rw [mul_pow, mul_smul, smul_comm] at ht'
        obtain ⟨ψ, hψ⟩ := IsUnit.exists_right_inv (hug i n)
        use n, ψ t'
        apply (M.isSMulRegular_of_le_basicOpen (U := s_p0_basicOpen (f * g i))
          (s_p0_basicOpen_mul_le_right f (g i))).pow n
        dsimp
        rw [← ht', ← Scheme.Modules.map_smul_Spec]
        congr 1
        exact congr($hψ t').symm
      choose n t' ht' using this
      have (i : ι) : n i ≤ ⨆ i, n i := le_ciSup (Finite.bddAbove_range _) _
      have hN (i : ι) : ⨆ i, n i = ((⨆ i, n i) - n i) + n i := by grind
      refine ⟨⨆ i, n i, fun i ↦ f ^ ((⨆ i, n i) - n i) • t' i, fun i ↦ ?_⟩
      conv_lhs => rw [hN i]
      rw [pow_add, mul_smul, ht', M.map_smul_Spec]
    obtain ⟨K, hK⟩ : ∃ (K : ℕ), ∀ (i j : ι),
        M.presheaf.map (homOfLE (s_p0_basicOpen_mul_le_left (g i) (g j))).op (f ^ K • t i) =
          M.presheaf.map (homOfLE (s_p0_basicOpen_mul_le_right (g i) (g j))).op (f ^ K • t j) := by
      have (i j : ι) : ∃ (m : ℕ),
          M.presheaf.map (homOfLE (s_p0_basicOpen_mul_le_left (g i) (g j))).op (f ^ m • t i) =
            M.presheaf.map (homOfLE (s_p0_basicOpen_mul_le_right (g i) (g j))).op (f ^ m • t j) := by
        have := (h₂ i j).uniqueness (f * (g i * g j)) (s_p0_basicOpen_mul_le_right _ _)
          (M.presheaf.map (homOfLE (s_p0_basicOpen_mul_le_left (g i) (g j))).op (t i) -
            M.presheaf.map (homOfLE (s_p0_basicOpen_mul_le_right (g i) (g j))).op (t j)) ?_
        · obtain ⟨m, hm⟩ := this
          use m
          apply (M.isSMulRegular_of_le_basicOpen (U := s_p0_basicOpen (g i * g j))
            (f := g i * g j) le_rfl).pow m
          simpa [M.map_smul_Spec _ (f ^ m), ← mul_smul, ← mul_smul, ← mul_pow, ← mul_comm f,
            smul_sub, sub_eq_zero] using hm
        · have hfgigi : s_p0_basicOpen (f * (g i * g j)) ≤ s_p0_basicOpen (f * g i) := by
            rw [← mul_assoc]
            exact s_p0_basicOpen_mul_le_left _ _
          have hfgigj : s_p0_basicOpen (f * (g i * g j)) ≤ s_p0_basicOpen (f * g j) := by
            rw [mul_comm (g i) (g j), ← mul_assoc]
            exact s_p0_basicOpen_mul_le_left _ _
          rw [map_sub, ← M.presheaf.map_comp_apply, ← op_comp, ← M.presheaf.map_comp_apply,
            ← op_comp, homOfLE_comp, homOfLE_comp, ← homOfLE_comp hfgigi (hfgi i),
            ← homOfLE_comp hfgigj (hfgi j), op_comp, M.presheaf.map_comp_apply, ← ht i,
            M.map_smul_Spec, ← M.presheaf.map_comp_apply, ← op_comp, homOfLE_comp, op_comp,
            M.presheaf.map_comp_apply, ← ht j, M.map_smul_Spec, ← M.presheaf.map_comp_apply,
            ← op_comp, homOfLE_comp]
          simp
      choose m hm using this
      let K := ⨆ i, ⨆ j, m i j
      refine ⟨K, fun i j ↦ ?_⟩
      have : m i j ≤ K :=
        le_ciSup_of_le (Finite.bddAbove_range _) i (le_ciSup (Finite.bddAbove_range _) _)
      have : K = (K - m i j) + m i j := by lia
      rw [this, pow_add, mul_smul, mul_smul, M.map_smul_Spec, M.map_smul_Spec _ (f ^ (K - m i j)),
        hm i j]
    refine ⟨N + K, ?_⟩
    have := TopCat.Sheaf.existsUnique_gluing' ⟨_, s_p0_moduleIsSheaf M⟩ (fun i ↦ s_p0_basicOpen (g i)) V
      (fun i ↦ homOfLE (by rw [hg]; exact le_iSup_of_le _ le_rfl)) (by simp [hg])
      (fun i ↦ f ^ K • t i) ?_
    · obtain ⟨a, ha, -⟩ := this
      use a
      refine TopCat.Sheaf.eq_of_locally_eq' ⟨_, s_p0_moduleIsSheaf M⟩ (fun i ↦ s_p0_basicOpen (f * g i)) _
          (fun i ↦ homOfLE (s_p0_basicOpen_mul_le_left f (g i))) ?_ _ _ ?_
      · rw [left_eq_inf.mpr hf, hg, inf_iSup_eq]
        simp_rw [s_p0_basicOpen_mul]
        exact le_rfl
      · intro i
        rw [← M.presheaf.map_comp_apply, ← op_comp, homOfLE_comp,
          ← homOfLE_comp (s_p0_basicOpen_mul_le_right _ _) (hgle i), op_comp, M.presheaf.map_comp_apply,
          M.map_smul_Spec, ha, M.map_smul_Spec, pow_add, mul_smul, smul_comm, ht i]
    · intro i j
      have : Function.Injective (M.presheaf.map (eqToHom <| (s_p0_basicOpen_mul (g i) (g j))).op) :=
        ConcreteCategory.injective_of_mono_of_preservesPullback _
      apply this
      dsimp [Opens.infLELeft, Opens.infLERight]
      simp_rw [← M.presheaf.map_comp_apply, ← op_comp, eqToHom_comp_homOfLE]
      exact hK i j
  · have (i : ι) : ∃ (n : ℕ), M.presheaf.map (homOfLE (hgle i)).op (f ^ n • t) = 0 := by
      have := (h₁ i).uniqueness (f * g i) (s_p0_basicOpen_mul_le_right f (g i))
        (M.presheaf.map (homOfLE (hgle i)).op t) ?_
      · obtain ⟨n, hn⟩ := this
        use n
        rw [mul_pow, mul_comm, mul_smul, ← Scheme.Modules.map_smul_Spec] at hn
        exact ((M.isSMulRegular_of_le_basicOpen (U := s_p0_basicOpen (g i))
          (f := g i) le_rfl).pow n).right_eq_zero_of_smul hn
      · rw [← M.presheaf.map_comp_apply, ← op_comp, homOfLE_comp,
          ← homOfLE_comp ((s_p0_basicOpen_mul_le_left f (g i))) hf, op_comp, M.presheaf.map_comp_apply]
        simp [hs]
    choose n hn using this
    use ⨆ i, n i
    apply TopCat.Sheaf.eq_of_locally_eq' ⟨_, s_p0_moduleIsSheaf M⟩ (fun i ↦ s_p0_basicOpen (g i)) _
      (fun i ↦ homOfLE (by rw [hg]; exact le_iSup_of_le _ le_rfl))
    · simp [hg]
    · intro i
      have : n i ≤ ⨆ i, n i := le_ciSup (Finite.bddAbove_range _) _
      have : ⨆ i, n i = ((⨆ i, n i) - n i) + n i := by lia
      rw [this, pow_add, mul_smul, Scheme.Modules.map_smul_Spec, hn i]
      simp
lemma isLocalizing_iff_aux (M : (Spec R).Modules) :
    IsLocalizing (modulesSpecToSheaf.obj M) ↔ Aux M ⊤ := by
  let φ (f : R) := ((modulesSpecToSheaf.obj M).obj.map (s_p0_basicOpen f).leTop.op).hom
  refine ⟨fun h ↦ ?_, fun h f ↦ IsLocalizedModule.Away.mk_of_addCommGroup ?_ ?_ ?_⟩
  · have hf (f : R) : IsLocalizedModule.Away f (φ f) := h f
    refine ⟨fun f hle s ↦ ?_, fun f hle s hs ↦ ?_⟩
    · obtain ⟨n, y, hy⟩ := (hf f).surj _ _ s
      use n, y, hy.symm
    · obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (.powers f) (φ f)).mp hs
      use n, hn
  · exact Scheme.Modules.isUnit_algebraMap_end_of_le_basicOpen f le_rfl
  · intro x
    obtain ⟨n, t, ht⟩ := h.existence f le_top x
    use n, t, ht.symm
  · intro x hx
    obtain ⟨n, hn⟩ := h.uniqueness _ _ _ hx
    use n, hn
theorem aux_of_isCompact (V : (Spec R).Opens) (hV : IsCompact (V : Set (Spec R)))
    (h : IsLocalizing (modulesSpecToSheaf.obj M)) : Aux M V := by
  obtain ⟨ι, hι, g, hg⟩ := PrimeSpectrum.isBasis_basic_opens.exists_iSup_eq_of_isCompact V hV
  let := hι
  exact Aux.of_eq_iSup_basicOpen V g hg (fun i =>
    Aux.of_le (g i) le_top ((isLocalizing_iff_aux M).mp h))
variable {M}
public def res (U V : (Spec R).Opens) (h : U ≤ V) : Γ(M,V) →ₗ[R] Γ(M,U) :=
  ((modulesSpecToSheaf.obj M).obj.map (homOfLE h).op).hom
lemma res_comp {U V W : (Spec R).Opens} (h : U ≤ V) (k : V ≤ W) (s : Γ(M,W)) :
    res U V h (M := M) (res V W k s) = res U W (h.trans k) s := by
  exact (M.presheaf.map_comp_apply (homOfLE k).op (homOfLE h).op s).symm
lemma eq_zero_of_cover {ι : Type*} (g : ι → R) (U : (Spec R).Opens)
    (hU : U = ⨆ i, s_p0_basicOpen (g i)) (s : Γ(M,U))
    (h : ∀ i, res (s_p0_basicOpen (g i)) U (hU ▸ le_iSup_of_le i le_rfl) s = 0) : s = 0 := by
  apply TopCat.Sheaf.eq_of_locally_eq' ⟨_, s_p0_moduleIsSheaf M⟩ (fun i => s_p0_basicOpen (g i)) U
    (fun i => homOfLE (hU ▸ le_iSup_of_le i le_rfl)) (by rw [hU])
  intro i
  change res (s_p0_basicOpen (g i)) U _ s = res (s_p0_basicOpen (g i)) U _ 0
  rw [map_zero]
  exact h i
lemma power_in_ideal_of_generator_powers {ι : Type*} [Finite ι]
    (g : ι → R) (J : Ideal R) (h : ∀ i, ∃ n : ℕ, g i ^ n ∈ J) :
    ∃ n : ℕ, Ideal.span (Set.range g) ^ n ≤ J := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  · exact Submodule.fg_span (Set.finite_range g)
lemma kernel_is_torsion {ι : Type*} [Finite ι] (g : ι → R) (U : (Spec R).Opens)
    (hU : U = ⨆ i, s_p0_basicOpen (g i))
    (hloc : IsLocalizing (modulesSpecToSheaf.obj M)) (s : Γ(M,⊤))
    (hs : res U ⊤ le_top s = 0) :
    ∃ n : ℕ, ∀ a ∈ Ideal.span (Set.range g) ^ n, a • s = 0 := by
  let J : Ideal R := (LinearMap.toSpanSingleton R Γ(M,⊤) s).ker
  have hgen : ∀ i, ∃ n : ℕ, g i ^ n ∈ J := by
    intro i
    apply ((isLocalizing_iff_aux M).mp hloc).uniqueness (g i) le_top s
    change res (s_p0_basicOpen (g i)) ⊤ le_top s = 0
    rw [← res_comp (hU ▸ le_iSup_of_le i le_rfl) le_top, hs, map_zero]
  obtain ⟨n,hn⟩ := power_in_ideal_of_generator_powers g J hgen
  exact ⟨n,fun a ha => hn ha⟩
lemma torsion_free {ι : Type*} (g : ι → R) (U : (Spec R).Opens)
    (hU : U = ⨆ i, s_p0_basicOpen (g i)) (s : Γ(M,U))
    (hs : ∃ n : ℕ, ∀ a ∈ Ideal.span (Set.range g) ^ n, a • s = 0) : s = 0 := by
  obtain ⟨n,hn⟩ := hs
  apply eq_zero_of_cover g U hU s
  intro i
  have hm : g i ^ n ∈ Ideal.span (Set.range g) ^ n :=
    Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) n
  have h := congrArg (res (s_p0_basicOpen (g i)) U (hU ▸ le_iSup_of_le i le_rfl)) (hn _ hm)
  rw [map_smul, map_zero] at h
  exact ((M.isSMulRegular_of_le_basicOpen (U := s_p0_basicOpen (g i))
    (f := g i) le_rfl).pow n).right_eq_zero_of_smul h
lemma torsion_in_kernel {ι : Type*} (g : ι → R) (U : (Spec R).Opens)
    (hU : U = ⨆ i, s_p0_basicOpen (g i)) (s : Γ(M,⊤))
    (hs : ∃ n : ℕ, ∀ a ∈ Ideal.span (Set.range g) ^ n, a • s = 0) :
    res U ⊤ le_top s = 0 := by
  apply torsion_free g U hU
  obtain ⟨n,hn⟩ := hs
  refine ⟨n,fun a ha => ?_⟩
  rw [← map_smul, hn a ha, map_zero]
lemma cokernel_is_torsion {ι : Type*} [Finite ι] (g : ι → R) (U : (Spec R).Opens)
    (hU : U = ⨆ i, s_p0_basicOpen (g i)) (hU' : IsCompact (U : Set (Spec R)))
    (hloc : IsLocalizing (modulesSpecToSheaf.obj M)) (s : Γ(M,U)) :
    ∃ n : ℕ, ∀ a ∈ Ideal.span (Set.range g) ^ n,
      a • s ∈ (res U ⊤ le_top (M := M)).range := by
  let J : Ideal R := (res U ⊤ le_top (M := M)).range.comap
    (LinearMap.toSpanSingleton R Γ(M,U) s)
  have hgen : ∀ i, ∃ n : ℕ, g i ^ n ∈ J := by
    intro i
    let hgi : s_p0_basicOpen (g i) ≤ U := hU ▸ le_iSup_of_le i le_rfl
    obtain ⟨m,t,ht⟩ := ((isLocalizing_iff_aux M).mp hloc).existence (g i) le_top
      (res (s_p0_basicOpen (g i)) U hgi s)
    have hzero : res (s_p0_basicOpen (g i)) U hgi (res U ⊤ le_top t - g i ^ m • s) = 0 := by
      rw [map_sub, map_smul, res_comp]
      exact sub_eq_zero.mpr ht
    obtain ⟨n,hn⟩ := (aux_of_isCompact M U hU' hloc).uniqueness (g i) hgi _ hzero
    refine ⟨n+m, ?_⟩
    change g i ^ (n+m) • s ∈ (res U ⊤ le_top (M := M)).range
    refine ⟨g i ^ n • t, ?_⟩
    rw [map_smul, pow_add, mul_smul]
    exact sub_eq_zero.mp (by simpa only [smul_sub] using hn)
  obtain ⟨n,hn⟩ := power_in_ideal_of_generator_powers g J hgen
  exact ⟨n,fun a ha => hn ha⟩
end MaximalSeshadri.AffineDenominators
end
end
end
end
end
section -- MOD 1: OAI.AlgebraicGeometry.Seshadri.Cohomology.Injectives
section
noncomputable section
section
namespace MaximalSeshadri.AdicInjective
noncomputable section
universe u v
variable {R : Type u} [CommRing R]
variable (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M]
public def adicTorsion : Submodule R M :=
  ⨆ n : ℕ, Submodule.torsionBySet R M ((I ^ n : Ideal R) : Set R)
lemma torsion_mono : Monotone (fun n : ℕ => Submodule.torsionBySet R M ((I ^ n : Ideal R) : Set R)) :=
  fun a b hab => Submodule.torsionBySet_le_torsionBySet_pow a b hab I
lemma mem_adicTorsion (x : M) : x ∈ adicTorsion I M ↔
    ∃ n : ℕ, ∀ a ∈ I ^ n, a • x = 0 := by
  rw [adicTorsion, Submodule.mem_iSup_of_directed _ (torsion_mono I M).directed_le]
  simp only [Submodule.mem_torsionBySet_iff, Subtype.forall, SetLike.mem_coe]
lemma fg_uniform_exponent (N : Submodule R M) (hN : N.FG)
    (h : N ≤ adicTorsion I M) :
    ∃ n : ℕ, N ≤ Submodule.torsionBySet R M ((I ^ n : Ideal R) : Set R) := by
  classical
  obtain ⟨s, hs⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _
    ((Submodule.fg_iff_compact N).mp hN)
    (fun n : ℕ => Submodule.torsionBySet R M ((I ^ n : Ideal R) : Set R)) h
  refine ⟨s.sup id, hs.trans (iSup_le fun n => iSup_le fun hn => ?_)⟩
  exact torsion_mono I M (Finset.le_sup (f := id) hn)
lemma exists_power_inf_le [IsNoetherianRing R] (J : Ideal R) (n : ℕ) :
    ∃ m : ℕ, I ^ m ⊓ J ≤ I ^ n * J := by
  obtain ⟨k, hk⟩ := I.exists_pow_inf_eq_pow_smul (M := R) J
  refine ⟨k+n, ?_⟩
  have h := hk (k+n) (Nat.le_add_right _ _)
  simp only [Ideal.smul_eq_mul, Ideal.mul_top, Nat.add_sub_cancel_left] at h
  rw [h]
  exact Ideal.mul_mono le_rfl inf_le_right
theorem adicTorsion_injective [IsNoetherianRing R] [Small.{v} R]
    [Module.Injective R M] : Module.Injective R (adicTorsion I M) := by
  apply Module.Baer.injective
  intro J g
  let g₀ : J →ₗ[R] M := (adicTorsion I M).subtype.comp g
  have hg₀ : g₀.range ≤ adicTorsion I M := by
    rintro x ⟨y, rfl⟩
    exact (g y).property
  obtain ⟨n, hn⟩ := fg_uniform_exponent I M g₀.range (Submodule.fg_range g₀) hg₀
  obtain ⟨h, hh⟩ := Module.Injective.extension_property R M J R
    J.subtype Subtype.val_injective g₀
  have hj : ∀ x : J, h x = g₀ x := fun x => LinearMap.congr_fun hh x
  have hzero : I ^ n * J ≤ h.ker := by
    apply Ideal.mul_le.mpr
    intro a ha b hb
    change h (a * b) = 0
    rw [← smul_eq_mul, h.map_smul, hj ⟨b, hb⟩]
    exact (Submodule.mem_torsionBySet_iff _ _).mp (hn (LinearMap.mem_range_self g₀ ⟨b,hb⟩)) ⟨a,ha⟩
  obtain ⟨m, hm⟩ := exists_power_inf_le I J n
  let f : R →ₗ.[R] M := ⟨J, g₀⟩
  let z : R →ₗ.[R] M := ⟨I ^ m, 0⟩
  have hz : ∀ (x : f.domain) (y : z.domain), (x : R) = y → f x = z y := by
    intro x y hxy
    change g₀ x = 0
    rw [← hj x]
    exact hzero (hm ⟨hxy ▸ y.property, x.property⟩)
  let F := f.sup z hz
  obtain ⟨H, hH⟩ := Module.Injective.extension_property R M F.domain R
    F.domain.subtype Subtype.val_injective F.toFun
  have HF : ∀ x : F.domain, H x = F x := fun x => LinearMap.congr_fun hH x
  have HJ : ∀ x : J, H x = g₀ x := by
    intro x
    rw [HF ⟨x, (show J ≤ J ⊔ I ^ m from le_sup_left) x.property⟩]
    exact ((f.left_le_sup z hz).2 (x := x) (y := ⟨x, (show J ≤ J ⊔ I ^ m from le_sup_left) x.property⟩) rfl).symm
  have HI : ∀ a ∈ I ^ m, H a = 0 := by
    intro a ha
    rw [HF ⟨a, (show I ^ m ≤ J ⊔ I ^ m from le_sup_right) ha⟩]
    exact ((f.right_le_sup z hz).2 (x := ⟨a,ha⟩) (y := ⟨a,(show I ^ m ≤ J ⊔ I ^ m from le_sup_right) ha⟩) rfl).symm
  have Hmem : ∀ a, H a ∈ adicTorsion I M := by
    intro a
    apply (mem_adicTorsion I M _).mpr
    refine ⟨m, fun b hb => ?_⟩
    rw [← H.map_smul]
    exact HI (b * a) ((I ^ m).mul_mem_right a hb)
  refine ⟨H.codRestrict (adicTorsion I M) Hmem, ?_⟩
  intro x hx
  apply Subtype.ext
  exact HJ ⟨x,hx⟩
end
end MaximalSeshadri.AdicInjective
namespace MaximalSeshadri.InjectiveRange
noncomputable section
universe u v w
variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Small.{v} R]
variable {N : Type w} [AddCommGroup N] [Module R N] [Small.{w} R]
omit [Small.{w} R] in
lemma injective_of_retract [Module.Injective R M]
    (i : N →ₗ[R] M) (p : M →ₗ[R] N) (h : p.comp i = LinearMap.id) :
    Module.Injective R N := by
  apply Module.Baer.injective
  intro J g
  obtain ⟨f, hf⟩ := Module.Baer.of_injective (R := R) (Q := M) inferInstance J (i.comp g)
  refine ⟨p.comp f, fun x hx => ?_⟩
  change p (f x) = g ⟨x,hx⟩
  rw [hf x hx]
  exact LinearMap.congr_fun h (g ⟨x,hx⟩)
omit [Small.{w} R] in
lemma range_injective (r : M →ₗ[R] N) [Module.Injective R M]
    [Module.Injective R r.ker] : Module.Injective R r.range := by
  obtain ⟨p, hp⟩ := Module.Injective.extension_property R r.ker r.ker M
    r.ker.subtype Subtype.val_injective LinearMap.id
  let f : M →ₗ[R] M := LinearMap.id - r.ker.subtype.comp p
  have hf : r.ker ≤ f.ker := by
    intro x hx
    change x - (p x : M) = 0
    have hpx := LinearMap.congr_fun hp ⟨x,hx⟩
    exact sub_eq_zero.mpr (congrArg Subtype.val hpx).symm
  let i : r.range →ₗ[R] M := (r.ker.liftQ f hf).comp r.quotKerEquivRange.symm.toLinearMap
  apply injective_of_retract i r.rangeRestrict
  ext y
  rcases y with ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := hy
  change r ((r.ker.liftQ f hf) (r.quotKerEquivRange.symm ⟨r x, LinearMap.mem_range_self r x⟩)) = r x
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  change r (x - (p x : M)) = r x
  rw [map_sub, (p x).property, sub_zero]
lemma surjective_of_torsion_cokernel (I : Ideal R) (r : M →ₗ[R] N)
    [Module.Injective R M] [Module.Injective R r.ker]
    (hc : ∀ y : N, ∃ n : ℕ, ∀ a ∈ I ^ n, a • y ∈ r.range)
    (ht : ∀ y : N, (∃ n : ℕ, ∀ a ∈ I ^ n, a • y = 0) → y = 0) :
    Function.Surjective r := by
  let : Module.Injective R r.range := range_injective r
  obtain ⟨p, hp⟩ := Module.Injective.extension_property R r.range r.range N
    r.range.subtype Subtype.val_injective LinearMap.id
  intro y
  suffices h : y = (p y : N) from h ▸ (p y).property
  apply sub_eq_zero.mp
  apply ht
  obtain ⟨n, hn⟩ := hc y
  refine ⟨n, fun a ha => ?_⟩
  rw [smul_sub]
  have h := congrArg Subtype.val (LinearMap.congr_fun hp ⟨a • y, hn a ha⟩)
  change (p (a • y) : N) = a • y at h
  rw [map_smul] at h
  exact sub_eq_zero.mpr h.symm
end
end MaximalSeshadri.InjectiveRange
noncomputable section
universe u
open TopCat AlgebraicGeometry TopologicalSpace CategoryTheory Opposite
open PrimeSpectrum
end
end
end
end
end
section -- MOD 2: OAI.AlgebraicGeometry.Seshadri.Cohomology.SheafExactness
section
noncomputable section
section
namespace MaximalSeshadri.TildeFlasque
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open AffineDenominators AdicInjective InjectiveRange
universe u
variable {R : CommRingCat.{u}} [IsNoetherianRing R]
variable (M : (Spec R).Modules)
theorem top_surjective (hloc : IsLocalizing (modulesSpecToSheaf.obj M))
    [Module.Injective R Γ(M,⊤)] (U : (Spec R).Opens) :
    Function.Surjective (res U ⊤ le_top (M := M)) := by
  have hU : IsCompact (U : Set (Spec R)) := NoetherianSpace.isCompact _
  obtain ⟨ι, hι, g, hg⟩ := PrimeSpectrum.isBasis_basic_opens.exists_iSup_eq_of_isCompact U hU
  let := hι
  let I : Ideal R := Ideal.span (Set.range g)
  let r := res U ⊤ le_top (M := M)
  have hk : r.ker = adicTorsion I Γ(M,⊤) := by
    ext s
    change r s = 0 ↔ s ∈ adicTorsion I Γ(M,⊤)
    rw [mem_adicTorsion]
    exact ⟨kernel_is_torsion g U hg hloc s, torsion_in_kernel g U hg s⟩
  have hi : Module.Injective R (adicTorsion I Γ(M,⊤)) := adicTorsion_injective I Γ(M,⊤)
  let : Module.Injective R r.ker := Module.Baer.injective
    (Module.Baer.of_equiv (LinearEquiv.ofEq _ _ hk.symm) (Module.Baer.of_injective hi))
  apply surjective_of_torsion_cokernel I r
  · exact fun s => cokernel_is_torsion g U hg hU hloc s
  · exact fun s => torsion_free g U hg s
theorem flasque_of_injective_global (hloc : IsLocalizing (modulesSpecToSheaf.obj M))
    [Module.Injective R Γ(M,⊤)] :
    TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf (Spec R).ringCatSheaf).obj M) where
  epi {U V} i := by
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    intro s
    obtain ⟨t,ht⟩ := top_surjective M hloc V.unop s
    refine ⟨res U.unop ⊤ le_top t, ?_⟩
    change res V.unop U.unop (leOfHom i.unop) (res U.unop ⊤ le_top t) = s
    rw [res_comp]
    exact ht
public instance tilde_injective_isFlasque (N : ModuleCat.{u} R) [Module.Injective R N] :
    TopCat.Sheaf.IsFlasque
      ((SheafOfModules.toSheaf (Spec R).ringCatSheaf).obj (tilde N)) := by
  let : Module.Injective R Γ(tilde N,⊤) := Module.Baer.injective
    (Module.Baer.of_equiv (asIso (tilde.toOpen N ⊤)).toLinearEquiv
      (Module.Baer.of_injective inferInstance))
  exact flasque_of_injective_global (tilde N) (isLocalizing_tilde N)
end
end MaximalSeshadri.TildeFlasque
namespace MaximalSeshadri.TildeExact
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
universe u
variable {R : CommRingCat.{u}}
public instance map_mono {M N : ModuleCat.{u} R} (f : M ⟶ N) [Mono f] : Mono (tilde.map f) := by
  apply (SheafOfModules.forget _).mono_of_mono_map
  apply PresheafOfModules.mono_of_injective
  intro U s t h
  apply Subtype.ext
  funext x
  haveI : x.1.asIdeal.IsPrime := x.1.isPrime
  apply LocalizedModule.map_injective x.1.asIdeal.primeCompl f.hom
    ((ModuleCat.mono_iff_injective f).mp inferInstance)
  exact congrFun (congrArg Subtype.val h) x
public instance preservesMonomorphisms : (tilde.functor R).PreservesMonomorphisms where
  preserves f _ := map_mono f
public instance preservesHomology : (tilde.functor R).PreservesHomology :=
  (tilde.functor R).preservesHomology_of_preservesMonos_and_cokernels
public instance preservesFiniteLimits : PreservesFiniteLimits (tilde.functor R) :=
  (tilde.functor R).preservesFiniteLimits_of_preservesHomology
end
end MaximalSeshadri.TildeExact
namespace MaximalSeshadri.ModuleGrothendieck
noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u
variable {C : Type u} [Category.{u} C] (R₀ : Cᵒᵖ ⥤ RingCat.{u})
public instance presheafAB5 : AB5 (PresheafOfModules.{u} R₀) where
  ofShape J _ _ := HasExactColimitsOfShape.domain_of_functor J
    (PresheafOfModules.toPresheaf R₀)
public instance presheafHasSeparator : HasSeparator (PresheafOfModules.{u} R₀) :=
  ⟨⟨∐ (yoneda ⋙ PresheafOfModules.free R₀).obj,
    (PresheafOfModules.freeYoneda.isSeparating R₀).isSeparator_coproduct⟩⟩
public instance presheafGrothendieck : IsGrothendieckAbelian.{u} (PresheafOfModules.{u} R₀) where
variable {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}]
public instance sheafAB5 : AB5 (SheafOfModules.{u} R) where
  ofShape K _ _ :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).hasExactColimitsOfShape K
lemma freeSheafSeparating :
    ObjectProperty.IsSeparating (.ofObj (fun U : C =>
      (PresheafOfModules.sheafification (𝟙 R.obj)).obj
        ((PresheafOfModules.free R.obj).obj (yoneda.obj U)))) := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  intro M N f g h
  apply (SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).map_injective
  apply PresheafOfModules.freeYoneda.isSeparating R.obj
  intro P hP a
  obtain ⟨U⟩ := hP
  obtain ⟨b, rfl⟩ := (adj.homEquiv _ _).surjective a
  rw [← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_right]
  exact congrArg (adj.homEquiv _ _) (h _ ⟨U⟩ b)
public instance sheafHasSeparator : HasSeparator (SheafOfModules.{u} R) :=
  ⟨⟨∐ (fun U : C => (PresheafOfModules.sheafification (𝟙 R.obj)).obj
    ((PresheafOfModules.free R.obj).obj (yoneda.obj U))),
    (freeSheafSeparating R).isSeparator_coproduct⟩⟩
public instance sheafGrothendieck : IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) where
theorem enoughInjectives : EnoughInjectives (SheafOfModules.{u} R) := inferInstance
end
end MaximalSeshadri.ModuleGrothendieck
namespace MaximalSeshadri.ModuleFlasque
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
universe u
variable {X : TopCat.{u}}
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
public abbrev freeOpen (U : Opens X) : SheafOfModules.{u} R :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).obj
    ((PresheafOfModules.free R.obj).obj (yoneda.obj U))
public abbrev freeOpenMap {U V : Opens X} (i : U ⟶ V) : freeOpen R U ⟶ freeOpen R V :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).map
    ((PresheafOfModules.free R.obj).map (yoneda.map i))
lemma freeMap_mono {F G : (Opens X)ᵒᵖ ⥤ Type u} (f : F ⟶ G) [Mono f] :
    Mono ((PresheafOfModules.free R.obj).map f) := by
  apply PresheafOfModules.mono_of_injective
  intro W
  change Function.Injective (Finsupp.mapDomain (f.app W))
  exact Finsupp.mapDomain_injective ((CategoryTheory.mono_iff_injective (f.app W)).mp
    inferInstance)
public instance freeOpenMap_mono {U V : Opens X} (i : U ⟶ V) : Mono (freeOpenMap R i) := by
  let := freeMap_mono R (yoneda.map i)
  dsimp [freeOpenMap]
  infer_instance
public def freeOpenEquiv (M : SheafOfModules.{u} R) (U : Opens X) :
    (freeOpen R U ⟶ M) ≃ M.val.obj (op U) :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj)).trans
    PresheafOfModules.freeYonedaEquiv
lemma freeYoneda_naturality {M : PresheafOfModules.{u} R.obj} {U V : Opens X}
    (i : U ⟶ V) (f : (PresheafOfModules.free R.obj).obj (yoneda.obj V) ⟶ M) :
    PresheafOfModules.freeYonedaEquiv
      ((PresheafOfModules.free R.obj).map (yoneda.map i) ≫ f) =
      M.map i.op (PresheafOfModules.freeYonedaEquiv f) := by
  have h := (PresheafOfModules.freeAdjunction R.obj).homEquiv_naturality_left
    (yoneda.map i) f
  simp only [PresheafOfModules.freeAdjunction_homEquiv] at h
  exact (congrArg yonedaEquiv h).trans
    (yonedaEquiv_naturality (PresheafOfModules.freeHomEquiv f) i).symm
lemma freeOpenEquiv_naturality (M : SheafOfModules.{u} R) {U V : Opens X}
    (i : U ⟶ V) (f : freeOpen R V ⟶ M) :
    freeOpenEquiv R M U (freeOpenMap R i ≫ f) =
      M.val.map i.op (freeOpenEquiv R M V f) := by
  unfold freeOpenEquiv
  dsimp only [Equiv.trans_apply]
  change PresheafOfModules.freeYonedaEquiv
    ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ _ (_ ≫ f)) = _
  rw [Adjunction.homEquiv_naturality_left]
  exact freeYoneda_naturality R i
    ((PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj)) f)
theorem restriction_surjective (M : SheafOfModules.{u} R) [Injective M]
    {U V : Opens X} (i : U ⟶ V) : Function.Surjective (M.val.map i.op) := by
  intro s
  let f := (freeOpenEquiv R M U).symm s
  obtain ⟨g, hg⟩ := Injective.factors f (freeOpenMap R i)
  refine ⟨freeOpenEquiv R M V g, ?_⟩
  rw [← freeOpenEquiv_naturality, hg]
  exact (freeOpenEquiv R M U).apply_symm_apply s
public instance injective_isFlasque (M : SheafOfModules.{u} R) [Injective M] :
    TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf R).obj M) where
  epi {U V} i := by
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    exact restriction_surjective R M i.unop
end
end MaximalSeshadri.ModuleFlasque
namespace MaximalSeshadri.ModuleSheafExact
noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u
variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{u}) [HasSheafify J AddCommGrpCat.{u}]
public instance toSheafPreservesColimit {K : Type u} [Category.{u} K]
    (D : K ⥤ SheafOfModules.{u} R) : PreservesColimit D (SheafOfModules.toSheaf R) := by
  let F := PresheafOfModules.sheafification (𝟙 R.obj)
  let G := SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)
  let H := SheafOfModules.toSheaf R
  let adj : F ⊣ G := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  have : PreservesColimitsOfSize.{u,u} (F ⋙ H) :=
    inferInstanceAs (PreservesColimitsOfSize.{u,u}
      (PresheafOfModules.toPresheaf R.obj ⋙ presheafToSheaf J AddCommGrpCat))
  have : PreservesColimit (D ⋙ G ⋙ F) H :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves F (colimit.isColimit (D ⋙ G)))
      (isColimitOfPreserves (F ⋙ H) (colimit.isColimit (D ⋙ G)))
  exact preservesColimit_of_iso_diagram H
    ((Functor.isoWhiskerLeft D (asIso adj.counit)) ≪≫ D.rightUnitor)
public instance toSheafPreservesColimits :
    PreservesColimitsOfSize.{u,u} (SheafOfModules.toSheaf.{u} R) where
  preservesColimitsOfShape := ⟨fun {_} => inferInstance⟩
theorem shortExact_map {S : ShortComplex (SheafOfModules.{u} R)} (hS : S.ShortExact) :
    (S.map (SheafOfModules.toSheaf R)).ShortExact := hS.map_of_exact _
end
end MaximalSeshadri.ModuleSheafExact
end
end
end
end
section -- MOD 3: OAI.AlgebraicGeometry.Seshadri.Cohomology.AffineVanishing
section
noncomputable section
section
namespace MaximalSeshadri.FlasqueCohomology
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Abelian
universe u
variable {X : TopCat.{u}}
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
public def sectionsTopEquiv (M : SheafOfModules.{u} R) : M.sections ≃ M.val.obj (op ⊤) where
  toFun s := s.val (op ⊤)
  invFun t := PresheafOfModules.sectionsMk
    (fun U => M.val.map (homOfLE le_top).op t)
    (by
      intro U V i
      rw [← M.val.map_comp_apply]
      exact M.val.congr_map_apply (Subsingleton.elim _ _) t)
  left_inv s := by
    apply PresheafOfModules.sections_ext
    intro U
    exact s.property (homOfLE le_top).op
  right_inv t := by
    change M.val.map (𝟙 (op ⊤)) t = t
    rw [M.val.map_id]
    rfl
public def globalHomEquiv (M : SheafOfModules.{u} R) :
    (SheafOfModules.unit R ⟶ M) ≃ M.val.obj (op ⊤) :=
  M.unitHomEquiv.trans (sectionsTopEquiv R M)
lemma globalHomEquiv_comp {M N : SheafOfModules.{u} R}
    (f : SheafOfModules.unit R ⟶ M) (g : M ⟶ N) :
    globalHomEquiv R N (f ≫ g) = g.val.app (op ⊤) (globalHomEquiv R M f) := rfl
theorem globalHom_surjective {S : ShortComplex (SheafOfModules.{u} R)}
    (hS : S.ShortExact)
    [TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf R).obj S.X₁)] :
    Function.Surjective (fun f : SheafOfModules.unit R ⟶ S.X₂ => f ≫ S.g) := by
  have h := ModuleSheafExact.shortExact_map R hS
  let : TopCat.Sheaf.IsFlasque ((S.map (SheafOfModules.toSheaf R)).X₁) :=
    ‹TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf R).obj S.X₁)›
  have he := TopCat.Sheaf.IsFlasque.epi_of_shortExact (U := ⊤) h
  have hs := (AddCommGrpCat.epi_iff_surjective
    (((SheafOfModules.toSheaf R).map S.g).hom.app (op ⊤))).mp he
  intro f
  obtain ⟨t, ht⟩ := hs (globalHomEquiv R S.X₃ f)
  let t' : S.X₂.val.obj (op ⊤) := t
  have ht' : S.g.val.app (op ⊤) t' = globalHomEquiv R S.X₃ f := ht
  refine ⟨(globalHomEquiv R S.X₂).symm t', ?_⟩
  apply (globalHomEquiv R S.X₃).injective
  rw [globalHomEquiv_comp, Equiv.apply_symm_apply]
  exact ht'
public instance moduleSheafHasExt : HasExt.{u+1} (SheafOfModules.{u} R) :=
  HasExt.standard _
theorem flasque_ext_zero (n : ℕ) (M : SheafOfModules.{u} R)
    [TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf R).obj M)]
    (x : Ext.{u+1} (SheafOfModules.unit R) M (n+1)) : x = 0 := by
  induction n generalizing M with
  | zero =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ (SheafOfModules.unit R) hS x
      (Ext.eq_zero_of_injective _) rfl
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).surjective y
    obtain ⟨g, rfl⟩ := globalHom_surjective R hS f
    rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
      hS.comp_extClass, Ext.comp_zero] at hy
    exact hy.symm
  | succ n ih =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    let : TopCat.Sheaf.IsFlasque ((S.map (SheafOfModules.toSheaf R)).X₁) :=
      ‹TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf R).obj M)›
    let : TopCat.Sheaf.IsFlasque ((S.map (SheafOfModules.toSheaf R)).X₂) :=
      ModuleFlasque.injective_isFlasque R (Injective.under M)
    have : TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf R).obj S.X₃) :=
      TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂
        (ModuleSheafExact.shortExact_map R hS)
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ (SheafOfModules.unit R) hS x
      (Ext.eq_zero_of_injective _) rfl
    rw [ih S.X₃ y, Ext.zero_comp] at hy
    exact hy.symm
end
end MaximalSeshadri.FlasqueCohomology
namespace MaximalSeshadri.AffineCohomology
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian
open FlasqueCohomology
universe u
variable {R : CommRingCat.{u}}
public def structureSheafUnit (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf
public def schemeGlobalHomEquiv (X : Scheme.{u}) (M : X.Modules) :
    (structureSheafUnit X ⟶ M) ≃ (Scheme.Modules.presheaf M).obj (op ⊤) :=
  globalHomEquiv X.ringCatSheaf M
lemma globalHom_tilde_surjective {M N : ModuleCat.{u} R} (g : M ⟶ N) [Epi g] :
    Function.Surjective (fun f : structureSheafUnit (Spec R) ⟶ tilde M =>
      f ≫ tilde.map g) := by
  intro f
  obtain ⟨q,hq⟩ := (ConcreteCategory.bijective_of_isIso (tilde.toOpen N ⊤)).surjective
    (schemeGlobalHomEquiv (Spec R) (tilde N) f)
  obtain ⟨p,hp⟩ := (ModuleCat.epi_iff_surjective g).mp inferInstance q
  let lifted : (Scheme.Modules.presheaf (tilde M)).obj (op ⊤) := tilde.toOpen M ⊤ p
  refine ⟨(schemeGlobalHomEquiv (Spec R) (tilde M)).symm lifted, ?_⟩
  apply (schemeGlobalHomEquiv (Spec R) (tilde N)).injective
  change ((tilde.map g).app ⊤)
    ((schemeGlobalHomEquiv (Spec R) (tilde M))
      ((schemeGlobalHomEquiv (Spec R) (tilde M)).symm lifted)) = _
  rw [Equiv.apply_symm_apply]
  change ((modulesSpecToSheaf.map (tilde.map g)).hom.app (op ⊤)) (tilde.toOpen M ⊤ p) = _
  have h := CategoryTheory.congr_fun (tilde.toOpen_map_app g ⊤) p
  exact h.trans (by change tilde.toOpen N ⊤ (g p) = _; rw [hp, hq])
local instance affineHasExt : HasExt.{u+1} (Spec R).Modules := HasExt.standard _
theorem tilde_ext_zero [IsNoetherianRing R] (n : ℕ) (M : ModuleCat.{u} R)
    (x : Ext.{u+1} (C := (Spec R).Modules)
      (structureSheafUnit (Spec R)) (tilde M) (n+1)) : x = 0 := by
  induction n generalizing M with
  | zero =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    let T : ShortComplex (Spec R).Modules :=
      { X₁ := tilde S.X₁
        X₂ := tilde S.X₂
        X₃ := tilde S.X₃
        f := tilde.map S.f
        g := tilde.map S.g
        zero := (S.map (tilde.functor R)).zero }
    have hT : T.ShortExact := hS.map (tilde.functor R)
    let : Injective S.X₂ := (inferInstance : Injective (Injective.under M))
    let : Module.Injective R S.X₂ := Module.injective_module_of_injective_object R S.X₂
    obtain ⟨y,hy⟩ := Ext.covariant_sequence_exact₁ _ hT x
      (flasque_ext_zero (Spec R).ringCatSheaf 0 (tilde S.X₂) _) rfl
    obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective _ _).surjective y
    obtain ⟨g,rfl⟩ := globalHom_tilde_surjective S.g f
    rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
      show (Ext.mk₀ (tilde.map S.g)).comp hT.extClass rfl = 0 from hT.comp_extClass,
      Ext.comp_zero] at hy
    exact hy.symm
  | succ n ih =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    let T : ShortComplex (Spec R).Modules :=
      { X₁ := tilde S.X₁
        X₂ := tilde S.X₂
        X₃ := tilde S.X₃
        f := tilde.map S.f
        g := tilde.map S.g
        zero := (S.map (tilde.functor R)).zero }
    have hT : T.ShortExact := hS.map (tilde.functor R)
    let : Injective S.X₂ := (inferInstance : Injective (Injective.under M))
    let : Module.Injective R S.X₂ := Module.injective_module_of_injective_object R S.X₂
    obtain ⟨y,hy⟩ := Ext.covariant_sequence_exact₁ _ hT x
      (flasque_ext_zero (Spec R).ringCatSheaf (n+1) (tilde S.X₂) _) rfl
    rw [ih S.X₃ y, Ext.zero_comp] at hy
    exact hy.symm
theorem quasicoherent_ext_zero [IsNoetherianRing R] (n : ℕ) (M : (Spec R).Modules)
    [M.IsQuasicoherent]
    (x : Ext.{u+1} (C := (Spec R).Modules)
      (structureSheafUnit (Spec R)) M (n+1)) : x = 0 := by
  let e := asIso M.fromTildeΓ
  have hx := tilde_ext_zero n _ (x.comp (Ext.mk₀ e.inv) (add_zero _))
  have h := congrArg (fun y => y.comp (Ext.mk₀ e.hom) (add_zero (n+1))) hx
  simpa only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    e.inv_hom_id, Ext.comp_mk₀_id, Ext.zero_comp] using h
end
end MaximalSeshadri.AffineCohomology
namespace MaximalSeshadri.RestrictionExact
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
public instance restriction_mono {M N : Y.Modules} (g : M ⟶ N) [Mono g] :
    Mono ((Scheme.Modules.restrictFunctor f).map g) := by
  apply (Scheme.Modules.toPresheafOfModules X).mono_of_mono_map
  apply PresheafOfModules.mono_of_injective
  intro U
  let : Mono g.val := inferInstanceAs (Mono ((Scheme.Modules.toPresheafOfModules Y).map g))
  exact PresheafOfModules.injective_of_mono g.val (op (f ''ᵁ U.unop))
public instance restriction_preservesMonomorphisms :
    (Scheme.Modules.restrictFunctor f).PreservesMonomorphisms where
  preserves g _ := restriction_mono f g
public instance restriction_additive : (Scheme.Modules.restrictFunctor f).Additive where
  map_add := by intros; ext; rfl
public instance restriction_preservesHomology :
    (Scheme.Modules.restrictFunctor f).PreservesHomology :=
  (Scheme.Modules.restrictFunctor f).preservesHomology_of_preservesMonos_and_cokernels
public instance restriction_preservesFiniteLimits :
    PreservesFiniteLimits (Scheme.Modules.restrictFunctor f) :=
  (Scheme.Modules.restrictFunctor f).preservesFiniteLimits_of_preservesHomology
public instance restriction_flasque (M : Y.Modules)
    [TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf Y.ringCatSheaf).obj M)] :
    TopCat.Sheaf.IsFlasque
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj (M.restrict f)) where
  epi {U V} i := by
    change Epi (((SheafOfModules.toSheaf Y.ringCatSheaf).obj M).obj.map
      (f.opensFunctor.map i.unop).op)
    exact TopCat.Presheaf.IsFlasque.epi _
end
end MaximalSeshadri.RestrictionExact
namespace MaximalSeshadri.AffineSchemeCohomology
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Abelian
open Scheme.Modules
universe u
public def restrictionEquivalence {X Y : Scheme.{u}} (e : X ≅ Y) : Y.Modules ≌ X.Modules :=
  CategoryTheory.Equivalence.mk (restrictFunctor e.hom) (restrictFunctor e.inv)
    ((restrictFunctorId (X := Y)).symm ≪≫ (restrictFunctorCongr e.inv_hom_id).symm ≪≫
      restrictFunctorComp e.inv e.hom)
    ((restrictFunctorComp e.hom e.inv).symm ≪≫ restrictFunctorCongr e.hom_inv_id ≪≫
      restrictFunctorId (X := X))
local instance hasExtScheme (X : Scheme.{u}) : HasExt.{u+1} X.Modules := HasExt.standard _
theorem affine_ext_zero (X : Scheme.{u}) [IsAffine X] [IsNoetherian X]
    (M : X.Modules) [M.IsQuasicoherent] (n : ℕ)
    (x : Ext.{u+1} (C := X.Modules)
      (AffineCohomology.structureSheafUnit X) M (n+1)) : x = 0 := by
  let : IsNoetherianRing Γ(X, ⊤) := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top X⟩
  let E := restrictionEquivalence X.isoSpec.symm
  let F := E.functor
  let : F.Additive := RestrictionExact.restriction_additive _
  let : EnoughInjectives X.Modules := ModuleGrothendieck.enoughInjectives X.ringCatSheaf
  let e : F.obj (AffineCohomology.structureSheafUnit X) ≅
      AffineCohomology.structureSheafUnit (Spec Γ(X, ⊤)) :=
    restrictUnitIso X.isoSpec.inv
  let z : Ext.{u+1} (F.obj (AffineCohomology.structureSheafUnit X)) (F.obj M) (n+1) :=
    x.mapExactFunctor F
  have hz : z = 0 := by
    have hw : (Ext.mk₀ e.inv).comp z (zero_add _) = 0 :=
      AffineCohomology.quasicoherent_ext_zero n (M.restrict X.isoSpec.inv)
        ((Ext.mk₀ e.inv).comp z (zero_add _))
    have h := congrArg (fun y => (Ext.mk₀ e.hom).comp y (zero_add (n+1))) hw
    simpa only [Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id, Ext.mk₀_id_comp,
      Ext.comp_zero] using h
  have hb : Function.Injective (F.mapExtAddHom (AffineCohomology.structureSheafUnit X) M (n+1) :
      Ext.{u+1} (C := X.Modules) (AffineCohomology.structureSheafUnit X) M (n+1) →
      Ext.{u+1} (F.obj (AffineCohomology.structureSheafUnit X)) (F.obj M) (n+1)) :=
    (F.mapExt_bijective_of_preservesInjectiveObjects _ _ (n+1)).injective
  apply hb
  simpa only [Functor.mapExtAddHom_apply, Ext.mapExactFunctor_zero] using hz
end
end MaximalSeshadri.AffineSchemeCohomology
end
end
end
end
section -- MOD 5: OAI.AlgebraicGeometry.Seshadri.Sheaves.CartierModule
section
noncomputable section
section
namespace MaximalSeshadri.IdealModule
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
public def unit (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
public def structureMap : unit Y ⟶
    (Scheme.Modules.pushforward f).obj (unit X) :=
  SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
@[simp] lemma structureMap_app (U : Y.Opens) (x : Γ(Y, U)) :
    ((structureMap f).val.app (op U)) x = (f.app U) x := rfl
public def idealModule : Y.Modules := kernel (structureMap f)
public def inclusion : idealModule f ⟶ unit Y :=
  kernel.ι (structureMap f)
public instance : Mono (inclusion f) := inferInstanceAs (Mono (kernel.ι (structureMap f)))
public def sectionsKernelIso (U : Y.Opens) :
    (idealModule f).val.obj (op U) ≅
      ModuleCat.of (Y.ringCatSheaf.obj.obj (op U))
        ((structureMap f).val.app (op U)).hom.ker :=
  PreservesKernel.iso
    (Scheme.Modules.toPresheafOfModules Y ⋙
      PresheafOfModules.evaluation Y.ringCatSheaf.obj (op U)) (structureMap f) ≪≫
    ModuleCat.kernelIsoKer _
lemma sectionsKernelIso_inclusion (U : Y.Opens) :
    (sectionsKernelIso f U).hom ≫
      ModuleCat.ofHom ((structureMap f).val.app (op U)).hom.ker.subtype =
        (inclusion f).val.app (op U) := by
  let E := Scheme.Modules.toPresheafOfModules Y ⋙
    PresheafOfModules.evaluation Y.ringCatSheaf.obj (op U)
  change ((PreservesKernel.iso E (structureMap f)).hom ≫
    (ModuleCat.kernelIsoKer (E.map (structureMap f))).hom) ≫
      ModuleCat.ofHom (E.map (structureMap f)).hom.ker.subtype =
        E.map (kernel.ι (structureMap f))
  rw [Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype,
    PreservesKernel.iso_hom, kernelComparison_comp_ι]
lemma image_eq_kernel (U : Y.Opens) :
    ((inclusion f).val.app (op U)).hom.range = RingHom.ker (f.app U).hom := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change (f.app U) (((inclusion f).val.app (op U)) y) = 0
    have h := congrArg (fun g => (g.val.app (op U)) y)
      (kernel.condition (structureMap f))
    exact h
  · intro hx
    let y : ((structureMap f).val.app (op U)).hom.ker := ⟨x, hx⟩
    refine ⟨(sectionsKernelIso f U).inv y, ?_⟩
    have h := congrArg (fun g => g ((sectionsKernelIso f U).inv y))
      (sectionsKernelIso_inclusion f U)
    simpa using h.symm
lemma image_eq_ideal [QuasiCompact f] (U : Y.affineOpens) :
    ((inclusion f).val.app (op U.1)).hom.range = f.ker.ideal U := by
  rw [image_eq_kernel, Scheme.Hom.ker_apply]
end
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
universe u
variable {X Y : Scheme.{u}}
public def closedModule (I : X.IdealSheafData) : X.Modules := idealModule I.subschemeι
public def closedInclusion (I : X.IdealSheafData) : closedModule I ⟶ unit X :=
  inclusion I.subschemeι
lemma closed_image (I : X.IdealSheafData) (U : X.affineOpens) :
    ((closedInclusion I).val.app (op U.1)).hom.range = I.ideal U := by
  exact (image_eq_ideal I.subschemeι U).trans (congrArg (fun J => J.ideal U) I.ker_subschemeι)
lemma isIso_of_affine_app {M N : X.Modules} (g : M ⟶ N)
    (h : ∀ U : X.affineOpens, IsIso (g.app U.1)) : IsIso g := by
  let F := SheafOfModules.toSheaf X.ringCatSheaf
  have hb : TopologicalSpace.Opens.IsBasis (Set.range fun U : X.affineOpens => U.val) := by
    simpa using X.isBasis_affineOpens
  have hg : IsIso (F.map g) := TopCat.Sheaf.isIso_iff_isIso_basis hb h
  let : IsIso ((Scheme.Modules.toPresheaf X).map g) :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ AddCommGrpCat).map (F.map g)))
  exact isIso_of_reflects_iso g (Scheme.Modules.toPresheaf X)
public def multiply (r : Γ(X, ⊤)) : unit X ⟶ unit X where
  val.app U := by
    let S := X.ringCatSheaf.obj.obj U
    letI : CommRing S := inferInstanceAs (CommRing Γ(X, U.unop))
    exact ModuleCat.ofHom (LinearMap.mulLeft S
      ((X.presheaf.map (homOfLE le_top).op) r))
  val.naturality {U V} i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change Γ(X, U.unop) at a
    change (X.presheaf.map (homOfLE le_top).op r) * (X.presheaf.map i a) =
      X.presheaf.map i (X.presheaf.map (homOfLE le_top).op r * a)
    rw [map_mul, ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
@[simp] lemma multiply_app (r : Γ(X, ⊤)) (U : X.Opens) (a : Γ(X, U)) :
    (multiply r).val.app (op U) a = X.presheaf.map (homOfLE le_top).op r * a := rfl
lemma multiply_structure_zero (f : Y ⟶ X) (r : Γ(X, ⊤))
    (hr : (f.app ⊤) r = 0) : multiply r ≫ structureMap f = 0 := by
  ext U a
  change Γ(X, U) at a
  change (f.app U) ((X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op r) *
    (a : Γ(X, U))) = 0
  rw [map_mul]
  have he : (f.app U) (X.presheaf.map (homOfLE le_top).op r) = 0 := by
    rw [← CommRingCat.comp_apply, f.naturality, CommRingCat.comp_apply, hr, map_zero]
  rw [he, zero_mul]
public def equationToIdeal (f : Y ⟶ X) (r : Γ(X, ⊤)) (hr : (f.app ⊤) r = 0) :
    unit X ⟶ idealModule f :=
  kernel.lift (structureMap f) (multiply r) (multiply_structure_zero f r hr)
@[simp] lemma equationToIdeal_inclusion
    (f : Y ⟶ X) (r : Γ(X, ⊤)) (hr : (f.app ⊤) r = 0) :
    equationToIdeal f r hr ≫ inclusion f = multiply r := kernel.lift_ι _ _ _
lemma equationToIdeal_app (f : Y ⟶ X) (r : Γ(X, ⊤)) (hr : (f.app ⊤) r = 0)
    (U : X.Opens) (a : Γ(X, U)) :
    (inclusion f).val.app (op U) ((equationToIdeal f r hr).val.app (op U) a) =
      X.presheaf.map (homOfLE le_top).op r * a :=
  congrArg (fun g => g.val.app (op U) a) (equationToIdeal_inclusion f r hr)
lemma isIso_equationToIdeal (f : Y ⟶ X) [QuasiCompact f]
    (r : Γ(X, ⊤)) (hr : (f.app ⊤) r = 0)
    (hprincipal : ∀ U : X.affineOpens,
      f.ker.ideal U = Ideal.span {X.presheaf.map (homOfLE le_top).op r})
    (hregular : ∀ U : X.affineOpens,
      IsLeftRegular (X.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op r)) :
    IsIso (equationToIdeal f r hr) := by
  apply isIso_of_affine_app
  intro U
  have hinj : Function.Injective ((inclusion f).val.app (op U.1)) := by
    let : Mono (inclusion f).val :=
      inferInstanceAs (Mono ((Scheme.Modules.toPresheafOfModules X).map (inclusion f)))
    exact PresheafOfModules.injective_of_mono (inclusion f).val (op U.1)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro a b hab
    apply hregular U
    have he := congrArg ((inclusion f).val.app (op U.1)) hab
    change (inclusion f).val.app (op U.1) ((equationToIdeal f r hr).val.app (op U.1) a) =
      (inclusion f).val.app (op U.1) ((equationToIdeal f r hr).val.app (op U.1) b) at he
    exact (equationToIdeal_app f r hr U.1 a).symm.trans
      (he.trans (equationToIdeal_app f r hr U.1 b))
  · intro y
    have hy : (inclusion f).val.app (op U.1) y ∈ f.ker.ideal U := by
      rw [← image_eq_ideal f U]
      exact ⟨y, rfl⟩
    rw [hprincipal U] at hy
    have hd : X.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op r ∣
        (show Γ(X, U.1) from (inclusion f).val.app (op U.1) y) :=
      Ideal.mem_span_singleton.mp hy
    obtain ⟨a, ha⟩ := hd
    refine ⟨a, hinj ?_⟩
    exact (equationToIdeal_app f r hr U.1 a).trans ha.symm
end
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
universe u
variable {X : Scheme.{u}}
public def sectionFamily {M : X.Modules} (s : Γ(M, ⊤)) : M.sections where
  val U := M.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op s
  property {U V} i := by
    change (M.presheaf.map (homOfLE le_top).op ≫ M.presheaf.map i) s = _
    rw [← Functor.map_comp]
    rfl
public def fromSection {M : X.Modules} (s : Γ(M, ⊤)) : unit X ⟶ M :=
  M.unitHomEquiv.symm (sectionFamily s)
@[simp] lemma fromSection_app {M : X.Modules} (s : Γ(M, ⊤))
    (U : X.Opens) (a : Γ(X, U)) :
    (fromSection s).val.app (op U) a = a • M.presheaf.map (homOfLE le_top).op s := rfl
lemma fromSection_inclusion_app {M : X.Modules} (g : M ⟶ unit X)
    (s : Γ(M, ⊤)) (r : Γ(X, ⊤)) (hs : g.val.app (op ⊤) s = r)
    (U : X.Opens) (a : Γ(X, U)) :
    g.val.app (op U) ((fromSection s).val.app (op U) a) =
      X.presheaf.map (homOfLE le_top).op r * a := by
  rw [fromSection_app]
  have hn := PresheafOfModules.naturality_apply g.val (homOfLE (show U ≤ ⊤ from le_top)).op s
  change g.val.app (op U) (M.presheaf.map (homOfLE le_top).op s) =
    X.presheaf.map (homOfLE le_top).op (g.val.app (op ⊤) s) at hn
  have he := ((g.val.app (op U)).hom).map_smul a (M.presheaf.map (homOfLE le_top).op s)
  change _ = a * (show Γ(X, U) from g.val.app (op U) (M.presheaf.map (homOfLE le_top).op s)) at he
  exact he.trans ((congrArg (fun value : Γ(X, U) => a * value)
    (hn.trans (congrArg (X.presheaf.map (homOfLE le_top).op) hs))).trans (mul_comm _ _))
lemma isIso_fromSection {M : X.Modules} (g : M ⟶ unit X) [Mono g]
    (s : Γ(M, ⊤)) (r : Γ(X, ⊤)) (hs : g.val.app (op ⊤) s = r)
    (hprincipal : ∀ U : X.affineOpens,
      (g.val.app (op U.1)).hom.range = Ideal.span {X.presheaf.map (homOfLE le_top).op r})
    (hregular : ∀ U : X.affineOpens,
      IsLeftRegular (X.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op r)) :
    IsIso (fromSection s) := by
  apply isIso_of_affine_app
  intro U
  have hinj : Function.Injective (g.val.app (op U.1)) := by
    let : Mono g.val := inferInstanceAs (Mono ((Scheme.Modules.toPresheafOfModules X).map g))
    exact PresheafOfModules.injective_of_mono g.val (op U.1)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro a b hab
    apply hregular U
    have he := congrArg (g.val.app (op U.1)) hab
    change g.val.app (op U.1) ((fromSection s).val.app (op U.1) a) =
      g.val.app (op U.1) ((fromSection s).val.app (op U.1) b) at he
    exact (fromSection_inclusion_app g s r hs U.1 a).symm.trans
      (he.trans (fromSection_inclusion_app g s r hs U.1 b))
  · intro y
    have hy : (show Γ(X, U.1) from g.val.app (op U.1) y) ∈
        Ideal.span {X.presheaf.map (homOfLE le_top).op r} := by
      rw [← hprincipal U]
      exact ⟨y, rfl⟩
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hy
    refine ⟨a, hinj ?_⟩
    exact (fromSection_inclusion_app g s r hs U.1 a).trans ha.symm
end
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
universe u
variable {X Y : Scheme.{u}}
lemma regular_map_flat {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.Flat) {r : R} (hr : IsLeftRegular r) :
    IsLeftRegular (f r) := by
  let := f.toAlgebra
  let : Module.Flat R S := hf
  have hh : IsSMulRegular S r := Module.Flat.isSMulRegular_of_isRegular
    ⟨hr, hr.right_of_commute (fun a => mul_comm r a)⟩
  simpa only [IsSMulRegular, IsLeftRegular, Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hh
lemma restriction_regular [IsAffine X] (r : Γ(X, ⊤)) (hr : IsLeftRegular r)
    (U : X.affineOpens) :
    IsLeftRegular (X.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op r) := by
  apply regular_map_flat _ _ hr
  simpa [Scheme.Hom.appLE] using
    Scheme.Hom.flat_appLE (𝟙 X) (isAffineOpen_top X) U.2 (show U.1 ≤ (𝟙 X) ⁻¹ᵁ ⊤ from le_top)
public def restrictedInclusion (I : Y.IdealSheafData) (f : X ⟶ Y) [IsOpenImmersion f] :
    (closedModule I).restrict f ⟶ unit X :=
  (Scheme.Modules.restrictFunctor f).map (closedInclusion I) ≫
    (Scheme.Modules.restrictUnitIso f).hom
public instance restrictedInclusion_mono (I : Y.IdealSheafData) (f : X ⟶ Y)
    [IsOpenImmersion f] : Mono (restrictedInclusion I f) := by
  let : Mono (closedInclusion I) := inferInstanceAs (Mono (inclusion I.subschemeι))
  let : Mono ((Scheme.Modules.restrictFunctor f).map (closedInclusion I)) :=
    MaximalSeshadri.RestrictionExact.restriction_mono f (closedInclusion I)
  let unitIso : (unit Y).restrict f ≅ unit X := Scheme.Modules.restrictUnitIso f
  exact mono_comp ((Scheme.Modules.restrictFunctor f).map (closedInclusion I)) unitIso.hom
lemma restrictedInclusion_app (I : Y.IdealSheafData) (f : X ⟶ Y)
    [IsOpenImmersion f] (U : X.Opens) (s : Γ((closedModule I).restrict f, U)) :
    (restrictedInclusion I f).val.app (op U) s =
      (f.appIso U).hom ((closedInclusion I).val.app (op (f ''ᵁ U)) s) := rfl
lemma restricted_image (I : Y.IdealSheafData) (f : X ⟶ Y)
    [IsOpenImmersion f] (U : X.affineOpens) :
    ((restrictedInclusion I f).val.app (op U.1)).hom.range = (I.comap f).ideal U := by
  rw [I.ideal_comap_of_isOpenImmersion f U]
  ext r
  change Γ(X, U.1) at r
  change (∃ s, (restrictedInclusion I f).val.app (op U.1) s = r) ↔
    (f.appIso U.1).inv r ∈ I.ideal ⟨f ''ᵁ U.1, U.2.image_of_isOpenImmersion f⟩
  refine Iff.trans ?_ (Iff.of_eq (congrArg
    (fun ideal : Ideal Γ(Y, f ''ᵁ U.1) => (f.appIso U.1).inv r ∈ ideal)
    (closed_image I ⟨f ''ᵁ U.1, U.2.image_of_isOpenImmersion f⟩)))
  change (∃ s, _) ↔ ∃ s, (closedInclusion I).val.app (op (f ''ᵁ U.1)) s = (f.appIso U.1).inv r
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    exact (congrArg (fun k : Γ(Y, f ''ᵁ U.1) ⟶ Γ(Y, f ''ᵁ U.1) => k ((closedInclusion I).val.app (op (f ''ᵁ U.1)) s))
      (f.appIso U.1).hom_inv_id).symm.trans
        (congrArg (f.appIso U.1).inv ((restrictedInclusion_app I f U.1 s).symm.trans hs))
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    exact (restrictedInclusion_app I f U.1 s).trans
      ((congrArg (f.appIso U.1).hom hs).trans
        (congrArg (fun k : Γ(X, U.1) ⟶ Γ(X, U.1) => k r) (f.appIso U.1).inv_hom_id))
lemma frame_restriction (I : Y.IdealSheafData) (f : X ⟶ Y)
    [IsOpenImmersion f] [IsAffine X] (r : Γ(X, ⊤))
    (hprincipal : (I.comap f).ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {r})
    (hregular : IsLeftRegular r) :
    Nonempty ((closedModule I).restrict f ≅ unit X) := by
  have hr' : r ∈ (I.comap f).ideal ⟨⊤, isAffineOpen_top X⟩ := by
    rw [hprincipal]
    exact Ideal.subset_span (Set.mem_singleton r)
  have hr : r ∈ ((restrictedInclusion I f).val.app (op ⊤)).hom.range := by
    rw [restricted_image I f ⟨⊤, isAffineOpen_top X⟩]
    exact hr'
  obtain ⟨s, hs⟩ := hr
  have hi : IsIso (fromSection (M := (closedModule I).restrict f) s) := isIso_fromSection (restrictedInclusion I f) s r hs
    (fun U => ?_) (restriction_regular r hregular)
  · exact ⟨(asIso (fromSection (M := (closedModule I).restrict f) s)).symm⟩
  · rw [restricted_image I f U, ← (I.comap f).map_ideal (U := U)
      (V := ⟨⊤, isAffineOpen_top X⟩) (by change U.1 ≤ ⊤; exact le_top), hprincipal]
    simp only [Ideal.map_span, Set.image_singleton]
    rfl
end
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}}
public def frameOnRange (M : Y.Modules) (f : X ⟶ Y) [IsOpenImmersion f]
    (e : M.restrict f ≅ unit X) : M.restrict f.opensRange.ι ≅ unit f.opensRange.toScheme :=
  ((Scheme.Modules.restrictFunctorCongr f.isoOpensRange_inv_comp).app M).symm ≪≫
    (Scheme.Modules.restrictFunctorComp f.isoOpensRange.inv f).app M ≪≫
    (Scheme.Modules.restrictFunctor f.isoOpensRange.inv).mapIso e ≪≫
    Scheme.Modules.restrictUnitIso f.isoOpensRange.inv
end
end MaximalSeshadri.IdealModule
namespace MaximalSeshadri.IdealPullback
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
lemma map_top (J : X.IdealSheafData) (f : X ⟶ Y) :
    (J.map f).ideal ⟨⊤, isAffineOpen_top Y⟩ =
      (J.ideal ⟨⊤, isAffineOpen_top X⟩).comap f.appTop.hom :=
  J.ideal_map f ⟨⊤, isAffineOpen_top Y⟩ (isAffineOpen_top X)
lemma comap_top (I : Y.IdealSheafData) (f : X ⟶ Y) :
    (I.comap f).ideal ⟨⊤, isAffineOpen_top X⟩ =
      (I.ideal ⟨⊤, isAffineOpen_top Y⟩).map f.appTop.hom := by
  apply le_antisymm
  · let J : X.IdealSheafData := Scheme.IdealSheafData.ofIdealTop
      ((I.ideal ⟨⊤, isAffineOpen_top Y⟩).map f.appTop.hom)
    have h : I ≤ J.map f := by
      apply Scheme.IdealSheafData.le_of_isAffine
      rw [map_top]
      simpa [J] using Ideal.le_comap_map
    have hh := (Scheme.IdealSheafData.le_map_iff_comap_le.mp h) ⟨⊤, isAffineOpen_top X⟩
    simpa [J] using hh
  · rw [Ideal.map_le_iff_le_comap]
    have h := (I.le_map_comap f) ⟨⊤, isAffineOpen_top Y⟩
    rwa [map_top] at h
end
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
universe u
variable {R S : Type u} [CommRing R] [CommRing S]
public def specIdeal (I : Ideal R) : (Spec (CommRingCat.of R)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)
@[simp] lemma specIdeal_top (I : Ideal R) :
    (specIdeal I).ideal ⟨⊤, isAffineOpen_top _⟩ =
      I.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom := by
  simp [specIdeal]
lemma specIdeal_comap (I : Ideal R) (f : R →+* S) :
    (specIdeal I).comap (Spec.map (CommRingCat.ofHom f)) = specIdeal (I.map f) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [comap_top, specIdeal_top, specIdeal_top, Ideal.map_map, Ideal.map_map]
  congr 1
  exact congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)).symm
end
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}}
lemma comap_ι_top (I : X.IdealSheafData) (U : X.affineOpens) :
    (I.comap U.1.ι).ideal ⟨⊤, isAffineOpen_top _⟩ =
      (I.ideal U).map U.1.topIso.inv.hom := by
  rw [I.ideal_comap_of_isOpenImmersion]
  simp only [Scheme.Opens.ι_appIso, Iso.refl_inv]
  exact (I.map_ideal (U := ⟨U.1.ι ''ᵁ ⊤, (isAffineOpen_top U.1.toScheme).image_of_isOpenImmersion U.1.ι⟩)
    (V := U) (show U.1.ι ''ᵁ ⊤ ≤ U.1 from U.1.ι_image_top.le)).symm
lemma comap_ideal (I : Y.IdealSheafData) (f : X ⟶ Y)
    (U : X.affineOpens) (V : Y.affineOpens) (e : U.1 ≤ f ⁻¹ᵁ V.1) :
    (I.comap f).ideal U = (I.ideal V).map (f.appLE V.1 U.1 e).hom := by
  suffices hh : ((I.comap f).ideal U).map U.1.topIso.inv.hom =
      ((I.ideal V).map (f.appLE V.1 U.1 e).hom).map U.1.topIso.inv.hom by
    have hh' := congrArg (Ideal.map U.1.topIso.hom.hom) hh
    simpa only [Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.assoc, Category.comp_id, CommRingCat.hom_id,
      Ideal.map_id] using hh'
  rw [← comap_ι_top, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.Hom.resLE_comp_ι f e, Scheme.IdealSheafData.comap_comp,
    comap_top, comap_ι_top, Ideal.map_map, Ideal.map_map]
  simp only [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, ← CommRingCat.hom_comp,
    Iso.inv_hom_id_assoc]
end
end MaximalSeshadri.IdealPullback
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry
variable (X : Scheme)
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.InvertibleLocal
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open MaximalSeshadri.Geometry
variable {X Y : Scheme} {I : X.IdealSheafData} {f : Y ⟶ X}
lemma invertible_of_local_equations
    (hf : ∀ y : Y, ∃ U : Y.affineOpens, y ∈ U.1 ∧
      ∃ r : Γ(U.1.toScheme, ⊤), IsRegular r ∧
      ((I.comap f).comap U.1.ι).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {r}) :
    InvertiblePullbackIdeal I f := by
  let J : LineBundle Y := {
    sheaf := IdealModule.closedModule (I.comap f)
    locallyRankOne y := by
      obtain ⟨U, hyU, r, hr, hIr⟩ := hf y
      exact ⟨U.1, hyU, IdealModule.frame_restriction (I.comap f) U.1.ι r hIr hr.1⟩ }
  have : Mono (IdealModule.closedInclusion (I.comap f)) :=
    inferInstanceAs (Mono (IdealModule.inclusion (I.comap f).subschemeι))
  refine ⟨J, IdealModule.closedInclusion (I.comap f), this, ?_⟩
  intro U V e
  change ((IdealModule.closedInclusion (I.comap f)).val.app (op U.1)).hom.range = _
  rw [IdealModule.closed_image]
  exact IdealPullback.comap_ideal I f U V e
end
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open MaximalSeshadri.Geometry
theorem invertible_of_affine_equations {X : Scheme} (I : X.IdealSheafData)
    (hI : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ r : Γ(X, U.1),
      IsRegular r ∧ I.ideal U = Ideal.span {r}) :
    InvertiblePullbackIdeal I (𝟙 X) := by
  apply invertible_of_local_equations
  intro x
  obtain ⟨U, hx, r, hr, he⟩ := hI x
  let e := U.1.topIso.commRingCatIsoToRingEquiv
  have hreg : IsLeftRegular (e.symm r) := by
    intro a b hab
    apply e.injective
    apply hr.1
    simpa only [map_mul, e.apply_symm_apply] using congrArg e hab
  refine ⟨U, hx, e.symm r, ⟨hreg, hreg.right_of_commute (fun a => mul_comm _ a)⟩, ?_⟩
  rw [Scheme.IdealSheafData.comap_id, IdealPullback.comap_ι_top, he,
    Ideal.map_span, Set.image_singleton]
  rfl
end
end MaximalSeshadri.InvertibleLocal
end
end
end
end
section -- MOD 6: OAI.AlgebraicGeometry.Seshadri.Sheaves.ClosedModuleExact
section
noncomputable section
section
namespace MaximalSeshadri.IdealModule
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
variable {X Y : Scheme.{0}}
lemma structureMap_epi (f : X ⟶ Y) [IsClosedImmersion f] : Epi (structureMap f) := by
  let F := SheafOfModules.toSheaf Y.ringCatSheaf
  have hloc : TopCat.Presheaf.IsLocallySurjective (F.map (structureMap f)).hom := by
    apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
    intro U t y hy
    obtain ⟨_,⟨V,hA,rfl⟩,hyV,hVU⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hy U.isOpen
    obtain ⟨s,hs⟩ := f.app_surjective V hA
      (((F.obj ((Scheme.Modules.pushforward f).obj (unit X))).obj.map
        (homOfLE hVU).op) t)
    exact ⟨V,hVU,⟨s,hs⟩,hyV⟩
  let : Epi (F.map (structureMap f)) :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp hloc
  exact F.epi_of_epi_map inferInstance
theorem closedSequence_exact (f : X ⟶ Y) [IsClosedImmersion f] :
    (ShortComplex.mk (inclusion f) (structureMap f) (kernel.condition _)).ShortExact := by
  let := structureMap_epi f
  exact { exact := ShortComplex.exact_kernel _ }
end
end MaximalSeshadri.IdealModule
end
end
end
end
section -- MOD 8: OAI.AlgebraicGeometry.Seshadri.Sheaves.OpenBaseChange
section
namespace MaximalSeshadri.OpenBaseChange
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
variable {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens)
lemma restrict_unit_app {Z T : Scheme.{0}} (i : Z ⟶ T) [IsOpenImmersion i]
    (M : T.Modules) (W : T.Opens) :
    ((Scheme.Modules.restrictAdjunction i).unit.app M).app W =
      M.presheaf.map (homOfLE (i.image_preimage_le W)).op := rfl
lemma restrict_unit_app_iso {Z T : Scheme.{0}} (i : Z ⟶ T) [IsOpenImmersion i]
    (M : T.Modules) (W : T.Opens) (hW : W ≤ i.opensRange) :
    IsIso (((Scheme.Modules.restrictAdjunction i).unit.app M).app W) := by
  rw [restrict_unit_app]
  have he : i ''ᵁ i ⁻¹ᵁ W = W := by
    rw [i.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hW]
  have hi : IsIso (homOfLE (i.image_preimage_le W)) :=
    homOfLE_isIso_of_eq _ he
  have : IsIso (homOfLE (i.image_preimage_le W)).op :=
    isIso_op (homOfLE (i.image_preimage_le W))
  exact M.presheaf.map_isIso (homOfLE (i.image_preimage_le W)).op
public def rightSquare :
    Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι ⋙ Scheme.Modules.pushforward f ≅
      Scheme.Modules.pushforward (f ∣_ U) ⋙ Scheme.Modules.pushforward U.ι :=
  Scheme.Modules.pushforwardComp _ _ ≪≫
    Scheme.Modules.pushforwardCongr (morphismRestrict_ι f U).symm ≪≫
      (Scheme.Modules.pushforwardComp _ _).symm
public def hom (M : X.Modules) :
    ((Scheme.Modules.pushforward f).obj M).restrict U.ι ⟶
      (Scheme.Modules.pushforward (f ∣_ U)).obj (M.restrict (f ⁻¹ᵁ U).ι) :=
  (Scheme.Modules.restrictFunctor U.ι).map
    ((Scheme.Modules.pushforward f).map
      ((Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ U).ι).unit.app M)) ≫
  (Scheme.Modules.restrictFunctor U.ι).map
    ((rightSquare f U).hom.app (M.restrict (f ⁻¹ᵁ U).ι)) ≫
  (Scheme.Modules.restrictAdjunction U.ι).counit.app
    ((Scheme.Modules.pushforward (f ∣_ U)).obj (M.restrict (f ⁻¹ᵁ U).ι))
public instance hom_isIso (M : X.Modules) : IsIso (hom f U M) := by
  have ha : IsIso ((Scheme.Modules.restrictFunctor U.ι).map
    ((Scheme.Modules.pushforward f).map
      ((Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ U).ι).unit.app M))) := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro W
    change IsIso (((Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ U).ι).unit.app M).app
      (f ⁻¹ᵁ (U.ι ''ᵁ W)))
    apply restrict_unit_app_iso
    rw [Scheme.Opens.opensRange_ι]
    apply (Opens.map f.base).monotone
    simpa only [Scheme.Opens.opensRange_ι] using U.ι.image_le_opensRange W
  unfold hom
  infer_instance
public def iso (M : X.Modules) :
    ((Scheme.Modules.pushforward f).obj M).restrict U.ι ≅
      (Scheme.Modules.pushforward (f ∣_ U)).obj (M.restrict (f ⁻¹ᵁ U).ι) := asIso (hom f U M)
end
end MaximalSeshadri.OpenBaseChange
end
end
section -- MOD 9: OAI.AlgebraicGeometry.Seshadri.Sheaves.OpenPullbackUnit
section
namespace MaximalSeshadri.OpenBaseChange
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
variable {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens)
public def leftSquare :
    Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.pullback (f ∣_ U) ≅
      Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι :=
  (conjugateIsoEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction f).comp
      (Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ U).ι))
    ((Scheme.Modules.restrictAdjunction U.ι).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U)))).symm (rightSquare f U)
lemma unit_compatibility (M : Y.Modules) :
    (Scheme.Modules.restrictFunctor U.ι).map
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M) ≫
      (iso f U ((Scheme.Modules.pullback f).obj M)).hom =
    (Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U)).unit.app (M.restrict U.ι) ≫
      (Scheme.Modules.pushforward (f ∣_ U)).map ((leftSquare f U).hom.app M) := by
  let a := Scheme.Modules.pullbackPushforwardAdjunction f
  let b := Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ U).ι
  let c := Scheme.Modules.restrictAdjunction U.ι
  let d := Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U)
  have h := unit_conjugateEquiv_symm (a.comp b) (c.comp d) (rightSquare f U).hom M
  rw [Adjunction.comp_unit_app, Adjunction.comp_unit_app] at h
  change (a.unit.app M ≫ (Scheme.Modules.pushforward f).map
    (b.unit.app ((Scheme.Modules.pullback f).obj M))) ≫
      (rightSquare f U).hom.app _ =
    (c.unit.app M ≫ (Scheme.Modules.pushforward U.ι).map
      (d.unit.app (M.restrict U.ι))) ≫
      (Scheme.Modules.pushforward U.ι).map
        ((Scheme.Modules.pushforward (f ∣_ U)).map ((leftSquare f U).hom.app M)) at h
  have hc := congrArg (fun q => (Scheme.Modules.restrictFunctor U.ι).map q ≫
    c.counit.app ((Scheme.Modules.pushforward (f ∣_ U)).obj
      (((Scheme.Modules.pullback f).obj M).restrict (f ⁻¹ᵁ U).ι))) h
  simp only [Functor.map_comp, Category.assoc] at hc
  change _ = _ at hc
  have hn := c.counit.naturality
    (d.unit.app (M.restrict U.ι) ≫
      (Scheme.Modules.pushforward (f ∣_ U)).map ((leftSquare f U).hom.app M))
  dsimp only [Functor.comp_map, Functor.id_map] at hn
  rw [Functor.map_comp, Functor.map_comp] at hn
  rw [Category.assoc] at hn
  dsimp only [Functor.comp_obj, Functor.id_obj] at hn
  rw [hn] at hc
  simp only [← Category.assoc] at hc
  have ht := c.left_triangle_components M
  change (Scheme.Modules.restrictFunctor U.ι).map (c.unit.app M) ≫
    c.counit.app (M.restrict U.ι) = 𝟙 _ at ht
  rw [ht, Category.id_comp] at hc
  simpa only [a, b, c, d, iso, asIso_hom, hom, Category.assoc] using hc
end
end MaximalSeshadri.OpenBaseChange
end
end
section
namespace MaximalSeshadri.Frames
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
variable {X Y Z : Scheme.{0}}
public def frameChange {M : X.Modules} (e f : M ≅ O X) : Γ(X, ⊤)ˣ where
  val := endValue (e.inv ≫ f.hom)
  inv := endValue (f.inv ≫ e.hom)
  val_inv := by rw [← endValue_comp]; simp
  inv_val := by rw [← endValue_comp]; simp
lemma coefficient_change {M : X.Modules} (e f : M ≅ O X) (s : O X ⟶ M) :
    coefficient f s = (frameChange e f : Γ(X, ⊤)) * coefficient e s := by
  change endValue (s ≫ f.hom) = endValue (e.inv ≫ f.hom) * endValue (s ≫ e.hom)
  rw [mul_comm, ← endValue_comp]
  simp
lemma coefficient_frame {M : X.Modules} (e : M ≅ O X) : coefficient e e.inv = 1 := by
  simp [coefficient]
public def restrictFrame (φ : Y ⟶ X) [IsOpenImmersion φ] {M : X.Modules}
    (e : M ≅ O X) : M.restrict φ ≅ O Y :=
  (Scheme.Modules.restrictFunctor φ).mapIso e ≪≫ Scheme.Modules.restrictUnitIso φ
lemma endValue_restrict (φ : Y ⟶ X) [IsOpenImmersion φ] (f : O X ⟶ O X) :
    endValue (restrictSection φ f ≫ (Scheme.Modules.restrictUnitIso φ).hom) =
      φ.appTop (endValue f) := by
  change (φ.appIso ⊤).hom (f.app (φ ''ᵁ ⊤) ((φ.appIso ⊤).inv 1)) = _
  rw [map_one, end_naturality]
  change (X.presheaf.map (homOfLE (show φ ''ᵁ ⊤ ≤ ⊤ from le_top)).op ≫
    (φ.appIso ⊤).hom) (endValue f) = _
  rw [Scheme.Hom.appIso_hom']
  simp only [Scheme.Hom.appTop, Scheme.Hom.appLE,
    Scheme.Hom.naturality_assoc, ← Functor.map_comp]
  congr 1
  rw [show ((Opens.map φ.base).map (homOfLE (show φ ''ᵁ ⊤ ≤ ⊤ from le_top)).op.unop).op ≫
      (homOfLE (show (⊤ : Y.Opens) ≤ φ ⁻¹ᵁ (φ ''ᵁ ⊤) from by intro x _; exact ⟨x, Set.mem_univ _, rfl⟩)).op = 𝟙 _ from Subsingleton.elim _ _]
  change ConcreteCategory.hom (φ.app ⊤ ≫ Y.presheaf.map (𝟙 (Opposite.op ⊤))) =
    ConcreteCategory.hom (φ.app ⊤)
  exact congrArg ConcreteCategory.hom
    ((congrArg (fun morphism => φ.app ⊤ ≫ morphism) (Y.presheaf.map_id _)).trans
      (Category.comp_id _))
lemma coefficient_restrict (φ : Y ⟶ X) [IsOpenImmersion φ] {M : X.Modules}
    (e : M ≅ O X) (s : O X ⟶ M) :
    coefficient (restrictFrame φ e) (restrictSection φ s) = φ.appTop (coefficient e s) := by
  let restriction := Scheme.Modules.restrictFunctor φ
  let unitIso := Scheme.Modules.restrictUnitIso φ
  have composition :
      (unitIso.inv ≫ restriction.map s) ≫ restriction.map e.hom ≫ unitIso.hom =
        (unitIso.inv ≫ restriction.map (s ≫ e.hom)) ≫ unitIso.hom := by
    calc
      _ = unitIso.inv ≫ (restriction.map s ≫ restriction.map e.hom) ≫ unitIso.hom :=
        (Category.assoc _ _ _).trans
          (congrArg (fun morphism => unitIso.inv ≫ morphism)
            (Category.assoc _ _ _).symm)
      _ = unitIso.inv ≫ restriction.map (s ≫ e.hom) ≫ unitIso.hom :=
        congrArg (fun morphism => unitIso.inv ≫ morphism ≫ unitIso.hom)
          (restriction.map_comp s e.hom).symm
      _ = _ := (Category.assoc _ _ _).symm
  exact (congrArg endValue composition).trans (endValue_restrict φ (s ≫ e.hom))
lemma restrictUnit_comp (φ : Y ⟶ X) (ψ : X ⟶ Z)
    [IsOpenImmersion φ] [IsOpenImmersion ψ] :
    (Scheme.Modules.restrictUnitIso (φ ≫ ψ)).inv ≫
      (Scheme.Modules.restrictFunctorComp φ ψ).hom.app (O Z) =
    (Scheme.Modules.restrictUnitIso φ).inv ≫
      (Scheme.Modules.restrictFunctor φ).map (Scheme.Modules.restrictUnitIso ψ).inv := by
  ext U a
  change Z.presheaf.map (eqToHom (show ψ ''ᵁ (φ ''ᵁ U) = (φ ≫ ψ) ''ᵁ U from by simp)).op
    ((φ ≫ ψ).appIso U |>.inv |>.hom |>.toFun <| a) =
      (ψ.appIso (φ ''ᵁ U)).inv ((φ.appIso U).inv a)
  rw [Scheme.Hom.comp_appIso]
  simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv, eqToIso.inv]
  change ( (φ.appIso U).inv ≫ (ψ.appIso (φ ''ᵁ U)).inv ≫
    Z.presheaf.map _ ≫ Z.presheaf.map _) a = _
  rw [← CategoryTheory.Functor.map_comp]
  simp
  rfl
lemma restrictSection_comp (φ : Y ⟶ X) (ψ : X ⟶ Z)
    [IsOpenImmersion φ] [IsOpenImmersion ψ] {M : Z.Modules} (s : O Z ⟶ M) :
    restrictSection (φ ≫ ψ) s ≫ (Scheme.Modules.restrictFunctorComp φ ψ).hom.app M =
      restrictSection φ (restrictSection ψ s) := by
  let first := Scheme.Modules.restrictFunctor φ
  let second := Scheme.Modules.restrictFunctor ψ
  let combined := Scheme.Modules.restrictFunctor (φ ≫ ψ)
  let comparison := (Scheme.Modules.restrictFunctorComp φ ψ).hom
  let unitIso := Scheme.Modules.restrictUnitIso (φ ≫ ψ)
  calc
    _ = unitIso.inv ≫ combined.map s ≫ comparison.app M := Category.assoc _ _ _
    _ = unitIso.inv ≫ comparison.app (O Z) ≫ (second ⋙ first).map s :=
      congrArg (fun morphism => unitIso.inv ≫ morphism) (comparison.naturality s)
    _ = (unitIso.inv ≫ comparison.app (O Z)) ≫ (second ⋙ first).map s :=
      (Category.assoc _ _ _).symm
    _ = ((Scheme.Modules.restrictUnitIso φ).inv ≫
        first.map (Scheme.Modules.restrictUnitIso ψ).inv) ≫ (second ⋙ first).map s :=
      congrArg (fun morphism => morphism ≫ (second ⋙ first).map s)
        (restrictUnit_comp φ ψ)
    _ = _ := (Category.assoc _ _ _).trans
      (congrArg (fun morphism => (Scheme.Modules.restrictUnitIso φ).inv ≫ morphism)
        (first.map_comp (Scheme.Modules.restrictUnitIso ψ).inv (second.map s)).symm)
lemma coefficient_transport {M N : X.Modules} (e : M ≅ N) (f : N ≅ O X)
    (s : O X ⟶ M) : coefficient (e ≪≫ f) s = coefficient f (s ≫ e.hom) := by
  simp only [coefficient, Iso.trans_hom, Category.assoc]
lemma coefficient_restrict_comp (φ : Y ⟶ X) (ψ : X ⟶ Z)
    [IsOpenImmersion φ] [IsOpenImmersion ψ] {M : Z.Modules}
    (e : M.restrict ψ ≅ O X) (s : O Z ⟶ M) :
    coefficient ((Scheme.Modules.restrictFunctorComp φ ψ).app M ≪≫ restrictFrame φ e)
      (restrictSection (φ ≫ ψ) s) = φ.appTop (coefficient e (restrictSection ψ s)) := by
  rw [coefficient_transport]
  change coefficient (restrictFrame φ e)
    (restrictSection (φ ≫ ψ) s ≫ (Scheme.Modules.restrictFunctorComp φ ψ).hom.app M) = _
  rw [restrictSection_comp, coefficient_restrict]
lemma restrictSection_congr {φ ψ : Y ⟶ X} (h : φ = ψ)
    [IsOpenImmersion φ] [IsOpenImmersion ψ] {M : X.Modules} (s : O X ⟶ M) :
    restrictSection φ s ≫ (Scheme.Modules.restrictFunctorCongr h).hom.app M =
      restrictSection ψ s := by
  subst ψ
  have H : (Scheme.Modules.restrictFunctorCongr (show φ = φ from rfl)).hom.app M = 𝟙 _ := by
    ext U a
    simp
    rfl
  rw [H, Category.comp_id]
lemma overlap_coefficients {W : Scheme.{0}} (φ : Y ⟶ X) (ψ : Z ⟶ X)
    (a : W ⟶ Y) (b : W ⟶ Z) [IsOpenImmersion φ] [IsOpenImmersion ψ]
    [IsOpenImmersion a] [IsOpenImmersion b] (h : a ≫ φ = b ≫ ψ)
    {M : X.Modules} (e : M.restrict φ ≅ O Y) (f : M.restrict ψ ≅ O Z) :
    ∃ c : Γ(W, ⊤)ˣ, ∀ s : O X ⟶ M,
      b.appTop (coefficient f (restrictSection ψ s)) =
      (c : Γ(W, ⊤)) * a.appTop (coefficient e (restrictSection φ s)) := by
  let E : M.restrict (a ≫ φ) ≅ O W :=
    (Scheme.Modules.restrictFunctorComp a φ).app M ≪≫ restrictFrame a e
  let F : M.restrict (a ≫ φ) ≅ O W :=
    (Scheme.Modules.restrictFunctorCongr h).app M ≪≫
      (Scheme.Modules.restrictFunctorComp b ψ).app M ≪≫ restrictFrame b f
  refine ⟨frameChange E F, fun s => ?_⟩
  have H := coefficient_change E F (restrictSection (a ≫ φ) s)
  have hE : coefficient E (restrictSection (a ≫ φ) s) =
      a.appTop (coefficient e (restrictSection φ s)) := coefficient_restrict_comp a φ e s
  have hF : coefficient F (restrictSection (a ≫ φ) s) =
      b.appTop (coefficient f (restrictSection ψ s)) := by
    change coefficient ((Scheme.Modules.restrictFunctorCongr h).app M ≪≫
      ((Scheme.Modules.restrictFunctorComp b ψ).app M ≪≫ restrictFrame b f)) _ = _
    rw [coefficient_transport]
    change coefficient _ (restrictSection (a ≫ φ) s ≫
      (Scheme.Modules.restrictFunctorCongr h).hom.app M) = _
    rw [restrictSection_congr]
    exact coefficient_restrict_comp b ψ f s
  rwa [hE, hF] at H
public def scalarEnd (r : Γ(X, ⊤)) : O X ⟶ O X where
  val.app U := by
    let S := X.ringCatSheaf.obj.obj U
    letI : CommRing S := inferInstanceAs (CommRing Γ(X, U.unop))
    exact ModuleCat.ofHom (LinearMap.mulLeft S
      ((X.presheaf.map (homOfLE le_top).op) r))
  val.naturality {U V} i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change Γ(X, U.unop) at a
    change (X.presheaf.map (homOfLE le_top).op r) * (X.presheaf.map i a) =
      X.presheaf.map i (X.presheaf.map (homOfLE le_top).op r * a)
    rw [map_mul, ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
@[simp] lemma endValue_scalarEnd (r : Γ(X, ⊤)) : endValue (scalarEnd r) = r := by
  change X.presheaf.map (𝟙 _) r * 1 = r
  simp
lemma end_isIso_iff (f : O X ⟶ O X) : IsIso f ↔ IsUnit (endValue f) := by
  constructor
  · intro h
    let := h
    refine isUnit_iff_exists_inv.mpr ⟨endValue (inv f), ?_⟩
    rw [← endValue_comp]
    simp
  · rintro ⟨u, hu⟩
    refine ⟨⟨scalarEnd ↑u⁻¹, ?_, ?_⟩⟩
    · apply endValue_injective
      rw [endValue_comp, ← hu, endValue_scalarEnd, endValue_id]
      exact Units.val_inv u
    · apply endValue_injective
      rw [endValue_comp, ← hu, endValue_scalarEnd, endValue_id]
      exact Units.inv_val u
lemma coefficient_isUnit_iff {M : X.Modules} (e : M ≅ O X) (s : O X ⟶ M) :
    IsUnit (coefficient e s) ↔ IsIso s := by
  change IsUnit (endValue (s ≫ e.hom)) ↔ _
  rw [← end_isIso_iff]
  exact isIso_comp_right_iff s e.hom
end
end MaximalSeshadri.Frames
end
section -- MOD 13: OAI.AlgebraicGeometry.Seshadri.Geometry.LineClosedUnit
section
namespace MaximalSeshadri.LineClosedUnit
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MaximalSeshadri.Geometry MaximalSeshadri.Frames
variable {X Y : Scheme.{0}} (f : X ⟶ Y)
public def map (L : LineBundle Y) : L.sheaf ⟶
    (Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj L.sheaf) :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L.sheaf
public def frame (L : LineBundle Y) (U : Y.Opens) (e : L.sheaf.restrict U.ι ≅ O U.toScheme) :
    ((Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj L.sheaf)).restrict U.ι ≅
      (Scheme.Modules.pushforward (f ∣_ U)).obj (O (f ⁻¹ᵁ U).toScheme) :=
  OpenBaseChange.iso f U _ ≪≫
    (Scheme.Modules.pushforward (f ∣_ U)).mapIso
      ((OpenBaseChange.leftSquare f U).app L.sheaf).symm ≪≫
    (Scheme.Modules.pushforward (f ∣_ U)).mapIso (pullbackFrame (f ∣_ U) e)
lemma framed_map (L : LineBundle Y) (U : Y.Opens)
    (e : L.sheaf.restrict U.ι ≅ O U.toScheme) :
    e.inv ≫ (Scheme.Modules.restrictFunctor U.ι).map (map f L) ≫
      (frame f L U e).hom = IdealModule.structureMap (f ∣_ U) := by
  dsimp only [map, IdealModule.structureMap]
  have hu := OpenBaseChange.unit_compatibility f U L.sheaf
  have hn := (Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U)).unit_naturality e.hom
  have hb := pullbackUnit_adjunction (f ∣_ U)
  rw [Adjunction.homEquiv_unit] at hb
  dsimp only [frame, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  simp only [← Category.assoc]
  rw [Category.assoc e.inv, hu]
  simp only [Category.assoc]
  have hec : (OpenBaseChange.leftSquare f U).hom.app L.sheaf ≫
      ((OpenBaseChange.leftSquare f U).app L.sheaf).inv = 𝟙 _ :=
    ((OpenBaseChange.leftSquare f U).app L.sheaf).hom_inv_id
  rw [← Functor.map_comp_assoc, hec]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  change e.inv ≫ (Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U)).unit.app _ ≫
    (Scheme.Modules.pushforward (f ∣_ U)).map
      ((Scheme.Modules.pullback (f ∣_ U)).map e.hom ≫ (pullbackUnitIso (f ∣_ U)).hom) = _
  rw [Functor.map_comp]
  have hn' := congrArg (fun t => e.inv ≫ t ≫
    (Scheme.Modules.pushforward (f ∣_ U)).map (pullbackUnitIso (f ∣_ U)).hom) hn
  simp only [Category.assoc, hb] at hn'
  exact hn'.trans (e.inv_hom_id_assoc _)
theorem epi [IsClosedImmersion f] (L : LineBundle Y) : Epi (map f L) := by
  apply ModuleLocal.epi_of_local
  intro y
  obtain ⟨U,hy,⟨e⟩⟩ := L.locallyRankOne y
  refine ⟨U,hy,?_⟩
  have hg : Epi (IdealModule.structureMap (f ∣_ U)) := IdealModule.structureMap_epi _
  have he := framed_map f L U e
  have : Epi (e.inv ≫ (Scheme.Modules.restrictFunctor U.ι).map (map f L) ≫
    (frame f L U e).hom) := he.symm ▸ hg
  have h1 : Epi ((Scheme.Modules.restrictFunctor U.ι).map (map f L) ≫
      (frame f L U e).hom) := epi_of_epi e.inv _
  exact (epi_comp_iff_of_isIso _ _).mp h1
end
end MaximalSeshadri.LineClosedUnit
end
end
section -- MOD 14: OAI.AlgebraicGeometry.Seshadri.Blowup.BlowupLineDescent
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames
variable {X Y : Scheme.{0}} (f : X ⟶ Y)
lemma LineBundle.pullback_unit_isIso [IsIso (IdealModule.structureMap f)]
    (L : LineBundle Y) : IsIso (LineClosedUnit.map f L) := by
  let OY : LineBundle Y := ⟨O Y,fun _ => ⟨⊤,trivial,⟨Scheme.Modules.restrictUnitIso _⟩⟩⟩
  have hu := pullbackUnit_adjunction f
  rw [Adjunction.homEquiv_unit] at hu
  have : IsIso (LineClosedUnit.map f OY ≫
      (Scheme.Modules.pushforward f).map (pullbackUnitIso f).hom) := by
    change IsIso ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (O Y) ≫
      (Scheme.Modules.pushforward f).map (pullbackUnitIso f).hom)
    rw [hu]
    exact inferInstanceAs (IsIso (IdealModule.structureMap f))
  have unitIsIso : IsIso (C := Y.Modules) (LineClosedUnit.map f OY) :=
    (isIso_comp_right_iff _ _).mp ‹IsIso (_ ≫ _)›
  have hU (U : Y.Opens) : IsIso (IdealModule.structureMap (f ∣_ U)) := by
    rw [← LineClosedUnit.framed_map f OY U (Scheme.Modules.restrictUnitIso U.ι)]
    exact ((Scheme.Modules.restrictUnitIso U.ι).symm ≪≫
      (Scheme.Modules.restrictFunctor U.ι).mapIso
        (@asIso Y.Modules _ _ _ (LineClosedUnit.map f OY) unitIsIso) ≪≫
      LineClosedUnit.frame f OY U (Scheme.Modules.restrictUnitIso U.ι)).isIso_hom
  apply ModuleLocal.isIso_of_local
  intro y
  obtain ⟨U,hy,⟨e⟩⟩ := L.locallyRankOne y
  refine ⟨U,hy,?_⟩
  have : IsIso (e.inv ≫ (Scheme.Modules.restrictFunctor U.ι).map (LineClosedUnit.map f L) ≫
      (LineClosedUnit.frame f L U e).hom) := by
    exact (LineClosedUnit.framed_map f L U e).symm ▸ hU U
  have : IsIso (C := U.toScheme.Modules) e.inv := e.isIso_inv
  have : IsIso (C := U.toScheme.Modules) (LineClosedUnit.frame f L U e).hom :=
    (LineClosedUnit.frame f L U e).isIso_hom
  have hi := (isIso_comp_left_iff (C := U.toScheme.Modules) e.inv _).mp ‹IsIso (e.inv ≫ _)›
  exact (isIso_comp_right_iff (C := U.toScheme.Modules) _ _).mp hi
lemma pullbackSection_adjunction {M : Y.Modules} (s : O Y ⟶ M) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      ((pullbackUnitIso f).hom ≫ pullbackSection f s) =
    s ≫ (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M := by
  simp only [pullbackSection,Iso.hom_inv_id_assoc]
  rw [Adjunction.homEquiv_unit]
  exact (Scheme.Modules.pullbackPushforwardAdjunction f).unit_naturality s
lemma LineBundle.pullbackSection_bijective [IsIso (IdealModule.structureMap f)]
    (L : LineBundle Y) : Function.Bijective (pullbackSection f (M := L.sheaf)) := by
  let := L.pullback_unit_isIso f
  let η := LineClosedUnit.map f L
  have hi : Function.Injective (fun t : O X ⟶ (Scheme.Modules.pullback f).obj L.sheaf =>
      (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
        ((pullbackUnitIso f).hom ≫ t)) :=
    (Equiv.injective _).comp (fun a b h => (cancel_epi (pullbackUnitIso f).hom).mp h)
  constructor
  · intro a b h
    have hh := congrArg (fun t => (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      ((pullbackUnitIso f).hom ≫ t)) h
    rw [pullbackSection_adjunction,pullbackSection_adjunction] at hh
    exact (cancel_mono η).mp hh
  · intro t
    let a := (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      ((pullbackUnitIso f).hom ≫ t)
    refine ⟨a ≫ inv η,hi ?_⟩
    dsimp only
    rw [pullbackSection_adjunction]
    change (a ≫ inv η) ≫ η = a
    simp
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 15: OAI.AlgebraicGeometry.Seshadri.Blowup.ReesAlgebra
section
namespace MaximalSeshadri.ReesGrading
noncomputable section
open Polynomial DirectSum AlgebraicGeometry CategoryTheory
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)
public def piece (n : ℕ) : Submodule R (reesAlgebra I) where
  carrier := {p | (p : R[X]) = monomial n ((p : R[X]).coeff n)}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    change (p : R[X]) + q = monomial n (((p : R[X]) + q).coeff n)
    rw [coeff_add, map_add, ← hp, ← hq]
  smul_mem' a p hp := by
    change a • (p : R[X]) = monomial n ((a • (p : R[X])).coeff n)
    rw [coeff_smul, map_smul, ← hp]
lemma mem_piece (n : ℕ) (p : reesAlgebra I) :
    p ∈ piece I n ↔ (p : R[X]) = monomial n ((p : R[X]).coeff n) := Iff.rfl
public def component (n : ℕ) (p : reesAlgebra I) : piece I n :=
  ⟨⟨monomial n ((p : R[X]).coeff n), reesAlgebra.monomial_mem.mpr (p.property n)⟩,
    by simp [mem_piece]⟩
@[simp] lemma component_val (n : ℕ) (p : reesAlgebra I) :
    ((component I n p : reesAlgebra I) : R[X]) = monomial n ((p : R[X]).coeff n) := rfl
public def components (p : reesAlgebra I) : ⨁ n, piece I n :=
  ⟨fun n => component I n p,
    Trunc.mk ⟨(p : R[X]).support.val, fun n => by
      classical
      by_cases hn : n ∈ (p : R[X]).support
      · exact Or.inl hn
      · right
        apply Subtype.ext
        apply Subtype.ext
        have hc : (p : R[X]).coeff n = 0 := notMem_support_iff.mp hn
        simp [component_val, hc]⟩⟩
@[simp] lemma components_apply (p : reesAlgebra I) (n : ℕ) :
    components I p n = component I n p := rfl
public def componentsAdd : reesAlgebra I →+ ⨁ n, piece I n where
  toFun := components I
  map_zero' := by ext n : 1; apply Subtype.ext; apply Subtype.ext; simp [component_val]
  map_add' p q := by
    ext n : 1
    apply Subtype.ext
    apply Subtype.ext
    change monomial n (((p : R[X]) + q).coeff n) =
      monomial n ((p : R[X]).coeff n) + monomial n ((q : R[X]).coeff n)
    rw [coeff_add, map_add]
lemma piece_coeff_ne {n m : ℕ} (hnm : n ≠ m) (p : piece I n) :
    ((p : reesAlgebra I) : R[X]).coeff m = 0 := by
  rw [(mem_piece I n p.val).mp p.property, coeff_monomial, if_neg hnm]
lemma components_of_piece (n : ℕ) (p : piece I n) :
    components I p.val = DirectSum.of (fun n => piece I n) n p := by
  ext m : 1
  by_cases h : n = m
  · subst m
    rw [DirectSum.of_eq_same]
    apply Subtype.ext
    apply Subtype.ext
    exact ((mem_piece I n p.val).mp p.property).symm
  · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
    apply Subtype.ext
    apply Subtype.ext
    simp [component_val, piece_coeff_ne I h p]
lemma recompose_components (p : reesAlgebra I) :
    DirectSum.coeAddMonoidHom (piece I) (components I p) = p := by
  let f := DirectSum.coeAddMonoidHom (piece I)
  have hc (n : ℕ) :
      ((Polynomial.lcoeff R n).toAddMonoidHom.comp
        ((reesAlgebra I).val.toAddMonoidHom.comp f)) =
      ((Polynomial.lcoeff R n).toAddMonoidHom.comp
        ((reesAlgebra I).val.toAddMonoidHom.comp
          ((piece I n).subtype.toAddMonoidHom.comp (DFinsupp.evalAddMonoidHom n)))) := by
    apply DirectSum.addHom_ext
    intro m a
    dsimp only [f]
    simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of]
    change ((a : reesAlgebra I) : R[X]).coeff n =
      (((DirectSum.of (fun i => piece I i) m a) n : reesAlgebra I) : R[X]).coeff n
    by_cases h : m = n
    · subst m
      rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), piece_coeff_ne I h a]
      rfl
  apply Subtype.ext
  ext n
  have h := DFunLike.congr_fun (hc n) (components I p)
  change ((f (components I p) : reesAlgebra I) : R[X]).coeff n =
    ((component I n p : reesAlgebra I) : R[X]).coeff n at h
  simpa only [component_val, coeff_monomial, ite_true] using h
public instance gradedMonoid : SetLike.GradedMonoid (piece I) where
  one_mem := by simp [mem_piece]
  mul_mem {i j} {a b} ha hb := by
    change (a : R[X]) * b = monomial (i+j) (((a : R[X]) * b).coeff (i+j))
    rw [(mem_piece I i a).mp ha, (mem_piece I j b).mp hb,
      monomial_mul_monomial, coeff_monomial, if_pos rfl]
public instance grading : GradedAlgebra (piece I) where
  toGradedMonoid := gradedMonoid I
  decompose' := components I
  left_inv := recompose_components I
  right_inv := by
    have h : (componentsAdd I).comp (DirectSum.coeAddMonoidHom (piece I)) = .id _ := by
      apply DirectSum.addHom_ext
      intro n a
      simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of,
        AddMonoidHom.id_apply]
      exact components_of_piece I n a
    exact DFunLike.congr_fun h
public def affineBlowup : Scheme.{u} := Proj (piece I)
public def zeroEquiv : R ≃+* piece I 0 :=
  RingEquiv.ofBijective (algebraMap R (piece I 0)) (by
    constructor
    · intro a b h
      have hp := congrArg (fun p : piece I 0 => ((p : reesAlgebra I) : R[X])) h
      exact Polynomial.C_injective hp
    · intro p
      refine ⟨((p : reesAlgebra I) : R[X]).coeff 0, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact (show ((p : reesAlgebra I) : R[X]) =
        C (((p : reesAlgebra I) : R[X]).coeff 0) by
          simpa only [monomial_zero_left] using (mem_piece I 0 p.val).mp p.property).symm)
public def zeroIso : CommRingCat.of R ≅ CommRingCat.of (piece I 0) :=
  (zeroEquiv I).toCommRingCatIso
public def projection : affineBlowup I ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (piece I) ≫ Spec.map (zeroIso I).hom
public instance : IsScalarTower R (piece I 0) (reesAlgebra I) :=
  IsScalarTower.of_algebraMap_eq (R := R) (S := piece I 0) (A := reesAlgebra I)
    (fun _ => rfl)
public instance [IsNoetherianRing R] : Algebra.FiniteType (piece I 0) (reesAlgebra I) :=
  Algebra.FiniteType.of_restrictScalars_finiteType R (piece I 0) (reesAlgebra I)
public instance projection_proper [IsNoetherianRing R] : IsProper (projection I) := by
  have hP : IsProper (Proj.toSpecZero (piece I)) := inferInstance
  have hS : IsIso (Spec.map (zeroIso I).hom) := inferInstance
  have hQ : IsProper (Spec.map (zeroIso I).hom) := by infer_instance
  exact MorphismProperty.comp_mem (@IsProper) _ _ hP hQ
end
noncomputable section
open Polynomial DirectSum AlgebraicGeometry CategoryTheory HomogeneousLocalization
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)
public def generator (a : I) : reesAlgebra I :=
  ⟨monomial 1 a.val, reesAlgebra.monomial_mem.mpr (by simp [a.property])⟩
@[simp] lemma generator_val (a : I) :
    (generator I a : R[X]) = monomial 1 a.val := rfl
lemma generator_mem (a : I) : generator I a ∈ piece I 1 := by
  simp [mem_piece]
public def evaluation : reesAlgebra I →+* R :=
  (Polynomial.evalRingHom 1).comp (reesAlgebra I).val.toRingHom
@[simp] lemma evaluation_generator (a : I) : evaluation I (generator I a) = a.val := by
  simp [evaluation]
lemma evaluation_piece {n : ℕ} (p : piece I n) :
    evaluation I p.val = ((p : reesAlgebra I) : R[X]).coeff n := by
  change Polynomial.eval 1 ((p : reesAlgebra I) : R[X]) = _
  conv_lhs => rw [(mem_piece I n p.val).mp p.property]
  simp
public abbrev chart (a : I) := HomogeneousLocalization.Away (piece I) (generator I a)
public def chartMap (a : I) : chart I a →+* Localization.Away a.val :=
  (IsLocalization.map (M := Submonoid.powers (generator I a))
    (S := Localization.Away (generator I a)) (T := Submonoid.powers a.val)
    (Localization.Away a.val) (evaluation I)
    (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp⟩)).comp
      (algebraMap (chart I a) (Localization.Away (generator I a)))
lemma chartMap_mk (a : I) (n : ℕ) (p : reesAlgebra I)
    (hp : p ∈ piece I (n • (1 : ℕ))) :
    chartMap I a (HomogeneousLocalization.Away.mk (piece I) (generator_mem I a) n p hp) =
      IsLocalization.mk' (M := Submonoid.powers a.val) (Localization.Away a.val)
        (evaluation I p) ⟨a.val ^ n, ⟨n, rfl⟩⟩ := by
  simp only [chartMap, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk']
  congr 1
  apply Subtype.ext
  simp
lemma chartMap_injective (a : I) : Function.Injective (chartMap I a) := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply bot_unique
  intro x hx
  change x = 0
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (piece I)
    (generator_mem I a) x
  have hzero := RingHom.mem_ker.mp hx
  rw [chartMap_mk] at hzero
  obtain ⟨⟨b, hb⟩, hbp⟩ := (IsLocalization.mk'_eq_zero_iff (M := Submonoid.powers a.val)
    (S := Localization.Away a.val) _ _).mp hzero
  obtain ⟨j, rfl⟩ := hb
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_zero, HomogeneousLocalization.Away.val_mk,
    Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨generator I a ^ j, ⟨j, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  have hpn : p ∈ piece I n := by simpa using hp
  have he : evaluation I p = (p : R[X]).coeff n := evaluation_piece I ⟨p, hpn⟩
  change (generator I a : R[X]) ^ j * (p : R[X]) = 0
  rw [(mem_piece I n p).mp hpn, generator_val, monomial_pow, monomial_mul_monomial]
  rw [he] at hbp
  simp [hbp]
public def chartBase (a : I) : R →+* chart I a :=
  (HomogeneousLocalization.fromZeroRingHom (piece I) (Submonoid.powers (generator I a))).comp
    (zeroEquiv I).toRingHom
lemma chartMap_base (a : I) (r : R) :
    chartMap I a (chartBase I a r) = algebraMap R (Localization.Away a.val) r := by
  have h0 : algebraMap R (reesAlgebra I) r ∈ piece I (0 • (1 : ℕ)) := by
    simp [mem_piece]
  refine (chartMap_mk I a 0 (algebraMap R (reesAlgebra I) r) h0).trans ?_
  have he : evaluation I (algebraMap R (reesAlgebra I) r) = r := by simp [evaluation]
  rw [he]
  convert IsLocalization.mk'_one (M := Submonoid.powers a.val)
    (Localization.Away a.val) r using 1
  congr 1
  apply Subtype.ext
  exact pow_zero a.val
public def ratio (a b : I) : chart I a :=
  HomogeneousLocalization.Away.mk (piece I) (generator_mem I a) 1
    (generator I b) (by simpa using generator_mem I b)
lemma chartMap_ratio (a b : I) :
    chartMap I a (ratio I a b) =
      IsLocalization.mk' (M := Submonoid.powers a.val) (Localization.Away a.val)
        b.val ⟨a.val, ⟨1, pow_one _⟩⟩ := by
  simp only [ratio, chartMap_mk, evaluation_generator, pow_one]
lemma base_mul_ratio (a b : I) :
    chartBase I a a.val * ratio I a b = chartBase I a b.val := by
  apply chartMap_injective I a
  rw [map_mul, chartMap_base, chartMap_ratio, chartMap_base]
  exact IsLocalization.mk'_spec' (M := Submonoid.powers a.val)
    (Localization.Away a.val) b.val ⟨a.val, ⟨1, pow_one _⟩⟩
lemma map_ideal_principal (a : I) :
    I.map (chartBase I a) = Ideal.span {chartBase I a a.val} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro b hb
    change chartBase I a b ∈ Ideal.span {chartBase I a a.val}
    rw [Ideal.mem_span_singleton]
    exact ⟨ratio I a ⟨b, hb⟩, (base_mul_ratio I a ⟨b, hb⟩).symm⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem _ a.property
lemma chart_isDomain [IsDomain R] (a : I) (ha : a.val ≠ 0) : IsDomain (chart I a) := by
  have : IsDomain (Localization.Away a.val) := IsLocalization.Away.isDomain (Localization.Away a.val) ha
  exact Function.Injective.isDomain (chartMap I a) (chartMap_injective I a)
lemma chartBase_injective [IsDomain R] (a : I) (ha : a.val ≠ 0) :
    Function.Injective (chartBase I a) := by
  intro r s h
  apply IsLocalization.injective (Localization.Away a.val)
    (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  simpa only [chartMap_base] using congrArg (chartMap I a) h
lemma chart_generator_regular (a : I) :
    IsRegular (chartBase I a a.val) := by
  have hu : IsUnit (chartMap I a (chartBase I a a.val)) := by
    rw [chartMap_base]
    exact IsLocalization.map_units (Localization.Away a.val)
      (⟨a.val, 1, pow_one _⟩ : Submonoid.powers a.val)
  constructor
  · intro x y h
    apply chartMap_injective I a
    apply hu.isRegular.left
    simpa only [map_mul] using congrArg (chartMap I a) h
  · intro x y h
    apply chartMap_injective I a
    apply hu.isRegular.right
    simpa only [map_mul] using congrArg (chartMap I a) h
end
end MaximalSeshadri.ReesGrading
end
end
section -- MOD 16: OAI.AlgebraicGeometry.Seshadri.Blowup.ReesCharts
section
namespace MaximalSeshadri.ReesGrading
noncomputable section
open Polynomial HomogeneousLocalization
universe u v
variable {R : Type u} [CommRing R] (I : Ideal R) (a : I)
variable {B : Type v} [CommRing B] (f : R →+* B)
public def chartToLocalization : chart I a →+* Localization.Away (f a.val) :=
  (IsLocalization.map (M := Submonoid.powers a.val)
    (T := Submonoid.powers (f a.val)) (S := Localization.Away a.val)
    (Localization.Away (f a.val)) f (by
      rintro _ ⟨n, rfl⟩
      exact ⟨n, (map_pow f _ _).symm⟩)).comp (chartMap I a)
lemma chartToLocalization_mk (n : ℕ) (p : reesAlgebra I)
    (hp : p ∈ piece I (n • (1 : ℕ))) :
    chartToLocalization I a f
      (HomogeneousLocalization.Away.mk (piece I) (generator_mem I a) n p hp) =
      IsLocalization.mk' (M := Submonoid.powers (f a.val))
        (Localization.Away (f a.val)) (f (evaluation I p))
          ⟨(f a.val) ^ n, ⟨n, rfl⟩⟩ := by
  simp only [chartToLocalization, RingHom.comp_apply, chartMap_mk, IsLocalization.map_mk']
  congr 1
  apply Subtype.ext
  exact map_pow f _ _
lemma chartToLocalization_base (r : R) :
    chartToLocalization I a f (chartBase I a r) =
      algebraMap B (Localization.Away (f a.val)) (f r) := by
  simp [chartToLocalization, chartMap_base]
lemma coeff_power_dvd (hI : I.map f ≤ Ideal.span {f a.val})
    (n : ℕ) {r : R} (hr : r ∈ I ^ n) : (f a.val) ^ n ∣ f r := by
  have hm : f r ∈ (I.map f) ^ n := by
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem f hr
  have hm' := pow_le_pow_left' hI n hm
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm'
  exact hm'
lemma chartToLocalization_range (hI : I.map f ≤ Ideal.span {f a.val})
    (x : chart I a) :
    ∃ b : B, algebraMap B (Localization.Away (f a.val)) b =
      chartToLocalization I a f x := by
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (piece I)
    (generator_mem I a) x
  rw [chartToLocalization_mk]
  have hpn : p ∈ piece I n := by simpa using hp
  have he : evaluation I p = (p : R[X]).coeff n := evaluation_piece I ⟨p, hpn⟩
  obtain ⟨b, hb⟩ := coeff_power_dvd I a f hI n (p.property n)
  refine ⟨b, ?_⟩
  rw [he, hb]
  exact (IsLocalization.mk'_mul_cancel_left (M := Submonoid.powers (f a.val))
    (S := Localization.Away (f a.val)) b ⟨(f a.val) ^ n, ⟨n, rfl⟩⟩).symm
lemma localizationMap_injective (hfa : IsRegular (f a.val)) :
    Function.Injective (algebraMap B (Localization.Away (f a.val))) :=
  IsLocalization.injective _ (Submonoid.powers_le.mpr
    (isRegular_iff_mem_nonZeroDivisors.mp hfa))
public def chartLift (hI : I.map f ≤ Ideal.span {f a.val}) (hfa : IsRegular (f a.val)) :
    chart I a →+* B where
  toFun x := Classical.choose (chartToLocalization_range I a f hI x)
  map_zero' := localizationMap_injective I a f hfa (by
    rw [Classical.choose_spec (chartToLocalization_range I a f hI 0), map_zero, map_zero])
  map_one' := localizationMap_injective I a f hfa (by
    rw [Classical.choose_spec (chartToLocalization_range I a f hI 1), map_one, map_one])
  map_add' x y := localizationMap_injective I a f hfa (by
    rw [Classical.choose_spec (chartToLocalization_range I a f hI (x+y)), map_add,
      map_add, Classical.choose_spec (chartToLocalization_range I a f hI x),
      Classical.choose_spec (chartToLocalization_range I a f hI y)])
  map_mul' x y := localizationMap_injective I a f hfa (by
    rw [Classical.choose_spec (chartToLocalization_range I a f hI (x*y)), map_mul,
      map_mul, Classical.choose_spec (chartToLocalization_range I a f hI x),
      Classical.choose_spec (chartToLocalization_range I a f hI y)])
lemma chartLift_spec (hI : I.map f ≤ Ideal.span {f a.val}) (hfa : IsRegular (f a.val))
    (x : chart I a) :
    algebraMap B (Localization.Away (f a.val)) (chartLift I a f hI hfa x) =
      chartToLocalization I a f x :=
  Classical.choose_spec (chartToLocalization_range I a f hI x)
lemma chartLift_base (hI : I.map f ≤ Ideal.span {f a.val}) (hfa : IsRegular (f a.val))
    (r : R) : chartLift I a f hI hfa (chartBase I a r) = f r := by
  apply localizationMap_injective I a f hfa
  rw [chartLift_spec, chartToLocalization_base]
end
noncomputable section
open Polynomial HomogeneousLocalization
universe u v
variable {R : Type u} [CommRing R] (I : Ideal R) (a : I)
variable {B : Type v} [CommRing B] (f : R →+* B)
lemma base_pow_mul_mk (n : ℕ) (p : reesAlgebra I)
    (hp : p ∈ piece I (n • (1 : ℕ))) :
    chartBase I a (a.val ^ n) *
        HomogeneousLocalization.Away.mk (piece I) (generator_mem I a) n p hp =
      chartBase I a (evaluation I p) := by
  apply chartMap_injective I a
  rw [map_mul, chartMap_base, chartMap_base, chartMap_mk]
  exact IsLocalization.mk'_spec' (M := Submonoid.powers a.val)
    (Localization.Away a.val) (evaluation I p) ⟨a.val ^ n, n, rfl⟩
lemma chartLift_unique (hI : I.map f ≤ Ideal.span {f a.val}) (hfa : IsRegular (f a.val))
    (g : chart I a →+* B) (hg : g.comp (chartBase I a) = f) :
    g = chartLift I a f hI hfa := by
  have hb (r : R) : g (chartBase I a r) = f r := RingHom.congr_fun hg r
  ext x
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (piece I)
    (generator_mem I a) x
  apply (hfa.pow n).left
  have h₁ := congrArg g (base_pow_mul_mk I a n p hp)
  have h₂ := congrArg (chartLift I a f hI hfa) (base_pow_mul_mk I a n p hp)
  simp only [map_mul, hb, map_pow] at h₁
  simp only [map_mul, chartLift_base, map_pow] at h₂
  exact h₁.trans h₂.symm
theorem chart_universal (hI : I.map f ≤ Ideal.span {f a.val}) (hfa : IsRegular (f a.val)) :
    ∃! g : chart I a →+* B, g.comp (chartBase I a) = f := by
  refine ⟨chartLift I a f hI hfa, ?_, fun g hg => chartLift_unique I a f hI hfa g hg⟩
  ext r
  exact chartLift_base I a f hI hfa r
end
noncomputable section
open Polynomial DirectSum AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)
lemma generators_adjoin : Algebra.adjoin R (Set.range (generator I)) = ⊤ := by
  apply (Subalgebra.map_injective (f := (reesAlgebra I).val) Subtype.val_injective)
  rw [AlgHom.map_adjoin]
  have hs : (reesAlgebra I).val '' Set.range (generator I) =
      (Submodule.map (monomial 1 : R →ₗ[R] R[X]) I : Set R[X]) := by
    ext p
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a.val, a.property, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨generator I ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
  rw [hs, adjoin_monomial_eq_reesAlgebra]
  rw [Algebra.map_top, Subalgebra.range_val]
lemma generators_adjoin_zero :
    Algebra.adjoin (piece I 0) (Set.range (generator I)) = ⊤ := by
  apply top_unique
  intro p hp
  clear hp
  have hh : p ∈ Algebra.adjoin R (Set.range (generator I)) := by
    rw [generators_adjoin]
    trivial
  induction hh using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    exact (Algebra.adjoin (piece I 0) (Set.range (generator I))).algebraMap_mem (zeroEquiv I r)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy
lemma iSup_generator_basicOpen :
    ⨆ a : I, Proj.basicOpen (piece I) (generator I a) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' (piece I) (generator I)
    (fun a => ⟨1, generator_mem I a⟩) (generators_adjoin_zero I)
public def chartCover : (affineBlowup I).AffineOpenCover where
  I₀ := I
  X a := CommRingCat.of (chart I a)
  f a := Proj.awayι (m := 1) (piece I) (generator I a) (generator_mem I a) (show 0 < (1 : ℕ) from Nat.zero_lt_one)
  map_prop a := inferInstanceAs (IsOpenImmersion
    (Proj.awayι (m := 1) (piece I) (generator I a) (generator_mem I a) (show 0 < (1 : ℕ) from Nat.zero_lt_one)))
  idx x := (Opens.mem_iSup.mp ((iSup_generator_basicOpen I).ge (Set.mem_univ x))).choose
  covers x := by
    change x ∈ (Proj.awayι (m := 1) (piece I) _ _ _).opensRange
    rw [Proj.opensRange_awayι]
    exact (Opens.mem_iSup.mp ((iSup_generator_basicOpen I).ge (Set.mem_univ x))).choose_spec
lemma chartCover_projection (a : I) :
    (chartCover I).f a ≫ projection I = Spec.map (CommRingCat.ofHom (chartBase I a)) := by
  change Proj.awayι (m := 1) (piece I) (generator I a) _ _ ≫
    (Proj.toSpecZero (piece I) ≫ Spec.map (zeroIso I).hom) = _
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl
end
end MaximalSeshadri.ReesGrading
end
end
section -- MOD 17: OAI.AlgebraicGeometry.Seshadri.Blowup.ExceptionalIdeal
section
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry
public def lineBundleOfCover {X : Scheme} (M : X.Modules) (C : X.OpenCover)
    (h : ∀ i, Nonempty (M.restrict (C.f i) ≅ IdealModule.unit (C.X i))) : LineBundle X where
  sheaf := M
  locallyRankOne x := by
    refine ⟨(C.f (C.idx x)).opensRange, C.covers x, ?_⟩
    exact ⟨IdealModule.frameOnRange M (C.f (C.idx x)) (h (C.idx x)).some⟩
public def idealLineBundle {X : Scheme} (I : X.IdealSheafData) (C : X.AffineOpenCover)
    (r : ∀ i, Γ(Spec (C.X i), ⊤))
    (h : ∀ i, (I.comap (C.f i)).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {r i})
    (hr : ∀ i, IsLeftRegular (r i)) : LineBundle X :=
  lineBundleOfCover (IdealModule.closedModule I) C.openCover
    (fun i => by
      let : IsOpenImmersion (C.f i) := C.map_prop i
      exact IdealModule.frame_restriction I (C.f i) (r i) (h i) (hr i))
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.ReesGrading
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)
public def exceptionalIdeal : (affineBlowup I).IdealSheafData :=
  (IdealPullback.specIdeal I).comap (projection I)
public def chartEquation (a : I) : Γ(Spec ((chartCover I).X a), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (chart I a))).inv (chartBase I a a.val)
lemma exceptional_chart (a : I) :
    ((exceptionalIdeal I).comap ((chartCover I).f a)).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {chartEquation I a} := by
  rw [exceptionalIdeal, ← Scheme.IdealSheafData.comap_comp, chartCover_projection]
  change ((IdealPullback.specIdeal I).comap
      (Spec.map (CommRingCat.ofHom (chartBase I a)))).ideal
      ⟨(⊤ : (Spec (CommRingCat.of (chart I a))).Opens), isAffineOpen_top _⟩ =
    Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of (chart I a))).inv (chartBase I a a.val)}
  rw [IdealPullback.specIdeal_comap, IdealPullback.specIdeal_top, map_ideal_principal,
    Ideal.map_span, Set.image_singleton]
lemma chartEquation_regular (a : I) : IsLeftRegular (chartEquation I a) := by
  apply IdealModule.regular_map_flat _ _ (chart_generator_regular I a).left
  exact RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of (chart I a))).inv)
end
noncomputable section
open CategoryTheory AlgebraicGeometry
variable {R : Type} [CommRing R] (I : Ideal R)
public def exceptionalLineBundle : Geometry.LineBundle (affineBlowup I) :=
  Geometry.idealLineBundle (exceptionalIdeal I) (chartCover I) (chartEquation I)
    (exceptional_chart I) (chartEquation_regular I)
public def exceptionalInclusion : (exceptionalLineBundle I).sheaf ⟶ IdealModule.unit (affineBlowup I) :=
  IdealModule.closedInclusion (exceptionalIdeal I)
public instance exceptionalInclusion_mono : Mono (exceptionalInclusion I) := by
  exact inferInstanceAs (Mono (IdealModule.inclusion (exceptionalIdeal I).subschemeι))
end
noncomputable section
open CategoryTheory AlgebraicGeometry
variable {R : Type} [CommRing R] (I : Ideal R)
lemma exceptional_presents : Geometry.PresentsPullbackIdeal (IdealPullback.specIdeal I)
    (projection I) (exceptionalLineBundle I) (exceptionalInclusion I) := by
  refine ⟨exceptionalInclusion_mono I, fun U V e => ?_⟩
  change ((IdealModule.closedInclusion (exceptionalIdeal I)).val.app (Opposite.op U.1)).hom.range = _
  rw [IdealModule.closed_image]
  exact IdealPullback.comap_ideal (IdealPullback.specIdeal I) (projection I) U V e
theorem exceptional_invertible : Geometry.InvertiblePullbackIdeal (IdealPullback.specIdeal I)
    (projection I) :=
  ⟨exceptionalLineBundle I, exceptionalInclusion I, exceptional_presents I⟩
end
end MaximalSeshadri.ReesGrading
namespace MaximalSeshadri.BlowupLift
noncomputable section
universe u v
variable {R : Type u} [CommRing R] (I : Ideal R)
variable {S : Type v} [CommRing S] (f : R →+* S) (r : S)
variable (hI : I.map f = Ideal.span {r}) (hr : IsLeftRegular r)
public def coefficient (a : I) : S :=
  Classical.choose ((Ideal.mem_span_singleton.mp
    (show f a.val ∈ Ideal.span {r} from hI ▸ Ideal.mem_map_of_mem f a.property)))
lemma mul_coefficient (a : I) : r * coefficient I f r hI a = f a.val := by
  exact (Classical.choose_spec ((Ideal.mem_span_singleton.mp
    (show f a.val ∈ Ideal.span {r} from hI ▸ Ideal.mem_map_of_mem f a.property)))).symm
include hr in
lemma coefficients_span : Ideal.span (Set.range (coefficient I f r hI)) = ⊤ := by
  let K : Ideal S := Ideal.span (Set.range (coefficient I f r hI))
  have hmap : I.map f ≤ Submodule.map (LinearMap.mulLeft S r) K := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change f a ∈ Submodule.map (LinearMap.mulLeft S r) K
    exact ⟨coefficient I f r hI ⟨a, ha⟩,
      Ideal.subset_span (Set.mem_range_self _), mul_coefficient I f r hI ⟨a, ha⟩⟩
  have hmem : r ∈ Submodule.map (LinearMap.mulLeft S r) K := by
    apply hmap
    rw [hI]
    exact Ideal.subset_span (Set.mem_singleton r)
  obtain ⟨s, hs, hrs⟩ := hmem
  have hs1 : s = 1 := hr (by simpa using hrs)
  refine Ideal.eq_top_of_isUnit_mem (I := K) ?_ isUnit_one
  exact hs1 ▸ hs
end
end MaximalSeshadri.BlowupLift
end
end
section -- MOD 18: OAI.AlgebraicGeometry.Seshadri.Blowup.PrincipalCharts
section
namespace MaximalSeshadri.ReesGrading
noncomputable section
open Polynomial
universe u v
variable {R : Type u} [CommRing R] (I : Ideal R)
variable {S : Type v} [CommRing S] (f : R →+* S) (r : S)
variable (hI : I.map f = Ideal.span {r}) (hr : IsRegular r)
public def principalToLocalization : reesAlgebra I →+* Localization.Away r :=
  (Polynomial.eval₂RingHom ((algebraMap S (Localization.Away r)).comp f)
    (IsLocalization.Away.invSelf r)).comp (reesAlgebra I).val.toRingHom
lemma principalToLocalization_base (s : R) :
    principalToLocalization I f r (algebraMap R (reesAlgebra I) s) =
      algebraMap S (Localization.Away r) (f s) := by
  simp [principalToLocalization]
lemma principalToLocalization_generator (a : I) :
    principalToLocalization I f r (generator I a) =
      algebraMap S (Localization.Away r) (BlowupLift.coefficient I f r hI a) := by
  change (Polynomial.eval₂RingHom ((algebraMap S (Localization.Away r)).comp f)
    (IsLocalization.Away.invSelf r)) (monomial 1 a.val) = _
  simp only [coe_eval₂RingHom, eval₂_monomial, RingHom.comp_apply, pow_one]
  rw [← BlowupLift.mul_coefficient I f r hI a, map_mul]
  calc _ = (algebraMap S (Localization.Away r) r * IsLocalization.Away.invSelf r) *
      algebraMap S (Localization.Away r) (BlowupLift.coefficient I f r hI a) := by ring
       _ = _ := by rw [IsLocalization.Away.mul_invSelf, one_mul]
include hI in
lemma principalToLocalization_range (p : reesAlgebra I) :
    ∃ s : S, algebraMap S (Localization.Away r) s = principalToLocalization I f r p := by
  have hp : p ∈ Algebra.adjoin R (Set.range (generator I)) := by
    rw [generators_adjoin]
    trivial
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨a, rfl⟩ := hp
    exact ⟨BlowupLift.coefficient I f r hI a, (principalToLocalization_generator I f r hI a).symm⟩
  | algebraMap s => exact ⟨f s, (principalToLocalization_base I f r s).symm⟩
  | add p q _ _ hp hq =>
    obtain ⟨s, hs⟩ := hp
    obtain ⟨t, ht⟩ := hq
    exact ⟨s+t, by rw [map_add, hs, ht, map_add]⟩
  | mul p q _ _ hp hq =>
    obtain ⟨s, hs⟩ := hp
    obtain ⟨t, ht⟩ := hq
    exact ⟨s*t, by rw [map_mul, hs, ht, map_mul]⟩
include hr in
lemma principalLocalization_injective : Function.Injective (algebraMap S (Localization.Away r)) :=
  IsLocalization.injective _ (Submonoid.powers_le.mpr (isRegular_iff_mem_nonZeroDivisors.mp hr))
public def principalMap : reesAlgebra I →+* S where
  toFun p := Classical.choose (principalToLocalization_range I f r hI p)
  map_zero' := principalLocalization_injective r hr (by
    rw [Classical.choose_spec (principalToLocalization_range I f r hI 0), map_zero, map_zero])
  map_one' := principalLocalization_injective r hr (by
    rw [Classical.choose_spec (principalToLocalization_range I f r hI 1), map_one, map_one])
  map_add' p q := principalLocalization_injective r hr (by
    rw [Classical.choose_spec (principalToLocalization_range I f r hI (p+q)), map_add,
      map_add, Classical.choose_spec (principalToLocalization_range I f r hI p),
      Classical.choose_spec (principalToLocalization_range I f r hI q)])
  map_mul' p q := principalLocalization_injective r hr (by
    rw [Classical.choose_spec (principalToLocalization_range I f r hI (p*q)), map_mul,
      map_mul, Classical.choose_spec (principalToLocalization_range I f r hI p),
      Classical.choose_spec (principalToLocalization_range I f r hI q)])
lemma principalMap_spec (p : reesAlgebra I) :
    algebraMap S (Localization.Away r) (principalMap I f r hI hr p) =
      principalToLocalization I f r p :=
  Classical.choose_spec (principalToLocalization_range I f r hI p)
lemma principalMap_base (s : R) :
    principalMap I f r hI hr (algebraMap R (reesAlgebra I) s) = f s := by
  apply principalLocalization_injective r hr
  rw [principalMap_spec, principalToLocalization_base]
lemma principalMap_generator (a : I) :
    principalMap I f r hI hr (generator I a) = BlowupLift.coefficient I f r hI a := by
  apply principalLocalization_injective r hr
  rw [principalMap_spec, principalToLocalization_generator]
lemma principalMap_irrelevant :
    (HomogeneousIdeal.irrelevant (piece I)).toIdeal.map (principalMap I f r hI hr) = ⊤ := by
  rw [eq_top_iff, ← BlowupLift.coefficients_span I f r hI hr.left]
  apply Ideal.span_le.mpr
  rintro s ⟨a, rfl⟩
  rw [← principalMap_generator I f r hI hr]
  apply Ideal.mem_map_of_mem
  exact HomogeneousIdeal.mem_irrelevant_of_mem (piece I) (by decide : 0 < (1 : ℕ))
    (generator_mem I a)
end
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)
variable (X : Scheme.{u}) (f : R →+* Γ(X, ⊤)) (r : Γ(X, ⊤))
variable (hI : I.map f = Ideal.span {r}) (hr : IsRegular r)
public def principalScheme : X ⟶ affineBlowup I :=
  Proj.fromOfGlobalSections (piece I) (principalMap I f r hI hr)
    (principalMap_irrelevant I f r hI hr)

lemma principalScheme_projection :
    principalScheme I X f r hI hr ≫ projection I =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f) := by
  change Proj.fromOfGlobalSections (piece I) (principalMap I f r hI hr)
      (principalMap_irrelevant I f r hI hr) ≫
      (Proj.toSpecZero (piece I) ≫ Spec.map (zeroIso I).hom) = _
  rw [← Category.assoc, Proj.fromOfGlobalSections_toSpecZero, Category.assoc,
    ← Spec.map_comp]
  congr 2
  ext s
  exact principalMap_base I f r hI hr s
lemma principalScheme_preimage (a : I) :
    principalScheme I X f r hI hr ⁻¹ᵁ Proj.basicOpen (piece I) (generator I a) =
      X.basicOpen (BlowupLift.coefficient I f r hI a) := by
  exact (Proj.fromOfGlobalSections_preimage_basicOpen (piece I)
    (principalMap I f r hI hr) (principalMap_irrelevant I f r hI hr)
    Nat.zero_lt_one (generator_mem I a)).trans
    (congrArg X.basicOpen (principalMap_generator I f r hI hr a))
end
end MaximalSeshadri.ReesGrading
namespace MaximalSeshadri.ProjBase
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
lemma basicOpenToSpec_eq (f : A) :
    Scheme.forgetToLocallyRingedSpace.map (Proj.basicOpenToSpec 𝒜 f) =
      ProjectiveSpectrum.Proj.toSpec 𝒜 f := by
  refine Eq.trans ?_ (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_apply _ _ _).symm
  dsimp [Proj.basicOpenToSpec, Scheme.Opens.toSpecΓ]
  simp only [Category.assoc, ← Spec.map_comp]
  rfl
lemma basicOpenToSpec_mem (f : A) (x : Proj.basicOpen 𝒜 f)
    (z : HomogeneousLocalization.NumDenSameDeg 𝒜 (.powers f)) :
    HomogeneousLocalization.mk z ∈ ((Proj.basicOpenToSpec 𝒜 f) x).asIdeal ↔
      z.num.val ∈ x.val.asHomogeneousIdeal := by
  have he := congr($(basicOpenToSpec_eq 𝒜 f).base x)
  change (Proj.basicOpenToSpec 𝒜 f) x = (ProjectiveSpectrum.Proj.toSpec 𝒜 f).base x at he
  rw [he]
  exact ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply 𝒜 x z
lemma toSpecZero_mem (x : Proj 𝒜) (a : 𝒜 0) :
    a ∈ ((Proj.toSpecZero 𝒜) x).asIdeal ↔ a.val ∈ x.asHomogeneousIdeal := by
  simp only [Proj.toSpecZero, Scheme.Hom.comp_apply, Spec.map_apply]
  change HomogeneousLocalization.fromZeroRingHom 𝒜 (.powers (1 : A)) a ∈
    ((Proj.basicOpenToSpec 𝒜 1) _).asIdeal ↔ _
  refine (basicOpenToSpec_mem 𝒜 (1 : A) _ ⟨0, a, 1, one_mem _⟩).trans ?_
  change a.val ∈ ((Proj.basicOpen 𝒜 (1 : A)).ι
    (((Proj 𝒜).isoOfEq (Proj.basicOpen_one 𝒜)).inv ((Proj 𝒜).topIso.inv x))).asHomogeneousIdeal ↔ _
  rw [← Scheme.Hom.comp_apply, Scheme.isoOfEq_inv_ι, ← Scheme.Hom.comp_apply]
  rw [Scheme.toIso_inv_ι]; rfl
lemma toSpecZero_preimage (a : 𝒜 0) :
    Proj.toSpecZero 𝒜 ⁻¹ᵁ PrimeSpectrum.basicOpen a = Proj.basicOpen 𝒜 a.val := by
  ext x
  change a ∉ ((Proj.toSpecZero 𝒜) x).asIdeal ↔ a.val ∉ x.asHomogeneousIdeal
  exact not_congr (toSpecZero_mem 𝒜 x a)
end
end MaximalSeshadri.ProjBase
namespace MaximalSeshadri.ReesGrading
noncomputable section
open Polynomial CategoryTheory AlgebraicGeometry TopologicalSpace
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)
public instance projection_separated : IsSeparated (projection I) := by
  have hP : IsSeparated (Proj.toSpecZero (piece I)) := inferInstance
  have hQ : IsSeparated (Spec.map (zeroIso I).hom) := inferInstance
  exact MorphismProperty.comp_mem (@IsSeparated) _ _ hP hQ
lemma projection_mem (x : affineBlowup I) (s : R) :
    s ∈ ((projection I) x).asIdeal ↔
      algebraMap R (reesAlgebra I) s ∈ x.asHomogeneousIdeal := by
  change zeroEquiv I s ∈ ((Proj.toSpecZero (piece I)) x).asIdeal ↔ _
  exact ProjBase.toSpecZero_mem (piece I) x (zeroEquiv I s)
lemma projection_preimage (s : R) :
    projection I ⁻¹ᵁ PrimeSpectrum.basicOpen s =
      Proj.basicOpen (piece I) (algebraMap R (reesAlgebra I) s) := by
  ext x
  exact not_congr (projection_mem I x s)
lemma base_generator_comm (a b : I) :
    algebraMap R (reesAlgebra I) a.val * generator I b =
      algebraMap R (reesAlgebra I) b.val * generator I a := by
  apply Subtype.ext
  change C a.val * monomial 1 b.val = C b.val * monomial 1 a.val
  simp only [C_mul_monomial, mul_comm a.val b.val]
lemma projection_preimage_le_chart (a : I) :
    projection I ⁻¹ᵁ PrimeSpectrum.basicOpen a.val ≤
      Proj.basicOpen (piece I) (generator I a) := by
  rw [projection_preimage]
  intro x hx
  obtain ⟨b, hb⟩ := Opens.mem_iSup.mp ((iSup_generator_basicOpen I).ge (Set.mem_univ x))
  have h : x ∈ Proj.basicOpen (piece I)
      (algebraMap R (reesAlgebra I) a.val * generator I b) := by
    rw [Proj.basicOpen_mul]
    exact ⟨hx, hb⟩
  rw [base_generator_comm, Proj.basicOpen_mul] at h
  exact h.2
lemma chartHom_ext {S : Type*} [CommRing S] (a : I)
    (g h : chart I a →+* S) (he : g.comp (chartBase I a) = h.comp (chartBase I a))
    (hr : IsRegular (g (chartBase I a a.val))) : g = h := by
  have hb (s : R) : g (chartBase I a s) = h (chartBase I a s) := RingHom.congr_fun he s
  ext x
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (piece I)
    (generator_mem I a) x
  apply (hr.pow n).left
  have h₁ := congrArg g (base_pow_mul_mk I a n p hp)
  have h₂ := congrArg h (base_pow_mul_mk I a n p hp)
  simpa only [map_mul, map_pow, hb] using h₁.trans ((hb ((evaluation I) p)).trans h₂.symm)
end
end MaximalSeshadri.ReesGrading
end
end
section -- MOD 19: OAI.AlgebraicGeometry.Seshadri.Blowup.Uniqueness
section
namespace MaximalSeshadri.SpecMaps
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {R S : CommRingCat.{u}}
public def coordinate (f : X ⟶ Spec R) : R ⟶ Γ(X, ⊤) :=
  (Scheme.ΓSpecIso R).inv ≫ f.appTop
lemma coordinate_ext {f g : X ⟶ Spec R} (h : coordinate f = coordinate g) : f = g :=
  (ΓSpec.adjunction.homEquiv X (Opposite.op R)).symm.injective
    (Opposite.unop_injective h)
@[simp] lemma coordinate_comp (f : X ⟶ Y) (g : Y ⟶ Spec R) :
    coordinate (f ≫ g) = coordinate g ≫ f.appTop := by
  simp [coordinate]
@[simp] lemma coordinate_spec (f : R ⟶ S) : coordinate (Spec.map f) = f ≫ (Scheme.ΓSpecIso S).inv := by
  simp [coordinate]
@[simp] lemma coordinate_comp_spec (f : X ⟶ Spec S) (g : R ⟶ S) :
    coordinate (f ≫ Spec.map g) = g ≫ coordinate f := by
  simp [coordinate]
lemma factor (f : X ⟶ Spec R) :
    X.toSpecΓ ≫ Spec.map (coordinate f) = f := by
  unfold coordinate
  rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.comp_id]
lemma preimage_basicOpen (f : X ⟶ Spec R) (a : R) :
    f ⁻¹ᵁ PrimeSpectrum.basicOpen a = X.basicOpen (coordinate f a) := by
  conv_lhs => rw [← factor f]
  change X.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen (coordinate f a) = _
  exact Scheme.toSpecΓ_preimage_basicOpen _ _
lemma isUnit_of_basicOpen_eq_top (a : Γ(X, ⊤)) (h : X.basicOpen a = ⊤) : IsUnit a := by
  apply RingedSpace.isUnit_of_isUnit_germ X.toLocallyRingedSpace.toRingedSpace ⊤ a
  intro x hx
  apply (Scheme.mem_basicOpen X a x hx).mp
  rw [h]
  trivial
lemma isUnit_coordinate_of_preimage_top (f : X ⟶ Spec R) (a : R)
    (h : f ⁻¹ᵁ PrimeSpectrum.basicOpen a = ⊤) : IsUnit (coordinate f a) := by
  apply isUnit_of_basicOpen_eq_top
  rwa [preimage_basicOpen] at h
lemma ideal_unit_generator (I : Ideal R) (f : X ⟶ Spec R)
    (hI : I.map (coordinate f).hom = ⊤) (x : X) :
    ∃ a : I, x ∈ f ⁻¹ᵁ PrimeSpectrum.basicOpen a.val := by
  by_contra! hn
  have hle : I ≤ (f x).asIdeal := by
    intro a ha
    exact not_not.mp (hn ⟨a, ha⟩)
  have hmap : I.map (coordinate f).hom ≤ (X.toSpecΓ x).asIdeal := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    have hm := hle ha
    rw [← factor f, Scheme.Hom.comp_apply, Spec.map_apply] at hm
    exact hm
  rw [hI] at hmap
  exact (X.toSpecΓ x).isPrime.ne_top (top_unique hmap)
end
end MaximalSeshadri.SpecMaps
namespace MaximalSeshadri.ReesGrading
noncomputable section
open Polynomial CategoryTheory AlgebraicGeometry TopologicalSpace
open SpecMaps
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)
lemma chart_scheme_ext {Y : Scheme.{u}} (a : I)
    (g h : Y ⟶ Spec (CommRingCat.of (chart I a)))
    (he : g ≫ Spec.map (CommRingCat.ofHom (chartBase I a)) =
      h ≫ Spec.map (CommRingCat.ofHom (chartBase I a)))
    (hr : IsRegular (coordinate g (chartBase I a a.val))) : g = h := by
  apply coordinate_ext
  apply CommRingCat.hom_ext
  apply chartHom_ext I a _ _ _ hr
  have hc := congrArg coordinate he
  simp only [coordinate_comp_spec] at hc
  exact congrArg CommRingCat.Hom.hom hc
lemma ext_of_unit_generator {Y : Scheme.{u}} (a : I)
    (g h : Y ⟶ affineBlowup I) (f : Y ⟶ Spec (CommRingCat.of R))
    (hg : g ≫ projection I = f) (hh : h ≫ projection I = f)
    (hu : IsUnit (coordinate f a.val)) : g = h := by
  let : IsOpenImmersion ((chartCover I).f a) := (chartCover I).map_prop a
  have ht : f ⁻¹ᵁ PrimeSpectrum.basicOpen a.val = ⊤ := by
    rw [preimage_basicOpen, Scheme.basicOpen_of_isUnit _ hu]
  have hrange (k : Y ⟶ affineBlowup I) (hk : k ≫ projection I = f) :
      Set.range k ⊆ Set.range ((chartCover I).f a) := by
    rintro _ ⟨y, rfl⟩
    change k y ∈ ((chartCover I).f a).opensRange
    change k y ∈ (Proj.awayι (piece I) (generator I a) (generator_mem I a)
      (show 0 < (1 : ℕ) from Nat.zero_lt_one)).opensRange
    rw [Proj.opensRange_awayι]
    apply projection_preimage_le_chart I a
    change (projection I) (k y) ∈ PrimeSpectrum.basicOpen a.val
    rw [← Scheme.Hom.comp_apply, hk]
    exact ht.ge (Set.mem_univ y)
  let g' : Y ⟶ Spec (CommRingCat.of (chart I a)) :=
    IsOpenImmersion.lift (X := Spec ((chartCover I).X a)) ((chartCover I).f a) g (hrange g hg)
  let h' : Y ⟶ Spec (CommRingCat.of (chart I a)) :=
    IsOpenImmersion.lift (X := Spec ((chartCover I).X a)) ((chartCover I).f a) h (hrange h hh)
  have hg' : g' ≫ (chartCover I).f a = g :=
    IsOpenImmersion.lift_fac ((chartCover I).f a) g (hrange g hg)
  have hh' : h' ≫ (chartCover I).f a = h :=
    IsOpenImmersion.lift_fac ((chartCover I).f a) h (hrange h hh)
  have eg : g' ≫ Spec.map (CommRingCat.ofHom (chartBase I a)) = f := by
    calc
      _ = g' ≫ ((chartCover I).f a ≫ projection I) :=
        congrArg (fun morphism => g' ≫ morphism) (chartCover_projection I a).symm
      _ = (g' ≫ (chartCover I).f a) ≫ projection I :=
        (Category.assoc g' ((chartCover I).f a) (projection I)).symm
      _ = f := (congrArg (fun morphism => morphism ≫ projection I) hg').trans hg
  have eh : h' ≫ Spec.map (CommRingCat.ofHom (chartBase I a)) = f := by
    calc
      _ = h' ≫ ((chartCover I).f a ≫ projection I) :=
        congrArg (fun morphism => h' ≫ morphism) (chartCover_projection I a).symm
      _ = (h' ≫ (chartCover I).f a) ≫ projection I :=
        (Category.assoc h' ((chartCover I).f a) (projection I)).symm
      _ = f := (congrArg (fun morphism => morphism ≫ projection I) hh').trans hh
  have he : coordinate g' (chartBase I a a.val) = coordinate f a.val := by
    have hc := congrArg coordinate eg
    rw [coordinate_comp_spec] at hc
    exact ConcreteCategory.congr_hom hc a.val
  have hgh := chart_scheme_ext I a g' h' (eg.trans eh.symm) (by rw [he]; exact hu.isRegular)
  rw [← hg', ← hh', hgh]
end
end MaximalSeshadri.ReesGrading
namespace MaximalSeshadri.SchematicExt
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
variable {W X Y Z : Scheme.{u}}
lemma ext_of_ker_eq_bot_of_isSeparated {f g : X ⟶ Y}
    (s : Y ⟶ Z) [IsSeparated s] (h : f ≫ s = g ≫ s)
    (ι : W ⟶ X) (hι : ι.ker = ⊥) (hU : ι ≫ f = ι ≫ g) : f = g := by
  let X' : Over Z := Over.mk (f ≫ s)
  let Y' : Over Z := Over.mk s
  let U' : Over Z := Over.mk (ι ≫ f ≫ s)
  let f' : X' ⟶ Y' := Over.homMk f
  let g' : X' ⟶ Y' := Over.homMk g h.symm
  let ι' : U' ⟶ X' := Over.homMk ι
  have : IsSeparated Y'.hom := ‹_›
  let l : U' ⟶ equalizer f' g' := equalizer.lift ι' (by ext1; exact hU)
  have hl : l.left ≫ (equalizer.ι f' g').left = ι := by
    change (l ≫ equalizer.ι f' g').left = ι
    exact congrArg (fun k : U' ⟶ X' => k.left) (equalizer.lift_ι ι' _)
  have hk : (equalizer.ι f' g').left.ker = ⊥ := by
    apply bot_unique
    calc _ ≤ (l.left ≫ (equalizer.ι f' g').left).ker := l.left.le_ker_comp _
         _ = ⊥ := by rw [hl, hι]
  have : IsIso (equalizer.ι f' g').left := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hk
  rw [← cancel_epi (equalizer.ι f' g').left]
  exact congr($(equalizer.condition f' g').left)
lemma basicOpen_ker_eq_bot [IsAffine X] (r : Γ(X, ⊤)) (hr : IsRegular r) :
    (X.basicOpen r).ι.ker = ⊥ := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  apply bot_unique
  apply ((X.basicOpen r).ι.ideal_ker_le ⟨⊤, isAffineOpen_top X⟩).trans
  apply le_of_eq
  rw [RingHom.ker_eq_bot_iff_eq_zero]
  intro x hx
  have hinj : Function.Injective (algebraMap Γ(X, ⊤) Γ(X.basicOpen r, ⊤)) :=
    IsLocalization.injective (Γ(X.basicOpen r, ⊤))
      (Submonoid.powers_le.mpr (isRegular_iff_mem_nonZeroDivisors.mp hr))
  apply hinj
  change (algebraMap Γ(X, ⊤) Γ(X.basicOpen r, ⊤)) x = 0 at hx
  simpa only [map_zero] using hx
end
end MaximalSeshadri.SchematicExt
namespace MaximalSeshadri.ReesGrading
noncomputable section
open Polynomial CategoryTheory AlgebraicGeometry TopologicalSpace
open SpecMaps
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)
lemma ext_on_generator_open {Y : Scheme.{u}} (a : I)
    (g h : Y ⟶ affineBlowup I) (f : Y ⟶ Spec (CommRingCat.of R))
    (hg : g ≫ projection I = f) (hh : h ≫ projection I = f) :
    (f ⁻¹ᵁ PrimeSpectrum.basicOpen a.val).ι ≫ g =
      (f ⁻¹ᵁ PrimeSpectrum.basicOpen a.val).ι ≫ h := by
  let U : Y.Opens := f ⁻¹ᵁ PrimeSpectrum.basicOpen a.val
  apply ext_of_unit_generator I a _ _ (U.ι ≫ f)
  · rw [Category.assoc, hg]
  · rw [Category.assoc, hh]
  · apply isUnit_coordinate_of_preimage_top
    change U.ι ⁻¹ᵁ U = ⊤
    exact U.ι_preimage_self
lemma ext_of_unit_ideal {Y : Scheme.{u}}
    (g h : Y ⟶ affineBlowup I) (f : Y ⟶ Spec (CommRingCat.of R))
    (hg : g ≫ projection I = f) (hh : h ≫ projection I = f)
    (hI : I.map (coordinate f).hom = ⊤) : g = h := by
  refine Scheme.hom_ext_of_forall g h ?_
  intro y
  have ha : ∃ a : I, y ∈ f ⁻¹ᵁ PrimeSpectrum.basicOpen a.val :=
    ideal_unit_generator (R := CommRingCat.of R) I f hI y
  obtain ⟨a, hay⟩ := ha
  refine ⟨f ⁻¹ᵁ PrimeSpectrum.basicOpen a.val, hay, ?_⟩
  exact ext_on_generator_open I a g h f hg hh
lemma principal_basicOpen_unit_ideal {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R))
    (r : Γ(Y, ⊤)) (hI : I.map (coordinate f).hom = Ideal.span {r}) :
    I.map (coordinate ((Y.basicOpen r).ι ≫ f)).hom = ⊤ := by
  rw [coordinate_comp]
  change I.map ((Y.basicOpen r).ι.appTop.hom.comp (coordinate f).hom) = ⊤
  rw [← Ideal.map_map, hI, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
  apply isUnit_of_basicOpen_eq_top
  rw [← Scheme.preimage_basicOpen_top]
  exact (Y.basicOpen r).ι_preimage_self
lemma principal_unique {Y : Scheme.{u}} [IsAffine Y]
    (g h : Y ⟶ affineBlowup I) (f : Y ⟶ Spec (CommRingCat.of R))
    (hg : g ≫ projection I = f) (hh : h ≫ projection I = f)
    (r : Γ(Y, ⊤)) (hI : I.map (coordinate f).hom = Ideal.span {r}) (hr : IsRegular r) :
    g = h := by
  apply SchematicExt.ext_of_ker_eq_bot_of_isSeparated (projection I) (hg.trans hh.symm)
    (Y.basicOpen r).ι (SchematicExt.basicOpen_ker_eq_bot r hr)
  exact ext_of_unit_ideal I _ _ ((Y.basicOpen r).ι ≫ f)
    (by rw [Category.assoc, hg]) (by rw [Category.assoc, hh])
    (principal_basicOpen_unit_ideal I f r hI)
end
end MaximalSeshadri.ReesGrading
end
end
section -- MOD 21: OAI.AlgebraicGeometry.Seshadri.Sheaves.TensorFrames
section
noncomputable section
noncomputable section
open CategoryTheory
open CategoryTheory.Category CategoryTheory.Functor
universe v u v₁ v₂ u₁ u₂
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MonoidalCategory
open scoped AlgebraicGeometry
open MaximalSeshadri.Frames
variable {X : Scheme}
lemma tensor_unit_end {C : Type*} [Category C] [MonoidalCategory C]
    (f g : 𝟙_ C ⟶ 𝟙_ C) :
    (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ (f ≫ g) := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality, ← Category.assoc,
    unitors_equal, rightUnitor_naturality, Category.assoc]
lemma moduleTensorUnit_scalar (f g : structureSheaf X ⟶ structureSheaf X) :
    moduleTensorMap f g ≫ (moduleTensorUnit (structureSheaf X)).hom =
      (moduleTensorUnit (structureSheaf X)).hom ≫ (f ≫ g) := by
  let : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  let F : PresheafOfModules X.ringCatSheaf.obj ⥤ X.Modules :=
    PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let ε := (PresheafOfModules.sheafificationAdjunction
    (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).counit
  have h : (f.val ⊗ₘ g.val) ≫ (λ_ (structureSheaf X).val).hom =
      (λ_ (structureSheaf X).val).hom ≫ (f ≫ g).val := by
    let f₀ : 𝟙_ (PresheafOfModules X.ringCatSheaf.obj) ⟶
        𝟙_ (PresheafOfModules X.ringCatSheaf.obj) := f.val
    let g₀ : 𝟙_ (PresheafOfModules X.ringCatSheaf.obj) ⟶
        𝟙_ (PresheafOfModules X.ringCatSheaf.obj) := g.val
    exact tensor_unit_end f₀ g₀
  change F.map (f.val ⊗ₘ g.val) ≫ (F.map (λ_ (structureSheaf X).val).hom ≫ ε.app (structureSheaf X)) =
    (F.map (λ_ (structureSheaf X).val).hom ≫ ε.app (structureSheaf X)) ≫ (f ≫ g)
  refine Eq.trans (F.map_comp_assoc _ _ _).symm ?_
  refine Eq.trans
    (congrArg (fun morphism => F.map morphism ≫ ε.app (structureSheaf X)) h) ?_
  refine Eq.trans (F.map_comp_assoc _ _ _) ?_
  refine Eq.trans
    (congrArg (fun morphism => F.map (λ_ (structureSheaf X).val).hom ≫ morphism)
      (ε.naturality (f ≫ g))) ?_
  exact (Category.assoc _ _ _).symm
public def endPower (f : structureSheaf X ⟶ structureSheaf X) : ℕ → (structureSheaf X ⟶ structureSheaf X)
  | 0 => 𝟙 _
  | n + 1 => f ≫ endPower f n
lemma endValue_endPower (f : structureSheaf X ⟶ structureSheaf X) (n : ℕ) :
    endValue (endPower f n) = endValue f ^ n := by
  induction n with
  | zero =>
    change (1 : Γ(X, ⊤)) = endValue f ^ 0
    exact (pow_zero _).symm
  | succ n hn =>
    calc
      endValue (endPower f (n + 1)) = endValue f * endValue (endPower f n) :=
        endValue_comp f (endPower f n)
      _ = endValue f * endValue f ^ n := congrArg (endValue f * ·) hn
      _ = _ := (pow_succ' _ _).symm
lemma moduleTensorUnit_natural {M N : X.Modules} (g : M ⟶ N) :
    moduleTensorMap (𝟙 (structureSheaf X)) g ≫ (moduleTensorUnit N).hom =
      (moduleTensorUnit M).hom ≫ g := by
  let : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  let F : PresheafOfModules X.ringCatSheaf.obj ⥤ X.Modules :=
    PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let ε := (PresheafOfModules.sheafificationAdjunction
    (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).counit
  change F.map ((𝟙 (structureSheaf X).val) ⊗ₘ g.val) ≫
    (F.map (λ_ N.val).hom ≫ ε.app N) =
    (F.map (λ_ M.val).hom ≫ ε.app M) ≫ g
  have h : ((𝟙 (structureSheaf X).val) ⊗ₘ g.val) ≫ (λ_ N.val).hom =
      (λ_ M.val).hom ≫ g.val := by
    rw [id_tensorHom]
    exact leftUnitor_naturality g.val
  refine Eq.trans (F.map_comp_assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (fun morphism => F.map morphism ≫ ε.app N) h) ?_
  refine Eq.trans (F.map_comp_assoc _ _ _) ?_
  refine Eq.trans
    (congrArg (fun morphism => F.map (λ_ M.val).hom ≫ morphism) (ε.naturality g)) ?_
  exact (Category.assoc _ _ _).symm
lemma modulePowMap_unitPower (f : structureSheaf X ⟶ structureSheaf X) (n : ℕ) :
    modulePowMap f n ≫ (unitPowerIso n).hom =
      (unitPowerIso n).hom ≫ endPower f n := by
  induction n with
  | zero =>
    change 𝟙 (structureSheaf X) ≫ 𝟙 (structureSheaf X) = 𝟙 (structureSheaf X) ≫ 𝟙 (structureSheaf X)
    rfl
  | succ n hn =>
    change moduleTensorMap f (modulePowMap f n) ≫
      ((moduleTensorUnit _).hom ≫ (unitPowerIso n).hom) =
        ((moduleTensorUnit _).hom ≫ (unitPowerIso n).hom) ≫ (f ≫ endPower f n)
    calc
      _ = moduleTensorMap f (modulePowMap f n) ≫
          moduleTensorMap (𝟙 (structureSheaf X)) (unitPowerIso n).hom ≫
            (moduleTensorUnit (structureSheaf X)).hom := by
        rw [moduleTensorUnit_natural]
      _ = moduleTensorMap f ((unitPowerIso n).hom ≫ endPower f n) ≫
            (moduleTensorUnit (structureSheaf X)).hom := by
        rw [← Category.assoc, ← moduleTensorMap_comp, Category.comp_id, hn]
      _ = moduleTensorMap (𝟙 (structureSheaf X)) (unitPowerIso n).hom ≫
          moduleTensorMap f (endPower f n) ≫ (moduleTensorUnit (structureSheaf X)).hom := by
        rw [← Category.assoc, ← moduleTensorMap_comp, Category.id_comp]
      _ = (moduleTensorUnit (modulePow X (structureSheaf X) n)).hom ≫
          (unitPowerIso n).hom ≫ (f ≫ endPower f n) := by
        rw [moduleTensorUnit_scalar, ← Category.assoc, moduleTensorUnit_natural,
          Category.assoc]
      _ = _ := by simp only [Category.assoc]
public def globalPowerFrame {M : X.Modules} (e : M ≅ structureSheaf X) (n : ℕ) :
    modulePow X M n ≅ structureSheaf X :=
  (modulePowFunctor n).mapIso e ≪≫ unitPowerIso n
lemma powerSection_coefficient {M : X.Modules} (e : M ≅ structureSheaf X)
    (s : structureSheaf X ⟶ M) (n : ℕ) :
    coefficient (globalPowerFrame e n) (powerSection s n) = coefficient e s ^ n := by
  have section_power : powerSection s n ≫ (globalPowerFrame e n).hom =
      endPower (s ≫ e.hom) n := by
    change ((unitPowerIso n).inv ≫ modulePowMap s n) ≫
      (modulePowMap e.hom n ≫ (unitPowerIso n).hom) = _
    rw [Category.assoc, ← Category.assoc (modulePowMap s n), ← modulePowMap_comp,
      modulePowMap_unitPower, Iso.inv_hom_id_assoc]
  exact (congrArg (fun morphism : structureSheaf X ⟶ structureSheaf X =>
    endValue morphism) section_power).trans (endValue_endPower (s ≫ e.hom) n)
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
open MaximalSeshadri.Frames
variable {X : Scheme}
public def powerRestrictionUnit (U : X.Opens) (n : ℕ) :
    structureSheaf U.toScheme ≅ structureSheaf U.toScheme :=
  (Scheme.Modules.restrictUnitIso U.ι).symm ≪≫
    (Scheme.Modules.restrictFunctor U.ι).mapIso (unitPowerIso n).symm ≪≫
      modulePowRestrict U (structureSheaf X) n ≪≫
        (modulePowFunctor n).mapIso (Scheme.Modules.restrictUnitIso U.ι) ≪≫
          unitPowerIso n
lemma restrictPowerSection_factor (U : X.Opens) {M : X.Modules}
    (s : structureSheaf X ⟶ M) (n : ℕ) :
    restrictSection U.ι (powerSection s n) ≫ (modulePowRestrict U M n).hom =
      (powerRestrictionUnit U n).hom ≫
        powerSection (restrictSection U.ι s) n := by
  let restriction : X.Modules ⥤ U.toScheme.Modules := Scheme.Modules.restrictFunctor U.ι
  let unitIso : restriction.obj (structureSheaf X) ≅ structureSheaf U.toScheme :=
    Scheme.Modules.restrictUnitIso U.ι
  change (unitIso.inv ≫ restriction.map ((unitPowerIso n).inv ≫ modulePowMap s n)) ≫
      (modulePowRestrict U M n).hom =
    (unitIso.inv ≫ restriction.map (unitPowerIso n).inv ≫
      (modulePowRestrict U (structureSheaf X) n).hom ≫
      modulePowMap unitIso.hom n ≫
      (unitPowerIso n).hom) ≫
        ((unitPowerIso n).inv ≫ modulePowMap (unitIso.inv ≫ restriction.map s) n)
  rw [restriction.map_comp]
  simp only [Category.assoc]
  rw [modulePowRestrict_natural]
  rw [Iso.hom_inv_id_assoc, ← modulePowMap_comp]
  rw [unitIso.hom_inv_id_assoc]
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Frames
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
variable {X : Scheme}
lemma coefficient_injective {M : X.Modules} (e : M ≅ O X) :
    Function.Injective (coefficient e) := by
  intro s t h
  apply (cancel_mono e.hom).1
  exact endValue_injective h
lemma coefficient_precompose {M : X.Modules} (e : M ≅ O X)
    (a : O X ⟶ O X) (s : O X ⟶ M) :
    coefficient e (a ≫ s) = endValue a * coefficient e s := by
  change endValue ((a ≫ s) ≫ e.hom) = _
  rw [Category.assoc]
  exact endValue_comp a (s ≫ e.hom)
@[simp] lemma coefficient_scalarEnd {M : X.Modules} (e : M ≅ O X) (a : Γ(X, ⊤)) :
    coefficient e (scalarEnd a ≫ e.inv) = a := by
  simp only [coefficient, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    endValue_scalarEnd]
end
end MaximalSeshadri.Frames
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
open MaximalSeshadri.Frames
variable {X : Scheme}
lemma affine_function_denom [IsAffine X] (a : Γ(X, ⊤))
    (f : Γ((X.basicOpen a).toScheme, ⊤)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ g : Γ(X, ⊤),
      (X.basicOpen a).ι.appTop g = f * (X.basicOpen a).ι.appTop a ^ n := by
  obtain ⟨N, g, hg⟩ := IsLocalization.Away.surj a f
  refine ⟨N, fun n hn => ⟨g * a ^ (n - N), ?_⟩⟩
  change algebraMap Γ(X, ⊤) Γ((X.basicOpen a).toScheme, ⊤) (g * a ^ (n - N)) =
    f * algebraMap Γ(X, ⊤) Γ((X.basicOpen a).toScheme, ⊤) a ^ n
  rw [map_mul, map_pow, ← hg, mul_assoc, ← pow_add, Nat.add_sub_of_le hn]
theorem framed_affine_power_extension [IsAffine X] {M : X.Modules}
    (e : M ≅ structureSheaf X) (s : structureSheaf X ⟶ M)
    (f : Γ((X.basicOpen (coefficient e s)).toScheme, ⊤)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ t : structureSheaf X ⟶ modulePow X M n,
      restrictSection (X.basicOpen (coefficient e s)).ι t =
        scalarEnd f ≫ restrictSection (X.basicOpen (coefficient e s)).ι (powerSection s n) := by
  obtain ⟨N, hN⟩ := affine_function_denom (coefficient e s) f
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨g, hg⟩ := hN n hn
  let eₙ := globalPowerFrame e n
  refine ⟨scalarEnd g ≫ eₙ.inv, ?_⟩
  apply coefficient_injective (restrictFrame (X.basicOpen (coefficient e s)).ι eₙ)
  let φ := (X.basicOpen (coefficient e s)).ι
  have hl : coefficient (restrictFrame φ eₙ) (restrictSection φ (scalarEnd g ≫ eₙ.inv)) =
      φ.appTop g :=
    (coefficient_restrict φ eₙ _).trans (congrArg φ.appTop (coefficient_scalarEnd eₙ g))
  have hr : coefficient (restrictFrame φ eₙ) (scalarEnd f ≫ restrictSection φ (powerSection s n)) =
      f * φ.appTop (coefficient e s) ^ n := by
    calc
      _ = endValue (scalarEnd f) * coefficient (restrictFrame φ eₙ)
          (restrictSection φ (powerSection s n)) := coefficient_precompose _ _ _
      _ = f * φ.appTop (coefficient eₙ (powerSection s n)) :=
        congrArg₂ (· * ·) (endValue_scalarEnd f) (coefficient_restrict φ eₙ _)
      _ = f * φ.appTop (coefficient e s ^ n) :=
        congrArg (fun x => f * φ.appTop x) (powerSection_coefficient e s n)
      _ = _ := congrArg (f * ·) (map_pow φ.appTop.hom _ n)
  exact hl.trans (hg.trans hr.symm)
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
open MaximalSeshadri.Frames
variable {X : Scheme}
public def localPowerFrame (U : X.Opens) {M : X.Modules}
    (e : M.restrict U.ι ≅ structureSheaf U.toScheme) (n : ℕ) :
    (modulePow X M n).restrict U.ι ≅ structureSheaf U.toScheme :=
  modulePowRestrict U M n ≪≫ globalPowerFrame e n
lemma local_powerSection_coefficient (U : X.Opens) {M : X.Modules}
    (e : M.restrict U.ι ≅ structureSheaf U.toScheme)
    (s : structureSheaf X ⟶ M) (n : ℕ) :
    coefficient (localPowerFrame U e n) (restrictSection U.ι (powerSection s n)) =
      endValue (powerRestrictionUnit U n).hom *
        coefficient e (restrictSection U.ι s) ^ n := by
  change coefficient (globalPowerFrame e n)
    (restrictSection U.ι (powerSection s n) ≫ (modulePowRestrict U M n).hom) = _
  calc
    _ = coefficient (globalPowerFrame e n)
        ((powerRestrictionUnit U n).hom ≫ powerSection (restrictSection U.ι s) n) :=
      congrArg (coefficient (globalPowerFrame e n)) (restrictPowerSection_factor U s n)
    _ = endValue (powerRestrictionUnit U n).hom *
        coefficient (globalPowerFrame e n) (powerSection (restrictSection U.ι s) n) :=
      coefficient_precompose _ _ _
    _ = _ := congrArg (endValue (powerRestrictionUnit U n).hom * ·)
      (powerSection_coefficient e _ n)
lemma local_powerSection_coefficient_unit (U : X.Opens) (n : ℕ) :
    IsUnit (endValue (powerRestrictionUnit U n).hom) := by
  have h : IsIso (powerRestrictionUnit U n).hom := inferInstance
  exact (end_isIso_iff (powerRestrictionUnit U n).hom).mp h
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 22: OAI.AlgebraicGeometry.Seshadri.Sheaves.SectionOpens
section
noncomputable section
noncomputable section
open CategoryTheory
open CategoryTheory.Category CategoryTheory.Functor
universe v u v₁ v₂ u₁ u₂
namespace MaximalSeshadri.SectionOpens
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
variable {X Y : Scheme.{0}} {M N : X.Modules}
lemma isIso_of_stalks (f : M ⟶ N)
    (h : ∀ x : X, IsIso ((TopCat.Presheaf.stalkFunctor Ab x).map f.mapPresheaf)) :
    IsIso f := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  let A : TopCat.Sheaf Ab X := ⟨M.presheaf, M.isSheaf⟩
  let B : TopCat.Sheaf Ab X := ⟨N.presheaf, N.isSheaf⟩
  let φ : A ⟶ B := ⟨f.mapPresheaf⟩
  let (x : U) : IsIso ((TopCat.Presheaf.stalkFunctor Ab x.val).map φ.hom) := h x.val
  exact TopCat.Presheaf.app_isIso_of_stalkFunctor_map_iso φ U
lemma stalk_isIso_of_restrict (f : M ⟶ N) (φ : Y ⟶ X) [IsOpenImmersion φ]
    [IsIso ((Scheme.Modules.restrictFunctor φ).map f)] (y : Y) :
    IsIso ((TopCat.Presheaf.stalkFunctor Ab (φ y)).map f.mapPresheaf) := by
  apply (NatIso.isIso_map_iff (Scheme.Modules.restrictStalkNatIso φ y) f).mp
  change IsIso ((TopCat.Presheaf.stalkFunctor Ab y).map
    ((Scheme.Modules.toPresheaf Y).map ((Scheme.Modules.restrictFunctor φ).map f)))
  infer_instance
lemma restrict_isIso_of_stalks (f : M ⟶ N) (φ : Y ⟶ X) [IsOpenImmersion φ]
    (h : ∀ y : Y, IsIso ((TopCat.Presheaf.stalkFunctor Ab (φ y)).map f.mapPresheaf)) :
    IsIso ((Scheme.Modules.restrictFunctor φ).map f) := by
  apply isIso_of_stalks
  intro y
  exact (NatIso.isIso_map_iff (Scheme.Modules.restrictStalkNatIso φ y) f).mpr (h y)
lemma isIso_of_locally_isIso (f : M ⟶ N)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      IsIso ((Scheme.Modules.restrictFunctor U.ι).map f)) : IsIso f := by
  apply isIso_of_stalks
  intro x
  obtain ⟨U, hx, hU⟩ := h x
  let := hU
  exact stalk_isIso_of_restrict f U.ι ⟨x, hx⟩
public def isoOpen (f : M ⟶ N) : X.Opens :=
  ⨆ (U : X.Opens) (_ : IsIso ((Scheme.Modules.restrictFunctor U.ι).map f)), U
lemma mem_isoOpen_iff (f : M ⟶ N) (x : X) :
    x ∈ isoOpen f ↔ ∃ U : X.Opens, x ∈ U ∧
      IsIso ((Scheme.Modules.restrictFunctor U.ι).map f) := by
  simp only [isoOpen, Opens.mem_iSup]
  aesop
theorem isIso_restrict_isoOpen (f : M ⟶ N) :
    IsIso ((Scheme.Modules.restrictFunctor (isoOpen f).ι).map f) := by
  apply restrict_isIso_of_stalks
  intro x
  obtain ⟨U, hx, hU⟩ := (mem_isoOpen_iff f x.val).mp x.property
  let := hU
  exact stalk_isIso_of_restrict f U.ι ⟨x.val, hx⟩
end
end MaximalSeshadri.SectionOpens
namespace MaximalSeshadri.SectionOpens
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
variable {X Y : Scheme.{0}} {M N P : X.Modules}
lemma isoOpen_postcomp (f : M ⟶ N) (e : N ≅ P) :
    isoOpen (f ≫ e.hom) = isoOpen f := by
  apply le_antisymm
  · intro x hx
    obtain ⟨U, hxU, hU⟩ := (mem_isoOpen_iff (f ≫ e.hom) x).mp hx
    refine (mem_isoOpen_iff f x).mpr ⟨U, hxU, ?_⟩
    rw [Functor.map_comp] at hU
    let := hU
    exact IsIso.of_isIso_comp_right
      ((Scheme.Modules.restrictFunctor U.ι).map f) ((Scheme.Modules.restrictFunctor U.ι).map e.hom)
  · intro x hx
    obtain ⟨U, hxU, hU⟩ := (mem_isoOpen_iff f x).mp hx
    refine (mem_isoOpen_iff (f ≫ e.hom) x).mpr ⟨U, hxU, ?_⟩
    rw [Functor.map_comp]
    let := hU
    infer_instance
lemma isoOpen_precomp (e : P ≅ M) (f : M ⟶ N) :
    isoOpen (e.hom ≫ f) = isoOpen f := by
  apply le_antisymm
  · intro x hx
    obtain ⟨U, hxU, hU⟩ := (mem_isoOpen_iff (e.hom ≫ f) x).mp hx
    refine (mem_isoOpen_iff f x).mpr ⟨U, hxU, ?_⟩
    rw [Functor.map_comp] at hU
    let := hU
    exact IsIso.of_isIso_comp_left
      ((Scheme.Modules.restrictFunctor U.ι).map e.hom) ((Scheme.Modules.restrictFunctor U.ι).map f)
  · intro x hx
    obtain ⟨U, hxU, hU⟩ := (mem_isoOpen_iff f x).mp hx
    refine (mem_isoOpen_iff (e.hom ≫ f) x).mpr ⟨U, hxU, ?_⟩
    rw [Functor.map_comp]
    let := hU
    infer_instance
lemma isoOpen_restrict (f : M ⟶ N) (φ : Y ⟶ X) [IsOpenImmersion φ] :
    isoOpen ((Scheme.Modules.restrictFunctor φ).map f) = φ ⁻¹ᵁ isoOpen f := by
  ext y
  constructor
  · intro hy
    obtain ⟨V, hyV, hV⟩ := (mem_isoOpen_iff _ y).mp hy
    let := hV
    apply (mem_isoOpen_iff f (φ y)).mpr
    refine ⟨φ ''ᵁ V, ⟨y, hyV, rfl⟩, ?_⟩
    apply restrict_isIso_of_stalks
    intro x
    obtain ⟨z, hz, he⟩ := x.property
    change φ z = x.val at he
    change IsIso ((TopCat.Presheaf.stalkFunctor Ab x.val).map f.mapPresheaf)
    rw [← he]
    apply (NatIso.isIso_map_iff (Scheme.Modules.restrictStalkNatIso φ z) f).mp
    exact stalk_isIso_of_restrict ((Scheme.Modules.restrictFunctor φ).map f) V.ι ⟨z, hz⟩
  · intro hy
    change φ y ∈ isoOpen f at hy
    let U := φ ⁻¹ᵁ isoOpen f
    apply (mem_isoOpen_iff _ y).mpr
    refine ⟨U, hy, ?_⟩
    apply restrict_isIso_of_stalks
    intro z
    apply (NatIso.isIso_map_iff (Scheme.Modules.restrictStalkNatIso φ z.val) f).mpr
    let := isIso_restrict_isoOpen f
    exact stalk_isIso_of_restrict f (isoOpen f).ι ⟨φ z.val, z.property⟩
end
end MaximalSeshadri.SectionOpens
namespace MaximalSeshadri.Frames
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
variable {X Y : Scheme.{0}}
lemma isUnit_iff_basicOpen_top (c : Γ(X, ⊤)) :
    IsUnit c ↔ X.basicOpen c = ⊤ := by
  refine ⟨X.basicOpen_of_isUnit, fun h => ?_⟩
  apply X.toRingedSpace.isUnit_of_isUnit_germ ⊤ c
  intro x hx
  apply (X.mem_basicOpen c x hx).mp
  rw [h]
  trivial
lemma coefficient_restrict_isUnit {M : X.Modules} (e : M ≅ O X)
    (s : O X ⟶ M) (φ : Y ⟶ X) [IsOpenImmersion φ] :
    IsUnit (φ.appTop (coefficient e s)) ↔
      IsIso ((Scheme.Modules.restrictFunctor φ).map s) := by
  rw [← coefficient_restrict, coefficient_isUnit_iff]
  let unitIso : (Scheme.Modules.restrictFunctor φ).obj (O X) ≅ O Y :=
    Scheme.Modules.restrictUnitIso φ
  exact isIso_comp_left_iff unitIso.inv
    ((Scheme.Modules.restrictFunctor φ).map s)
theorem isoOpen_eq_basicOpen {M : X.Modules} (e : M ≅ O X) (s : O X ⟶ M) :
    SectionOpens.isoOpen s = X.basicOpen (coefficient e s) := by
  ext x
  constructor
  · intro hx
    obtain ⟨U, hxU, hU⟩ := (SectionOpens.mem_isoOpen_iff s x).mp hx
    have hc := (coefficient_restrict_isUnit e s U.ι).mpr hU
    have hb := U.toScheme.basicOpen_of_isUnit hc
    rw [← Scheme.preimage_basicOpen_top] at hb
    have H : (⟨x, hxU⟩ : U.toScheme) ∈ U.ι ⁻¹ᵁ X.basicOpen (coefficient e s) := by
      rw [hb]; trivial
    exact H
  · intro hx
    let U := X.basicOpen (coefficient e s)
    refine (SectionOpens.mem_isoOpen_iff s x).mpr ⟨U, hx, ?_⟩
    apply (coefficient_restrict_isUnit e s U.ι).mp
    apply (isUnit_iff_basicOpen_top _).mpr
    rw [← Scheme.preimage_basicOpen_top]
    ext z
    change z.val ∈ X.basicOpen (coefficient e s) ↔ True
    exact iff_true_intro z.property
lemma isoOpen_restrictSection {M : X.Modules} (s : O X ⟶ M)
    (φ : Y ⟶ X) [IsOpenImmersion φ] :
    SectionOpens.isoOpen (restrictSection φ s) = φ ⁻¹ᵁ SectionOpens.isoOpen s := by
  exact (SectionOpens.isoOpen_precomp (Scheme.Modules.restrictUnitIso φ).symm
    ((Scheme.Modules.restrictFunctor φ).map s)).trans (SectionOpens.isoOpen_restrict s φ)
theorem preimage_isoOpen {M : X.Modules} (s : O X ⟶ M)
    (φ : Y ⟶ X) [IsOpenImmersion φ] (e : M.restrict φ ≅ O Y) :
    φ ⁻¹ᵁ SectionOpens.isoOpen s =
      Y.basicOpen (coefficient e (restrictSection φ s)) := by
  rw [← isoOpen_restrictSection, isoOpen_eq_basicOpen e]
end
end MaximalSeshadri.Frames
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
open MaximalSeshadri.Frames
variable {X : Scheme}
theorem LineBundle.sectionOpen_power (L : LineBundle X) (s : GlobalSections X L.sheaf)
    {n : ℕ} (hn : 0 < n) :
    sectionOpen X (powerSection s n) = sectionOpen X s := by
  have hlocal (U : X.Opens) (e : L.sheaf.restrict U.ι ≅ structureSheaf U.toScheme) :
      U.ι ⁻¹ᵁ sectionOpen X (powerSection s n) = U.ι ⁻¹ᵁ sectionOpen X s := by
    change U.ι ⁻¹ᵁ SectionOpens.isoOpen (powerSection s n) =
      U.ι ⁻¹ᵁ SectionOpens.isoOpen s
    calc
      _ = U.toScheme.basicOpen (coefficient (localPowerFrame U e n)
          (restrictSection U.ι (powerSection s n))) :=
        preimage_isoOpen (powerSection s n) U.ι (localPowerFrame U e n)
      _ = U.toScheme.basicOpen (endValue (powerRestrictionUnit U n).hom *
          coefficient e (restrictSection U.ι s) ^ n) :=
        congrArg U.toScheme.basicOpen (local_powerSection_coefficient U e s n)
      _ = U.toScheme.basicOpen (coefficient e (restrictSection U.ι s)) := by
        rw [Scheme.basicOpen_mul,
          Scheme.basicOpen_of_isUnit _ (local_powerSection_coefficient_unit U n),
          top_inf_eq]
        exact U.toScheme.basicOpen_pow (coefficient e (restrictSection U.ι s)) hn
      _ = _ := (preimage_isoOpen s U.ι e).symm
  ext x
  obtain ⟨U, hxU, ⟨e⟩⟩ := L.locallyRankOne x
  have h := congrArg (fun V : U.toScheme.Opens => (⟨x, hxU⟩ : U.toScheme) ∈ V) (hlocal U e)
  exact Iff.of_eq h
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 23: OAI.AlgebraicGeometry.Seshadri.Sheaves.Sections
section
noncomputable section
noncomputable section
open CategoryTheory
open CategoryTheory.Category CategoryTheory.Functor
universe v u v₁ v₂ u₁ u₂
namespace MaximalSeshadri.Frames
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open scoped AlgebraicGeometry
variable {X : Scheme}
public def moduleSectionsTopEquiv {T : TopCat} (R : Sheaf (Opens.grothendieckTopology T) RingCat)
    (M : SheafOfModules R) : M.sections ≃ M.val.obj (op ⊤) where
  toFun s := s.val (op ⊤)
  invFun t := PresheafOfModules.sectionsMk
    (fun U => M.val.map (homOfLE le_top).op t)
    (by
      intro U V i
      rw [← M.val.map_comp_apply]
      exact M.val.congr_map_apply (Subsingleton.elim _ _) t)
  left_inv s := by
    apply PresheafOfModules.sections_ext
    intro U
    exact s.property (homOfLE le_top).op
  right_inv t := by
    change M.val.map (𝟙 (op ⊤)) t = t
    rw [M.val.map_id]
    rfl
public def moduleSectionEquiv (M : X.Modules) : (O X ⟶ M) ≃ Γ(M, ⊤) :=
  M.unitHomEquiv.trans (moduleSectionsTopEquiv X.ringCatSheaf M)
@[simp] lemma moduleSectionEquiv_apply (M : X.Modules) (s : O X ⟶ M) :
    moduleSectionEquiv M s = s.app ⊤ (1 : Γ(X, ⊤)) := rfl
public def openSectionEquiv (M : X.Modules) (U : X.Opens) :
    (O U.toScheme ⟶ M.restrict U.ι) ≃ Γ(M, U) :=
  (moduleSectionEquiv (M.restrict U.ι)).trans
    (let e := M.presheaf.mapIso (eqToIso U.ι_image_top.symm).op
     { toFun := e.hom
       invFun := e.inv
       left_inv := fun t => Iso.hom_inv_id_apply e t
       right_inv := fun t => Iso.inv_hom_id_apply e t })
lemma section_value_natural {M : X.Modules} (s : O X ⟶ M) {U V : X.Opens} (i : U ⟶ V) :
    M.presheaf.map i.op (s.app V (1 : Γ(X, V))) = s.app U (1 : Γ(X, U)) := by
  have h := CategoryTheory.congr_fun (s.mapPresheaf.naturality i.op) (1 : Γ(X, V))
  change s.app U (X.presheaf.map i.op (1 : Γ(X, V))) =
    M.presheaf.map i.op (s.app V (1 : Γ(X, V))) at h
  simpa only [map_one] using h.symm
@[simp] lemma openSectionEquiv_restrict {M : X.Modules} (s : O X ⟶ M) (U : X.Opens) :
    openSectionEquiv M U (restrictSection U.ι s) = s.app U (1 : Γ(X, U)) := by
  change M.presheaf.map (eqToHom U.ι_image_top.symm).op
    (s.app (U.ι ''ᵁ ⊤) ((U.ι.appIso ⊤).inv (1 : Γ(U.toScheme, ⊤)))) = _
  rw [map_one]
  exact section_value_natural s (eqToHom U.ι_image_top.symm)
end
end MaximalSeshadri.Frames
namespace MaximalSeshadri.Frames
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
variable {X : Scheme}
lemma moduleSectionEquiv_scalar {M : X.Modules} (f : Γ(X, ⊤)) (s : O X ⟶ M) :
    moduleSectionEquiv M (scalarEnd f ≫ s) = f • moduleSectionEquiv M s := by
  change s.app ⊤ (endValue (scalarEnd f)) = f • s.app ⊤ (1 : Γ(X, ⊤))
  rw [endValue_scalarEnd]
  have scalar := s.app_smul (r := f) (x := (1 : Γ(X, ⊤)))
  change s.app ⊤ (f * 1 : Γ(X, ⊤)) = _ at scalar
  simpa only [mul_one] using scalar
lemma openSectionEquiv_scalar (M : X.Modules) (U : X.Opens)
    (f : Γ(U.toScheme, ⊤)) (s : O U.toScheme ⟶ M.restrict U.ι) :
    openSectionEquiv M U (scalarEnd f ≫ s) = U.topIso.hom f • openSectionEquiv M U s := by
  change M.presheaf.map (eqToHom U.ι_image_top.symm).op
    (moduleSectionEquiv (M.restrict U.ι) (scalarEnd f ≫ s)) = _
  rw [moduleSectionEquiv_scalar]
  change M.presheaf.map (eqToHom U.ι_image_top.symm).op
    ((U.ι.appIso ⊤).inv f • (show Γ(M, U.ι ''ᵁ ⊤) from moduleSectionEquiv (M.restrict U.ι) s)) = _
  rw [M.map_smul, U.ι_appIso]
  rfl
lemma openSectionEquiv_restrict_value (M : X.Modules) (U : X.Opens)
    (s : O U.toScheme ⟶ M.restrict U.ι) (W : U.toScheme.Opens) :
    M.presheaf.map (homOfLE (U.ι_image_le W)).op (openSectionEquiv M U s) =
      s.app W (1 : Γ(U.toScheme, W)) := by
  have h := section_value_natural s (homOfLE (show W ≤ ⊤ from le_top))
  change M.presheaf.map (U.ι.opensFunctor.map (homOfLE (show W ≤ ⊤ from le_top))).op
    (s.app ⊤ (1 : Γ(U.toScheme, ⊤))) = _ at h
  change M.presheaf.map (homOfLE (U.ι_image_le W)).op
    (M.presheaf.map (eqToHom U.ι_image_top.symm).op (s.app ⊤ (1 : Γ(U.toScheme, ⊤)))) = _
  exact (M.presheaf.map_comp_apply (eqToHom U.ι_image_top.symm).op
    (homOfLE (U.ι_image_le W)).op
    (show Γ(M, U.ι ''ᵁ ⊤) from s.app ⊤ (1 : Γ(U.toScheme, ⊤)))).symm.trans h
lemma image_section_extension (M : X.Modules) (U : X.Opens)
    (s t : O U.toScheme ⟶ M.restrict U.ι) (W : U.toScheme.Opens)
    (f : Γ(W.toScheme, ⊤))
    (h : restrictSection W.ι t = scalarEnd f ≫ restrictSection W.ι s) :
    M.presheaf.map (homOfLE (U.ι_image_le W)).op (openSectionEquiv M U t) =
      (U.ι.appIso W).inv (W.topIso.hom f) • M.presheaf.map (homOfLE (U.ι_image_le W)).op
        (openSectionEquiv M U s) := by
  have hh := congrArg (openSectionEquiv (M.restrict U.ι) W) h
  rw [openSectionEquiv_restrict, openSectionEquiv_scalar, openSectionEquiv_restrict] at hh
  rw [openSectionEquiv_restrict_value, openSectionEquiv_restrict_value]
  exact hh
end
end MaximalSeshadri.Frames
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
open MaximalSeshadri.Frames
variable {X : Scheme}
theorem local_affine_power_extension (U : X.Opens) [IsAffine U.toScheme]
    {M : X.Modules} (e : M.restrict U.ι ≅ structureSheaf U.toScheme)
    (s : GlobalSections X M)
    (f : Γ((U.toScheme.basicOpen (coefficient e (restrictSection U.ι s))).toScheme, ⊤)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ t : structureSheaf U.toScheme ⟶ (modulePow X M n).restrict U.ι,
      restrictSection (U.toScheme.basicOpen (coefficient e (restrictSection U.ι s))).ι t =
        scalarEnd f ≫ restrictSection
          (U.toScheme.basicOpen (coefficient e (restrictSection U.ι s))).ι
          (restrictSection U.ι (powerSection s n)) := by
  let a := coefficient e (restrictSection U.ι s)
  obtain ⟨N, hN⟩ := affine_function_denom a f
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨g, hg⟩ := hN n hn
  let eₙ := localPowerFrame U e n
  let c := endValue (powerRestrictionUnit U n).hom
  let φ := (U.toScheme.basicOpen a).ι
  refine ⟨scalarEnd (c * g) ≫ eₙ.inv, ?_⟩
  apply coefficient_injective (restrictFrame φ eₙ)
  calc
    _ = φ.appTop (c * g) := (coefficient_restrict φ eₙ _).trans
      (congrArg φ.appTop (coefficient_scalarEnd eₙ (c * g)))
    _ = φ.appTop c * φ.appTop g := map_mul φ.appTop.hom c g
    _ = φ.appTop c * (f * φ.appTop a ^ n) := congrArg (φ.appTop c * ·) hg
    _ = f * φ.appTop (c * a ^ n) := by
      simp only [map_mul, map_pow]
      ring
    _ = f * φ.appTop (coefficient eₙ (restrictSection U.ι (powerSection s n))) :=
      congrArg (fun z => f * φ.appTop z) (local_powerSection_coefficient U e s n).symm
    _ = endValue (scalarEnd f) * coefficient (restrictFrame φ eₙ)
        (restrictSection φ (restrictSection U.ι (powerSection s n))) :=
      congrArg₂ (· * ·) (endValue_scalarEnd f).symm (coefficient_restrict φ eₙ _).symm
    _ = _ := (coefficient_precompose _ _ _).symm
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
variable {X : Scheme}
lemma trivialModule_restriction_injective [IsIntegral X] (M : X.Modules)
    (e : M ≅ structureSheaf X) {U V : X.Opens} (i : U ⟶ V) [Nonempty U] :
    Function.Injective (M.presheaf.map i.op) := by
  intro s t h
  apply (ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.toPresheaf X).mapIso e).app (Opposite.op V)).hom).injective
  have hn := e.hom.mapPresheaf.naturality i.op
  have heq := congrArg (fun a => e.hom.app U a) h
  have hh (a : Γ(M, V)) :
      e.hom.app U (M.presheaf.map i.op a) =
        X.presheaf.map i.op (e.hom.app V a) := by
    exact CategoryTheory.congr_fun hn a
  rw [hh, hh] at heq
  exact map_injective_of_isIntegral X i heq
theorem LineBundle.restriction_injective [IsIntegral X] (L : LineBundle X)
    {U V : X.Opens} (i : U ⟶ V) [Nonempty U] :
    Function.Injective (L.sheaf.presheaf.map i.op) := by
  intro s t h
  apply L.sheaf.isSheaf.section_ext
  intro x hx
  obtain ⟨T, hxT, ⟨e⟩⟩ := L.locallyRankOne x
  let f := T.ι
  let U' : T.toScheme.Opens := f ⁻¹ᵁ U
  let V' : T.toScheme.Opens := f ⁻¹ᵁ V
  have hU' : Nonempty U' := by
    obtain ⟨y, hyT, hyU⟩ := nonempty_preirreducible_inter T.isOpen U.isOpen
      ⟨x, hxT⟩ (by obtain ⟨u⟩ := ‹Nonempty U›; exact ⟨u.val, u.property⟩)
    exact ⟨⟨⟨y, hyT⟩, hyU⟩⟩
  have : Nonempty U' := hU'
  have : Nonempty T := ⟨⟨x, hxT⟩⟩
  let j : U' ⟶ V' := homOfLE (fun _ h => leOfHom i h)
  let W := f ''ᵁ V'
  have hWV : W ≤ V := f.image_preimage_le V
  refine ⟨W, hWV, ?_, ?_⟩
  · exact ⟨⟨x, hxT⟩, hx, rfl⟩
  · apply trivialModule_restriction_injective (L.sheaf.restrict f) e j
    change L.sheaf.presheaf.map ((f.opensFunctor.map j).op)
        (L.sheaf.presheaf.map (homOfLE hWV).op s) =
      L.sheaf.presheaf.map ((f.opensFunctor.map j).op)
        (L.sheaf.presheaf.map (homOfLE hWV).op t)
    have hh := congrArg
      (fun a => L.sheaf.presheaf.map (homOfLE (f.image_preimage_le U)).op a) h
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp] at hh ⊢
    have eq : i.op ≫ (homOfLE (f.image_preimage_le U)).op =
        (homOfLE hWV).op ≫ (f.opensFunctor.map j).op := Subsingleton.elim _ _
    rw [eq] at hh
    exact hh
theorem LineBundle.section_restriction_injective [IsIntegral X] (L : LineBundle X)
    (U : X.Opens) [Nonempty U] :
    Function.Injective (fun s : GlobalSections X L.sheaf => s.app U (1 : Γ(X, U))) := by
  intro s t h
  have natural (s : GlobalSections X L.sheaf) (V : X.Opens) :
      s.app V (1 : Γ(X, V)) = L.sheaf.presheaf.map
        (homOfLE (show V ≤ ⊤ from le_top)).op (s.app ⊤ (1 : Γ(X, ⊤))) := by
    have hs := CategoryTheory.congr_fun (s.mapPresheaf.naturality
      (homOfLE (show V ≤ ⊤ from le_top)).op) (1 : Γ(X, ⊤))
    change s.app V (X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op 1) =
      L.sheaf.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op
        (s.app ⊤ (1 : Γ(X, ⊤))) at hs
    simpa only [map_one, ConcreteCategory.comp_apply] using hs
  have ht : s.app ⊤ (1 : Γ(X, ⊤)) = t.app ⊤ (1 : Γ(X, ⊤)) := by
    apply L.restriction_injective (homOfLE (show U ≤ ⊤ from le_top))
    rw [← natural s U, ← natural t U]
    exact h
  ext V a
  change Γ(X, V) at a
  have hv : s.app V (1 : Γ(X, V)) = t.app V (1 : Γ(X, V)) := by
    rw [natural s, natural t, ht]
  have scalar (s : GlobalSections X L.sheaf) :
      s.app V a = a • s.app V (1 : Γ(X, V)) := by
    have hs := s.app_smul (r := a) (x := (1 : Γ(X, V)))
    change s.app V (a * 1 : Γ(X, V)) = _ at hs
    simpa only [mul_one] using hs
  rw [scalar s, scalar t, hv]
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace TopologicalSpace.Opens
open scoped AlgebraicGeometry
variable {X : Scheme}
theorem LineBundle.glue_dense_subopens [IsIntegral X] (L : LineBundle X)
    (D : X.Opens) {ι : Type*} [Nonempty ι] (U W : ι → X.Opens)
    (hcover : (⊤ : X.Opens) ≤ iSup U)
    (hWU : ∀ i, W i ≤ U i) (hWD : ∀ i, W i ≤ D)
    (hW : ∀ i, (W i : Set X).Nonempty)
    (sf : ∀ i, Γ(L.sheaf, U i)) (target : Γ(L.sheaf, D))
    (heq : ∀ i, L.sheaf.presheaf.map (homOfLE (hWU i)).op (sf i) =
      L.sheaf.presheaf.map (homOfLE (hWD i)).op target) :
    ∃! g : Γ(L.sheaf, ⊤),
      (∀ i, L.sheaf.presheaf.map (homOfLE le_top).op g = sf i) ∧
        L.sheaf.presheaf.map (homOfLE le_top).op g = target := by
  let F : TopCat.Sheaf AddCommGrpCat X := ⟨L.sheaf.presheaf, L.sheaf.isSheaf⟩
  have hc : TopCat.Presheaf.IsCompatible L.sheaf.presheaf U sf := by
    intro i j
    have : Nonempty (W i ⊓ W j : X.Opens) := by
      obtain ⟨x, hi, hj⟩ := nonempty_preirreducible_inter (W i).isOpen (W j).isOpen
        (hW i) (hW j)
      exact ⟨⟨x, hi, hj⟩⟩
    apply L.restriction_injective (homOfLE
      (show W i ⊓ W j ≤ U i ⊓ U j from fun _ hx => ⟨hWU i hx.1, hWU j hx.2⟩))
    have hi := congrArg (L.sheaf.presheaf.map (infLELeft (W i) (W j)).op) (heq i)
    have hj := congrArg (L.sheaf.presheaf.map (infLERight (W i) (W j)).op) (heq j)
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp] at hi hj ⊢
    exact hi.trans hj.symm
  obtain ⟨g, hg, hguniq⟩ := F.existsUnique_gluing' U ⊤
    (fun _ => homOfLE le_top) hcover sf hc
  have hD : L.sheaf.presheaf.map (homOfLE (show D ≤ ⊤ from le_top)).op g = target := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have : Nonempty (W i) := by obtain ⟨x, hx⟩ := hW i; exact ⟨⟨x, hx⟩⟩
    apply L.restriction_injective (homOfLE (hWD i))
    have hi : L.sheaf.presheaf.map (homOfLE (show U i ≤ ⊤ from le_top)).op g = sf i := hg i
    have hgi := congrArg (L.sheaf.presheaf.map (homOfLE (hWU i)).op) hi
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp] at hgi ⊢
    exact hgi.trans (heq i)
  exact ⟨g, ⟨hg, hD⟩, fun g' h' => hguniq g' h'.1⟩
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 24: OAI.AlgebraicGeometry.Seshadri.Sheaves.PowerExtension
section
noncomputable section
noncomputable section
open CategoryTheory
open CategoryTheory.Category CategoryTheory.Functor
universe v u v₁ v₂ u₁ u₂
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace TopologicalSpace.Opens
open scoped AlgebraicGeometry
open MaximalSeshadri.Frames
variable {X : Scheme}
theorem LineBundle.finite_cover_power_extension [IsIntegral X] (L : LineBundle X)
    {ι : Type*} [Fintype ι] [Nonempty ι] (U : ι → X.Opens)
    (hcover : (⊤ : X.Opens) ≤ iSup U)
    (haff : ∀ i, IsAffine (U i).toScheme)
    (hU : ∀ i, (U i : Set X).Nonempty)
    (e : ∀ i, L.sheaf.restrict (U i).ι ≅ structureSheaf (U i).toScheme)
    (s : GlobalSections X L.sheaf) (hD : (sectionOpen X s : Set X).Nonempty)
    (f : Γ(X, sectionOpen X s)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ t : GlobalSections X (modulePow X L.sheaf n),
      t.app (sectionOpen X s) (1 : Γ(X, sectionOpen X s)) =
        f • (powerSection s n).app (sectionOpen X s) (1 : Γ(X, sectionOpen X s)) := by
  classical
  let D := sectionOpen X s
  let V (i : ι) := (U i).toScheme.basicOpen (coefficient (e i) (restrictSection (U i).ι s))
  let W (i : ι) := (U i).ι ''ᵁ V i
  have hV (i : ι) : V i = (U i).ι ⁻¹ᵁ D :=
    (preimage_isoOpen s (U i).ι (e i)).symm
  have hW_eq (i : ι) : W i = U i ⊓ D := by
    simp only [W, hV, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  have hWU (i : ι) : W i ≤ U i := (U i).ι_image_le (V i)
  have hWD (i : ι) : W i ≤ D := (hW_eq i).le.trans inf_le_right
  have hW (i : ι) : (W i : Set X).Nonempty := by
    rw [hW_eq]
    exact nonempty_preirreducible_inter (U i).isOpen D.isOpen (hU i) hD
  let fi (i : ι) : Γ((V i).toScheme, ⊤) :=
    (V i).topIso.inv (((U i).ι.appIso (V i)).hom (X.presheaf.map (homOfLE (hWD i)).op f))
  have hf (i : ι) : ∃ N : ℕ, ∀ n ≥ N,
      ∃ t : structureSheaf (U i).toScheme ⟶ (modulePow X L.sheaf n).restrict (U i).ι,
        restrictSection (V i).ι t = scalarEnd (fi i) ≫
          restrictSection (V i).ι (restrictSection (U i).ι (powerSection s n)) := by
    let := haff i
    exact local_affine_power_extension (U i) (e i) s (fi i)
  choose N hN using hf
  refine ⟨Finset.univ.sup N, fun n hn => ?_⟩
  have hn' (i : ι) : N i ≤ n := (Finset.le_sup (f := N) (Finset.mem_univ i)).trans hn
  choose t ht using fun i => hN i n (hn' i)
  let M := modulePow X L.sheaf n
  let target : Γ((L.pow n).sheaf, D) := f • (powerSection s n).app D (1 : Γ(X, D))
  have heq (i : ι) : M.presheaf.map (homOfLE (hWU i)).op (openSectionEquiv M (U i) (t i)) =
      M.presheaf.map (homOfLE (hWD i)).op target := by
    have hi := image_section_extension M (U i) (restrictSection (U i).ι (powerSection s n))
      (t i) (V i) (fi i) (ht i)
    have hfi : ((U i).ι.appIso (V i)).inv ((V i).topIso.hom (fi i)) =
        X.presheaf.map (homOfLE (hWD i)).op f := by
      dsimp only [fi]
      rw [Iso.inv_hom_id_apply, Iso.hom_inv_id_apply]
    rw [hfi] at hi
    have hp : openSectionEquiv M (U i) (restrictSection (U i).ι (powerSection s n)) =
        (powerSection s n).app (U i) (1 : Γ(X, U i)) := openSectionEquiv_restrict _ _
    have hs : M.presheaf.map (homOfLE (hWU i)).op
        (openSectionEquiv M (U i) (restrictSection (U i).ι (powerSection s n))) =
        (powerSection s n).app (W i) (1 : Γ(X, W i)) :=
      (congrArg (M.presheaf.map (homOfLE (hWU i)).op) hp).trans
        (section_value_natural (powerSection s n) (homOfLE (hWU i)))
    have hr : M.presheaf.map (homOfLE (hWD i)).op target =
        X.presheaf.map (homOfLE (hWD i)).op f •
          (powerSection s n).app (W i) (1 : Γ(X, W i)) :=
      (M.map_smul (homOfLE (hWD i)) f _).trans
        (congrArg (X.presheaf.map (homOfLE (hWD i)).op f • ·)
          (section_value_natural (powerSection s n) (homOfLE (hWD i))))
    exact (hi.trans (congrArg (X.presheaf.map (homOfLE (hWD i)).op f • ·) hs)).trans hr.symm
  obtain ⟨g, hg, -⟩ := (L.pow n).glue_dense_subopens D U W hcover hWU hWD hW
    (fun i => openSectionEquiv M (U i) (t i)) target heq
  refine ⟨(moduleSectionEquiv M).symm g, ?_⟩
  have H := section_value_natural ((moduleSectionEquiv M).symm g)
    (homOfLE (show D ≤ ⊤ from le_top))
  have Htop : ((moduleSectionEquiv M).symm g).app ⊤ (1 : Γ(X, ⊤)) = g :=
    (moduleSectionEquiv M).apply_symm_apply g
  rw [Htop] at H
  exact H.symm.trans hg.2
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.InvertibleLocal
noncomputable section
open CategoryTheory AlgebraicGeometry
open MaximalSeshadri.Geometry
variable {X Y : Scheme}
public def frameOfLE (M : Y.Modules) {U V : Y.Opens} (h : V ≤ U)
    (e : M.restrict U.ι ≅ structureSheaf U.toScheme) :
    M.restrict V.ι ≅ structureSheaf V.toScheme := by
  let e' := (Scheme.Modules.restrictFunctorComp (Y.homOfLE h) U.ι).app M ≪≫
    (Scheme.Modules.restrictFunctor (Y.homOfLE h)).mapIso e ≪≫
    Scheme.Modules.restrictUnitIso (Y.homOfLE h)
  simp only [Y.homOfLE_ι h] at e'
  exact e'
lemma affine_frame (J : LineBundle Y) (y : Y) :
    ∃ U : Y.affineOpens, y ∈ U.1 ∧
      Nonempty (J.sheaf.restrict U.1.ι ≅ structureSheaf U.1.toScheme) := by
  obtain ⟨V, hyV, ⟨e⟩⟩ := J.locallyRankOne y
  obtain ⟨U, hU, hyU, hUV⟩ := exists_isAffineOpen_mem_and_subset hyV
  exact ⟨⟨U, hU⟩, hyU, ⟨frameOfLE J.sheaf hUV e⟩⟩
end
end MaximalSeshadri.InvertibleLocal
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace TopologicalSpace.Opens
open scoped AlgebraicGeometry
open MaximalSeshadri.Frames
variable {X : Scheme}
theorem LineBundle.power_extension [IsIntegral X] [CompactSpace X] (L : LineBundle X)
    (s : GlobalSections X L.sheaf) (hD : (sectionOpen X s : Set X).Nonempty)
    (f : Γ(X, sectionOpen X s)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ t : GlobalSections X (modulePow X L.sheaf n),
      t.app (sectionOpen X s) (1 : Γ(X, sectionOpen X s)) =
        f • (powerSection s n).app (sectionOpen X s) (1 : Γ(X, sectionOpen X s)) := by
  classical
  choose U hUx he using InvertibleLocal.affine_frame L
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (U x).1 : X → Set X) (fun x => (U x).1.isOpen)
    (by intro x _; exact Set.mem_iUnion.mpr ⟨x, hUx x⟩)
  have hic (x : X) : ∃ i ∈ I, x ∈ (U i).1 := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hI (show x ∈ Set.univ from trivial))
    obtain ⟨hi, hx⟩ := Set.mem_iUnion.mp hi
    exact ⟨i, hi, hx⟩
  have : Nonempty I := by
    obtain ⟨x, -⟩ := hD
    obtain ⟨i, hi, -⟩ := hic x
    exact ⟨⟨i, hi⟩⟩
  exact L.finite_cover_power_extension (fun i : I => (U i.val).1)
    (by
      intro x _
      obtain ⟨i, hi, hx⟩ := hic x
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hx⟩)
    (fun i => (U i.val).2) (fun i => ⟨i.val, hUx i.val⟩)
    (fun i => Classical.choice (he i.val)) s hD f
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.TensorLocalization
noncomputable section
open CategoryTheory MonoidalCategory
universe v' u'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
lemma map_tensor_right_unit {P Q L : C} (f : P ⟶ Q) (e : L ≅ 𝟙_ C)
    [IsIso (F.map f)] : IsIso (F.map (f ⊗ₘ 𝟙 L)) := by
  let ε (A : C) : A ⊗ L ≅ A := tensorIso (Iso.refl A) e ≪≫ ρ_ A
  have h : (f ⊗ₘ 𝟙 L) ≫ (ε Q).hom = (ε P).hom ≫ f := by
    simp only [ε, Iso.trans_hom, tensorIso_hom, Iso.refl_hom]
    rw [← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
    have ht : f ⊗ₘ e.hom = (𝟙 P ⊗ₘ e.hom) ≫ (f ⊗ₘ 𝟙 (𝟙_ C)) := by
      rw [tensorHom_comp_tensorHom]
      simp only [Category.id_comp, Category.comp_id]
    rw [ht, Category.assoc, tensorHom_id, rightUnitor_naturality, Category.assoc]
  have hh : IsIso (F.map ((f ⊗ₘ 𝟙 L) ≫ (ε Q).hom)) := by
    rw [h, F.map_comp]
    infer_instance
  rw [F.map_comp] at hh
  exact (isIso_comp_right_iff _ _).mp hh
end
end MaximalSeshadri.TensorLocalization
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MonoidalCategory
open scoped AlgebraicGeometry
variable {X : Scheme}
lemma sheafification_tensor_right_isIso
    {P Q : PresheafOfModules X.ringCatSheaf.obj} (f : P ⟶ Q) (L : LineBundle X)
    [IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map f)] :
    IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
      (PresheafOfModules.Monoidal.tensorHom (R := X.presheaf) f (𝟙 L.sheaf.val))) := by
  let sheafificationIso := asIso
    ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map f)
  apply SectionOpens.isIso_of_locally_isIso
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := L.locallyRankOne x
  refine ⟨U, hx, ?_⟩
  let R := modulePresheafRestrict U.ι
  let S := PresheafOfModules.sheafification (R := U.toScheme.ringCatSheaf)
    (𝟙 U.toScheme.ringCatSheaf.obj)
  let : MonoidalCategory (PresheafOfModules U.toScheme.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := U.toScheme.presheaf)
  have hf : IsIso (S.map (R.map f)) := by
    apply (NatIso.isIso_map_iff (moduleSheafificationRestrict U.ι) f).mp
    change IsIso ((Scheme.Modules.restrictFunctor U.ι).map
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map f))
    exact ((Scheme.Modules.restrictFunctor U.ι).mapIso sheafificationIso).isIso_hom
  let ep : R.obj L.sheaf.val ≅ 𝟙_ (PresheafOfModules U.toScheme.ringCatSheaf.obj) :=
    (SheafOfModules.forget _).mapIso e
  have ht : IsIso (S.map ((R.map f) ⊗ₘ 𝟙 (R.obj L.sheaf.val))) :=
    TensorLocalization.map_tensor_right_unit S (R.map f) ep
  apply (NatIso.isIso_map_iff (moduleSheafificationRestrict U.ι) _).mpr
  let g := PresheafOfModules.Monoidal.tensorHom (R := X.presheaf) f (𝟙 L.sheaf.val)
  change IsIso (S.map (R.map g))
  have heq := modulePresheafTensorRestrict_natural U f (𝟙 L.sheaf.val)
  have hcomp : IsIso (S.map (R.map g ≫
      (modulePresheafTensorRestrict U Q L.sheaf.val).hom)) := by
    rw [heq]
    erw [S.map_comp]
    have ht' : IsIso (S.map
        (PresheafOfModules.Monoidal.tensorHom (R := U.toScheme.presheaf)
          (R.map f) (R.map (𝟙 L.sheaf.val)))) := by
      erw [R.map_id]
      exact ht
    exact IsIso.comp_isIso'
      (S.mapIso (modulePresheafTensorRestrict U P L.sheaf.val)).isIso_hom ht'
  erw [S.map_comp] at hcomp
  have : IsIso (S.map (modulePresheafTensorRestrict U Q L.sheaf.val).hom) :=
    (S.mapIso (modulePresheafTensorRestrict U Q L.sheaf.val)).isIso_hom
  exact (isIso_comp_right_iff _ _).mp hcomp
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MonoidalCategory BraidedCategory
open scoped AlgebraicGeometry
variable {X : Scheme}
lemma sheafification_tensor_left_isIso
    {P Q : PresheafOfModules X.ringCatSheaf.obj} (f : P ⟶ Q) (L : LineBundle X)
    [IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map f)] :
    IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
      (PresheafOfModules.Monoidal.tensorHom (R := X.presheaf) (𝟙 L.sheaf.val) f)) := by
  let : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  let : SymmetricCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.symmetricCategory (R := X.presheaf)
  let F := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  have := sheafification_tensor_right_isIso f L
  have h : IsIso (F.map ((𝟙 L.sheaf.val ⊗ₘ f) ≫ (β_ L.sheaf.val Q).hom)) := by
    rw [braiding_naturality, F.map_comp]
    infer_instance
  rw [F.map_comp] at h
  exact (isIso_comp_right_iff _ _).mp h
public def sheafificationTensorRight (P : PresheafOfModules X.ringCatSheaf.obj)
    (L : LineBundle X) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
      (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) P L.sheaf.val) ≅
    moduleTensor X ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P)
      L.sheaf := by
  let F := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P
  have : IsIso (F.map η) :=
    isIso_of_comp_hom_eq_id _
      ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).left_triangle_components P)
  have ht : IsIso (F.map (PresheafOfModules.Monoidal.tensorHom (R := X.presheaf)
      η (𝟙 L.sheaf.val))) := sheafification_tensor_right_isIso η L
  exact @asIso _ _ _ _ (F.map
    (PresheafOfModules.Monoidal.tensorHom (R := X.presheaf)
      η (𝟙 L.sheaf.val))) ht
public def sheafificationTensorLeft (P : PresheafOfModules X.ringCatSheaf.obj)
    (L : LineBundle X) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
      (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) L.sheaf.val P) ≅
    moduleTensor X L.sheaf
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P) := by
  let F := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P
  have : IsIso (F.map η) :=
    isIso_of_comp_hom_eq_id _
      ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).left_triangle_components P)
  have ht : IsIso (F.map (PresheafOfModules.Monoidal.tensorHom (R := X.presheaf)
      (𝟙 L.sheaf.val) η)) := sheafification_tensor_left_isIso η L
  exact @asIso _ _ _ _ (F.map
    (PresheafOfModules.Monoidal.tensorHom (R := X.presheaf)
      (𝟙 L.sheaf.val) η)) ht
public def lineTensorAssoc (L M N : LineBundle X) :
    moduleTensor X (moduleTensor X L.sheaf M.sheaf) N.sheaf ≅
      moduleTensor X L.sheaf (moduleTensor X M.sheaf N.sheaf) := by
  let : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  exact (sheafificationTensorRight (L.sheaf.val ⊗ M.sheaf.val) N).symm ≪≫
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
      (α_ L.sheaf.val M.sheaf.val N.sheaf.val) ≪≫
    sheafificationTensorLeft (M.sheaf.val ⊗ N.sheaf.val) L
public def moduleTensorRightUnit (M : X.Modules) :
    moduleTensor X M (structureSheaf X) ≅ M := by
  let : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  exact (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso (ρ_ M.val) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf)
      (𝟙 X.ringCatSheaf.obj)).counit).app M
public def linePowerAdd (L : LineBundle X) : ∀ m n : ℕ,
    modulePow X L.sheaf (m + n) ≅
      moduleTensor X (modulePow X L.sheaf m) (modulePow X L.sheaf n)
  | 0, n => by
      simpa only [Nat.zero_add, modulePow, structureSheaf] using (moduleTensorUnit (modulePow X L.sheaf n)).symm
  | m + 1, n => by
      rw [Nat.succ_add]
      exact moduleTensorIso (Iso.refl _) (linePowerAdd L m n) ≪≫
        (lineTensorAssoc L (L.pow m) (L.pow n)).symm
public def linePowerMul (L : LineBundle X) (m : ℕ) : ∀ n : ℕ,
    modulePow X (modulePow X L.sheaf m) n ≅ modulePow X L.sheaf (m * n)
  | 0 => Iso.refl _
  | n + 1 => by
      rw [Nat.mul_succ, Nat.add_comm (m * n) m]
      exact moduleTensorIso (Iso.refl _) (linePowerMul L m n) ≪≫
        (linePowerAdd L m (m * n)).symm
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace TopologicalSpace.Opens
open scoped AlgebraicGeometry
variable {X : Scheme}
theorem LineBundle.common_degree (L : LineBundle X) {ι : Type} [Fintype ι]
    (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (s : ∀ i, GlobalSections X (modulePow X L.sheaf (d i))) :
    ∃ n : ℕ, 0 < n ∧ ∃ t : ι → GlobalSections X (modulePow X L.sheaf n),
      ∀ i, sectionOpen X (t i) = sectionOpen X (s i) := by
  classical
  let n := ∏ i, d i
  have hn : 0 < n := Finset.prod_pos (fun i _ => hd i)
  have hdiv (i : ι) : d i ∣ n := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  have heq (i : ι) : d i * (n / d i) = n := Nat.mul_div_cancel' (hdiv i)
  let e (i : ι) : modulePow X (modulePow X L.sheaf (d i)) (n / d i) ≅
      modulePow X L.sheaf n :=
    linePowerMul L (d i) (n / d i) ≪≫ eqToIso (congrArg (modulePow X L.sheaf) (heq i))
  refine ⟨n, hn, fun i => powerSection (s i) (n / d i) ≫ (e i).hom, ?_⟩
  intro i
  change SectionOpens.isoOpen (powerSection (s i) (n / d i) ≫ (e i).hom) = _
  rw [SectionOpens.isoOpen_postcomp]
  exact (L.pow (d i)).sectionOpen_power (s i)
    (Nat.div_pos (Nat.le_of_dvd hn (hdiv i)) (hd i))
theorem LineBundle.ample_common_degree_cover [CompactSpace X] (L : LineBundle X)
    (hL : LineBundle.IsAmple X L) :
    ∃ n : ℕ, 0 < n ∧ ∃ l : ℕ,
      ∃ s : Fin l → GlobalSections X (modulePow X L.sheaf n),
        (⨆ i, sectionOpen X (s i)) = ⊤ ∧
        (∀ i, IsAffineOpen (sectionOpen X (s i))) ∧
        (∀ i, (sectionOpen X (s i) : Set X).Nonempty) := by
  classical
  have hex (x : X) := hL x ⊤ (by trivial)
  choose d hd s hs hst ha using hex
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (sectionOpen X (s x) : Set X)) (fun x => (sectionOpen X (s x)).isOpen)
    (by intro x _; exact Set.mem_iUnion.mpr ⟨x, hs x⟩)
  obtain ⟨n, hn, t, ht⟩ := L.common_degree (fun i : I => d i.val)
    (fun i => hd i.val) (fun i => s i.val)
  let e := (Fintype.equivFin I).symm
  refine ⟨n, hn, Fintype.card I, fun i => t (e i), ?_, ?_, ?_⟩
  · apply top_unique
    intro x _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hI (show x ∈ Set.univ from trivial))
    obtain ⟨hi, hx⟩ := Set.mem_iUnion.mp hi
    apply Opens.mem_iSup.mpr
    refine ⟨e.symm ⟨i, hi⟩, ?_⟩
    change x ∈ sectionOpen X (t (e (e.symm ⟨i, hi⟩)))
    rw [Equiv.apply_symm_apply, ht]
    exact hx
  · intro i
    rw [ht]
    exact ha (e i).val
  · intro i
    rw [ht]
    exact ⟨(e i).val, hs (e i).val⟩
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 25: OAI.AlgebraicGeometry.Seshadri.Blowup.LocalEquations
section
namespace MaximalSeshadri.UnitEndomorphism
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
universe u
variable {X : Scheme.{u}}
public def unit (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
variable (g : unit X ⟶ unit X)
public def equation (U : X.Opens) : Γ(X, U) := g.val.app (op U) (1 : Γ(X, U))
lemma app_eq_mul (U : X.Opens) (a : Γ(X, U)) :
    g.val.app (op U) a = equation g U * a := by
  let sectionMap : Γ(X, U) →ₗ[Γ(X, U)] Γ(X, U) := (g.val.app (op U)).hom
  change sectionMap a = sectionMap 1 * a
  simpa only [smul_eq_mul, mul_one, mul_comm a, one_mul] using sectionMap.map_smul a 1
lemma image_principal (U : X.Opens) :
    (show Ideal Γ(X, U) from (g.val.app (op U)).hom.range) = Ideal.span {equation g U} := by
  ext a
  change (∃ b : Γ(X, U), g.val.app (op U) b = a) ↔ _
  constructor
  · rintro ⟨b, hb⟩
    exact Ideal.mem_span_singleton.mpr ⟨b, hb.symm.trans (app_eq_mul g U b)⟩
  · intro ha
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha
    exact ⟨b, (app_eq_mul g U b).trans hb.symm⟩
lemma equation_regular [Mono g] (U : X.Opens) : IsRegular (equation g U) := by
  let : Mono g.val := inferInstanceAs (Mono ((Scheme.Modules.toPresheafOfModules X).map g))
  have hinj := PresheafOfModules.injective_of_mono g.val (op U)
  apply (Commute.isRegular_iff (fun a => Commute.all _ a)).mpr
  intro a b hab
  apply hinj
  exact (app_eq_mul g U a).trans (hab.trans (app_eq_mul g U b).symm)
end
end MaximalSeshadri.UnitEndomorphism
namespace MaximalSeshadri.InvertibleLocal
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open MaximalSeshadri.Geometry
universe u
variable {X Y Z : Scheme} (I : X.IdealSheafData) (f : Y ⟶ X)
variable (J : LineBundle Y) (ι : J.sheaf ⟶ structureSheaf Y)
lemma image_eq_comap [IsAffine X] (h : PresentsPullbackIdeal I f J ι) (U : Y.affineOpens) :
    sectionImageIdeal J ι U.1 = (I.comap f).ideal U := by
  let V : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  have e : U.1 ≤ f ⁻¹ᵁ V.1 := by simp [V]
  exact (h.2 U V e).trans (IdealPullback.comap_ideal I f U V e).symm
variable {I f}
public def restrictedInclusion (j : Z ⟶ Y) [IsOpenImmersion j] :
    J.sheaf.restrict j ⟶ structureSheaf Z :=
  (Scheme.Modules.restrictFunctor j).map ι ≫ (Scheme.Modules.restrictUnitIso j).hom
public instance restrictedInclusion_mono (j : Z ⟶ Y) [IsOpenImmersion j] [Mono ι] :
    Mono (restrictedInclusion J ι j) := by
  have : Mono (C := Z.Modules) ((Scheme.Modules.restrictFunctor j).map ι) := by
    apply (Scheme.Modules.toPresheafOfModules Z).mono_of_mono_map
    apply PresheafOfModules.mono_of_injective
    intro U
    let : Mono ι.val :=
      inferInstanceAs (Mono ((Scheme.Modules.toPresheafOfModules Y).map ι))
    exact PresheafOfModules.injective_of_mono ι.val (op (j ''ᵁ U.unop))
  let unitIso : (Scheme.Modules.restrictFunctor j).obj (structureSheaf Y) ≅
      structureSheaf Z := Scheme.Modules.restrictUnitIso j
  exact mono_comp (C := Z.Modules) ((Scheme.Modules.restrictFunctor j).map ι) unitIso.hom
lemma restricted_image [IsAffine X] (h : PresentsPullbackIdeal I f J ι)
    (j : Z ⟶ Y) [IsOpenImmersion j] (U : Z.affineOpens) :
    ((restrictedInclusion J ι j).val.app (op U.1)).hom.range =
      ((I.comap f).comap j).ideal U := by
  rw [(I.comap f).ideal_comap_of_isOpenImmersion j U]
  apply Ideal.ext
  intro (r : Γ(Z, U.1))
  change (∃ s, (restrictedInclusion J ι j).val.app (op U.1) s = r) ↔
    (j.appIso U.1).inv r ∈ (I.comap f).ideal
      ⟨j ''ᵁ U.1, U.2.image_of_isOpenImmersion j⟩
  refine Iff.trans ?_ (SetLike.ext_iff.mp (image_eq_comap I f J ι h
    ⟨j ''ᵁ U.1, U.2.image_of_isOpenImmersion j⟩) _)
  change (∃ s, _) ↔ ∃ s, ι.val.app (op (j ''ᵁ U.1)) s = (j.appIso U.1).inv r
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    change (j.appIso U.1).hom (ι.val.app (op (j ''ᵁ U.1)) s) = r at hs
    rw [← hs]
    exact (congrArg (fun k : Γ(Y, j ''ᵁ U.1) ⟶ Γ(Y, j ''ᵁ U.1) => k (ι.val.app (op (j ''ᵁ U.1)) s))
      (j.appIso U.1).hom_inv_id).symm
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    change (j.appIso U.1).hom (ι.val.app (op (j ''ᵁ U.1)) s) = r
    rw [hs]
    exact congrArg (fun k : Γ(Z, U.1) ⟶ Γ(Z, U.1) => k r) (j.appIso U.1).inv_hom_id
lemma local_equation [IsAffine X] (h : PresentsPullbackIdeal I f J ι)
    (j : Z ⟶ Y) [IsOpenImmersion j] [IsAffine Z]
    (e : CategoryTheory.Iso (C := Z.Modules) (J.sheaf.restrict j) (structureSheaf Z)) :
    ∃ r : Γ(Z, ⊤), IsRegular r ∧
      ((I.comap f).comap j).ideal ⟨⊤, isAffineOpen_top Z⟩ = Ideal.span {r} := by
  let : Mono ι := h.1
  let g : UnitEndomorphism.unit Z ⟶ UnitEndomorphism.unit Z :=
    e.inv ≫ restrictedInclusion J ι j
  have : Mono g := mono_comp (C := Z.Modules) e.inv (restrictedInclusion J ι j)
  refine ⟨UnitEndomorphism.equation g ⊤, UnitEndomorphism.equation_regular g ⊤, ?_⟩
  rw [← UnitEndomorphism.image_principal g ⊤, ← restricted_image J ι h j ⟨⊤, isAffineOpen_top Z⟩]
  ext r
  change (∃ s, (restrictedInclusion J ι j).val.app (op ⊤) s = r) ↔
    ∃ s, (restrictedInclusion J ι j).val.app (op ⊤) (e.inv.val.app (op ⊤) s) = r
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨e.hom.val.app (op ⊤) s, ?_⟩
    have ht : e.inv.val.app (op ⊤) (e.hom.val.app (op ⊤) s) = s := by
      exact congrArg (fun k : J.sheaf.restrict j ⟶ J.sheaf.restrict j => k.val.app (op ⊤) s)
        e.hom_inv_id
    rw [ht]; exact hs
  · rintro ⟨s, hs⟩
    exact ⟨e.inv.val.app (op ⊤) s, hs⟩
end
noncomputable section
open CategoryTheory AlgebraicGeometry
open MaximalSeshadri.Geometry
variable {X Y : Scheme}
lemma affine_local_equation [IsAffine X] (I : X.IdealSheafData) (f : Y ⟶ X)
    (hf : InvertiblePullbackIdeal I f) (y : Y) :
    ∃ U : Y.affineOpens, y ∈ U.1 ∧ ∃ r : Γ(U.1.toScheme, ⊤), IsRegular r ∧
      ((I.comap f).comap U.1.ι).ideal ⟨⊤, isAffineOpen_top U.1.toScheme⟩ =
        Ideal.span {r} := by
  obtain ⟨J, ι, h⟩ := hf
  obtain ⟨U, hyU, ⟨e⟩⟩ := affine_frame J y
  refine ⟨U, hyU, ?_⟩
  exact local_equation J ι h U.1.ι e
end
noncomputable section
open CategoryTheory AlgebraicGeometry
open MaximalSeshadri.Geometry
variable {X Y Z : Scheme}
public def restrictLineBundle (J : LineBundle Y) (j : Z ⟶ Y) [IsOpenImmersion j] : LineBundle Z where
  sheaf := J.sheaf.restrict j
  locallyRankOne z := by
    obtain ⟨U, hzU, ⟨e⟩⟩ := J.locallyRankOne (j z)
    let V := j ⁻¹ᵁ U
    refine ⟨V, hzU, ⟨?_⟩⟩
    let e' := (Scheme.Modules.restrictFunctorComp (j ∣_ U) U.ι).app J.sheaf ≪≫
      (Scheme.Modules.restrictFunctor (j ∣_ U)).mapIso e ≪≫
      Scheme.Modules.restrictUnitIso (j ∣_ U)
    have e'' : J.sheaf.restrict (V.ι ≫ j) ≅ structureSheaf V.toScheme := by
      simp only [morphismRestrict_ι] at e'
      exact e'
    exact ((Scheme.Modules.restrictFunctorComp V.ι j).app J.sheaf).symm ≪≫ e''
lemma presents_restrict [IsAffine X] (I : X.IdealSheafData) (f : Y ⟶ X)
    (J : LineBundle Y) (ι : J.sheaf ⟶ structureSheaf Y)
    (hf : PresentsPullbackIdeal I f J ι) (j : Z ⟶ Y) [IsOpenImmersion j] :
    PresentsPullbackIdeal I (j ≫ f) (restrictLineBundle J j) (restrictedInclusion J ι j) := by
  let : Mono ι := hf.1
  refine ⟨restrictedInclusion_mono J ι j, ?_⟩
  intro U V e
  change ((restrictedInclusion J ι j).val.app (Opposite.op U.1)).hom.range = _
  rw [restricted_image J ι hf j U, ← Scheme.IdealSheafData.comap_comp]
  exact IdealPullback.comap_ideal I (j ≫ f) U V e
lemma invertible_restrict [IsAffine X] (I : X.IdealSheafData) (f : Y ⟶ X)
    (hf : InvertiblePullbackIdeal I f) (j : Z ⟶ Y) [IsOpenImmersion j] :
    InvertiblePullbackIdeal I (j ≫ f) := by
  obtain ⟨J, ι, h⟩ := hf
  exact ⟨restrictLineBundle J j, restrictedInclusion J ι j, presents_restrict I f J ι h j⟩
end
end MaximalSeshadri.InvertibleLocal
namespace MaximalSeshadri.IdealPullback
noncomputable section
open CategoryTheory AlgebraicGeometry
variable {R : Type} [CommRing R] (I : Ideal R)
lemma specIdeal_coordinate {Y : Scheme} [IsAffine Y]
    (f : Y ⟶ Spec (CommRingCat.of R)) :
    ((specIdeal I).comap f).ideal ⟨⊤, isAffineOpen_top Y⟩ =
      I.map (SpecMaps.coordinate f).hom := by
  rw [comap_top, specIdeal_top, Ideal.map_map]
  rfl
end
end MaximalSeshadri.IdealPullback
namespace MaximalSeshadri.ReesGrading
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open MaximalSeshadri.Geometry
open SpecMaps
variable {R : Type} [CommRing R] (I : Ideal R)
lemma invertible_unique {Y : Scheme} (g h : Y ⟶ affineBlowup I)
    (f : Y ⟶ Spec (CommRingCat.of R))
    (hg : g ≫ projection I = f) (hh : h ≫ projection I = f)
    (hf : InvertiblePullbackIdeal (IdealPullback.specIdeal I) f) : g = h := by
  apply Scheme.hom_ext_of_forall g h
  intro y
  obtain ⟨U, hyU, r, hr, hIr⟩ :=
    InvertibleLocal.affine_local_equation (IdealPullback.specIdeal I) f hf y
  refine ⟨U.1, hyU, ?_⟩
  apply principal_unique I (U.1.ι ≫ g) (U.1.ι ≫ h) (U.1.ι ≫ f)
    (by rw [Category.assoc, hg]) (by rw [Category.assoc, hh]) r _ hr
  rwa [← Scheme.IdealSheafData.comap_comp, IdealPullback.specIdeal_coordinate] at hIr
lemma local_lift {Y : Scheme} (f : Y ⟶ Spec (CommRingCat.of R))
    (hf : InvertiblePullbackIdeal (IdealPullback.specIdeal I) f) (y : Y) :
    ∃ U : Y.Opens, y ∈ U ∧ ∃ h : U.toScheme ⟶ affineBlowup I,
      h ≫ projection I = U.ι ≫ f := by
  obtain ⟨U, hyU, r, hr, hIr⟩ :=
    InvertibleLocal.affine_local_equation (IdealPullback.specIdeal I) f hf y
  rw [← Scheme.IdealSheafData.comap_comp, IdealPullback.specIdeal_coordinate] at hIr
  refine ⟨U.1, hyU, principalScheme I U.1.toScheme (coordinate (U.1.ι ≫ f)).hom r hIr hr, ?_⟩
  rw [principalScheme_projection]
  exact factor (U.1.ι ≫ f)
theorem affineBlowup_universal {Y : Scheme} (f : Y ⟶ Spec (CommRingCat.of R))
    (hf : InvertiblePullbackIdeal (IdealPullback.specIdeal I) f) :
    ∃! h : Y ⟶ affineBlowup I, h ≫ projection I = f := by
  classical
  choose U hyU g hg using local_lift I f hf
  let C : Y.OpenCover := {
    I₀ := Y
    X y := (U y).toScheme
    f y := (U y).ι
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨fun y => ⟨y, ?_⟩, inferInstance⟩
      simpa using hyU y }
  have hcompat (x y : C.I₀) : pullback.fst (C.f x) (C.f y) ≫ g x =
      pullback.snd (C.f x) (C.f y) ≫ g y := by
    let j := pullback.fst (C.f x) (C.f y) ≫ C.f x
    apply invertible_unique I _ _ (j ≫ f)
    · rw [Category.assoc, hg x]
      rfl
    · rw [Category.assoc, hg y]
      exact (pullback.condition_assoc f).symm
    · exact InvertibleLocal.invertible_restrict (IdealPullback.specIdeal I) f hf j
  refine ⟨C.glueMorphisms g hcompat, ?_, ?_⟩
  · apply C.hom_ext
    intro y
    rw [← Category.assoc, C.ι_glueMorphisms]
    exact hg y
  · intro h hh
    exact invertible_unique I h _ f hh (by
      apply C.hom_ext
      intro y
      rw [← Category.assoc, C.ι_glueMorphisms]
      exact hg y) hf
end
end MaximalSeshadri.ReesGrading
end
end
section -- MOD 26: OAI.AlgebraicGeometry.Seshadri.Blowup.LocalUniversal
section
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry
theorem rees_isBlowup {R : Type} [CommRing R] (I : Ideal R) :
    IsBlowup (IdealPullback.specIdeal I) (ReesGrading.projection I) :=
  ⟨ReesGrading.exceptional_invertible I, fun _ f hf =>
    ReesGrading.affineBlowup_universal I f hf⟩
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.InvertibleLocal
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open MaximalSeshadri.Geometry
variable {X Y Z : Scheme} {I : X.IdealSheafData} {f : Y ⟶ X}
lemma restricted_image_on_chart (J : LineBundle Y) (ι : J.sheaf ⟶ structureSheaf Y)
    (h : PresentsPullbackIdeal I f J ι)
    (j : Z ⟶ Y) [IsOpenImmersion j] (U : Z.affineOpens) (V : X.affineOpens)
    (hUV : j ''ᵁ U.1 ≤ f ⁻¹ᵁ V.1) :
    ((restrictedInclusion J ι j).val.app (op U.1)).hom.range =
      ((I.comap f).comap j).ideal U := by
  rw [(I.comap f).ideal_comap_of_isOpenImmersion j U]
  have he := (h.2 ⟨j ''ᵁ U.1, U.2.image_of_isOpenImmersion j⟩ V hUV).trans
    (IdealPullback.comap_ideal I f _ V hUV).symm
  apply Ideal.ext
  intro (r : Γ(Z, U.1))
  change (∃ s, (restrictedInclusion J ι j).val.app (op U.1) s = r) ↔
    (j.appIso U.1).inv r ∈ (I.comap f).ideal
      ⟨j ''ᵁ U.1, U.2.image_of_isOpenImmersion j⟩
  refine Iff.trans ?_ (SetLike.ext_iff.mp he _)
  change (∃ s, _) ↔ ∃ s, ι.val.app (op (j ''ᵁ U.1)) s = (j.appIso U.1).inv r
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    change (j.appIso U.1).hom (ι.val.app (op (j ''ᵁ U.1)) s) = r at hs
    rw [← hs]
    exact (congrArg (fun k : Γ(Y, j ''ᵁ U.1) ⟶ Γ(Y, j ''ᵁ U.1) =>
      k (ι.val.app (op (j ''ᵁ U.1)) s)) (j.appIso U.1).hom_inv_id).symm
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    change (j.appIso U.1).hom (ι.val.app (op (j ''ᵁ U.1)) s) = r
    rw [hs]
    exact congrArg (fun k : Γ(Z, U.1) ⟶ Γ(Z, U.1) => k r) (j.appIso U.1).inv_hom_id
lemma local_equation_on_chart (J : LineBundle Y) (ι : J.sheaf ⟶ structureSheaf Y)
    (h : PresentsPullbackIdeal I f J ι)
    (U : Y.affineOpens) (V : X.affineOpens) (hUV : U.1 ≤ f ⁻¹ᵁ V.1)
    (e : CategoryTheory.Iso (C := U.1.toScheme.Modules)
      (J.sheaf.restrict U.1.ι) (structureSheaf U.1.toScheme)) :
    ∃ r : Γ(U.1.toScheme, ⊤), IsRegular r ∧
      ((I.comap f).comap U.1.ι).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {r} := by
  let : Mono ι := h.1
  let g : UnitEndomorphism.unit U.1.toScheme ⟶ UnitEndomorphism.unit U.1.toScheme :=
    e.inv ≫ restrictedInclusion J ι U.1.ι
  have : Mono g := mono_comp (C := U.1.toScheme.Modules) e.inv
    (restrictedInclusion J ι U.1.ι)
  refine ⟨UnitEndomorphism.equation g ⊤, UnitEndomorphism.equation_regular g ⊤, ?_⟩
  rw [← UnitEndomorphism.image_principal g ⊤,
    ← restricted_image_on_chart J ι h U.1.ι ⟨⊤, isAffineOpen_top _⟩ V
      (by simpa only [Scheme.Opens.ι_image_top] using hUV)]
  ext r
  change (∃ s, (restrictedInclusion J ι U.1.ι).val.app (op ⊤) s = r) ↔
    ∃ s, (restrictedInclusion J ι U.1.ι).val.app (op ⊤) (e.inv.val.app (op ⊤) s) = r
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨e.hom.val.app (op ⊤) s, ?_⟩
    have ht : e.inv.val.app (op ⊤) (e.hom.val.app (op ⊤) s) = s := by
      exact congrArg (fun k : J.sheaf.restrict U.1.ι ⟶ J.sheaf.restrict U.1.ι =>
        k.val.app (op ⊤) s) e.hom_inv_id
    rw [ht]; exact hs
  · rintro ⟨s, hs⟩
    exact ⟨e.inv.val.app (op ⊤) s, hs⟩
lemma local_equations (hf : InvertiblePullbackIdeal I f) (y : Y) :
    ∃ U : Y.affineOpens, y ∈ U.1 ∧ ∃ r : Γ(U.1.toScheme, ⊤), IsRegular r ∧
      ((I.comap f).comap U.1.ι).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {r} := by
  obtain ⟨J, ι, h⟩ := hf
  obtain ⟨W, hyW, ⟨e⟩⟩ := J.locallyRankOne y
  obtain ⟨V, hV, hyV, _⟩ := exists_isAffineOpen_mem_and_subset
    (show f y ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨U, hU, hyU, hUV⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ W ⊓ f ⁻¹ᵁ V from ⟨hyW, hyV⟩)
  refine ⟨⟨U, hU⟩, hyU, ?_⟩
  exact local_equation_on_chart J ι h ⟨U, hU⟩ ⟨V, hV⟩
    (hUV.trans inf_le_right) (frameOfLE J.sheaf (hUV.trans inf_le_left) e)
lemma invertible_iff_local_equations :
    InvertiblePullbackIdeal I f ↔
    ∀ y : Y, ∃ U : Y.affineOpens, y ∈ U.1 ∧
      ∃ r : Γ(U.1.toScheme, ⊤), IsRegular r ∧
      ((I.comap f).comap U.1.ι).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {r} :=
  ⟨local_equations, invertible_of_local_equations⟩
lemma invertible_congr {X' : Scheme} {I' : X'.IdealSheafData} {f' : Y ⟶ X'}
    (he : I.comap f = I'.comap f') :
    InvertiblePullbackIdeal I f ↔ InvertiblePullbackIdeal I' f' := by
  rw [invertible_iff_local_equations, invertible_iff_local_equations, he]
end
noncomputable section
open CategoryTheory AlgebraicGeometry
open MaximalSeshadri.Geometry
variable {X Y Z : Scheme}
lemma presents_restrict_general (I : X.IdealSheafData) (f : Y ⟶ X)
    (J : LineBundle Y) (ι : J.sheaf ⟶ structureSheaf Y)
    (hf : PresentsPullbackIdeal I f J ι) (j : Z ⟶ Y) [IsOpenImmersion j] :
    PresentsPullbackIdeal I (j ≫ f) (restrictLineBundle J j) (restrictedInclusion J ι j) := by
  let : Mono ι := hf.1
  refine ⟨restrictedInclusion_mono J ι j, ?_⟩
  intro U V e
  change ((restrictedInclusion J ι j).val.app (Opposite.op U.1)).hom.range = _
  rw [restricted_image_on_chart J ι hf j U V ?_, ← Scheme.IdealSheafData.comap_comp]
  · exact IdealPullback.comap_ideal I (j ≫ f) U V e
  · rintro _ ⟨z, hz, rfl⟩
    exact e hz
lemma invertible_restrict_general (I : X.IdealSheafData) (f : Y ⟶ X)
    (hf : InvertiblePullbackIdeal I f) (j : Z ⟶ Y) [IsOpenImmersion j] :
    InvertiblePullbackIdeal I (j ≫ f) := by
  obtain ⟨J, ι, h⟩ := hf
  exact ⟨restrictLineBundle J j, restrictedInclusion J ι j,
    presents_restrict_general I f J ι h j⟩
lemma invertible_of_cover (I : X.IdealSheafData) (f : Y ⟶ X) (C : Y.OpenCover)
    (hf : ∀ i, InvertiblePullbackIdeal I (C.f i ≫ f)) :
    InvertiblePullbackIdeal I f := by
  let J : LineBundle Y := {
    sheaf := IdealModule.closedModule (I.comap f)
    locallyRankOne y := by
      let i := C.idx y
      obtain ⟨z, hz⟩ := C.covers y
      obtain ⟨U, hzU, r, hr, hIr⟩ := local_equations (hf i) z
      let j := U.1.ι ≫ C.f i
      have he : ((I.comap f).comap j).ideal ⟨⊤, isAffineOpen_top U.1.toScheme⟩ =
          Ideal.span {r} := by
        simpa only [j, Scheme.IdealSheafData.comap_comp] using hIr
      obtain ⟨e⟩ := IdealModule.frame_restriction (I.comap f) j r he hr.1
      refine ⟨j.opensRange, ?_, ⟨IdealModule.frameOnRange _ j e⟩⟩
      exact ⟨⟨z, hzU⟩, hz⟩ }
  have : Mono (IdealModule.closedInclusion (I.comap f)) :=
    inferInstanceAs (Mono (IdealModule.inclusion (I.comap f).subschemeι))
  refine ⟨J, IdealModule.closedInclusion (I.comap f), this, ?_⟩
  intro U V e
  change ((IdealModule.closedInclusion (I.comap f)).val.app (Opposite.op U.1)).hom.range = _
  rw [IdealModule.closed_image]
  exact IdealPullback.comap_ideal I f U V e
end
end MaximalSeshadri.InvertibleLocal
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {X B Y Z : Scheme} {I : X.IdealSheafData} {π : B ⟶ X}
lemma IsBlowup.hom_ext (hπ : IsBlowup I π) (f : Y ⟶ X)
    (hf : InvertiblePullbackIdeal I f) {g h : Y ⟶ B}
    (hg : g ≫ π = f) (hh : h ≫ π = f) : g = h := by
  obtain ⟨l, _, hl⟩ := hπ.2 Y f hf
  exact (hl g hg).trans (hl h hh).symm
lemma IsBlowup.postIso (hπ : IsBlowup I π) (e : X ≅ Z)
    (J : Z.IdealSheafData) (he : J.comap e.hom = I) :
    IsBlowup J (π ≫ e.hom) := by
  have hcongr (W : Scheme) (f : W ⟶ X) :
      InvertiblePullbackIdeal J (f ≫ e.hom) ↔ InvertiblePullbackIdeal I f :=
    InvertibleLocal.invertible_congr (by rw [Scheme.IdealSheafData.comap_comp, he])
  refine ⟨(hcongr B π).mpr hπ.1, ?_⟩
  intro W f hf
  have hf' : InvertiblePullbackIdeal I (f ≫ e.inv) := by
    apply (hcongr W (f ≫ e.inv)).mp
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hf
  obtain ⟨l, hl, huniq⟩ := hπ.2 W (f ≫ e.inv) hf'
  refine ⟨l, ?_, ?_⟩
  · change l ≫ π ≫ e.hom = f
    rw [← Category.assoc, hl, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · intro m hm
    apply huniq m
    rw [← cancel_mono e.hom, Category.assoc, hm, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
lemma IsBlowup.open_baseChange (hπ : IsBlowup I π) (j : Z ⟶ X)
    [IsOpenImmersion j] :
    IsBlowup (I.comap j) (pullback.fst j π) := by
  have hcongr {W : Scheme} (g : W ⟶ Z) :
      InvertiblePullbackIdeal (I.comap j) g ↔ InvertiblePullbackIdeal I (g ≫ j) :=
    InvertibleLocal.invertible_congr (Scheme.IdealSheafData.comap_comp I g j).symm
  have hpic : InvertiblePullbackIdeal (I.comap j) (pullback.fst j π) := by
    apply (hcongr _).mpr
    rw [pullback.condition]
    exact InvertibleLocal.invertible_restrict_general I π hπ.1 (pullback.snd j π)
  refine ⟨hpic, ?_⟩
  intro W f hf
  obtain ⟨l, hl, huniq⟩ := hπ.2 W (f ≫ j) ((hcongr f).mp hf)
  refine ⟨pullback.lift f l hl.symm, pullback.lift_fst _ _ _, ?_⟩
  intro m hm
  apply pullback.hom_ext
  · simpa only [pullback.lift_fst] using hm
  · rw [pullback.lift_snd]
    apply huniq
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hm]
public def IsBlowup.iso {B' : Scheme} {π' : B' ⟶ X} (hπ : IsBlowup I π)
    (hπ' : IsBlowup I π') : B ≅ B' where
  hom := (hπ'.2 B π hπ.1).choose
  inv := (hπ.2 B' π' hπ'.1).choose
  hom_inv_id := by
    apply hπ.hom_ext π hπ.1
    · rw [Category.assoc, (hπ.2 B' π' hπ'.1).choose_spec.1]
      exact (hπ'.2 B π hπ.1).choose_spec.1
    · simp
  inv_hom_id := by
    apply hπ'.hom_ext π' hπ'.1
    · rw [Category.assoc, (hπ'.2 B π hπ.1).choose_spec.1]
      exact (hπ.2 B' π' hπ'.1).choose_spec.1
    · simp
@[simp]
lemma IsBlowup.iso_hom_comp {B' : Scheme} {π' : B' ⟶ X} (hπ : IsBlowup I π)
    (hπ' : IsBlowup I π') : (hπ.iso hπ').hom ≫ π' = π :=
  (hπ'.2 B π hπ.1).choose_spec.1
end
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {X B B' Z : Scheme} {I : X.IdealSheafData} {π : B ⟶ X}
lemma IsBlowup.baseChangeSquare (hπ : IsBlowup I π) (j : Z ⟶ X)
    [IsOpenImmersion j] (ρ : B' ⟶ Z) (hρ : IsBlowup (I.comap j) ρ)
    (β : B' ⟶ B) (hβ : β ≫ π = ρ ≫ j) : IsPullback ρ β j π := by
  let e := hρ.iso (hπ.open_baseChange j)
  refine IsPullback.of_iso_pullback ⟨hβ.symm⟩ e
    (hρ.iso_hom_comp (hπ.open_baseChange j)) ?_
  apply hπ.hom_ext (ρ ≫ j)
  · exact (InvertibleLocal.invertible_congr
      (Scheme.IdealSheafData.comap_comp I ρ j)).mpr hρ.1
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc,
      hρ.iso_hom_comp (hπ.open_baseChange j)]
  · exact hβ
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.IdealPullback
noncomputable section
open CategoryTheory AlgebraicGeometry
variable {X : Scheme.{0}} [IsAffine X]
lemma specIdeal_comap_toSpec (I : X.IdealSheafData) :
    (specIdeal (I.ideal ⟨⊤, isAffineOpen_top X⟩)).comap X.toSpecΓ = I := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [comap_top, specIdeal_top, Scheme.toSpecΓ_appTop, Ideal.map_map]
  change Ideal.map ((Scheme.ΓSpecIso Γ(X, ⊤)).hom.hom.comp
    (Scheme.ΓSpecIso Γ(X, ⊤)).inv.hom) _ = _
  simp only [← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id, Ideal.map_id]
lemma comap_isoSpec_inv (I : X.IdealSheafData) :
    I.comap X.isoSpec.inv = specIdeal (I.ideal ⟨⊤, isAffineOpen_top X⟩) := by
  conv_lhs => rw [← specIdeal_comap_toSpec I]
  rw [← Scheme.IdealSheafData.comap_comp]
  change (specIdeal _).comap (X.isoSpec.inv ≫ X.isoSpec.hom) = _
  rw [Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
end
end MaximalSeshadri.IdealPullback
namespace MaximalSeshadri.AffineBlowup
noncomputable section
open CategoryTheory AlgebraicGeometry
open MaximalSeshadri.Geometry
variable {X : Scheme.{0}} [IsAffine X] (I : X.IdealSheafData)
public abbrev scheme : Scheme := ReesGrading.affineBlowup (I.ideal ⟨⊤, isAffineOpen_top X⟩)
public def projection : scheme I ⟶ X :=
  ReesGrading.projection (I.ideal ⟨⊤, isAffineOpen_top X⟩) ≫ X.isoSpec.inv
theorem isBlowup : IsBlowup I (projection I) :=
  (rees_isBlowup (I.ideal ⟨⊤, isAffineOpen_top X⟩)).postIso X.isoSpec.symm I
    (IdealPullback.comap_isoSpec_inv I)
end
end MaximalSeshadri.AffineBlowup
end
end
section -- MOD 27: OAI.AlgebraicGeometry.Seshadri.Blowup.Gluing
section
namespace MaximalSeshadri.BlowupGluing
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MaximalSeshadri.Geometry
variable {X : Scheme.{0}} (I : X.IdealSheafData)
public abbrev baseCover (_I : X.IdealSheafData) : X.OpenCover := Scheme.AffineZariskiSite.directedCover X
local instance localAffine (U : X.AffineZariskiSite) : IsAffine U.toOpens.toScheme := U.2
public abbrev localCentre (U : X.AffineZariskiSite) : U.toOpens.toScheme.IdealSheafData := I.comap U.toOpens.ι
public abbrev localScheme (U : X.AffineZariskiSite) : Scheme :=
  AffineBlowup.scheme (localCentre I U)
public abbrev localProjection (U : X.AffineZariskiSite) : localScheme I U ⟶ U.toOpens.toScheme :=
  AffineBlowup.projection (localCentre I U)
lemma local_isBlowup (U : X.AffineZariskiSite) :
    IsBlowup (localCentre I U) (localProjection I U) :=
  AffineBlowup.isBlowup (localCentre I U)
lemma centre_transition {U V : X.AffineZariskiSite} (h : U ⟶ V) :
    (localCentre I V).comap ((baseCover I).trans h) = localCentre I U := by
  rw [localCentre, ← Scheme.IdealSheafData.comap_comp]
  change I.comap ((baseCover I).trans h ≫ (baseCover I).f V) = _
  rw [Scheme.Cover.trans_map]
lemma local_invertible {U V : X.AffineZariskiSite} (h : U ⟶ V) :
    InvertiblePullbackIdeal (localCentre I V)
      (localProjection I U ≫ (baseCover I).trans h) := by
  apply (InvertibleLocal.invertible_congr (I' := localCentre I U)
    (f' := localProjection I U) ?_).mpr (local_isBlowup I U).1
  rw [Scheme.IdealSheafData.comap_comp, centre_transition]
public def transition {U V : X.AffineZariskiSite} (h : U ⟶ V) :
    localScheme I U ⟶ localScheme I V :=
  ((local_isBlowup I V).2 _ _ (local_invertible I h)).choose
@[simp]
lemma transition_projection {U V : X.AffineZariskiSite} (h : U ⟶ V) :
    transition I h ≫ localProjection I V = localProjection I U ≫ (baseCover I).trans h :=
  ((local_isBlowup I V).2 _ _ (local_invertible I h)).choose_spec.1
lemma transition_id (U : X.AffineZariskiSite) : transition I (𝟙 U) = 𝟙 (localScheme I U) := by
  apply (local_isBlowup I U).hom_ext (localProjection I U) (local_isBlowup I U).1
  · rw [transition_projection, Scheme.Cover.trans_id (baseCover I) U, Category.comp_id]
  · simp
lemma transition_comp {U V W : X.AffineZariskiSite} (h : U ⟶ V) (k : V ⟶ W) :
    transition I (h ≫ k) = transition I h ≫ transition I k := by
  apply (local_isBlowup I W).hom_ext _ (local_invertible I (h ≫ k))
  · exact transition_projection I (h ≫ k)
  · rw [Category.assoc, transition_projection, ← Category.assoc, transition_projection,
      Category.assoc, Scheme.Cover.trans_comp (baseCover I) h k]
public def diagram : X.AffineZariskiSite ⥤ Scheme where
  obj := localScheme I
  map := transition I
  map_id := transition_id I
  map_comp := transition_comp I
public def diagramMap : diagram I ⟶ (baseCover I).functorOfLocallyDirected where
  app := localProjection I
  naturality _ _ h := transition_projection I h
lemma diagramMap_equifibered : (diagramMap I).Equifibered := by
  intro U V h
  apply IsPullback.flip
  change IsPullback (localProjection I U) (transition I h)
    ((baseCover I).trans h) (localProjection I V)
  apply (local_isBlowup I V).baseChangeSquare ((baseCover I).trans h)
    (localProjection I U)
  · rw [centre_transition]
    exact local_isBlowup I U
  · exact transition_projection I h
public def gluing : (baseCover I).RelativeGluingData where
  functor := diagram I
  natTrans := diagramMap I
  equifibered := diagramMap_equifibered I
public abbrev scheme : Scheme := (gluing I).glued
public abbrev projection : scheme I ⟶ X := (gluing I).toBase
public abbrev cover : (scheme I).OpenCover := (gluing I).cover
@[simp]
lemma cover_projection (U : X.AffineZariskiSite) :
    (cover I).f U ≫ projection I = localProjection I U ≫ U.toOpens.ι :=
  (gluing I).ι_toBase U
lemma local_pullback (U : X.AffineZariskiSite) :
    IsPullback (localProjection I U) ((cover I).f U) U.toOpens.ι (projection I) :=
  (gluing I).isPullback_natTrans_ι_toBase U
end
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MaximalSeshadri.Geometry
variable {X : Scheme.{0}} (I : X.IdealSheafData)
lemma projection_invertible : InvertiblePullbackIdeal I (projection I) := by
  apply InvertibleLocal.invertible_of_cover I (projection I) (cover I)
  intro U
  apply (congrArg (InvertiblePullbackIdeal I) (cover_projection I U)).mpr
  apply (InvertibleLocal.invertible_congr
    (Scheme.IdealSheafData.comap_comp I (localProjection I U) U.toOpens.ι)).mpr
  exact (local_isBlowup I U).1
lemma test_invertible {Y : Scheme.{0}} (f : Y ⟶ X)
    (hf : InvertiblePullbackIdeal I f) (U : X.AffineZariskiSite) :
    InvertiblePullbackIdeal (localCentre I U) (pullback.snd f U.toOpens.ι) := by
  apply (InvertibleLocal.invertible_congr (I' := I)
    (f' := pullback.fst f U.toOpens.ι ≫ f) ?_).mpr
  · exact InvertibleLocal.invertible_restrict_general I f hf (pullback.fst f U.toOpens.ι)
  · change ((I.comap U.toOpens.ι).comap (pullback.snd f U.toOpens.ι)) = _
    rw [← Scheme.IdealSheafData.comap_comp, pullback.condition]
lemma hom_ext {Y : Scheme.{0}} (f : Y ⟶ X) (hf : InvertiblePullbackIdeal I f)
    (g h : Y ⟶ scheme I) (hg : g ≫ projection I = f) (hh : h ≫ projection I = f) : g = h := by
  let C : Y.OpenCover := (baseCover I).pullback₁ f
  apply C.hom_ext
  intro U
  let s := pullback.snd f U.toOpens.ι
  let t := pullback.fst f U.toOpens.ι
  have eg : s ≫ U.toOpens.ι = (t ≫ g) ≫ projection I := by
    rw [Category.assoc, hg]
    exact (pullback.condition (f := f) (g := U.toOpens.ι)).symm
  have eh : s ≫ U.toOpens.ι = (t ≫ h) ≫ projection I := by
    rw [Category.assoc, hh]
    exact (pullback.condition (f := f) (g := U.toOpens.ι)).symm
  let g' := (local_pullback I U).lift s (t ≫ g) eg
  let h' := (local_pullback I U).lift s (t ≫ h) eh
  have he : g' = h' := (local_isBlowup I U).hom_ext s (test_invertible I f hf U)
    ((local_pullback I U).lift_fst _ _ _) ((local_pullback I U).lift_fst _ _ _)
  have he' := congrArg (fun k => k ≫ (cover I).f U) he
  change t ≫ g = t ≫ h
  exact ((local_pullback I U).lift_snd s (t ≫ g) eg).symm.trans
    (he'.trans ((local_pullback I U).lift_snd s (t ≫ h) eh))
theorem universal {Y : Scheme.{0}} (f : Y ⟶ X) (hf : InvertiblePullbackIdeal I f) :
    ∃! h : Y ⟶ scheme I, h ≫ projection I = f := by
  classical
  let C : Y.OpenCover := (baseCover I).pullback₁ f
  let l (U : X.AffineZariskiSite) : C.X U ⟶ localScheme I U :=
    ((local_isBlowup I U).2 _ _ (test_invertible I f hf U)).choose
  have hl (U : X.AffineZariskiSite) : l U ≫ localProjection I U = pullback.snd f U.toOpens.ι :=
    ((local_isBlowup I U).2 _ _ (test_invertible I f hf U)).choose_spec.1
  let g (U : C.I₀) : C.X U ⟶ scheme I := l U ≫ (cover I).f U
  have hg (U : C.I₀) : g U ≫ projection I = C.f U ≫ f := by
    exact (Category.assoc (l U) ((cover I).f U) (projection I)).trans
      ((congrArg (l U ≫ ·) (cover_projection I U)).trans
        ((Category.assoc (l U) (localProjection I U) U.toOpens.ι).symm.trans
          ((congrArg (· ≫ U.toOpens.ι) (hl U)).trans
            (pullback.condition (f := f) (g := U.toOpens.ι)).symm)))
  have hcompat (U V : C.I₀) : pullback.fst (C.f U) (C.f V) ≫ g U =
      pullback.snd (C.f U) (C.f V) ≫ g V := by
    let j := pullback.fst (C.f U) (C.f V) ≫ C.f U
    apply hom_ext I (j ≫ f)
    · exact InvertibleLocal.invertible_restrict_general I f hf j
    · rw [Category.assoc, hg]
      rfl
    · rw [Category.assoc, hg]
      exact (pullback.condition_assoc f).symm
  refine ⟨C.glueMorphisms g hcompat, ?_, ?_⟩
  · apply C.hom_ext
    intro U
    rw [← Category.assoc, Scheme.Cover.ι_glueMorphisms C]
    exact hg U
  · intro h hh
    apply hom_ext I f hf h _ hh
    apply C.hom_ext
    intro U
    rw [← Category.assoc, Scheme.Cover.ι_glueMorphisms C]
    exact hg U
theorem isBlowup : IsBlowup I (projection I) :=
  ⟨projection_invertible I, fun _ f hf => universal I f hf⟩
end
end MaximalSeshadri.BlowupGluing
namespace MaximalSeshadri.InvertibleLocal
noncomputable section
open CategoryTheory AlgebraicGeometry MaximalSeshadri.Geometry
lemma regular_map_flat {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.Flat) {r : R} (hr : IsRegular r) : IsRegular (f r) := by
  let :=  f.toAlgebra
  let : Module.Flat R S := hf
  apply (Commute.isRegular_iff (fun s => Commute.all _ s)).mpr
  change Function.Injective (fun s : S => f r * s)
  exact Module.Flat.isSMulRegular_of_isRegular hr
variable {X Y Z : Scheme} (I : X.IdealSheafData) (f : Y ⟶ X)
lemma invertible_flat_pullback (hf : InvertiblePullbackIdeal I f)
    (g : Z ⟶ Y) [Flat g] : InvertiblePullbackIdeal I (g ≫ f) := by
  apply invertible_of_local_equations
  intro z
  obtain ⟨U, hzU, r, hr, hI⟩ := local_equations hf (g z)
  obtain ⟨V, hV, hzV, hVU⟩ := exists_isAffineOpen_mem_and_subset
    (show z ∈ g ⁻¹ᵁ U.1 from hzU)
  let : IsAffine U.1.toScheme := U.2
  let : IsAffine V.toScheme := hV
  let g' := g.resLE U.1 V hVU
  let : IsZariskiLocalAtSource (@Flat) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat) (Q := RingHom.Flat)
  let : IsZariskiLocalAtTarget (@Flat) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Flat) (Q := RingHom.Flat)
  let : Flat g' := IsZariskiLocalAtSource.resLE hVU (inferInstanceAs (Flat g))
  have he : V.ι ≫ g = g' ≫ U.1.ι := (g.resLE_comp_ι hVU).symm
  refine ⟨⟨V, hV⟩, hzV, g'.appTop r,
    regular_map_flat g'.appTop.hom g'.flat_appTop hr, ?_⟩
  rw [← Scheme.IdealSheafData.comap_comp, ← Category.assoc, he,
    Category.assoc, Scheme.IdealSheafData.comap_comp,
    IdealPullback.comap_top, Scheme.IdealSheafData.comap_comp, hI,
    Ideal.map_span, Set.image_singleton]
end
end MaximalSeshadri.InvertibleLocal
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {X B Y Z : Scheme} {I : X.IdealSheafData} {π : B ⟶ X}
lemma IsBlowup.flat_baseChange (hπ : IsBlowup I π) (j : Z ⟶ X) [Flat j] :
    IsBlowup (I.comap j) (pullback.fst j π) := by
  have hcongr {W : Scheme} (g : W ⟶ Z) :
      InvertiblePullbackIdeal (I.comap j) g ↔ InvertiblePullbackIdeal I (g ≫ j) :=
    InvertibleLocal.invertible_congr (Scheme.IdealSheafData.comap_comp I g j).symm
  have hpic : InvertiblePullbackIdeal (I.comap j) (pullback.fst j π) := by
    apply (hcongr _).mpr
    rw [pullback.condition]
    exact InvertibleLocal.invertible_flat_pullback I π hπ.1 (pullback.snd j π)
  refine ⟨hpic, ?_⟩
  intro W f hf
  obtain ⟨l, hl, huniq⟩ := hπ.2 W (f ≫ j) ((hcongr f).mp hf)
  refine ⟨pullback.lift f l hl.symm, pullback.lift_fst _ _ _, ?_⟩
  intro m hm
  apply pullback.hom_ext
  · simpa only [pullback.lift_fst] using hm
  · rw [pullback.lift_snd]
    apply huniq
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hm]
lemma IsBlowup.flat_baseChangeSquare {B' : Scheme} (hπ : IsBlowup I π) (j : Z ⟶ X)
    [Flat j] (ρ : B' ⟶ Z) (hρ : IsBlowup (I.comap j) ρ)
    (β : B' ⟶ B) (hβ : β ≫ π = ρ ≫ j) : IsPullback ρ β j π := by
  let e := hρ.iso (hπ.flat_baseChange j)
  refine IsPullback.of_iso_pullback ⟨hβ.symm⟩ e
    (hρ.iso_hom_comp (hπ.flat_baseChange j)) ?_
  apply hπ.hom_ext (ρ ≫ j)
  · exact (InvertibleLocal.invertible_congr
      (Scheme.IdealSheafData.comap_comp I ρ j)).mpr hρ.1
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc,
      hρ.iso_hom_comp (hπ.flat_baseChange j)]
  · exact hβ
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.ReesGrading
noncomputable section
open Polynomial AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)
lemma generators_adjoin_of_span {ι : Type*} (a : ι → I)
    (ha : Ideal.span (Set.range fun i => (a i).val) = I) :
    Algebra.adjoin R (Set.range fun i => generator I (a i)) = ⊤ := by
  apply (Subalgebra.map_injective (f := (reesAlgebra I).val) Subtype.val_injective)
  rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val]
  calc
    _ = Algebra.adjoin R
        (Submodule.map (monomial 1 : R →ₗ[R] R[X]) I : Set R[X]) := by
      conv_rhs => rw [← ha, Submodule.map_span, Algebra.adjoin_span]
      congr 1
      ext p
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨(a i).val, ⟨i, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨generator I (a i), ⟨i, rfl⟩, rfl⟩
    _ = reesAlgebra I := adjoin_monomial_eq_reesAlgebra I
lemma generators_adjoin_zero_of_span {ι : Type*} (a : ι → I)
    (ha : Ideal.span (Set.range fun i => (a i).val) = I) :
    Algebra.adjoin (piece I 0) (Set.range fun i => generator I (a i)) = ⊤ := by
  apply top_unique
  intro p hp
  clear hp
  have hh : p ∈ Algebra.adjoin R (Set.range fun i => generator I (a i)) := by
    rw [generators_adjoin_of_span I a ha]
    trivial
  induction hh using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    exact (Algebra.adjoin (piece I 0) _).algebraMap_mem (zeroEquiv I r)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy
lemma iSup_basicOpen_of_span {ι : Type*} (a : ι → I)
    (ha : Ideal.span (Set.range fun i => (a i).val) = I) :
    ⨆ i, Proj.basicOpen (piece I) (generator I (a i)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' (piece I) (fun i => generator I (a i))
    (fun i => ⟨1, generator_mem I (a i)⟩) (generators_adjoin_zero_of_span I a ha)
public def generatorCover {ι : Type u} (a : ι → I)
    (ha : Ideal.span (Set.range fun i => (a i).val) = I) :
    (affineBlowup I).AffineOpenCover where
  I₀ := ι
  X i := CommRingCat.of (chart I (a i))
  f i := (chartCover I).f (a i)
  map_prop i := (chartCover I).map_prop (a i)
  idx x := (Opens.mem_iSup.mp ((iSup_basicOpen_of_span I a ha).ge (Set.mem_univ x))).choose
  covers x := by
    change x ∈ (Proj.awayι (m := 1) (piece I) _ _ _).opensRange
    rw [Proj.opensRange_awayι]
    exact (Opens.mem_iSup.mp ((iSup_basicOpen_of_span I a ha).ge
      (Set.mem_univ x))).choose_spec
end
end MaximalSeshadri.ReesGrading
end
end
section -- MOD 28: OAI.AlgebraicGeometry.Seshadri.Geometry.GeneratedEtaleCoordinates
section
noncomputable section
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open KaehlerDifferential
section CoordinateBasis
variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Algebra (MvPolynomial ι R) S] [IsScalarTower R (MvPolynomial ι R) S]
theorem formallyUnramified_polynomial_of_basis
    (b : Module.Basis ι S Ω[S⁄R])
    (hb : ∀ i, b i = D R S (algebraMap (MvPolynomial ι R) S (MvPolynomial.X i))) :
    Algebra.FormallyUnramified (MvPolynomial ι R) S := by
  have hz : KaehlerDifferential.map R (MvPolynomial ι R) S S = 0 := by
    apply b.ext
    intro i
    rw [hb, KaehlerDifferential.map_D]
    change D (MvPolynomial ι R) S
      (algebraMap (MvPolynomial ι R) S (MvPolynomial.X i)) = 0
    exact Derivation.map_algebraMap _ _
  constructor
  constructor
  intro x y
  obtain ⟨x, rfl⟩ := KaehlerDifferential.map_surjective R (MvPolynomial ι R) S x
  obtain ⟨y, rfl⟩ := KaehlerDifferential.map_surjective R (MvPolynomial ι R) S y
  rw [hz]
  rfl
theorem formallySmooth_polynomial_of_basis [Algebra.FormallySmooth R S]
    (b : Module.Basis ι S Ω[S⁄R])
    (hb : ∀ i, b i = D R S (algebraMap (MvPolynomial ι R) S (MvPolynomial.X i))) :
    Algebra.FormallySmooth (MvPolynomial ι R) S := by
  classical
  apply Algebra.FormallySmooth.of_comp_surjective
  intro B _ _ I hI f
  let : Algebra R B := Algebra.compHom B (algebraMap R (MvPolynomial ι R))
  let : IsScalarTower R (MvPolynomial ι R) B := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.comp_surjective R S I hI (f.restrictScalars R)
  let : Algebra S B := g.toRingHom.toAlgebra
  let : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  let correction (i : ι) : I := ⟨algebraMap (MvPolynomial ι R) B (MvPolynomial.X i) -
      g (algebraMap (MvPolynomial ι R) S (MvPolynomial.X i)), by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, sub_eq_zero]
    change _ = (Ideal.Quotient.mkₐ R I) (g _)
    rw [← AlgHom.comp_apply, hg]
    exact (f.commutes _).symm⟩
  let d : Derivation R S I := (b.constr S correction).compDer (D R S)
  let g' : S →ₐ[R] B := liftOfDerivationToSquareZero I hI d
  have hcoords (i : ι) : g' (algebraMap (MvPolynomial ι R) S (MvPolynomial.X i)) =
      algebraMap (MvPolynomial ι R) B (MvPolynomial.X i) := by
    change ((b.constr S correction) (D R S (algebraMap _ _ (MvPolynomial.X i))) : B) +
      g (algebraMap _ _ (MvPolynomial.X i)) = _
    rw [← hb, b.constr_basis]
    exact sub_add_cancel _ _
  have hcomm : g'.comp (IsScalarTower.toAlgHom R (MvPolynomial ι R) S) =
      IsScalarTower.toAlgHom R (MvPolynomial ι R) B := by
    apply MvPolynomial.algHom_ext
    exact hcoords
  let lift : S →ₐ[MvPolynomial ι R] B :=
    { g'.toRingHom with commutes' := fun p => AlgHom.congr_fun hcomm p }
  refine ⟨lift, ?_⟩
  ext s
  change Ideal.Quotient.mk I (g' s) = f s
  rw [liftOfDerivationToSquareZero_mk_apply]
  exact AlgHom.congr_fun hg s
theorem formallyEtale_polynomial_of_basis [Algebra.FormallySmooth R S]
    (b : Module.Basis ι S Ω[S⁄R])
    (hb : ∀ i, b i = D R S (algebraMap (MvPolynomial ι R) S (MvPolynomial.X i))) :
    Algebra.FormallyEtale (MvPolynomial ι R) S := by
  let := formallySmooth_polynomial_of_basis b hb
  let := formallyUnramified_polynomial_of_basis b hb
  constructor <;> infer_instance
end CoordinateBasis
variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
theorem presentation_coordinate_formallyEtale {σ : Type*} [Finite σ] [Finite ι]
    (P : Algebra.SubmersivePresentation R S ι σ) :
    (MvPolynomial.aeval (R := R) (fun i : ((Set.range P.map)ᶜ : Set ι) => P.val i)).toRingHom.FormallyEtale := by
  let φ := MvPolynomial.aeval (R := R) (fun i : ((Set.range P.map)ᶜ : Set ι) => P.val i)
  let : Algebra (MvPolynomial ((Set.range P.map)ᶜ : Set ι) R) S := φ.toRingHom.toAlgebra
  let : IsScalarTower R (MvPolynomial ((Set.range P.map)ᶜ : Set ι) R) S :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let := P.isStandardSmooth
  change Algebra.FormallyEtale (MvPolynomial ((Set.range P.map)ᶜ : Set ι) R) S
  apply formallyEtale_polynomial_of_basis P.basisKaehler
  intro i
  rw [P.basisKaehler_apply]
  change D R S (P.val i) = D R S (φ (MvPolynomial.X i))
  simp only [φ, MvPolynomial.aeval_X]
theorem exists_formallyEtale_coordinates (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n R S] :
    ∃ (κ : Type) (_ : Finite κ) (x : κ → S), Nat.card κ = n ∧
      (MvPolynomial.aeval (R := R) x).toRingHom.FormallyEtale := by
  classical
  obtain ⟨κ, σ, hσ, hκ, P, hP⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.out (n := n) (R := R) (S := S)
  let : Fintype κ := Fintype.ofFinite κ
  let : Fintype σ := Fintype.ofFinite σ
  refine ⟨((Set.range P.map)ᶜ : Set κ), inferInstance, (fun i => P.val i), ?_,
    presentation_coordinate_formallyEtale P⟩
  rw [← hP]
  simp only [Algebra.Presentation.dimension, Nat.card_eq_fintype_card,
    Fintype.card_compl_set, Set.card_range_of_injective P.map_inj]
end
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
theorem presentation_coordinate_etale {ι σ : Type*} [Finite σ] [Finite ι]
    (P : Algebra.SubmersivePresentation R S ι σ) :
    (MvPolynomial.aeval (R := R)
      (fun i : ((Set.range P.map)ᶜ : Set ι) => P.val i)).toRingHom.Etale := by
  let φ := MvPolynomial.aeval (R := R)
    (fun i : ((Set.range P.map)ᶜ : Set ι) => P.val i)
  have hφ := presentation_coordinate_formallyEtale P
  let : Algebra (MvPolynomial ((Set.range P.map)ᶜ : Set ι) R) S := φ.toRingHom.toAlgebra
  let : IsScalarTower R (MvPolynomial ((Set.range P.map)ᶜ : Set ι) R) S :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let : Algebra.FinitePresentation R S := P.finitePresentation_of_isFinite
  let : Algebra.FinitePresentation (MvPolynomial ((Set.range P.map)ᶜ : Set ι) R) S :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R _ S
  let : Algebra.FormallyEtale (MvPolynomial ((Set.range P.map)ᶜ : Set ι) R) S := hφ
  change Algebra.Etale (MvPolynomial ((Set.range P.map)ᶜ : Set ι) R) S
  constructor <;> infer_instance
theorem exists_etale_coordinates (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n R S] :
    ∃ (κ : Type) (_ : Finite κ) (x : κ → S), Nat.card κ = n ∧
      (MvPolynomial.aeval (R := R) x).toRingHom.Etale := by
  classical
  obtain ⟨κ, σ, hσ, hκ, P, hP⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.out (n := n) (R := R) (S := S)
  let : Fintype κ := Fintype.ofFinite κ
  let : Fintype σ := Fintype.ofFinite σ
  refine ⟨((Set.range P.map)ᶜ : Set κ), inferInstance, (fun i => P.val i), ?_,
    presentation_coordinate_etale P⟩
  rw [← hP]
  simp only [Algebra.Presentation.dimension, Nat.card_eq_fintype_card,
    Fintype.card_compl_set, Set.card_range_of_injective P.map_inj]
end
noncomputable section
open KaehlerDifferential
universe u v w
variable {R : Type u} {S : Type v} {ι : Type w}
  [CommRing R] [CommRing S] [Algebra R S]
lemma differentials_span_of_generators (v : ι → S)
    (hv : Function.Surjective (MvPolynomial.aeval (R := R) v)) :
    Submodule.span S (Set.range (fun i => D R S (v i))) = ⊤ := by
  apply top_unique
  rw [← span_range_derivation R S, Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  obtain ⟨q, rfl⟩ := hv s
  induction q using MvPolynomial.induction_on with
  | C c =>
      simp only [MvPolynomial.aeval_C, Derivation.map_algebraMap]
      exact Submodule.zero_mem _
  | add f g hf hg =>
      simp only [map_add]
      exact Submodule.add_mem _ hf hg
  | mul_X f i hf =>
      simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
        (Submodule.smul_mem _ _ hf)
theorem exists_local_differential_basis [Algebra.Smooth R S]
    (v : ι → S)
    (hv : Submodule.span S (Set.range (fun i => D R S (v i))) = ⊤)
    (p : Ideal S) [p.IsPrime] :
    ∃ g : S, g ∉ p ∧ ∃ (κ : Type w) (_ : Finite κ) (a : κ → ι)
      (b : Module.Basis κ (Localization.Away g) Ω[Localization.Away g⁄R]),
      ∀ i, b i = D R (Localization.Away g) (algebraMap S (Localization.Away g) (v (a i))) := by
  let w : ι → Ω[Localization.AtPrime p⁄R] :=
    fun i => map R R S (Localization.AtPrime p) (D R S (v i))
  have hw : Submodule.span (Localization.AtPrime p) (Set.range w) = ⊤ := by
    have hh := span_eq_top_of_isLocalizedModule (Localization.AtPrime p) p.primeCompl
      (map R R S (Localization.AtPrime p)) hv
    simpa only [← Set.range_comp, Function.comp_def, w] using hh
  obtain ⟨κ, a, b, hb⟩ := Module.exists_basis_of_span_of_flat w hw
  let e : (κ →₀ S) →ₗ[S] Ω[S⁄R] :=
    Finsupp.linearCombination S fun i : κ => D R S (v (a i))
  let l₁ : (κ →₀ S) →ₗ[S] (κ →₀ Localization.AtPrime p) :=
    Finsupp.mapRange.linearMap (Algebra.linearMap S (Localization.AtPrime p))
  let l₂ : Ω[S⁄R] →ₗ[S] Ω[Localization.AtPrime p⁄R] := map R R S (Localization.AtPrime p)
  let eₚ : (κ →₀ Localization.AtPrime p) →ₗ[Localization.AtPrime p]
      Ω[Localization.AtPrime p⁄R] :=
    IsLocalizedModule.mapExtendScalars p.primeCompl l₁ l₂ (Localization.AtPrime p) e
  have he : eₚ = b.repr.symm := by
    ext i
    trans IsLocalizedModule.map p.primeCompl l₁ l₂ e (l₁ (Finsupp.single i 1))
    · simp [eₚ, -IsLocalizedModule.map_apply, l₁]
    · simp [l₂, e, hb, w]
  have heₚ : Function.Bijective eₚ := he ▸ b.repr.symm.bijective
  have : Finite κ := Module.Finite.finite_basis b
  obtain ⟨g, hg, h⟩ := Module.FinitePresentation.exists_notMem_bijective e p l₁ l₂ heₚ
  let l₁ₜ : (κ →₀ S) →ₗ[S] (κ →₀ Localization.Away g) :=
    Finsupp.mapRange.linearMap (Algebra.linearMap S _)
  let l₂ₜ : Ω[S⁄R] →ₗ[S] Ω[Localization.Away g⁄R] := map R R S (Localization.Away g)
  rw [← IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective l₁ₜ l₂ₜ] at h
  let eₜ : (κ →₀ Localization.Away g) →ₗ[Localization.Away g]
      Ω[Localization.Away g⁄R] :=
    IsLocalizedModule.mapExtendScalars (Submonoid.powers g) l₁ₜ l₂ₜ (Localization.Away g) e
  refine ⟨g, hg, κ, inferInstance, a, .ofRepr (LinearEquiv.ofBijective eₜ h).symm, ?_⟩
  intro i
  change eₜ (Finsupp.single i 1) = _
  trans IsLocalizedModule.map (Submonoid.powers g) l₁ₜ l₂ₜ e (l₁ₜ (Finsupp.single i 1))
  · simp [eₜ, -IsLocalizedModule.map_apply, l₁ₜ]
  · simp [l₂ₜ, e]
theorem exists_local_generator_basis [Algebra.Smooth R S]
    (v : ι → S) (hv : Function.Surjective (MvPolynomial.aeval (R := R) v))
    (p : Ideal S) [p.IsPrime] :
    ∃ (g : S), g ∉ p ∧ ∃ (κ : Type w) (_ : Finite κ) (a : κ → ι)
      (b : Module.Basis κ (Localization.Away g) Ω[Localization.Away g⁄R]),
      ∀ i, b i = D R (Localization.Away g) (algebraMap S (Localization.Away g) (v (a i))) :=
  exists_local_differential_basis v (differentials_span_of_generators v hv) p
theorem coordinate_map_etale [Algebra.Smooth R S] [Finite ι]
    (v : ι → S) (b : Module.Basis ι S Ω[S⁄R])
    (hb : ∀ i, b i = D R S (v i)) :
    (MvPolynomial.aeval (R := R) v).toRingHom.Etale := by
  let φ := MvPolynomial.aeval (R := R) v
  let : Algebra (MvPolynomial ι R) S := φ.toRingHom.toAlgebra
  let : IsScalarTower R (MvPolynomial ι R) S :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let : Algebra.FinitePresentation (MvPolynomial ι R) S :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R _ S
  let : Algebra.FormallyEtale (MvPolynomial ι R) S :=
    formallyEtale_polynomial_of_basis b (by
      intro i
      change b i = D R S (φ (MvPolynomial.X i))
      simpa only [φ, MvPolynomial.aeval_X] using hb i)
  change Algebra.Etale (MvPolynomial ι R) S
  constructor <;> infer_instance
theorem exists_local_etale_from_spanning (n : ℕ)
    [IsDomain S] [Algebra.IsStandardSmoothOfRelativeDimension n R S]
    (v : ι → S)
    (hv : Submodule.span S (Set.range (fun i => D R S (v i))) = ⊤)
    (p : Ideal S) [p.IsPrime] :
    ∃ (g : S), g ∉ p ∧ ∃ (κ : Type w) (_ : Finite κ) (a : κ → ι),
      Nat.card κ = n ∧
      (MvPolynomial.aeval (R := R)
        (fun i => algebraMap S (Localization.Away g) (v (a i)))).toRingHom.Etale := by
  let : Algebra.IsStandardSmooth R S :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  obtain ⟨g, hg, κ, hκ, a, b, hb⟩ := exists_local_differential_basis v hv p
  let : Finite κ := hκ
  let : Fintype κ := Fintype.ofFinite κ
  have hg0 : g ≠ 0 := fun h => hg (h ▸ Ideal.zero_mem p)
  let : IsDomain (Localization.Away g) := Localization.Away.isDomain hg0
  let : Algebra.IsStandardSmoothOfRelativeDimension 0 S (Localization.Away g) :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away g
  let : Algebra.IsStandardSmoothOfRelativeDimension n R (Localization.Away g) := by
    simpa using (Algebra.IsStandardSmoothOfRelativeDimension.trans (R := R) (S := S)
      (T := Localization.Away g) (n := n) (m := 0))
  let : Algebra.IsStandardSmooth R (Localization.Away g) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  refine ⟨g, hg, κ, hκ, a, ?_, coordinate_map_etale _ b hb⟩
  have hr := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := R) (S := Localization.Away g) n
  rw [rank_eq_card_basis b] at hr
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast hr
end
noncomputable section
open KaehlerDifferential TensorProduct
variable {R S T ι : Type*} [CommRing R] [CommRing S] [CommRing T]
 [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
lemma differentials_span_of_formallyEtale [Algebra.FormallyEtale S T]
    (v : ι → S) (hv : Submodule.span S (Set.range (fun i => D R S (v i))) = ⊤) :
    Submodule.span T (Set.range (fun i => D R T (algebraMap S T (v i)))) = ⊤ := by
  let M := Submodule.span T (Set.range (fun i => D R T (algebraMap S T (v i))))
  have hmem (s : Ω[S⁄R]) : map R R S T s ∈ M := by
    have hh : Submodule.span S (Set.range (fun i => D R S (v i))) ≤
        (M.restrictScalars S).comap (map R R S T) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change map R R S T (D R S (v i)) ∈ M
      rw [map_D]
      exact Submodule.subset_span (Set.mem_range_self i)
    rw [hv] at hh
    exact hh (Submodule.mem_top)
  apply Submodule.eq_top_iff'.mpr
  intro x
  obtain ⟨z, rfl⟩ := (tensorKaehlerEquivOfFormallyEtale R S T).surjective x
  induction z using TensorProduct.induction_on with
  | zero => first | exact Submodule.zero_mem _ | simp
  | tmul t s =>
      rw [tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul]
      exact M.smul_mem t (hmem s)
  | add x y hx hy =>
      rw [map_add]
      exact M.add_mem hx hy
end
end MaximalSeshadri.AlgebraicJets
end
end
end
section -- MOD 29: OAI.AlgebraicGeometry.Seshadri.Jets.PolynomialJets
section
noncomputable section
section
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open MvPolynomial
variable {σ R : Type*} [CommRing R]
public abbrev JetIndex (σ : Type*) (n : ℕ) := {d : σ →₀ ℕ // d.degree < n}
public instance jetIndexFinite [Finite σ] (n : ℕ) : Finite (JetIndex σ n) :=
  (Finsupp.finite_of_degree_lt n).to_subtype
public def polynomialJetCoeffs (n : ℕ) : MvPolynomial σ R →ₗ[R] (JetIndex σ n → R) where
  toFun polynomial index := polynomial.coeff index.val
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
lemma polynomialJetCoeffs_ker (n : ℕ) :
    (polynomialJetCoeffs (σ := σ) (R := R) n).ker =
      ((idealOfVars σ R) ^ n).restrictScalars R := by
  ext p
  rw [LinearMap.mem_ker, funext_iff]
  change (∀ index : JetIndex σ n, p.coeff index.val = 0) ↔ _
  rw [Submodule.restrictScalars_mem, mem_pow_idealOfVars_iff']
  exact ⟨fun h d hd => h ⟨d, hd⟩, fun h d => h d.val d.property⟩
lemma polynomialJetCoeffs_surjective [Finite σ] (n : ℕ) :
    Function.Surjective (polynomialJetCoeffs (σ := σ) (R := R) n) := by
  classical
  let : Fintype (JetIndex σ n) := Fintype.ofFinite _
  intro a
  refine ⟨∑ d : JetIndex σ n, monomial d.val (a d), ?_⟩
  ext e
  change (∑ index : JetIndex σ n, monomial index.val (a index)).coeff e.val = a e
  simp only [coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single e]
  · simp
  · intro d _ hde
    rw [if_neg (fun equality => hde (Subtype.ext equality))]
  · simp
public def polynomialJetEquiv [Finite σ] (n : ℕ) :
    (MvPolynomial σ R ⧸ (idealOfVars σ R) ^ n) ≃ₗ[R] (JetIndex σ n → R) := by
  let e := LinearMap.quotKerEquivOfSurjective
    (polynomialJetCoeffs (σ := σ) (R := R) n) (polynomialJetCoeffs_surjective n)
  exact (Submodule.quotEquivOfEq _ _ (polynomialJetCoeffs_ker n).symm).trans e
public def polynomialTranslate (x : σ → R) : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom (aeval (fun i => X i + C (x i)))
    (aeval (fun i => X i - C (x i)))
    (by ext i; simp)
    (by ext i; simp)
lemma polynomialTranslate_constantCoeff (x : σ → R) (p : MvPolynomial σ R) :
    constantCoeff (polynomialTranslate x p) = eval x p := by
  have h : (constantCoeff : MvPolynomial σ R →+* R).comp
      (polynomialTranslate x).toRingHom = eval x := by
    apply ringHom_ext
    · intro c; simp [polynomialTranslate]
    · intro i; simp [polynomialTranslate]
  exact RingHom.congr_fun h p
lemma idealOfVars_eq_ker_constantCoeff :
    idealOfVars σ R = RingHom.ker (constantCoeff : MvPolynomial σ R →+* R) := by
  ext p
  rw [← pow_one (idealOfVars σ R), mem_pow_idealOfVars_iff']
  change (∀ index, index.degree < 1 → p.coeff index = 0) ↔ p.coeff 0 = 0
  constructor
  · exact fun h => h 0 (by simp)
  · intro h d hd
    have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
    simpa [hd0] using h
theorem mem_rationalPoint_pow_iff (x : σ → R) (n : ℕ) (p : MvPolynomial σ R) :
    p ∈ (RingHom.ker (eval x)) ^ n ↔
      ∀ index : σ →₀ ℕ, index.degree < n → (polynomialTranslate x p).coeff index = 0 := by
  have heq : RingHom.ker (eval x) =
      (idealOfVars σ R).map (polynomialTranslate x).symm.toRingHom := by
    simp only [RingEquiv.toRingHom_eq_coe]
    rw [Ideal.map_comap_of_equiv ((polynomialTranslate x).symm.toRingEquiv)]
    ext f
    change eval x f = 0 ↔ polynomialTranslate x f ∈ idealOfVars σ R
    rw [idealOfVars_eq_ker_constantCoeff]
    change eval x f = 0 ↔ constantCoeff (polynomialTranslate x f) = 0
    rw [polynomialTranslate_constantCoeff]
  rw [heq, ← Ideal.map_pow]
  simp only [RingEquiv.toRingHom_eq_coe]
  rw [Ideal.map_comap_of_equiv ((polynomialTranslate x).symm.toRingEquiv)]
  change polynomialTranslate x p ∈ (idealOfVars σ R) ^ n ↔ _
  exact mem_pow_idealOfVars_iff' n _
end
noncomputable section
open MvPolynomial
variable {σ R : Type*} [CommRing R]
public def polynomialJetCoeffsAt (x : σ → R) (n : ℕ) :
    MvPolynomial σ R →ₗ[R] (JetIndex σ n → R) :=
  (polynomialJetCoeffs n).comp (polynomialTranslate x).toLinearMap
lemma polynomialJetCoeffsAt_ker (x : σ → R) (n : ℕ) :
    (polynomialJetCoeffsAt x n).ker =
      ((RingHom.ker (eval x)) ^ n).restrictScalars R := by
  ext p
  rw [LinearMap.mem_ker, funext_iff]
  change (∀ index : JetIndex σ n, (polynomialTranslate x p).coeff index.val = 0) ↔ _
  rw [Submodule.restrictScalars_mem, mem_rationalPoint_pow_iff]
  exact ⟨fun h d hd => h ⟨d, hd⟩, fun h d => h d.val d.property⟩
lemma polynomialJetCoeffsAt_surjective [Finite σ] (x : σ → R) (n : ℕ) :
    Function.Surjective (polynomialJetCoeffsAt x n) :=
  (polynomialJetCoeffs_surjective n).comp (polynomialTranslate x).surjective
public def polynomialJetEquivAt [Finite σ] (x : σ → R) (n : ℕ) :
    (MvPolynomial σ R ⧸ (RingHom.ker (eval x)) ^ n) ≃ₗ[R] (JetIndex σ n → R) := by
  let e := LinearMap.quotKerEquivOfSurjective
    (polynomialJetCoeffsAt x n) (polynomialJetCoeffsAt_surjective x n)
  exact (Submodule.quotEquivOfEq _ _ (polynomialJetCoeffsAt_ker x n).symm).trans e
@[simp] lemma polynomialJetEquivAt_mk [Finite σ] (x : σ → R) (n : ℕ)
    (p : MvPolynomial σ R) (d : JetIndex σ n) :
    polynomialJetEquivAt x n (Ideal.Quotient.mk _ p) d =
      (polynomialTranslate x p).coeff d.val := rfl
@[simp] lemma polynomialJetEquiv_mk [Finite σ] (n : ℕ)
    (p : MvPolynomial σ R) (d : JetIndex σ n) :
    polynomialJetEquiv (σ := σ) (R := R) n (Ideal.Quotient.mk _ p) d =
      p.coeff d.val := rfl
end
noncomputable section
open MvPolynomial
variable {σ R : Type*} [CommRing R]
public abbrev JetAlgebra (σ R : Type*) [CommRing R] (n : ℕ) :=
  MvPolynomial σ R ⧸ (idealOfVars σ R) ^ n
public def jetAugment (n : ℕ) (hn : 0 < n) : JetAlgebra σ R n →ₐ[R] R :=
  Ideal.Quotient.liftₐ _ (aeval (fun _ : σ => (0 : R))) (by
    intro p hp
    have hc := (mem_pow_idealOfVars_iff' n p).mp hp 0 (by simpa using hn)
    simpa [aeval_def, eval_zero, constantCoeff_eq] using hc)
@[simp] lemma jetAugment_mk (n : ℕ) (hn : 0 < n) (p : MvPolynomial σ R) :
    jetAugment n hn (Ideal.Quotient.mk _ p) = constantCoeff p := by
  change (aeval (fun _ : σ => (0 : R))) p = _
  simp [aeval_def]
lemma jetAugment_surjective (n : ℕ) (hn : 0 < n) :
    Function.Surjective (jetAugment (σ := σ) (R := R) n hn) :=
  fun c => ⟨algebraMap R _ c, by simp⟩
lemma jetAugment_ker (n : ℕ) (hn : 0 < n) :
    RingHom.ker (jetAugment (σ := σ) (R := R) n hn) =
      (idealOfVars σ R).map (Ideal.Quotient.mk ((idealOfVars σ R) ^ n)) := by
  ext z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [RingHom.mem_ker, jetAugment_mk,
    Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  constructor
  · intro h
    exact ⟨p, by rwa [idealOfVars_eq_ker_constantCoeff, RingHom.mem_ker], rfl⟩
  · rintro ⟨f, hf, hfp⟩
    have hd : f - p ∈ (idealOfVars σ R) ^ n := Ideal.Quotient.eq.mp hfp
    have hd' := (mem_pow_idealOfVars_iff' n (f - p)).mp hd 0 (by simpa using hn)
    have hf' : constantCoeff f = 0 := by
      rwa [idealOfVars_eq_ker_constantCoeff, RingHom.mem_ker] at hf
    change constantCoeff (f - p) = 0 at hd'
    simpa [map_sub, hf'] using hd'
lemma jetAugment_ker_nilpotent (n : ℕ) (hn : 0 < n) :
    IsNilpotent (RingHom.ker (jetAugment (σ := σ) (R := R) n hn)) := by
  refine ⟨n, ?_⟩
  rw [jetAugment_ker, ← Ideal.map_pow]
  exact Ideal.map_quotient_self _
end
noncomputable section
open MvPolynomial
variable {σ F S B : Type*} [CommRing F] [CommRing S] [Algebra F S]
  [Algebra (MvPolynomial σ F) S] [IsScalarTower F (MvPolynomial σ F) S]
lemma exists_lift_with_coordinates [CommRing B] [Algebra F B]
    [Algebra.FormallySmooth (MvPolynomial σ F) S]
    (β : MvPolynomial σ F →ₐ[F] B) (α : B →ₐ[F] S)
    (hαβ : α.comp β = IsScalarTower.toAlgHom F (MvPolynomial σ F) S)
    (hα : Function.Surjective α) (hnil : IsNilpotent (RingHom.ker α)) :
    ∃ τ : S →ₐ[F] B, α.comp τ = AlgHom.id F S ∧
      τ.comp (IsScalarTower.toAlgHom F (MvPolynomial σ F) S) = β := by
  let : Algebra (MvPolynomial σ F) B := β.toRingHom.toAlgebra
  let : IsScalarTower F (MvPolynomial σ F) B :=
    IsScalarTower.of_algebraMap_eq' β.comp_algebraMap.symm
  let ap : B →ₐ[MvPolynomial σ F] S :=
    { α.toRingHom with
      commutes' := fun p => AlgHom.congr_fun hαβ p }
  let τ := Algebra.FormallySmooth.liftOfSurjective
    (AlgHom.id (MvPolynomial σ F) S) ap hα hnil
  have hτ := Algebra.FormallySmooth.comp_liftOfSurjective
    (AlgHom.id (MvPolynomial σ F) S) ap hα hnil
  refine ⟨τ.restrictScalars F, ?_, ?_⟩
  · ext s
    exact AlgHom.congr_fun hτ s
  · ext i
    exact τ.commutes (X i)
theorem exists_regular_taylor [Algebra.FormallySmooth (MvPolynomial σ F) S]
    (n : ℕ) (hn : 0 < n) :
    ∃ τ : S →ₐ[F] JetAlgebra σ S n,
      (∀ s, jetAugment n hn (τ s) = s) ∧
      (∀ i, τ (algebraMap (MvPolynomial σ F) S (X i)) =
        algebraMap S (JetAlgebra σ S n) (algebraMap (MvPolynomial σ F) S (X i)) +
          Ideal.Quotient.mk _ (X i)) := by
  let T := JetAlgebra σ S n
  let x : σ → S := fun i => algebraMap (MvPolynomial σ F) S (X i)
  let β : MvPolynomial σ F →ₐ[F] T :=
    aeval (fun i => algebraMap S T (x i) + Ideal.Quotient.mk _ (X i))
  let α := (jetAugment (σ := σ) (R := S) n hn).restrictScalars F
  have hαβ : α.comp β = IsScalarTower.toAlgHom F (MvPolynomial σ F) S := by
    ext i
    change jetAugment n hn (β (X i)) = x i
    simp only [β, aeval_X, map_add, jetAugment_mk, constantCoeff_X, add_zero]
    exact (jetAugment (σ := σ) (R := S) n hn).commutes (x i)
  obtain ⟨τ, hτ, hcoord⟩ := exists_lift_with_coordinates β α hαβ
    (jetAugment_surjective n hn) (jetAugment_ker_nilpotent n hn)
  refine ⟨τ, fun s => AlgHom.congr_fun hτ s, ?_⟩
  intro i
  have hi := AlgHom.congr_fun hcoord (X i)
  exact hi.trans (aeval_X _ _)
end
noncomputable section
open MvPolynomial
variable {σ F R S : Type*} [CommRing F] [CommRing R] [CommRing S]
  [Algebra F R] [Algebra F S]
lemma map_idealOfVars (φ : R →ₐ[F] S) :
    (idealOfVars σ R).map (MvPolynomial.map φ.toRingHom) = idealOfVars σ S := by
  rw [idealOfVars, Ideal.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (MvPolynomial.map_X φ.toRingHom i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨X i, ⟨i, rfl⟩, MvPolynomial.map_X φ.toRingHom i⟩
public def mapJetAlgebra (φ : R →ₐ[F] S) (n : ℕ) :
    JetAlgebra σ R n →ₐ[F] JetAlgebra σ S n :=
  Ideal.quotientMapₐ _ (MvPolynomial.mapAlgHom φ) (by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    change ((idealOfVars σ R).map (MvPolynomial.map φ.toRingHom)) ^ n ≤ _
    rw [map_idealOfVars])
@[simp] lemma mapJetAlgebra_mk (φ : R →ₐ[F] S) (n : ℕ) (p : MvPolynomial σ R) :
    mapJetAlgebra (σ := σ) φ n (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (MvPolynomial.map φ.toRingHom p) := rfl
lemma jetAugment_map (φ : R →ₐ[F] S) (n : ℕ) (hn : 0 < n)
    (z : JetAlgebra σ R n) :
    jetAugment n hn (mapJetAlgebra φ n z) = φ (jetAugment n hn z) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  simp [MvPolynomial.constantCoeff_map]
lemma jetAugment_ker_pow (n : ℕ) (hn : 0 < n) :
    RingHom.ker (jetAugment (σ := σ) (R := S) n hn) ^ n = 0 := by
  rw [jetAugment_ker, ← Ideal.map_pow]
  exact Ideal.map_quotient_self _
end
end MaximalSeshadri.AlgebraicJets
end
end
end
end
section -- MOD 30: OAI.AlgebraicGeometry.Seshadri.Geometry.EtalePointChart
section
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open MvPolynomial
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]
lemma etale_aeval_reindex {ι κ : Type} (x : ι → S) (h : (aeval (R := K) x).toRingHom.Etale)
    (e : κ ≃ ι) : (aeval (R := K) (fun i => x (e i))).toRingHom.Etale := by
  have he := RingHom.Etale.respectsIso.2 (aeval (R := K) x).toRingHom
    (renameEquiv K e).toRingEquiv h
  convert he using 1
  apply RingHom.ext
  intro p
  change aeval (fun i => x (e i)) p = aeval x (rename e p)
  exact (aeval_rename e x p).symm
lemma etale_aeval_center {ι : Type} (x : ι → S)
    (h : (aeval (R := K) x).toRingHom.Etale) (ρ : S →ₐ[K] K) :
    (aeval (R := K) (fun i => x i - algebraMap K S (ρ (x i)))).toRingHom.Etale := by
  have he := RingHom.Etale.respectsIso.2 (aeval (R := K) x).toRingHom
    (polynomialTranslate (fun i => ρ (x i))).symm.toRingEquiv h
  convert he using 1
  apply ringHom_ext
  · intro c; simp [polynomialTranslate]
  · intro i; simp [polynomialTranslate]
theorem exists_centered_etale_coordinates (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n K S] (ρ : S →ₐ[K] K) :
    ∃ x : Fin n → S, (∀ i, ρ (x i) = 0) ∧
      (aeval (R := K) x).toRingHom.Etale := by
  obtain ⟨κ, hκ, x, hcard, hx⟩ := exists_etale_coordinates (R := K) (S := S) n
  let : Fintype κ := Fintype.ofFinite κ
  let e : κ ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using hcard)
  let y := fun i : Fin n => x (e.symm i)
  refine ⟨fun i => y i - algebraMap K S (ρ (y i)), ?_,
    etale_aeval_center y (etale_aeval_reindex x hx e.symm) ρ⟩
  intro i
  simp
end
noncomputable section
variable {R : Type*} [CommRing R]
lemma exists_away_map_le (I J p : Ideal R) [p.IsPrime] (hI : I.FG)
    (hle : I.map (algebraMap R (Localization.AtPrime p)) ≤
      J.map (algebraMap R (Localization.AtPrime p))) :
    ∃ s : R, s ∉ p ∧ I.map (algebraMap R (Localization.Away s)) ≤
      J.map (algebraMap R (Localization.Away s)) := by
  classical
  obtain ⟨t, ht⟩ := hI
  have hden : ∀ x : t, ∃ s : p.primeCompl, s.val * x.val ∈ J := by
    intro x
    have hx : algebraMap R (Localization.AtPrime p) x.val ∈
        J.map (algebraMap R (Localization.AtPrime p)) :=
      hle (Ideal.mem_map_of_mem _ (ht ▸ Ideal.subset_span x.property))
    obtain ⟨s, hs, h⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl _ J x.val).mp hx
    exact ⟨⟨s, hs⟩, h⟩
  choose d hd using hden
  let s : p.primeCompl := ∏ x : t, d x
  refine ⟨s.val, s.property, Ideal.map_le_iff_le_comap.mpr ?_⟩
  rw [← ht, Ideal.span_le]
  intro x hx
  have hdiv : d ⟨x, hx⟩ ∣ s := Finset.dvd_prod_of_mem d (Finset.mem_univ _)
  obtain ⟨c, hc⟩ := hdiv
  have hmul : s.val * x ∈ J := by
    have h := J.mul_mem_left c.val (hd ⟨x, hx⟩)
    simpa only [hc, Submonoid.coe_mul, mul_assoc, mul_left_comm] using h
  change algebraMap R (Localization.Away s.val) x ∈
    J.map (algebraMap R (Localization.Away s.val))
  apply (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers s.val) _ J x).mpr
  exact ⟨s.val, Submonoid.mem_powers _, hmul⟩
lemma exists_away_map_eq_of_le (I J p : Ideal R) [p.IsPrime] (hI : I.FG)
    (hJI : J ≤ I)
    (heq : I.map (algebraMap R (Localization.AtPrime p)) =
      J.map (algebraMap R (Localization.AtPrime p))) :
    ∃ s : R, s ∉ p ∧ I.map (algebraMap R (Localization.Away s)) =
      J.map (algebraMap R (Localization.Away s)) := by
  obtain ⟨s, hs, hle⟩ := exists_away_map_le I J p hI heq.le
  exact ⟨s, hs, le_antisymm hle (Ideal.map_mono hJI)⟩
end
noncomputable section
open IsLocalRing
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
lemma unramified_map_under_local [Algebra.EssFiniteType R S]
    [Algebra.FormallyUnramified R S] (q : Ideal S) [q.IsPrime] :
    (q.under R).map (algebraMap R (Localization.AtPrime q)) =
      q.map (algebraMap S (Localization.AtPrime q)) := by
  let p := q.under R
  let Rp := Localization.AtPrime p
  let Sq := Localization.AtPrime q
  let : Algebra Rp Sq := Localization.AtPrime.algebraOfLiesOver p q
  let : Algebra.EssFiniteType Rp Sq := Algebra.EssFiniteType.of_comp R Rp Sq
  let : Algebra.FormallyUnramified R Sq := Algebra.FormallyUnramified.comp R S Sq
  let : Algebra.FormallyUnramified Rp Sq :=
    Algebra.FormallyUnramified.of_restrictScalars R Rp Sq
  have hmax : (maximalIdeal Rp).map (algebraMap Rp Sq) = maximalIdeal Sq :=
    Algebra.FormallyUnramified.map_maximalIdeal
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p Rp,
    Ideal.map_map, ← IsScalarTower.algebraMap_eq,
    ← IsLocalization.AtPrime.map_eq_maximalIdeal q Sq] at hmax
  exact hmax
theorem exists_unramified_fiber_neighborhood [IsNoetherianRing S]
    [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    (q : Ideal S) [q.IsPrime] :
    ∃ s : S, s ∉ q ∧ q.map (algebraMap S (Localization.Away s)) =
      ((q.under R).map (algebraMap R S)).map
        (algebraMap S (Localization.Away s)) := by
  apply exists_away_map_eq_of_le q ((q.under R).map (algebraMap R S)) q
    (Ideal.fg_of_isNoetherianRing q) Ideal.map_comap_le
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  exact (unramified_map_under_local (R := R) q).symm
end
noncomputable section
open MvPolynomial
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]
theorem exists_centered_etale_point_chart (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n K S] (ρ : S →ₐ[K] K) :
    ∃ (x : Fin n → S) (s : S), ρ s ≠ 0 ∧ (∀ i, ρ (x i) = 0) ∧
      ((algebraMap S (Localization.Away s)).comp (aeval (R := K) x).toRingHom).Etale ∧
      (RingHom.ker ρ).map (algebraMap S (Localization.Away s)) =
        (idealOfVars (Fin n) K).map
          ((algebraMap S (Localization.Away s)).comp (aeval (R := K) x).toRingHom) := by
  obtain ⟨x, hx, he⟩ := exists_centered_etale_coordinates n ρ
  let φ := aeval (R := K) x
  let : Algebra (MvPolynomial (Fin n) K) S := φ.toRingHom.toAlgebra
  let : IsScalarTower K (MvPolynomial (Fin n) K) S :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let : Algebra.Etale (MvPolynomial (Fin n) K) S := he
  let : Algebra.IsStandardSmooth K S :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n (R := K) (S := S)
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing K S
  let q := RingHom.ker ρ
  let : q.IsMaximal := RingHom.ker_isMaximal_of_surjective ρ
    (fun c => ⟨algebraMap K S c, by simp⟩)
  have hp : q.under (MvPolynomial (Fin n) K) = idealOfVars (Fin n) K := by
    rw [idealOfVars_eq_ker_constantCoeff]
    have hc : ρ.toRingHom.comp φ.toRingHom = constantCoeff := by
      apply ringHom_ext
      · intro c; simp [φ]
      · intro i; simpa [φ] using hx i
    change RingHom.ker (ρ.toRingHom.comp φ.toRingHom) = _
    rw [hc]
  obtain ⟨s, hs, hI⟩ :=
    exists_unramified_fiber_neighborhood (R := MvPolynomial (Fin n) K) q
  refine ⟨x, s, hs, hx, ?_, ?_⟩
  · change (algebraMap (MvPolynomial (Fin n) K) (Localization.Away s)).Etale
    exact RingHom.etale_algebraMap.mpr inferInstance
  · rw [hp, Ideal.map_map] at hI
    change Ideal.map (algebraMap S (Localization.Away s)) q = Ideal.map ((algebraMap S (Localization.Away s)).comp (algebraMap (MvPolynomial (Fin n) K) S)) (idealOfVars (Fin n) K)
    exact hI
end
end MaximalSeshadri.AlgebraicJets
namespace MaximalSeshadri.PointBlowup
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MaximalSeshadri.AlgebraicJets
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]
end
end MaximalSeshadri.PointBlowup
end
end
section -- MOD 31: OAI.AlgebraicGeometry.Seshadri.Blowup.PlaneCharts
section
namespace MaximalSeshadri.PlaneBlowup
noncomputable section
open MvPolynomial ReesGrading
variable (K : Type) [Field K]
public abbrev PlaneRing := MvPolynomial (Fin 2) K
public abbrev originIdeal : Ideal (PlaneRing K) := MvPolynomial.idealOfVars (Fin 2) K
public def coordinate (i : Fin 2) : originIdeal K :=
  ⟨X i, Ideal.subset_span (Set.mem_range_self i)⟩
public def chartSubstitution (i : Fin 2) : PlaneRing K →+* PlaneRing K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j => if j = i then X i else X i * X j)
@[simp] lemma substitution_C (i : Fin 2) (c : K) : chartSubstitution K i (C c) = C c := by
  simp [chartSubstitution]
@[simp] lemma substitution_self (i : Fin 2) : chartSubstitution K i (X i) = X i := by
  simp [chartSubstitution]
@[simp] lemma substitution_other (i j : Fin 2) (h : j ≠ i) :
    chartSubstitution K i (X j) = X i * X j := by
  simp [chartSubstitution, h]
lemma substitution_ideal (i : Fin 2) :
    (originIdeal K).map (chartSubstitution K i) ≤ Ideal.span {X i} := by
  rw [Ideal.map_le_iff_le_comap]
  apply Ideal.span_le.mpr
  rintro _ ⟨j, rfl⟩
  change chartSubstitution K i (X j) ∈ Ideal.span {X i}
  by_cases h : j = i
  · subst j
    rw [substitution_self]
    exact Ideal.subset_span rfl
  · rw [substitution_other _ _ _ h]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
lemma substitution_regular (i : Fin 2) :
    IsRegular (chartSubstitution K i (coordinate K i).val) := by
  change IsRegular (chartSubstitution K i (X i))
  rw [substitution_self]
  exact isRegular_iff_ne_zero.mpr (MvPolynomial.X_ne_zero i)
public def toPolynomial (i : Fin 2) : chart (originIdeal K) (coordinate K i) →+* PlaneRing K :=
  chartLift (originIdeal K) (coordinate K i) (chartSubstitution K i)
    (by simpa [coordinate] using substitution_ideal K i) (substitution_regular K i)
@[simp] lemma toPolynomial_base (i : Fin 2) (p : PlaneRing K) :
    toPolynomial K i (chartBase (originIdeal K) (coordinate K i) p) =
      chartSubstitution K i p := chartLift_base _ _ _ _ _ p
lemma toPolynomial_ratio (i j : Fin 2) (hji : j ≠ i) :
    toPolynomial K i (ratio (originIdeal K) (coordinate K i) (coordinate K j)) = X j := by
  have hr : IsRegular (X i : PlaneRing K) :=
    isRegular_iff_ne_zero.mpr (MvPolynomial.X_ne_zero i)
  apply hr.left
  have h := congrArg (toPolynomial K i)
    (base_mul_ratio (originIdeal K) (coordinate K i) (coordinate K j))
  change toPolynomial K i (chartBase (originIdeal K) (coordinate K i) (X i) *
    ratio (originIdeal K) (coordinate K i) (coordinate K j)) =
    toPolynomial K i (chartBase (originIdeal K) (coordinate K i) (X j)) at h
  simpa only [map_mul, toPolynomial_base, substitution_self, substitution_other _ _ _ hji]
    using h
public def fromPolynomial (i : Fin 2) : PlaneRing K →+* chart (originIdeal K) (coordinate K i) :=
  MvPolynomial.eval₂Hom
    ((chartBase (originIdeal K) (coordinate K i)).comp MvPolynomial.C)
    (fun j => if j = i then chartBase (originIdeal K) (coordinate K i) (X i)
      else ratio (originIdeal K) (coordinate K i) (coordinate K j))
@[simp] lemma fromPolynomial_C (i : Fin 2) (c : K) :
    fromPolynomial K i (C c) = chartBase (originIdeal K) (coordinate K i) (C c) := by
  simp [fromPolynomial]
@[simp] lemma fromPolynomial_self (i : Fin 2) :
    fromPolynomial K i (X i) = chartBase (originIdeal K) (coordinate K i) (X i) := by
  simp [fromPolynomial]
@[simp] lemma fromPolynomial_other (i j : Fin 2) (h : j ≠ i) :
    fromPolynomial K i (X j) = ratio (originIdeal K) (coordinate K i) (coordinate K j) := by
  simp [fromPolynomial, h]
lemma from_substitution (i : Fin 2) : (fromPolynomial K i).comp (chartSubstitution K i) =
    chartBase (originIdeal K) (coordinate K i) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp
  · intro j
    by_cases h : j = i
    · subst j; simp
    · simp only [RingHom.comp_apply, substitution_other _ _ _ h, map_mul,
        fromPolynomial_self, fromPolynomial_other _ _ _ h]
      exact base_mul_ratio (originIdeal K) (coordinate K i) (coordinate K j)
lemma to_from (i : Fin 2) : (toPolynomial K i).comp (fromPolynomial K i) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp
  · intro j
    by_cases h : j = i
    · subst j; simp
    · simp [h, toPolynomial_ratio]
lemma from_to (i : Fin 2) : (fromPolynomial K i).comp (toPolynomial K i) = RingHom.id _ := by
  symm
  apply chartHom_ext (originIdeal K) (coordinate K i) (RingHom.id _)
    ((fromPolynomial K i).comp (toPolynomial K i)) _
    (chart_generator_regular (originIdeal K) (coordinate K i))
  apply RingHom.ext
  intro p
  change chartBase (originIdeal K) (coordinate K i) p =
    fromPolynomial K i (toPolynomial K i (chartBase (originIdeal K) (coordinate K i) p))
  rw [toPolynomial_base]
  exact (RingHom.congr_fun (from_substitution K i) p).symm
public def chartEquiv (i : Fin 2) : chart (originIdeal K) (coordinate K i) ≃+* PlaneRing K :=
  { toPolynomial K i with
    invFun := fromPolynomial K i
    left_inv := fun x => RingHom.congr_fun (from_to K i) x
    right_inv := fun x => RingHom.congr_fun (to_from K i) x }
end
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial ReesGrading
variable (K : Type) [Field K]
public def planePresentation : Algebra.SubmersivePresentation K (PlaneRing K) (Fin 2) Empty where
  toGenerators := Algebra.Generators.mvPolynomial K (Fin 2)
  relation i := i.elim
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_eq_ker_aeval_val]
    simp only [Algebra.Generators.mvPolynomial_val, MvPolynomial.aeval_X_left]
    change Ideal.span (Set.range (fun i : Empty => i.elim)) = RingHom.ker (RingHom.id _)
    rw [Set.range_eq_empty, Ideal.span_empty]
    exact ((RingHom.ker_eq_bot_iff_eq_zero (RingHom.id _)).mpr (fun _ h => h)).symm
  map i := i.elim
  map_inj := Function.injective_of_subsingleton _
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty, map_one]
    exact isUnit_one
lemma plane_standardSmooth :
    RingHom.IsStandardSmoothOfRelativeDimension 2 (MvPolynomial.C : K →+* PlaneRing K) := by
  change RingHom.IsStandardSmoothOfRelativeDimension 2 (algebraMap K (PlaneRing K))
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact (planePresentation K).isStandardSmoothOfRelativeDimension
    (by simp [Algebra.Presentation.dimension])
public def planeCover : (affineBlowup (originIdeal K)).AffineOpenCover :=
  generatorCover (originIdeal K) (coordinate K) rfl
public def structureMap : affineBlowup (originIdeal K) ⟶ Spec (.of K) :=
  projection (originIdeal K) ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C)
lemma chart_standardSmooth (i : Fin 2) :
    RingHom.IsStandardSmoothOfRelativeDimension 2
      ((chartBase (originIdeal K) (coordinate K i)).comp MvPolynomial.C) := by
  have h := (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 2)).left (T := chart (originIdeal K) (coordinate K i))
    (MvPolynomial.C : K →+* PlaneRing K) (chartEquiv K i).symm (plane_standardSmooth K)
  convert h using 1
  apply RingHom.ext
  intro c
  exact (fromPolynomial_C K i c).symm
theorem smooth_structureMap : SmoothOfRelativeDimension 2 (structureMap K) := by
  have : ∀ i, IsAffine ((planeCover K).openCover.X i) :=
    fun i => inferInstanceAs (IsAffine (Spec (.of (chart (originIdeal K) (coordinate K i)))))
  apply HasRingHomProperty.of_source_openCover (P := @SmoothOfRelativeDimension.{0} 2)
    (Q := RingHom.Locally (@RingHom.IsStandardSmoothOfRelativeDimension 2))
    (planeCover K).openCover
  intro i
  apply HasRingHomProperty.appTop (P := @SmoothOfRelativeDimension.{0} 2)
  change Fin 2 at i
  change SmoothOfRelativeDimension 2
    ((chartCover (originIdeal K)).f (coordinate K i) ≫
      (projection (originIdeal K) ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C)))
  rw [← Category.assoc, chartCover_projection]
  apply (congrArg (SmoothOfRelativeDimension 2)
    (Spec.map_comp (CommRingCat.ofHom (MvPolynomial.C : K →+* PlaneRing K))
      (CommRingCat.ofHom (chartBase (originIdeal K) (coordinate K i))))).mp
  apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension.{0} 2)).mpr
  exact RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 2))
    _ (chart_standardSmooth K i)
end
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ReesGrading MaximalSeshadri.Geometry
variable (K : Type) [Field K]
theorem smooth_etale_baseChange {Y B : Scheme}
    (j : Y ⟶ Spec (.of (PlaneRing K))) [Etale j]
    (ρ : B ⟶ Y) (hρ : IsBlowup ((IdealPullback.specIdeal (originIdeal K)).comap j) ρ) :
    SmoothOfRelativeDimension 2
      (ρ ≫ j ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* PlaneRing K))) := by
  let π := projection (originIdeal K)
  let hπ := rees_isBlowup (originIdeal K)
  let e := hρ.iso (hπ.flat_baseChange j)
  have hc : e.hom ≫ pullback.snd j π ≫ structureMap K =
      ρ ≫ j ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* PlaneRing K)) := by
    have he : e.hom ≫ pullback.fst j π = ρ :=
      hρ.iso_hom_comp (hπ.flat_baseChange j)
    calc
      _ = e.hom ≫ (pullback.snd j π ≫ π) ≫
          Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* PlaneRing K)) := by
        simp only [structureMap, π, Category.assoc]
      _ = e.hom ≫ (pullback.fst j π ≫ j) ≫
          Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* PlaneRing K)) := by
        rw [pullback.condition]
      _ = (e.hom ≫ pullback.fst j π) ≫ j ≫
          Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* PlaneRing K)) := by
        simp only [Category.assoc]
      _ = _ := by rw [he]
  rw [← hc]
  have : SmoothOfRelativeDimension 2 (structureMap K) := smooth_structureMap K
  have : SmoothOfRelativeDimension 2 (pullback.snd j π ≫ structureMap K) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 2) _)
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 2) _)
end
end MaximalSeshadri.PlaneBlowup
namespace MaximalSeshadri.PointBlowup
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MaximalSeshadri.Geometry MaximalSeshadri.AlgebraicJets
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]
theorem exists_smooth_point_blowup_neighborhood
    [Algebra.IsStandardSmoothOfRelativeDimension 2 K S] (ρ : S →ₐ[K] K)
    {B : Scheme} (π : B ⟶ Spec (.of S))
    (hπ : IsBlowup (IdealPullback.specIdeal (RingHom.ker ρ)) π) :
    ∃ s : S, ρ s ≠ 0 ∧ SmoothOfRelativeDimension 2
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away s)))) π ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away s)))) := by
  obtain ⟨x, s, hs, hx, hj, hI⟩ := exists_centered_etale_point_chart 2 ρ
  let f := (algebraMap S (Localization.Away s)).comp (MvPolynomial.aeval (R := K) x).toRingHom
  let j := Spec.map (CommRingCat.ofHom f)
  have : Etale j := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hj
  let a := Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away s)))
  let θ := pullback.fst a π
  have hθ : IsBlowup ((IdealPullback.specIdeal (PlaneBlowup.originIdeal K)).comap j) θ := by
    have h := hπ.flat_baseChange a
    rw [IdealPullback.specIdeal_comap] at h ⊢
    simpa only [hI] using h
  have ht := PlaneBlowup.smooth_etale_baseChange K j θ hθ
  have hc : j ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* PlaneBlowup.PlaneRing K)) =
      Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away s))) := by
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    simp [f, ← IsScalarTower.algebraMap_apply K S (Localization.Away s)]
  rw [hc] at ht
  exact ⟨s, hs, ht⟩
end
end MaximalSeshadri.PointBlowup
end
end
section -- MOD 32: OAI.AlgebraicGeometry.Seshadri.LocalAlgebra.LinearRadical
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open MvPolynomial
variable {K σ : Type*} [Field K]
theorem span_isRadical_of_totalDegree_le_one (p : MvPolynomial σ K)
    (hp : p.totalDegree ≤ 1) : (Ideal.span ({p} : Set (MvPolynomial σ K))).IsRadical := by
  by_cases h0 : p.totalDegree = 0
  · rw [(totalDegree_eq_zero_iff_eq_C (p := p)).mp h0]
    by_cases hc : p.coeff 0 = 0
    · simpa only [hc, C_0, Ideal.span_singleton_zero] using
        (Ideal.isRadical_bot : (⊥ : Ideal (MvPolynomial σ K)).IsRadical)
    · have hu : IsUnit (C (p.coeff 0) : MvPolynomial σ K) :=
        (isUnit_iff_ne_zero.mpr hc).map C
      rw [Ideal.span_singleton_eq_top.mpr hu]
      exact le_top
  · have h1 : p.totalDegree = 1 := by omega
    have hirr : Irreducible p := irreducible_of_totalDegree_eq_one h1 (by
      intro x hx
      apply isUnit_iff_ne_zero.mpr
      intro hx0
      have hp0 : p = 0 := by
        ext d
        simpa only [hx0, zero_dvd_iff, MvPolynomial.coeff_zero] using hx d
      simp [hp0] at h1)
    exact (Ideal.span_singleton_prime hirr.ne_zero).mpr
      (irreducible_iff_prime.mp hirr) |>.isRadical
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 33: OAI.AlgebraicGeometry.Seshadri.Bertini.CriticalLocus
section
noncomputable section
namespace MaximalSeshadri.Bertini
noncomputable section
open scoped TensorProduct
open KaehlerDifferential
lemma mapBaseChange_injective_formallySmooth
    (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    [Algebra.FormallySmooth A B] :
    Function.Injective (KaehlerDifferential.mapBaseChange R A B) := by
  apply (KaehlerDifferential.mapBaseChange R A B).ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨y, hy⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange R A B x).mp hx
  rw [show y = 0 from Subsingleton.elim _ _, map_zero] at hy
  exact hy.symm ▸ Submodule.zero_mem _
variable {K L ι : Type*} [Field K] [Field L] [CharZero K] [Algebra K L]
theorem algebraicIndependent_differentials [Algebra.EssFiniteType K L]
    (v : ι → L) (hv : AlgebraicIndependent K v) :
    LinearIndependent L (fun i => KaehlerDifferential.D K L (v i)) := by
  let A := MvPolynomial ι K
  let F := FractionRing A
  let a : A →ₐ[K] L := MvPolynomial.aeval v
  let b : F →ₐ[K] L := IsFractionRing.liftAlgHom hv
  let : Algebra A L := a.toRingHom.toAlgebra
  let : Algebra F L := b.toRingHom.toAlgebra
  let : IsScalarTower K A L := IsScalarTower.of_algHom a
  let : IsScalarTower K F L := IsScalarTower.of_algHom b
  let : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq fun x => by
    change a x = IsFractionRing.lift hv (algebraMap A F x)
    exact (IsFractionRing.lift_algebraMap hv x).symm
  let : Algebra.EssFiniteType F L := Algebra.EssFiniteType.of_comp K F L
  let : Algebra.FormallySmooth A F :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors A)
  let : Algebra.FormallySmooth A L := Algebra.FormallySmooth.comp A F L
  have hinj := mapBaseChange_injective_formallySmooth K A L
  have h := ((KaehlerDifferential.mvPolynomialBasis K ι).baseChange L).linearIndependent
  have h' := h.map' (KaehlerDifferential.mapBaseChange K A L)
    (LinearMap.ker_eq_bot.mpr hinj)
  have h_eq : (fun i => D K L (v i)) = (⇑(mapBaseChange K A L) ∘ ⇑(Module.Basis.baseChange L (mvPolynomialBasis K ι))) := by
    funext i
    simp only [Function.comp_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.mvPolynomialBasis_apply]
    change (D K L) (v i) = (mapBaseChange K A L) (1 ⊗ₜ[A] (D K A) (MvPolynomial.X i))
    rw [mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    congr 1
    exact (MvPolynomial.aeval_X v i).symm
  exact h_eq.symm ▸ h'
theorem universal_hyperplane_parameters_dependent [Algebra.EssFiniteType K L]
    [Fintype ι] (v : ι → L) (a : Option ι → L)
    (hzero : a none + ∑ i, a (some i) * v i = 0)
    (hcritical : ∑ i, a (some i) • D K L (v i) = 0) :
    ¬ AlgebraicIndependent K a := by
  classical
  intro ha
  have hd := congrArg (D K L) hzero
  simp only [map_add, map_sum, Derivation.leibniz, map_zero, Finset.sum_add_distrib,
    hcritical, zero_add] at hd
  have hs : ∑ j : Option ι, (j.elim 1 v) • D K L (a j) = 0 := by
    simpa only [Fintype.sum_option, Option.elim_none, Option.elim_some, one_smul] using hd
  have hi := algebraicIndependent_differentials a ha
  have he := (Fintype.linearIndependent_iff.mp hi) (fun j : Option ι => j.elim 1 v) hs none
  exact one_ne_zero he
theorem critical_parameters_polynomial [Algebra.EssFiniteType K L]
    [Fintype ι] (v : ι → L) (a : Option ι → L)
    (hzero : a none + ∑ i, a (some i) * v i = 0)
    (hcritical : ∑ i, a (some i) • D K L (v i) = 0) :
    ∃ p : MvPolynomial (Option ι) K, p ≠ 0 ∧ MvPolynomial.aeval a p = 0 := by
  have h := universal_hyperplane_parameters_dependent v a hzero hcritical
  classical
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨p, hp, hne⟩ := h
  exact ⟨p, hne, hp⟩
variable {A : Type*} [CommRing A] [Algebra K A]
lemma critical_parameters_polynomial_image [Algebra.EssFiniteType K L]
    [Fintype ι] [Algebra A L] [IsScalarTower K A L]
    (v : ι → A) (a : Option ι → A)
    (hzero : a none + ∑ i, a (some i) * v i = 0)
    (hcritical : ∑ i, a (some i) • D K A (v i) = 0) :
    ∃ p : MvPolynomial (Option ι) K, p ≠ 0 ∧
      MvPolynomial.aeval (fun i => algebraMap A L (a i)) p = 0 := by
  apply critical_parameters_polynomial (fun i => algebraMap A L (v i))
  · simpa only [map_add, map_sum, map_mul, map_zero] using
      congrArg (algebraMap A L) hzero
  · have h := congrArg (KaehlerDifferential.map K K A L) hcritical
    simp only [IsScalarTower.algebraMap_smul]
    simpa only [map_sum, map_smul, KaehlerDifferential.map_D, map_zero] using h
end
end MaximalSeshadri.Bertini
namespace MaximalSeshadri.Bertini
noncomputable section
open KaehlerDifferential
variable {K A ι : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
theorem critical_incidence_polynomial [Algebra.FiniteType K A]
    [Fintype ι] (v : ι → A) (a : Option ι → A)
    (hzero : a none + ∑ i, a (some i) * v i = 0)
    (hcritical : ∑ i, a (some i) • D K A (v i) = 0) :
    ∃ p : MvPolynomial (Option ι) K, p ≠ 0 ∧ IsNilpotent (MvPolynomial.aeval a p) := by
  classical
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let Q := minimalPrimes A
  let : Fintype Q := (minimalPrimes.finite_of_isNoetherianRing A).fintype
  have hf : ∀ q : Q, ∃ p : MvPolynomial (Option ι) K,
      p ≠ 0 ∧ MvPolynomial.aeval a p ∈ q.val := by
    intro q
    let : q.val.IsPrime := q.property.isPrime
    let B := A ⧸ q.val
    let F := FractionRing B
    let : Algebra.EssFiniteType B F :=
      Algebra.EssFiniteType.of_isLocalization F (nonZeroDivisors B)
    let : Algebra.EssFiniteType K F := Algebra.EssFiniteType.comp K B F
    obtain ⟨p, hp, he⟩ := critical_parameters_polynomial_image (L := F) v a hzero hcritical
    refine ⟨p, hp, ?_⟩
    have he' : algebraMap A F (MvPolynomial.aeval a p) = 0 := by
      change (IsScalarTower.toAlgHom K A F) (MvPolynomial.aeval a p) = 0
      rw [MvPolynomial.comp_aeval_apply a (IsScalarTower.toAlgHom K A F)]
      exact he
    have hinj : Function.Injective (algebraMap B F) := IsFractionRing.injective B F
    rw [IsScalarTower.algebraMap_apply A B F] at he'
    have hq : algebraMap A B (MvPolynomial.aeval a p) = 0 :=
      hinj (he'.trans (map_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq
  choose p hp hm using hf
  refine ⟨∏ q : Q, p q, Finset.prod_ne_zero_iff.mpr (fun q _ => hp q), ?_⟩
  rw [nilpotent_iff_mem_prime]
  intro J hJ
  let : J.IsPrime := hJ
  obtain ⟨q, hq, hqJ⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := J) bot_le
  simp only [map_prod]
  apply (Ideal.IsPrime.prod_mem_iff).mpr
  exact ⟨⟨q, hq⟩, Finset.mem_univ _, hqJ (hm ⟨q, hq⟩)⟩
end
noncomputable section
open KaehlerDifferential
variable {K R A ι κ : Type*} [CommRing K] [CommRing R] [CommRing A]
  [Algebra K R] [Algebra K A] [Algebra R A] [IsScalarTower K R A]
  [Fintype ι] [Fintype κ]
lemma differential_expansion (b : Module.Basis κ R Ω[R⁄K]) (x : R) :
    D K A (algebraMap R A x) =
      ∑ j, algebraMap R A (b.repr (D K R x) j) •
        KaehlerDifferential.map K K R A (b j) := by
  have h := congrArg (KaehlerDifferential.map K K R A) (b.sum_repr (D K R x))
  simpa only [map_sum, map_smul, IsScalarTower.algebraMap_smul,
    KaehlerDifferential.map_D] using h.symm
lemma critical_of_coordinates (b : Module.Basis κ R Ω[R⁄K])
    (v : ι → R) (a : ι → A)
    (h : ∀ j, ∑ i, a i * algebraMap R A (b.repr (D K R (v i)) j) = 0) :
    ∑ i, a i • D K A (algebraMap R A (v i)) = 0 := by
  simp_rw [differential_expansion b, Finset.smul_sum, ← mul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, h, zero_smul, Finset.sum_const_zero]
end
noncomputable section
open KaehlerDifferential MvPolynomial
variable {K R ι κ : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R]
  [Fintype ι] [Fintype κ]
public def universalSection (v : ι → R) : MvPolynomial (Option ι) R :=
  X none + ∑ i, X (some i) * C (v i)
public def universalGradient (b : Module.Basis κ R Ω[R⁄K]) (v : ι → R)
    (j : κ) : MvPolynomial (Option ι) R :=
  ∑ i, X (some i) * C (b.repr (D K R (v i)) j)
public def criticalIdeal (b : Module.Basis κ R Ω[R⁄K]) (v : ι → R) :
    Ideal (MvPolynomial (Option ι) R) :=
  Ideal.span (insert (universalSection v) (Set.range (universalGradient b v)))
theorem universal_critical_polynomial [Algebra.FiniteType K R]
    (b : Module.Basis κ R Ω[R⁄K]) (v : ι → R) :
    ∃ p : MvPolynomial (Option ι) K, p ≠ 0 ∧
      IsNilpotent (MvPolynomial.aeval (fun i =>
        algebraMap (MvPolynomial (Option ι) R)
          (MvPolynomial (Option ι) R ⧸ criticalIdeal b v) (X i)) p) := by
  let T := MvPolynomial (Option ι) R
  let A := T ⧸ criticalIdeal b v
  let a : Option ι → A := fun i => algebraMap T A (X i)
  have hC (r : R) : algebraMap T A (C r) = algebraMap R A r := rfl
  have hzero : a none + ∑ i, a (some i) * algebraMap R A (v i) = 0 := by
    have he : algebraMap T A (universalSection v) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
    simpa only [universalSection, map_add, map_sum, map_mul,
      hC, a] using he
  have hgrad : ∀ j, ∑ i, a (some i) *
      algebraMap R A (b.repr (D K R (v i)) j) = 0 := by
    intro j
    have he : algebraMap T A (universalGradient b v j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self j)))
    simpa only [universalGradient, map_sum, map_mul,
      hC, a] using he
  exact critical_incidence_polynomial (fun i => algebraMap R A (v i)) a hzero
    (critical_of_coordinates b v (fun i => a (some i)) hgrad)
end
noncomputable section
open KaehlerDifferential MvPolynomial
variable {K R ι κ : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R]
  [Fintype ι] [Fintype κ]
public def specializedSection (v : ι → R) (t : Option ι → K) : R :=
  algebraMap K R (t none) + ∑ i, algebraMap K R (t (some i)) * v i
public def specializedGradient (b : Module.Basis κ R Ω[R⁄K]) (v : ι → R)
    (t : Option ι → K) (j : κ) : R :=
  ∑ i, algebraMap K R (t (some i)) * b.repr (D K R (v i)) j
omit [CharZero K] [Fintype κ] in
theorem critical_specialization_eq_top
    (b : Module.Basis κ R Ω[R⁄K]) (v : ι → R) (p : MvPolynomial (Option ι) K)
    (hp : IsNilpotent (MvPolynomial.aeval (fun i =>
        algebraMap (MvPolynomial (Option ι) R)
          (MvPolynomial (Option ι) R ⧸ criticalIdeal b v) (X i)) p))
    (t : Option ι → K) (ht : MvPolynomial.aeval t p ≠ 0) :
    Ideal.span (insert (specializedSection v t)
      (Set.range (specializedGradient b v t))) = ⊤ := by
  classical
  by_contra hne
  let J := Ideal.span (insert (specializedSection v t)
    (Set.range (specializedGradient b v t)))
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hne
  let : M.IsMaximal := hM
  let B := R ⧸ M
  let T := MvPolynomial (Option ι) R
  let A := T ⧸ criticalIdeal b v
  let φ : T →ₐ[K] B := (MvPolynomial.aeval (fun i => algebraMap K B (t i))).restrictScalars K
  have hφX (i : Option ι) : φ (X i) = algebraMap K B (t i) := MvPolynomial.aeval_X _ _
  have hφC (r : R) : φ (C r) = algebraMap R B r := MvPolynomial.aeval_C _ _
  have hφs : φ (universalSection v) = 0 := by
    have he : algebraMap R B (specializedSection v t) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hJM (Ideal.subset_span (Set.mem_insert _ _)))
    simpa only [universalSection, specializedSection, map_add, map_sum, map_mul, hφX, hφC,
      IsScalarTower.algebraMap_apply K R B] using he
  have hφg (j : κ) : φ (universalGradient b v j) = 0 := by
    have he : algebraMap R B (specializedGradient b v t j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (hJM (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self j))))
    simpa only [universalGradient, specializedGradient, map_sum, map_mul, hφX, hφC,
      IsScalarTower.algebraMap_apply K R B] using he
  have hker : criticalIdeal b v ≤ RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro x (rfl | ⟨j, rfl⟩)
    · exact hφs
    · exact hφg j
  let ψ : A →ₐ[K] B := Ideal.Quotient.liftₐ (criticalIdeal b v) φ (fun x hx => hker hx)
  have hspec : IsNilpotent (algebraMap K B (MvPolynomial.aeval t p)) := by
    have h := hp.map ψ
    have hψ (i : Option ι) : ψ (algebraMap T A (X i)) = algebraMap K B (t i) := by
      change φ (X i) = algebraMap K B (t i)
      exact hφX i
    rw [MvPolynomial.comp_aeval_apply, show (fun i =>
      ψ (algebraMap T A (X i))) = (fun i => algebraMap K B (t i)) from funext hψ] at h
    have he := MvPolynomial.comp_aeval_apply t (Algebra.ofId K B) p
    exact he ▸ h
  exact hspec.not_isUnit ((isUnit_iff_ne_zero.mpr ht).map (algebraMap K B))
end
noncomputable section
open KaehlerDifferential TensorProduct Algebra
theorem formallySmooth_principal_of_derivation
    {K S : Type*} [CommRing K] [CommRing S] [Algebra K S]
    (P : Algebra.Extension K S) [Algebra.FormallySmooth K P.Ring]
    (f : P.Ring) (hf : Ideal.span ({f} : Set P.Ring) = P.ker)
    (δ : Derivation K P.Ring S) (hδ : δ f = 1) :
    Algebra.FormallySmooth K S := by
  let g : P.Cotangent := Extension.Cotangent.mk ⟨f, hf ▸ Ideal.mem_span_singleton_self f⟩
  let l : P.CotangentSpace →ₗ[S] P.Cotangent :=
    (LinearMap.toSpanSingleton S P.Cotangent g).comp
      (LinearMap.liftBaseChange S δ.liftKaehlerDifferential)
  apply P.formallySmooth_iff_split_injection.mpr
  refine ⟨l, ?_⟩
  have hspan : Submodule.span S (Set.range (fun _ : Unit => g)) = ⊤ := by
    apply Extension.Cotangent.span_eq_top_of_span_eq_ker (fun _ : Unit => f)
    simpa using hf
  apply LinearMap.ext_on_range hspan
  intro i
  simp [l, g, hδ]
theorem formallySmooth_principal_of_gradient
    {K S ι : Type*} [CommRing K] [CommRing S] [Algebra K S] [Fintype ι]
    (P : Algebra.Extension K S) [Algebra.FormallySmooth K P.Ring]
    (b : Module.Basis ι P.Ring Ω[P.Ring⁄K]) (f : P.Ring)
    (hf : Ideal.span ({f} : Set P.Ring) = P.ker)
    (hgrad : Ideal.span (Set.range (fun i =>
      algebraMap P.Ring S (b.repr (D K P.Ring f) i))) = ⊤) :
    Algebra.FormallySmooth K S := by
  have hmem : (1 : S) ∈ Ideal.span (Set.range (fun i =>
      algebraMap P.Ring S (b.repr (D K P.Ring f) i))) := hgrad ▸ (show (1 : S) ∈ (⊤ : Ideal S) from trivial)
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
  let l : Ω[P.Ring⁄K] →ₗ[P.Ring] S := ∑ i, c i •
    ((Algebra.linearMap P.Ring S).comp (b.coord i))
  apply formallySmooth_principal_of_derivation P f hf (l.compDer (D K P.Ring))
  change l (D K P.Ring f) = 1
  simpa [l, Module.Basis.coord_apply] using hc
theorem formallySmooth_quotient_of_gradient
    {K R ι : Type*} [CommRing K] [CommRing R] [Algebra K R] [Fintype ι]
    [Algebra.FormallySmooth K R] (b : Module.Basis ι R Ω[R⁄K]) (f : R)
    (hgrad : Ideal.span (insert f (Set.range (fun i => b.repr (D K R f) i))) = ⊤) :
    Algebra.FormallySmooth K (R ⧸ Ideal.span ({f} : Set R)) := by
  let I := Ideal.span ({f} : Set R)
  let S := R ⧸ I
  let P : Algebra.Extension K S := Algebra.Extension.ofSurjective
    (Ideal.Quotient.mkₐ K I) (Ideal.Quotient.mk_surjective)
  let : Algebra.FormallySmooth K P.Ring := ‹Algebra.FormallySmooth K R›
  have hker : Ideal.span ({f} : Set P.Ring) = P.ker := (Ideal.mk_ker).symm
  have hgrad' : Ideal.span (Set.range (fun i =>
      algebraMap R S (b.repr (D K R f) i))) = ⊤ := by
    have h := congrArg (Ideal.map (Ideal.Quotient.mk I)) hgrad
    have hf : Ideal.Quotient.mk I f = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)
    simpa only [S, Ideal.Quotient.algebraMap_eq, Ideal.map_span, Set.image_insert_eq, ← Set.range_comp, Function.comp_def, hf,
      Ideal.span_insert_zero, Ideal.map_top] using h
  exact formallySmooth_principal_of_gradient P b f hker hgrad'
end
noncomputable section
open KaehlerDifferential MvPolynomial
variable {K R ι κ : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R]
  [Fintype ι] [Fintype κ]
omit [CharZero K] [Fintype κ] in
lemma specializedGradient_eq (b : Module.Basis κ R Ω[R⁄K]) (v : ι → R)
    (t : Option ι → K) (j : κ) :
    b.repr (D K R (specializedSection v t)) j = specializedGradient b v t j := by
  simp only [specializedSection, specializedGradient, map_add, map_sum,
    Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
    zero_add, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
theorem affine_bertini_smooth [Algebra.Smooth K R]
    (b : Module.Basis κ R Ω[R⁄K]) (v : ι → R) :
    ∃ p : MvPolynomial (Option ι) K, p ≠ 0 ∧
      ∀ t : Option ι → K, MvPolynomial.aeval t p ≠ 0 →
        Algebra.Smooth K (R ⧸ Ideal.span ({specializedSection v t} : Set R)) := by
  obtain ⟨p, hp, hcrit⟩ := universal_critical_polynomial b v
  refine ⟨p, hp, fun t ht => ?_⟩
  have hgrad := critical_specialization_eq_top b v p hcrit t ht
  rw [show specializedGradient b v t = (fun j =>
    b.repr (D K R (specializedSection v t)) j) from
      funext (fun j => (specializedGradient_eq b v t j).symm)] at hgrad
  let : Algebra.FormallySmooth K (R ⧸ Ideal.span ({specializedSection v t} : Set R)) :=
    formallySmooth_quotient_of_gradient b (specializedSection v t) hgrad
  let : Algebra.FinitePresentation K (R ⧸ Ideal.span ({specializedSection v t} : Set R)) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨inferInstance, inferInstance⟩
end
end MaximalSeshadri.Bertini
end
end
end
section -- MOD 34: OAI.AlgebraicGeometry.Seshadri.Bertini.DifferentialFrames
section
noncomputable section
namespace MaximalSeshadri.FrameBertini
noncomputable section
open KaehlerDifferential
public structure DifferentialFrame (K R κ : Type*) [CommRing K] [CommRing R]
    [Algebra K R] [Fintype κ] where
  coord : Ω[R⁄K] →ₗ[R] (κ → R)
  vector : κ → Ω[R⁄K]
  sum_coord : ∀ x, ∑ j, coord x j • vector j = x
theorem exists_differentialFrame (K R : Type*) [CommRing K] [CommRing R]
    [Algebra K R] [Algebra.Smooth K R] :
    ∃ n, Nonempty (DifferentialFrame K R (Fin n)) := by
  obtain ⟨n, q, hq⟩ := Module.Finite.exists_fin' R Ω[R⁄K]
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq
  refine ⟨n, ⟨s, fun j => q (Pi.single j 1), ?_⟩⟩
  intro x
  have he := LinearMap.congr_fun hs x
  change q (s x) = x at he
  calc
    _ = q (∑ j, s x j • Pi.single j 1) := by simp only [map_sum, map_smul]
    _ = q (s x) := by rw [← pi_eq_sum_univ']
    _ = x := he
variable {K R A ι κ : Type*} [CommRing K] [CommRing R] [CommRing A]
  [Algebra K R] [Algebra K A] [Algebra R A] [IsScalarTower K R A]
  [Fintype ι] [Fintype κ]
lemma differential_expansion (b : DifferentialFrame K R κ) (x : R) :
    D K A (algebraMap R A x) =
      ∑ j, algebraMap R A (b.coord (D K R x) j) •
        KaehlerDifferential.map K K R A (b.vector j) := by
  have h := congrArg (KaehlerDifferential.map K K R A) (b.sum_coord (D K R x))
  simpa only [map_sum, map_smul, IsScalarTower.algebraMap_smul,
    KaehlerDifferential.map_D] using h.symm
lemma critical_of_coordinates (b : DifferentialFrame K R κ)
    (v : ι → R) (a : ι → A)
    (h : ∀ j, ∑ i, a i * algebraMap R A (b.coord (D K R (v i)) j) = 0) :
    ∑ i, a i • D K A (algebraMap R A (v i)) = 0 := by
  simp_rw [differential_expansion b, Finset.smul_sum, ← mul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, h, zero_smul, Finset.sum_const_zero]
end
noncomputable section
open KaehlerDifferential MvPolynomial
open MaximalSeshadri.Bertini
variable {K R ι κ : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R]
  [Fintype ι] [Fintype κ]
public def universalSection (v : ι → R) : MvPolynomial (Option ι) R :=
  X none + ∑ i, X (some i) * C (v i)
public def universalGradient (b : DifferentialFrame K R κ) (v : ι → R)
    (j : κ) : MvPolynomial (Option ι) R :=
  ∑ i, X (some i) * C (b.coord (D K R (v i)) j)
public def criticalIdeal (b : DifferentialFrame K R κ) (v : ι → R) :
    Ideal (MvPolynomial (Option ι) R) :=
  Ideal.span (insert (universalSection v) (Set.range (universalGradient b v)))
theorem universal_critical_polynomial [Algebra.FiniteType K R]
    (b : DifferentialFrame K R κ) (v : ι → R) :
    ∃ p : MvPolynomial (Option ι) K, p ≠ 0 ∧
      IsNilpotent (MvPolynomial.aeval (fun i =>
        algebraMap (MvPolynomial (Option ι) R)
          (MvPolynomial (Option ι) R ⧸ criticalIdeal b v) (X i)) p) := by
  let T := MvPolynomial (Option ι) R
  let A := T ⧸ criticalIdeal b v
  let a : Option ι → A := fun i => algebraMap T A (X i)
  have hC (r : R) : algebraMap T A (C r) = algebraMap R A r := rfl
  have hzero : a none + ∑ i, a (some i) * algebraMap R A (v i) = 0 := by
    have he : algebraMap T A (universalSection v) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
    simpa only [universalSection, map_add, map_sum, map_mul,
      hC, a] using he
  have hgrad : ∀ j, ∑ i, a (some i) *
      algebraMap R A (b.coord (D K R (v i)) j) = 0 := by
    intro j
    have he : algebraMap T A (universalGradient b v j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self j)))
    simpa only [universalGradient, map_sum, map_mul,
      hC, a] using he
  exact critical_incidence_polynomial (fun i => algebraMap R A (v i)) a hzero
    (critical_of_coordinates b v (fun i => a (some i)) hgrad)
end
noncomputable section
open KaehlerDifferential MvPolynomial
open MaximalSeshadri.Bertini
variable {K R ι κ : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R]
  [Fintype ι] [Fintype κ]
public def specializedSection (v : ι → R) (t : Option ι → K) : R :=
  algebraMap K R (t none) + ∑ i, algebraMap K R (t (some i)) * v i
public def specializedGradient (b : DifferentialFrame K R κ) (v : ι → R)
    (t : Option ι → K) (j : κ) : R :=
  ∑ i, algebraMap K R (t (some i)) * b.coord (D K R (v i)) j
omit [CharZero K] in
theorem critical_specialization_eq_top
    (b : DifferentialFrame K R κ) (v : ι → R) (p : MvPolynomial (Option ι) K)
    (hp : IsNilpotent (MvPolynomial.aeval (fun i =>
        algebraMap (MvPolynomial (Option ι) R)
          (MvPolynomial (Option ι) R ⧸ criticalIdeal b v) (X i)) p))
    (t : Option ι → K) (ht : MvPolynomial.aeval t p ≠ 0) :
    Ideal.span (insert (specializedSection v t)
      (Set.range (specializedGradient b v t))) = ⊤ := by
  classical
  by_contra hne
  let J := Ideal.span (insert (specializedSection v t)
    (Set.range (specializedGradient b v t)))
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hne
  let : M.IsMaximal := hM
  let B := R ⧸ M
  let T := MvPolynomial (Option ι) R
  let A := T ⧸ criticalIdeal b v
  let φ : T →ₐ[K] B := (MvPolynomial.aeval (fun i => algebraMap K B (t i))).restrictScalars K
  have hφX (i : Option ι) : φ (X i) = algebraMap K B (t i) := MvPolynomial.aeval_X _ _
  have hφC (r : R) : φ (C r) = algebraMap R B r := MvPolynomial.aeval_C _ _
  have hφs : φ (universalSection v) = 0 := by
    have he : algebraMap R B (specializedSection v t) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hJM (Ideal.subset_span (Set.mem_insert _ _)))
    simpa only [universalSection, specializedSection, map_add, map_sum, map_mul, hφX, hφC,
      IsScalarTower.algebraMap_apply K R B] using he
  have hφg (j : κ) : φ (universalGradient b v j) = 0 := by
    have he : algebraMap R B (specializedGradient b v t j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (hJM (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self j))))
    simpa only [universalGradient, specializedGradient, map_sum, map_mul, hφX, hφC,
      IsScalarTower.algebraMap_apply K R B] using he
  have hker : criticalIdeal b v ≤ RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro x (rfl | ⟨j, rfl⟩)
    · exact hφs
    · exact hφg j
  let ψ : A →ₐ[K] B := Ideal.Quotient.liftₐ (criticalIdeal b v) φ (fun x hx => hker hx)
  have hspec : IsNilpotent (algebraMap K B (MvPolynomial.aeval t p)) := by
    have h := hp.map ψ
    have hψ (i : Option ι) : ψ (algebraMap T A (X i)) = algebraMap K B (t i) := by
      change φ (X i) = algebraMap K B (t i)
      exact hφX i
    rw [MvPolynomial.comp_aeval_apply, show (fun i =>
      ψ (algebraMap T A (X i))) = (fun i => algebraMap K B (t i)) from funext hψ] at h
    have he := MvPolynomial.comp_aeval_apply t (Algebra.ofId K B) p
    exact he ▸ h
  exact hspec.not_isUnit ((isUnit_iff_ne_zero.mpr ht).map (algebraMap K B))
end
noncomputable section
open KaehlerDifferential TensorProduct Algebra
open MaximalSeshadri.Bertini
theorem formallySmooth_principal_of_gradient
    {K S ι : Type*} [CommRing K] [CommRing S] [Algebra K S] [Fintype ι]
    (P : Algebra.Extension K S) [Algebra.FormallySmooth K P.Ring]
    (b : DifferentialFrame K P.Ring ι) (f : P.Ring)
    (hf : Ideal.span ({f} : Set P.Ring) = P.ker)
    (hgrad : Ideal.span (Set.range (fun i =>
      algebraMap P.Ring S (b.coord (D K P.Ring f) i))) = ⊤) :
    Algebra.FormallySmooth K S := by
  have hmem : (1 : S) ∈ Ideal.span (Set.range (fun i =>
      algebraMap P.Ring S (b.coord (D K P.Ring f) i))) := hgrad ▸ (show (1 : S) ∈ (⊤ : Ideal S) from trivial)
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
  let l : Ω[P.Ring⁄K] →ₗ[P.Ring] S := ∑ i, c i •
    ((Algebra.linearMap P.Ring S).comp ((LinearMap.proj i).comp b.coord))
  apply formallySmooth_principal_of_derivation P f hf (l.compDer (D K P.Ring))
  change l (D K P.Ring f) = 1
  simpa [l, LinearMap.comp_apply, LinearMap.proj_apply] using hc
theorem formallySmooth_quotient_of_gradient
    {K R ι : Type*} [CommRing K] [CommRing R] [Algebra K R] [Fintype ι]
    [Algebra.FormallySmooth K R] (b : DifferentialFrame K R ι) (f : R)
    (hgrad : Ideal.span (insert f (Set.range (fun i => b.coord (D K R f) i))) = ⊤) :
    Algebra.FormallySmooth K (R ⧸ Ideal.span ({f} : Set R)) := by
  let I := Ideal.span ({f} : Set R)
  let S := R ⧸ I
  let P : Algebra.Extension K S := Algebra.Extension.ofSurjective
    (Ideal.Quotient.mkₐ K I) (Ideal.Quotient.mk_surjective)
  let : Algebra.FormallySmooth K P.Ring := ‹Algebra.FormallySmooth K R›
  have hker : Ideal.span ({f} : Set P.Ring) = P.ker := (Ideal.mk_ker).symm
  have hgrad' : Ideal.span (Set.range (fun i =>
      algebraMap R S (b.coord (D K R f) i))) = ⊤ := by
    have h := congrArg (Ideal.map (Ideal.Quotient.mk I)) hgrad
    have hf : Ideal.Quotient.mk I f = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)
    simpa only [S, Ideal.Quotient.algebraMap_eq, Ideal.map_span, Set.image_insert_eq, ← Set.range_comp, Function.comp_def, hf,
      Ideal.span_insert_zero, Ideal.map_top] using h
  exact formallySmooth_principal_of_gradient P b f hker hgrad'
end
noncomputable section
open KaehlerDifferential MvPolynomial
open MaximalSeshadri.Bertini
variable {K R ι κ : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R]
  [Fintype ι] [Fintype κ]
omit [CharZero K] in
lemma specializedGradient_eq (b : DifferentialFrame K R κ) (v : ι → R)
    (t : Option ι → K) (j : κ) :
    b.coord (D K R (specializedSection v t)) j = specializedGradient b v t j := by
  simp only [specializedSection, specializedGradient, map_add, map_sum,
    Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
    zero_add, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
theorem affine_bertini_smooth [Algebra.Smooth K R]
    (b : DifferentialFrame K R κ) (v : ι → R) :
    ∃ p : MvPolynomial (Option ι) K, p ≠ 0 ∧
      ∀ t : Option ι → K, MvPolynomial.aeval t p ≠ 0 →
        Algebra.Smooth K (R ⧸ Ideal.span ({specializedSection v t} : Set R)) := by
  obtain ⟨p, hp, hcrit⟩ := universal_critical_polynomial b v
  refine ⟨p, hp, fun t ht => ?_⟩
  have hgrad := critical_specialization_eq_top b v p hcrit t ht
  rw [show specializedGradient b v t = (fun j =>
    b.coord (D K R (specializedSection v t)) j) from
      funext (fun j => (specializedGradient_eq b v t j).symm)] at hgrad
  let : Algebra.FormallySmooth K (R ⧸ Ideal.span ({specializedSection v t} : Set R)) :=
    formallySmooth_quotient_of_gradient b (specializedSection v t) hgrad
  let : Algebra.FinitePresentation K (R ⧸ Ideal.span ({specializedSection v t} : Set R)) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨inferInstance, inferInstance⟩
end
noncomputable section
open MvPolynomial
theorem affine_bertini {K R ι : Type*} [Field K] [CharZero K] [CommRing R]
    [Algebra K R] [Fintype ι] [Algebra.Smooth K R] (v : ι → R) :
    ∃ p : MvPolynomial (Option ι) K, p ≠ 0 ∧
      ∀ t : Option ι → K, MvPolynomial.aeval t p ≠ 0 →
        Algebra.Smooth K (R ⧸ Ideal.span ({specializedSection v t} : Set R)) := by
  obtain ⟨n, ⟨b⟩⟩ := exists_differentialFrame K R
  exact affine_bertini_smooth b v
end
end MaximalSeshadri.FrameBertini
end
end
end
section -- MOD 35: OAI.AlgebraicGeometry.Seshadri.Bertini.LinearFamilies
section
noncomputable section
namespace MaximalSeshadri.LinearBertini
noncomputable section
open KaehlerDifferential MvPolynomial
open MaximalSeshadri.Bertini MaximalSeshadri.FrameBertini
variable {K L A ι : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
theorem parameters_dependent [Algebra.EssFiniteType K L] [Fintype ι]
    (v a : ι → L) (hunit : Ideal.span (Set.range v) = ⊤)
    (hzero : ∑ i, a i * v i = 0)
    (hcritical : ∑ i, a i • D K L (v i) = 0) :
    ¬ AlgebraicIndependent K a := by
  intro ha
  have hd := congrArg (D K L) hzero
  simp only [map_sum, Derivation.leibniz, map_zero, Finset.sum_add_distrib,
    hcritical, zero_add] at hd
  have hi := algebraicIndependent_differentials a ha
  have hz := (Fintype.linearIndependent_iff.mp hi) v hd
  have hbot : Ideal.span (Set.range v) ≤ ⊥ := by
    apply Ideal.span_le.mpr
    rintro x ⟨i, rfl⟩
    exact hz i
  rw [hunit] at hbot
  exact top_ne_bot (le_antisymm hbot bot_le)
 theorem parameters_polynomial [Algebra.EssFiniteType K L] [Fintype ι]
    (v a : ι → L) (hunit : Ideal.span (Set.range v) = ⊤)
    (hzero : ∑ i, a i * v i = 0)
    (hcritical : ∑ i, a i • D K L (v i) = 0) :
    ∃ p : MvPolynomial ι K, p ≠ 0 ∧ MvPolynomial.aeval a p = 0 := by
  have h := parameters_dependent v a hunit hzero hcritical
  classical
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨p, hp, hne⟩ := h
  exact ⟨p, hne, hp⟩
variable [CommRing A] [Algebra K A]
lemma parameters_polynomial_image [Algebra.EssFiniteType K L] [Fintype ι]
    [Algebra A L] [IsScalarTower K A L]
    (v a : ι → A) (hunit : Ideal.span (Set.range v) = ⊤)
    (hzero : ∑ i, a i * v i = 0)
    (hcritical : ∑ i, a i • D K A (v i) = 0) :
    ∃ p : MvPolynomial ι K, p ≠ 0 ∧
      MvPolynomial.aeval (fun i => algebraMap A L (a i)) p = 0 := by
  apply parameters_polynomial (fun i => algebraMap A L (v i))
  · have h := congrArg (Ideal.map (algebraMap A L)) hunit
    simpa only [Ideal.map_span, ← Set.range_comp, Function.comp_def, Ideal.map_top] using h
  · simpa only [map_sum, map_mul, map_zero] using congrArg (algebraMap A L) hzero
  · have h := congrArg (KaehlerDifferential.map K K A L) hcritical
    simp only [IsScalarTower.algebraMap_smul]
    simpa only [map_sum, map_smul, KaehlerDifferential.map_D, map_zero] using h
theorem incidence_polynomial [Algebra.FiniteType K A] [Fintype ι]
    (v a : ι → A) (hunit : Ideal.span (Set.range v) = ⊤)
    (hzero : ∑ i, a i * v i = 0)
    (hcritical : ∑ i, a i • D K A (v i) = 0) :
    ∃ p : MvPolynomial ι K, p ≠ 0 ∧ IsNilpotent (MvPolynomial.aeval a p) := by
  classical
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let Q := minimalPrimes A
  let : Fintype Q := (minimalPrimes.finite_of_isNoetherianRing A).fintype
  have hf : ∀ q : Q, ∃ p : MvPolynomial ι K,
      p ≠ 0 ∧ MvPolynomial.aeval a p ∈ q.val := by
    intro q
    let : q.val.IsPrime := q.property.isPrime
    let B := A ⧸ q.val
    let F := FractionRing B
    let : Algebra.EssFiniteType B F :=
      Algebra.EssFiniteType.of_isLocalization F (nonZeroDivisors B)
    let : Algebra.EssFiniteType K F := Algebra.EssFiniteType.comp K B F
    obtain ⟨p, hp, he⟩ := parameters_polynomial_image (L := F) v a hunit hzero hcritical
    refine ⟨p, hp, ?_⟩
    have he' : algebraMap A F (MvPolynomial.aeval a p) = 0 := by
      change (IsScalarTower.toAlgHom K A F) (MvPolynomial.aeval a p) = 0
      rw [MvPolynomial.comp_aeval_apply a (IsScalarTower.toAlgHom K A F)]
      exact he
    have hinj : Function.Injective (algebraMap B F) := IsFractionRing.injective B F
    rw [IsScalarTower.algebraMap_apply A B F] at he'
    have hq : algebraMap A B (MvPolynomial.aeval a p) = 0 :=
      hinj (he'.trans (map_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq
  choose p hp hm using hf
  refine ⟨∏ q : Q, p q, Finset.prod_ne_zero_iff.mpr (fun q _ => hp q), ?_⟩
  rw [nilpotent_iff_mem_prime]
  intro J hJ
  let : J.IsPrime := hJ
  obtain ⟨q, hq, hqJ⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := J) bot_le
  simp only [map_prod]
  apply (Ideal.IsPrime.prod_mem_iff).mpr
  exact ⟨⟨q, hq⟩, Finset.mem_univ _, hqJ (hm ⟨q, hq⟩)⟩
end
noncomputable section
open KaehlerDifferential MvPolynomial
open MaximalSeshadri.Bertini MaximalSeshadri.FrameBertini
variable {K R ι κ : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R]
  [Fintype ι] [Fintype κ]
public def universalSection (v : ι → R) : MvPolynomial ι R :=
  ∑ i, X i * C (v i)
public def universalGradient (b : DifferentialFrame K R κ) (v : ι → R)
    (j : κ) : MvPolynomial ι R :=
  ∑ i, X i * C (b.coord (D K R (v i)) j)
public def criticalIdeal (b : DifferentialFrame K R κ) (v : ι → R) :
    Ideal (MvPolynomial ι R) :=
  Ideal.span (insert (universalSection v) (Set.range (universalGradient b v)))
theorem universal_critical_polynomial [Algebra.FiniteType K R]
    (b : DifferentialFrame K R κ) (v : ι → R)
    (hunit : Ideal.span (Set.range v) = ⊤) :
    ∃ p : MvPolynomial ι K, p ≠ 0 ∧
      IsNilpotent (MvPolynomial.aeval (fun i =>
        algebraMap (MvPolynomial ι R)
          (MvPolynomial ι R ⧸ criticalIdeal b v) (X i)) p) := by
  let T := MvPolynomial ι R
  let A := T ⧸ criticalIdeal b v
  let a : ι → A := fun i => algebraMap T A (X i)
  have hC (r : R) : algebraMap T A (C r) = algebraMap R A r := rfl
  have hzero : ∑ i, a i * algebraMap R A (v i) = 0 := by
    have he : algebraMap T A (universalSection v) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
    simpa only [universalSection, map_add, map_sum, map_mul,
      hC, a] using he
  have hgrad : ∀ j, ∑ i, a i *
      algebraMap R A (b.coord (D K R (v i)) j) = 0 := by
    intro j
    have he : algebraMap T A (universalGradient b v j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self j)))
    simpa only [universalGradient, map_sum, map_mul,
      hC, a] using he
  have hunit' : Ideal.span (Set.range (fun i => algebraMap R A (v i))) = ⊤ := by
    have h := congrArg (Ideal.map (algebraMap R A)) hunit
    simpa only [Ideal.map_span, ← Set.range_comp, Function.comp_def, Ideal.map_top] using h
  exact incidence_polynomial (fun i => algebraMap R A (v i)) a hunit' hzero
    (critical_of_coordinates b v a hgrad)
end
noncomputable section
open KaehlerDifferential MvPolynomial
open MaximalSeshadri.Bertini MaximalSeshadri.FrameBertini
variable {K R ι κ : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R]
  [Fintype ι] [Fintype κ]
public def specializedSection (v : ι → R) (t : ι → K) : R :=
  ∑ i, algebraMap K R (t i) * v i
public def specializedGradient (b : DifferentialFrame K R κ) (v : ι → R)
    (t : ι → K) (j : κ) : R :=
  ∑ i, algebraMap K R (t i) * b.coord (D K R (v i)) j
omit [CharZero K] in
theorem critical_specialization_eq_top
    (b : DifferentialFrame K R κ) (v : ι → R) (p : MvPolynomial ι K)
    (hp : IsNilpotent (MvPolynomial.aeval (fun i =>
        algebraMap (MvPolynomial ι R)
          (MvPolynomial ι R ⧸ criticalIdeal b v) (X i)) p))
    (t : ι → K) (ht : MvPolynomial.aeval t p ≠ 0) :
    Ideal.span (insert (specializedSection v t)
      (Set.range (specializedGradient b v t))) = ⊤ := by
  classical
  by_contra hne
  let J := Ideal.span (insert (specializedSection v t)
    (Set.range (specializedGradient b v t)))
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hne
  let : M.IsMaximal := hM
  let B := R ⧸ M
  let T := MvPolynomial ι R
  let A := T ⧸ criticalIdeal b v
  let φ : T →ₐ[K] B := (MvPolynomial.aeval (fun i => algebraMap K B (t i))).restrictScalars K
  have hφX (i : ι) : φ (X i) = algebraMap K B (t i) := MvPolynomial.aeval_X _ _
  have hφC (r : R) : φ (C r) = algebraMap R B r := MvPolynomial.aeval_C _ _
  have hφs : φ (universalSection v) = 0 := by
    have he : algebraMap R B (specializedSection v t) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hJM (Ideal.subset_span (Set.mem_insert _ _)))
    simpa only [universalSection, specializedSection, map_add, map_sum, map_mul, hφX, hφC,
      IsScalarTower.algebraMap_apply K R B] using he
  have hφg (j : κ) : φ (universalGradient b v j) = 0 := by
    have he : algebraMap R B (specializedGradient b v t j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (hJM (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self j))))
    simpa only [universalGradient, specializedGradient, map_sum, map_mul, hφX, hφC,
      IsScalarTower.algebraMap_apply K R B] using he
  have hker : criticalIdeal b v ≤ RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro x (rfl | ⟨j, rfl⟩)
    · exact hφs
    · exact hφg j
  let ψ : A →ₐ[K] B := Ideal.Quotient.liftₐ (criticalIdeal b v) φ (fun x hx => hker hx)
  have hspec : IsNilpotent (algebraMap K B (MvPolynomial.aeval t p)) := by
    have h := hp.map ψ
    have hψ (i : ι) : ψ (algebraMap T A (X i)) = algebraMap K B (t i) := by
      change φ (X i) = algebraMap K B (t i)
      exact hφX i
    rw [MvPolynomial.comp_aeval_apply, show (fun i =>
      ψ (algebraMap T A (X i))) = (fun i => algebraMap K B (t i)) from funext hψ] at h
    have he := MvPolynomial.comp_aeval_apply t (Algebra.ofId K B) p
    exact he ▸ h
  exact hspec.not_isUnit ((isUnit_iff_ne_zero.mpr ht).map (algebraMap K B))
end
noncomputable section
open KaehlerDifferential MvPolynomial
open MaximalSeshadri.Bertini MaximalSeshadri.FrameBertini
variable {K R ι κ : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R]
  [Fintype ι] [Fintype κ]
omit [CharZero K] in
lemma specializedGradient_eq (b : DifferentialFrame K R κ) (v : ι → R)
    (t : ι → K) (j : κ) :
    b.coord (D K R (specializedSection v t)) j = specializedGradient b v t j := by
  simp only [specializedSection, specializedGradient, map_sum,
    Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
    Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
theorem affine_bertini_smooth [Algebra.Smooth K R]
    (b : DifferentialFrame K R κ) (v : ι → R)
    (hunit : Ideal.span (Set.range v) = ⊤) :
    ∃ p : MvPolynomial ι K, p ≠ 0 ∧
      ∀ t : ι → K, MvPolynomial.aeval t p ≠ 0 →
        Algebra.Smooth K (R ⧸ Ideal.span ({specializedSection v t} : Set R)) := by
  obtain ⟨p, hp, hcrit⟩ := universal_critical_polynomial b v hunit
  refine ⟨p, hp, fun t ht => ?_⟩
  have hgrad := critical_specialization_eq_top b v p hcrit t ht
  rw [show specializedGradient b v t = (fun j =>
    b.coord (D K R (specializedSection v t)) j) from
      funext (fun j => (specializedGradient_eq b v t j).symm)] at hgrad
  let : Algebra.FormallySmooth K (R ⧸ Ideal.span ({specializedSection v t} : Set R)) :=
    formallySmooth_quotient_of_gradient b (specializedSection v t) hgrad
  let : Algebra.FinitePresentation K (R ⧸ Ideal.span ({specializedSection v t} : Set R)) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨inferInstance, inferInstance⟩
end
noncomputable section
open MvPolynomial
open MaximalSeshadri.FrameBertini
theorem affine_bertini {K R ι : Type*} [Field K] [CharZero K] [CommRing R]
    [Algebra K R] [Fintype ι] [Algebra.Smooth K R] (v : ι → R)
    (hunit : Ideal.span (Set.range v) = ⊤) :
    ∃ p : MvPolynomial ι K, p ≠ 0 ∧
      ∀ t : ι → K, MvPolynomial.aeval t p ≠ 0 →
        Algebra.Smooth K (R ⧸ Ideal.span ({specializedSection v t} : Set R)) := by
  obtain ⟨n, ⟨b⟩⟩ := exists_differentialFrame K R
  exact affine_bertini_smooth b v hunit
theorem simultaneous_affine_bertini {K ι α : Type*} [Field K] [CharZero K]
    [Fintype ι] [Fintype α] (R : α → Type*) [∀ j, CommRing (R j)]
    [∀ j, Algebra K (R j)] [∀ j, Algebra.Smooth K (R j)]
    (v : ∀ j, ι → R j) (hunit : ∀ j, Ideal.span (Set.range (v j)) = ⊤)
    (q : MvPolynomial ι K) (hq : q ≠ 0) :
    ∃ t : ι → K, MvPolynomial.aeval t q ≠ 0 ∧ ∀ j,
      Algebra.Smooth K (R j ⧸ Ideal.span ({specializedSection (v j) t} : Set (R j))) := by
  classical
  choose p hp he using fun j => affine_bertini (K := K) (v j) (hunit j)
  have hprod : q * ∏ j, p j ≠ 0 :=
    mul_ne_zero hq (Finset.prod_ne_zero_iff.mpr (fun j _ => hp j))
  have hex : ∃ t : ι → K, MvPolynomial.aeval t (q * ∏ j, p j) ≠ 0 := by
    by_contra! hn
    apply hprod
    apply MvPolynomial.funext
    intro t
    simpa only [MvPolynomial.aeval_eq_eval, map_zero] using hn t
  obtain ⟨t, ht⟩ := hex
  simp only [map_mul, map_prod, mul_ne_zero_iff] at ht
  refine ⟨t, ht.1, fun j => he j t ?_⟩
  exact Finset.prod_ne_zero_iff.mp ht.2 j (Finset.mem_univ j)
end
end MaximalSeshadri.LinearBertini
namespace MaximalSeshadri.SchemeBertini
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open MaximalSeshadri.LinearBertini
theorem smooth_subscheme_of_affine_quotients
    {K α : Type} [Field K] (X : Scheme.{0}) (g : X ⟶ Spec (CommRingCat.of K))
    (U : α → X.affineOpens) (hcover : ∀ x : X, ∃ j, x ∈ (U j).1)
    [∀ j, Algebra K Γ(X, (U j).1)]
    (hOver : ∀ j, Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, (U j).1))) =
      (U j).2.fromSpec ≫ g) (I : X.IdealSheafData)
    [∀ j, Algebra.Smooth K (Γ(X, (U j).1) ⧸ I.ideal (U j))] :
    Smooth (I.subschemeι ≫ g) := by
  have hOpen (j : α) : IsOpenImmersion (I.subschemeCover.f (U j)) :=
    I.subschemeCover.map_prop (U j)
  let C : I.subscheme.OpenCover := .mkOfCovers α
    (fun j => Spec (CommRingCat.of (Γ(X, (U j).1) ⧸ I.ideal (U j))))
    (fun j => I.subschemeCover.f (U j)) (by
      intro x
      obtain ⟨j, hj⟩ := hcover (I.subschemeι x)
      have hh : x ∈ (I.subschemeCover.f (U j)).opensRange := by
        rw [I.opensRange_subschemeCover_map]
        exact hj
      obtain ⟨y, hy⟩ := hh
      exact ⟨j, y, hy⟩) (by intro j; exact hOpen j)
  let : IsZariskiLocalAtSource (@Smooth.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  apply IsZariskiLocalAtSource.of_openCover (P := @Smooth.{0}) C
  change ∀ j : α, Smooth (I.subschemeCover.f (U j) ≫ (I.subschemeι ≫ g))
  intro j
  rw [← Category.assoc, I.subschemeCover_map_subschemeι]
  change Smooth (((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal (U j))))) ≫
    (U j).2.isoSpec.inv) ≫ (U j).1.ι ≫ g)
  rw [Category.assoc]
  have hu : (U j).2.isoSpec.inv ≫ (U j).1.ι ≫ g = (U j).2.fromSpec ≫ g :=
    (U j).2.isoSpec_inv_ι_assoc g
  rw [hu, ← hOver]
  rw [← Spec.map_comp]
  apply (HasRingHomProperty.Spec_iff (P := @Smooth.{0})).mpr
  change RingHom.Smooth ((Ideal.Quotient.mk (I.ideal (U j))).comp
    (algebraMap K Γ(X, (U j).1)))
  exact RingHom.smooth_algebraMap.mpr inferInstance
theorem smooth_linear_family
    {K α ι : Type} [Field K] [CharZero K] [Fintype α] [Fintype ι]
    (X : Scheme.{0}) (g : X ⟶ Spec (CommRingCat.of K)) [Smooth g]
    (U : α → X.affineOpens) (hcover : ∀ x : X, ∃ j, x ∈ (U j).1)
    [∀ j, Algebra K Γ(X, (U j).1)]
    (hOver : ∀ j, Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, (U j).1))) =
      (U j).2.fromSpec ≫ g)
    (v : ∀ j, ι → Γ(X, (U j).1))
    (hunit : ∀ j, Ideal.span (Set.range (v j)) = ⊤)
    (I : (ι → K) → X.IdealSheafData)
    (hI : ∀ t j, (I t).ideal (U j) =
      Ideal.span ({specializedSection (v j) t} : Set Γ(X, (U j).1)))
    (q : MvPolynomial ι K) (hq : q ≠ 0) :
    ∃ t : ι → K, MvPolynomial.aeval t q ≠ 0 ∧ Smooth ((I t).subschemeι ≫ g) := by
  have hS (j : α) : Algebra.Smooth K Γ(X, (U j).1) := by
    apply RingHom.smooth_algebraMap.mp
    apply (HasRingHomProperty.Spec_iff (P := @Smooth.{0})
      (φ := CommRingCat.ofHom (algebraMap K Γ(X, (U j).1)))).mp
    rw [hOver]
    have : IsOpenImmersion (U j).2.fromSpec := (U j).2.isOpenImmersion_fromSpec
    exact HasRingHomProperty.comp_of_isOpenImmersion (P := @Smooth.{0})
      (U j).2.fromSpec g inferInstance
  let : ∀ j, Algebra.Smooth K Γ(X, (U j).1) := hS
  obtain ⟨t, ht, hs⟩ := simultaneous_affine_bertini
    (fun j => Γ(X, (U j).1)) v hunit q hq
  refine ⟨t, ht, ?_⟩
  have hQ (j : α) : Algebra.Smooth K (Γ(X, (U j).1) ⧸ (I t).ideal (U j)) := by
    rw [hI]
    exact hs j
  let : ∀ j, Algebra.Smooth K (Γ(X, (U j).1) ⧸ (I t).ideal (U j)) := hQ
  exact smooth_subscheme_of_affine_quotients X g U hcover hOver (I t)
end
end MaximalSeshadri.SchemeBertini
end
end
end
section -- MOD 36: OAI.AlgebraicGeometry.Seshadri.Bertini.LinearForms
section
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open Polynomial
variable {R : Type*} [CommRing R] [IsDomain R]
lemma linear_saturated (a b : R) (ha : a ≠ 0)
    (hab : ∀ r : R, a ∣ b * r → a ∣ r) (p : R[X])
    (h : C a * X + C b ∣ C a * p) : C a * X + C b ∣ p := by
  obtain ⟨q, hq⟩ := h
  have hbq : C a ∣ C b * q := by
    refine ⟨p - X * q, ?_⟩
    linear_combination -hq
  have haq : C a ∣ q := by
    rw [C_dvd_iff_dvd_coeff] at hbq ⊢
    intro n
    apply hab
    simpa only [coeff_C_mul] using hbq n
  obtain ⟨r, rfl⟩ := haq
  refine ⟨r, ?_⟩
  apply mul_left_cancel₀ (show C a ≠ 0 by simpa using ha)
  linear_combination hq
lemma linear_pow_saturated (a b : R) (ha : a ≠ 0)
    (hab : ∀ r : R, a ∣ b * r → a ∣ r) (n : ℕ) (p : R[X])
    (h : C a * X + C b ∣ (C a)^n * p) : C a * X + C b ∣ p := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply ih
    apply linear_saturated a b ha hab
    simpa only [pow_succ', mul_assoc] using h
theorem linear_ideal_isPrime (a b : R) (ha : a ≠ 0)
    (hab : ∀ r : R, a ∣ b * r → a ∣ r) :
    (Ideal.span {C a * X + C b} : Ideal R[X]).IsPrime := by
  let S := Localization.Away a
  let : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors
    S (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr ha))
  let : Algebra R[X] S[X] := Polynomial.algebra R S
  let M := (Submonoid.powers a).map (C : R →+* R[X])
  let : IsLocalization M S[X] := Polynomial.isLocalization _ _
  let J : Ideal R[X] := Ideal.span {C a * X + C b}
  let u : Sˣ := (IsLocalization.Away.algebraMap_isUnit (S := S) a).unit
  let z : S := -(↑u⁻¹) * algebraMap R S b
  have hu : (u : S) = algebraMap R S a := IsUnit.unit_spec _
  have he : algebraMap R[X] S[X] (C a * X + C b) =
      C (u : S) * (X - C z) := by
    change Polynomial.map (algebraMap R S) (C a * X + C b) = _
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_X]
    rw [← hu]
    rw [mul_sub, ← Polynomial.C_mul]
    have huz : (u : S) * z = -(algebraMap R S b) := by
      dsimp only [z]
      calc
        (u : S) * (-(↑u⁻¹) * algebraMap R S b) =
            -((u : S) * ↑u⁻¹) * algebraMap R S b := by ring
        _ = -(algebraMap R S b) := by simp; ring
    rw [huz, Polynomial.C_neg, sub_neg_eq_add]
  have hmap : J.map (algebraMap R[X] S[X]) = Ideal.span {X - C z} := by
    dsimp only [J]
    rw [Ideal.map_span, Set.image_singleton, he]
    exact Ideal.span_singleton_mul_left_unit (u.isUnit.map C) _
  have hprime : (J.map (algebraMap R[X] S[X])).IsPrime := by
    rw [hmap, ← Polynomial.ker_evalRingHom]
    exact RingHom.ker_isPrime (Polynomial.evalRingHom z)
  have hcontract : (J.map (algebraMap R[X] S[X])).comap (algebraMap R[X] S[X]) = J := by
    apply le_antisymm _ Ideal.le_comap_map
    intro p hp
    obtain ⟨m, hm, hmp⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M S[X] J p).mp hp
    obtain ⟨r, ⟨n, rfl⟩, rfl⟩ := hm
    rw [Ideal.mem_span_singleton] at hmp ⊢
    apply linear_pow_saturated a b ha hab n p
    simpa only [map_pow] using hmp
  change J.IsPrime
  rw [← hcontract]
  exact hprime.comap _
end
noncomputable section
open scoped Classical
open scoped nonZeroDivisors
open MvPolynomial
variable {R σ : Type*} [CommRing R] [Fintype σ]
public def homogeneousLinearForm (v : σ → R) : MvPolynomial σ R :=
  ∑ i, C (v i) * X i
public def separateLinearVariable (i : σ) :
    MvPolynomial σ R ≃ₐ[R] Polynomial (MvPolynomial {j : σ // j ≠ i} R) := by
  classical
  exact (renameEquiv R (Equiv.optionSubtypeNe i).symm).trans (optionEquivLeft R _)
lemma separateLinearVariable_coeff_one (v : σ → R) (i : σ) :
    (separateLinearVariable (R := R) i (homogeneousLinearForm v)).coeff 1 = C (v i) := by
  classical
  simp only [homogeneousLinearForm, map_sum, map_mul, separateLinearVariable,
    AlgEquiv.trans_apply, renameEquiv_apply, rename_C, rename_X, optionEquivLeft_C]
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Equiv.optionSubtypeNe_symm_of_ne hji]
  · simp
lemma homogeneousLinearForm_regular_of_unit (v : σ → R) (i : σ) (hi : IsUnit (v i)) :
    homogeneousLinearForm v ∈ (MvPolynomial σ R)⁰ := by
  let e := separateLinearVariable (R := R) i
  have hreg : e (homogeneousLinearForm v) ∈ (Polynomial (MvPolynomial {j : σ // j ≠ i} R))⁰ := by
    apply Polynomial.mem_nonzeroDivisors_of_coeff_mem 1
    rw [separateLinearVariable_coeff_one]
    exact (hi.map C).mem_nonZeroDivisors
  apply mem_nonZeroDivisors_iff_right.mpr
  intro q hq
  apply e.injective
  rw [map_zero]
  apply hreg.2
  simpa only [map_mul, map_zero] using congrArg e hq
theorem homogeneousLinearForm_regular (v : σ → R)
    (hv : Ideal.span (Set.range v) = ⊤) :
    homogeneousLinearForm v ∈ (MvPolynomial σ R)⁰ := by
  classical
  apply mem_nonZeroDivisors_iff_right.mpr
  intro q hq
  have hloc (i : σ) :
      map (algebraMap R (Localization.Away (v i))) q = 0 := by
    let f : MvPolynomial σ R →+* MvPolynomial σ (Localization.Away (v i)) :=
      MvPolynomial.map (algebraMap R (Localization.Away (v i)))
    have hreg := homogeneousLinearForm_regular_of_unit
      (fun j => algebraMap R (Localization.Away (v i)) (v j)) i
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (v i)) (v i))
    apply hreg.2
    have hm := congrArg f hq
    simpa only [f, map_mul, map_zero, homogeneousLinearForm, map_sum, map_C, map_X] using hm
  ext d
  apply Localization.algebraMap_injective_of_span_eq_top (Set.range v) hv
  funext x
  obtain ⟨i, hi⟩ := x.property
  obtain ⟨x, hx⟩ := x
  dsimp only at hi
  subst x
  have h := congrArg (fun polynomial : MvPolynomial σ (Localization.Away (v i)) =>
    polynomial.coeff d) (hloc i)
  simpa only [coeff_map, MvPolynomial.coeff_zero, map_zero, Pi.algebraMap_apply] using h
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped Classical
open scoped nonZeroDivisors
open MvPolynomial
variable {R σ : Type*} [CommRing R] [Fintype σ]
lemma separateLinearVariable_eq (v : σ → R) (i : σ) :
    separateLinearVariable (R := R) i (homogeneousLinearForm v) =
      Polynomial.C (C (v i)) * Polynomial.X +
        Polynomial.C (homogeneousLinearForm (fun j : {j : σ // j ≠ i} => v j)) := by
  classical
  simp only [homogeneousLinearForm, map_sum, map_mul]
  rw [← Equiv.sum_comp (Equiv.optionSubtypeNe i)]
  rw [Fintype.sum_option]
  simp only [separateLinearVariable, AlgEquiv.trans_apply, renameEquiv_apply,
    rename_C, rename_X, optionEquivLeft_C, Equiv.optionSubtypeNe_symm_self,
    Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some, optionEquivLeft_X_none]
  apply congrArg (fun q : Polynomial (MvPolynomial {j : σ // j ≠ i} R) =>
    Polynomial.C (C (v i)) * Polynomial.X + q)
  apply Finset.sum_congr rfl
  intro j _
  rw [Equiv.optionSubtypeNe_symm_of_ne j.property, optionEquivLeft_X_some]
theorem homogeneousLinearForm_saturated [IsDomain R] (v : σ → R)
    (hv : Ideal.span (Set.range v) = ⊤) (a : R) (ha : a ≠ 0) (p : MvPolynomial σ R)
    (h : homogeneousLinearForm v ∣ C a * p) : homogeneousLinearForm v ∣ p := by
  classical
  let I := Ideal.span ({a} : Set R)
  let m : R →+* R ⧸ I := Ideal.Quotient.mk I
  have hvq : Ideal.span (Set.range (fun i => m (v i))) = ⊤ := by
    have hh := congrArg (Ideal.map m) hv
    simpa only [Ideal.map_span, ← Set.range_comp, Function.comp_def, Ideal.map_top] using hh
  obtain ⟨q, hq⟩ := h
  have hmapq : map m q = 0 := by
    apply (homogeneousLinearForm_regular (fun i => m (v i)) hvq).2
    have hh := congrArg (map m) hq
    have hma : m a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a)
    simpa only [map_mul, map_C, hma, map_zero, zero_mul,
      homogeneousLinearForm, map_sum, map_X, mul_comm] using hh.symm
  have haq : C a ∣ q := by
    rw [C_dvd_iff_dvd_coeff]
    intro d
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hh := congrArg (fun polynomial : MvPolynomial σ (R ⧸ I) => polynomial.coeff d) hmapq
    simpa only [coeff_map, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] using hh
  obtain ⟨r, rfl⟩ := haq
  refine ⟨r, ?_⟩
  apply mul_left_cancel₀ (show C (σ := σ) a ≠ 0 by simpa using ha)
  linear_combination hq
theorem homogeneousLinearForm_isPrime_of_unit [IsDomain R]
    (v : σ → R) (i : σ) (hi : IsUnit (v i)) :
    (Ideal.span {homogeneousLinearForm v} : Ideal (MvPolynomial σ R)).IsPrime := by
  classical
  let e := separateLinearVariable (R := R) i
  let J : Ideal (MvPolynomial σ R) := Ideal.span {homogeneousLinearForm v}
  have ha : C (σ := {j : σ // j ≠ i}) (v i) ≠ 0 := by simpa using hi.ne_zero
  have hunit : IsUnit (C (σ := {j : σ // j ≠ i}) (v i)) := hi.map C
  have hprime : (J.map e.toRingHom).IsPrime := by
    rw [show J = Ideal.span {homogeneousLinearForm v} from rfl,
      Ideal.map_span, Set.image_singleton]
    change (Ideal.span {e (homogeneousLinearForm v)}).IsPrime
    rw [separateLinearVariable_eq]
    exact linear_ideal_isPrime _ _ ha (fun r _ => hunit.dvd)
  have hcon : (J.map e.toRingHom).comap e.toRingHom = J :=
    Ideal.comap_map_of_bijective _ e.bijective
  change J.IsPrime
  rw [← hcon]
  exact hprime.comap _
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped nonZeroDivisors
open MvPolynomial
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
variable {R σ : Type*} [CommRing R] [IsDomain R] [Fintype σ]
theorem homogeneousLinearForm_isPrime (v : σ → R)
    (hv : Ideal.span (Set.range v) = ⊤) :
    (Ideal.span {homogeneousLinearForm v} : Ideal (MvPolynomial σ R)).IsPrime := by
  classical
  have hex : ∃ i, v i ≠ 0 := by
    by_contra! h
    have hh : Ideal.span (Set.range v) ≤ (⊥ : Ideal R) := by
      apply Ideal.span_le.mpr
      rintro r ⟨i, rfl⟩
      simpa using h i
    rw [hv] at hh
    exact (top_ne_bot : (⊤ : Ideal R) ≠ ⊥) (top_unique hh).symm
  obtain ⟨i, hi⟩ := hex
  let S := Localization.Away (v i)
  let : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors
    S (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hi))
  let M := (Submonoid.powers (v i)).map (C (σ := σ) : R →+* MvPolynomial σ R)
  let : IsLocalization M (MvPolynomial σ S) := MvPolynomial.isLocalization _ _
  let J : Ideal (MvPolynomial σ R) := Ideal.span {homogeneousLinearForm v}
  have hmap : J.map (algebraMap (MvPolynomial σ R) (MvPolynomial σ S)) =
      Ideal.span {homogeneousLinearForm (fun j => algebraMap R S (v j))} := by
    rw [show J = Ideal.span {homogeneousLinearForm v} from rfl, Ideal.map_span,
      Set.image_singleton]
    congr 2
    change MvPolynomial.map (algebraMap R S) (homogeneousLinearForm v) = _
    simp only [homogeneousLinearForm, map_sum, map_mul, map_C, map_X]
  have hprime : (J.map (algebraMap (MvPolynomial σ R) (MvPolynomial σ S))).IsPrime := by
    rw [hmap]
    exact homogeneousLinearForm_isPrime_of_unit _ i
      (IsLocalization.Away.algebraMap_isUnit (S := S) (v i))
  have hcontract : (J.map (algebraMap (MvPolynomial σ R) (MvPolynomial σ S))).comap
      (algebraMap (MvPolynomial σ R) (MvPolynomial σ S)) = J := by
    apply le_antisymm _ Ideal.le_comap_map
    intro p hp
    obtain ⟨m, hm, hmp⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff M (MvPolynomial σ S) J p).mp hp
    obtain ⟨r, ⟨n, rfl⟩, rfl⟩ := hm
    rw [Ideal.mem_span_singleton] at hmp ⊢
    exact homogeneousLinearForm_saturated v hv ((v i)^n) (pow_ne_zero n hi) p hmp
  change J.IsPrime
  rw [← hcontract]
  exact hprime.comap _
theorem universalHyperplane_isDomain (v : σ → R)
    (hv : Ideal.span (Set.range v) = ⊤) :
    IsDomain (MvPolynomial σ R ⧸ Ideal.span {homogeneousLinearForm v}) := by
  let : (Ideal.span {homogeneousLinearForm v} : Ideal (MvPolynomial σ R)).IsPrime :=
    homogeneousLinearForm_isPrime v hv
  infer_instance
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct nonZeroDivisors
theorem flat_tensor_map_injective {R S B C : Type*}
    [CommRing R] [CommRing S] [CommRing B] [CommRing C]
    [Algebra R S] [Algebra R B] [Algebra R C] [Module.Flat R S]
    (f : B →ₐ[R] C) (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id S S) f) := by
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := S) f.toLinearMap hf
theorem flat_baseChange_domain_of_injective {R S B C : Type*}
    [CommRing R] [CommRing S] [CommRing B] [CommRing C]
    [Algebra R S] [Algebra R B] [Algebra R C] [Module.Flat R S]
    (f : B →ₐ[R] C) (hf : Function.Injective f) [IsDomain (S ⊗[R] C)] :
    IsDomain (S ⊗[R] B) :=
  (flat_tensor_map_injective (S := S) f hf).isDomain
    (Algebra.TensorProduct.map (AlgHom.id S S) f).toRingHom
theorem geometricGeneric_domain_of_injective {R F E B C : Type*}
    [CommRing R] [Field F] [Field E] [CommRing B] [CommRing C]
    [Algebra R F] [Algebra F E] [Algebra R B] [Algebra R C] [Module.Flat R F]
    (f : B →ₐ[R] C) (hf : Function.Injective f)
    [IsDomain (E ⊗[F] (F ⊗[R] C))] : IsDomain (E ⊗[F] (F ⊗[R] B)) := by
  let g : F ⊗[R] B →ₐ[F] F ⊗[R] C :=
    Algebra.TensorProduct.map (AlgHom.id F F) f
  exact flat_baseChange_domain_of_injective g (flat_tensor_map_injective f hf)
theorem geometricGeneric_domain_of_nonempty_localization {R F E B : Type*}
    [CommRing R] [Field F] [Field E] [CommRing B] [IsDomain B]
    [Algebra R F] [Algebra F E] [Algebra R B] [Module.Flat R F]
    (s : B) (hs : s ≠ 0)
    [IsDomain (E ⊗[F] (F ⊗[R] Localization.Away s))] :
    IsDomain (E ⊗[F] (F ⊗[R] B)) := by
  apply geometricGeneric_domain_of_injective
    (IsScalarTower.toAlgHom R B (Localization.Away s))
  exact IsLocalization.injective (Localization.Away s)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hs))
end
end MaximalSeshadri.BertiniIntegral
end
end
section -- MOD 37: OAI.AlgebraicGeometry.Seshadri.Bertini.GenericHyperplanes
section
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance incidenceTensorRing {K R F σ : Type*}
    [CommRing K] [CommRing R] [CommRing F] [Algebra K R]
    [Algebra (MvPolynomial σ K) F] (I : Ideal (MvPolynomial σ R)) :
    CommRing (F ⊗[MvPolynomial σ K] (MvPolynomial σ R ⧸ I)) :=
  Algebra.TensorProduct.instCommRing
local instance incidenceTensorAlgebra {K R F σ : Type*}
    [CommRing K] [CommRing R] [CommRing F] [Algebra K R]
    [Algebra (MvPolynomial σ K) F] (I : Ideal (MvPolynomial σ R)) :
    Algebra F (F ⊗[MvPolynomial σ K] (MvPolynomial σ R ⧸ I)) :=
  Algebra.TensorProduct.leftAlgebra
theorem universalHyperplane_geometricGeneric_domain
    {K R F E σ : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    [Fintype σ] [Field F] [Field E]
    [Algebra (MvPolynomial σ K) F] [Algebra F E]
    [Module.Flat (MvPolynomial σ K) F]
    (v : σ → R) (hv : Ideal.span (Set.range v) = ⊤)
    (s : MvPolynomial σ R ⧸ Ideal.span {homogeneousLinearForm v}) (hs : s ≠ 0)
    [IsDomain (E ⊗[F] (F ⊗[MvPolynomial σ K] Localization.Away s))] :
    IsDomain (E ⊗[F] (F ⊗[MvPolynomial σ K]
      (MvPolynomial σ R ⧸ Ideal.span {homogeneousLinearForm v}))) := by
  let : IsDomain (MvPolynomial σ R ⧸ Ideal.span {homogeneousLinearForm v}) :=
    universalHyperplane_isDomain v hv
  exact geometricGeneric_domain_of_nonempty_localization s hs
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped Classical
open scoped nonZeroDivisors
open MvPolynomial
variable {R σ : Type*} [CommRing R] [Fintype σ]
omit [Fintype σ] in
lemma mvC_nonZeroDivisor (a : R) (ha : a ∈ R⁰) : C (σ := σ) a ∈ (MvPolynomial σ R)⁰ := by
  apply mem_nonZeroDivisors_iff_right.mpr
  intro p hp
  ext d
  apply ha.1
  rw [mul_comm] at hp
  have hh := congrArg (fun polynomial : MvPolynomial σ R => polynomial.coeff d) hp
  simpa only [coeff_C_mul, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] using hh
lemma homogeneousLinearForm_regular_of_coefficient (v : σ → R) (i : σ)
    (hi : v i ∈ R⁰) : homogeneousLinearForm v ∈ (MvPolynomial σ R)⁰ := by
  let e := separateLinearVariable (R := R) i
  have hreg : e (homogeneousLinearForm v) ∈
      (Polynomial (MvPolynomial {j : σ // j ≠ i} R))⁰ := by
    apply Polynomial.mem_nonzeroDivisors_of_coeff_mem 1
    rw [separateLinearVariable_coeff_one]
    exact mvC_nonZeroDivisor _ hi
  apply mem_nonZeroDivisors_iff_right.mpr
  intro q hq
  apply e.injective
  rw [map_zero]
  apply hreg.2
  simpa only [map_mul, map_zero] using congrArg e hq
lemma quotient_regular_of_dvd (a b : R)
    (hab : ∀ r : R, a ∣ b * r → a ∣ r) :
    Ideal.Quotient.mk (Ideal.span {a}) b ∈ (R ⧸ Ideal.span {a})⁰ := by
  apply mem_nonZeroDivisors_iff_left.mpr
  intro x hx
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [Ideal.mem_span_singleton]
  apply hab
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
  exact hx
lemma linearForm_coefficient_saturated (a : R) (v : σ → R) (j : σ)
    (hab : ∀ r : R, a ∣ v j * r → a ∣ r)
    (p : MvPolynomial σ R) (hp : C a ∣ homogeneousLinearForm v * p) : C a ∣ p := by
  let I := Ideal.span ({a} : Set R)
  let m : R →+* R ⧸ I := Ideal.Quotient.mk I
  have hm : map m (homogeneousLinearForm v * p) = 0 := by
    obtain ⟨q, hq⟩ := hp
    rw [hq]
    have hma : m a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a)
    simp only [map_mul, map_C, hma, map_zero, zero_mul]
  have hq := homogeneousLinearForm_regular_of_coefficient (fun i => m (v i)) j
    (quotient_regular_of_dvd a (v j) hab)
  have hp0 : map m p = 0 := by
    apply hq.1
    simpa only [homogeneousLinearForm, map_mul, map_sum, map_C, map_X] using hm
  rw [C_dvd_iff_dvd_coeff]
  intro d
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have hh := congrArg (fun polynomial : MvPolynomial σ (R ⧸ I) => polynomial.coeff d) hp0
  simpa only [coeff_map, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] using hh
theorem homogeneousLinearForm_isPrime_of_regularPair [IsDomain R]
    (v : σ → R) (i j : σ) (hji : j ≠ i) (hi : v i ≠ 0)
    (hij : ∀ r : R, v i ∣ v j * r → v i ∣ r) :
    (Ideal.span {homogeneousLinearForm v} : Ideal (MvPolynomial σ R)).IsPrime := by
  let e := separateLinearVariable (R := R) i
  let J : Ideal (MvPolynomial σ R) := Ideal.span {homogeneousLinearForm v}
  have ha : C (σ := {j : σ // j ≠ i}) (v i) ≠ 0 := by simpa using hi
  have hprime : (J.map e.toRingHom).IsPrime := by
    rw [show J = Ideal.span {homogeneousLinearForm v} from rfl,
      Ideal.map_span, Set.image_singleton]
    change (Ideal.span {e (homogeneousLinearForm v)}).IsPrime
    rw [separateLinearVariable_eq]
    apply linear_ideal_isPrime _ _ ha
    intro p hp
    exact linearForm_coefficient_saturated (v i)
      (fun j : {j : σ // j ≠ i} => v j) ⟨j, hji⟩ hij p hp
  have hcon : (J.map e.toRingHom).comap e.toRingHom = J :=
    Ideal.comap_map_of_bijective _ e.bijective
  change J.IsPrime
  rw [← hcon]
  exact hprime.comap _
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
open MvPolynomial
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
variable {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]
public def mvPolynomialMapOver (f : A →ₐ[R] B) : (MvPolynomial σ A) →ₐ[(MvPolynomial σ R)] (MvPolynomial σ B) where
  __ := MvPolynomial.map f.toRingHom
  commutes' p := by
    change MvPolynomial.map f.toRingHom (MvPolynomial.map (algebraMap R A) p) =
      MvPolynomial.map (algebraMap R B) p
    rw [MvPolynomial.map_map]
    have hf : f.toRingHom.comp (algebraMap R A) = algebraMap R B := by
      ext z
      exact f.commutes z
    rw [hf]
@[simp] lemma mvPolynomialMapOver_C (f : A →ₐ[R] B) (a : A) :
    mvPolynomialMapOver (σ := σ) f (C a) = C (f a) := map_C f.toRingHom a
@[simp] lemma mvPolynomialMapOver_X (f : A →ₐ[R] B) (i : σ) :
    mvPolynomialMapOver f (X i) = X i := map_X f.toRingHom i
public def mvPolynomialTensorTo : ((MvPolynomial σ A) ⊗[(MvPolynomial σ R)] (MvPolynomial σ B)) →ₐ[(MvPolynomial σ R)] (MvPolynomial σ (A ⊗[R] B)) :=
  Algebra.TensorProduct.lift (mvPolynomialMapOver Algebra.TensorProduct.includeLeft)
    (mvPolynomialMapOver Algebra.TensorProduct.includeRight) (fun _ _ => Commute.all _ _)
public abbrev mvPolynomialTensorCoeff : (A ⊗[R] B) →ₐ[R] ((MvPolynomial σ A) ⊗[(MvPolynomial σ R)] (MvPolynomial σ B)) :=
  Algebra.TensorProduct.lift
    (((Algebra.TensorProduct.includeLeft : (MvPolynomial σ A) →ₐ[(MvPolynomial σ R)] _).restrictScalars R).comp (IsScalarTower.toAlgHom R A (MvPolynomial σ A)))
    (((Algebra.TensorProduct.includeRight : (MvPolynomial σ B) →ₐ[(MvPolynomial σ R)] _).restrictScalars R).comp (IsScalarTower.toAlgHom R B (MvPolynomial σ B)))
    (fun _ _ => Commute.all _ _)
public def mvPolynomialTensorFrom : (MvPolynomial σ (A ⊗[R] B)) →ₐ[R]
    (MvPolynomial σ A ⊗[MvPolynomial σ R] MvPolynomial σ B) where
  __ := MvPolynomial.eval₂Hom mvPolynomialTensorCoeff.toRingHom
    (fun i => (X i : MvPolynomial σ A) ⊗ₜ[MvPolynomial σ R] (1 : MvPolynomial σ B))
  commutes' r := by
    change MvPolynomial.eval₂Hom mvPolynomialTensorCoeff.toRingHom _
      (C (algebraMap R (A ⊗[R] B) r)) = _
    rw [eval₂Hom_C]
    exact mvPolynomialTensorCoeff.commutes r
lemma mvPolynomialTensorTo_left (p : (MvPolynomial σ A)) :
    mvPolynomialTensorTo (p ⊗ₜ[(MvPolynomial σ R)] (1 : (MvPolynomial σ B))) =
      mvPolynomialMapOver (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B) p := by
  simp [mvPolynomialTensorTo]
lemma mvPolynomialTensorTo_right (p : (MvPolynomial σ B)) :
    mvPolynomialTensorTo ((1 : (MvPolynomial σ A)) ⊗ₜ[(MvPolynomial σ R)] p) =
      mvPolynomialMapOver (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B) p := by
  simp [mvPolynomialTensorTo]
@[simp] lemma mvPolynomialTensorFrom_C_tmul (a : A) (b : B) :
    mvPolynomialTensorFrom (C (a ⊗ₜ[R] b)) = (C a) ⊗ₜ[(MvPolynomial σ R)] (C b) := by
  simp [mvPolynomialTensorFrom, mvPolynomialTensorCoeff]
@[simp] lemma mvPolynomialTensorFrom_X (i : σ) :
    mvPolynomialTensorFrom (R := R) (A := A) (B := B) (X i) =
      (X i : MvPolynomial σ A) ⊗ₜ[MvPolynomial σ R] (1 : MvPolynomial σ B) := by
  simp [mvPolynomialTensorFrom]
lemma mvPolynomialTensorTo_tmul (p : MvPolynomial σ A) (q : MvPolynomial σ B) :
    mvPolynomialTensorTo (R := R) (p ⊗ₜ[MvPolynomial σ R] q) =
      mvPolynomialMapOver (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B) p *
      mvPolynomialMapOver (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B) q :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _
lemma mvPolynomialTensorFrom_left :
    mvPolynomialTensorFrom.comp ((mvPolynomialMapOver
      (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B)).restrictScalars R) =
      (Algebra.TensorProduct.includeLeft : (MvPolynomial σ A) →ₐ[(MvPolynomial σ R)] (MvPolynomial σ A) ⊗[(MvPolynomial σ R)] (MvPolynomial σ B)).restrictScalars R := by
  apply MvPolynomial.algHom_ext'
  · apply AlgHom.ext
    intro a
    change mvPolynomialTensorFrom
      (mvPolynomialMapOver Algebra.TensorProduct.includeLeft (C a)) =
      (C a) ⊗ₜ[MvPolynomial σ R] (1 : MvPolynomial σ B)
    rw [mvPolynomialMapOver_C]
    change mvPolynomialTensorFrom (C (a ⊗ₜ[R] (1 : B))) = _
    simp
  · intro i
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, mvPolynomialMapOver_X]
    change mvPolynomialTensorFrom (X i) = X i ⊗ₜ[(MvPolynomial σ R)] (1 : (MvPolynomial σ B))
    simp [mvPolynomialTensorFrom]
lemma mvPolynomialTensorFrom_right :
    mvPolynomialTensorFrom.comp ((mvPolynomialMapOver
      (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B)).restrictScalars R) =
      (Algebra.TensorProduct.includeRight : (MvPolynomial σ B) →ₐ[(MvPolynomial σ R)] (MvPolynomial σ A) ⊗[(MvPolynomial σ R)] (MvPolynomial σ B)).restrictScalars R := by
  apply MvPolynomial.algHom_ext'
  · apply AlgHom.ext
    intro b
    change mvPolynomialTensorFrom
      (mvPolynomialMapOver Algebra.TensorProduct.includeRight (C b)) =
      (1 : MvPolynomial σ A) ⊗ₜ[MvPolynomial σ R] (C b)
    rw [mvPolynomialMapOver_C]
    change mvPolynomialTensorFrom (C ((1 : A) ⊗ₜ[R] b)) = _
    simp
  · intro i
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, mvPolynomialMapOver_X]
    change mvPolynomialTensorFrom (X i) = (1 : (MvPolynomial σ A)) ⊗ₜ[(MvPolynomial σ R)] (X i)
    rw [show mvPolynomialTensorFrom (X i) = (X i : (MvPolynomial σ A)) ⊗ₜ[(MvPolynomial σ R)] (1 : (MvPolynomial σ B)) by
      simp [mvPolynomialTensorFrom]]
    have h := Algebra.TensorProduct.algebraMap_apply'
      (R := (MvPolynomial σ R)) (A := (MvPolynomial σ A)) (B := (MvPolynomial σ B)) (X i)
    simpa using h
lemma mvPolynomialTensorFrom_to :
    mvPolynomialTensorFrom.comp (mvPolynomialTensorTo.restrictScalars R) =
      AlgHom.id R ((MvPolynomial σ A) ⊗[(MvPolynomial σ R)] (MvPolynomial σ B)) := by
  apply AlgHom.ext
  intro t
  change mvPolynomialTensorFrom (mvPolynomialTensorTo t) = t
  induction t using TensorProduct.induction_on with
  | zero => first | exact Submodule.zero_mem _ | simp [map_zero] | simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul p q =>
    rw [mvPolynomialTensorTo_tmul, map_mul]
    have hl := DFunLike.congr_fun (mvPolynomialTensorFrom_left (R := R) (A := A) (B := B)) p
    have hr := DFunLike.congr_fun (mvPolynomialTensorFrom_right (R := R) (A := A) (B := B)) q
    change mvPolynomialTensorFrom (mvPolynomialMapOver Algebra.TensorProduct.includeLeft p) =
      p ⊗ₜ[(MvPolynomial σ R)] (1 : (MvPolynomial σ B)) at hl
    change mvPolynomialTensorFrom (mvPolynomialMapOver Algebra.TensorProduct.includeRight q) =
      (1 : (MvPolynomial σ A)) ⊗ₜ[(MvPolynomial σ R)] q at hr
    rw [hl, hr]
    simp
lemma mvPolynomialTensorTo_from :
    (mvPolynomialTensorTo.restrictScalars R).comp mvPolynomialTensorFrom =
      AlgHom.id R (MvPolynomial σ (A ⊗[R] B)) := by
  apply MvPolynomial.algHom_ext'
  · apply AlgHom.ext
    intro t
    change mvPolynomialTensorTo (mvPolynomialTensorFrom (C t)) = C t
    induction t using TensorProduct.induction_on with
    | zero => first | exact Submodule.zero_mem _ | simp [map_zero] | simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      rw [mvPolynomialTensorFrom_C_tmul]
      rw [mvPolynomialTensorTo, Algebra.TensorProduct.lift_tmul]
      rw [mvPolynomialMapOver_C, mvPolynomialMapOver_C, ← C_mul]
      change C ((a ⊗ₜ[R] (1 : B)) * ((1 : A) ⊗ₜ[R] b)) = C (a ⊗ₜ[R] b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · intro i
    change mvPolynomialTensorTo (R := R) (A := A) (B := B)
      (mvPolynomialTensorFrom (R := R) (A := A) (B := B) (X i)) = X i
    rw [mvPolynomialTensorFrom_X, mvPolynomialTensorTo_left, mvPolynomialMapOver_X]
public def mvPolynomialTensorEquiv : ((MvPolynomial σ A) ⊗[(MvPolynomial σ R)] (MvPolynomial σ B)) ≃ₐ[R] (MvPolynomial σ (A ⊗[R] B)) :=
  AlgEquiv.ofAlgHom (mvPolynomialTensorTo.restrictScalars R) mvPolynomialTensorFrom
    mvPolynomialTensorTo_from mvPolynomialTensorFrom_to
@[simp] lemma mvPolynomialTensorEquiv_left (p : (MvPolynomial σ A)) :
    mvPolynomialTensorEquiv (p ⊗ₜ[(MvPolynomial σ R)] (1 : (MvPolynomial σ B))) =
      mvPolynomialMapOver (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B) p :=
  mvPolynomialTensorTo_left p
@[simp] lemma mvPolynomialTensorEquiv_right (p : (MvPolynomial σ B)) :
    mvPolynomialTensorEquiv ((1 : (MvPolynomial σ A)) ⊗ₜ[(MvPolynomial σ R)] p) =
      mvPolynomialMapOver (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B) p :=
  mvPolynomialTensorTo_right p
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
open Polynomial
theorem tensor_polynomial_relation {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra R[X] A] [IsScalarTower R R[X] A] :
    Nonempty (((A ⊗[R] A) ⧸ Ideal.span
      {algebraMap R[X] A X ⊗ₜ[R] (1 : A) - (1 : A) ⊗ₜ[R] algebraMap R[X] A X})
        ≃ₐ[R] (A ⊗[R[X]] A)) := by
  let a := algebraMap R[X] A X
  let T := A ⊗[R] A
  let D := A ⊗[R[X]] A
  let I : Ideal T := Ideal.span {a ⊗ₜ[R] (1 : A) - (1 : A) ⊗ₜ[R] a}
  let Q := T ⧸ I
  let q : T →ₐ[R] Q := Ideal.Quotient.mkₐ R I
  let l : A →ₐ[R] Q := q.comp Algebra.TensorProduct.includeLeft
  let r : A →ₐ[R] Q := q.comp Algebra.TensorProduct.includeRight
  have he : l a = r a := by
    apply sub_eq_zero.mp
    change q (a ⊗ₜ[R] 1) - q (1 ⊗ₜ[R] a) = 0
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hp : l.toRingHom.comp (algebraMap R[X] A) =
      r.toRingHom.comp (algebraMap R[X] A) := by
    apply Polynomial.ringHom_ext
    · intro z
      change l (algebraMap R[X] A (C z)) = r (algebraMap R[X] A (C z))
      change l (algebraMap R[X] A (algebraMap R R[X] z)) =
        r (algebraMap R[X] A (algebraMap R R[X] z))
      rw [← IsScalarTower.algebraMap_apply]
      rw [l.commutes, r.commutes]
    · exact he
  let lp : A →ₐ[R[X]] Q := ⟨l.toRingHom, fun _ => rfl⟩
  let rp : A →ₐ[R[X]] Q := ⟨r.toRingHom, fun z => (DFunLike.congr_fun hp z).symm⟩
  let g : D →ₐ[R] Q := (Algebra.TensorProduct.lift lp rp
    (fun _ _ => Commute.all _ _)).restrictScalars R
  let dl : A →ₐ[R] D := (Algebra.TensorProduct.includeLeft : A →ₐ[R[X]] D).restrictScalars R
  let dr : A →ₐ[R] D := (Algebra.TensorProduct.includeRight : A →ₐ[R[X]] D).restrictScalars R
  let f : T →ₐ[R] D := Algebra.TensorProduct.lift dl dr (fun _ _ => Commute.all _ _)
  have hft (x y : A) : f (x ⊗ₜ[R] y) = x ⊗ₜ[R[X]] y := by
    change (x ⊗ₜ[R[X]] (1 : A)) * ((1 : A) ⊗ₜ[R[X]] y) = _
    simp
  have hgt (x y : A) : g (x ⊗ₜ[R[X]] y) = q (x ⊗ₜ[R] y) := by
    change q (x ⊗ₜ[R] (1 : A)) * q ((1 : A) ⊗ₜ[R] y) = _
    rw [← map_mul]
    apply congrArg q
    change (x ⊗ₜ[R] (1 : A)) * ((1 : A) ⊗ₜ[R] y) = x ⊗ₜ[R] y
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hf : I ≤ RingHom.ker f := by
    rw [Ideal.span_le]
    rintro z rfl
    change f (a ⊗ₜ[R] 1 - 1 ⊗ₜ[R] a) = 0
    rw [map_sub, hft, hft]
    apply sub_eq_zero.mpr
    change (algebraMap R[X] A X) ⊗ₜ[R[X]] (1 : A) =
      (1 : A) ⊗ₜ[R[X]] (algebraMap R[X] A X)
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  let fq : Q →ₐ[R] D := Ideal.Quotient.liftₐ I f hf
  have hfq (t : T) : fq (q t) = f t := rfl
  have hgf : g.comp fq = AlgHom.id R Q := by
    apply Ideal.Quotient.algHom_ext
    apply AlgHom.ext
    intro t
    change g (fq (q t)) = q t
    rw [hfq]
    induction t using TensorProduct.induction_on with
    | zero => first | exact Submodule.zero_mem _ | simp [map_zero] | simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rw [hft, hgt]
  have hfg : fq.comp g = AlgHom.id R D := by
    apply AlgHom.ext
    intro t
    change fq (g t) = t
    induction t using TensorProduct.induction_on with
    | zero => first | exact Submodule.zero_mem _ | simp [map_zero] | simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rw [hgt, hfq, hft]
  exact ⟨AlgEquiv.ofAlgHom fq g hfg hgf⟩
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
open scoped Classical
theorem hyperplaneFamily_double_isDomain {K A σ : Type*} [Field K]
    [CommRing A] [Algebra K A] [Fintype σ] [IsDomain (A ⊗[K] A)]
    [Algebra (Polynomial (MvPolynomial σ K)) (MvPolynomial σ A)]
    [IsScalarTower (MvPolynomial σ K) (Polynomial (MvPolynomial σ K)) (MvPolynomial σ A)]
    (v : σ → A)
    (heq : algebraMap (Polynomial (MvPolynomial σ K)) (MvPolynomial σ A) Polynomial.X =
      homogeneousLinearForm v)
    (i j : σ) (hji : j ≠ i)
    (hi : v i ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v i ≠ 0)
    (hij : ∀ r : A ⊗[K] A,
      (v i ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v i) ∣
        (v j ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v j) * r →
      (v i ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v i) ∣ r) :
    IsDomain (MvPolynomial σ A ⊗[Polynomial (MvPolynomial σ K)] MvPolynomial σ A) := by
  let T := MvPolynomial σ A ⊗[MvPolynomial σ K] MvPolynomial σ A
  let w : T := homogeneousLinearForm v ⊗ₜ[MvPolynomial σ K] (1 : MvPolynomial σ A) -
    (1 : MvPolynomial σ A) ⊗ₜ[MvPolynomial σ K] homogeneousLinearForm v
  let I : Ideal T := Ideal.span {w}
  let d : σ → A ⊗[K] A := fun t => v t ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v t
  let J : Ideal (MvPolynomial σ (A ⊗[K] A)) := Ideal.span {homogeneousLinearForm d}
  let e := mvPolynomialTensorEquiv (R := K) (A := A) (B := A) (σ := σ)
  have hw : e w = homogeneousLinearForm d := by
    simp only [e, w, map_sub, mvPolynomialTensorEquiv_left, mvPolynomialTensorEquiv_right,
      homogeneousLinearForm, map_sum, map_mul, mvPolynomialMapOver_C, mvPolynomialMapOver_X,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    dsimp only [d]
    rw [map_sub]
    ring
  have hmap : I.map e.toRingHom = J := by
    change (Ideal.span {w}).map e.toRingHom = J
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {e w} = Ideal.span {homogeneousLinearForm d}
    rw [hw]
  have hJ : J.IsPrime := homogeneousLinearForm_isPrime_of_regularPair d i j hji hi hij
  have hI : I.IsPrime := by
    have hh := hJ.comap e.toRingHom
    rw [← hmap] at hh
    have hc := I.comap_map_of_bijective e.toRingHom e.bijective
    rw [hc] at hh
    exact hh
  let : I.IsPrime := hI
  let : IsDomain (T ⧸ I) := Ideal.Quotient.isDomain I
  obtain ⟨f⟩ := tensor_polynomial_relation (R := MvPolynomial σ K) (A := MvPolynomial σ A)
  rw [heq] at f
  exact f.symm.injective.isDomain f.symm.toRingHom
end
end MaximalSeshadri.BertiniIntegral
noncomputable section
end
end
end
section -- MOD 38: OAI.AlgebraicGeometry.Seshadri.Bertini.Derivations
section
noncomputable section
namespace MaximalSeshadri.BertiniIntegral
open Polynomial
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
open scoped Classical
open scoped Classical
theorem aeval_injective_of_derivation {R A : Type*}
    [CommRing R] [IsDomain R] [CharZero R]
    [CommRing A] [IsDomain A] [Algebra R A]
    (hRA : Function.Injective (algebraMap R A))
    (D : Derivation R A A) (x : A) (hx : D x ≠ 0) :
    Function.Injective (Polynomial.aeval x : R[X] →ₐ[R] A) := by
  apply (injective_iff_map_eq_zero (Polynomial.aeval x : R[X] →ₐ[R] A)).mpr
  intro p
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    intro hp
    by_cases h0 : p.natDegree = 0
    · have he := Polynomial.eq_C_of_natDegree_eq_zero h0
      rw [he, Polynomial.aeval_C] at hp
      have hc : p.coeff 0 = 0 := hRA (hp.trans (map_zero (algebraMap R A)).symm)
      rw [he, hc, Polynomial.C_0]
    · have hd : Polynomial.aeval x p.derivative = 0 := by
        have hd := congrArg D hp
        rw [D.map_zero, D.map_aeval] at hd
        change Polynomial.aeval x p.derivative * D x = 0 at hd
        exact (mul_eq_zero.mp hd).resolve_right hx
      have hdz : p.derivative = 0 := ih p.derivative.natDegree
        (hn ▸ Polynomial.natDegree_derivative_lt h0) p.derivative rfl hd
      exact (h0 (Polynomial.derivative_eq_zero.mp hdz)).elim
public def mvCoeffDerivation {K A σ : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (D : Derivation K A A) : Derivation K (MvPolynomial σ A) (MvPolynomial σ A) where
  toFun := AddMonoidAlgebra.map D.toLinearMap.toAddMonoidHom
  map_add' p q := by ext m; simp
  map_smul' k p := by ext m; simp
  map_one_eq_zero' := by
    ext m
    simp [MvPolynomial.coeff_one, apply_ite D]
  leibniz' p q := by
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq =>
      simp only [add_mul, map_add, add_smul, smul_add, hp, hq]
      abel
    | monomial m a =>
      induction q using MvPolynomial.induction_on' with
      | add p q hp hq =>
        simp only [mul_add, map_add, add_smul, smul_add, hp, hq]
        abel
      | monomial n b =>
        have hm (u : σ →₀ ℕ) (c : A) :
            AddMonoidAlgebra.map D.toLinearMap.toAddMonoidHom (MvPolynomial.monomial u c) =
              MvPolynomial.monomial u (D c) := by
          ext t
          simp [MvPolynomial.coeff_monomial, apply_ite D]
        change AddMonoidAlgebra.map D.toLinearMap.toAddMonoidHom
            (MvPolynomial.monomial m a * MvPolynomial.monomial n b) =
          MvPolynomial.monomial m a *
            AddMonoidAlgebra.map D.toLinearMap.toAddMonoidHom (MvPolynomial.monomial n b) +
          MvPolynomial.monomial n b *
            AddMonoidAlgebra.map D.toLinearMap.toAddMonoidHom (MvPolynomial.monomial m a)
        rw [MvPolynomial.monomial_mul, hm, hm, hm, D.leibniz]
        simp only [smul_eq_mul, map_add, MvPolynomial.monomial_mul, add_comm n m]
@[simp] theorem mvCoeffDerivation_coeff {K A σ : Type*} [CommRing K] [CommRing A]
    [Algebra K A] (D : Derivation K A A) (p : MvPolynomial σ A) (m) :
    (mvCoeffDerivation D p).coeff m = D (p.coeff m) := rfl
@[simp] theorem mvCoeffDerivation_C {K A σ : Type*} [CommRing K] [CommRing A]
    [Algebra K A] (D : Derivation K A A) (a : A) :
    mvCoeffDerivation (σ := σ) D (MvPolynomial.C a) = MvPolynomial.C (D a) := by
  ext m
  simp [MvPolynomial.coeff_C, apply_ite D]
@[simp] theorem mvCoeffDerivation_X {K A σ : Type*} [CommRing K] [CommRing A]
    [Algebra K A] (D : Derivation K A A) (i : σ) :
    mvCoeffDerivation D (MvPolynomial.X i) = 0 := by
  ext m
  simp [MvPolynomial.coeff_X, apply_ite D]
@[simp] theorem mvCoeffDerivation_algebraMap {K A σ : Type*}
    [CommRing K] [CommRing A] [Algebra K A] (D : Derivation K A A)
    (p : MvPolynomial σ K) :
    mvCoeffDerivation D (algebraMap (MvPolynomial σ K) (MvPolynomial σ A) p) = 0 := by
  ext m
  simp [MvPolynomial.coeff_map]
public def mvParameterDerivation {K A σ : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (D : Derivation K A A) :
    Derivation (MvPolynomial σ K) (MvPolynomial σ A) (MvPolynomial σ A) where
  toFun := mvCoeffDerivation D
  map_add' := map_add (mvCoeffDerivation D)
  map_smul' r p := by
    rw [Algebra.smul_def, (mvCoeffDerivation D).leibniz,
      mvCoeffDerivation_algebraMap, smul_zero, add_zero, Algebra.smul_def]
    rfl
  map_one_eq_zero' := (mvCoeffDerivation D).map_one_eq_zero
  leibniz' := (mvCoeffDerivation D).leibniz
theorem hyperplane_aeval_injective {K A σ : Type*} [Field K] [CharZero K]
    [CommRing A] [IsDomain A] [Algebra K A] [Fintype σ]
    (v : σ → A) (D : Derivation K A A) (i : σ) (hi : D (v i) ≠ 0) :
    Function.Injective (Polynomial.aeval (∑ j, MvPolynomial.C (v j) * MvPolynomial.X j) :
      (MvPolynomial σ K)[X] →ₐ[MvPolynomial σ K] MvPolynomial σ A) := by
  have hinj : Function.Injective
      (algebraMap (MvPolynomial σ K) (MvPolynomial σ A)) := by
    exact MvPolynomial.map_injective (algebraMap K A) (algebraMap K A).injective
  apply aeval_injective_of_derivation hinj (mvParameterDerivation D)
  have he : mvParameterDerivation D (∑ j, MvPolynomial.C (v j) * MvPolynomial.X j) =
      ∑ j, MvPolynomial.C (D (v j)) * MvPolynomial.X j := by
    change (mvCoeffDerivation (σ := σ) D)
      (∑ j, MvPolynomial.C (v j) * MvPolynomial.X j) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [(mvCoeffDerivation D).leibniz, mvCoeffDerivation_C, mvCoeffDerivation_X]
    change MvPolynomial.C (v j) * 0 + MvPolynomial.X j * MvPolynomial.C (D (v j)) =
      MvPolynomial.C (D (v j)) * MvPolynomial.X j
    rw [mul_zero, zero_add, mul_comm]
  rw [he]
  intro hz
  have hh := congrArg (MvPolynomial.eval (fun j => if j = i then (1 : A) else 0)) hz
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    map_zero] at hh
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hh
  exact hi hh
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
theorem genericFiber_isDomain {P B : Type*} [CommRing P] [IsDomain P]
    [CommRing B] [IsDomain B] [Algebra P B]
    (h : Function.Injective (algebraMap P B)) :
    IsDomain (FractionRing P ⊗[P] B) := by
  let : Algebra B (FractionRing P ⊗[P] B) := Algebra.TensorProduct.rightAlgebra
  apply IsLocalization.isDomain_of_le_nonZeroDivisors (M :=
    Algebra.algebraMapSubmonoid B (nonZeroDivisors P))
  rintro z ⟨a, ha, rfl⟩
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro hz
  exact (mem_nonZeroDivisors_iff_ne_zero.mp ha) (h (by simpa using hz))
public def doubledBaseChangeEquiv {P F B : Type*} [CommRing P] [CommRing F]
    [CommRing B] [Algebra P F] [Algebra P B] :
    ((F ⊗[P] B) ⊗[F] (F ⊗[P] B)) ≃ₐ[F] F ⊗[P] (B ⊗[P] B) :=
  (Algebra.TensorProduct.tensorTensorTensorComm P P F F F B F B).trans
    (Algebra.TensorProduct.congr (Algebra.TensorProduct.lid F F) (AlgEquiv.refl :
      (B ⊗[P] B) ≃ₐ[P] B ⊗[P] B))
theorem doubledGenericFiber_isDomain {P B : Type*} [CommRing P] [IsDomain P]
    [CommRing B] [IsDomain B] [Algebra P B]
    (h : Function.Injective (algebraMap P B)) [IsDomain (B ⊗[P] B)] :
    IsDomain ((FractionRing P ⊗[P] B) ⊗[FractionRing P] (FractionRing P ⊗[P] B)) := by
  have hP : Function.Injective (algebraMap P (B ⊗[P] B)) := by
    intro x y hxy
    apply h
    simpa only [AlgHom.commutes] using congrArg (Algebra.TensorProduct.lmul' P (S := B)) hxy
  let : IsDomain (FractionRing P ⊗[P] (B ⊗[P] B)) := genericFiber_isDomain hP
  let e := doubledBaseChangeEquiv (P := P) (F := FractionRing P) (B := B)
  exact e.injective.isDomain e.toRingHom
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
theorem finiteType_rationalPoint {K A : Type} [Field K] [IsAlgClosed K]
    [CommRing A] [Nontrivial A] [Algebra K A] [Algebra.FiniteType K A] :
    Nonempty (A →ₐ[K] K) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let : m.IsMaximal := hm
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  let : Module.Finite K (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  exact ⟨(IsAlgClosed.lift : (A ⧸ m) →ₐ[K] K).comp (Ideal.Quotient.mkₐ K m)⟩
theorem finiteType_point_nonvanishing {K A : Type} [Field K] [IsAlgClosed K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    (a : A) (ha : a ≠ 0) : ∃ f : A →ₐ[K] K, f a ≠ 0 := by
  let C := Localization.Away a
  have hs : Submonoid.powers a ≤ nonZeroDivisors A := by
    rintro x ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n ha)
  let : IsDomain C := IsLocalization.isDomain_localization hs
  obtain ⟨φ⟩ := finiteType_rationalPoint (K := K) (A := C)
  let j : A →ₐ[K] C := IsScalarTower.toAlgHom K A C
  refine ⟨φ.comp j, ?_⟩
  exact ((IsLocalization.map_units C (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a)).map
    φ.toMonoidHom).ne_zero
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri
noncomputable section
open scoped TensorProduct
variable {F A B : Type} [Field F] [CommRing A] [CommRing B]
  [Algebra F A] [Algebra F B]
public def tensorSpecialize (φ : A →ₐ[F] F) : A ⊗[F] B →ₐ[F] B :=
  (Algebra.TensorProduct.lid F B).toAlgHom.comp
    (Algebra.TensorProduct.map φ (AlgHom.id F B))
lemma tensorSpecialize_repr {ι : Type} (b : Module.Basis ι F B)
    (φ : A →ₐ[F] F) (z : A ⊗[F] B) (i : ι) :
    b.repr (tensorSpecialize φ z) i = φ ((b.baseChange A).repr z i) := by
  induction z using TensorProduct.induction_on with
  | zero => first | exact Submodule.zero_mem _ | simp [map_zero] | simp
  | tmul x y => simp [tensorSpecialize, Module.Basis.baseChange_repr_tmul, map_smul, mul_comm]
  | add x y hx hy => simp_all
theorem tensorProduct_isDomain [IsAlgClosed F]
    [IsDomain A] [IsDomain B] [Algebra.FiniteType F A] : IsDomain (A ⊗[F] B) := by
  classical
  let b := Module.Basis.ofVectorSpace F B
  have hex (z : A ⊗[F] B) (hz : z ≠ 0) :
      ∃ i, (b.baseChange A).repr z i ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    apply (b.baseChange A).repr.injective
    ext i
    simpa using h i
  let : Nontrivial (A ⊗[F] B) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain F A B
      (algebraMap F A).injective (algebraMap F B).injective
  let : NoZeroDivisors (A ⊗[F] B) := ⟨fun {x y} hxy => by
    by_contra h
    push Not at h
    obtain ⟨i, hi⟩ := hex x h.1
    obtain ⟨j, hj⟩ := hex y h.2
    obtain ⟨ψ, hψ⟩ := BertiniIntegral.finiteType_point_nonvanishing (K := F)
      ((b.baseChange A).repr x i * (b.baseChange A).repr y j) (mul_ne_zero hi hj)
    rw [map_mul, mul_ne_zero_iff] at hψ
    have hx : tensorSpecialize (B := B) ψ x ≠ 0 := by
      intro heq
      have := tensorSpecialize_repr b ψ x i
      rw [heq, map_zero, Finsupp.zero_apply] at this
      exact hψ.1 this.symm
    have hy : tensorSpecialize (B := B) ψ y ≠ 0 := by
      intro heq
      have := tensorSpecialize_repr b ψ y j
      rw [heq, map_zero, Finsupp.zero_apply] at this
      exact hψ.2 this.symm
    have := congrArg (tensorSpecialize (B := B) ψ) hxy
    simp only [map_mul, map_zero, mul_eq_zero, hx, hy, or_self] at this⟩
  exact NoZeroDivisors.to_isDomain _
end
end MaximalSeshadri
end
end
end
section -- MOD 39: OAI.AlgebraicGeometry.Seshadri.Bertini.GeometricDomains
section
noncomputable section
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
open Polynomial
lemma finite_self_tensor_dimension_one {K L : Type*} [Field K] [Field L]
    [Algebra K L] [Module.Finite K L] [IsDomain (L ⊗[K] L)] :
    Module.finrank K L = 1 := by
  let : Field (L ⊗[K] L) :=
    (isField_of_isIntegral_of_isField' (R := L) (S := L ⊗[K] L) (Field.toIsField L)).toField
  let μ : L ⊗[K] L →ₐ[L] L := Algebra.TensorProduct.lmul'' K
  have hi : Function.Injective μ := μ.injective
  have hs : Function.Surjective μ := by
    intro x
    exact ⟨x ⊗ₜ[K] 1, by simp [μ, Algebra.TensorProduct.lmul'',
      Algebra.TensorProduct.algHomOfLinearMapTensorProduct_apply]⟩
  let e := LinearEquiv.ofBijective μ.toLinearMap ⟨hi, hs⟩
  have he := e.finrank_eq
  simpa only [Module.finrank_baseChange, Module.finrank_self] using he
theorem relative_algebraic_closure_of_self_tensor_domain
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsDomain (F ⊗[K] F)]
    (x : F) (hx : IsAlgebraic K x) : ∃ c : K, algebraMap K F c = x := by
  let L := IntermediateField.adjoin K ({x} : Set F)
  let : Module.Finite K L := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  let ι : L →ₐ[K] F := L.val
  let ψ : L ⊗[K] L →ₐ[K] F ⊗[K] F := Algebra.TensorProduct.map ι ι
  have hi : Function.Injective ψ := by
    exact TensorProduct.map_injective_of_flat_flat ι.toLinearMap ι.toLinearMap
      ι.injective ι.injective
  let : IsDomain (L ⊗[K] L) := hi.isDomain ψ.toRingHom
  have hd : Module.finrank K L = 1 := finite_self_tensor_dimension_one
  let y : L := ⟨x, IntermediateField.subset_adjoin K _ (Set.mem_singleton x)⟩
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hd (one_ne_zero : (1 : L) ≠ 0) y
  refine ⟨c, ?_⟩
  have h := congrArg (fun z : L => (z : F)) hc
  simpa [Algebra.smul_def, y] using h
lemma monic_factor_descends {K F : Type*} [Field K] [Field F] [Algebra K F]
    (hclosed : ∀ x : F, IsAlgebraic K x → ∃ c : K, algebraMap K F c = x)
    (p : K[X]) (q : F[X]) (hp : p.Monic) (hq : q.Monic)
    (hd : q ∣ p.map (algebraMap K F)) :
    ∃ q₀ : K[X], q₀.map (algebraMap K F) = q := by
  apply (Polynomial.mem_lifts q).mp
  apply (Polynomial.lifts_iff_coeff_lifts q).mpr
  intro n
  exact hclosed (q.coeff n) (Polynomial.isIntegral_coeff_of_dvd p q hp hq hd n).isAlgebraic
theorem irreducible_map_of_relative_closure {K F : Type*} [Field K] [Field F]
    [Algebra K F]
    (hclosed : ∀ x : F, IsAlgebraic K x → ∃ c : K, algebraMap K F c = x)
    (p : K[X]) (hp : p.Monic) (hi : Irreducible p) :
    Irreducible (p.map (algebraMap K F)) := by
  apply ((hp.map (algebraMap K F)).irreducible_iff_natDegree).mpr
  have hinj := Polynomial.map_injective (algebraMap K F) (algebraMap K F).injective
  refine ⟨?_, ?_⟩
  · intro he
    apply hi.ne_one
    apply hinj
    simpa using he
  · intro f g hf hg hfg
    obtain ⟨f₀, rfl⟩ := monic_factor_descends hclosed p f hp hf ⟨g, hfg.symm⟩
    obtain ⟨g₀, rfl⟩ := monic_factor_descends hclosed p g hp hg
      ⟨f₀.map (algebraMap K F), by rw [mul_comm]; exact hfg.symm⟩
    have he : f₀ * g₀ = p := hinj (by simpa using hfg)
    obtain hfu | hgu := hi.isUnit_or_isUnit he.symm
    · left
      exact natDegree_eq_zero_of_isUnit (hfu.map (Polynomial.mapRingHom (algebraMap K F)))
    · right
      exact natDegree_eq_zero_of_isUnit (hgu.map (Polynomial.mapRingHom (algebraMap K F)))
public def rootBaseChangeEquiv {K F : Type*} [Field K] [Field F] [Algebra K F]
    (p : K[X]) : F ⊗[K] AdjoinRoot p ≃ₐ[F] AdjoinRoot (p.map (algebraMap K F)) := by
  let p' : (F ⊗[K] K)[X] := p.map Algebra.TensorProduct.includeRight.toRingHom
  refine (AdjoinRoot.tensorAlgEquiv p p' rfl).trans
    (AdjoinRoot.mapAlgEquiv (Algebra.TensorProduct.rid K F F) p'
      (p.map (algebraMap K F)) ?_)
  apply Associated.of_eq
  dsimp [p']
  rw [Polynomial.map_map]
  congr 1
  ext x
  simp [Algebra.smul_def]
theorem finite_separable_tensor_isDomain {K F E : Type*}
    [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E] [IsDomain (F ⊗[K] F)] :
    IsDomain (F ⊗[K] E) := by
  let pb := Field.powerBasisOfFiniteOfSeparable K E
  let p := minpoly K pb.gen
  have hp : p.Monic := minpoly.monic pb.isIntegral_gen
  have hi : Irreducible p := minpoly.irreducible pb.isIntegral_gen
  have hm : Irreducible (p.map (algebraMap K F)) :=
    irreducible_map_of_relative_closure
      relative_algebraic_closure_of_self_tensor_domain p hp hi
  let : IsDomain (AdjoinRoot (p.map (algebraMap K F))) :=
    AdjoinRoot.isDomain_of_prime hm.prime
  let e : AdjoinRoot p ≃ₐ[K] E := AdjoinRoot.equiv' p pb
    (by simp [p, Polynomial.aeval_def, AdjoinRoot.algebraMap_eq]
      ) (minpoly.aeval K pb.gen)
  let e' : F ⊗[K] E ≃ₐ[F] AdjoinRoot (p.map (algebraMap K F)) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[F] F) e.symm).trans (rootBaseChangeEquiv p)
  exact e'.injective.isDomain e'.toRingHom
lemma tensor_sum_in_intermediate_range {K F E : Type*}
    [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
    (L : IntermediateField K E) (s : Finset (F × E))
    (hs : ∀ q ∈ s, q.2 ∈ L) :
    (∑ q ∈ s, q.1 ⊗ₜ[K] q.2) ∈
      (Algebra.TensorProduct.map (AlgHom.id K F) L.val).range := by
  apply Subalgebra.sum_mem
  intro q hq
  exact ⟨q.1 ⊗ₜ[K] (⟨q.2, hs q hq⟩ : L), rfl⟩
theorem separable_tensor_isDomain {K F E : Type*}
    [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
    [Algebra.IsSeparable K E] [IsDomain (F ⊗[K] F)] :
    IsDomain (F ⊗[K] E) := by
  classical
  let : Nontrivial (F ⊗[K] E) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain K F E
      (algebraMap K F).injective (algebraMap K E).injective
  let : NoZeroDivisors (F ⊗[K] E) := ⟨fun {x y} hxy => by
    obtain ⟨s, hx⟩ := TensorProduct.exists_finset x
    obtain ⟨t, hy⟩ := TensorProduct.exists_finset y
    let u : Finset E := (s ∪ t).image Prod.snd
    let L := IntermediateField.adjoin K (u : Set E)
    let : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin
      (fun z _ => Algebra.IsSeparable.isIntegral K z)
    let : Algebra.IsSeparable K L := Algebra.IsSeparable.of_algHom K E L.val
    let : IsDomain (F ⊗[K] L) := finite_separable_tensor_isDomain
    let ψ : F ⊗[K] L →ₐ[K] F ⊗[K] E :=
      Algebra.TensorProduct.map (AlgHom.id K F) L.val
    have hi : Function.Injective ψ :=
      TensorProduct.map_injective_of_flat_flat (AlgHom.id K F).toLinearMap
        L.val.toLinearMap Function.injective_id L.val.injective
    have hs : ∀ q ∈ s, q.2 ∈ L := by
      intro q hq
      apply IntermediateField.subset_adjoin
      exact Finset.mem_image.mpr ⟨q, Finset.mem_union_left _ hq, rfl⟩
    have ht : ∀ q ∈ t, q.2 ∈ L := by
      intro q hq
      apply IntermediateField.subset_adjoin
      exact Finset.mem_image.mpr ⟨q, Finset.mem_union_right _ hq, rfl⟩
    obtain ⟨x', hx'⟩ := hx.symm ▸ tensor_sum_in_intermediate_range L s hs
    obtain ⟨y', hy'⟩ := hy.symm ▸ tensor_sum_in_intermediate_range L t ht
    change ψ x' = x at hx'
    change ψ y' = y at hy'
    have hzero : x' * y' = 0 := hi (by simpa only [map_mul, map_zero, hx', hy'] using hxy)
    obtain hxz | hyz := mul_eq_zero.mp hzero
    · left
      rw [← hx', hxz, map_zero]
    · right
      rw [← hy', hyz, map_zero]⟩
  exact NoZeroDivisors.to_isDomain _
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
theorem tensorProduct_isDomain_general {K A B : Type}
    [Field K] [IsAlgClosed K]
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra K A] [Algebra K B] : IsDomain (A ⊗[K] B) := by
  classical
  let : Nontrivial (A ⊗[K] B) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain K A B
      (algebraMap K A).injective (algebraMap K B).injective
  let : NoZeroDivisors (A ⊗[K] B) := ⟨fun {x y} hxy => by
    obtain ⟨s, hx⟩ := TensorProduct.exists_finset x
    obtain ⟨t, hy⟩ := TensorProduct.exists_finset y
    let u : Finset A := (s ∪ t).image Prod.fst
    let C := Algebra.adjoin K (u : Set A)
    let : Algebra.FiniteType K C := Algebra.FiniteType.adjoin_of_finite u.finite_toSet
    let : IsDomain (C ⊗[K] B) := MaximalSeshadri.tensorProduct_isDomain
    let ψ : C ⊗[K] B →ₐ[K] A ⊗[K] B :=
      Algebra.TensorProduct.map C.val (AlgHom.id K B)
    have hi : Function.Injective ψ :=
      TensorProduct.map_injective_of_flat_flat C.val.toLinearMap
        (AlgHom.id K B).toLinearMap Subtype.val_injective Function.injective_id
    have hr (v : Finset (A × B)) (hv : v ⊆ s ∪ t) :
        (∑ q ∈ v, q.1 ⊗ₜ[K] q.2) ∈ ψ.range := by
      apply Subalgebra.sum_mem
      intro q hq
      have hqc : q.1 ∈ C := Algebra.subset_adjoin
        (Finset.mem_image.mpr ⟨q, hv hq, rfl⟩)
      exact ⟨(⟨q.1, hqc⟩ : C) ⊗ₜ[K] q.2, rfl⟩
    obtain ⟨x', hx'⟩ := hx.symm ▸ hr s Finset.subset_union_left
    obtain ⟨y', hy'⟩ := hy.symm ▸ hr t Finset.subset_union_right
    change ψ x' = x at hx'
    change ψ y' = y at hy'
    have hz : x' * y' = 0 := hi (by simpa only [map_mul, map_zero, hx', hy'] using hxy)
    obtain hxz | hyz := mul_eq_zero.mp hz
    · left
      rw [← hx', hxz, map_zero]
    · right
      rw [← hy', hyz, map_zero]⟩
  exact NoZeroDivisors.to_isDomain _
theorem self_tensor_domain_geometrically_domain {K F E : Type}
    [Field K] [CharZero K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] [IsDomain (F ⊗[K] F)] :
    IsDomain (F ⊗[K] E) := by
  let Ω := AlgebraicClosure K
  let M := AlgebraicClosure E
  let ι : Ω →ₐ[K] M := IsAlgClosed.lift
  let : Algebra Ω M := ι.toRingHom.toAlgebra
  let : IsScalarTower K Ω M := IsScalarTower.of_algebraMap_eq fun z => (ι.commutes z).symm
  let : IsDomain (F ⊗[K] Ω) := separable_tensor_isDomain
  let e₁ := Algebra.TensorProduct.comm K Ω F
  let : IsDomain (Ω ⊗[K] F) := e₁.injective.isDomain e₁.toRingHom
  let : IsDomain (M ⊗[Ω] (Ω ⊗[K] F)) := tensorProduct_isDomain_general
  let e₂ := Algebra.TensorProduct.cancelBaseChange K Ω Ω M F
  let : IsDomain (M ⊗[K] F) := e₂.symm.injective.isDomain e₂.symm.toRingHom
  let e₃ := Algebra.TensorProduct.comm K F M
  let : IsDomain (F ⊗[K] M) := e₃.injective.isDomain e₃.toRingHom
  let η : E →ₐ[K] M := IsScalarTower.toAlgHom K E M
  let ψ : F ⊗[K] E →ₐ[K] F ⊗[K] M :=
    Algebra.TensorProduct.map (AlgHom.id K F) η
  have hi : Function.Injective ψ :=
    TensorProduct.map_injective_of_flat_flat (AlgHom.id K F).toLinearMap
      η.toLinearMap Function.injective_id η.injective
  exact hi.isDomain ψ.toRingHom
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
theorem tensor_localization_isDomain {K A C B : Type}
    [Field K] [CommRing A] [IsDomain A] [CommRing C] [Nontrivial C]
    [CommRing B] [Algebra K A] [Algebra K C] [Algebra K B]
    [Algebra A B] [IsScalarTower K A B]
    (M : Submonoid A) [IsLocalization M B]
    (hM : M ≤ nonZeroDivisors A) [IsDomain (A ⊗[K] C)] :
    IsDomain (B ⊗[K] C) := by
  let f : A ⊗[K] C →ₐ[K] B ⊗[K] C :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom K A B) (AlgHom.id K C)
  let : Algebra (A ⊗[K] C) (B ⊗[K] C) := f.toRingHom.toAlgebra
  let : IsScalarTower A (A ⊗[K] C) (B ⊗[K] C) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      change (algebraMap A B a) ⊗ₜ[K] (1 : C) = f (a ⊗ₜ[K] 1)
      simp [f]
  let : IsLocalization (Algebra.algebraMapSubmonoid (A ⊗[K] C) M) (B ⊗[K] C) :=
    IsLocalization.tensorProduct_tensorProduct K C M B (by
      ext c
      change f (1 ⊗ₜ[K] c) = 1 ⊗ₜ[K] c
      simp [f])
  apply IsLocalization.isDomain_of_le_nonZeroDivisors (M :=
    Algebra.algebraMapSubmonoid (A ⊗[K] C) M)
  rintro z ⟨a, ha, rfl⟩
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  have hi : Function.Injective (Algebra.TensorProduct.includeLeft :
      A →ₐ[K] A ⊗[K] C) :=
    Algebra.TensorProduct.includeLeft_injective (algebraMap K C).injective
  exact fun hz => (mem_nonZeroDivisors_iff_ne_zero.mp (hM ha)) (hi (by
    simpa using hz))
theorem fraction_self_tensor_isDomain {K A : Type}
    [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    [IsDomain (A ⊗[K] A)] :
    IsDomain (FractionRing A ⊗[K] FractionRing A) := by
  let F := FractionRing A
  let : IsDomain (F ⊗[K] A) :=
    tensor_localization_isDomain (nonZeroDivisors A) le_rfl
  let e := Algebra.TensorProduct.comm K A F
  let : IsDomain (A ⊗[K] F) := e.injective.isDomain e.toRingHom
  exact tensor_localization_isDomain (nonZeroDivisors A) le_rfl
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
theorem self_tensor_domain_geometrically_domain_algebra {K A E : Type}
    [Field K] [CharZero K]
    [CommRing A] [IsDomain A] [Field E] [Algebra K A] [Algebra K E]
    [IsDomain (A ⊗[K] A)] : IsDomain (A ⊗[K] E) := by
  let F := FractionRing A
  let : IsDomain (F ⊗[K] F) := fraction_self_tensor_isDomain
  let : IsDomain (F ⊗[K] E) := self_tensor_domain_geometrically_domain
  let ι : A →ₐ[K] F := IsScalarTower.toAlgHom K A F
  let ψ : A ⊗[K] E →ₐ[K] F ⊗[K] E :=
    Algebra.TensorProduct.map ι (AlgHom.id K E)
  have hi : Function.Injective ψ :=
    TensorProduct.map_injective_of_flat_flat ι.toLinearMap (AlgHom.id K E).toLinearMap
      (IsFractionRing.injective A F) Function.injective_id
  exact hi.isDomain ψ.toRingHom
end
end MaximalSeshadri.BertiniIntegral
end
end
end
section -- MOD 40: OAI.AlgebraicGeometry.Seshadri.Bertini.HyperplaneFamilies
section
noncomputable section
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open Polynomial
open scoped TensorProduct
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
public abbrev hyperplaneFamilyAlgebra {K A σ : Type*} [CommRing K] [CommRing A]
    [Algebra K A] [Fintype σ] (v : σ → A) :
    Algebra (MvPolynomial σ K)[X] (MvPolynomial σ A) :=
  (Polynomial.aeval (homogeneousLinearForm v) :
    (MvPolynomial σ K)[X] →ₐ[MvPolynomial σ K] MvPolynomial σ A).toRingHom.toAlgebra
public instance hyperplaneFamilyAlgebra_tower {K A σ : Type*} [CommRing K] [CommRing A]
    [Algebra K A] [Fintype σ] (v : σ → A) :
    let := hyperplaneFamilyAlgebra (K := K) v
    IsScalarTower (MvPolynomial σ K) (MvPolynomial σ K)[X] (MvPolynomial σ A) := by
  let := hyperplaneFamilyAlgebra (K := K) v
  apply IsScalarTower.of_algebraMap_eq
  intro p
  change algebraMap (MvPolynomial σ K) (MvPolynomial σ A) p =
    Polynomial.aeval (homogeneousLinearForm v) (Polynomial.C p)
  rw [Polynomial.aeval_C]
theorem hyperplaneFamily_geometricGeneric {K A E σ : Type} [Field K] [CharZero K]
    [CommRing A] [IsDomain A] [Algebra K A] [Fintype σ]
    [IsDomain (A ⊗[K] A)] [Field E]
    [Algebra (FractionRing (MvPolynomial σ K)[X]) E]
    (v : σ → A) (D : Derivation K A A) (k : σ) (hk : D (v k) ≠ 0)
    (i j : σ) (hji : j ≠ i)
    (hi : v i ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v i ≠ 0)
    (hij : ∀ r : A ⊗[K] A,
      (v i ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v i) ∣
        (v j ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v j) * r →
      (v i ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v i) ∣ r) :
    let := hyperplaneFamilyAlgebra (K := K) v
    IsDomain ((FractionRing (MvPolynomial σ K)[X] ⊗[(MvPolynomial σ K)[X]]
      MvPolynomial σ A) ⊗[FractionRing (MvPolynomial σ K)[X]] E) := by
  let := hyperplaneFamilyAlgebra (K := K) v
  let := hyperplaneFamilyAlgebra_tower (K := K) v
  have hdom : Function.Injective (algebraMap (MvPolynomial σ K)[X] (MvPolynomial σ A)) :=
    hyperplane_aeval_injective v D k hk
  let : IsDomain (MvPolynomial σ A ⊗[(MvPolynomial σ K)[X]] MvPolynomial σ A) :=
    hyperplaneFamily_double_isDomain v (by change Polynomial.aeval _ X = _; simp) i j hji hi hij
  let : IsDomain (FractionRing (MvPolynomial σ K)[X] ⊗[(MvPolynomial σ K)[X]]
      MvPolynomial σ A) := genericFiber_isDomain hdom
  let : IsDomain ((FractionRing (MvPolynomial σ K)[X] ⊗[(MvPolynomial σ K)[X]]
      MvPolynomial σ A) ⊗[FractionRing (MvPolynomial σ K)[X]]
      (FractionRing (MvPolynomial σ K)[X] ⊗[(MvPolynomial σ K)[X]]
      MvPolynomial σ A)) := doubledGenericFiber_isDomain hdom
  exact self_tensor_domain_geometrically_domain_algebra
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
open MvPolynomial
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
theorem mvPolynomial_parameter_tensor {R K A σ : Type*}
    [CommRing R] [CommRing K] [CommRing A] [Algebra R K] [Algebra R A]
    [Algebra (MvPolynomial σ R) K] [IsScalarTower R (MvPolynomial σ R) K] :
    ∃ e : (K ⊗[MvPolynomial σ R] MvPolynomial σ A) ≃ₐ[K] (K ⊗[R] A),
      (∀ k a, e (k ⊗ₜ[MvPolynomial σ R] C a) = k ⊗ₜ[R] a) ∧
      ∀ i, e (1 ⊗ₜ[MvPolynomial σ R] (X i : MvPolynomial σ A)) =
        (algebraMap (MvPolynomial σ R) K (X i)) ⊗ₜ[R] 1 := by
  let D := K ⊗[R] A
  let Q := K ⊗[MvPolynomial σ R] MvPolynomial σ A
  let α : σ → K := fun i => algebraMap (MvPolynomial σ R) K (X i)
  let ev : MvPolynomial σ A →ₐ[R] D :=
    { MvPolynomial.eval₂Hom (Algebra.TensorProduct.includeRight : A →ₐ[R] D).toRingHom
        (fun i => α i ⊗ₜ[R] (1 : A)) with
      commutes' := fun r => by
        simp only [MvPolynomial.algebraMap_apply]
        change MvPolynomial.eval₂
          (Algebra.TensorProduct.includeRight : A →ₐ[R] D).toRingHom
          (fun i => α i ⊗ₜ[R] (1 : A)) (C (algebraMap R A r)) = _
        rw [MvPolynomial.eval₂_C]
        exact (Algebra.TensorProduct.includeRight : A →ₐ[R] D).commutes r }
  have heC (a : A) : ev (C a) = (1 : K) ⊗ₜ[R] a := by
    simp only [ev, AlgHom.coe_mk, coe_eval₂Hom, eval₂_C]
    rfl
  have heX (i : σ) : ev (X i) = α i ⊗ₜ[R] (1 : A) := by simp [ev]
  have hemap : ev.toRingHom.comp (algebraMap (MvPolynomial σ R) (MvPolynomial σ A)) =
      algebraMap (MvPolynomial σ R) D := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, MvPolynomial.algebraMap_def, MvPolynomial.map_C]
      change ev (C (algebraMap R A r)) = algebraMap (MvPolynomial σ R) D (C r)
      rw [heC]
      change (1 : K) ⊗ₜ[R] algebraMap R A r =
        algebraMap (MvPolynomial σ R) D (algebraMap R (MvPolynomial σ R) r)
      rw [← IsScalarTower.algebraMap_apply]
      change (1 : K) ⊗ₜ[R] algebraMap R A r = (algebraMap R K r) ⊗ₜ[R] (1 : A)
      simp only [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.algebraMap_def, MvPolynomial.map_X]
      change ev (X i) = algebraMap (MvPolynomial σ R) D (X i)
      rw [heX]
      rfl
  let evP : MvPolynomial σ A →ₐ[MvPolynomial σ R] D :=
    ⟨ev.toRingHom, fun p => DFunLike.congr_fun hemap p⟩
  let f : Q →ₐ[MvPolynomial σ R] D := Algebra.TensorProduct.lift
    (IsScalarTower.toAlgHom (MvPolynomial σ R) K D) evP (fun _ _ => Commute.all _ _)
  let lc : K →ₐ[R] Q :=
    (Algebra.TensorProduct.includeLeft : K →ₐ[MvPolynomial σ R] Q).restrictScalars R
  let rc : A →ₐ[R] Q :=
    ((Algebra.TensorProduct.includeRight : MvPolynomial σ A →ₐ[MvPolynomial σ R] Q).restrictScalars R).comp
      (IsScalarTower.toAlgHom R A (MvPolynomial σ A))
  let g : D →ₐ[R] Q := Algebra.TensorProduct.lift lc rc (fun _ _ => Commute.all _ _)
  have hgt (k : K) (a : A) : g (k ⊗ₜ[R] a) = k ⊗ₜ[MvPolynomial σ R] C a := by
    change (k ⊗ₜ[MvPolynomial σ R] (1 : MvPolynomial σ A)) *
      ((1 : K) ⊗ₜ[MvPolynomial σ R] C a) = _
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hft (k : K) (p : MvPolynomial σ A) :
      f (k ⊗ₜ[MvPolynomial σ R] p) = (k ⊗ₜ[R] (1 : A)) * ev p := rfl
  have hfC (k : K) (a : A) : f (k ⊗ₜ[MvPolynomial σ R] C a) = k ⊗ₜ[R] a := by
    rw [hft, heC]
    change (k ⊗ₜ[R] (1 : A)) * ((1 : K) ⊗ₜ[R] a) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hfX (i : σ) : f (1 ⊗ₜ[MvPolynomial σ R] (X i : MvPolynomial σ A)) =
      α i ⊗ₜ[R] (1 : A) := by
    rw [hft, heX]
    change ((1 : K) ⊗ₜ[R] (1 : A)) * (α i ⊗ₜ[R] (1 : A)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul]
  have hgX (i : σ) : g (ev (X i)) = (1 : K) ⊗ₜ[MvPolynomial σ R] (X i : MvPolynomial σ A) := by
    rw [heX, hgt, map_one]
    have h := TensorProduct.smul_tmul (R := MvPolynomial σ R)
      (X i : MvPolynomial σ R) (1 : K) (1 : MvPolynomial σ A)
    simpa only [Algebra.smul_def, mul_one, MvPolynomial.algebraMap_def, MvPolynomial.map_X] using h
  have hgC (p : MvPolynomial σ A) : g (ev p) = (1 : K) ⊗ₜ[MvPolynomial σ R] p := by
    induction p using MvPolynomial.induction_on with
    | C a => rw [heC, hgt]
    | add p q hp hq => simp only [map_add, hp, hq, TensorProduct.tmul_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, hgX]
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hgf : ∀ x : Q, g (f x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => first | exact Submodule.zero_mem _ | simp [map_zero] | simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul k p =>
      rw [hft, map_mul, hgt, hgC, map_one]
      change (k ⊗ₜ[MvPolynomial σ R] (1 : MvPolynomial σ A)) *
        ((1 : K) ⊗ₜ[MvPolynomial σ R] p) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hfg : ∀ x : D, f (g x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => first | exact Submodule.zero_mem _ | simp [map_zero] | simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul k a => rw [hgt, hfC]
  let fK : Q →ₐ[K] D :=
    { f.toRingHom with
      commutes' := by
        intro k
        change f (k ⊗ₜ[MvPolynomial σ R] (1 : MvPolynomial σ A)) = k ⊗ₜ[R] (1 : A)
        simpa only [map_one] using hfC k 1 }
  let e := AlgEquiv.ofBijective fK ⟨Function.LeftInverse.injective hgf,
    Function.RightInverse.surjective hfg⟩
  exact ⟨e, hfC, hfX⟩
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
open Polynomial
theorem tensor_base_polynomial_relation {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra R[X] A] [Algebra R[X] B]
    [IsScalarTower R R[X] A] [IsScalarTower R R[X] B] :
    ∃ e : ((A ⊗[R] B) ⧸ Ideal.span
      {algebraMap R[X] A X ⊗ₜ[R] (1 : B) - (1 : A) ⊗ₜ[R] algebraMap R[X] B X})
        ≃ₐ[A] (A ⊗[R[X]] B),
      ∀ (x : A) (y : B), e (Ideal.Quotient.mk _ (x ⊗ₜ[R] y)) = x ⊗ₜ[R[X]] y := by
  let a := algebraMap R[X] A X
  let b := algebraMap R[X] B X
  let T := A ⊗[R] B
  let D := A ⊗[R[X]] B
  let I : Ideal T := Ideal.span {a ⊗ₜ[R] (1 : B) - (1 : A) ⊗ₜ[R] b}
  let Q := T ⧸ I
  let q : T →ₐ[R] Q := Ideal.Quotient.mkₐ R I
  let l : A →ₐ[R] Q := q.comp Algebra.TensorProduct.includeLeft
  let r : B →ₐ[R] Q := q.comp Algebra.TensorProduct.includeRight
  have he : l a = r b := by
    apply sub_eq_zero.mp
    change q (a ⊗ₜ[R] 1) - q (1 ⊗ₜ[R] b) = 0
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hp : l.toRingHom.comp (algebraMap R[X] A) =
      r.toRingHom.comp (algebraMap R[X] B) := by
    apply Polynomial.ringHom_ext
    · intro z
      change l (algebraMap R[X] A (C z)) = r (algebraMap R[X] B (C z))
      change l (algebraMap R[X] A (algebraMap R R[X] z)) =
        r (algebraMap R[X] B (algebraMap R R[X] z))
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      rw [l.commutes, r.commutes]
    · exact he
  let lp : A →ₐ[R[X]] Q := ⟨l.toRingHom, fun _ => rfl⟩
  let rp : B →ₐ[R[X]] Q := ⟨r.toRingHom, fun z => (DFunLike.congr_fun hp z).symm⟩
  let g : D →ₐ[R] Q := (Algebra.TensorProduct.lift lp rp
    (fun _ _ => Commute.all _ _)).restrictScalars R
  let dl : A →ₐ[R] D := (Algebra.TensorProduct.includeLeft : A →ₐ[R[X]] D).restrictScalars R
  let dr : B →ₐ[R] D := (Algebra.TensorProduct.includeRight : B →ₐ[R[X]] D).restrictScalars R
  let f : T →ₐ[R] D := Algebra.TensorProduct.lift dl dr (fun _ _ => Commute.all _ _)
  have hft (x : A) (y : B) : f (x ⊗ₜ[R] y) = x ⊗ₜ[R[X]] y := by
    change (x ⊗ₜ[R[X]] (1 : B)) * ((1 : A) ⊗ₜ[R[X]] y) = _
    simp
  have hgt (x : A) (y : B) : g (x ⊗ₜ[R[X]] y) = q (x ⊗ₜ[R] y) := by
    change q (x ⊗ₜ[R] (1 : B)) * q ((1 : A) ⊗ₜ[R] y) = _
    rw [← map_mul]
    apply congrArg q
    change (x ⊗ₜ[R] (1 : B)) * ((1 : A) ⊗ₜ[R] y) = x ⊗ₜ[R] y
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hf : I ≤ RingHom.ker f := by
    rw [Ideal.span_le]
    rintro z rfl
    change f (a ⊗ₜ[R] 1 - 1 ⊗ₜ[R] b) = 0
    rw [map_sub, hft, hft]
    apply sub_eq_zero.mpr
    change (algebraMap R[X] A X) ⊗ₜ[R[X]] (1 : B) =
      (1 : A) ⊗ₜ[R[X]] (algebraMap R[X] B X)
    simp only [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  let fq : Q →ₐ[R] D := Ideal.Quotient.liftₐ I f hf
  have hfq (t : T) : fq (q t) = f t := rfl
  have hgf : g.comp fq = AlgHom.id R Q := by
    apply Ideal.Quotient.algHom_ext
    apply AlgHom.ext
    intro t
    change g (fq (q t)) = q t
    rw [hfq]
    induction t using TensorProduct.induction_on with
    | zero => first | exact Submodule.zero_mem _ | simp [map_zero] | simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rw [hft, hgt]
  have hfg : fq.comp g = AlgHom.id R D := by
    apply AlgHom.ext
    intro t
    change fq (g t) = t
    induction t using TensorProduct.induction_on with
    | zero => first | exact Submodule.zero_mem _ | simp [map_zero] | simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rw [hgt, hfq, hft]
  let e := AlgEquiv.ofAlgHom fq g hfg hgf
  let eA : Q ≃ₐ[A] D :=
    { e.toRingEquiv with
      commutes' := by
        intro z
        change fq (q (z ⊗ₜ[R] (1 : B))) = z ⊗ₜ[R[X]] (1 : B)
        rw [hfq, hft] }
  refine ⟨eA, ?_⟩
  intro x y
  change fq (q (x ⊗ₜ[R] y)) = x ⊗ₜ[R[X]] y
  rw [hfq, hft]
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
open Polynomial
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (Polynomial R) (Polynomial S) := Polynomial.algebra R S
local instance (priority := 1100) {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] : Algebra R (Polynomial A) := Polynomial.algebraOfAlgebra
theorem hyperplane_specialization_equiv {R K A σ : Type*}
    [CommRing R] [CommRing K] [CommRing A] [Fintype σ]
    [Algebra R K] [Algebra R A]
    [Algebra (MvPolynomial σ R) K] [IsScalarTower R (MvPolynomial σ R) K]
    [Algebra (MvPolynomial σ R)[X] K]
    [IsScalarTower (MvPolynomial σ R) (MvPolynomial σ R)[X] K] (v : σ → A) :
    let := hyperplaneFamilyAlgebra (K := R) v
    Nonempty ((K ⊗[(MvPolynomial σ R)[X]] MvPolynomial σ A) ≃ₐ[K]
      ((K ⊗[R] A) ⧸ Ideal.span {algebraMap (MvPolynomial σ R)[X] K X ⊗ₜ[R] (1 : A) -
        ∑ i, (algebraMap (MvPolynomial σ R) K (MvPolynomial.X i)) ⊗ₜ[R] v i})) := by
  classical
  let := hyperplaneFamilyAlgebra (K := R) v
  let := hyperplaneFamilyAlgebra_tower (K := R) v
  let α := fun i => algebraMap (MvPolynomial σ R) K (MvPolynomial.X i)
  let β := algebraMap (MvPolynomial σ R)[X] K X
  let T := K ⊗[MvPolynomial σ R] MvPolynomial σ A
  let D := K ⊗[R] A
  let q := homogeneousLinearForm v
  let I : Ideal T := Ideal.span {β ⊗ₜ[MvPolynomial σ R] (1 : MvPolynomial σ A) -
    (1 : K) ⊗ₜ[MvPolynomial σ R] q}
  let J : Ideal D := Ideal.span {β ⊗ₜ[R] (1 : A) - ∑ i, α i ⊗ₜ[R] v i}
  obtain ⟨e, heC, heX⟩ := mvPolynomial_parameter_tensor (R := R) (K := K) (A := A) (σ := σ)
  have he1 (k : K) : e (k ⊗ₜ[MvPolynomial σ R] (1 : MvPolynomial σ A)) =
      k ⊗ₜ[R] (1 : A) := by
    simpa only [map_one] using heC k 1
  have het (i : σ) : e ((1 : K) ⊗ₜ[MvPolynomial σ R]
      (MvPolynomial.C (v i) * MvPolynomial.X i)) = α i ⊗ₜ[R] v i := by
    have hq : (1 : K) ⊗ₜ[MvPolynomial σ R] (MvPolynomial.C (v i) * MvPolynomial.X i) =
        ((1 : K) ⊗ₜ[MvPolynomial σ R] MvPolynomial.C (v i)) *
        ((1 : K) ⊗ₜ[MvPolynomial σ R] MvPolynomial.X i) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [hq, map_mul, heC, heX]
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have heq : e ((1 : K) ⊗ₜ[MvPolynomial σ R] q) = ∑ i, α i ⊗ₜ[R] v i := by
    change e ((1 : K) ⊗ₜ[MvPolynomial σ R]
      (∑ i, MvPolynomial.C (v i) * MvPolynomial.X i)) = _
    rw [TensorProduct.tmul_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => het i
  have hIJ : J = I.map e.toRingHom := by
    change Ideal.span {_} = (Ideal.span {_}).map e.toRingHom
    rw [Ideal.map_span, Set.image_singleton]
    congr 1
    change _ = {e (β ⊗ₜ[MvPolynomial σ R] (1 : MvPolynomial σ A) -
      (1 : K) ⊗ₜ[MvPolynomial σ R] q)}
    rw [map_sub, he1, heq]
  obtain ⟨f, _⟩ := tensor_base_polynomial_relation (R := MvPolynomial σ R)
    (A := K) (B := MvPolynomial σ A)
  have hf : Nonempty ((T ⧸ I) ≃ₐ[K] (K ⊗[(MvPolynomial σ R)[X]] MvPolynomial σ A)) := by
    apply Nonempty.intro
    have hqmap : algebraMap (MvPolynomial σ R)[X] (MvPolynomial σ A) X = q := by
      change (aeval (R := MvPolynomial σ R) q) X = q
      exact aeval_X q
    rw [hqmap] at f
    exact f
  obtain ⟨f⟩ := hf
  exact ⟨f.symm.trans (Ideal.quotientEquivAlg I J e hIJ)⟩
end
end MaximalSeshadri.BertiniIntegral
end
end
end
section -- MOD 41: OAI.AlgebraicGeometry.Seshadri.Bertini.EtaleCoordinates
section
noncomputable section
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open Polynomial RingTheory
open scoped Pointwise
lemma mem_principal_smul_top_iff_dvd {R : Type*} [CommRing R] (a r : R) :
    r ∈ a • (⊤ : Submodule R R) ↔ a ∣ r := by
  rw [Submodule.mem_smul_pointwise_iff_exists]
  simp [dvd_def, eq_comm]
lemma weaklyRegular_pair_iff {R : Type*} [CommRing R] (a b : R) :
    Sequence.IsWeaklyRegular R [a, b] ↔
      IsSMulRegular R a ∧ ∀ r : R, a ∣ b * r → a ∣ r := by
  rw [Sequence.isWeaklyRegular_cons_iff, Sequence.isWeaklyRegular_singleton_iff]
  change (IsSMulRegular R a ∧ IsSMulRegular (R ⧸ (a • (⊤ : Submodule R R))) b) ↔ _
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  simp only [smul_eq_mul, mem_principal_smul_top_iff_dvd]
theorem flat_regular_pair {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] (a b : R) (ha : IsSMulRegular R a)
    (hab : ∀ r : R, a ∣ b * r → a ∣ r) :
    IsSMulRegular S (algebraMap R S a) ∧
      ∀ s : S, algebraMap R S a ∣ algebraMap R S b * s → algebraMap R S a ∣ s := by
  have h := ((weaklyRegular_pair_iff a b).mpr ⟨ha, hab⟩).of_flat (S := S)
  simp only [List.map_cons, List.map_nil] at h
  exact (weaklyRegular_pair_iff _ _).mp h
theorem flat_plane_coordinates {K S : Type*} [CommRing K] [CommRing S]
    [Algebra K[X][X] S] [Module.Flat K[X][X] S] :
    IsSMulRegular S (algebraMap K[X][X] S (C X)) ∧
      ∀ s : S, algebraMap K[X][X] S (C X) ∣ algebraMap K[X][X] S X * s →
        algebraMap K[X][X] S (C X) ∣ s := by
  apply flat_regular_pair
  · intro p q hpq
    apply Polynomial.ext
    intro n
    apply Polynomial.isRegular_X.left
    have h := congrArg (fun p : K[X][X] => p.coeff n) hpq
    simpa only [smul_eq_mul, coeff_C_mul] using h
  · intro p hp
    rw [C_dvd_iff_dvd_coeff] at hp ⊢
    intro n
    simpa only [coeff_X_mul] using hp (n + 1)
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open MvPolynomial
open scoped TensorProduct
variable {K σ : Type*} [CommRing K]
public abbrev coordinateDifference : MvPolynomial σ K →ₐ[K]
    MvPolynomial σ K ⊗[K] MvPolynomial σ K :=
  aeval fun i => (X i : MvPolynomial σ K) ⊗ₜ[K] (1 : MvPolynomial σ K) -
    (1 : MvPolynomial σ K) ⊗ₜ[K] (X i : MvPolynomial σ K)
public abbrev coordinateSum : MvPolynomial σ K →ₐ[K]
    MvPolynomial σ K ⊗[K] MvPolynomial σ K :=
  aeval fun i => (X i : MvPolynomial σ K) ⊗ₜ[K] (1 : MvPolynomial σ K) +
    (1 : MvPolynomial σ K) ⊗ₜ[K] (X i : MvPolynomial σ K)
public abbrev shearMinus : (MvPolynomial σ K ⊗[K] MvPolynomial σ K) →ₐ[K]
    MvPolynomial σ K ⊗[K] MvPolynomial σ K :=
  Algebra.TensorProduct.lift coordinateDifference Algebra.TensorProduct.includeRight
    (fun _ _ => Commute.all _ _)
public abbrev shearPlus : (MvPolynomial σ K ⊗[K] MvPolynomial σ K) →ₐ[K]
    MvPolynomial σ K ⊗[K] MvPolynomial σ K :=
  Algebra.TensorProduct.lift coordinateSum Algebra.TensorProduct.includeRight
    (fun _ _ => Commute.all _ _)
lemma shearMinus_plus : (shearMinus (K := K) (σ := σ)).comp shearPlus = .id _ _ := by
  apply Algebra.TensorProduct.ext
  · apply MvPolynomial.algHom_ext
    intro i
    simp [AlgHom.comp_apply, shearMinus, shearPlus, coordinateSum, coordinateDifference,
      ← Algebra.TensorProduct.one_def]
  · apply MvPolynomial.algHom_ext
    intro i
    simp [AlgHom.comp_apply, shearMinus, shearPlus, coordinateSum, coordinateDifference]
lemma shearPlus_minus : (shearPlus (K := K) (σ := σ)).comp shearMinus = .id _ _ := by
  apply Algebra.TensorProduct.ext
  · apply MvPolynomial.algHom_ext
    intro i
    simp [AlgHom.comp_apply, shearMinus, shearPlus, coordinateSum, coordinateDifference,
      ← Algebra.TensorProduct.one_def]
  · apply MvPolynomial.algHom_ext
    intro i
    simp [AlgHom.comp_apply, shearMinus, shearPlus, coordinateSum, coordinateDifference]
public def shearEquiv : (MvPolynomial σ K ⊗[K] MvPolynomial σ K) ≃ₐ[K]
    MvPolynomial σ K ⊗[K] MvPolynomial σ K :=
  AlgEquiv.ofAlgHom shearMinus shearPlus shearMinus_plus shearPlus_minus
theorem coordinateDifference_flat :
    (coordinateDifference (K := K) (σ := σ)).Flat := by
  have hl : (Algebra.TensorProduct.includeLeft : MvPolynomial σ K →ₐ[K]
      MvPolynomial σ K ⊗[K] MvPolynomial σ K).Flat := by
    change (algebraMap (MvPolynomial σ K)
      (MvPolynomial σ K ⊗[K] MvPolynomial σ K)).Flat
    rw [RingHom.flat_algebraMap_iff]
    infer_instance
  have hs : (shearMinus (K := K) (σ := σ)).Flat :=
    RingHom.Flat.of_bijective (shearEquiv (K := K) (σ := σ)).bijective
  have hc := hl.comp hs
  change ((shearMinus (K := K) (σ := σ)).comp
    Algebra.TensorProduct.includeLeft).Flat at hc
  simpa only [Algebra.TensorProduct.lift_comp_includeLeft] using hc
public def chartDifference {A : Type*} [CommRing A] [Algebra K A]
    (φ : MvPolynomial σ K →ₐ[K] A) : MvPolynomial σ K →ₐ[K] A ⊗[K] A :=
  (Algebra.TensorProduct.map φ φ).comp coordinateDifference
@[simp] lemma chartDifference_X {A : Type*} [CommRing A] [Algebra K A]
    (φ : MvPolynomial σ K →ₐ[K] A) (i : σ) :
    chartDifference φ (X i) = φ (X i) ⊗ₜ[K] (1 : A) -
      (1 : A) ⊗ₜ[K] φ (X i) := by
  simp [chartDifference]
theorem chartDifference_flat {A : Type*} [CommRing A] [Algebra K A]
    (φ : MvPolynomial σ K →ₐ[K] A) (hφ : φ.Flat) : (chartDifference φ).Flat := by
  exact coordinateDifference_flat.comp (RingHom.Flat.tensorProductMap hφ hφ)
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
theorem chartDifference_regular_pair {K A σ : Type*} [Field K]
    [CommRing A] [Algebra K A] (φ : MvPolynomial σ K →ₐ[K] A)
    (hφ : φ.Flat) (i j : σ) (hij : i ≠ j) :
    IsSMulRegular (A ⊗[K] A) (φ (MvPolynomial.X i) ⊗ₜ[K] (1 : A) -
      (1 : A) ⊗ₜ[K] φ (MvPolynomial.X i)) ∧
    ∀ s : A ⊗[K] A,
      (φ (MvPolynomial.X i) ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] φ (MvPolynomial.X i)) ∣
        (φ (MvPolynomial.X j) ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] φ (MvPolynomial.X j)) * s →
      (φ (MvPolynomial.X i) ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] φ (MvPolynomial.X i)) ∣ s := by
  let : Algebra (MvPolynomial σ K) (A ⊗[K] A) := (chartDifference φ).toRingHom.toAlgebra
  let : Module.Flat (MvPolynomial σ K) (A ⊗[K] A) := chartDifference_flat φ hφ
  have hab : ∀ p : MvPolynomial σ K,
      MvPolynomial.X i ∣ MvPolynomial.X j * p → MvPolynomial.X i ∣ p := by
    intro p hp
    exact (MvPolynomial.X_dvd_mul_iff.mp hp).resolve_left (by simpa using hij)
  have hr := flat_regular_pair (S := A ⊗[K] A) (MvPolynomial.X i) (MvPolynomial.X j)
    (show IsSMulRegular (MvPolynomial σ K) (MvPolynomial.X i) from
      MvPolynomial.isRegular_X.left) hab
  change IsSMulRegular _ (chartDifference φ (MvPolynomial.X i)) ∧
    ∀ s, chartDifference φ (MvPolynomial.X i) ∣ chartDifference φ (MvPolynomial.X j) * s →
      chartDifference φ (MvPolynomial.X i) ∣ s at hr
  simpa only [chartDifference_X] using hr
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open KaehlerDifferential
open scoped TensorProduct
variable {K A σ : Type*} [CommRing K] [CommRing A] [Algebra K A]
  [Algebra (MvPolynomial σ K) A] [IsScalarTower K (MvPolynomial σ K) A]
  [Algebra.FormallyEtale (MvPolynomial σ K) A]
public def etaleCotangentCoordinate (j : σ) : Ω[A⁄K] →ₗ[A] A :=
  (((mvPolynomialBasis K σ).baseChange A).coord j).comp
    (tensorKaehlerEquivOfFormallyEtale K (MvPolynomial σ K) A).symm.toLinearMap
@[simp] theorem etaleCotangentCoordinate_X [DecidableEq σ] (i j : σ) :
    etaleCotangentCoordinate (K := K) (A := A) j
      (D K A (algebraMap (MvPolynomial σ K) A (MvPolynomial.X i))) =
        if i = j then 1 else 0 := by
  rw [etaleCotangentCoordinate, LinearMap.comp_apply, LinearEquiv.coe_coe,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  rw [← mvPolynomialBasis_apply, ← Module.Basis.baseChange_apply]
  simp [Module.Basis.coord_apply, Finsupp.single_apply]
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
theorem etale_hyperplane_geometricGeneric {K A E σ ι : Type} [Field K] [CharZero K]
    [IsAlgClosed K] [CommRing A] [IsDomain A] [Algebra K A] [Fintype σ]
    [Algebra (MvPolynomial ι K) A] [IsScalarTower K (MvPolynomial ι K) A]
    [Algebra.Etale (MvPolynomial ι K) A]
    [Field E] [Algebra (FractionRing (Polynomial (MvPolynomial σ K))) E]
    (v : σ → A) (i j : σ) (a b : ι) (hab : a ≠ b)
    (hvi : v i = algebraMap (MvPolynomial ι K) A (MvPolynomial.X a))
    (hvj : v j = algebraMap (MvPolynomial ι K) A (MvPolynomial.X b)) :
    let := hyperplaneFamilyAlgebra (K := K) v
    IsDomain ((FractionRing (Polynomial (MvPolynomial σ K)) ⊗[Polynomial (MvPolynomial σ K)]
      MvPolynomial σ A) ⊗[FractionRing (Polynomial (MvPolynomial σ K))] E) := by
  classical
  let : IsDomain (A ⊗[K] A) := tensorProduct_isDomain_general
  let φ : MvPolynomial ι K →ₐ[K] A := IsScalarTower.toAlgHom K (MvPolynomial ι K) A
  have hφ : φ.Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  obtain ⟨hr, hreg⟩ := chartDifference_regular_pair φ hφ a b hab
  let δ : Derivation K A A :=
    (etaleCotangentCoordinate (K := K) (A := A) a).compDer (KaehlerDifferential.D K A)
  have hδi : δ (v i) = 1 := by
    rw [hvi]
    simp [δ]
  have hδj : δ (v j) = 0 := by
    rw [hvj]
    change etaleCotangentCoordinate a
      (KaehlerDifferential.D K A (algebraMap (MvPolynomial ι K) A (MvPolynomial.X b))) = 0
    simp [hab.symm]
  have hji : j ≠ i := by
    rintro rfl
    exact one_ne_zero (hδi.symm.trans hδj)
  apply hyperplaneFamily_geometricGeneric v δ i (hδi ▸ one_ne_zero) i j hji
  · rw [hvi]
    intro hz
    have hz' : φ (MvPolynomial.X a) ⊗ₜ[K] (1 : A) -
        (1 : A) ⊗ₜ[K] φ (MvPolynomial.X a) = 0 := hz
    have : (1 : A ⊗[K] A) = 0 := hr (by rw [hz']; simp)
    exact one_ne_zero this
  · simpa only [hvi, hvj, φ, IsScalarTower.coe_toAlgHom'] using hreg
end
end MaximalSeshadri.BertiniIntegral
end
end
end
section -- MOD 42: OAI.AlgebraicGeometry.Seshadri.Bertini.CountableSpecialization
section
noncomputable section
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open Cardinal
theorem field_embedding_over_countable {R F K : Type} [Field R] [Countable R]
    [Field F] [Field K] [Algebra R F] [Algebra R K] [IsAlgClosed K]
    [Uncountable K] (hcard : #F ≤ #K) : Nonempty (F →ₐ[R] K) := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R F
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R K
  have hK : #K = #t :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      (Subtype.val : t → K) ht Cardinal.mk_le_aleph0 Cardinal.aleph0_lt_mk
  have hst : #s ≤ #t := (Cardinal.mk_subtype_le s).trans (hcard.trans_eq hK)
  obtain ⟨e⟩ := (Cardinal.le_def s t).mp hst
  let w : s → K := fun i => (e i : K)
  have hw : AlgebraicIndependent R w := ht.1.comp e e.injective
  let B := Algebra.adjoin R (Set.range (Subtype.val : s → F))
  let f : B →ₐ[R] K := (MvPolynomial.aeval w).comp hs.1.aevalEquiv.symm.toAlgHom
  have hf : Function.Injective f :=
    (algebraicIndependent_iff_injective_aeval.mp hw).comp hs.1.aevalEquiv.symm.injective
  let : Algebra B K := f.toRingHom.toAlgebra
  let : IsScalarTower R B K := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  let : Module.IsTorsionFree B K := Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  let : Algebra.IsAlgebraic B F := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift : F →ₐ[B] K).restrictScalars R⟩
theorem generic_field_embedding {R K : Type} [Field R] [Countable R]
    [Field K] [Algebra R K] [IsAlgClosed K] [Uncountable K]
    (n : Type) [Finite n] :
    Nonempty (FractionRing (MvPolynomial n K) →ₐ[R] K) := by
  apply field_embedding_over_countable
  rw [Cardinal.mk_fractionRing]
  exact MvPolynomial.cardinalMk_le_max.trans (by
    simp only [max_le_iff]
    exact ⟨⟨le_rfl, Cardinal.mk_le_aleph0.trans (le_of_lt Cardinal.aleph0_lt_mk)⟩,
      le_of_lt Cardinal.aleph0_lt_mk⟩)
open scoped TensorProduct
theorem integral_specialization_of_countable_model
    {R F K P B : Type} [Field R] [Countable R] [Field F] [Field K]
    [Algebra R F] [Algebra R K] [IsAlgClosed K] [Uncountable K]
    [CommRing P] [Algebra R P] [Algebra P F] [IsScalarTower R P F]
    [CommRing B] [Algebra P B]
    (hcard : Cardinal.mk F ≤ Cardinal.mk K)
    (hinj : Function.Injective (algebraMap P F))
    (hgeo : ∀ (E : Type) [Field E] [Algebra F E],
      IsDomain (E ⊗[F] (F ⊗[P] B))) :
    ∃ f : P →ₐ[R] K, Function.Injective f ∧
      (let := f.toRingHom.toAlgebra
       IsDomain (K ⊗[P] B)) := by
  obtain ⟨φ⟩ := field_embedding_over_countable (R := R) hcard
  let f : P →ₐ[R] K := φ.comp (IsScalarTower.toAlgHom R P F)
  let : Algebra F K := φ.toRingHom.toAlgebra
  let : Algebra P K := f.toRingHom.toAlgebra
  let : IsScalarTower P F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsDomain (K ⊗[F] (F ⊗[P] B)) := hgeo K
  refine ⟨f, φ.injective.comp hinj, ?_⟩
  let e := Algebra.TensorProduct.cancelBaseChange P F K K B
  exact e.symm.injective.isDomain e.symm.toRingHom
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
open Polynomial
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (Polynomial R) (Polynomial S) := Polynomial.algebra R S
local instance (priority := 1100) {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] : Algebra R (Polynomial A) := Polynomial.algebraOfAlgebra
theorem countable_etale_hyperplane_integral_equation {R K A σ ι : Type}
    [Field R] [CharZero R] [Countable R] [IsAlgClosed R]
    [Field K] [Algebra R K] [IsAlgClosed K] [Uncountable K]
    [CommRing A] [IsDomain A] [Algebra R A] [Fintype σ]
    [Algebra (MvPolynomial ι R) A] [IsScalarTower R (MvPolynomial ι R) A]
    [Algebra.Etale (MvPolynomial ι R) A]
    (v : σ → A) (i j : σ) (a b : ι) (hab : a ≠ b)
    (hvi : v i = algebraMap (MvPolynomial ι R) A (MvPolynomial.X a))
    (hvj : v j = algebraMap (MvPolynomial ι R) A (MvPolynomial.X b)) :
    ∃ f : (MvPolynomial σ R)[X] →ₐ[R] K, Function.Injective f ∧
      IsDomain ((K ⊗[R] A) ⧸ Ideal.span {f X ⊗ₜ[R] (1 : A) -
        ∑ k, f (C (MvPolynomial.X k)) ⊗ₜ[R] v k}) := by
  let P := (MvPolynomial σ R)[X]
  let F := FractionRing P
  let := hyperplaneFamilyAlgebra (K := R) v
  have hgeo (E : Type) [Field E] [Algebra F E] :
      IsDomain (E ⊗[F] (F ⊗[P] MvPolynomial σ A)) := by
    let : IsDomain ((F ⊗[P] MvPolynomial σ A) ⊗[F] E) :=
      etale_hyperplane_geometricGeneric (E := E) v i j a b hab hvi hvj
    let e := Algebra.TensorProduct.comm F E (F ⊗[P] MvPolynomial σ A)
    exact e.injective.isDomain e.toRingHom
  let : Countable (MvPolynomial σ R) := AddMonoidAlgebra.coeff_injective.countable
  let : Countable (AddMonoidAlgebra (MvPolynomial σ R) ℕ) :=
    AddMonoidAlgebra.coeff_injective.countable
  let : Countable P := Polynomial.toFinsupp_injective.countable
  have hcard : Cardinal.mk F ≤ Cardinal.mk K := by
    change Cardinal.mk (FractionRing P) ≤ _
    rw [Cardinal.mk_fractionRing]
    exact Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_lt_mk.le)
  obtain ⟨f, hfinj, hdom⟩ := integral_specialization_of_countable_model
    (R := R) (F := F) (K := K) (P := P) (B := MvPolynomial σ A)
    hcard (IsFractionRing.injective P F) hgeo
  let : Algebra P K := f.toRingHom.toAlgebra
  let f₁ : MvPolynomial σ R →ₐ[R] K := f.comp Polynomial.CAlgHom
  let : Algebra (MvPolynomial σ R) K := f₁.toRingHom.toAlgebra
  let : IsScalarTower R (MvPolynomial σ R) K :=
    IsScalarTower.of_algebraMap_eq fun s => (f₁.commutes s).symm
  let : IsScalarTower (MvPolynomial σ R) P K :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsDomain (K ⊗[P] MvPolynomial σ A) := hdom
  obtain ⟨q⟩ := hyperplane_specialization_equiv (R := R) (K := K) v
  exact ⟨f, hfinj, q.symm.injective.isDomain q.symm.toRingHom⟩
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
open Polynomial
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (Polynomial R) (Polynomial S) := Polynomial.algebra R S
local instance (priority := 1100) {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] : Algebra R (Polynomial A) := Polynomial.algebraOfAlgebra
theorem hyperplaneFamily_geometricGeneric_of_injective {K A E σ : Type} [Field K] [CharZero K]
    [CommRing A] [IsDomain A] [Algebra K A] [Fintype σ]
    [IsDomain (A ⊗[K] A)] [Field E]
    [Algebra (FractionRing (MvPolynomial σ K)[X]) E]
    (v : σ → A)
    (hdom : Function.Injective (Polynomial.aeval (homogeneousLinearForm v) :
      (MvPolynomial σ K)[X] →ₐ[MvPolynomial σ K] MvPolynomial σ A))
    (i j : σ) (hji : j ≠ i)
    (hi : v i ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v i ≠ 0)
    (hij : ∀ r : A ⊗[K] A,
      (v i ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v i) ∣
        (v j ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v j) * r →
      (v i ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v i) ∣ r) :
    let := hyperplaneFamilyAlgebra (K := K) v
    IsDomain ((FractionRing (MvPolynomial σ K)[X] ⊗[(MvPolynomial σ K)[X]]
      MvPolynomial σ A) ⊗[FractionRing (MvPolynomial σ K)[X]] E) := by
  let := hyperplaneFamilyAlgebra (K := K) v
  let := hyperplaneFamilyAlgebra_tower (K := K) v
  let : IsDomain (MvPolynomial σ A ⊗[(MvPolynomial σ K)[X]] MvPolynomial σ A) :=
    hyperplaneFamily_double_isDomain v (by change Polynomial.aeval _ X = _; simp) i j hji hi hij
  let : IsDomain (FractionRing (MvPolynomial σ K)[X] ⊗[(MvPolynomial σ K)[X]]
      MvPolynomial σ A) := genericFiber_isDomain hdom
  let : IsDomain ((FractionRing (MvPolynomial σ K)[X] ⊗[(MvPolynomial σ K)[X]]
      MvPolynomial σ A) ⊗[FractionRing (MvPolynomial σ K)[X]]
      (FractionRing (MvPolynomial σ K)[X] ⊗[(MvPolynomial σ K)[X]]
      MvPolynomial σ A)) := doubledGenericFiber_isDomain hdom
  exact self_tensor_domain_geometrically_domain_algebra
theorem countable_hyperplane_integral_equation {R K A σ : Type}
    [Field R] [CharZero R] [Countable R]
    [Field K] [Algebra R K] [IsAlgClosed K] [Uncountable K]
    [CommRing A] [IsDomain A] [Algebra R A] [Fintype σ]
    [IsDomain (A ⊗[R] A)]
    (v : σ → A)
    (hdom : Function.Injective (Polynomial.aeval (homogeneousLinearForm v) :
      (MvPolynomial σ R)[X] →ₐ[MvPolynomial σ R] MvPolynomial σ A))
    (i j : σ) (hji : j ≠ i)
    (hi : v i ⊗ₜ[R] (1 : A) - (1 : A) ⊗ₜ[R] v i ≠ 0)
    (hij : ∀ r : A ⊗[R] A,
      (v i ⊗ₜ[R] (1 : A) - (1 : A) ⊗ₜ[R] v i) ∣
        (v j ⊗ₜ[R] (1 : A) - (1 : A) ⊗ₜ[R] v j) * r →
      (v i ⊗ₜ[R] (1 : A) - (1 : A) ⊗ₜ[R] v i) ∣ r) :
    ∃ f : (MvPolynomial σ R)[X] →ₐ[R] K, Function.Injective f ∧
      IsDomain ((K ⊗[R] A) ⧸ Ideal.span {f X ⊗ₜ[R] (1 : A) -
        ∑ k, f (C (MvPolynomial.X k)) ⊗ₜ[R] v k}) := by
  let P := (MvPolynomial σ R)[X]
  let F := FractionRing P
  let := hyperplaneFamilyAlgebra (K := R) v
  have hgeo (E : Type) [Field E] [Algebra F E] :
      IsDomain (E ⊗[F] (F ⊗[P] MvPolynomial σ A)) := by
    let : IsDomain ((F ⊗[P] MvPolynomial σ A) ⊗[F] E) :=
      hyperplaneFamily_geometricGeneric_of_injective (E := E) v hdom i j hji hi hij
    let e := Algebra.TensorProduct.comm F E (F ⊗[P] MvPolynomial σ A)
    exact e.injective.isDomain e.toRingHom
  let : Countable (MvPolynomial σ R) := AddMonoidAlgebra.coeff_injective.countable
  let : Countable (AddMonoidAlgebra (MvPolynomial σ R) ℕ) :=
    AddMonoidAlgebra.coeff_injective.countable
  let : Countable P := Polynomial.toFinsupp_injective.countable
  have hcard : Cardinal.mk F ≤ Cardinal.mk K := by
    change Cardinal.mk (FractionRing P) ≤ _
    rw [Cardinal.mk_fractionRing]
    exact Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_lt_mk.le)
  obtain ⟨f, hfinj, hdom⟩ := integral_specialization_of_countable_model
    (R := R) (F := F) (K := K) (P := P) (B := MvPolynomial σ A)
    hcard (IsFractionRing.injective P F) hgeo
  let : Algebra P K := f.toRingHom.toAlgebra
  let f₁ : MvPolynomial σ R →ₐ[R] K := f.comp Polynomial.CAlgHom
  let : Algebra (MvPolynomial σ R) K := f₁.toRingHom.toAlgebra
  let : IsScalarTower R (MvPolynomial σ R) K :=
    IsScalarTower.of_algebraMap_eq fun s => (f₁.commutes s).symm
  let : IsScalarTower (MvPolynomial σ R) P K :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsDomain (K ⊗[P] MvPolynomial σ A) := hdom
  obtain ⟨q⟩ := hyperplane_specialization_equiv (R := R) (K := K) v
  exact ⟨f, hfinj, q.symm.injective.isDomain q.symm.toRingHom⟩
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
open Polynomial
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
theorem hyperplane_injective_descent {R K A A₀ σ : Type*}
    [Field R] [Field K] [Algebra R K]
    [CommRing A] [Algebra K A] [Algebra R A] [IsScalarTower R K A]
    [CommRing A₀] [Algebra R A₀] [Fintype σ]
    (g : A₀ →ₐ[R] A) (v₀ : σ → A₀) (v : σ → A)
    (hv : ∀ i, g (v₀ i) = v i)
    (hdom : Function.Injective (Polynomial.aeval (homogeneousLinearForm v) :
      (MvPolynomial σ K)[X] →ₐ[MvPolynomial σ K] MvPolynomial σ A)) :
    Function.Injective (Polynomial.aeval (homogeneousLinearForm v₀) :
      (MvPolynomial σ R)[X] →ₐ[MvPolynomial σ R] MvPolynomial σ A₀) := by
  let G : MvPolynomial σ A₀ →+* MvPolynomial σ A := MvPolynomial.map g.toRingHom
  let U : (MvPolynomial σ R)[X] →+* (MvPolynomial σ K)[X] :=
    Polynomial.mapRingHom (MvPolynomial.map (algebraMap R K))
  let f₀ := (Polynomial.aeval (homogeneousLinearForm v₀) :
    (MvPolynomial σ R)[X] →ₐ[MvPolynomial σ R] MvPolynomial σ A₀)
  let f := (Polynomial.aeval (homogeneousLinearForm v) :
    (MvPolynomial σ K)[X] →ₐ[MvPolynomial σ K] MvPolynomial σ A)
  have hcomp : G.comp f₀.toRingHom = f.toRingHom.comp U := by
    apply Polynomial.ringHom_ext
    · intro p
      change G (f₀ (C p)) = f (U (C p))
      simp only [f₀, f, U, Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.aeval_C]
      simp only [MvPolynomial.algebraMap_def, G, MvPolynomial.map_map]
      have hsc : g.toRingHom.comp (algebraMap R A₀) =
          (algebraMap K A).comp (algebraMap R K) := by
        ext r
        exact (g.commutes r).trans (IsScalarTower.algebraMap_apply R K A r)
      exact congrArg (fun h : R →+* A => MvPolynomial.map h p) hsc
    · change G (f₀ X) = f (U X)
      simp only [f₀, f, U, Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.aeval_X]
      simp only [G, homogeneousLinearForm, map_sum, map_mul,
        MvPolynomial.map_C, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hv]
  have hU : Function.Injective U :=
    Polynomial.map_injective _ (MvPolynomial.map_injective (algebraMap R K) (FaithfulSMul.algebraMap_injective R K))
  intro p q hpq
  apply hU
  apply hdom
  have hp := DFunLike.congr_fun hcomp p
  have hq := DFunLike.congr_fun hcomp q
  change G (f₀ p) = f (U p) at hp
  change G (f₀ q) = f (U q) at hq
  exact hp.symm.trans ((congrArg G hpq).trans hq)
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
public def polynomialQuotientBaseChange {R K n : Type*} [CommRing R] [CommRing K]
    [Algebra R K] (I : Ideal (MvPolynomial n R)) :
    (K ⊗[R] (MvPolynomial n R ⧸ I)) ≃ₐ[K]
      MvPolynomial n K ⧸ I.map (MvPolynomial.map (algebraMap R K)) := by
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := n) R K
  refine (Algebra.TensorProduct.tensorQuotientEquiv K (MvPolynomial n R) K I).trans
    (Ideal.quotientEquivAlg _ _ e ?_)
  change I.map (MvPolynomial.map (algebraMap R K)) =
    (I.map (Algebra.TensorProduct.includeRight : MvPolynomial n R →ₐ[R]
      K ⊗[R] MvPolynomial n R).toRingHom).map e.toRingHom
  rw [Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro p
  change MvPolynomial.map (algebraMap R K) p = e (1 ⊗ₜ[R] p)
  simp [e]
theorem countable_polynomial_model {K A : Type} [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (c : Set K) (hc : c.Countable) :
    ∃ (S : Subfield K), Countable S ∧ c ⊆ S ∧
      ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) S)),
        Nonempty ((K ⊗[S] (MvPolynomial (Fin n) S ⧸ I)) ≃ₐ[K] A) := by
  classical
  let : Algebra.FinitePresentation K A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨n, I, e, q, hq⟩ := Algebra.FinitePresentation.iff.mp
    (inferInstance : Algebra.FinitePresentation K A)
  let d : Finset K := q.biUnion MvPolynomial.coeffs
  let S := Subfield.closure (c ∪ (d : Set K))
  have hcount : Countable S := Cardinal.mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le
      ((hc.union d.countable_toSet).le_aleph0) le_rfl))
  refine ⟨S, hcount, fun x hx => Subfield.subset_closure (Or.inl hx), n,
    I.comap (MvPolynomial.map S.subtype), ?_⟩
  have hI : (I.comap (MvPolynomial.map S.subtype)).map (MvPolynomial.map S.subtype) = I := by
    apply le_antisymm Ideal.map_comap_le
    rw [← hq]
    apply Ideal.span_le.mpr
    intro p hp
    have hpS : p ∈ Set.range (MvPolynomial.map S.subtype) := by
      apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
      intro x hx
      refine ⟨⟨x, Subfield.subset_closure (Or.inr ?_)⟩, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨p, hp, hx⟩
    obtain ⟨p₀, rfl⟩ := hpS
    apply Ideal.mem_map_of_mem
    exact Ideal.subset_span hp
  let e₀ := polynomialQuotientBaseChange (K := K) (I.comap (MvPolynomial.map S.subtype))
  exact ⟨e₀.trans ((Ideal.quotientEquivAlgOfEq K hI).trans e)⟩
lemma polynomialQuotientBaseChange_tmul {R K n : Type*} [CommRing R] [CommRing K]
    [Algebra R K] (I : Ideal (MvPolynomial n R)) (p : MvPolynomial n R) :
    polynomialQuotientBaseChange (K := K) I ((1 : K) ⊗ₜ[R] Ideal.Quotient.mk I p) =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap R K) p) := by
  simp [polynomialQuotientBaseChange, Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul]
theorem countable_model_with_elements {K A : Type} [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] {k : ℕ} (v : Fin k → A)
    (c : Set K) (hc : c.Countable) :
    ∃ (S : Subfield K), Countable S ∧ c ⊆ S ∧
      ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) S))
        (e : (K ⊗[S] (MvPolynomial (Fin n) S ⧸ I)) ≃ₐ[K] A)
        (v₀ : Fin k → MvPolynomial (Fin n) S ⧸ I),
        ∀ i, e (1 ⊗ₜ[S] v₀ i) = v i := by
  classical
  let : Algebra.FinitePresentation K A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨n, I, e, q, hq⟩ := Algebra.FinitePresentation.iff.mp
    (inferInstance : Algebra.FinitePresentation K A)
  have hp : ∀ i, ∃ p : MvPolynomial (Fin n) K, e (Ideal.Quotient.mk I p) = v i := by
    intro i
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (e.symm (v i))
    exact ⟨p, by rw [hp, e.apply_symm_apply]⟩
  choose p hp using hp
  let d : Finset K := (q.biUnion MvPolynomial.coeffs) ∪
    (Finset.univ.biUnion fun i => (p i).coeffs)
  let S := Subfield.closure (c ∪ (d : Set K))
  have hcount : Countable S := Cardinal.mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le
      ((hc.union d.countable_toSet).le_aleph0) le_rfl))
  have lift_poly (f : MvPolynomial (Fin n) K) (hf : f.coeffs ⊆ d) :
      ∃ f₀ : MvPolynomial (Fin n) S, MvPolynomial.map S.subtype f₀ = f := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro x hx
    exact ⟨⟨x, Subfield.subset_closure (Or.inr (hf hx))⟩, rfl⟩
  let I₀ := I.comap (MvPolynomial.map S.subtype)
  have hI : I₀.map (MvPolynomial.map S.subtype) = I := by
    apply le_antisymm Ideal.map_comap_le
    rw [← hq]
    apply Ideal.span_le.mpr
    intro f hf
    obtain ⟨f₀, rfl⟩ := lift_poly f (fun x hx => Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨f, hf, hx⟩))
    apply Ideal.mem_map_of_mem
    exact Ideal.subset_span hf
  have hp₀ : ∀ i, ∃ p₀ : MvPolynomial (Fin n) S, MvPolynomial.map S.subtype p₀ = p i := by
    intro i
    exact lift_poly (p i) (fun x hx => Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩))
  choose p₀ hp₀ using hp₀
  let e₀ := (polynomialQuotientBaseChange (K := K) I₀).trans
    ((Ideal.quotientEquivAlgOfEq K hI).trans e)
  refine ⟨S, hcount, fun x hx => Subfield.subset_closure (Or.inl hx), n, I₀, e₀,
    fun i => Ideal.Quotient.mk I₀ (p₀ i), ?_⟩
  intro i
  change e ((Ideal.quotientEquivAlgOfEq K hI)
    (polynomialQuotientBaseChange I₀ (1 ⊗ₜ[S] Ideal.Quotient.mk I₀ (p₀ i)))) = _
  rw [polynomialQuotientBaseChange_tmul]
  change e ((Ideal.quotientEquivAlgOfEq K hI)
    (Ideal.Quotient.mk _ (MvPolynomial.map S.subtype (p₀ i)))) = _
  rw [Ideal.quotientEquivAlgOfEq_mk]
  rw [hp₀, hp]
end
end MaximalSeshadri.BertiniIntegral
end
end
end
section -- MOD 43: OAI.AlgebraicGeometry.Seshadri.Bertini.Descent
section
noncomputable section
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
public def doubleBaseChange {R K A : Type*} [CommRing R] [CommRing K] [CommRing A]
    [Algebra R K] [Algebra R A] :
    (K ⊗[R] (A ⊗[R] A)) ≃ₐ[K] ((K ⊗[R] A) ⊗[K] (K ⊗[R] A)) :=
  (Algebra.TensorProduct.assoc R R K K A A).symm.trans
    (Algebra.TensorProduct.cancelBaseChange R K K (K ⊗[R] A) A).symm
@[simp] lemma doubleBaseChange_tmul {R K A : Type*} [CommRing R] [CommRing K] [CommRing A]
    [Algebra R K] [Algebra R A] (k : K) (a b : A) :
    (doubleBaseChange (R := R) (K := K) (A := A)) (k ⊗ₜ[R] (a ⊗ₜ[R] b)) =
      (k ⊗ₜ[R] a) ⊗ₜ[K] ((1 : K) ⊗ₜ[R] b) := by
  simp [doubleBaseChange]
lemma faithfullyFlat_dvd_iff {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] (a b : R) :
    algebraMap R S a ∣ algebraMap R S b ↔ a ∣ b := by
  have h := Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) (Ideal.span {a})
  have hm := congrArg (fun I : Ideal R => b ∈ I) h
  simpa only [Ideal.mem_comap, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton] using (Iff.of_eq hm)
theorem scalar_regular_pair_descent {R K A : Type*} [Field R] [Field K] [Algebra R K]
    [CommRing A] [Algebra R A] (a b : A)
    (hab : ∀ t : K ⊗[R] A, (1 : K) ⊗ₜ[R] a ∣ ((1 : K) ⊗ₜ[R] b) * t →
      (1 : K) ⊗ₜ[R] a ∣ t) :
    ∀ t : A, a ∣ b * t → a ∣ t := by
  intro t ht
  let e := Algebra.TensorProduct.comm R A K
  apply (faithfullyFlat_dvd_iff (S := A ⊗[R] K) a t).mp
  change a ⊗ₜ[R] (1 : K) ∣ t ⊗ₜ[R] (1 : K)
  apply (map_dvd_iff e).mp
  simp only [e, Algebra.TensorProduct.comm_tmul]
  apply hab
  obtain ⟨u, hu⟩ := ht
  refine ⟨(1 : K) ⊗ₜ[R] u, ?_⟩
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← hu]
lemma scalar_model_injective {R K A : Type*} [Field R] [Field K] [Algebra R K]
    [CommRing A] [Algebra R A] :
    Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[R] K ⊗[R] A) :=
  Module.FaithfullyFlat.tensorProduct_mk_injective A
theorem model_line_conditions {R K A A₀ : Type*} [Field R] [Field K] [Algebra R K]
    [CommRing A] [Algebra K A] [Algebra R A] [IsScalarTower R K A]
    [IsDomain A] [IsDomain (A ⊗[K] A)] [CommRing A₀] [Algebra R A₀]
    (e : (K ⊗[R] A₀) ≃ₐ[K] A) (a₀ b₀ : A₀) (a b : A)
    (hea : e (1 ⊗ₜ[R] a₀) = a) (heb : e (1 ⊗ₜ[R] b₀) = b)
    (hb : Transcendental K b)
    (ha : a ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] a ≠ 0)
    (hab : ∀ r : A ⊗[K] A,
      (a ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] a) ∣
        (b ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] b) * r →
      (a ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] a) ∣ r) :
    IsDomain A₀ ∧ IsDomain (A₀ ⊗[R] A₀) ∧ Transcendental R b₀ ∧
      (a₀ ⊗ₜ[R] (1 : A₀) - (1 : A₀) ⊗ₜ[R] a₀ ≠ 0) ∧
      (∀ r : A₀ ⊗[R] A₀,
        (a₀ ⊗ₜ[R] (1 : A₀) - (1 : A₀) ⊗ₜ[R] a₀) ∣
          (b₀ ⊗ₜ[R] (1 : A₀) - (1 : A₀) ⊗ₜ[R] b₀) * r →
        (a₀ ⊗ₜ[R] (1 : A₀) - (1 : A₀) ⊗ₜ[R] a₀) ∣ r) := by
  let g : A₀ →ₐ[R] A := (e.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight
  have hg : Function.Injective g := e.injective.comp scalar_model_injective
  let eD := (doubleBaseChange (R := R) (K := K) (A := A₀)).trans
    (Algebra.TensorProduct.congr e e)
  have hd (x : A₀) :
      eD ((1 : K) ⊗ₜ[R] (x ⊗ₜ[R] (1 : A₀) - (1 : A₀) ⊗ₜ[R] x)) =
        g x ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] g x := by
    simp only [TensorProduct.tmul_sub, map_sub, eD, AlgEquiv.trans_apply,
      doubleBaseChange_tmul, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom]
    have he1 : e ((1 : K) ⊗ₜ[R] (1 : A₀)) = 1 := e.map_one
    rw [he1]
    rfl
  have hga : g a₀ = a := hea
  have hgb : g b₀ = b := heb
  have hdom : IsDomain (A₀ ⊗[R] A₀) := by
    let : IsDomain (K ⊗[R] (A₀ ⊗[R] A₀)) := eD.injective.isDomain eD.toRingHom
    exact scalar_model_injective.isDomain
      (Algebra.TensorProduct.includeRight : A₀ ⊗[R] A₀ →ₐ[R] K ⊗[R] (A₀ ⊗[R] A₀)).toRingHom
  refine ⟨hg.isDomain g.toRingHom, hdom, ?_, ?_, ?_⟩
  · intro h
    apply hb
    rw [← hgb]
    exact (IsAlgebraic.algHom g h).tower_top K
  · intro hz
    apply ha
    rw [← hga, ← hd, hz, TensorProduct.tmul_zero, map_zero]
  · apply scalar_regular_pair_descent (R := R) (K := K)
    intro t ht
    apply (map_dvd_iff eD).mp
    rw [hd, hga]
    apply hab
    have hh := map_dvd eD ht
    simpa only [map_mul, hd, hga, hgb] using hh
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
open Polynomial
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (Polynomial R) (Polynomial S) := Polynomial.algebra R S
local instance (priority := 1100) {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] : Algebra R (Polynomial A) := Polynomial.algebraOfAlgebra
theorem domain_hyperplane_equation_transport {R K A A₀ σ : Type*}
    [Field R] [Field K] [Algebra R K] [CommRing A] [Algebra K A]
    [CommRing A₀] [Algebra R A₀] [Fintype σ]
    (e : (K ⊗[R] A₀) ≃ₐ[K] A) (v₀ : σ → A₀) (v : σ → A)
    (hv : ∀ i, e (1 ⊗ₜ[R] v₀ i) = v i) (α : σ → K) (β : K)
    [IsDomain ((K ⊗[R] A₀) ⧸ Ideal.span {β ⊗ₜ[R] (1 : A₀) - ∑ i, α i ⊗ₜ[R] v₀ i})] :
    IsDomain (A ⧸ Ideal.span {algebraMap K A β - ∑ i, algebraMap K A (α i) * v i}) := by
  let J : Ideal (K ⊗[R] A₀) := Ideal.span {β ⊗ₜ[R] (1 : A₀) - ∑ i, α i ⊗ₜ[R] v₀ i}
  have he1 (k : K) : e (k ⊗ₜ[R] (1 : A₀)) = algebraMap K A k := e.commutes k
  have het (i : σ) : e (α i ⊗ₜ[R] v₀ i) = algebraMap K A (α i) * v i := by
    have ht : α i ⊗ₜ[R] v₀ i = (α i ⊗ₜ[R] (1 : A₀)) * ((1 : K) ⊗ₜ[R] v₀ i) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [ht, map_mul, he1, hv]
  let J' : Ideal A := Ideal.span {algebraMap K A β - ∑ i, algebraMap K A (α i) * v i}
  have hJ : J' = J.map e.toRingHom := by
    change Ideal.span {_} = (Ideal.span {_}).map e.toRingHom
    rw [Ideal.map_span, Set.image_singleton]
    congr 1
    change _ = {e (β ⊗ₜ[R] (1 : A₀) - ∑ i, α i ⊗ₜ[R] v₀ i)}
    rw [map_sub, map_sum, he1]
    simp only [het]
  let eQ := Ideal.quotientEquivAlg J J' e hJ
  exact eQ.symm.injective.isDomain eQ.symm.toRingHom
theorem integral_hyperplane_section_over_model {R K A A₀ σ : Type}
    [Field R] [Countable R] [CharZero R] [Field K] [CharZero K]
    [Algebra R K] [IsAlgClosed K] [Uncountable K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra R A]
    [IsScalarTower R K A] [IsDomain (A ⊗[K] A)]
    [CommRing A₀] [Algebra R A₀] [Fintype σ]
    (e : (K ⊗[R] A₀) ≃ₐ[K] A) (v₀ : σ → A₀) (v : σ → A)
    (hv : ∀ i, e (1 ⊗ₜ[R] v₀ i) = v i)
    (hdom : Function.Injective (Polynomial.aeval (homogeneousLinearForm v) :
      (MvPolynomial σ K)[X] →ₐ[MvPolynomial σ K] MvPolynomial σ A))
    (i j : σ) (hji : j ≠ i) (hj : Transcendental K (v j))
    (hi : v i ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v i ≠ 0)
    (hij : ∀ r : A ⊗[K] A,
      (v i ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v i) ∣
        (v j ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v j) * r →
      (v i ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v i) ∣ r) :
    ∃ f : (MvPolynomial σ R)[X] →ₐ[R] K, Function.Injective f ∧
      IsDomain (A ⧸ Ideal.span {algebraMap K A (f X) -
        ∑ k, algebraMap K A (f (C (MvPolynomial.X k))) * v k}) := by
  obtain ⟨hA₀, hD₀, _, hi₀, hij₀⟩ := model_line_conditions (R := R) (K := K)
    (A := A) (A₀ := A₀) e (v₀ i) (v₀ j) (v i) (v j) (hv i) (hv j) hj hi hij
  let : IsDomain A₀ := hA₀
  let : IsDomain (A₀ ⊗[R] A₀) := hD₀
  let g : A₀ →ₐ[R] A := (e.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight
  have hdom₀ := hyperplane_injective_descent (R := R) (K := K) (A := A) (A₀ := A₀)
    g v₀ v hv hdom
  obtain ⟨f, hf, hd⟩ := countable_hyperplane_integral_equation (R := R) (K := K)
    (A := A₀) v₀ hdom₀ i j hji hi₀ hij₀
  let := hd
  exact ⟨f, hf, domain_hyperplane_equation_transport (R := R) (K := K) (A := A)
    (A₀ := A₀) e v₀ v hv (fun k => f (C (MvPolynomial.X k))) (f X)⟩
theorem integral_hyperplane_section {K A : Type} {n : ℕ}
    [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    [IsDomain (A ⊗[K] A)] (v : Fin n → A)
    (hdom : Function.Injective (Polynomial.aeval (homogeneousLinearForm v) :
      (MvPolynomial (Fin n) K)[X] →ₐ[MvPolynomial (Fin n) K] MvPolynomial (Fin n) A))
    (i j : Fin n) (hji : j ≠ i) (hj : Transcendental K (v j))
    (hi : v i ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v i ≠ 0)
    (hij : ∀ r : A ⊗[K] A,
      (v i ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v i) ∣
        (v j ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v j) * r →
      (v i ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v i) ∣ r)
    (c : Set K) (hc : c.Countable) :
    ∃ (S : Subfield K), Countable S ∧ c ⊆ S ∧
      ∃ f : (MvPolynomial (Fin n) S)[X] →ₐ[S] K, Function.Injective f ∧
        IsDomain (A ⧸ Ideal.span {algebraMap K A (f X) -
          ∑ k, algebraMap K A (f (C (MvPolynomial.X k))) * v k}) := by
  classical
  obtain ⟨S, hS, hcS, m, I, e, v₀, hv⟩ := countable_model_with_elements v c hc
  let : Countable S := hS
  let A₀ := MvPolynomial (Fin m) S ⧸ I
  obtain ⟨f, hf, hd⟩ := integral_hyperplane_section_over_model (R := S) (K := K)
    (A := A) (A₀ := A₀) e v₀ v hv hdom i j hji hj hi hij
  exact ⟨S, hS, hcS, f, hf, hd⟩
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
open Polynomial
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (Polynomial R) (Polynomial S) := Polynomial.algebra R S
local instance (priority := 1100) {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] : Algebra R (Polynomial A) := Polynomial.algebraOfAlgebra
theorem etale_integral_hyperplane_section {K A ι : Type} {n : ℕ} [Field K] [CharZero K]
    [IsAlgClosed K] [Uncountable K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A]
    [Algebra (MvPolynomial ι K) A] [IsScalarTower K (MvPolynomial ι K) A]
    [Algebra.Etale (MvPolynomial ι K) A]
    (v : Fin n → A) (i j : Fin n) (a b : ι) (hab : a ≠ b)
    (hvi : v i = algebraMap (MvPolynomial ι K) A (MvPolynomial.X a))
    (hvj : v j = algebraMap (MvPolynomial ι K) A (MvPolynomial.X b)) (c : Set K) (hc : c.Countable) :
    ∃ (S : Subfield K), Countable S ∧ c ⊆ S ∧
      ∃ f : (MvPolynomial (Fin n) S)[X] →ₐ[S] K, Function.Injective f ∧
        IsDomain (A ⧸ Ideal.span {algebraMap K A (f X) -
          ∑ k, algebraMap K A (f (C (MvPolynomial.X k))) * v k}) := by
  classical
  let : IsDomain (A ⊗[K] A) := tensorProduct_isDomain_general
  let φ : MvPolynomial ι K →ₐ[K] A := IsScalarTower.toAlgHom K (MvPolynomial ι K) A
  have hφ : φ.Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  obtain ⟨hr, hreg⟩ := chartDifference_regular_pair φ hφ a b hab
  let δ : Derivation K A A :=
    (etaleCotangentCoordinate (K := K) (A := A) a).compDer (KaehlerDifferential.D K A)
  have hδi : δ (v i) = 1 := by
    rw [hvi]
    simp [δ]
  have hδj : δ (v j) = 0 := by
    rw [hvj]
    change etaleCotangentCoordinate a
      (KaehlerDifferential.D K A (algebraMap (MvPolynomial ι K) A (MvPolynomial.X b))) = 0
    simp [hab.symm]
  have hji : j ≠ i := by
    rintro rfl
    exact one_ne_zero (hδi.symm.trans hδj)
  let δb : Derivation K A A :=
    (etaleCotangentCoordinate (K := K) (A := A) b).compDer (KaehlerDifferential.D K A)
  have hδb : δb (v j) = 1 := by
    rw [hvj]
    simp [δb]
  have hj : Transcendental K (v j) := transcendental_iff_injective.mpr
    (aeval_injective_of_derivation (FaithfulSMul.algebraMap_injective K A)
      δb (v j) (hδb ▸ one_ne_zero))
  apply integral_hyperplane_section v
    (hyperplane_aeval_injective v δ i (hδi ▸ one_ne_zero)) i j hji hj
  · rw [hvi]
    intro hz
    have hz' : φ (MvPolynomial.X a) ⊗ₜ[K] (1 : A) -
        (1 : A) ⊗ₜ[K] φ (MvPolynomial.X a) = 0 := hz
    have : (1 : A ⊗[K] A) = 0 := hr (by rw [hz']; simp)
    exact one_ne_zero this
  · simpa only [hvi, hvj, φ, IsScalarTower.coe_toAlgHom'] using hreg
  · exact hc
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open Polynomial
open scoped TensorProduct
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (Polynomial R) (Polynomial S) := Polynomial.algebra R S
local instance (priority := 1100) {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] : Algebra R (Polynomial A) := Polynomial.algebraOfAlgebra
theorem hyperplane_integral_fiber_of_injective {R K A σ : Type}
    [Field R] [CharZero R] [Field K] [Algebra R K]
    [CommRing A] [IsDomain A] [Algebra R A] [Fintype σ]
    [IsDomain (A ⊗[R] A)] (v : σ → A)
    (hdom : Function.Injective (Polynomial.aeval (homogeneousLinearForm v) :
      (MvPolynomial σ R)[X] →ₐ[MvPolynomial σ R] MvPolynomial σ A))
    (i j : σ) (hji : j ≠ i)
    (hi : v i ⊗ₜ[R] (1 : A) - (1 : A) ⊗ₜ[R] v i ≠ 0)
    (hij : ∀ r : A ⊗[R] A,
      (v i ⊗ₜ[R] (1 : A) - (1 : A) ⊗ₜ[R] v i) ∣
        (v j ⊗ₜ[R] (1 : A) - (1 : A) ⊗ₜ[R] v j) * r →
      (v i ⊗ₜ[R] (1 : A) - (1 : A) ⊗ₜ[R] v i) ∣ r)
    (f : (MvPolynomial σ R)[X] →ₐ[R] K) (hf : Function.Injective f) :
    let := hyperplaneFamilyAlgebra (K := R) v
    let := f.toRingHom.toAlgebra
    IsDomain (K ⊗[(MvPolynomial σ R)[X]] MvPolynomial σ A) := by
  let := hyperplaneFamilyAlgebra (K := R) v
  let P := (MvPolynomial σ R)[X]
  let : Algebra P K := f.toRingHom.toAlgebra
  let F := FractionRing P
  let g : F →+* K := IsFractionRing.lift (g := f.toRingHom) hf
  let : Algebra F K := g.toAlgebra
  let : IsScalarTower P F K := IsScalarTower.of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap hf x).symm
  let : IsDomain ((F ⊗[P] MvPolynomial σ A) ⊗[F] K) :=
    hyperplaneFamily_geometricGeneric_of_injective (E := K) v hdom i j hji hi hij
  let e₁ := Algebra.TensorProduct.comm F K (F ⊗[P] MvPolynomial σ A)
  let : IsDomain (K ⊗[F] (F ⊗[P] MvPolynomial σ A)) := e₁.injective.isDomain e₁.toRingHom
  let e := Algebra.TensorProduct.cancelBaseChange P F K K (MvPolynomial σ A)
  exact e.symm.injective.isDomain e.symm.toRingHom
theorem hyperplane_integral_equation_of_injective {R K A σ : Type}
    [Field R] [CharZero R] [Field K] [Algebra R K]
    [CommRing A] [IsDomain A] [Algebra R A] [Fintype σ]
    [IsDomain (A ⊗[R] A)] (v : σ → A)
    (hdom : Function.Injective (Polynomial.aeval (homogeneousLinearForm v) :
      (MvPolynomial σ R)[X] →ₐ[MvPolynomial σ R] MvPolynomial σ A))
    (i j : σ) (hji : j ≠ i)
    (hi : v i ⊗ₜ[R] (1 : A) - (1 : A) ⊗ₜ[R] v i ≠ 0)
    (hij : ∀ r : A ⊗[R] A,
      (v i ⊗ₜ[R] (1 : A) - (1 : A) ⊗ₜ[R] v i) ∣
        (v j ⊗ₜ[R] (1 : A) - (1 : A) ⊗ₜ[R] v j) * r →
      (v i ⊗ₜ[R] (1 : A) - (1 : A) ⊗ₜ[R] v i) ∣ r)
    (f : (MvPolynomial σ R)[X] →ₐ[R] K) (hf : Function.Injective f) :
    IsDomain ((K ⊗[R] A) ⧸ Ideal.span {f X ⊗ₜ[R] (1 : A) -
      ∑ k, f (C (MvPolynomial.X k)) ⊗ₜ[R] v k}) := by
  let := hyperplaneFamilyAlgebra (K := R) v
  let P := (MvPolynomial σ R)[X]
  let : Algebra P K := f.toRingHom.toAlgebra
  let f₁ : MvPolynomial σ R →ₐ[R] K := f.comp Polynomial.CAlgHom
  let : Algebra (MvPolynomial σ R) K := f₁.toRingHom.toAlgebra
  let : IsScalarTower R (MvPolynomial σ R) K :=
    IsScalarTower.of_algebraMap_eq fun s => (f₁.commutes s).symm
  let : IsScalarTower (MvPolynomial σ R) P K :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsDomain (K ⊗[P] MvPolynomial σ A) :=
    hyperplane_integral_fiber_of_injective v hdom i j hji hi hij f hf
  obtain ⟨q⟩ := hyperplane_specialization_equiv (R := R) (K := K) v
  exact q.symm.injective.isDomain q.symm.toRingHom
end
end MaximalSeshadri.BertiniIntegral
end
end
end
section -- MOD 44: OAI.AlgebraicGeometry.Seshadri.Bertini.SimultaneousHyperplanes
section
noncomputable section
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open Polynomial
open scoped TensorProduct
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (Polynomial R) (Polynomial S) := Polynomial.algebra R S
local instance (priority := 1100) {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] : Algebra R (Polynomial A) := Polynomial.algebraOfAlgebra
theorem generic_hyperplane_section_over_model {R K A A₀ σ : Type}
    [Field R] [CharZero R] [Field K] [CharZero K]
    [Algebra R K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra R A]
    [IsScalarTower R K A] [IsDomain (A ⊗[K] A)]
    [CommRing A₀] [Algebra R A₀] [Fintype σ]
    (e : (K ⊗[R] A₀) ≃ₐ[K] A) (v₀ : σ → A₀) (v : σ → A)
    (hv : ∀ i, e (1 ⊗ₜ[R] v₀ i) = v i)
    (hdom : Function.Injective (Polynomial.aeval (homogeneousLinearForm v) :
      (MvPolynomial σ K)[X] →ₐ[MvPolynomial σ K] MvPolynomial σ A))
    (i j : σ) (hji : j ≠ i) (hj : Transcendental K (v j))
    (hi : v i ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v i ≠ 0)
    (hij : ∀ r : A ⊗[K] A,
      (v i ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v i) ∣
        (v j ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v j) * r →
      (v i ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v i) ∣ r) :
    ∀ f : (MvPolynomial σ R)[X] →ₐ[R] K, Function.Injective f →
      IsDomain (A ⧸ Ideal.span {algebraMap K A (f X) -
        ∑ k, algebraMap K A (f (C (MvPolynomial.X k))) * v k}) := by
  intro f hf
  obtain ⟨hA₀, hD₀, _, hi₀, hij₀⟩ := model_line_conditions (R := R) (K := K)
    (A := A) (A₀ := A₀) e (v₀ i) (v₀ j) (v i) (v j) (hv i) (hv j) hj hi hij
  let : IsDomain A₀ := hA₀
  let : IsDomain (A₀ ⊗[R] A₀) := hD₀
  let g : A₀ →ₐ[R] A := (e.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight
  have hdom₀ := hyperplane_injective_descent (R := R) (K := K) (A := A) (A₀ := A₀)
    g v₀ v hv hdom
  let := hyperplane_integral_equation_of_injective (R := R) (K := K)
    (A := A₀) v₀ hdom₀ i j hji hi₀ hij₀ f hf
  exact domain_hyperplane_equation_transport (R := R) (K := K) (A := A)
    (A₀ := A₀) e v₀ v hv (fun k => f (C (MvPolynomial.X k))) (f X)
theorem generic_hyperplane_section {K A : Type} {n : ℕ}
    [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    [IsDomain (A ⊗[K] A)] (v : Fin n → A)
    (hdom : Function.Injective (Polynomial.aeval (homogeneousLinearForm v) :
      (MvPolynomial (Fin n) K)[X] →ₐ[MvPolynomial (Fin n) K] MvPolynomial (Fin n) A))
    (i j : Fin n) (hji : j ≠ i) (hj : Transcendental K (v j))
    (hi : v i ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v i ≠ 0)
    (hij : ∀ r : A ⊗[K] A,
      (v i ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v i) ∣
        (v j ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v j) * r →
      (v i ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v i) ∣ r)
    (c : Set K) (hc : c.Countable) :
    ∃ (S : Subfield K), Countable S ∧ c ⊆ S ∧
      ∀ f : (MvPolynomial (Fin n) S)[X] →ₐ[S] K, Function.Injective f →
        IsDomain (A ⧸ Ideal.span {algebraMap K A (f X) -
          ∑ k, algebraMap K A (f (C (MvPolynomial.X k))) * v k}) := by
  classical
  obtain ⟨S, hS, hcS, m, I, e, v₀, hv⟩ := countable_model_with_elements v c hc
  let : Countable S := hS
  let A₀ := MvPolynomial (Fin m) S ⧸ I
  refine ⟨S, hS, hcS, ?_⟩
  exact generic_hyperplane_section_over_model (R := S) (K := K)
    (A := A) (A₀ := A₀) e v₀ v hv hdom i j hji hj hi hij
theorem etale_generic_hyperplane_section {K A ι : Type} {n : ℕ} [Field K] [CharZero K]
    [IsAlgClosed K] [Uncountable K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A]
    [Algebra (MvPolynomial ι K) A] [IsScalarTower K (MvPolynomial ι K) A]
    [Algebra.Etale (MvPolynomial ι K) A]
    (v : Fin n → A) (i j : Fin n) (a b : ι) (hab : a ≠ b)
    (hvi : v i = algebraMap (MvPolynomial ι K) A (MvPolynomial.X a))
    (hvj : v j = algebraMap (MvPolynomial ι K) A (MvPolynomial.X b)) (c : Set K) (hc : c.Countable) :
    ∃ (S : Subfield K), Countable S ∧ c ⊆ S ∧
      ∀ f : (MvPolynomial (Fin n) S)[X] →ₐ[S] K, Function.Injective f →
        IsDomain (A ⧸ Ideal.span {algebraMap K A (f X) -
          ∑ k, algebraMap K A (f (C (MvPolynomial.X k))) * v k}) := by
  classical
  let : IsDomain (A ⊗[K] A) := tensorProduct_isDomain_general
  let φ : MvPolynomial ι K →ₐ[K] A := IsScalarTower.toAlgHom K (MvPolynomial ι K) A
  have hφ : φ.Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  obtain ⟨hr, hreg⟩ := chartDifference_regular_pair φ hφ a b hab
  let δ : Derivation K A A :=
    (etaleCotangentCoordinate (K := K) (A := A) a).compDer (KaehlerDifferential.D K A)
  have hδi : δ (v i) = 1 := by
    rw [hvi]
    simp [δ]
  have hδj : δ (v j) = 0 := by
    rw [hvj]
    change etaleCotangentCoordinate a
      (KaehlerDifferential.D K A (algebraMap (MvPolynomial ι K) A (MvPolynomial.X b))) = 0
    simp [hab.symm]
  have hji : j ≠ i := by
    rintro rfl
    exact one_ne_zero (hδi.symm.trans hδj)
  let δb : Derivation K A A :=
    (etaleCotangentCoordinate (K := K) (A := A) b).compDer (KaehlerDifferential.D K A)
  have hδb : δb (v j) = 1 := by
    rw [hvj]
    simp [δb]
  have hj : Transcendental K (v j) := transcendental_iff_injective.mpr
    (aeval_injective_of_derivation (FaithfulSMul.algebraMap_injective K A)
      δb (v j) (hδb ▸ one_ne_zero))
  apply generic_hyperplane_section v
    (hyperplane_aeval_injective v δ i (hδi ▸ one_ne_zero)) i j hji hj
  · rw [hvi]
    intro hz
    have hz' : φ (MvPolynomial.X a) ⊗ₜ[K] (1 : A) -
        (1 : A) ⊗ₜ[K] φ (MvPolynomial.X a) = 0 := hz
    have : (1 : A ⊗[K] A) = 0 := hr (by rw [hz']; simp)
    exact one_ne_zero this
  · simpa only [hvi, hvj, φ, IsScalarTower.coe_toAlgHom'] using hreg
  · exact hc
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open Polynomial
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (Polynomial R) (Polynomial S) := Polynomial.algebra R S
local instance (priority := 1100) {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] : Algebra R (Polynomial A) := Polynomial.algebraOfAlgebra
variable {K σ : Type} [Field K]
public def restrictHyperplaneHom {S T : Subfield K} (h : S ≤ T)
    (f : (MvPolynomial σ T)[X] →ₐ[T] K) : (MvPolynomial σ S)[X] →ₐ[S] K where
  toRingHom := f.toRingHom.comp (Polynomial.mapRingHom (MvPolynomial.map (Subfield.inclusion h)))
  commutes' s := by
    change f (Polynomial.map (MvPolynomial.map (Subfield.inclusion h))
      (C (MvPolynomial.C s))) = (s : K)
    simp only [map_C, MvPolynomial.map_C]
    exact f.commutes (Subfield.inclusion h s)
lemma restrictHyperplaneHom_injective {S T : Subfield K} (h : S ≤ T)
    (f : (MvPolynomial σ T)[X] →ₐ[T] K) (hf : Function.Injective f) :
    Function.Injective (restrictHyperplaneHom h f) :=
  hf.comp (Polynomial.map_injective _ (MvPolynomial.map_injective _ (Subfield.inclusion h).injective))
@[simp] lemma restrictHyperplaneHom_X {S T : Subfield K} (h : S ≤ T)
    (f : (MvPolynomial σ T)[X] →ₐ[T] K) : restrictHyperplaneHom h f X = f X := by
  change f (Polynomial.map _ X) = f X
  rw [Polynomial.map_X]
@[simp] lemma restrictHyperplaneHom_CX {S T : Subfield K} (h : S ≤ T)
    (f : (MvPolynomial σ T)[X] →ₐ[T] K) (i : σ) :
    restrictHyperplaneHom h f (C (MvPolynomial.X i)) = f (C (MvPolynomial.X i)) := by
  change f (Polynomial.map _ (C (MvPolynomial.X i))) = f (C (MvPolynomial.X i))
  simp only [map_C, MvPolynomial.map_X]
theorem common_hyperplane_field {ι : Type} [Countable ι]
    (S : ι → Subfield K) (hS : ∀ i, Countable (S i))
    (c : Set K) (hc : c.Countable) :
    ∃ T : Subfield K, Countable T ∧ c ⊆ T ∧ ∀ i, S i ≤ T := by
  let d : Set K := c ∪ ⋃ i, (S i : Set K)
  have hd : d.Countable := hc.union (Set.countable_iUnion fun i => by
    let := hS i
    exact Set.to_countable _)
  let T := Subfield.closure d
  have hT : Countable T := Cardinal.mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le hd.le_aleph0 le_rfl))
  exact ⟨T, hT, fun _ hx => Subfield.subset_closure (Or.inl hx),
    fun i _ hx => Subfield.subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨i, hx⟩))⟩
theorem simultaneous_generic_hyperplane_parameters {ι : Type} [Countable ι]
    (P : ι → (σ → K) → K → Prop)
    (hP : ∀ i, ∃ S : Subfield K, Countable S ∧
      ∀ f : (MvPolynomial σ S)[X] →ₐ[S] K, Function.Injective f →
        P i (fun k => f (C (MvPolynomial.X k))) (f X))
    (c : Set K) (hc : c.Countable) :
    ∃ T : Subfield K, Countable T ∧ c ⊆ T ∧
      ∀ f : (MvPolynomial σ T)[X] →ₐ[T] K, Function.Injective f →
        ∀ i, P i (fun k => f (C (MvPolynomial.X k))) (f X) := by
  choose S hS hP using hP
  obtain ⟨T, hT, hcT, hST⟩ := common_hyperplane_field S hS c hc
  refine ⟨T, hT, hcT, fun f hf i => ?_⟩
  simpa only [restrictHyperplaneHom_CX, restrictHyperplaneHom_X] using
    hP i (restrictHyperplaneHom (hST i) f) (restrictHyperplaneHom_injective (hST i) f hf)
theorem independent_hyperplane_parameters [Fintype σ] [IsAlgClosed K] [Uncountable K]
    (T : Subfield K) [Countable T] :
    ∃ f : (MvPolynomial σ T)[X] →ₐ[T] K, Function.Injective f := by
  let : Countable (MvPolynomial σ T) := AddMonoidAlgebra.coeff_injective.countable
  let : Countable (AddMonoidAlgebra (MvPolynomial σ T) ℕ) :=
    AddMonoidAlgebra.coeff_injective.countable
  let : Countable (MvPolynomial σ T)[X] := Polynomial.toFinsupp_injective.countable
  have hcard : Cardinal.mk (FractionRing (MvPolynomial σ T)[X]) ≤ Cardinal.mk K := by
    rw [Cardinal.mk_fractionRing]
    exact Cardinal.mk_le_aleph0.trans (le_of_lt Cardinal.aleph0_lt_mk)
  obtain ⟨g⟩ := field_embedding_over_countable (R := T) hcard
  refine ⟨g.comp (IsScalarTower.toAlgHom T (MvPolynomial σ T)[X]
    (FractionRing (MvPolynomial σ T)[X])), ?_⟩
  change Function.Injective (fun x : (MvPolynomial σ T)[X] =>
    g (algebraMap (MvPolynomial σ T)[X] (FractionRing (MvPolynomial σ T)[X]) x))
  exact g.injective.comp (IsFractionRing.injective (MvPolynomial σ T)[X] (FractionRing (MvPolynomial σ T)[X]))
end
noncomputable section
open Polynomial
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (Polynomial R) (Polynomial S) := Polynomial.algebra R S
local instance (priority := 1100) {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] : Algebra R (Polynomial A) := Polynomial.algebraOfAlgebra
theorem simultaneous_etale_integral_hyperplanes
    {K ι : Type} {n : ℕ} [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
    [Countable ι] (A σ : ι → Type) [∀ j, CommRing (A j)] [∀ j, IsDomain (A j)]
    [∀ j, Algebra K (A j)] [∀ j, Algebra.FiniteType K (A j)]
    [∀ j, Algebra (MvPolynomial (σ j) K) (A j)]
    [∀ j, IsScalarTower K (MvPolynomial (σ j) K) (A j)]
    [∀ j, Algebra.Etale (MvPolynomial (σ j) K) (A j)]
    (v : ∀ j, Fin n → A j) (i₁ i₂ : ι → Fin n) (a b : ∀ j, σ j)
    (hab : ∀ j, a j ≠ b j)
    (hva : ∀ j, v j (i₁ j) = algebraMap (MvPolynomial (σ j) K) (A j) (MvPolynomial.X (a j)))
    (hvb : ∀ j, v j (i₂ j) = algebraMap (MvPolynomial (σ j) K) (A j) (MvPolynomial.X (b j)))
    (c : Set K) (hc : c.Countable) :
    ∃ T : Subfield K, Countable T ∧ c ⊆ T ∧
      ∃ f : (MvPolynomial (Fin n) T)[X] →ₐ[T] K, Function.Injective f ∧
        ∀ j, IsDomain (A j ⧸ Ideal.span {algebraMap K (A j) (f X) -
          ∑ k, algebraMap K (A j) (f (C (MvPolynomial.X k))) * v j k}) := by
  let P (j : ι) (α : Fin n → K) (β : K) : Prop :=
    IsDomain (A j ⧸ Ideal.span {algebraMap K (A j) β - ∑ k, algebraMap K (A j) (α k) * v j k})
  have hP j : ∃ S : Subfield K, Countable S ∧
      ∀ f : (MvPolynomial (Fin n) S)[X] →ₐ[S] K, Function.Injective f →
        P j (fun k => f (C (MvPolynomial.X k))) (f X) := by
    obtain ⟨S, hS, _, h⟩ := etale_generic_hyperplane_section
      (v j) (i₁ j) (i₂ j) (a j) (b j) (hab j) (hva j) (hvb j)
      (∅ : Set K) Set.countable_empty
    exact ⟨S, hS, h⟩
  obtain ⟨T, hT, hcT, hh⟩ := simultaneous_generic_hyperplane_parameters P hP c hc
  let : Countable T := hT
  obtain ⟨f, hf⟩ := independent_hyperplane_parameters (σ := Fin n) T
  exact ⟨T, hT, hcT, f, hf, hh f hf⟩
end
end MaximalSeshadri.BertiniIntegral
end
end
end
section -- MOD 45: OAI.AlgebraicGeometry.Seshadri.Bertini.GenericSmoothness
section
noncomputable section
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open Polynomial
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (Polynomial R) (Polynomial S) := Polynomial.algebra R S
local instance (priority := 1100) {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] : Algebra R (Polynomial A) := Polynomial.algebraOfAlgebra
lemma hyperplane_parameter_polynomial_ne_zero {K σ : Type} [Field K]
    (S : Subfield K) (p : MvPolynomial (Option σ) K) (hp : p ≠ 0)
    (hcoeff : (p.coeffs : Set K) ⊆ S)
    (f : (MvPolynomial σ S)[X] →ₐ[S] K) (hf : Function.Injective f) :
    MvPolynomial.aeval ((fun o : Option σ => o.elim (f X) (fun i => f (C (MvPolynomial.X i))))) p ≠ 0 := by
  have hrange : p ∈ Set.range (MvPolynomial.map S.subtype) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro x hx
    exact ⟨⟨x, hcoeff hx⟩, rfl⟩
  obtain ⟨p₀, rfl⟩ := hrange
  let t : Option σ → K := (fun o : Option σ => o.elim (f X) (fun i => f (C (MvPolynomial.X i))))
  have he : (MvPolynomial.aeval t : MvPolynomial (Option σ) S →ₐ[S] K) =
      f.comp (MvPolynomial.optionEquivLeft S σ).toAlgHom := by
    ext i
    cases i <;> simp [t]
  have hval : MvPolynomial.aeval t (MvPolynomial.map S.subtype p₀) =
      f (MvPolynomial.optionEquivLeft S σ p₀) := by
    rw [show (MvPolynomial.aeval t (MvPolynomial.map S.subtype p₀)) =
      (MvPolynomial.aeval t : MvPolynomial (Option σ) S →ₐ[S] K) p₀ by
        simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
        rfl]
    rw [he]
    rfl
  change MvPolynomial.aeval t (MvPolynomial.map S.subtype p₀) ≠ 0
  rw [hval]
  intro hz
  have hz₀ : p₀ = 0 := (MvPolynomial.optionEquivLeft S σ).injective (hf (by simpa using hz))
  exact hp (by simp [hz₀])
end
noncomputable section
open Polynomial
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (Polynomial R) (Polynomial S) := Polynomial.algebra R S
local instance (priority := 1100) {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] : Algebra R (Polynomial A) := Polynomial.algebraOfAlgebra
theorem etale_generic_smooth_integral_hyperplane_section {K A ι : Type} {n : ℕ}
    [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    [Algebra (MvPolynomial ι K) A] [IsScalarTower K (MvPolynomial ι K) A]
    [Algebra.Etale (MvPolynomial ι K) A]
    (v : Fin n → A) (i j : Fin n) (a b : ι) (hab : a ≠ b)
    (hvi : v i = algebraMap (MvPolynomial ι K) A (MvPolynomial.X a))
    (hvj : v j = algebraMap (MvPolynomial ι K) A (MvPolynomial.X b))
    (c : Set K) (hc : c.Countable) :
    ∃ (S : Subfield K), Countable S ∧ c ⊆ S ∧
      ∀ f : (MvPolynomial (Fin n) S)[X] →ₐ[S] K, Function.Injective f →
        IsDomain (A ⧸ Ideal.span {algebraMap K A (f X) -
          ∑ k, algebraMap K A (f (C (MvPolynomial.X k))) * v k}) ∧
        Algebra.Smooth K (A ⧸ Ideal.span {algebraMap K A (f X) -
          ∑ k, algebraMap K A (f (C (MvPolynomial.X k))) * v k}) := by
  classical
  let : Algebra.FormallySmooth K A := Algebra.FormallySmooth.comp K (MvPolynomial ι K) A
  let : Algebra.Smooth K A := ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  let w : Option (Fin n) → A := fun o => o.elim 1 (fun k => -v k)
  have hw : Ideal.span (Set.range w) = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨none, rfl⟩)
  obtain ⟨p, hp, hs⟩ := MaximalSeshadri.LinearBertini.affine_bertini (K := K) w hw
  obtain ⟨S, hS, hcS, hint⟩ := etale_generic_hyperplane_section
    v i j a b hab hvi hvj (c ∪ (p.coeffs : Set K)) (hc.union (show (p.coeffs : Set K).Countable from p.coeffs.countable_toSet))
  refine ⟨S, hS, fun x hx => hcS (Or.inl hx), fun f hf => ⟨hint f hf, ?_⟩⟩
  have hcoeff : (p.coeffs : Set K) ⊆ S := fun _ hx => hcS (Or.inr hx)
  have hn := hyperplane_parameter_polynomial_ne_zero S p hp hcoeff f hf
  let t : Option (Fin n) → K := fun o => o.elim (f X) (fun k => f (C (MvPolynomial.X k)))
  have he : MaximalSeshadri.LinearBertini.specializedSection w t =
      algebraMap K A (f X) - ∑ k, algebraMap K A (f (C (MvPolynomial.X k))) * v k := by
    simp [MaximalSeshadri.LinearBertini.specializedSection, w, t, Finset.sum_neg_distrib,
      sub_eq_add_neg]
  let : Algebra.Smooth K (A ⧸ Ideal.span {MaximalSeshadri.LinearBertini.specializedSection w t}) := hs t hn
  exact Algebra.Smooth.of_equiv (Ideal.quotientEquivAlgOfEq K
    (congrArg (fun x : A => Ideal.span {x}) he))
end
noncomputable section
open Polynomial
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (Polynomial R) (Polynomial S) := Polynomial.algebra R S
local instance (priority := 1100) {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] : Algebra R (Polynomial A) := Polynomial.algebraOfAlgebra
theorem simultaneous_etale_smooth_integral_hyperplanes
    {K ι : Type} {n : ℕ} [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
    [Countable ι] (A σ : ι → Type) [∀ j, CommRing (A j)] [∀ j, IsDomain (A j)]
    [∀ j, Algebra K (A j)] [∀ j, Algebra.FiniteType K (A j)]
    [∀ j, Algebra (MvPolynomial (σ j) K) (A j)]
    [∀ j, IsScalarTower K (MvPolynomial (σ j) K) (A j)]
    [∀ j, Algebra.Etale (MvPolynomial (σ j) K) (A j)]
    (v : ∀ j, Fin n → A j) (i₁ i₂ : ι → Fin n) (a b : ∀ j, σ j)
    (hab : ∀ j, a j ≠ b j)
    (hva : ∀ j, v j (i₁ j) = algebraMap (MvPolynomial (σ j) K) (A j) (MvPolynomial.X (a j)))
    (hvb : ∀ j, v j (i₂ j) = algebraMap (MvPolynomial (σ j) K) (A j) (MvPolynomial.X (b j)))
    (c : Set K) (hc : c.Countable) :
    ∃ T : Subfield K, Countable T ∧ c ⊆ T ∧
      ∃ f : (MvPolynomial (Fin n) T)[X] →ₐ[T] K, Function.Injective f ∧
        ∀ j, IsDomain (A j ⧸ Ideal.span {algebraMap K (A j) (f X) -
          ∑ k, algebraMap K (A j) (f (C (MvPolynomial.X k))) * v j k}) ∧
          Algebra.Smooth K (A j ⧸ Ideal.span {algebraMap K (A j) (f X) -
            ∑ k, algebraMap K (A j) (f (C (MvPolynomial.X k))) * v j k}) := by
  let P (j : ι) (α : Fin n → K) (β : K) : Prop :=
    IsDomain (A j ⧸ Ideal.span {algebraMap K (A j) β - ∑ k, algebraMap K (A j) (α k) * v j k}) ∧
    Algebra.Smooth K (A j ⧸ Ideal.span {algebraMap K (A j) β - ∑ k, algebraMap K (A j) (α k) * v j k})
  have hP j : ∃ S : Subfield K, Countable S ∧
      ∀ f : (MvPolynomial (Fin n) S)[X] →ₐ[S] K, Function.Injective f →
        P j (fun k => f (C (MvPolynomial.X k))) (f X) := by
    obtain ⟨S, hS, _, h⟩ := etale_generic_smooth_integral_hyperplane_section
      (v j) (i₁ j) (i₂ j) (a j) (b j) (hab j) (hva j) (hvb j)
      (∅ : Set K) Set.countable_empty
    exact ⟨S, hS, h⟩
  obtain ⟨T, hT, hcT, hh⟩ := simultaneous_generic_hyperplane_parameters P hP c hc
  let : Countable T := hT
  obtain ⟨f, hf⟩ := independent_hyperplane_parameters (σ := Fin n) T
  exact ⟨T, hT, hcT, f, hf, hh f hf⟩
end
noncomputable section
open Polynomial
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (Polynomial R) (Polynomial S) := Polynomial.algebra R S
local instance (priority := 1100) {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] : Algebra R (Polynomial A) := Polynomial.algebraOfAlgebra
variable {K S σ : Type*} [Field K] [CommRing S] [Algebra S K]
public def hyperplaneVariable (o : Option σ) : (MvPolynomial σ S)[X] :=
  o.elim X (fun i => C (MvPolynomial.X i))
public def permuteHyperplaneHom (e : Option σ ≃ Option σ)
    (f : (MvPolynomial σ S)[X] →ₐ[S] K) : (MvPolynomial σ S)[X] →ₐ[S] K :=
  f.comp (((MvPolynomial.optionEquivLeft S σ).symm.trans
    ((MvPolynomial.renameEquiv S e).trans (MvPolynomial.optionEquivLeft S σ))).toAlgHom)
lemma permuteHyperplaneHom_injective (e : Option σ ≃ Option σ)
    (f : (MvPolynomial σ S)[X] →ₐ[S] K) (hf : Function.Injective f) :
    Function.Injective (permuteHyperplaneHom e f) :=
  hf.comp (((MvPolynomial.optionEquivLeft S σ).symm.trans
    ((MvPolynomial.renameEquiv S e).trans (MvPolynomial.optionEquivLeft S σ))).injective)
@[simp] lemma permuteHyperplaneHom_variable (e : Option σ ≃ Option σ)
    (f : (MvPolynomial σ S)[X] →ₐ[S] K) (o : Option σ) :
    permuteHyperplaneHom e f (hyperplaneVariable o) =
      f (hyperplaneVariable (e o)) := by
  have hv (a : Option σ) : MvPolynomial.optionEquivLeft S σ (MvPolynomial.X a) =
      hyperplaneVariable a := by cases a <;> simp [hyperplaneVariable]
  rw [← hv o]
  simp only [permuteHyperplaneHom, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hv]
end
noncomputable section
open Polynomial
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (Polynomial R) (Polynomial S) := Polynomial.algebra R S
local instance (priority := 1100) {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] : Algebra R (Polynomial A) := Polynomial.algebraOfAlgebra
theorem simultaneous_reindexed_generic_hyperplane_parameters
    {K σ ι : Type} [Field K] [Countable ι]
    (P : ι → (σ → K) → K → Prop)
    (hP : ∀ i, ∃ S : Subfield K, Countable S ∧
      ∀ f : (MvPolynomial σ S)[X] →ₐ[S] K, Function.Injective f →
        P i (fun k => f (C (MvPolynomial.X k))) (f X))
    (e : ι → (Option σ ≃ Option σ)) (c : Set K) (hc : c.Countable) :
    ∃ T : Subfield K, Countable T ∧ c ⊆ T ∧
      ∀ f : (MvPolynomial σ T)[X] →ₐ[T] K, Function.Injective f →
        ∀ i, P i (fun k => f (hyperplaneVariable (e i (some k))))
          (f (hyperplaneVariable (e i none))) := by
  choose S hS hProp using hP
  obtain ⟨T, hT, hcT, hST⟩ := common_hyperplane_field S hS c hc
  refine ⟨T, hT, hcT, fun f hf i => ?_⟩
  let g := restrictHyperplaneHom (hST i) f
  have hg : Function.Injective g := restrictHyperplaneHom_injective (hST i) f hf
  have he := hProp i (permuteHyperplaneHom (e i) g)
    (permuteHyperplaneHom_injective (e i) g hg)
  have hv (o : Option σ) : permuteHyperplaneHom (e i) g (hyperplaneVariable o) =
      f (hyperplaneVariable (e i o)) := by
    rw [permuteHyperplaneHom_variable]
    cases e i o <;> simp only [hyperplaneVariable, Option.elim_none, Option.elim_some]
    · exact restrictHyperplaneHom_X (hST i) f
    · exact restrictHyperplaneHom_CX (hST i) f _
  have hnone := hv none
  have hsome (k : σ) := hv (some k)
  change permuteHyperplaneHom (e i) g X = _ at hnone
  have hfun : (fun k => permuteHyperplaneHom (e i) g (C (MvPolynomial.X k))) =
      (fun k => f (hyperplaneVariable (e i (some k)))) := funext hsome
  rwa [hfun, hnone] at he
end
noncomputable section
open Polynomial
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (Polynomial R) (Polynomial S) := Polynomial.algebra R S
local instance (priority := 1100) {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] : Algebra R (Polynomial A) := Polynomial.algebraOfAlgebra
theorem simultaneous_reindexed_smooth_integral_hyperplanes
    {K ι : Type} {n : ℕ} [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
    [Countable ι] (A σ : ι → Type) [∀ j, CommRing (A j)] [∀ j, IsDomain (A j)]
    [∀ j, Algebra K (A j)] [∀ j, Algebra.FiniteType K (A j)]
    [∀ j, Algebra (MvPolynomial (σ j) K) (A j)]
    [∀ j, IsScalarTower K (MvPolynomial (σ j) K) (A j)]
    [∀ j, Algebra.Etale (MvPolynomial (σ j) K) (A j)]
    (v : ∀ j, Fin n → A j) (i₁ i₂ : ι → Fin n) (a b : ∀ j, σ j)
    (hab : ∀ j, a j ≠ b j)
    (hva : ∀ j, v j (i₁ j) = algebraMap (MvPolynomial (σ j) K) (A j) (MvPolynomial.X (a j)))
    (hvb : ∀ j, v j (i₂ j) = algebraMap (MvPolynomial (σ j) K) (A j) (MvPolynomial.X (b j)))
    (e : ι → (Option (Fin n) ≃ Option (Fin n)))
    (c : Set K) (hc : c.Countable) :
    ∃ T : Subfield K, Countable T ∧ c ⊆ T ∧
      ∃ f : (MvPolynomial (Fin n) T)[X] →ₐ[T] K, Function.Injective f ∧
        ∀ j, IsDomain (A j ⧸ Ideal.span {algebraMap K (A j) (f (hyperplaneVariable (e j none))) -
          ∑ k, algebraMap K (A j) (f (hyperplaneVariable (e j (some k)))) * v j k}) ∧
          Algebra.Smooth K (A j ⧸ Ideal.span {algebraMap K (A j) (f (hyperplaneVariable (e j none))) -
            ∑ k, algebraMap K (A j) (f (hyperplaneVariable (e j (some k)))) * v j k}) := by
  let P (j : ι) (α : Fin n → K) (β : K) : Prop :=
    IsDomain (A j ⧸ Ideal.span {algebraMap K (A j) β - ∑ k, algebraMap K (A j) (α k) * v j k}) ∧
    Algebra.Smooth K (A j ⧸ Ideal.span {algebraMap K (A j) β - ∑ k, algebraMap K (A j) (α k) * v j k})
  have hP j : ∃ S : Subfield K, Countable S ∧
      ∀ f : (MvPolynomial (Fin n) S)[X] →ₐ[S] K, Function.Injective f →
        P j (fun k => f (C (MvPolynomial.X k))) (f X) := by
    obtain ⟨S, hS, _, h⟩ := etale_generic_smooth_integral_hyperplane_section
      (v j) (i₁ j) (i₂ j) (a j) (b j) (hab j) (hva j) (hvb j)
      (∅ : Set K) Set.countable_empty
    exact ⟨S, hS, h⟩
  obtain ⟨T, hT, hcT, hh⟩ := simultaneous_reindexed_generic_hyperplane_parameters P hP e c hc
  let : Countable T := hT
  obtain ⟨f, hf⟩ := independent_hyperplane_parameters (σ := Fin n) T
  exact ⟨T, hT, hcT, f, hf, hh f hf⟩
end
end MaximalSeshadri.BertiniIntegral
end
end
end
section -- MOD 46: OAI.AlgebraicGeometry.Seshadri.Bertini.IntegralSubschemes
section
noncomputable section
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open AlgebraicGeometry TopologicalSpace CategoryTheory
theorem integral_of_integral_open_cover {X : Scheme} (C : X.OpenCover)
    [∀ i, IsIntegral (C.X i)] (i₀ : C.I₀)
    (hoverlap : ∀ i, (Set.range (C.f i₀) ∩ Set.range (C.f i)).Nonempty) :
    IsIntegral X := by
  let : IsReduced X := IsReduced.of_openCover X C
  have hd : Dense (Set.range (C.f i₀)) := by
    apply dense_iff_inter_open.mpr
    intro V hV hVne
    obtain ⟨x, hx⟩ := hVne
    obtain ⟨i, y, hy⟩ := C.exists_eq x
    have hVpre : ((C.f i) ⁻¹' V).Nonempty := ⟨y, by
      change C.f i y ∈ V
      rw [hy]
      exact hx⟩
    have hOpre : ((C.f i) ⁻¹' Set.range (C.f i₀)).Nonempty := by
      obtain ⟨z, hz₀, hz⟩ := hoverlap i
      obtain ⟨w, rfl⟩ := hz
      exact ⟨w, hz₀⟩
    obtain ⟨w, hwV, hwO⟩ := nonempty_preirreducible_inter
      (hV.preimage (C.f i).continuous)
      ((C.f i₀).isOpenEmbedding.isOpen_range.preimage (C.f i).continuous) hVpre hOpre
    exact ⟨C.f i w, hwV, hwO⟩
  have hi : IsIrreducible (Set.range (C.f i₀)) := by
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ (X := C.X i₀)).image (C.f i₀)
        (C.f i₀).continuous.continuousOn
  let : IrreducibleSpace X := (irreducibleSpace_def X).mpr (by
    change IsIrreducible (Set.univ : Set X)
    rw [← hd.closure_eq]
    exact hi.closure)
  exact isIntegral_of_irreducibleSpace_of_isReduced X
theorem integral_subscheme_of_affine_quotients {α : Type} (X : Scheme.{0})
    (U : α → X.affineOpens) (hcover : ∀ x : X, ∃ j, x ∈ (U j).1)
    (I : X.IdealSheafData) [∀ j, IsDomain (Γ(X, (U j).1) ⧸ I.ideal (U j))]
    (j₀ : α) (hoverlap : ∀ j, ∃ x : I.subscheme,
      I.subschemeι x ∈ (U j₀).1 ∧ I.subschemeι x ∈ (U j).1) :
    IsIntegral I.subscheme := by
  have hD (j : α) : IsDomain (Γ(X, (U j).1) ⧸ I.ideal (U j)) := inferInstance
  have hOpen (j : α) : IsOpenImmersion (I.subschemeCover.f (U j)) :=
    I.subschemeCover.map_prop (U j)
  let : ∀ j, IsOpenImmersion (I.subschemeCover.f (U j)) := hOpen
  let C : I.subscheme.OpenCover := .mkOfCovers α
    (fun j => Spec (CommRingCat.of (Γ(X, (U j).1) ⧸ I.ideal (U j))))
    (fun j => I.subschemeCover.f (U j)) (by
      intro x
      obtain ⟨j, hj⟩ := hcover (I.subschemeι x)
      have hh : x ∈ (I.subschemeCover.f (U j)).opensRange := by
        rw [I.opensRange_subschemeCover_map]
        exact hj
      obtain ⟨y, hy⟩ := hh
      exact ⟨j, y, hy⟩) (by intro j; exact hOpen j)
  let : ∀ j, IsIntegral (C.X j) := fun j => by
    change IsIntegral (Spec (CommRingCat.of (Γ(X, (U j).1) ⧸ I.ideal (U j))))
    exact (affine_isIntegral_iff _).mpr (hD j)
  apply integral_of_integral_open_cover C j₀
  intro j
  let : IsOpenImmersion (I.subschemeCover.f (U j)) := hOpen j
  let : IsOpenImmersion (I.subschemeCover.f (U j₀)) := hOpen j₀
  obtain ⟨x, hx₀, hx⟩ := hoverlap j
  refine ⟨x, ?_, ?_⟩
  · change x ∈ (I.subschemeCover.f (U j₀)).opensRange
    rw [I.opensRange_subschemeCover_map]
    exact hx₀
  · change x ∈ (I.subschemeCover.f (U j)).opensRange
    rw [I.opensRange_subschemeCover_map]
    exact hx
end
noncomputable section
open AlgebraicGeometry TopologicalSpace CategoryTheory
theorem subscheme_meets_affine {X : Scheme.{0}} (I : X.IdealSheafData)
    (U : X.affineOpens) [Nontrivial (Γ(X, U.1) ⧸ I.ideal U)] :
    ∃ x : I.subscheme, I.subschemeι x ∈ U.1 := by
  let : IsOpenImmersion (I.subschemeCover.f U) := I.subschemeCover.map_prop U
  obtain ⟨y⟩ := (inferInstance : Nonempty
    (Spec (CommRingCat.of (Γ(X, U.1) ⧸ I.ideal U))))
  refine ⟨I.subschemeCover.f U y, ?_⟩
  have hx : I.subschemeCover.f U y ∈ (I.subschemeCover.f U).opensRange := ⟨y, rfl⟩
  rw [I.opensRange_subschemeCover_map] at hx
  exact hx
theorem integral_subscheme_of_affine_overlap_quotients {α : Type} (X : Scheme.{0})
    (U : α → X.affineOpens) (hcover : ∀ x : X, ∃ j, x ∈ (U j).1)
    (I : X.IdealSheafData) [∀ j, IsDomain (Γ(X, (U j).1) ⧸ I.ideal (U j))]
    (j₀ : α) (overlap : α → α)
    (hleft : ∀ j, (U (overlap j)).1 ≤ (U j₀).1)
    (hright : ∀ j, (U (overlap j)).1 ≤ (U j).1) :
    IsIntegral I.subscheme := by
  apply integral_subscheme_of_affine_quotients X U hcover I j₀
  intro j
  obtain ⟨x, hx⟩ := subscheme_meets_affine I (U (overlap j))
  exact ⟨x, hleft j hx, hright j hx⟩
end
noncomputable section
open AlgebraicGeometry TopologicalSpace CategoryTheory Polynomial
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (Polynomial R) (Polynomial S) := Polynomial.algebra R S
local instance (priority := 1100) {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] : Algebra R (Polynomial A) := Polynomial.algebraOfAlgebra
theorem smooth_integral_linear_family
    {K α : Type} {n : ℕ} [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
    [Countable α] (X : Scheme.{0}) (g : X ⟶ Spec (CommRingCat.of K))
    (U : α → X.affineOpens) (hcover : ∀ x : X, ∃ j, x ∈ (U j).1)
    [∀ j, IsDomain Γ(X, (U j).1)]
    [∀ j, Algebra K Γ(X, (U j).1)] [∀ j, Algebra.FiniteType K Γ(X, (U j).1)]
    (hOver : ∀ j, Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, (U j).1))) =
      (U j).2.fromSpec ≫ g)
    (σ : α → Type) [∀ j, Algebra (MvPolynomial (σ j) K) Γ(X, (U j).1)]
    [∀ j, IsScalarTower K (MvPolynomial (σ j) K) Γ(X, (U j).1)]
    [∀ j, Algebra.Etale (MvPolynomial (σ j) K) Γ(X, (U j).1)]
    (v : ∀ j, Fin n → Γ(X, (U j).1)) (i₁ i₂ : α → Fin n) (a b : ∀ j, σ j)
    (hab : ∀ j, a j ≠ b j)
    (hva : ∀ j, v j (i₁ j) =
      algebraMap (MvPolynomial (σ j) K) Γ(X, (U j).1) (MvPolynomial.X (a j)))
    (hvb : ∀ j, v j (i₂ j) =
      algebraMap (MvPolynomial (σ j) K) Γ(X, (U j).1) (MvPolynomial.X (b j)))
    (e : α → (Option (Fin n) ≃ Option (Fin n)))
    (I : (Option (Fin n) → K) → X.IdealSheafData)
    (hI : ∀ t j, (I t).ideal (U j) = Ideal.span
      {algebraMap K Γ(X, (U j).1) (t (e j none)) -
        ∑ k, algebraMap K Γ(X, (U j).1) (t (e j (some k))) * v j k})
    (j₀ : α) (overlap : α → α)
    (hleft : ∀ j, (U (overlap j)).1 ≤ (U j₀).1)
    (hright : ∀ j, (U (overlap j)).1 ≤ (U j).1)
    (q : MvPolynomial (Option (Fin n)) K) (hq : q ≠ 0) :
    ∃ t : Option (Fin n) → K, MvPolynomial.aeval t q ≠ 0 ∧
      IsIntegral (I t).subscheme ∧ Smooth ((I t).subschemeι ≫ g) := by
  obtain ⟨T, _, hqT, f, hf, hh⟩ := simultaneous_reindexed_smooth_integral_hyperplanes
    (fun j => Γ(X, (U j).1)) σ v i₁ i₂ a b hab hva hvb e
    (q.coeffs : Set K) q.coeffs.countable_toSet
  let t : Option (Fin n) → K := fun o => f (hyperplaneVariable o)
  have hqv : MvPolynomial.aeval t q ≠ 0 := by
    have ht : t = (fun o => o.elim (f Polynomial.X)
        (fun i => f (C (MvPolynomial.X i)))) := by
      funext o
      cases o <;> rfl
    rw [ht]
    exact hyperplane_parameter_polynomial_ne_zero T q hq hqT f hf
  have hD (j : α) : IsDomain (Γ(X, (U j).1) ⧸ (I t).ideal (U j)) := by
    rw [hI]
    exact (hh j).1
  have hS (j : α) : Algebra.Smooth K (Γ(X, (U j).1) ⧸ (I t).ideal (U j)) := by
    rw [hI]
    exact (hh j).2
  let : ∀ j, IsDomain (Γ(X, (U j).1) ⧸ (I t).ideal (U j)) := hD
  let : ∀ j, Algebra.Smooth K (Γ(X, (U j).1) ⧸ (I t).ideal (U j)) := hS
  exact ⟨t, hqv,
    integral_subscheme_of_affine_overlap_quotients X U hcover (I t) j₀ overlap hleft hright,
    MaximalSeshadri.SchemeBertini.smooth_subscheme_of_affine_quotients
      X g U hcover hOver (I t)⟩
end
noncomputable section
open AlgebraicGeometry TopologicalSpace CategoryTheory Polynomial
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (Polynomial R) (Polynomial S) := Polynomial.algebra R S
local instance (priority := 1100) {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] : Algebra R (Polynomial A) := Polynomial.algebraOfAlgebra
lemma vanishingIdeal_compl_eq_span {X : Scheme} (D : X.Opens)
    (U : X.affineOpens) (f : Γ(X, U.1))
    (hD : U.2.fromSpec ⁻¹ᵁ D = PrimeSpectrum.basicOpen f)
    [IsDomain (Γ(X, U.1) ⧸ Ideal.span {f})] :
    (Scheme.IdealSheafData.vanishingIdeal D.compl).ideal U = Ideal.span {f} := by
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  change PrimeSpectrum.vanishingIdeal
    (U.2.fromSpec ⁻¹' (D.compl : Set X) : Set (PrimeSpectrum Γ(X, U.1))) = Ideal.span {f}
  have hset : (U.2.fromSpec ⁻¹' (D.compl : Set X) : Set (PrimeSpectrum Γ(X, U.1))) =
      PrimeSpectrum.zeroLocus (Ideal.span ({f} : Set Γ(X, U.1))) := by
    rw [PrimeSpectrum.zeroLocus_span]
    have h := congrArg (fun V : (Spec (CommRingCat.of Γ(X, U.1))).Opens =>
      (V : Set (Spec (CommRingCat.of Γ(X, U.1))))) hD
    change U.2.fromSpec ⁻¹' (D : Set X) =
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum Γ(X, U.1))) at h
    rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl] at h
    have hc := congrArg (fun s : Set (PrimeSpectrum Γ(X, U.1)) => sᶜ) h
    change (U.2.fromSpec ⁻¹' (D : Set X) : Set (PrimeSpectrum Γ(X, U.1)))ᶜ = _
    exact hc.trans (compl_compl _)
  rw [hset, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
  exact ((Ideal.Quotient.isDomain_iff_prime _).mp inferInstance).isRadical.radical
theorem smooth_integral_zero_family
    {K α : Type} {n : ℕ} [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
    [Countable α] (X : Scheme.{0}) (g : X ⟶ Spec (CommRingCat.of K))
    (U : α → X.affineOpens) (hcover : ∀ x : X, ∃ j, x ∈ (U j).1)
    [∀ j, IsDomain Γ(X, (U j).1)]
    [∀ j, Algebra K Γ(X, (U j).1)] [∀ j, Algebra.FiniteType K Γ(X, (U j).1)]
    (hOver : ∀ j, Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, (U j).1))) =
      (U j).2.fromSpec ≫ g)
    (σ : α → Type) [∀ j, Algebra (MvPolynomial (σ j) K) Γ(X, (U j).1)]
    [∀ j, IsScalarTower K (MvPolynomial (σ j) K) Γ(X, (U j).1)]
    [∀ j, Algebra.Etale (MvPolynomial (σ j) K) Γ(X, (U j).1)]
    (v : ∀ j, Fin n → Γ(X, (U j).1)) (i₁ i₂ : α → Fin n) (a b : ∀ j, σ j)
    (hab : ∀ j, a j ≠ b j)
    (hva : ∀ j, v j (i₁ j) =
      algebraMap (MvPolynomial (σ j) K) Γ(X, (U j).1) (MvPolynomial.X (a j)))
    (hvb : ∀ j, v j (i₂ j) =
      algebraMap (MvPolynomial (σ j) K) Γ(X, (U j).1) (MvPolynomial.X (b j)))
    (e : α → (Option (Fin n) ≃ Option (Fin n)))
    (D : (Option (Fin n) → K) → X.Opens)
    (hD : ∀ t j, (U j).2.fromSpec ⁻¹ᵁ D t = PrimeSpectrum.basicOpen
      (algebraMap K Γ(X, (U j).1) (t (e j none)) -
        ∑ k, algebraMap K Γ(X, (U j).1) (t (e j (some k))) * v j k))
    (j₀ : α) (overlap : α → α)
    (hleft : ∀ j, (U (overlap j)).1 ≤ (U j₀).1)
    (hright : ∀ j, (U (overlap j)).1 ≤ (U j).1)
    (q : MvPolynomial (Option (Fin n)) K) (hq : q ≠ 0) :
    ∃ t : Option (Fin n) → K, MvPolynomial.aeval t q ≠ 0 ∧
      IsIntegral (Scheme.IdealSheafData.vanishingIdeal (D t).compl).subscheme ∧
      Smooth ((Scheme.IdealSheafData.vanishingIdeal (D t).compl).subschemeι ≫ g) := by
  obtain ⟨T, _, hqT, f, hf, hh⟩ := simultaneous_reindexed_smooth_integral_hyperplanes
    (fun j => Γ(X, (U j).1)) σ v i₁ i₂ a b hab hva hvb e
    (q.coeffs : Set K) q.coeffs.countable_toSet
  let t : Option (Fin n) → K := fun o => f (hyperplaneVariable o)
  have hqv : MvPolynomial.aeval t q ≠ 0 := by
    have ht : t = (fun o => o.elim (f Polynomial.X)
        (fun i => f (C (MvPolynomial.X i)))) := by
      funext o
      cases o <;> rfl
    rw [ht]
    exact hyperplane_parameter_polynomial_ne_zero T q hq hqT f hf
  let I := Scheme.IdealSheafData.vanishingIdeal (D t).compl
  have hI (j : α) : I.ideal (U j) = Ideal.span
      {algebraMap K Γ(X, (U j).1) (t (e j none)) -
        ∑ k, algebraMap K Γ(X, (U j).1) (t (e j (some k))) * v j k} := by
    let := (hh j).1
    exact vanishingIdeal_compl_eq_span (D t) (U j) _ (hD t j)
  have hDom (j : α) : IsDomain (Γ(X, (U j).1) ⧸ I.ideal (U j)) := by
    rw [hI]
    exact (hh j).1
  have hS (j : α) : Algebra.Smooth K (Γ(X, (U j).1) ⧸ I.ideal (U j)) := by
    rw [hI]
    exact (hh j).2
  let : ∀ j, IsDomain (Γ(X, (U j).1) ⧸ I.ideal (U j)) := hDom
  let : ∀ j, Algebra.Smooth K (Γ(X, (U j).1) ⧸ I.ideal (U j)) := hS
  exact ⟨t, hqv,
    integral_subscheme_of_affine_overlap_quotients X U hcover I j₀ overlap hleft hright,
    MaximalSeshadri.SchemeBertini.smooth_subscheme_of_affine_quotients
      X g U hcover hOver I⟩
end
end MaximalSeshadri.BertiniIntegral
end
end
end
section -- MOD 47: OAI.AlgebraicGeometry.Seshadri.Projective.PolynomialCharts
section
noncomputable section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MvPolynomial HomogeneousLocalization
open scoped Classical
lemma homogeneous_eval₂_scale {R S σ : Type*} [CommRing R] [CommRing S]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n)
    (f : R →+* S) (u : σ → S) (a : S) :
    eval₂ f (fun j => a * u j) p = a ^ n * eval₂ f u p := by
  classical
  rw [p.as_sum]
  simp only [eval₂_sum, eval₂_monomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hp.degree_eq_sum_deg_support hd]
  ring
variable {R σ : Type*} [CommRing R] (i : σ)
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
public abbrev PolyGrade (R σ : Type*) [CommRing R] := MvPolynomial.homogeneousSubmodule σ R
lemma poly_X_mem : X (R := R) i ∈ PolyGrade R σ 1 := isHomogeneous_X R i
public abbrev PolyChart := HomogeneousLocalization.Away (PolyGrade R σ) (X i)
public abbrev ChartVariables := {j : σ // j ≠ i}
public def chartConstants : R →+* PolyChart (R := R) i :=
  (HomogeneousLocalization.fromZeroRingHom _ _).comp
    { toFun := fun r => ⟨C r, isHomogeneous_C _ _⟩
      map_one' := Subtype.ext C_1
      map_mul' := fun _ _ => Subtype.ext C_mul
      map_zero' := Subtype.ext C_0
      map_add' := fun _ _ => Subtype.ext C_add }
public def chartCoordinate (j : σ) : PolyChart (R := R) i :=
  Away.mk _ (poly_X_mem (R := R) i) 1 (X j) (by simpa using poly_X_mem (R := R) j)
public def dehomogenize : MvPolynomial σ R →+* MvPolynomial (ChartVariables i) R :=
  eval₂Hom C (fun j => if h : j = i then 1 else X ⟨j, h⟩)
@[simp] lemma dehomogenize_X_self : dehomogenize (R := R) i (X i) = 1 := by
  classical
  simp [dehomogenize]
public def chartToPoly : PolyChart (R := R) i →+* MvPolynomial (ChartVariables i) R :=
  (Localization.awayLift (dehomogenize i) (X i) (by simp)).comp (algebraMap _ _)
public def polyToChart : MvPolynomial (ChartVariables i) R →+* PolyChart (R := R) i :=
  eval₂Hom (chartConstants i) (fun j => chartCoordinate i j.val)
@[simp] lemma chartToPoly_mk (n : ℕ) (p : MvPolynomial σ R)
    (hp : p ∈ PolyGrade R σ (n • 1)) :
    chartToPoly i (Away.mk _ (poly_X_mem (R := R) i) n p hp) = dehomogenize i p := by
  have h := Localization.awayLift_mk (dehomogenize (R := R) i) (X i) p 1
    (by simp) n
  simpa only [chartToPoly, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    Away.val_mk, one_pow, mul_one] using h
@[simp] lemma chartToPoly_constants (r : R) :
    chartToPoly i (chartConstants i r) = C r := by
  exact (chartToPoly_mk i 0 (C r) (by simp)).trans
    (by simp [dehomogenize])
@[simp] lemma chartToPoly_coordinate (j : σ) :
    chartToPoly (R := R) i (chartCoordinate i j) =
      if h : j = i then 1 else X ⟨j, h⟩ := by
  rw [chartCoordinate, chartToPoly_mk]
  simp [dehomogenize]
lemma chartToPoly_comp_polyToChart :
    (chartToPoly (R := R) i).comp (polyToChart i) = RingHom.id _ := by
  classical
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [polyToChart]
  · intro j
    simp [polyToChart, j.property]
lemma chart_val_mk (n : ℕ) (p : MvPolynomial σ R)
    (hp : p ∈ PolyGrade R σ (n • 1)) :
    (Away.mk _ (poly_X_mem (R := R) i) n p hp).val =
      algebraMap (MvPolynomial σ R) (Localization.Away (X (R := R) i)) p *
        (IsLocalization.Away.invSelf (X (R := R) i)) ^ n := by
  rw [Away.val_mk, Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
  congr 1
  rw [IsLocalization.Away.invSelf, ← IsLocalization.mk'_pow]
  simp only [one_pow]
  rfl
lemma chart_val_constants (r : R) :
    (chartConstants i r).val =
      algebraMap (MvPolynomial σ R) (Localization.Away (X (R := R) i)) (C r) := by
  exact (chart_val_mk i 0 (C r) (by simp)).trans
    (by simp only [pow_zero, mul_one])
lemma chart_val_coordinate (j : σ) :
    (chartCoordinate (R := R) i j).val =
      algebraMap (MvPolynomial σ R) (Localization.Away (X (R := R) i)) (X j) *
        IsLocalization.Away.invSelf (X (R := R) i) := by
  rw [chartCoordinate, chart_val_mk, pow_one]
lemma chart_dehomogenize_val :
    (algebraMap (PolyChart (R := R) i) (Localization.Away (X i))).comp
      ((polyToChart i).comp (dehomogenize i)) =
    eval₂Hom ((algebraMap (MvPolynomial σ R) (Localization.Away (X (R := R) i))).comp C)
      (fun j => IsLocalization.Away.invSelf (X (R := R) i) *
        algebraMap (MvPolynomial σ R) (Localization.Away (X (R := R) i)) (X j)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [dehomogenize, polyToChart, chart_val_constants]
  · intro j
    by_cases h : j = i
    · subst j
      simp only [RingHom.comp_apply, dehomogenize_X_self, map_one, eval₂Hom_X']
      symm
      rw [mul_comm]
      exact IsLocalization.Away.mul_invSelf (X i)
    · simp [dehomogenize, polyToChart, h, chart_val_coordinate, mul_comm]
lemma polyToChart_comp_chartToPoly :
    (polyToChart (R := R) i).comp (chartToPoly i) = RingHom.id _ := by
  apply RingHom.ext
  intro x
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective _ (poly_X_mem (R := R) i) x
  apply HomogeneousLocalization.val_injective _
  simp only [RingHom.comp_apply, RingHom.id_apply, chartToPoly_mk, chart_val_mk]
  have he := RingHom.congr_fun (chart_dehomogenize_val (R := R) i) p
  change (polyToChart i (dehomogenize i p)).val = _ at he
  rw [he]
  change eval₂ _ _ p = _
  rw [homogeneous_eval₂_scale (by simpa using hp)]
  have hid : eval₂Hom ((algebraMap (MvPolynomial σ R) (Localization.Away (X (R := R) i))).comp C)
      (fun j => algebraMap (MvPolynomial σ R) (Localization.Away (X (R := R) i)) (X j)) =
      algebraMap (MvPolynomial σ R) (Localization.Away (X (R := R) i)) := by
    apply MvPolynomial.ringHom_ext <;> intro r <;> simp
  change _ * (eval₂Hom _ _ p) = _
  rw [hid]
  exact mul_comm _ _
public def polynomialChartEquiv : PolyChart (R := R) i ≃+* MvPolynomial (ChartVariables i) R :=
  { chartToPoly i with
    invFun := polyToChart i
    left_inv := fun p => RingHom.congr_fun (polyToChart_comp_chartToPoly i) p
    right_inv := fun p => RingHom.congr_fun (chartToPoly_comp_polyToChart i) p }
public def projectiveChartIso :
    (Proj.basicOpen (PolyGrade R σ) (X i)).toScheme ≅
      Spec (CommRingCat.of (MvPolynomial (ChartVariables i) R)) :=
  Proj.basicOpenIsoSpec _ (X i) (poly_X_mem (R := R) i) (by decide) ≪≫
    Scheme.Spec.mapIso ((polynomialChartEquiv i).toCommRingCatIso.symm.op)
end
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MvPolynomial HomogeneousLocalization
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {R σ : Type*} [CommRing R] [Fintype σ]
public def linearEquation (t : σ → R) : MvPolynomial σ R := ∑ i, C (t i) * X i
lemma linearEquation_homogeneous (t : σ → R) :
    linearEquation t ∈ PolyGrade R σ 1 := by
  exact IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_C_mul_X _ _)
lemma linearEquation_chart (t : σ → R) (i : σ) :
    Away.isLocalizationElem (poly_X_mem (R := R) i) (linearEquation_homogeneous t) =
      ∑ j, chartConstants i (t j) * chartCoordinate i j := by
  apply HomogeneousLocalization.val_injective _
  change (Away.mk _ _ 1 _ _).val = _
  rw [chart_val_mk]
  rw [← HomogeneousLocalization.algebraMap_apply]
  simp only [linearEquation, map_sum, map_mul, pow_one,
    HomogeneousLocalization.algebraMap_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [chart_val_constants, chart_val_coordinate]
  exact mul_assoc _ _ _
lemma hyperplane_chart_preimage (t : σ → R) (i : σ) :
    Proj.awayι (PolyGrade R σ) (X i) (poly_X_mem i) (by decide) ⁻¹ᵁ
      Proj.basicOpen (PolyGrade R σ) (linearEquation t) =
      PrimeSpectrum.basicOpen (∑ j, chartConstants i (t j) * chartCoordinate i j) := by
  rw [Proj.awayι_preimage_basicOpen _ _ (by decide) (linearEquation_homogeneous t)
    (by decide), linearEquation_chart]
omit [Fintype σ] in
lemma chartCoordinate_self (i : σ) : chartCoordinate (R := R) i i = 1 := by
  apply HomogeneousLocalization.val_injective _
  rw [chart_val_coordinate, HomogeneousLocalization.val_one]
  exact IsLocalization.Away.mul_invSelf (X i)
lemma hyperplane_affine_preimage {Y : Scheme} (h : Y ⟶ Proj (PolyGrade R σ))
    (U : Y.affineOpens) (i : σ) (φ : PolyChart (R := R) i →+* Γ(Y, U.1))
    (hφ : Spec.map (CommRingCat.ofHom φ) ≫
      Proj.awayι (PolyGrade R σ) (X i) (poly_X_mem i) (by decide) = U.2.fromSpec ≫ h)
    (t : σ → R) :
    U.2.fromSpec ⁻¹ᵁ (h ⁻¹ᵁ Proj.basicOpen (PolyGrade R σ) (linearEquation t)) =
      PrimeSpectrum.basicOpen (∑ j, φ (chartConstants i (t j)) * φ (chartCoordinate i j)) := by
  rw [← Scheme.Hom.comp_preimage, ← hφ, Scheme.Hom.comp_preimage,
    hyperplane_chart_preimage]
  ext x
  change φ (∑ j, chartConstants i (t j) * chartCoordinate i j) ∉ x.asIdeal ↔
    (∑ j, φ (chartConstants i (t j)) * φ (chartCoordinate i j)) ∉ x.asIdeal
  simp only [map_sum, map_mul]
lemma hyperplane_affine_preimage_reindexed {K : Type} [Field K] {n : ℕ}
    {Y : Scheme} (h : Y ⟶ Proj (PolyGrade K (Option (Fin n))))
    (U : Y.affineOpens) [Algebra K Γ(Y, U.1)]
    (e : Option (Fin n) ≃ Option (Fin n))
    (φ : PolyChart (R := K) (e none) →+* Γ(Y, U.1))
    (hφ : Spec.map (CommRingCat.ofHom φ) ≫
      Proj.awayι (PolyGrade K (Option (Fin n))) (X (e none)) (poly_X_mem (e none))
        (by decide) = U.2.fromSpec ≫ h)
    (hK : ∀ c, φ (chartConstants (e none) c) = algebraMap K Γ(Y, U.1) c)
    (t : Option (Fin n) → K) :
    U.2.fromSpec ⁻¹ᵁ (h ⁻¹ᵁ Proj.basicOpen (PolyGrade K (Option (Fin n)))
      (linearEquation t)) = PrimeSpectrum.basicOpen
        (algebraMap K Γ(Y, U.1) (t (e none)) -
          ∑ j, algebraMap K Γ(Y, U.1) (t (e (some j))) *
            (-φ (chartCoordinate (e none) (e (some j))))) := by
  rw [hyperplane_affine_preimage h U (e none) φ hφ]
  congr 1
  rw [← e.sum_comp]
  simp only [Fintype.sum_option, hK, chartCoordinate_self, map_one, mul_one,
    mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
omit [Fintype σ] in
theorem projective_affine_factor {Y : Scheme} (h : Y ⟶ Proj (PolyGrade R σ))
    (U : Y.affineOpens) (i : σ)
    (hU : U.1 ≤ h ⁻¹ᵁ Proj.basicOpen (PolyGrade R σ) (X i)) :
    ∃ φ : PolyChart (R := R) i →+* Γ(Y, U.1),
      Spec.map (CommRingCat.ofHom φ) ≫
        Proj.awayι (PolyGrade R σ) (X i) (poly_X_mem i) (by decide) = U.2.fromSpec ≫ h := by
  let f := Proj.awayι (PolyGrade R σ) (X i) (poly_X_mem i) (by decide)
  have hRange : Set.range (U.2.fromSpec ≫ h) ⊆ Set.range f := by
    rintro _ ⟨x, rfl⟩
    have hx : U.2.fromSpec x ∈ U.1 := by
      have hx := Set.mem_range_self (f := U.2.fromSpec) x
      rw [U.2.range_fromSpec] at hx
      exact hx
    have hh := hU hx
    change h (U.2.fromSpec x) ∈ Proj.basicOpen (PolyGrade R σ) (X i) at hh
    change h (U.2.fromSpec x) ∈ Set.range f
    have he : f.opensRange = Proj.basicOpen (PolyGrade R σ) (X i) :=
      Proj.opensRange_awayι _ _ _ _
    rw [← he] at hh
    exact hh
  let l := IsOpenImmersion.lift f (U.2.fromSpec ≫ h) hRange
  refine ⟨(Spec.preimage l).hom, ?_⟩
  rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  exact IsOpenImmersion.lift_fac f (U.2.fromSpec ≫ h) hRange
end
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial HomogeneousLocalization
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
universe u
variable {R σ : Type u} [CommRing R] [Fintype σ]
omit [Fintype σ] in
public def projectiveConstants : R →+* PolyGrade R σ 0 :=
  { toFun := fun r => ⟨C r, isHomogeneous_C _ _⟩
    map_one' := Subtype.ext C_1
    map_mul' := fun _ _ => Subtype.ext C_mul
    map_zero' := Subtype.ext C_0
    map_add' := fun _ _ => Subtype.ext C_add }
omit [Fintype σ] in
public def projectiveToSpec : Proj (PolyGrade R σ) ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom projectiveConstants)
omit [Fintype σ] in

lemma chart_toSpec (i : σ) :
    Proj.awayι (PolyGrade R σ) (X i) (poly_X_mem i) (by decide) ≫ projectiveToSpec =
      Spec.map (CommRingCat.ofHom (chartConstants i)) := by
  rw [projectiveToSpec, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl
omit [Fintype σ] in
lemma projective_affine_constants {Y : Scheme} (h : Y ⟶ Proj (PolyGrade R σ))
    (g : Y ⟶ Spec (CommRingCat.of R)) (hbase : h ≫ projectiveToSpec = g)
    (U : Y.affineOpens) [Algebra R Γ(Y, U.1)]
    (hOver : Spec.map (CommRingCat.ofHom (algebraMap R Γ(Y, U.1))) = U.2.fromSpec ≫ g)
    (i : σ) (φ : PolyChart (R := R) i →+* Γ(Y, U.1))
    (hφ : Spec.map (CommRingCat.ofHom φ) ≫
      Proj.awayι (PolyGrade R σ) (X i) (poly_X_mem i) (by decide) = U.2.fromSpec ≫ h) :
    ∀ c, φ (chartConstants i c) = algebraMap R Γ(Y, U.1) c := by
  have he : CommRingCat.ofHom (φ.comp (chartConstants i)) =
      CommRingCat.ofHom (algebraMap R Γ(Y, U.1)) := by
    apply Spec.map_injective
    rw [CommRingCat.ofHom_comp, Spec.map_comp, ← chart_toSpec,
      ← Category.assoc, hφ, Category.assoc, hbase, hOver]
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom he)
end
end MaximalSeshadri.Projective
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open AlgebraicGeometry TopologicalSpace CategoryTheory
open MaximalSeshadri.Projective
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
public def projectiveHyperplane {K : Type} [Field K] {n : ℕ} {X : Scheme}
    (h : X ⟶ Proj (PolyGrade K (Option (Fin n)))) (t : Option (Fin n) → K) :
    X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (h ⁻¹ᵁ Proj.basicOpen (PolyGrade K (Option (Fin n))) (linearEquation t)).compl
theorem smooth_integral_hyperplane_of_etale_atlas
    {K α : Type} {n : ℕ} [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
    [Countable α] (X : Scheme.{0}) (g : X ⟶ Spec (CommRingCat.of K))
    (h : X ⟶ Proj (PolyGrade K (Option (Fin n))))
    (hbase : h ≫ projectiveToSpec = g)
    (U : α → X.affineOpens) (hcover : ∀ x : X, ∃ j, x ∈ (U j).1)
    [∀ j, IsDomain Γ(X, (U j).1)]
    [∀ j, Algebra K Γ(X, (U j).1)] [∀ j, Algebra.FiniteType K Γ(X, (U j).1)]
    (hOver : ∀ j, Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, (U j).1))) =
      (U j).2.fromSpec ≫ g)
    (e : α → (Option (Fin n) ≃ Option (Fin n)))
    (φ : ∀ j, PolyChart (R := K) (e j none) →+* Γ(X, (U j).1))
    (hφ : ∀ j, Spec.map (CommRingCat.ofHom (φ j)) ≫
      Proj.awayι (PolyGrade K (Option (Fin n))) (MvPolynomial.X (e j none))
        (poly_X_mem (e j none)) (by decide) = (U j).2.fromSpec ≫ h)
    (σ : α → Type) [∀ j, Algebra (MvPolynomial (σ j) K) Γ(X, (U j).1)]
    [∀ j, IsScalarTower K (MvPolynomial (σ j) K) Γ(X, (U j).1)]
    [∀ j, Algebra.Etale (MvPolynomial (σ j) K) Γ(X, (U j).1)]
    (i₁ i₂ : α → Fin n) (a b : ∀ j, σ j) (hab : ∀ j, a j ≠ b j)
    (hva : ∀ j, -φ j (chartCoordinate (e j none) (e j (some (i₁ j)))) =
      algebraMap (MvPolynomial (σ j) K) Γ(X, (U j).1) (MvPolynomial.X (a j)))
    (hvb : ∀ j, -φ j (chartCoordinate (e j none) (e j (some (i₂ j)))) =
      algebraMap (MvPolynomial (σ j) K) Γ(X, (U j).1) (MvPolynomial.X (b j)))
    (j₀ : α) (overlap : α → α)
    (hleft : ∀ j, (U (overlap j)).1 ≤ (U j₀).1)
    (hright : ∀ j, (U (overlap j)).1 ≤ (U j).1)
    (q : MvPolynomial (Option (Fin n)) K) (hq : q ≠ 0) :
    ∃ t : Option (Fin n) → K, MvPolynomial.aeval t q ≠ 0 ∧
      IsIntegral (projectiveHyperplane h t).subscheme ∧
      Smooth ((projectiveHyperplane h t).subschemeι ≫ g) := by
  exact smooth_integral_zero_family X g U hcover hOver σ
    (fun j k => -φ j (chartCoordinate (e j none) (e j (some k))))
    i₁ i₂ a b hab hva hvb e
    (fun t => h ⁻¹ᵁ Proj.basicOpen (PolyGrade K (Option (Fin n))) (linearEquation t))
    (fun t j => hyperplane_affine_preimage_reindexed h (U j) (e j) (φ j) (hφ j)
      (projective_affine_constants h g hbase (U j) (hOver j) _ (φ j) (hφ j)) t)
    j₀ overlap hleft hright q hq
end
end MaximalSeshadri.BertiniIntegral
end
end
end
namespace SeshBridge
open AlgebraicGeometry CategoryTheory OAI.MaximalSeshadri.Geometry
public def b0 : Prop := ∀ (n : ℕ) {K S : Type} [Field K] [CommRing S] [Algebra K S]
      [Algebra.IsStandardSmoothOfRelativeDimension n K S] (ρ : S →ₐ[K] K),
      ∃ x : Fin n → S, (∀ i, ρ (x i) = 0) ∧ (MvPolynomial.aeval (R := K) x).toRingHom.Etale
end SeshBridge
end OAI
namespace OMA.R_wp_nagata_biran_conjecture_R2_H4_R1
open AlgebraicGeometry CategoryTheory OAI.MaximalSeshadri.Geometry
def H1 : Prop := OAI.SeshBridge.b0
def H2 : Prop := OAI.SeshBridge.b0 → (∀ (S : Surface) (L : LineBundle S.scheme),
      LineBundle.IsAmple S.scheme L → EventualMaximalSeshadri S L) ∧
    (∀ (S : Surface) (L : LineBundle S.scheme), L.IsAmple →
      ∃ b c e z : ℤ, ∀ n : ℕ,
        selfIntersection S L*(n:ℤ)^2+b*n+c ≤ 2*(cohomologyDimension S.structureMap (L.pow n).sheaf 0 : ℤ) ∧
        2*(cohomologyDimension S.structureMap (L.pow n).sheaf 0 : ℤ) ≤ selfIntersection S L*(n:ℤ)^2+e*n+z) ∧
    (∀ (S : Surface) (C : IntegralCurve S) (A : LineBundle S.scheme), A.IsAmple →
      ∀ (L : LineBundle S.scheme) (n : ℕ),
        eulerCharacteristic (C.embedding ≫ S.structureMap) 1 ((L.pullback C.embedding).pow n).sheaf -
          eulerCharacteristic (C.embedding ≫ S.structureMap) 1 (OAI.MaximalSeshadri.Frames.O C.scheme) =
          (n : ℤ) * curveDegree S L C) ∧
    (∀ (S : Surface) (C : IntegralCurve S) (L : LineBundle S.scheme), L.IsAmple →
      0 < curveDegree S L C) ∧
    (∀ (S : Surface) (C : IntegralCurve S) (A : LineBundle S.scheme), A.IsAmple →
      ∀ (M : LineBundle C.scheme),
        0 ≤ eulerCharacteristic (C.embedding ≫ S.structureMap) 1 M.sheaf -
          eulerCharacteristic (C.embedding ≫ S.structureMap) 1 (OAI.MaximalSeshadri.Frames.O C.scheme) →
        cohomologyDimension (C.embedding ≫ S.structureMap) M.sheaf 1 ≤
          cohomologyDimension (C.embedding ≫ S.structureMap) (OAI.MaximalSeshadri.Frames.O C.scheme) 1)
theorem main : H1 → H2 → OMA.R_wp_nagata_biran_conjecture_R2.H4 :=
  fun h1 h2 => h2 h1
end OMA.R_wp_nagata_biran_conjecture_R2_H4_R1
