import OMAReductions.R_wp_monomial_conjecture_on_noetherian_local_rings_R4_H3_R1
import Mathlib

-- 改编自 lefttosolve2/open-math-agents (Apache-2.0)
-- reductions/SmallCohenMacaulayModules.exists_isBalancedBigCohenMacaulay.R2.H3.R1.H2.R1.lean
/-!
部分引理移植自 Google DeepMind Formal Papers 的 PaperLib 和 Tau Ceti，已按当前 Mathlib 版本改写。
Copyright (c) 2026 The PaperLib contributors and the Tau Ceti contributors.
Apache License 2.0. Sources
https://github.com/google-deepmind/formal-papers/tree/e40841e338ca701766205118b02a9f4339ceef94/PaperLib
https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti
-/
namespace OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R4_H3_R1_H2_R1
open IsLocalRing Ideal
universe u

lemma faithfullyFlat_of_ringEquiv {R R' S S' : Type u} [CommRing R] [CommRing R']
    [CommRing S] [CommRing S'] [Algebra R S] [Algebra R' S']
    (eR : R ≃+* R') (eS : S ≃+* S')
    (hcomm : ∀ r : R, eS (algebraMap R S r) = algebraMap R' S' (eR r))
    (hff : Module.FaithfullyFlat R S) :
    Module.FaithfullyFlat R' S' := by
  let _ : Algebra R S' := (eS.toRingHom.comp (algebraMap R S)).toAlgebra
  have hflat_R : Module.Flat R S' := by
    let eLin : S ≃ₗ[R] S' :=
      { eS with
        map_smul' := fun r s ↦ by
          rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def]
          exact map_mul eS _ _ }
    exact Module.Flat.of_linearEquiv eLin.symm
  have hflat_R' : Module.Flat R' S' := by
    refine Module.Flat.of_forall_isTrivialRelation fun {l} r x hrx ↦ ?_
    have hrx' : ∑ i : Fin l, (eR.symm (r i)) • x i = 0 := by
      have hsmul : ∀ i, (eR.symm (r i)) • x i = r i • x i := fun i ↦ by
        rw [Algebra.smul_def, Algebra.smul_def]
        congr 1
        change eS (algebraMap R S (eR.symm (r i))) = algebraMap R' S' (r i)
        rw [hcomm, eR.apply_symm_apply]
      simpa only [hsmul] using hrx
    obtain ⟨m, a, z, hxz, hraz⟩ := (Module.Flat.iff_forall_isTrivialRelation.mp hflat_R) hrx'
    refine ⟨m, fun i j ↦ eR (a i j), z, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [hxz i]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, Algebra.smul_def]
      congr 1
      change eS (algebraMap R S (a i j)) = algebraMap R' S' (eR (a i j))
      exact hcomm (a i j)
    · apply eR.symm.injective
      rw [map_sum, map_zero]
      simpa only [map_mul, eR.symm_apply_apply] using hraz j
  refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal R' S').mpr
    ⟨hflat_R', fun I' hI' hI'T ↦ ?_⟩
  let I : Ideal R := I'.map eR.symm.toRingHom
  have hI_ne : I ≠ ⊤ := fun htop ↦ hI' <| by
    rw [Ideal.eq_top_iff_one] at htop ⊢
    obtain ⟨x, hxI', hx1⟩ := (Ideal.mem_map_iff_of_surjective _ eR.symm.surjective).mp htop
    have hx1' : x = 1 := eR.symm.injective (hx1.trans (map_one eR.symm).symm)
    rwa [← hx1']
  have h1' : (1 : S') ∈ I' • (⊤ : Submodule R' S') := by rw [hI'T]; trivial
  have h1S : (1 : S) ∈ I • (⊤ : Submodule R S) := by
    have hmap : eS.symm 1 ∈ I • (⊤ : Submodule R S) := by
      refine Submodule.smul_induction_on (p := fun z ↦ eS.symm z ∈ I • (⊤ : Submodule R S))
        h1' (fun r' hr' z _ ↦ ?_)
        (fun z₁ z₂ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      have hcomm_symm : eS.symm (algebraMap R' S' r') = algebraMap R S (eR.symm r') := by
        apply eS.injective
        rw [eS.apply_symm_apply, hcomm, eR.apply_symm_apply]
      rw [Algebra.smul_def r' z, map_mul, hcomm_symm, ← Algebra.smul_def (eR.symm r') (eS.symm z)]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr') trivial
    simpa only [map_one] using hmap
  have hIT : I • (⊤ : Submodule R S) = ⊤ := by
    rw [eq_top_iff]
    intro s _
    have hmul : ∀ w ∈ I • (⊤ : Submodule R S), s * w ∈ I • (⊤ : Submodule R S) := by
      intro w hw
      refine Submodule.smul_induction_on hw (fun r hr u _ ↦ ?_)
        (fun w₁ w₂ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
      rw [Algebra.smul_def r u, mul_left_comm, ← Algebra.smul_def r (s * u)]
      exact Submodule.smul_mem_smul hr trivial
    simpa only [mul_one] using hmul 1 h1S
  exact ((Module.FaithfullyFlat.iff_flat_and_proper_ideal R S).mp hff).2 I hI_ne hIT
theorem faithfullyFlat_mod_p_pow_trans {R A₀ A' : Type u} [CommRing R] [CommRing A₀]
    [CommRing A'] [Algebra R A₀] [Algebra A₀ A'] [Algebra R A'] [IsScalarTower R A₀ A']
    {p : ℕ}
    (h1 : ∀ N : ℕ, Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
      (A₀ ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀)))
    (h2 : ∀ N : ℕ, Module.FaithfullyFlat (A₀ ⧸ Ideal.span {(p : A₀) ^ N})
      (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A'))) :
    ∀ N : ℕ, Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
      (A' ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A')) := by
  intro N
  have hmap1 :
      (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀) = Ideal.span {(p : A₀) ^ N} := by
    rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
  have hmap2 : (Ideal.span {(p : R) ^ N}).map (algebraMap R A') =
      (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A') := by
    rw [← hmap1, Ideal.map_map, ← IsScalarTower.algebraMap_eq R A₀ A']
  let e1 : (A₀ ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀)) ≃+*
      (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) := Ideal.quotEquivOfEq hmap1
  let e2 : (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A')) ≃+*
      (A' ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A')) := Ideal.quotEquivOfEq hmap2.symm
  let _ : Algebra (R ⧸ Ideal.span {(p : R) ^ N}) (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) :=
    (e1.toRingHom.comp (algebraMap _ _)).toAlgebra
  have h1' : Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
      (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) :=
    faithfullyFlat_of_ringEquiv (RingEquiv.refl _) e1 (fun _ ↦ rfl) (h1 N)
  let _ : Algebra (R ⧸ Ideal.span {(p : R) ^ N})
      (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A')) :=
    ((algebraMap (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) _).comp
      (algebraMap (R ⧸ Ideal.span {(p : R) ^ N}) _)).toAlgebra
  have : IsScalarTower (R ⧸ Ideal.span {(p : R) ^ N}) (A₀ ⧸ Ideal.span {(p : A₀) ^ N})
      (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A')) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have h12 : Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
      (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A')) :=
    Module.FaithfullyFlat.trans _ (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) _
  refine faithfullyFlat_of_ringEquiv
    (RingEquiv.refl _) e2 (fun r ↦ ?_) h12
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
  change e2 (algebraMap (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) _
    (e1 (algebraMap (R ⧸ Ideal.span {(p : R) ^ N}) _ (Ideal.Quotient.mk _ x)))) = _
  have hstep1 : algebraMap (R ⧸ Ideal.span {(p : R) ^ N})
      (A₀ ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀)) (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (algebraMap R A₀ x) := by
    rw [← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply R (R ⧸ Ideal.span {(p : R) ^ N}),
      IsScalarTower.algebraMap_apply R A₀, Ideal.Quotient.algebraMap_eq]
  have hstep2 : e1 (Ideal.Quotient.mk _ (algebraMap R A₀ x)) =
      Ideal.Quotient.mk _ (algebraMap R A₀ x) := Ideal.quotEquivOfEq_mk hmap1 _
  have hstep3 : algebraMap (A₀ ⧸ Ideal.span {(p : A₀) ^ N})
      (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A'))
      (Ideal.Quotient.mk _ (algebraMap R A₀ x)) =
      Ideal.Quotient.mk _ (algebraMap R A' x) := by
    rw [← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply A₀ (A₀ ⧸ Ideal.span {(p : A₀) ^ N}),
      IsScalarTower.algebraMap_apply A₀ A', Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply R A₀ A']
  have hstep4 : algebraMap (R ⧸ Ideal.span {(p : R) ^ N})
      (A' ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A'))
      (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (algebraMap R A' x) := by
    rw [← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply R (R ⧸ Ideal.span {(p : R) ^ N}),
      IsScalarTower.algebraMap_apply R A', Ideal.Quotient.algebraMap_eq]
  rw [hstep1, hstep2, hstep3, RingEquiv.refl_apply, hstep4]
  exact Ideal.quotEquivOfEq_mk hmap2.symm _

def H1 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p],
    let R := MvPowerSeries (Fin m) (WittVector p k)
    ∃ (A : Type) (_ : CommRing A) (_ : Nontrivial A) (_ : Algebra R A)
      (_ : Fact ¬ IsUnit (p : A)) (_ : IsAdicComplete (Ideal.span {(p : A)}) A),
    IsSMulRegular A (p : A) ∧
    (∃ t : A, t^p ∣ (p : A) ∧ IsAdicComplete (Ideal.span {t}) A) ∧
    (Function.Surjective fun x : ModP A p ↦ x ^ p) ∧
    (RingHom.ker (WittVector.fontaineTheta A p)).IsPrincipal ∧
    ∀ N : ℕ, Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
      (A ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A))

def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Nontrivial A] [Fact ¬ IsUnit (p : A)]
    [IsAdicComplete (Ideal.span {(p : A)}) A],
    IsSMulRegular A (p : A) → ((∃ t : A, t^p ∣ (p : A) ∧ IsAdicComplete (Ideal.span {t}) A) ∧
    (Function.Surjective fun x : ModP A p ↦ x ^ p) ∧
    (RingHom.ker (WittVector.fontaineTheta A p)).IsPrincipal) →
    ∀ F : Polynomial A, F.Monic → 1 ≤ F.natDegree →
    ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (_ : Algebra A B)
      (_ : Fact ¬ IsUnit (p : B)) (_ : IsAdicComplete (Ideal.span {(p : B)}) B),
    IsSMulRegular B (p : B) ∧
    (∃ t : B, t^p ∣ (p : B) ∧ IsAdicComplete (Ideal.span {t}) B) ∧
    (Function.Surjective fun x : ModP B p ↦ x ^ p) ∧
    (RingHom.ker (WittVector.fontaineTheta B p)).IsPrincipal ∧
    (∃ h : PreTilt A p →+* PreTilt B p, ∀ x, (h x).untilt = algebraMap A B x.untilt) ∧
    (∃ t : PreTilt B p, Polynomial.aeval t.untilt F = 0) ∧
    ∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A) ^ N})
      (B ⧸ (Ideal.span {(p : A) ^ N}).map (algebraMap A B))

def H3 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p],
    let A := MvPowerSeries (Fin m) (WittVector p k)
    ∀ (S : Type) [CommRing S] [Algebra A S] [Module.Finite A S]
    (B : Type) [CommRing B] [Nontrivial B] [Fact ¬ IsUnit (p : B)]
    [IsAdicComplete (Ideal.span {(p : B)}) B] [Algebra A B]
    (θ : S) (g : A) (a : ℕ),
    IsSMulRegular B (p : B) → ((∃ t : B, t^p ∣ (p : B) ∧ IsAdicComplete (Ideal.span {t}) B) ∧
    (Function.Surjective fun x : ModP B p ↦ x ^ p) ∧
    (RingHom.ker (WittVector.fontaineTheta B p)).IsPrincipal) →
    (∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A) ^ N})
      (B ⧸ (Ideal.span {(p : A) ^ N}).map (algebraMap A B))) →
    IsSMulRegular (A ⧸ Ideal.span {(p : A)}) g →
    RingHom.ker ((Polynomial.aeval θ).toRingHom : Polynomial A →+* S) =
      Ideal.span {minpoly A θ} →
    (∀ s : S, algebraMap A S ((p : A)^a * g) * s ∈ Algebra.adjoin A ({θ} : Set S)) →
    (∃ t : PreTilt B p, t.untilt = algebraMap A B g) →
    (∃ α : B, Polynomial.aeval α (minpoly A θ) = 0) →
    RingTheory.Sequence.IsWeaklyRegular B
        (((p : A) :: List.ofFn (MvPowerSeries.X : Fin m → A)).map (algebraMap A B)) ∧
      IsSMulRegular B (algebraMap A B ((p : A) * g)) ∧
      ∀ r : ℕ, 1 ≤ r →
        let L₀ := Localization.Away (algebraMap A B ((p : A) * g))
        ∃ (π_r : B) (u_pg : Bˣ) (ψ₀ : S →+* L₀),
          π_r ^ (p ^ r) = (u_pg : B) * algebraMap A B ((p : A) * g) ∧
          (∀ a : A, ψ₀ (algebraMap A S a) = algebraMap B L₀ (algebraMap A B a)) ∧
          (∀ y : S, ∃ b : B, algebraMap B L₀ b = algebraMap B L₀ π_r * ψ₀ y)

def H4 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
    (S : Type) [CommRing S] [IsDomain S]
    [Algebra (MvPowerSeries (Fin m) (WittVector p k)) S]
    [Module.Finite (MvPowerSeries (Fin m) (WittVector p k)) S],
    let R := MvPowerSeries (Fin m) (WittVector p k)
    Function.Injective (algebraMap R S) → 
    ∃ (θ : S) (g : R) (a : ℕ),
      (minpoly R θ).Monic ∧
      1 ≤ (minpoly R θ).natDegree ∧
      RingHom.ker ((Polynomial.aeval θ).toRingHom : Polynomial R →+* S) =
        Ideal.span {minpoly R θ} ∧
      IsSMulRegular (R ⧸ Ideal.span {(p : R)}) g ∧
      g ≠ 0 ∧
      ∀ s : S, algebraMap R S ((p : R) ^ a * g) * s ∈ Algebra.adjoin R ({θ} : Set S)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R4_H3_R1.H2 := by
  intro tower root clearDen prim p m _ k _ _ _ S _ _ _ _ _ φ _ hinj hfin A
  let _ : Algebra A S := φ.toAlgebra
  have : Module.Finite A S := hfin
  obtain ⟨θ,g,a,hmono,hdeg,hker,hgreg,hg,hcond⟩ := prim p m k S hinj
  obtain ⟨U,_,_,_,_,_,hpU,hπU,hFU,hθU,hffU⟩ := tower p m k
  obtain ⟨V,_,_,_,_,_,hpV,hπV,hFV,hθV,_,⟨t,ht⟩,hffV⟩ :=
    root p U hpU ⟨hπU,hFU,hθU⟩ _ (Polynomial.monic_X_sub_C (algebraMap A U g)) (by simp)
  let _ : Algebra A V := ((algebraMap U V).comp (algebraMap A U)).toAlgebra
  have : IsScalarTower A U V := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨B,_,_,_,_,_,hpB,hπB,hFB,hθB,⟨f,hf⟩,⟨w,hw⟩,hffB⟩ :=
    root p V hpV ⟨hπV,hFV,hθV⟩ _ (hmono.map (algebraMap A V)) (by rw [hmono.natDegree_map]; exact hdeg)
  let _ : Algebra A B := ((algebraMap V B).comp (algebraMap A V)).toAlgebra
  have : IsScalarTower A V B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hff := faithfullyFlat_mod_p_pow_trans (faithfullyFlat_mod_p_pow_trans hffU hffV) hffB
  refine ⟨g,B,inferInstance,inferInstance,hg,hff,
    clearDen p m k S B θ g a hpB ⟨hπB,hFB,hθB⟩ hff hgreg hker hcond ⟨f t,?_⟩ ⟨w.untilt,?_⟩⟩
  · rw [map_sub,Polynomial.aeval_X,Polynomial.aeval_C,sub_eq_zero] at ht
    rw [hf,ht,← IsScalarTower.algebraMap_apply A U V,← IsScalarTower.algebraMap_apply A V B]
  · rwa [Polynomial.aeval_map_algebraMap] at hw
end OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R4_H3_R1_H2_R1
