import OMAReductions.R_mo_191485_R1
import Mathlib

-- Credit: @GusEllerm

/-!
# Virtually free-abelian subgroups are virtually compact special

Every subgroup `K` of a group `G` containing a finite-index free abelian subgroup `L ≃ ℤ^n`
has finite-index intersection `H = K ∩ L`, which embeds as a `ℤ`-submodule of `ℤ^n`.
Over the PID `ℤ`, any submodule of `ℤ^n` is free of finite rank `m`, so `H ≃ ℤ^m`.
Moreover, the right-angled Artin group `Artin ⊤` on the complete graph on `Fin m` is
isomorphic to `ℤ^m`, whence `H` acts transitively and faithfully on `Artin ⊤` itself,
making `C = Set.univ` convex and `F = {1}` a finite fundamental domain.
-/

namespace MO191485H1

open OMA.S_mo_191485

/-- Every pair of generators of `Artin (⊤ : SimpleGraph (Fin m))` commutes. -/
private lemma artin_top_commute_of {m : ℕ} (i j : Fin m) :
    Commute (PresentedGroup.of (rels := relators (⊤ : SimpleGraph (Fin m))) i)
      (PresentedGroup.of (rels := relators (⊤ : SimpleGraph (Fin m))) j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · have hmem : FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹ ∈
        relators (⊤ : SimpleGraph (Fin m)) :=
      ⟨i, j, hij, rfl⟩
    have h1 : PresentedGroup.mk (rels := relators (⊤ : SimpleGraph (Fin m)))
        (FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
    simp only [map_mul, map_inv] at h1
    change PresentedGroup.of i * PresentedGroup.of j = PresentedGroup.of j * PresentedGroup.of i
    have h2 : PresentedGroup.of (rels := relators (⊤ : SimpleGraph (Fin m))) i *
        PresentedGroup.of j * (PresentedGroup.of i)⁻¹ = PresentedGroup.of j := by
      exact mul_inv_eq_one.mp h1
    calc PresentedGroup.of (rels := relators (⊤ : SimpleGraph (Fin m))) i * PresentedGroup.of j
        = PresentedGroup.of i * PresentedGroup.of j * (PresentedGroup.of i)⁻¹ *
            PresentedGroup.of i := by rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = PresentedGroup.of j * PresentedGroup.of i := by rw [h2]

/-- The right-angled Artin group on the complete graph `⊤ : SimpleGraph (Fin m)` is abelian. -/
private lemma artin_top_mul_comm {m : ℕ} (a b : Artin (⊤ : SimpleGraph (Fin m))) :
    a * b = b * a := by
  let gen : Set (Artin (⊤ : SimpleGraph (Fin m))) :=
    Set.range (PresentedGroup.of (rels := relators (⊤ : SimpleGraph (Fin m))))
  have hgen_top : Subgroup.closure gen = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
    change QuotientGroup.mk w ∈ Subgroup.closure gen
    refine FreeGroup.induction_on w (Subgroup.one_mem _)
      (fun i => Subgroup.subset_closure (Set.mem_range_self i))
      (fun i _ => Subgroup.inv_mem _ (Subgroup.subset_closure (Set.mem_range_self i)))
      (fun u v hu hv => by
        rw [QuotientGroup.mk_mul]
        exact Subgroup.mul_mem _ hu hv)
  have hgen_cent : ∀ i : Fin m,
      PresentedGroup.of (rels := relators (⊤ : SimpleGraph (Fin m))) i ∈
        Subgroup.center (Artin (⊤ : SimpleGraph (Fin m))) := by
    intro i
    rw [Subgroup.mem_center_iff]
    intro g
    have hg : g ∈ Subgroup.closure gen := by rw [hgen_top]; trivial
    refine Subgroup.closure_induction
      (p := fun y _ => y * PresentedGroup.of i = PresentedGroup.of i * y)
      ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨j, rfl⟩
      exact (artin_top_commute_of j i).eq
    · simp
    · intro x y _ _ hx hy
      rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
    · intro x _ hx
      have h1 : PresentedGroup.of (rels := relators (⊤ : SimpleGraph (Fin m))) i * x⁻¹ =
          x⁻¹ * PresentedGroup.of i := by
        calc PresentedGroup.of i * x⁻¹
            = x⁻¹ * (x * PresentedGroup.of i) * x⁻¹ := by rw [← mul_assoc, inv_mul_cancel, one_mul]
          _ = x⁻¹ * (PresentedGroup.of i * x) * x⁻¹ := by rw [hx]
          _ = x⁻¹ * PresentedGroup.of i := by rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
      exact h1.symm
  have ha : a ∈ Subgroup.center (Artin (⊤ : SimpleGraph (Fin m))) := by
    have hsub : Subgroup.closure gen ≤ Subgroup.center (Artin (⊤ : SimpleGraph (Fin m))) :=
      (Subgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact hgen_cent i)
    rw [hgen_top] at hsub
    exact hsub trivial
  exact (Subgroup.mem_center_iff.mp ha b).symm

/-- `Multiplicative (Fin m → ℤ)` is isomorphic to `Artin (⊤ : SimpleGraph (Fin m))`. -/
private noncomputable def mulEquiv_artin_top (m : ℕ) :
    Multiplicative (Fin m → ℤ) ≃* Artin (⊤ : SimpleGraph (Fin m)) := by
  let _ : CommGroup (Artin (⊤ : SimpleGraph (Fin m))) :=
    { (inferInstance : Group (Artin (⊤ : SimpleGraph (Fin m)))) with
      mul_comm := artin_top_mul_comm }
  let toZ : Artin (⊤ : SimpleGraph (Fin m)) →* Multiplicative (Fin m → ℤ) :=
    PresentedGroup.toGroup (f := fun i => Multiplicative.ofAdd (Pi.single i (1 : ℤ))) (by
      rintro w ⟨i, j, _, rfl⟩
      simp only [map_mul, map_inv]
      rw [mul_comm ((FreeGroup.lift _) (FreeGroup.of i)), mul_inv_cancel_right, mul_inv_cancel])
  let fromZ : Multiplicative (Fin m → ℤ) →* Artin (⊤ : SimpleGraph (Fin m)) :=
    { toFun := fun v =>
        ∏ i : Fin m,
          (PresentedGroup.of (rels := relators (⊤ : SimpleGraph (Fin m))) i) ^
            (Multiplicative.toAdd v i)
      map_one' := by simp
      map_mul' := fun u v => by
        simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib] }
  have hleft : ∀ v : Multiplicative (Fin m → ℤ), toZ (fromZ v) = v := by
    intro v
    apply Multiplicative.toAdd.injective
    ext j
    have hmap : toZ (fromZ v) =
        ∏ i : Fin m, (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) ^ (Multiplicative.toAdd v i) := by
      dsimp [fromZ]
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_zpow]
      congr 1
      exact PresentedGroup.toGroup.of (rels := relators (⊤ : SimpleGraph (Fin m))) (x := i) _
    rw [hmap, toAdd_prod]
    simp only [toAdd_zpow, toAdd_ofAdd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hright : ∀ x : Artin (⊤ : SimpleGraph (Fin m)), fromZ (toZ x) = x := by
    have hhom : fromZ.comp toZ = MonoidHom.id _ := by
      apply QuotientGroup.monoidHom_ext
      apply FreeGroup.ext_hom
      intro i
      change fromZ (toZ (PresentedGroup.of (rels := relators (⊤ : SimpleGraph (Fin m))) i)) =
        PresentedGroup.of (rels := relators (⊤ : SimpleGraph (Fin m))) i
      have hti : toZ (PresentedGroup.of (rels := relators (⊤ : SimpleGraph (Fin m))) i) =
          Multiplicative.ofAdd (Pi.single i (1 : ℤ)) :=
        PresentedGroup.toGroup.of (rels := relators (⊤ : SimpleGraph (Fin m))) (x := i) _
      rw [hti]
      dsimp [fromZ]
      simp only [Pi.single_apply]
      rw [Finset.prod_eq_single i]
      · simp
      · intro b _ hbi
        rw [if_neg hbi, zpow_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    intro x
    exact congrArg (fun f : _ →* _ => f x) hhom
  exact
    { toFun := fromZ
      invFun := toZ
      left_inv := hleft
      right_inv := hright
      map_mul' := fromZ.map_mul }

/-- If `L ≤ G` has finite index, then `L.subgroupOf K` has finite index in `K`. -/
private lemma finiteIndex_subgroupOf_aux {G : Type} [Group G] (L K : Subgroup G)
    [L.FiniteIndex] : (L.subgroupOf K).FiniteIndex := by
  have : Finite (G ⧸ L) := Subgroup.finite_quotient_of_finiteIndex
  let f : K ⧸ L.subgroupOf K → G ⧸ L :=
    Quotient.lift (fun x : K => (x.1 : G ⧸ L)) (by
      intro a b hab
      have hmem : a⁻¹ * b ∈ L.subgroupOf K := QuotientGroup.leftRel_apply.mp hab
      exact QuotientGroup.eq.mpr hmem)
  have hf : Function.Injective f := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂' q₁ q₂ (fun a b h => ?_) hq
    have h' : ((a.1 : G) : G ⧸ L) = ((b.1 : G) : G ⧸ L) := h
    have hmem : a.1⁻¹ * b.1 ∈ L := QuotientGroup.eq.mp h'
    exact QuotientGroup.eq.mpr hmem
  have : Finite (K ⧸ L.subgroupOf K) := Finite.of_injective f hf
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Any subgroup of `Multiplicative (Fin n → ℤ)` is isomorphic to `Multiplicative (Fin m → ℤ)`
for some `m : ℕ`. -/
private lemma exists_mulEquiv_fin_int {H : Type} [Group H] {n : ℕ}
    (ι : H →* Multiplicative (Fin n → ℤ)) (hι : Function.Injective ι) :
    ∃ m : ℕ, Nonempty (H ≃* Multiplicative (Fin m → ℤ)) := by
  let M : Submodule ℤ (Fin n → ℤ) :=
    { carrier := Set.range (fun h : H => Multiplicative.toAdd (ι h))
      zero_mem' := ⟨1, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a * b, by simp [map_mul]⟩
      smul_mem' := by
        rintro c _ ⟨a, rfl⟩
        exact ⟨a ^ c, by simp [map_zpow]⟩ }
  have : Module.Finite ℤ M := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian M)
  have : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
  let idx := Module.Free.ChooseBasisIndex ℤ M
  let _ : Fintype idx := inferInstance
  let m : ℕ := Fintype.card idx
  let b : Module.Basis (Fin m) ℤ M :=
    (Module.Free.chooseBasis ℤ M).reindex (Fintype.equivFin idx)
  let eM : M ≃+ (Fin m → ℤ) := b.equivFun.toAddEquiv
  let eH : H ≃* Multiplicative M :=
    { toFun := fun h => Multiplicative.ofAdd ⟨Multiplicative.toAdd (ι h), ⟨h, rfl⟩⟩
      invFun := fun x => Classical.choose (Multiplicative.toAdd x).2
      left_inv := fun h => by
        have hspec := Classical.choose_spec (⟨h, rfl⟩ : Multiplicative.toAdd (ι h) ∈ M)
        exact hι (Multiplicative.toAdd.injective hspec)
      right_inv := fun x => by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        exact Classical.choose_spec (Multiplicative.toAdd x).2
      map_mul' := fun a b => by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        simp [map_mul] }
  exact ⟨m, ⟨eH.trans eM.toMultiplicative⟩⟩

theorem main_proof :
    ∀ (G : Type) [Group G] (L : Subgroup G) (n : ℕ),
      L.FiniteIndex → Nonempty (L ≃* Multiplicative (Fin n → ℤ)) →
      ∀ K : Subgroup G, VirtuallyCompactSpecial K := by
  intro G _ L n hL ⟨eL⟩ K
  let _ : L.FiniteIndex := hL
  let H : Subgroup K := L.subgroupOf K
  have hH_fi : H.FiniteIndex := finiteIndex_subgroupOf_aux L K
  let ι : H →* Multiplicative (Fin n → ℤ) :=
    { toFun := fun x => eL ⟨x.1.1, x.2⟩
      map_one' := by
        change eL 1 = 1
        exact map_one eL
      map_mul' := fun a b => by
        change eL (⟨a.1.1, a.2⟩ * ⟨b.1.1, b.2⟩) = _
        exact map_mul eL _ _ }
  have hι : Function.Injective ι := by
    intro a b hab
    have h1 : (⟨a.1.1, a.2⟩ : L) = ⟨b.1.1, b.2⟩ := eL.injective hab
    exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : L → G) h1))
  obtain ⟨m, ⟨eH⟩⟩ := exists_mulEquiv_fin_int ι hι
  let φ_eq : H ≃* Artin (⊤ : SimpleGraph (Fin m)) := eH.trans (mulEquiv_artin_top m)
  refine ⟨H, hH_fi, m, ⊤, φ_eq.toMonoidHom, φ_eq.injective, Set.univ, Set.univ_nonempty,
    fun _ _ _ _ _ _ => trivial, fun _ _ _ => trivial, {1}, Set.finite_singleton 1,
    Set.subset_univ _, fun x _ => ⟨1, Set.mem_singleton 1, φ_eq.symm x, by simp⟩⟩

end MO191485H1

theorem OMA.solution : OMA.R_mo_191485_R1.H1 := MO191485H1.main_proof
