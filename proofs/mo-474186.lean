import OMAStatements.S_mo_474186
import Mathlib

namespace OMA_mo_474186

open scoped MonoidAlgebra
open Representation

variable {k G N V M : Type*} [Field k] [Group G] [Group N] [AddCommGroup V] [Module k V]
  [AddCommGroup M] [Module k M]

/-- The socle of a representation, as a `k[N]`-submodule. -/
noncomputable abbrev socle (ρ : Representation k N V) : Submodule k[N] ρ.asModule := sSup {x | IsAtom x}

/-- The socle is preserved by maps intertwining `ρ₁` with a twist of `ρ₂`. -/
lemma socle_map (ρ₁ : Representation k N V) (ρ₂ : Representation k N M) (e : N ≃* N)
    (f : V →ₗ[k] M) (hf : ∀ n v, f (ρ₁ n v) = ρ₂ (e n) (f v)) {v : ρ₁.asModule}
    (hv : v ∈ socle ρ₁) : (f v : ρ₂.asModule) ∈ socle ρ₂ := by
  let E := MonoidAlgebra.mapDomainRingEquiv k e
  have : RingHomSurjective (E : k[N] →+* k[N]) := ⟨E.surjective⟩
  have key : ∀ x v, f (ρ₁.asAlgebraHom x v) = ρ₂.asAlgebraHom (E x) (f v) := fun x v => by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp_all
    | single n a => simp [E, hf]
  let F : ρ₁.asModule →ₛₗ[(E : k[N] →+* k[N])] ρ₂.asModule := ⟨⟨f, f.map_add⟩, key⟩
  have : socle ρ₁ ≤ (socle ρ₂).comap F :=
    sSup_le fun S hS => Submodule.map_le_iff_le_comap.1 ?_
  · exact this hv
  by_cases h : S.map F = ⊥
  · exact h ▸ bot_le
  refine le_sSup ⟨h, fun U hU => ?_⟩
  rw [← inf_of_le_right hU.le, Submodule.map_inf_eq_map_inf_comap,
    hS.2 _ (inf_le_left.lt_of_ne fun h' => hU.not_ge
      (Submodule.map_le_iff_le_comap.2 (inf_eq_left.1 h'))), Submodule.map_bot]

/-- Clifford: the restriction of an irreducible representation to a normal subgroup is
semisimple. -/
lemma socle_res_normal [FiniteDimensional k V] {H N : Subgroup G} [N.Normal] (hNH : N ≤ H)
    (ρ : Representation k H V) [ρ.IsIrreducible] :
    socle (ρ.comp (Subgroup.inclusion hNH)) = ⊤ := by
  set ρN : Representation k N V := ρ.comp (Subgroup.inclusion hNH)
  set T := socle ρN
  have : Nontrivial ρN.asModule := IsSimpleModule.nontrivial k[H] ρ.asModule
  have : IsArtinian k[N] ρN.asModule := isArtinian_of_tower k inferInstance
  obtain ⟨a, ha, -⟩ :=
    (eq_bot_or_exists_atom_le (⊤ : Submodule k[N] ρN.asModule)).resolve_left top_ne_bot
  let U : Subrepresentation ρ := ⟨T.restrictScalars k, fun h v hv =>
    socle_map ρN ρN (MulAut.conjNormal (h : G)) (ρ h) (fun n v => by
      simp only [ρN, MonoidHom.comp_apply, ← Module.End.mul_apply, ← map_mul]
      congr 2; ext; simp) hv⟩
  refine (Submodule.restrictScalars_eq_top_iff ..).1 (congrArg Subrepresentation.toSubmodule
    ((eq_bot_or_eq_top U).resolve_left fun h => ha.1 (eq_bot_iff.2 ((le_sSup (s := {x | IsAtom x}) ha).trans ?_))))
  exact ((Submodule.restrictScalars_eq_bot_iff ..).1 (congrArg Subrepresentation.toSubmodule h)).le

lemma isSemisimple_ind_res_normal [FiniteDimensional k V] {H N : Subgroup G} [N.Normal]
    (hNH : N ≤ H) (ρ : Representation k H V) [ρ.IsIrreducible] :
    IsSemisimpleRepresentation ((ρ.ind H.subtype).comp N.subtype) := by
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  set σ : Representation k N (IndV H.subtype ρ) := (ρ.ind H.subtype).comp N.subtype
  suffices socle σ = ⊤ from .of_sSup_simples_eq_top (by simpa only [isSimpleModule_iff_isAtom])
  have : ((socle σ).restrictScalars k).mkQ = 0 := IndV.hom_ext _ _ fun g => LinearMap.ext fun v =>
    (Submodule.Quotient.mk_eq_zero _).2 <|
      socle_map (ρ.comp (Subgroup.inclusion hNH)) σ (MulAut.conjNormal g⁻¹)
        (IndV.mk H.subtype ρ g) (fun n v => by
          simpa [σ, mul_assoc] using Coinvariants.mk_self_apply
            (tprod ((leftRegular k G).comp H.subtype) ρ) (Subgroup.inclusion hNH n)
            (MonoidAlgebra.single (n.1⁻¹ * g) 1 ⊗ₜ v))
        (socle_res_normal hNH ρ ▸ Submodule.mem_top)
  rw [← Submodule.restrictScalars_eq_top_iff k,
    ← Submodule.ker_mkQ ((socle σ).restrictScalars k), this, LinearMap.ker_zero]

/-- Relative Maschke. -/
lemma isSemisimple_of_normal_finiteIndex [CharZero k] (σ : Representation k G M) (N : Subgroup G)
    [N.Normal] [N.FiniteIndex] [hσN : IsSemisimpleRepresentation (σ.comp N.subtype)] :
    IsSemisimpleRepresentation σ := by
  refine ⟨fun W => ?_⟩
  obtain ⟨W', h⟩ := hσN.exists_isCompl
    ⟨W.toSubmodule, fun n _ hv => W.apply_mem_toSubmodule n.1 hv⟩
  have hc : IsCompl W.toSubmodule W'.toSubmodule :=
    .of_eq (congrArg Subrepresentation.toSubmodule h.inf_eq_bot)
      (congrArg Subrepresentation.toSubmodule h.sup_eq_top)
  let π := W.toSubmodule.projectionOnto _ hc
  let τ := linHom σ W.toRepresentation
  have hπW : ∀ g, ∀ w : W.toSubmodule, τ g π w = w := fun g w => by
    change W.toRepresentation g (π (σ g⁻¹ w)) = w
    rw [Submodule.projectionOnto_apply_left hc ⟨_, W.apply_mem_toSubmodule _ w.2⟩]
    ext; exact σ.self_inv_apply _ _
  have hπ : π ∈ invariants (τ.comp N.subtype) := fun n => by
    refine LinearMap.ext_on_codisjoint hc.codisjoint (fun w hw => ?_) fun u hu => ?_
    · exact (hπW n ⟨w, hw⟩).trans (Submodule.projectionOnto_apply_left hc ⟨w, hw⟩).symm
    · exact (congrArg (W.toRepresentation n) (Submodule.projectionOnto_apply_right hc
        ⟨_, W'.apply_mem_toSubmodule n⁻¹ hu⟩)).trans
          ((map_zero _).trans (Submodule.projectionOnto_apply_right hc ⟨u, hu⟩).symm)
  have := Fintype.ofFinite (G ⧸ N)
  have : Invertible (Fintype.card (G ⧸ N) : k) := invertibleOfNonzero (by simp)
  let P := (τ.quotientToInvariants N).averageMap (V := invariants (τ.comp N.subtype)) ⟨π, hπ⟩
  have hP : ∀ g, τ g P.1 = P.1 := fun g =>
    congrArg Subtype.val ((τ.quotientToInvariants N).averageMap_invariant ⟨π, hπ⟩ (g : G ⧸ N))
  have hPW : ∀ w : W.toSubmodule, P.1 w = w := fun w => by
    have : ∀ q, ((τ.quotientToInvariants N) q ⟨π, hπ⟩).1 w = w := fun q => by
      induction q using QuotientGroup.induction_on with
      | H g => exact hπW g w
    simp [P, GroupAlgebra.average, this, ← Nat.cast_smul_eq_nsmul k]
  have hPσ : ∀ g m, P.1 (σ g m) = W.toRepresentation g (P.1 m) := fun g m => by
    conv_lhs => rw [← hP g]
    change W.toRepresentation g (P.1 (σ g⁻¹ (σ g m))) = _
    rw [σ.inv_self_apply]
  have := LinearMap.isCompl_of_proj hPW
  exact ⟨⟨LinearMap.ker P.1, fun g m (hm : P.1 m = 0) =>
      show P.1 (σ g m) = 0 by rw [hPσ, hm, map_zero]⟩,
    .of_eq (Subrepresentation.toSubmodule_injective this.inf_eq_bot)
      (Subrepresentation.toSubmodule_injective this.sup_eq_top)⟩

end OMA_mo_474186

theorem OMA.solution : type_of% @OMA.S_mo_474186.main := by
  intro k G V _ _ _ _ _ _ _ _ _ _ H ρ _
  have : H.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have := OMA_mo_474186.isSemisimple_ind_res_normal H.toSubgroup.normalCore_le ρ
  exact OMA_mo_474186.isSemisimple_of_normal_finiteIndex _ H.toSubgroup.normalCore
