import OMAStatements.S_mo_454335

open OMA.S_mo_454335
open scoped ENNReal

namespace OMA.P_mo_454335

variable {𝕜 : Type} [RCLike 𝕜]
variable {D X : Type*} [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

noncomputable def assemble {I : Type*} (g : I → (D →L[𝕜] 𝕜)) (C : ℝ)
    (hC : 0 ≤ C) (hg : ∀ i, ‖g i‖ ≤ C) : D →L[𝕜] lp (fun _ : I => 𝕜) ∞ := by
  have bound (x : D) (i : I) : ‖g i x‖ ≤ C * ‖x‖ :=
    (g i).le_of_opNorm_le (hg i) x
  let L : D →ₗ[𝕜] lp (fun _ : I => 𝕜) ∞ :=
    { toFun := fun x => ⟨fun i => g i x, memℓp_infty ⟨C * ‖x‖, by
        rintro _ ⟨i, rfl⟩
        exact bound x i⟩⟩
      map_add' := fun x y => lp.ext (funext fun i => (g i).map_add x y)
      map_smul' := fun c x => lp.ext (funext fun i => (g i).map_smul c x) }
  exact L.mkContinuous C fun x =>
    lp.norm_le_of_forall_le (mul_nonneg hC (norm_nonneg x)) (bound x)

theorem extendAmbient (A : Submodule 𝕜 D) (f : A →L[𝕜] Ambient 𝕜 X) :
    ∃ F : D →L[𝕜] Ambient 𝕜 X, ∀ a : A, F (a : D) = f a := by
  let p (i : {g : StrongDual 𝕜 X // ‖g‖ ≤ 1}) : StrongDual 𝕜 A :=
    (lp.evalCLM 𝕜 (fun _ : {g : StrongDual 𝕜 X // ‖g‖ ≤ 1} => 𝕜) ∞ i).comp f
  have hp (i) : ‖p i‖ ≤ ‖f‖ := by
    refine (p i).opNorm_le_bound (norm_nonneg _) fun a => ?_
    change ‖f a i‖ ≤ ‖f‖ * ‖a‖
    exact (lp.norm_apply_le_norm (by simp) (f a) i).trans (f.le_opNorm a)
  choose g hg hnorm using fun i => exists_extension_norm_eq A (p i)
  refine ⟨assemble g ‖f‖ (norm_nonneg _) (fun i => (hnorm i).le.trans (hp i)), ?_⟩
  intro a
  exact lp.ext (funext fun i => hg i a)

noncomputable def canonical : X →ₗᵢ[𝕜] Ambient 𝕜 X := by
  let L := assemble (D := X) (fun i : {g : StrongDual 𝕜 X // ‖g‖ ≤ 1} => i.val)
    1 zero_le_one (fun i => i.property)
  refine { L.toLinearMap with norm_map' := fun x => le_antisymm ?_ ?_ }
  · exact lp.norm_le_of_forall_le (norm_nonneg x) fun i => by
      change ‖i.val x‖ ≤ ‖x‖
      simpa using i.val.le_of_opNorm_le i.property x
  · obtain ⟨g, hg, hx⟩ := exists_dual_vector'' 𝕜 x
    have h := lp.norm_apply_le_norm (by simp) (L x) ⟨g, hg⟩
    change ‖g x‖ ≤ ‖L x‖ at h
    simpa [hx] using h

end OMA.P_mo_454335

open OMA.P_mo_454335

theorem OMA.solution : type_of% @OMA.S_mo_454335.main := by
  intro 𝕜 _ X _ _ _
  refine ⟨⟨canonical⟩, ?_⟩
  intro j
  let Y := LinearMap.range j.toLinearMap
  have hY : IsClosed (Y : Set (Ambient 𝕜 X)) := j.isometry.isClosedEmbedding.isClosed_range
  let inv : Y →L[𝕜] X := j.equivRange.symm.toContinuousLinearEquiv
  have hinv (z : Y) : j (inv z) = (z : Ambient 𝕜 X) :=
    congrArg Subtype.val (j.equivRange.apply_symm_apply z)
  constructor
  · intro he T
    let S := T.comp j.toContinuousLinearMap
    let A := Y.comap S.toLinearMap
    have hA : IsClosed (A : Set X) := hY.preimage S.continuous
    let c := (S.domRestrict A).codRestrict Y (fun a => a.property)
    obtain ⟨f, hf⟩ := he A hA (inv.comp c)
    obtain ⟨F, hF⟩ := extendAmbient Y (j.toContinuousLinearMap.comp (f.comp inv))
    have hFj (x : X) : F (j x) = j (f x) := by
      have h := hF (j.equivRange x)
      change F (j x) = j (f (j.equivRange.symm (j.equivRange x))) at h
      simpa only [LinearIsometryEquiv.symm_apply_apply] using h
    refine ⟨F, T - F, by abel, fun x => ⟨f x, (hFj x).symm⟩, ?_⟩
    intro x y hy
    change T (j x) - F (j x) = j y at hy
    have ht : T (j x) = j (y + f x) := by
      rw [map_add, ← hFj x]
      exact eq_add_of_sub_eq hy
    have hx : x ∈ A := show T (j x) ∈ Y from ⟨y + f x, ht.symm⟩
    have heq := congrArg j (hf ⟨x, hx⟩)
    change j (f x) = j (inv (c ⟨x, hx⟩)) at heq
    rw [hinv] at heq
    change j (f x) = T (j x) at heq
    rw [← heq, hFj, sub_self] at hy
    exact j.injective (hy.symm.trans j.map_zero.symm)
  · intro hs A _ h
    let k := j.comp A.subtypeₗᵢ
    let B := LinearMap.range k.toLinearMap
    let back : B →L[𝕜] A := k.equivRange.symm.toContinuousLinearEquiv
    obtain ⟨T, hT⟩ := extendAmbient B (j.toContinuousLinearMap.comp (h.comp back))
    obtain ⟨F, G, hsum, hFY, hG⟩ := hs T
    let F' := (F.comp j.toContinuousLinearMap).codRestrict Y hFY
    refine ⟨inv.comp F', ?_⟩
    intro a
    have ht := hT (k.equivRange a)
    change T (j (a : X)) = j (h (k.equivRange.symm (k.equivRange a))) at ht
    rw [LinearIsometryEquiv.symm_apply_apply] at ht
    have hf (x : X) : j (inv (F' x)) = F (j x) := hinv (F' x)
    have hsum' : F (j (a : X)) + G (j (a : X)) = j (h a) := by
      rw [← ContinuousLinearMap.add_apply, ← hsum, ht]
    have hy : G (j (a : X)) = j (h a - inv (F' (a : X))) := by
      rw [map_sub, hf, ← hsum']
      abel
    exact (sub_eq_zero.mp (hG (a : X) _ hy)).symm
