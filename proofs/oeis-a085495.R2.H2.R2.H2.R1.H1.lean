import OMAReductions.R_oeis_a085495_R2_H2_R2_H2_R1

-- Step oeis-a085495.R2.H2.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a085495.R2.H2.R2.H2.R1
-- Credit: @ebastos

open Matrix Finset

namespace A085495H1

-- ============================================================================
-- Section 1: Basic linear algebra & Maschke irreducibility
-- ============================================================================

private lemma gl_det_eq_one_iff {n : ℕ} (g : GL (Fin n) ℚ) :
    GeneralLinearGroup.det g = 1 ↔ g.val.det = 1 := by
  constructor
  · intro h
    have := congrArg Units.val h
    simpa [GeneralLinearGroup.det] using this
  · intro h
    ext
    simpa [GeneralLinearGroup.det] using h

private lemma gl_mul_det_eq_one_iff {a b : ℕ} (g₁ : GL (Fin a) ℚ) (g₂ : GL (Fin b) ℚ) :
    GeneralLinearGroup.det g₁ * GeneralLinearGroup.det g₂ = 1 ↔ g₁.val.det * g₂.val.det = 1 := by
  constructor
  · intro h
    have := congrArg Units.val h
    simpa [GeneralLinearGroup.det] using this
  · intro h
    ext
    simpa [GeneralLinearGroup.det] using h

private def IsInv {n : ℕ} (H : Subgroup (GL (Fin n) ℚ)) (W : Submodule ℚ (Fin n → ℚ)) : Prop :=
  ∀ g ∈ H, ∀ v ∈ W, g.val.mulVec v ∈ W

private lemma exists_inv_compl {n : ℕ} (H : Subgroup (GL (Fin n) ℚ)) [Finite H]
    (W : Submodule ℚ (Fin n → ℚ)) (hW : IsInv H W) :
    ∃ W' : Submodule ℚ (Fin n → ℚ), IsInv H W' ∧ IsCompl W W' := by
  classical
  let : Fintype H := Fintype.ofFinite H
  let B : (Fin n → ℚ) → (Fin n → ℚ) → ℚ := fun u v =>
    ∑ g : H, ∑ i : Fin n, (g.val.val.mulVec u i) * (g.val.val.mulVec v i)
  have hB_add_right : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂ := by
    intro u v₁ v₂
    simp only [B, Matrix.mulVec_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hB_smul_right : ∀ u (c : ℚ) v, B u (c • v) = c * B u v := by
    intro u c v
    simp only [B, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => by ring
  have hB_add_left : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v := by
    intro u₁ u₂ v
    simp only [B, Matrix.mulVec_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hB_smul_left : ∀ (c : ℚ) u v, B (c • u) v = c * B u v := by
    intro c u v
    simp only [B, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => by ring
  have hB_inv : ∀ (x : H) u v, B (x.val.val.mulVec u) (x.val.val.mulVec v) = B u v := by
    intro x u v
    dsimp only [B]
    refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun g => ?_
    change ∑ i : Fin n, (g.val.val.mulVec (x.val.val.mulVec u) i) *
        (g.val.val.mulVec (x.val.val.mulVec v) i) =
      ∑ i : Fin n, ((g * x).val.val.mulVec u i) * ((g * x).val.val.mulVec v i)
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mulVec_mulVec]
  have hB_pos : ∀ v, B v v = 0 → v = 0 := by
    intro v hv
    have hnonneg : ∀ g ∈ (Finset.univ : Finset H),
        0 ≤ ∑ i : Fin n, (g.val.val.mulVec v i) * (g.val.val.mulVec v i) := fun g _ =>
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hv
    have h1 := hall 1 (Finset.mem_univ 1)
    have h1' : ∑ i : Fin n, v i * v i = 0 := by simpa using h1
    have hall2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (v i)).mp h1'
    ext i
    exact mul_self_eq_zero.mp (hall2 i (Finset.mem_univ i))
  let W' : Submodule ℚ (Fin n → ℚ) := {
    carrier := {v | ∀ w ∈ W, B w v = 0}
    zero_mem' := fun w _ => by
      have := hB_smul_right w 0 0
      simpa using this
    add_mem' := fun {v₁ v₂} h₁ h₂ w hw => by rw [hB_add_right, h₁ w hw, h₂ w hw, add_zero]
    smul_mem' := fun c {v} hv w hw => by rw [hB_smul_right, hv w hw, mul_zero]
  }
  have hW'_inv : IsInv H W' := by
    intro g hg v hv w hw
    have hg_inv : g⁻¹ ∈ H := H.inv_mem hg
    have hw' : g⁻¹.val.mulVec w ∈ W := hW g⁻¹ hg_inv w hw
    have h1 := hv (g⁻¹.val.mulVec w) hw'
    have h2 := hB_inv ⟨g, hg⟩ (g⁻¹.val.mulVec w) v
    have h3 : g.val.mulVec (g⁻¹.val.mulVec w) = w := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    rw [h3] at h2
    exact h2.trans h1
  have hdisj : Disjoint W W' := by
    rw [Submodule.disjoint_def]
    intro v hvW hvW'
    exact hB_pos v (hvW' v hvW)
  -- Rank-nullity for φ : (Fin n → ℚ) →ₗ[ℚ] Module.Dual ℚ W
  let φ : (Fin n → ℚ) →ₗ[ℚ] Module.Dual ℚ W := {
    toFun := fun v => {
      toFun := fun w => B w.val v
      map_add' := fun w₁ w₂ => hB_add_left w₁.val w₂.val v
      map_smul' := fun c w => by simpa [smul_eq_mul] using hB_smul_left c w.val v
    }
    map_add' := fun v₁ v₂ => by ext w; exact hB_add_right w.val v₁ v₂
    map_smul' := fun c v => by ext w; simpa [smul_eq_mul] using hB_smul_right w.val c v
  }
  have hker : LinearMap.ker φ = W' := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, Subtype.forall]
    rfl
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hker] at hrn
  have hrange_le : Module.finrank ℚ (LinearMap.range φ) ≤ Module.finrank ℚ W := by
    calc Module.finrank ℚ (LinearMap.range φ)
        ≤ Module.finrank ℚ (Module.Dual ℚ W) := Submodule.finrank_le _
      _ = Module.finrank ℚ W := Subspace.dual_finrank_eq
  have hsup_eq : Module.finrank ℚ (W ⊔ W' : Submodule ℚ (Fin n → ℚ)) =
      Module.finrank ℚ (Fin n → ℚ) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W W'
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at h1
    have hle := Submodule.finrank_le (W ⊔ W')
    omega
  have hcodisj : Codisjoint W W' := by
    rw [codisjoint_iff]
    exact Submodule.eq_top_of_finrank_eq hsup_eq
  exact ⟨W', hW'_inv, ⟨hdisj, hcodisj⟩⟩

/-- Convert a linear equivalence on `Fin d → ℚ` to an element of `GL (Fin d) ℚ`. -/
private noncomputable def linEquivToGL {d : ℕ}
    (e : (Fin d → ℚ) ≃ₗ[ℚ] (Fin d → ℚ)) : GL (Fin d) ℚ :=
  (Matrix.GeneralLinearGroup.toLin (n := Fin d) (R := ℚ)).symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv e)

private lemma linEquivToGL_mulVec {d : ℕ}
    (e : (Fin d → ℚ) ≃ₗ[ℚ] (Fin d → ℚ)) (v : Fin d → ℚ) :
    (linEquivToGL e).val.mulVec v = e v := by
  have h1 : Matrix.toLin' (linEquivToGL e).val = e.toLinearMap := by
    have h := (Matrix.GeneralLinearGroup.toLin (n := Fin d) (R := ℚ)).apply_symm_apply
      (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
    exact congrArg Units.val h
  exact congrFun (congrArg DFunLike.coe h1) v

private lemma linEquivToGL_det {d : ℕ}
    (e : (Fin d → ℚ) ≃ₗ[ℚ] (Fin d → ℚ)) :
    (linEquivToGL e).val.det = LinearMap.det e.toLinearMap := by
  have hlin : Matrix.toLin' (linEquivToGL e).val = e.toLinearMap := by
    apply LinearMap.ext
    intro v
    exact linEquivToGL_mulVec e v
  rw [← LinearMap.det_toLin', hlin]

private lemma linEquivToGL_trans {d : ℕ}
    (e₁ e₂ : (Fin d → ℚ) ≃ₗ[ℚ] (Fin d → ℚ)) :
    linEquivToGL (e₂.trans e₁) = linEquivToGL e₁ * linEquivToGL e₂ := by
  apply Units.ext
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  simp only [Units.val_mul, Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_apply]
  rw [linEquivToGL_mulVec, linEquivToGL_mulVec, linEquivToGL_mulVec]
  rfl

private lemma linEquivToGL_refl {d : ℕ} :
    linEquivToGL (LinearEquiv.refl ℚ (Fin d → ℚ)) = 1 := by
  apply Units.ext
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  simp only [Units.val_one, Matrix.toLin'_one, LinearMap.id_apply, Matrix.toLin'_apply]
  exact linEquivToGL_mulVec _ v

/-- Restrict an `H`-action to an `H`-invariant subspace `W` of dimension `a`. -/
private noncomputable def restrictHom {n a : ℕ} (H : Subgroup (GL (Fin n) ℚ))
    (W : Submodule ℚ (Fin n → ℚ)) (hW : IsInv H W)
    (e : (Fin a → ℚ) ≃ₗ[ℚ] W) : H →* GL (Fin a) ℚ := by
  let act : H → ((Fin a → ℚ) ≃ₗ[ℚ] (Fin a → ℚ)) := fun g =>
    { toFun := fun u => e.symm ⟨g.val.val.mulVec (e u).val, hW g.val g.prop (e u).val (e u).prop⟩
      invFun := fun u => e.symm ⟨g.val⁻¹.val.mulVec (e u).val,
        hW g.val⁻¹ (H.inv_mem g.prop) (e u).val (e u).prop⟩
      map_add' := fun u v => by
        rw [← map_add]; congr 1; apply Subtype.ext; simp [Matrix.mulVec_add]
      map_smul' := fun c u => by
        rw [← map_smul]; congr 1; apply Subtype.ext; simp [Matrix.mulVec_smul]
      left_inv := fun u => by
        simp [Matrix.mulVec_mulVec]
      right_inv := fun u => by
        simp [Matrix.mulVec_mulVec] }
  refine
    { toFun := fun g => linEquivToGL (act g)
      map_one' := by
        have h1 : act 1 = LinearEquiv.refl ℚ (Fin a → ℚ) := by
          ext u i; simp [act]
        rw [h1, linEquivToGL_refl]
      map_mul' := fun g₁ g₂ => by
        have hm : act (g₁ * g₂) = (act g₂).trans (act g₁) := by
          ext u i
          simp only [act, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            LinearEquiv.trans_apply, Subgroup.coe_mul, Units.val_mul, LinearEquiv.apply_symm_apply,
            Matrix.mulVec_mulVec]
        rw [hm, linEquivToGL_trans] }

private lemma restrictHom_spec {n a : ℕ} (H : Subgroup (GL (Fin n) ℚ))
    (W : Submodule ℚ (Fin n → ℚ)) (hW : IsInv H W)
    (e : (Fin a → ℚ) ≃ₗ[ℚ] W) (g : H) (u : Fin a → ℚ) :
    (e ((restrictHom H W hW e g).val.mulVec u)).val = g.val.val.mulVec (e u).val := by
  dsimp only [restrictHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [linEquivToGL_mulVec]
  simp

/-- Non-splittability implies `H` acts irreducibly on `Fin n → ℚ`. -/
private lemma irred_of_non_split {n : ℕ} (H : Subgroup (GL (Fin n) ℚ)) [Finite H]
    (hdet : ∀ x : H, GeneralLinearGroup.det x.val = 1)
    (hns : ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧
      ∃ (A : Subgroup (GL (Fin a) ℚ)) (B : Subgroup (GL (Fin b) ℚ)),
        Finite A ∧ Finite B ∧ ∃ f : H →* A × B, Function.Injective f ∧
          ∀ x : H, GeneralLinearGroup.det (f x).1.val * GeneralLinearGroup.det (f x).2.val = 1) :
    ∀ W : Submodule ℚ (Fin n → ℚ), IsInv H W → W = ⊥ ∨ W = ⊤ := by
  intro W hW
  by_contra h
  push Not at h
  obtain ⟨hW_bot, hW_top⟩ := h
  obtain ⟨W', hW'_inv, hcompl⟩ := exists_inv_compl H W hW
  set a := Module.finrank ℚ W
  set b := Module.finrank ℚ W'
  have ha_pos : 0 < a := Module.finrank_pos_iff_exists_ne_zero.mpr
    (by
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_bot
      exact ⟨⟨w, hw⟩, fun h => hw0 (congrArg Subtype.val h)⟩)
  have hW'_bot : W' ≠ ⊥ := by
    intro hb
    apply hW_top
    have := hcompl.sup_eq_top
    rwa [hb, sup_bot_eq] at this
  have hb_pos : 0 < b := Module.finrank_pos_iff_exists_ne_zero.mpr
    (by
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'_bot
      exact ⟨⟨w, hw⟩, fun h => hw0 (congrArg Subtype.val h)⟩)
  have hab : a + b = n := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W W'
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun] at h1
    exact h1.symm
  let eW : (Fin a → ℚ) ≃ₗ[ℚ] W := (Module.finBasisOfFinrankEq ℚ W rfl).equivFun.symm
  let eW' : (Fin b → ℚ) ≃ₗ[ℚ] W' := (Module.finBasisOfFinrankEq ℚ W' rfl).equivFun.symm
  let M₁ := restrictHom H W hW eW
  let M₂ := restrictHom H W' hW'_inv eW'
  let E_lin : ((Fin a → ℚ) × (Fin b → ℚ)) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun p => (eW p.1).val + (eW' p.2).val
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]
        abel
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, SetLike.val_smul, RingHom.id_apply,
          smul_add] }
  let E : ((Fin a → ℚ) × (Fin b → ℚ)) ≃ₗ[ℚ] (Fin n → ℚ) :=
    LinearEquiv.ofBijective E_lin
      (by
        have hinj : Function.Injective E_lin := by
          intro p q hpq
          have hsub : (eW (p.1 - q.1)).val = (eW' (q.2 - p.2)).val := by
            simp only [map_sub, Submodule.coe_sub]
            ext i
            have hi := congrFun hpq i
            change (eW p.1).val i + (eW' p.2).val i = (eW q.1).val i + (eW' q.2).val i at hi
            simp only [Pi.sub_apply]
            linarith
          have hmemW : (eW (p.1 - q.1)).val ∈ W := (eW _).prop
          have hmemW' : (eW (p.1 - q.1)).val ∈ W' := hsub ▸ (eW' _).prop
          have hz : (eW (p.1 - q.1)).val = 0 :=
            Submodule.disjoint_def.mp hcompl.disjoint _ hmemW hmemW'
          have hz1 : p.1 = q.1 := sub_eq_zero.mp (eW.injective (by apply Subtype.ext; simpa using hz))
          have hz2 : p.2 = q.2 := by
            have hz' : (eW' (q.2 - p.2)).val = 0 := hsub.symm.trans hz
            exact (sub_eq_zero.mp (eW'.injective (by apply Subtype.ext; simpa using hz'))).symm
          exact Prod.ext hz1 hz2
        refine ⟨hinj, ?_⟩
        intro v
        have hv : v ∈ W ⊔ W' := by rw [hcompl.sup_eq_top]; trivial
        obtain ⟨w, hw, w', hw', rfl⟩ := Submodule.mem_sup.mp hv
        exact ⟨(eW.symm ⟨w, hw⟩, eW'.symm ⟨w', hw'⟩), by simp [E_lin]⟩)
  let A := M₁.range
  let B := M₂.range
  have hA_fin : Finite A := Set.finite_range M₁
  have hB_fin : Finite B := Set.finite_range M₂
  let f : H →* A × B := MonoidHom.prod M₁.rangeRestrict M₂.rangeRestrict
  have hf_inj : Function.Injective f := by
    intro g₁ g₂ hfg
    have h1 : M₁ g₁ = M₁ g₂ := congrArg (fun p => p.1.val) hfg
    have h2 : M₂ g₁ = M₂ g₂ := congrArg (fun p => p.2.val) hfg
    apply Subtype.ext
    apply Units.ext
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    obtain ⟨⟨u₁, u₂⟩, rfl⟩ := E.surjective v
    have hE : E (u₁, u₂) = (eW u₁).val + (eW' u₂).val := rfl
    rw [hE]
    simp only [Matrix.toLin'_apply, Matrix.mulVec_add]
    have hm1 : g₁.val.val.mulVec (eW u₁).val = g₂.val.val.mulVec (eW u₁).val := by
      rw [← restrictHom_spec H W hW eW g₁ u₁, ← restrictHom_spec H W hW eW g₂ u₁]
      change (eW ((M₁ g₁).val.mulVec u₁)).val = (eW ((M₁ g₂).val.mulVec u₁)).val
      rw [h1]
    have hm2 : g₁.val.val.mulVec (eW' u₂).val = g₂.val.val.mulVec (eW' u₂).val := by
      rw [← restrictHom_spec H W' hW'_inv eW' g₁ u₂, ← restrictHom_spec H W' hW'_inv eW' g₂ u₂]
      change (eW' ((M₂ g₁).val.mulVec u₂)).val = (eW' ((M₂ g₂).val.mulVec u₂)).val
      rw [h2]
    rw [hm1, hm2]
  have hf_det : ∀ x : H,
      GeneralLinearGroup.det (f x).1.val * GeneralLinearGroup.det (f x).2.val = 1 := by
    intro x
    rw [gl_mul_det_eq_one_iff]
    change (M₁ x).val.det * (M₂ x).val.det = 1
    have hconj : E.symm.toLinearMap ∘ₗ Matrix.toLin' x.val.val ∘ₗ E.toLinearMap =
        LinearMap.prodMap (Matrix.toLin' (M₁ x).val) (Matrix.toLin' (M₂ x).val) := by
      apply LinearMap.ext
      rintro ⟨u₁, u₂⟩
      apply E.injective
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, LinearMap.prodMap_apply, Matrix.toLin'_apply]
      change x.val.val.mulVec ((eW u₁).val + (eW' u₂).val) =
        (eW ((M₁ x).val.mulVec u₁)).val + (eW' ((M₂ x).val.mulVec u₂)).val
      rw [Matrix.mulVec_add, restrictHom_spec, restrictHom_spec]
    have hdet_eq : (M₁ x).val.det * (M₂ x).val.det = x.val.val.det := by
      calc (M₁ x).val.det * (M₂ x).val.det
          = LinearMap.det (Matrix.toLin' (M₁ x).val) *
              LinearMap.det (Matrix.toLin' (M₂ x).val) := by rw [LinearMap.det_toLin', LinearMap.det_toLin']
        _ = LinearMap.det (LinearMap.prodMap (Matrix.toLin' (M₁ x).val)
              (Matrix.toLin' (M₂ x).val)) := (LinearMap.det_prodMap _ _).symm
        _ = LinearMap.det (E.symm.toLinearMap ∘ₗ Matrix.toLin' x.val.val ∘ₗ E.toLinearMap) := by
              rw [hconj]
        _ = LinearMap.det (Matrix.toLin' x.val.val) := LinearMap.det_conj _ E.symm
        _ = x.val.val.det := LinearMap.det_toLin' _
    rw [hdet_eq]
    exact (gl_det_eq_one_iff x.val).mp (hdet x)
  exact hns ⟨a, b, ha_pos, hb_pos, hab, A, B, hA_fin, hB_fin, f, hf_inj, hf_det⟩

-- ============================================================================
-- Section 2: Block systems (imprimitivity) and maximality
-- ============================================================================

private structure BlockSystem {n : ℕ} (H : Subgroup (GL (Fin n) ℚ)) (k : ℕ) where
  W : Fin k → Submodule ℚ (Fin n → ℚ)
  ne_bot : ∀ i, W i ≠ ⊥
  indep : iSupIndep W
  sup_eq : ⨆ i, W i = ⊤
  perm : ∀ g ∈ H, ∀ i, ∃ j, (W i).map (Matrix.toLin' g.val) = W j

private lemma finrank_iSup_finset {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] {ι : Type*} [DecidableEq ι] (W : ι → Submodule ℚ V)
    (hind : iSupIndep W) (s : Finset ι) :
    Module.finrank ℚ (⨆ i ∈ s, W i : Submodule ℚ V) = ∑ i ∈ s, Module.finrank ℚ (W i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    have hdisj : Disjoint (W a) (⨆ i ∈ s, W i) := by
      have := hind.disjoint_biSup (x := a) (y := (s : Set ι)) ha
      simpa using this
    have h := Submodule.finrank_sup_add_finrank_inf_eq (W a) (⨆ i ∈ s, W i)
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at h
    omega

private lemma blockSystem_card_le {n k : ℕ} {H : Subgroup (GL (Fin n) ℚ)}
    (bs : BlockSystem H k) : k ≤ n := by
  have hsum := finrank_iSup_finset bs.W bs.indep Finset.univ
  have htop : (⨆ i ∈ (Finset.univ : Finset (Fin k)), bs.W i) = ⊤ := by
    simpa using bs.sup_eq
  rw [htop, finrank_top, Module.finrank_fin_fun] at hsum
  have hge : ∀ i : Fin k, 1 ≤ Module.finrank ℚ (bs.W i) := fun i =>
    Module.finrank_pos_iff_exists_ne_zero.mpr (by
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (bs.ne_bot i)
      exact ⟨⟨w, hw⟩, fun h => hw0 (congrArg Subtype.val h)⟩)
  calc k = ∑ _i : Fin k, 1 := by simp
    _ ≤ ∑ i : Fin k, Module.finrank ℚ (bs.W i) := Finset.sum_le_sum fun i _ => hge i
    _ = n := hsum.symm

private lemma blockSystem_one {n : ℕ} (hn : 0 < n) (H : Subgroup (GL (Fin n) ℚ)) :
    Nonempty (BlockSystem H 1) := by
  refine ⟨⟨fun _ => ⊤, ?_, ?_, ?_, ?_⟩⟩
  · intro i hbot
    have : Module.finrank ℚ (⊤ : Submodule ℚ (Fin n → ℚ)) = 0 := by rw [hbot, finrank_bot]
    rw [finrank_top, Module.finrank_fin_fun] at this
    omega
  · intro i
    have hempty : (⨆ (j : Fin 1) (_ : j ≠ i), (⊤ : Submodule ℚ (Fin n → ℚ))) = ⊥ := by
      refine iSup_eq_bot.mpr fun j => iSup_eq_bot.mpr fun hne => ?_
      exact absurd (Subsingleton.elim j i) hne
    rw [hempty]
    exact disjoint_bot_right
  · simp
  · intro g _ i
    refine ⟨i, ?_⟩
    rw [Submodule.map_top]
    apply LinearMap.range_eq_top.mpr
    intro v
    exact ⟨g⁻¹.val.mulVec v, by
      simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, Matrix.one_mulVec]⟩

private lemma blockSystem_unique_j {n k : ℕ} {H : Subgroup (GL (Fin n) ℚ)}
    (bs : BlockSystem H k) {i j₁ j₂ : Fin k} {g : GL (Fin n) ℚ}
    (h1 : (bs.W i).map (Matrix.toLin' g.val) = bs.W j₁)
    (h2 : (bs.W i).map (Matrix.toLin' g.val) = bs.W j₂) : j₁ = j₂ := by
  by_contra hne
  have hdisj : Disjoint (bs.W j₁) (bs.W j₂) := bs.indep.pairwiseDisjoint hne
  have heq : bs.W j₁ = bs.W j₂ := h1.symm.trans h2
  rw [heq, disjoint_self] at hdisj
  exact bs.ne_bot j₂ hdisj

private noncomputable def blockPerm {n k : ℕ} {H : Subgroup (GL (Fin n) ℚ)}
    (bs : BlockSystem H k) : H →* Equiv.Perm (Fin k) := by
  classical
  let act : H → Fin k → Fin k := fun g i => (bs.perm g.val g.prop i).choose
  have hact : ∀ g : H, ∀ i : Fin k, (bs.W i).map (Matrix.toLin' g.val.val) = bs.W (act g i) :=
    fun g i => (bs.perm g.val g.prop i).choose_spec
  have hmul : ∀ g₁ g₂ : H, ∀ i : Fin k, act (g₁ * g₂) i = act g₁ (act g₂ i) := by
    intro g₁ g₂ i
    apply blockSystem_unique_j bs (hact (g₁ * g₂) i)
    rw [Subgroup.coe_mul, Units.val_mul, Matrix.toLin'_mul, Submodule.map_comp,
      hact g₂ i, hact g₁ (act g₂ i)]
  have hone : ∀ i : Fin k, act 1 i = i := by
    intro i
    apply blockSystem_unique_j bs (hact 1 i)
    simp
  refine
    { toFun := fun g =>
        { toFun := act g
          invFun := act g⁻¹
          left_inv := fun i => by rw [← hmul, inv_mul_cancel, hone]
          right_inv := fun i => by rw [← hmul, mul_inv_cancel, hone] }
      map_one' := by apply Equiv.ext; intro i; exact hone i
      map_mul' := fun g₁ g₂ => by apply Equiv.ext; intro i; exact hmul g₁ g₂ i }

private lemma blockPerm_spec {n k : ℕ} {H : Subgroup (GL (Fin n) ℚ)}
    (bs : BlockSystem H k) (g : H) (i : Fin k) :
    (bs.W i).map (Matrix.toLin' g.val.val) = bs.W (blockPerm bs g i) :=
  (bs.perm g.val g.prop i).choose_spec

private lemma iSupIndep_eq_zero_of_sum_eq_zero {V : Type*} [AddCommGroup V] [Module ℚ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (W : ι → Submodule ℚ V)
    (hind : iSupIndep W) (v : ι → V) (hv : ∀ i, v i ∈ W i)
    (hsum : ∑ i : ι, v i = 0) : ∀ i, v i = 0 := by
  intro i
  have hmem1 : v i ∈ W i := hv i
  have hneg : v i = -(∑ j ∈ Finset.univ.erase i, v j) := by
    have := Finset.add_sum_erase Finset.univ v (Finset.mem_univ i)
    rw [hsum] at this
    exact eq_neg_of_add_eq_zero_left this
  have hmem2 : v i ∈ ⨆ j ∈ ({j : ι | j ≠ i} : Set ι), W j := by
    rw [hneg]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hne (hv j))
  have hdisj : Disjoint (W i) (⨆ j ∈ ({j : ι | j ≠ i} : Set ι), W j) :=
    hind.disjoint_biSup (by simp)
  exact Submodule.disjoint_def.mp hdisj _ hmem1 hmem2

-- ============================================================================
-- Section 3: Wreath product linear maps, determinants, and maximality
-- ============================================================================

private noncomputable def wreathLin {k d : ℕ}
    (σ : Equiv.Perm (Fin k)) (b : Fin k → GL (Fin d) ℚ) :
    (Fin k → Fin d → ℚ) ≃ₗ[ℚ] (Fin k → Fin d → ℚ) where
  toFun v i := (b (σ⁻¹ i)).val.mulVec (v (σ⁻¹ i))
  invFun v i := (b i)⁻¹.val.mulVec (v (σ i))
  map_add' u v := by ext i r; simp [Matrix.mulVec_add]
  map_smul' c u := by ext i r; simp [Matrix.mulVec_smul]
  left_inv v := by
    ext i r
    have hσ : σ⁻¹ (σ i) = i := Equiv.symm_apply_apply σ i
    simp only [hσ, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec]
  right_inv v := by
    ext i r
    have hσ : σ (σ⁻¹ i) = i := Equiv.apply_symm_apply σ i
    simp only [hσ, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec]

private lemma wreathLin_refl {k d : ℕ} :
    wreathLin (1 : Equiv.Perm (Fin k)) (fun _ => (1 : GL (Fin d) ℚ)) =
      LinearEquiv.refl ℚ (Fin k → Fin d → ℚ) := by
  ext v i r
  simp [wreathLin]

private lemma wreathLin_trans {k d : ℕ}
    (σ₁ σ₂ : Equiv.Perm (Fin k)) (b₁ b₂ : Fin k → GL (Fin d) ℚ) :
    (wreathLin σ₂ b₂).trans (wreathLin σ₁ b₁) =
      wreathLin (σ₁ * σ₂) (fun j => b₁ (σ₂ j) * b₂ j) := by
  ext v i r
  have h1 : (σ₁ * σ₂)⁻¹ i = σ₂⁻¹ (σ₁⁻¹ i) := by
    rw [_root_.mul_inv_rev]; rfl
  have h2 : σ₂ (σ₂⁻¹ (σ₁⁻¹ i)) = σ₁⁻¹ i := Equiv.apply_symm_apply σ₂ (σ₁⁻¹ i)
  simp only [LinearEquiv.trans_apply, wreathLin, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, h1, h2, Units.val_mul, Matrix.mulVec_mulVec]

private lemma wreathLin_symm {k d : ℕ}
    (σ : Equiv.Perm (Fin k)) (b : Fin k → GL (Fin d) ℚ) :
    (wreathLin σ b).symm = wreathLin σ⁻¹ (fun j => (b (σ⁻¹ j))⁻¹) := by
  ext v i r
  simp [wreathLin]

private lemma det_wreathLin_update {k d : ℕ} (i₀ : Fin k) (x : GL (Fin d) ℚ) :
    LinearMap.det (wreathLin (1 : Equiv.Perm (Fin k))
      (Function.update (fun _ => (1 : GL (Fin d) ℚ)) i₀ x)).toLinearMap = x.val.det := by
  let split : (Fin k → Fin d → ℚ) ≃ₗ[ℚ] (Fin d → ℚ) × ({i : Fin k // i ≠ i₀} → Fin d → ℚ) :=
    { toFun := fun v => (v i₀, fun j => v j.val)
      invFun := fun p i => if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
      map_add' := fun u v => rfl
      map_smul' := fun c u => rfl
      left_inv := fun v => by ext i r; by_cases h : i = i₀ <;> simp [h]
      right_inv := fun p => by
        apply Prod.ext
        · simp
        · ext ⟨j, hj⟩ r; simp [hj] }
  have hconj : split.toLinearMap ∘ₗ
      (wreathLin (1 : Equiv.Perm (Fin k))
        (Function.update (fun _ => (1 : GL (Fin d) ℚ)) i₀ x)).toLinearMap ∘ₗ
      split.symm.toLinearMap =
      LinearMap.prodMap (Matrix.toLin' x.val) LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨u, w⟩
    have h1 : ∀ t : Fin k, (Equiv.symm (1 : Equiv.Perm (Fin k))) t = t := fun _ => rfl
    apply Prod.ext
    · ext r
      simp [split, wreathLin, Matrix.toLin'_apply, h1]
    · ext ⟨j, hj⟩ r
      simp [split, wreathLin, hj, h1]
  calc LinearMap.det (wreathLin (1 : Equiv.Perm (Fin k))
        (Function.update (fun _ => (1 : GL (Fin d) ℚ)) i₀ x)).toLinearMap
      = LinearMap.det (split.toLinearMap ∘ₗ
          (wreathLin (1 : Equiv.Perm (Fin k))
            (Function.update (fun _ => (1 : GL (Fin d) ℚ)) i₀ x)).toLinearMap ∘ₗ
          split.symm.toLinearMap) := (LinearMap.det_conj _ _).symm
    _ = LinearMap.det (LinearMap.prodMap (Matrix.toLin' x.val) LinearMap.id) := by rw [hconj]
    _ = LinearMap.det (Matrix.toLin' x.val) * LinearMap.det (LinearMap.id (R := ℚ)
          (M := {i : Fin k // i ≠ i₀} → Fin d → ℚ)) := LinearMap.det_prodMap _ _
    _ = x.val.det := by rw [LinearMap.det_toLin', LinearMap.det_id, mul_one]

private lemma det_swap_pair :
    LinearMap.det ({
      toFun := fun p : ℚ × ℚ => (p.2, p.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    } : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)) = -1 := by
  let e : (Fin 2 → ℚ) ≃ₗ[ℚ] (ℚ × ℚ) :=
    { toFun := fun v => (v 0, v 1)
      invFun := fun p => ![p.1, p.2]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by ext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  have hconj : e.symm.toLinearMap ∘ₗ ({
      toFun := fun p : ℚ × ℚ => (p.2, p.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    } : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)) ∘ₗ e.toLinearMap = Matrix.toLin' !![(0 : ℚ), 1; 1, 0] := by
    apply LinearMap.ext
    intro v
    ext i
    change (![v 1, v 0] : Fin 2 → ℚ) i = _
    fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hdet := (LinearMap.det_conj ({
      toFun := fun p : ℚ × ℚ => (p.2, p.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    } : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)) e.symm).symm
  rw [hdet]
  change LinearMap.det (e.symm.toLinearMap ∘ₗ _ ∘ₗ e.toLinearMap) = -1
  rw [hconj, LinearMap.det_toLin', Matrix.det_fin_two]
  norm_num

private lemma det_swap_vec (d : ℕ) :
    LinearMap.det ({
      toFun := fun p : (Fin d → ℚ) × (Fin d → ℚ) => (p.2, p.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    } : ((Fin d → ℚ) × (Fin d → ℚ)) →ₗ[ℚ] ((Fin d → ℚ) × (Fin d → ℚ))) = (-1 : ℚ) ^ d := by
  induction d with
  | zero =>
    have h : ({
      toFun := fun p : (Fin 0 → ℚ) × (Fin 0 → ℚ) => (p.2, p.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    } : ((Fin 0 → ℚ) × (Fin 0 → ℚ)) →ₗ[ℚ] ((Fin 0 → ℚ) × (Fin 0 → ℚ))) = LinearMap.id := by
      apply LinearMap.ext; rintro ⟨u, v⟩; apply Prod.ext <;> ext i <;> exact Fin.elim0 i
    rw [h, LinearMap.det_id, pow_zero]
  | succ m ih =>
    let split : ((Fin (m + 1) → ℚ) × (Fin (m + 1) → ℚ)) ≃ₗ[ℚ]
        (ℚ × ℚ) × ((Fin m → ℚ) × (Fin m → ℚ)) :=
      { toFun := fun p => ((p.1 0, p.2 0), (fun i => p.1 i.succ, fun i => p.2 i.succ))
        invFun := fun q => (Fin.cons q.1.1 q.2.1, Fin.cons q.1.2 q.2.2)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun ⟨u, v⟩ => by
          apply Prod.ext <;> ext i <;> refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨⟨a, b⟩, ⟨u, v⟩⟩ => by
          apply Prod.ext
          · simp
          · apply Prod.ext <;> ext i <;> simp }
    have hconj : split.toLinearMap ∘ₗ ({
        toFun := fun p : (Fin (m + 1) → ℚ) × (Fin (m + 1) → ℚ) => (p.2, p.1)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
      } : ((Fin (m + 1) → ℚ) × (Fin (m + 1) → ℚ)) →ₗ[ℚ] ((Fin (m + 1) → ℚ) × (Fin (m + 1) → ℚ))) ∘ₗ
        split.symm.toLinearMap =
        LinearMap.prodMap
          ({ toFun := fun p : ℚ × ℚ => (p.2, p.1), map_add' := fun _ _ => rfl,
             map_smul' := fun _ _ => rfl })
          ({ toFun := fun p : (Fin m → ℚ) × (Fin m → ℚ) => (p.2, p.1),
             map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }) := by
      apply LinearMap.ext
      rintro ⟨⟨a, b⟩, ⟨u, v⟩⟩
      simp [split]
    rw [← LinearMap.det_conj _ split, hconj, LinearMap.det_prodMap, det_swap_pair, ih, pow_succ']

private lemma det_wreathLin_swap {k d : ℕ} {i₀ i₁ : Fin k} (hne : i₀ ≠ i₁) :
    LinearMap.det (wreathLin (Equiv.swap i₀ i₁) (fun _ => (1 : GL (Fin d) ℚ))).toLinearMap =
      (-1 : ℚ) ^ d := by
  let split : (Fin k → Fin d → ℚ) ≃ₗ[ℚ]
      ((Fin d → ℚ) × (Fin d → ℚ)) × ({i : Fin k // i ≠ i₀ ∧ i ≠ i₁} → Fin d → ℚ) :=
    { toFun := fun v => ((v i₀, v i₁), fun j => v j.val)
      invFun := fun p i =>
        if h0 : i = i₀ then p.1.1 else if h1 : i = i₁ then p.1.2 else p.2 ⟨i, h0, h1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by
        ext i r
        by_cases h0 : i = i₀
        · simp [h0]
        · by_cases h1 : i = i₁
          · subst h1; simp [h0]
          · simp [h0, h1]
      right_inv := fun ⟨⟨u, w⟩, rest⟩ => by
        apply Prod.ext
        · apply Prod.ext
          · simp
          · simp [hne.symm]
        · ext ⟨j, hj0, hj1⟩ r; simp [hj0, hj1] }
  have hconj : split.toLinearMap ∘ₗ (wreathLin (Equiv.swap i₀ i₁)
      (fun _ => (1 : GL (Fin d) ℚ))).toLinearMap ∘ₗ split.symm.toLinearMap =
      LinearMap.prodMap
        ({ toFun := fun p : (Fin d → ℚ) × (Fin d → ℚ) => (p.2, p.1),
           map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
        LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨⟨u, w⟩, rest⟩
    apply Prod.ext
    · apply Prod.ext
      · ext r; simp [split, wreathLin, Equiv.swap_apply_left, hne.symm]
      · ext r; simp [split, wreathLin, Equiv.swap_apply_right]
    · ext ⟨j, hj0, hj1⟩ r
      simp [split, wreathLin, Equiv.swap_apply_of_ne_of_ne hj0 hj1, hj0, hj1]
  rw [← LinearMap.det_conj _ split, hconj, LinearMap.det_prodMap, det_swap_vec,
    LinearMap.det_id, mul_one]

-- ============================================================================
-- Section 4: Primitive group normal abelian subgroup -> cyclic & phi(|A|) <= d
-- ============================================================================

private lemma normal_abelian_cyclic_totient {d : ℕ} (hd : 2 ≤ d)
    (B : Subgroup (GL (Fin d) ℚ)) [Finite B]
    (hB_irred : ∀ U : Submodule ℚ (Fin d → ℚ), IsInv B U → U = ⊥ ∨ U = ⊤)
    (hB_prim : ∀ m : ℕ, Nonempty (BlockSystem B m) → m ≤ 1)
    (A : Subgroup B) (hA_norm : A.Normal) (hA_comm : IsMulCommutative A) :
    IsCyclic A ∧ (Nat.card A).totient ≤ d := by
  classical
  let S_mat : Set (Matrix (Fin d) (Fin d) ℚ) := {M | ∃ a : A, a.val.val.val = M}
  let R : Subalgebra ℚ (Matrix (Fin d) (Fin d) ℚ) := Algebra.adjoin ℚ S_mat
  have hS_comm : ∀ M₁ ∈ S_mat, ∀ M₂ ∈ S_mat, M₁ * M₂ = M₂ * M₁ := by
    rintro _ ⟨a₁, rfl⟩ _ ⟨a₂, rfl⟩
    have hc : a₁ * a₂ = a₂ * a₁ := hA_comm.is_comm.comm a₁ a₂
    have := congrArg (fun x : A => x.val.val.val) hc
    simpa using this
  have hR_comm_S : ∀ r ∈ R, ∀ M ∈ S_mat, r * M = M * r := by
    intro r hr M hM
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hr
    · intro x hx; exact hS_comm x hx M hM
    · intro c; simp [Algebra.algebraMap_eq_smul_one]
    · intro x y _ _ hx hy; rw [add_mul, mul_add, hx, hy]
    · intro x y _ _ hx hy; rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  have hR_comm : ∀ x y : R, x * y = y * x := by
    intro x y
    apply Subtype.ext
    change x.val * y.val = y.val * x.val
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ y.prop
    · intro M hM; exact hR_comm_S x.val x.prop M hM
    · intro c; simp [Algebra.algebraMap_eq_smul_one]
    · intro u v _ _ hu hv; rw [mul_add, add_mul, hu, hv]
    · intro u v _ _ hu hv; rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]
  let : CommRing R := { (inferInstance : Ring R) with mul_comm := hR_comm }
  have hR_fin : Module.Finite ℚ R := inferInstance
  let IsRInv : Submodule ℚ (Fin d → ℚ) → Prop := fun U =>
    ∀ r : R, ∀ v ∈ U, r.val.mulVec v ∈ U
  have hex_S : ∃ m : ℕ, ∃ U : Submodule ℚ (Fin d → ℚ),
      U ≠ ⊥ ∧ IsRInv U ∧ Module.finrank ℚ U = m := by
    refine ⟨d, ⊤, ?_, fun _ _ _ => trivial, ?_⟩
    · intro hbot
      have : Module.finrank ℚ (⊤ : Submodule ℚ (Fin d → ℚ)) = 0 := by rw [hbot, finrank_bot]
      rw [finrank_top, Module.finrank_fin_fun] at this
      omega
    · rw [finrank_top, Module.finrank_fin_fun]
  let m₀ := Nat.find hex_S
  have hm₀_spec := Nat.find_spec hex_S
  obtain ⟨S, hS_bot, hS_inv, hS_rank⟩ := hm₀_spec
  have hS_min : ∀ U : Submodule ℚ (Fin d → ℚ), U ≠ ⊥ → IsRInv U → U ≤ S → U = S := by
    intro U hU_bot hU_inv hU_le
    have hge : m₀ ≤ Module.finrank ℚ U := Nat.find_min' hex_S ⟨U, hU_bot, hU_inv, rfl⟩
    exact Submodule.eq_of_le_of_finrank_eq hU_le (le_antisymm
      (Submodule.finrank_mono hU_le) (hS_rank.symm ▸ hge))
  -- Annihilator ideal I of S in R
  let I : Ideal R := {
    carrier := {r : R | ∀ v ∈ S, r.val.mulVec v = 0}
    add_mem' := fun {r₁ r₂} h₁ h₂ v hv => by
      change (r₁.val + r₂.val).mulVec v = 0
      rw [Matrix.add_mulVec, h₁ v hv, h₂ v hv, add_zero]
    zero_mem' := fun v _ => by change (0 : Matrix (Fin d) (Fin d) ℚ).mulVec v = 0; simp
    smul_mem' := fun c {r} hr v hv => by
      change (c.val * r.val).mulVec v = 0
      rw [← Matrix.mulVec_mulVec, hr v hv, Matrix.mulVec_zero]
  }
  have hI_max : I.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨?_, ?_⟩
    · intro h1
      obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_bot
      have := h1 v hvS
      change (1 : Matrix (Fin d) (Fin d) ℚ).mulVec v = 0 at this
      rw [Matrix.one_mulVec] at this
      exact hv0 this
    · intro J r hIJ hrI hrJ
      -- r acts injectively on S
      let K : Submodule ℚ (Fin d → ℚ) := {
        carrier := {v | v ∈ S ∧ r.val.mulVec v = 0}
        zero_mem' := ⟨S.zero_mem, Matrix.mulVec_zero _⟩
        add_mem' := fun {u v} ⟨huS, hu0⟩ ⟨hvS, hv0⟩ =>
          ⟨S.add_mem huS hvS, by rw [Matrix.mulVec_add, hu0, hv0, add_zero]⟩
        smul_mem' := fun c {v} ⟨hvS, hv0⟩ =>
          ⟨S.smul_mem c hvS, by rw [Matrix.mulVec_smul, hv0, smul_zero]⟩
      }
      have hK_inv : IsRInv K := by
        intro s v ⟨hvS, hv0⟩
        refine ⟨hS_inv s v hvS, ?_⟩
        have hcomm : r.val * s.val = s.val * r.val := congrArg Subtype.val (hR_comm r s)
        rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hv0, Matrix.mulVec_zero]
      have hK_le : K ≤ S := fun v hv => hv.1
      have hK_bot : K = ⊥ := by
        by_contra hK_ne
        have hKS : K = S := hS_min K hK_ne hK_inv hK_le
        apply hrI
        intro v hvS
        have hvK : v ∈ K := hKS ▸ hvS
        exact hvK.2
      have hr_inj : ∀ v ∈ S, r.val.mulVec v = 0 → v = 0 := by
        intro v hvS hv0
        have hvK : v ∈ K := ⟨hvS, hv0⟩
        rwa [hK_bot, Submodule.mem_bot] at hvK
      -- Minimal-degree nonzero polynomial p ∈ ℚ[X] with aeval r p ∈ I
      have : Algebra.IsIntegral ℚ R := Algebra.IsIntegral.of_finite ℚ R
      have hint : IsIntegral ℚ r := Algebra.IsIntegral.isIntegral r
      have hex_p : ∃ k : ℕ, ∃ p : Polynomial ℚ,
          p ≠ 0 ∧ p.natDegree = k ∧ Polynomial.aeval r p ∈ I := by
        obtain ⟨p, hp_monic, hp_eval⟩ := hint
        exact ⟨p.natDegree, p, hp_monic.ne_zero, rfl, by
          rw [Polynomial.aeval_def, hp_eval]; exact I.zero_mem⟩
      let k₀ := Nat.find hex_p
      obtain ⟨p, hp_ne, hp_deg, hp_mem⟩ := Nat.find_spec hex_p
      have hp0_ne : p.coeff 0 ≠ 0 := by
        intro h0
        obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
        have hq_ne : q ≠ 0 := by
          intro hq0; rw [hq0, mul_zero] at hq; exact hp_ne hq
        have hq_deg : q.natDegree < k₀ := by
          dsimp only [k₀]
          rw [← hp_deg, hq, Polynomial.natDegree_X_mul hq_ne]
          omega
        have hq_mem : Polynomial.aeval r q ∈ I := by
          intro v hvS
          have h1 : (Polynomial.aeval r p).val.mulVec v = 0 := hp_mem v hvS
          rw [hq, map_mul, Polynomial.aeval_X] at h1
          change (r.val * (Polynomial.aeval r q).val).mulVec v = 0 at h1
          rw [← Matrix.mulVec_mulVec] at h1
          exact hr_inj _ (hS_inv (Polynomial.aeval r q) v hvS) h1
        exact Nat.find_min hex_p hq_deg ⟨q, hq_ne, rfl, hq_mem⟩
      let c := p.coeff 0
      have hc0 : (p - Polynomial.C c).coeff 0 = 0 := by simp [c]
      obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hc0
      have hp_eq : Polynomial.C c + Polynomial.X * q = p := by
        linear_combination -hq
      have heval : algebraMap ℚ R c + r * Polynomial.aeval r q ∈ I := by
        have h := congrArg (Polynomial.aeval r) hp_eq
        simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at h
        rwa [h]
      have hmem1 : algebraMap ℚ R c ∈ J := by
        have h1 : algebraMap ℚ R c + r * Polynomial.aeval r q ∈ J := hIJ heval
        have h2 : r * Polynomial.aeval r q ∈ J := J.mul_mem_right _ hrJ
        simpa using J.sub_mem h1 h2
      have hunit : algebraMap ℚ R c⁻¹ * algebraMap ℚ R c = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hp0_ne, map_one]
      rw [← hunit]
      exact J.mul_mem_left _ hmem1
  -- Conjugation of R by elements of B
  have hB_conj_mem : ∀ b : B, ∀ r ∈ R, b.val.val * r * b.val⁻¹.val ∈ R := by
    intro b r hr
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨a, rfl⟩
      have ha' : b * a.val * b⁻¹ ∈ A := hA_norm.conj_mem a.val a.prop b
      refine Algebra.subset_adjoin ⟨⟨b * a.val * b⁻¹, ha'⟩, ?_⟩
      simp
    · intro c
      have h1 : b.val.val * algebraMap ℚ (Matrix (Fin d) (Fin d) ℚ) c * b.val⁻¹.val =
          algebraMap ℚ (Matrix (Fin d) (Fin d) ℚ) c := by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          ← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [h1]
      exact R.algebraMap_mem c
    · intro x y _ _ hx hy
      rw [Matrix.mul_add, Matrix.add_mul]
      exact R.add_mem hx hy
    · intro x y _ _ hx hy
      have h1 : b.val.val * (x * y) * b.val⁻¹.val =
          (b.val.val * x * b.val⁻¹.val) * (b.val.val * y * b.val⁻¹.val) := by
        calc b.val.val * (x * y) * b.val⁻¹.val
            = b.val.val * x * (1 * y) * b.val⁻¹.val := by simp only [one_mul, Matrix.mul_assoc]
          _ = b.val.val * x * ((b.val⁻¹.val * b.val.val) * y) * b.val⁻¹.val := by
                rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          _ = (b.val.val * x * b.val⁻¹.val) * (b.val.val * y * b.val⁻¹.val) := by
                simp only [Matrix.mul_assoc]
      rw [h1]
      exact R.mul_mem hx hy
  let conjRing : B → (R ≃+* R) := fun b =>
    { toFun := fun r => ⟨b.val.val * r.val * b.val⁻¹.val, hB_conj_mem b r.val r.prop⟩
      invFun := fun r => ⟨b.val⁻¹.val * r.val * b.val.val, by
        simpa using hB_conj_mem b⁻¹ r.val r.prop⟩
      map_add' := fun x y => by
        apply Subtype.ext
        change b.val.val * (x.val + y.val) * b.val⁻¹.val =
          b.val.val * x.val * b.val⁻¹.val + b.val.val * y.val * b.val⁻¹.val
        rw [mul_add, add_mul]
      map_mul' := fun x y => by
        apply Subtype.ext
        change b.val.val * (x.val * y.val) * b.val⁻¹.val =
          (b.val.val * x.val * b.val⁻¹.val) * (b.val.val * y.val * b.val⁻¹.val)
        calc b.val.val * (x.val * y.val) * b.val⁻¹.val
            = b.val.val * x.val * (1 * y.val) * b.val⁻¹.val := by simp only [one_mul, Matrix.mul_assoc]
          _ = b.val.val * x.val * ((b.val⁻¹.val * b.val.val) * y.val) * b.val⁻¹.val := by
                rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          _ = (b.val.val * x.val * b.val⁻¹.val) * (b.val.val * y.val * b.val⁻¹.val) := by
                simp only [Matrix.mul_assoc]
      left_inv := fun r => by
        apply Subtype.ext
        change b.val⁻¹.val * (b.val.val * r.val * b.val⁻¹.val) * b.val.val = r.val
        calc b.val⁻¹.val * (b.val.val * r.val * b.val⁻¹.val) * b.val.val
            = (b.val⁻¹.val * b.val.val) * r.val * (b.val⁻¹.val * b.val.val) := by
                simp only [Matrix.mul_assoc]
          _ = r.val := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_one]
      right_inv := fun r => by
        apply Subtype.ext
        change b.val.val * (b.val⁻¹.val * r.val * b.val.val) * b.val⁻¹.val = r.val
        calc b.val.val * (b.val⁻¹.val * r.val * b.val.val) * b.val⁻¹.val
            = (b.val.val * b.val⁻¹.val) * r.val * (b.val.val * b.val⁻¹.val) := by
                simp only [Matrix.mul_assoc]
          _ = r.val := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one] }
  let V : Ideal R → Submodule ℚ (Fin d → ℚ) := fun J =>
    { carrier := {v | ∀ r ∈ J, r.val.mulVec v = 0}
      zero_mem' := fun r _ => Matrix.mulVec_zero _
      add_mem' := fun {u v} hu hv r hr => by rw [Matrix.mulVec_add, hu r hr, hv r hr, add_zero]
      smul_mem' := fun c {v} hv r hr => by rw [Matrix.mulVec_smul, hv r hr, smul_zero] }
  let conjIdeal : B → Ideal R → Ideal R := fun b J =>
    Ideal.comap (conjRing b).symm.toRingHom J
  have hconjIdeal_max : ∀ (b : B) (J : Ideal R), J.IsMaximal → (conjIdeal b J).IsMaximal := by
    intro b J hJ
    rw [Ideal.isMaximal_iff] at hJ ⊢
    refine ⟨fun h1 => hJ.1 (by simpa [conjIdeal] using h1), ?_⟩
    intro K r hJK hrJ hrK
    have h1 : (1 : R) ∈ Ideal.comap (conjRing b).toRingHom K := by
      refine hJ.2 (Ideal.comap (conjRing b).toRingHom K) ((conjRing b).symm r) ?_ hrJ ?_
      · intro s hs
        show conjRing b s ∈ K
        exact hJK (by show (conjRing b).symm (conjRing b s) ∈ J; simpa using hs)
      · show conjRing b ((conjRing b).symm r) ∈ K
        simpa using hrK
    simpa using h1
  have hconjIdeal_mul : ∀ (b₁ b₂ : B) (J : Ideal R),
      conjIdeal (b₁ * b₂) J = conjIdeal b₁ (conjIdeal b₂ J) := by
    intro b₁ b₂ J
    ext r
    change (conjRing (b₁ * b₂)).symm r ∈ J ↔ (conjRing b₂).symm ((conjRing b₁).symm r) ∈ J
    have h : (conjRing (b₁ * b₂)).symm r = (conjRing b₂).symm ((conjRing b₁).symm r) := by
      apply Subtype.ext
      change (b₁ * b₂).val⁻¹.val * r.val * (b₁ * b₂).val.val =
        b₂.val⁻¹.val * (b₁.val⁻¹.val * r.val * b₁.val.val) * b₂.val.val
      simp only [Subgroup.coe_mul, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
    rw [h]
  have hconjIdeal_one : ∀ J : Ideal R, conjIdeal 1 J = J := by
    intro J
    ext r
    change (conjRing 1).symm r ∈ J ↔ r ∈ J
    have h : (conjRing 1).symm r = r := by
      apply Subtype.ext
      change (1 : Matrix (Fin d) (Fin d) ℚ) * r.val * 1 = r.val
      simp
    rw [h]
  have hV_map : ∀ (b : B) (J : Ideal R),
      (V J).map (Matrix.toLin' b.val.val) = V (conjIdeal b J) := by
    intro b J
    ext v
    simp only [Submodule.mem_map, Matrix.toLin'_apply]
    constructor
    · rintro ⟨w, hw, rfl⟩ r hr
      have hs : (conjRing b).symm r ∈ J := hr
      have hw0 : ((conjRing b).symm r).val.mulVec w = 0 := hw _ hs
      change (b.val⁻¹.val * r.val * b.val.val).mulVec w = 0 at hw0
      calc r.val.mulVec (b.val.val.mulVec w)
          = (1 * r.val * b.val.val).mulVec w := by rw [one_mul, Matrix.mulVec_mulVec]
        _ = ((b.val.val * b.val⁻¹.val) * r.val * b.val.val).mulVec w := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        _ = b.val.val.mulVec ((b.val⁻¹.val * r.val * b.val.val).mulVec w) := by
              simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hw0, Matrix.mulVec_zero]
    · intro hv
      refine ⟨b.val⁻¹.val.mulVec v, ?_, ?_⟩
      · intro s hs
        have hr : conjRing b s ∈ conjIdeal b J := by
          show (conjRing b).symm (conjRing b s) ∈ J
          simpa using hs
        have hv0 : (conjRing b s).val.mulVec v = 0 := hv _ hr
        change (b.val.val * s.val * b.val⁻¹.val).mulVec v = 0 at hv0
        calc s.val.mulVec (b.val⁻¹.val.mulVec v)
            = (1 * s.val * b.val⁻¹.val).mulVec v := by rw [one_mul, Matrix.mulVec_mulVec]
          _ = ((b.val⁻¹.val * b.val.val) * s.val * b.val⁻¹.val).mulVec v := by
                rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          _ = b.val⁻¹.val.mulVec ((b.val.val * s.val * b.val⁻¹.val).mulVec v) := by
                simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
          _ = 0 := by rw [hv0, Matrix.mulVec_zero]
      · rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.one_mulVec]
  -- Orbit of I under B
  let : Fintype B := Fintype.ofFinite B
  let Orb : Finset (Ideal R) := Finset.univ.image (fun b : B => conjIdeal b I)
  have hI_mem_Orb : I ∈ Orb :=
    Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, hconjIdeal_one I⟩
  have hOrb_max : ∀ J ∈ Orb, J.IsMaximal := by
    intro J hJ
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hJ
    exact hconjIdeal_max b I hI_max
  have hOrb_ne_bot : ∀ J ∈ Orb, V J ≠ ⊥ := by
    intro J hJ
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_bot
    have hvVI : v ∈ V I := fun r hr => hr v hvS
    have hbv : b.val.val.mulVec v ∈ V (conjIdeal b I) := by
      rw [← hV_map]
      exact ⟨v, hvVI, rfl⟩
    intro hbot
    rw [hbot, Submodule.mem_bot] at hbv
    apply hv0
    calc v = (b.val⁻¹.val * b.val.val).mulVec v := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
      _ = b.val⁻¹.val.mulVec (b.val.val.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hbv, Matrix.mulVec_zero]
  -- Pairwise distinct maximal ideals give independent annihilator subspaces
  have hcoprime_prod : ∀ (J₀ : Ideal R) (T : Finset (Ideal R)),
      J₀.IsMaximal → (∀ J ∈ T, J.IsMaximal) → J₀ ∉ T →
      J₀ ⊔ (∏ J ∈ T, J) = ⊤ := by
    intro J₀ T hJ₀ hT hnot
    induction T using Finset.induction_on with
    | empty => simp
    | @insert K s hKs ih =>
      have hJ₀_ne_K : J₀ ≠ K := fun h => hnot (h ▸ Finset.mem_insert_self K s)
      have hK_max : K.IsMaximal := hT K (Finset.mem_insert_self K s)
      have hs_max : ∀ J ∈ s, J.IsMaximal := fun J hJ => hT J (Finset.mem_insert_of_mem hJ)
      have hnot_s : J₀ ∉ s := fun h => hnot (Finset.mem_insert_of_mem h)
      have h1 : J₀ ⊔ K = ⊤ := hJ₀.coprime_of_ne hK_max hJ₀_ne_K
      have h2 : J₀ ⊔ ∏ J ∈ s, J = ⊤ := ih hs_max hnot_s
      rw [Finset.prod_insert hKs]
      rw [eq_top_iff]
      intro x _
      have h1' : (1 : R) ∈ J₀ ⊔ K := h1 ▸ trivial
      have h2' : (1 : R) ∈ J₀ ⊔ ∏ J ∈ s, J := h2 ▸ trivial
      obtain ⟨a₁, ha₁, b₁, hb₁, hsum₁⟩ := Submodule.mem_sup.mp h1'
      obtain ⟨a₂, ha₂, b₂, hb₂, hsum₂⟩ := Submodule.mem_sup.mp h2'
      have hmul : (a₁ + b₁) * (a₂ + b₂) = 1 := by rw [hsum₁, hsum₂, one_mul]
      have h1_mem : (1 : R) ∈ J₀ ⊔ K * ∏ J ∈ s, J := by
        rw [← hmul]
        have heq : (a₁ + b₁) * (a₂ + b₂) = (a₁ * (a₂ + b₂) + b₁ * a₂) + b₁ * b₂ := by ring
        rw [heq]
        refine Submodule.add_mem_sup
          (J₀.add_mem (J₀.mul_mem_right _ ha₁) (J₀.mul_mem_left _ ha₂))
          (Ideal.mul_mem_mul hb₁ hb₂)
      simpa using (J₀ ⊔ K * ∏ J ∈ s, J).mul_mem_left x h1_mem
  have hOrb_indep : iSupIndep (fun J : Orb => V J.val) := by
    intro J₀
    rw [Submodule.disjoint_def]
    intro v hv₀ hv_rest
    let T : Finset (Ideal R) := Orb.erase J₀.val
    have hcop : J₀.val ⊔ ∏ J ∈ T, J = ⊤ := hcoprime_prod J₀.val T
      (hOrb_max J₀.val J₀.prop)
      (fun J hJ => hOrb_max J (Finset.mem_of_mem_erase hJ))
      (Finset.notMem_erase J₀.val Orb)
    have h1 : (1 : R) ∈ J₀.val ⊔ ∏ J ∈ T, J := hcop ▸ trivial
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp h1
    have hprod_le : ∀ J ∈ T, (∏ K ∈ T, K) ≤ J := fun J hJ => Ideal.prod_le_inf.trans
      (Finset.inf_le hJ)
    have hy_kills : ∀ J : Orb, J ≠ J₀ → ∀ w ∈ V J.val, y.val.mulVec w = 0 := by
      intro J hne w hw
      have hJT : J.val ∈ T := Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h), J.prop⟩
      exact hw y (hprod_le J.val hJT hy)
    have hyv : y.val.mulVec v = 0 := by
      have hle : (⨆ (J : Orb) (_ : J ≠ J₀), V J.val) ≤
          LinearMap.ker (Matrix.toLin' y.val) := by
        refine iSup₂_le fun J hne w hw => ?_
        exact hy_kills J hne w hw
      exact hle hv_rest
    have hxv : x.val.mulVec v = 0 := hv₀ x hx
    calc v = (1 : Matrix (Fin d) (Fin d) ℚ).mulVec v := (Matrix.one_mulVec v).symm
      _ = (x.val + y.val).mulVec v := by
            have : x.val + y.val = 1 := congrArg Subtype.val hxy
            rw [this]
      _ = x.val.mulVec v + y.val.mulVec v := Matrix.add_mulVec _ _ _
      _ = 0 := by rw [hxv, hyv, add_zero]
  have hOrb_sup_inv : IsInv B (⨆ J : Orb, V J.val) := by
    intro g hg v hv
    have hmem : g.val.mulVec v ∈ (⨆ J : Orb, V J.val).map (Matrix.toLin' g.val) :=
      ⟨v, hv, rfl⟩
    rw [Submodule.map_iSup] at hmem
    have hle : (⨆ J : Orb, (V J.val).map (Matrix.toLin' g.val)) ≤ ⨆ J : Orb, V J.val := by
      refine iSup_le fun J => ?_
      have h1 : (V J.val).map (Matrix.toLin' g.val) = V (conjIdeal ⟨g, hg⟩ J.val) :=
        hV_map ⟨g, hg⟩ J.val
      rw [h1]
      have hJ_mem : conjIdeal ⟨g, hg⟩ J.val ∈ Orb := by
        obtain ⟨b, _, hb⟩ := Finset.mem_image.mp J.prop
        refine Finset.mem_image.mpr ⟨⟨g, hg⟩ * b, Finset.mem_univ _, ?_⟩
        rw [hconjIdeal_mul, hb]
      exact le_iSup (fun K : Orb => V K.val) ⟨conjIdeal ⟨g, hg⟩ J.val, hJ_mem⟩
    exact hle hmem
  have hOrb_sup_ne_bot : (⨆ J : Orb, V J.val) ≠ ⊥ := by
    intro hbot
    have hle : V I ≤ ⨆ J : Orb, V J.val := le_iSup (fun J : Orb => V J.val) ⟨I, hI_mem_Orb⟩
    rw [hbot, le_bot_iff] at hle
    exact hOrb_ne_bot I hI_mem_Orb hle
  have hOrb_sup_top : (⨆ J : Orb, V J.val) = ⊤ :=
    (hB_irred _ hOrb_sup_inv).resolve_left hOrb_sup_ne_bot
  -- Index Orb by Fin Orb.card to get a BlockSystem B Orb.card
  let eOrb : Fin Orb.card ≃ Orb := (Fintype.equivFinOfCardEq (Fintype.card_coe Orb)).symm
  let bsB : BlockSystem B Orb.card := {
    W := fun i => V (eOrb i).val
    ne_bot := fun i => hOrb_ne_bot (eOrb i).val (eOrb i).prop
    indep := hOrb_indep.comp eOrb.injective
    sup_eq := by rw [← hOrb_sup_top]; exact eOrb.iSup_comp (g := fun J : Orb => V J.val)
    perm := fun g hg i => by
      have h1 : (V (eOrb i).val).map (Matrix.toLin' g.val) = V (conjIdeal ⟨g, hg⟩ (eOrb i).val) :=
        hV_map ⟨g, hg⟩ (eOrb i).val
      have hmem : conjIdeal ⟨g, hg⟩ (eOrb i).val ∈ Orb := by
        obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (eOrb i).prop
        exact Finset.mem_image.mpr ⟨⟨g, hg⟩ * b, Finset.mem_univ _, by rw [hconjIdeal_mul, hb]⟩
      refine ⟨eOrb.symm ⟨conjIdeal ⟨g, hg⟩ (eOrb i).val, hmem⟩, ?_⟩
      simpa using h1
  }
  have hOrb_card_le : Orb.card ≤ 1 := hB_prim Orb.card ⟨bsB⟩
  have hOrb_eq_singleton : Orb = {I} := by
    have h1 : 1 ≤ Orb.card := Finset.card_pos.mpr ⟨I, hI_mem_Orb⟩
    have hcard : Orb.card = 1 := le_antisymm hOrb_card_le h1
    obtain ⟨J, hJ⟩ := Finset.card_eq_one.mp hcard
    have hIJ : I = J := by rw [hJ, Finset.mem_singleton] at hI_mem_Orb; exact hI_mem_Orb
    rwa [← hIJ] at hJ
  have hVI_top : V I = ⊤ := by
    have h1 : (⨆ J : Orb, V J.val) = V I := by
      apply le_antisymm
      · refine iSup_le fun J => ?_
        have hmem : ∀ X ∈ Orb, X = I := fun X hX =>
          Finset.mem_singleton.mp (hOrb_eq_singleton ▸ hX)
        rw [hmem J.val J.prop]
      · exact le_iSup (fun J : Orb => V J.val) ⟨I, hI_mem_Orb⟩
    rw [← h1, hOrb_sup_top]
  have hI_bot : I = ⊥ := by
    ext r
    simp only [Ideal.mem_bot]
    constructor
    · intro hr
      apply Subtype.ext
      change r.val = 0
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      have hv : v ∈ V I := by rw [hVI_top]; trivial
      simpa [Matrix.toLin'_apply] using hv r hr
    · rintro rfl; exact I.zero_mem
  -- Hence R is a field!
  have hR_nontriv : Nontrivial R := by
    refine ⟨⟨0, 1, ?_⟩⟩
    intro h01
    have h1 := congrArg (fun r : R => r.val ⟨0, by omega⟩ ⟨0, by omega⟩) h01
    norm_num at h1
  let : Field R := Field.ofIsUnitOrEqZero (fun r => by
    by_cases hr : r = 0
    · exact Or.inr hr
    · left
      have hrI : r ∉ I := by rwa [hI_bot, Ideal.mem_bot]
      have h1 : (1 : R) ∈ Ideal.span {r} := by
        have htop := (Ideal.isMaximal_iff.mp hI_max).2 (Ideal.span {r}) r
          (by rw [hI_bot]; exact bot_le) hrI (Ideal.subset_span rfl)
        exact htop
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h1
      exact isUnit_iff_exists_inv.mpr ⟨q, hq.symm⟩)
  -- Embed A into Rˣ (actually A →* R is injective)
  let emb : A →* R := {
    toFun := fun a => ⟨a.val.val.val, Algebra.subset_adjoin ⟨a, rfl⟩⟩
    map_one' := by apply Subtype.ext; rfl
    map_mul' := fun a₁ a₂ => by apply Subtype.ext; rfl
  }
  have hemb_inj : Function.Injective emb := by
    intro a₁ a₂ h
    have hm : a₁.val.val.val = a₂.val.val.val := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext (Units.ext hm))
  have hA_cyc : IsCyclic A := isCyclic_of_subgroup_isDomain emb hemb_inj
  refine ⟨hA_cyc, ?_⟩
  -- Cyclotomic degree bound: (Nat.card A).totient ≤ Module.finrank ℚ R ≤ d
  obtain ⟨g, hg⟩ := hA_cyc.exists_generator
  let m := Nat.card A
  have hm_pos : 0 < m := Nat.card_pos
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hord_g : orderOf g = m := orderOf_eq_card_of_forall_mem_zpowers hg
  have hord_emb : orderOf (emb g) = m := by
    rw [orderOf_injective emb hemb_inj g, hord_g]
  have hprim : IsPrimitiveRoot (emb g) m :=
    IsPrimitiveRoot.iff_orderOf.mpr hord_emb
  have hminpoly : Polynomial.cyclotomic m ℚ = minpoly ℚ (emb g) :=
    hprim.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hm_pos)
  have hphi_le_R : m.totient ≤ Module.finrank ℚ R := by
    calc m.totient
        = (Polynomial.cyclotomic m ℚ).natDegree := (Polynomial.natDegree_cyclotomic m ℚ).symm
      _ = (minpoly ℚ (emb g)).natDegree := by rw [hminpoly]
      _ ≤ Module.finrank ℚ R := minpoly.natDegree_le (emb g)
  -- Module.finrank ℚ R ≤ d via evaluation at a nonzero vector v₀
  let v₀ : Fin d → ℚ := fun i => if i = ⟨0, by omega⟩ then 1 else 0
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, by omega⟩
    simp [v₀] at this
  let ev : R →ₗ[ℚ] (Fin d → ℚ) := {
    toFun := fun r => r.val.mulVec v₀
    map_add' := fun r₁ r₂ => Matrix.add_mulVec _ _ _
    map_smul' := fun c r => Matrix.smul_mulVec c r.val v₀
  }
  have hev_inj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    change r.val.mulVec v₀ = 0 at hr
    by_contra hr0
    have hinv : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0
    have hv0' : v₀ = 0 := by
      calc v₀ = (1 : Matrix (Fin d) (Fin d) ℚ).mulVec v₀ := (Matrix.one_mulVec v₀).symm
        _ = (r⁻¹.val * r.val).mulVec v₀ := by
              have : r⁻¹.val * r.val = 1 := congrArg Subtype.val hinv
              rw [this]
        _ = r⁻¹.val.mulVec (r.val.mulVec v₀) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hr, Matrix.mulVec_zero]
    exact hv₀_ne hv0'
  have hR_le_d : Module.finrank ℚ R ≤ d := by
    calc Module.finrank ℚ R
        ≤ Module.finrank ℚ (Fin d → ℚ) := LinearMap.finrank_le_finrank_of_injective hev_inj
      _ = d := Module.finrank_fin_fun ℚ
  exact hphi_le_R.trans hR_le_d

-- ============================================================================
-- Section 5: Main assembly
-- ============================================================================

private lemma not_max_of_det_one_dim1 {d : ℕ} (hd1 : d = 1)
    (B : Subgroup (GL (Fin d) ℚ))
    (hB_det : ∀ x : B, GeneralLinearGroup.det x.val = 1)
    (hB_max : ∀ K : Subgroup (GL (Fin d) ℚ), Finite K → ¬ B < K) : False := by
  subst hd1
  have hB_triv : ∀ x : B, x.val = 1 := by
    intro x
    have hd1' : x.val.val.det = 1 := (gl_det_eq_one_iff x.val).mp (hB_det x)
    apply Units.ext
    ext i j
    fin_cases i; fin_cases j
    simpa [Matrix.det_fin_one] using hd1'
  let Kpm : Subgroup (GL (Fin 1) ℚ) := {
    carrier := {1, -1}
    one_mem' := Or.inl rfl
    mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp
    inv_mem' := by rintro a (rfl | rfl) <;> simp
  }
  have hKpm_fin : Finite Kpm := by
    change Finite ({(1 : GL (Fin 1) ℚ), -1} : Set (GL (Fin 1) ℚ))
    exact Set.toFinite _
  have hB_lt : B < Kpm := by
    refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      have hx1 : x = 1 := hB_triv ⟨x, hx⟩
      rw [hx1]
      exact Or.inl rfl
    · intro heq
      have hm1 : (-1 : GL (Fin 1) ℚ) ∈ B := heq ▸ Or.inr rfl
      have h1 := hB_triv ⟨-1, hm1⟩
      have h00 := congrArg (fun u : GL (Fin 1) ℚ => u.val 0 0) h1
      norm_num at h00
  exact hB_max Kpm hKpm_fin hB_lt

private lemma exists_max_blockSystem {n : ℕ} (hn : 0 < n) (H : Subgroup (GL (Fin n) ℚ)) :
    ∃ k : ℕ, 0 < k ∧ Nonempty (BlockSystem H k) ∧
      ∀ m : ℕ, Nonempty (BlockSystem H m) → m ≤ k := by
  classical
  let P : ℕ → Prop := fun m => Nonempty (BlockSystem H m)
  refine ⟨Nat.findGreatest P n, ?_, ?_, ?_⟩
  · have h1 : 1 ≤ Nat.findGreatest P n := Nat.le_findGreatest hn (blockSystem_one hn H)
    omega
  · exact Nat.findGreatest_spec (P := P) hn (blockSystem_one hn H)
  · intro m ⟨bsm⟩
    exact Nat.le_findGreatest (blockSystem_card_le bsm) ⟨bsm⟩

private lemma main_proof :
    ∀ n : ℕ, Even n → 12 ≤ n →
    ∀ H : Subgroup (GL (Fin n) ℚ), Finite H →
    (∀ x : H, GeneralLinearGroup.det x.val = 1) →
    (∀ K : Subgroup (GL (Fin n) ℚ), Finite K → ¬ H < K) →
    (¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧
      ∃ (A : Subgroup (GL (Fin a) ℚ)) (B : Subgroup (GL (Fin b) ℚ)),
        Finite A ∧ Finite B ∧ ∃ f : H →* A × B, Function.Injective f ∧
          ∀ x : H, GeneralLinearGroup.det (f x).1.val * GeneralLinearGroup.det (f x).2.val = 1) →
    ∃ d k : ℕ, 2 ≤ d ∧ Even d ∧ 0 < k ∧ n = d * k ∧
      ∃ (B : Subgroup (GL (Fin d) ℚ)) (p : H →* Equiv.Perm (Fin k))
        (f : p.ker →* (Fin k → B)), Function.Injective f ∧ Finite B ∧
        (∀ x : B, GeneralLinearGroup.det x.val = 1) ∧
        (∀ K : Subgroup (GL (Fin d) ℚ), Finite K → ¬ B < K) ∧
        (∀ A : Subgroup B, A.Normal → IsMulCommutative A →
          IsCyclic A ∧ (Nat.card A).totient ≤ d) := by
  classical
  intro n hn_even hn12 H hH_fin hdet hmax hns
  have : Finite H := hH_fin
  have hH_irred := irred_of_non_split H hdet hns
  obtain ⟨k, hk_pos, ⟨bs⟩, hk_max⟩ := exists_max_blockSystem (by omega) H
  let p : H →* Equiv.Perm (Fin k) := blockPerm bs
  let i₀ : Fin k := ⟨0, hk_pos⟩
  -- Transitivity of p on Fin k via irreducibility of H
  have hp_trans : ∀ i : Fin k, ∃ g : H, p g i₀ = i := by
    let O : Set (Fin k) := Set.range (fun g : H => p g i₀)
    let U : Submodule ℚ (Fin n → ℚ) := ⨆ i ∈ O, bs.W i
    have hU_ne_bot : U ≠ ⊥ := by
      intro hbot
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (bs.ne_bot i₀)
      have hi₀O : i₀ ∈ O := ⟨1, by simp⟩
      have hvU : v ∈ U := Submodule.mem_iSup_of_mem i₀ (Submodule.mem_iSup_of_mem hi₀O hv)
      rw [hbot, Submodule.mem_bot] at hvU
      exact hv0 hvU
    have hU_inv : IsInv H U := by
      intro x hx
      change U ≤ Submodule.comap (Matrix.toLin' x.val) U
      refine iSup₂_le fun i hi => ?_
      obtain ⟨h, rfl⟩ := hi
      intro v hv
      change x.val.mulVec v ∈ U
      have hv' : x.val.mulVec v ∈ (bs.W (p h i₀)).map (Matrix.toLin' x.val) := ⟨v, hv, rfl⟩
      rw [blockPerm_spec bs ⟨x, hx⟩ (p h i₀)] at hv'
      have hjO : p ⟨x, hx⟩ (p h i₀) ∈ O :=
        ⟨⟨x, hx⟩ * h, by dsimp only; rw [map_mul, Equiv.Perm.mul_apply]⟩
      exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hjO hv')
    have hU_top : U = ⊤ := (hH_irred U hU_inv).resolve_left hU_ne_bot
    intro i
    by_contra hiO
    have hdisj : Disjoint (bs.W i) U := bs.indep.disjoint_biSup hiO
    rw [hU_top, disjoint_top] at hdisj
    exact bs.ne_bot i hdisj
  -- Choose coset representatives g : Fin k → H with p (g i) i₀ = i and g i₀ = 1
  let g : Fin k → H := fun i => if h : i = i₀ then 1 else (hp_trans i).choose
  have hg_spec : ∀ i : Fin k, p (g i) i₀ = i := by
    intro i
    dsimp only [g]
    split_ifs with h
    · subst h; simp
    · exact (hp_trans i).choose_spec
  have hg_i₀ : g i₀ = 1 := by simp [g]
  -- Dimension d of each block and n = d * k
  obtain ⟨d, hd_eq⟩ : ∃ d : ℕ, Module.finrank ℚ (bs.W i₀) = d := ⟨_, rfl⟩
  have hW_rank : ∀ i : Fin k, Module.finrank ℚ (bs.W i) = d := by
    intro i
    have hmap : (bs.W i₀).map (Matrix.toLin' (g i).val.val) = bs.W i := by
      have := blockPerm_spec bs (g i) i₀
      rwa [hg_spec i] at this
    have hinj : Function.Injective (Matrix.toLin' (g i).val.val) := by
      intro u v huv
      have h1 : (g i).val.val.mulVec u = (g i).val.val.mulVec v := huv
      calc u = ((g i).val⁻¹.val * (g i).val.val).mulVec u := by
                rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
        _ = (g i).val⁻¹.val.mulVec ((g i).val.val.mulVec u) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = (g i).val⁻¹.val.mulVec ((g i).val.val.mulVec v) := by rw [h1]
        _ = v := by rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
              Units.val_one, Matrix.one_mulVec]
    rw [← hmap, ← (Submodule.equivMapOfInjective (Matrix.toLin' (g i).val.val) hinj (bs.W i₀)).finrank_eq, hd_eq]
  have hdim : n = d * k := by
    have hsum := finrank_iSup_finset bs.W bs.indep Finset.univ
    have htop : (⨆ i ∈ (Finset.univ : Finset (Fin k)), bs.W i) = ⊤ := by simpa using bs.sup_eq
    rw [htop, finrank_top, Module.finrank_fin_fun] at hsum
    simp only [hW_rank, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    linarith
  -- Basis of W i₀ and global linear equiv Φ : (Fin k → Fin d → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)
  let e₀ : (Fin d → ℚ) ≃ₗ[ℚ] bs.W i₀ :=
    (Module.finBasisOfFinrankEq ℚ (bs.W i₀) hd_eq).equivFun.symm
  let Φ_lin : (Fin k → Fin d → ℚ) →ₗ[ℚ] (Fin n → ℚ) := {
    toFun := fun v => ∑ i : Fin k, (g i).val.val.mulVec (e₀ (v i)).val
    map_add' := fun u v => by
      simp only [Pi.add_apply, map_add, Submodule.coe_add, Matrix.mulVec_add,
        Finset.sum_add_distrib]
    map_smul' := fun c u => by
      simp only [Pi.smul_apply, map_smul, SetLike.val_smul, Matrix.mulVec_smul,
        RingHom.id_apply, Finset.smul_sum]
  }
  have hΦ_mem : ∀ (i : Fin k) (u : Fin d → ℚ), (g i).val.val.mulVec (e₀ u).val ∈ bs.W i := by
    intro i u
    have hmap : (bs.W i₀).map (Matrix.toLin' (g i).val.val) = bs.W i := by
      have := blockPerm_spec bs (g i) i₀
      rwa [hg_spec i] at this
    rw [← hmap]
    exact ⟨(e₀ u).val, (e₀ u).prop, rfl⟩
  have hΦ_inj : Function.Injective Φ_lin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hall := iSupIndep_eq_zero_of_sum_eq_zero bs.W bs.indep
      (fun i => (g i).val.val.mulVec (e₀ (v i)).val) (fun i => hΦ_mem i (v i)) hv
    ext i r
    have hi : (g i).val.val.mulVec (e₀ (v i)).val = 0 := hall i
    have he0 : (e₀ (v i)).val = 0 := by
      calc (e₀ (v i)).val
          = ((g i).val⁻¹.val * (g i).val.val).mulVec (e₀ (v i)).val := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
        _ = (g i).val⁻¹.val.mulVec ((g i).val.val.mulVec (e₀ (v i)).val) :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hi, Matrix.mulVec_zero]
    have hvi : v i = 0 := e₀.injective (by apply Subtype.ext; simpa using he0)
    simp [hvi]
  have hΦ_bij : Function.Bijective Φ_lin := by
    refine ⟨hΦ_inj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_ |>.mp hΦ_inj⟩
    rw [Module.finrank_pi_fintype, Module.finrank_fin_fun]
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    rw [hdim, mul_comm]
  let Φ : (Fin k → Fin d → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) := LinearEquiv.ofBijective Φ_lin hΦ_bij
  -- Stabilizer H₀ of W i₀ and block group B ≤ GL (Fin d) ℚ
  let H₀ : Subgroup H := {
    carrier := {h : H | p h i₀ = i₀}
    one_mem' := by simp
    mul_mem' := fun {a b} ha hb => by show p (a * b) i₀ = i₀; rw [map_mul, Equiv.Perm.mul_apply, hb, ha]
    inv_mem' := fun {a} ha => by
      show p a⁻¹ i₀ = i₀
      have : p a (p a⁻¹ i₀) = p a i₀ := by rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply, ha]
      exact (p a).injective this
  }
  let H₀_sub : Subgroup (GL (Fin n) ℚ) := H₀.map H.subtype
  have hH₀_inv : IsInv H₀_sub (bs.W i₀) := by
    intro x hx v hv
    obtain ⟨h, hh, rfl⟩ := hx
    have hmap : (bs.W i₀).map (Matrix.toLin' h.val.val) = bs.W i₀ := by
      have := blockPerm_spec bs h i₀
      rwa [hh] at this
    rw [← hmap]
    exact ⟨v, hv, rfl⟩
  let ρ : H₀ →* GL (Fin d) ℚ :=
    (restrictHom H₀_sub (bs.W i₀) hH₀_inv e₀).comp
      { toFun := fun h => ⟨h.val.val, ⟨h.val, h.prop, rfl⟩⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
  have hρ_spec : ∀ (h : H₀) (u : Fin d → ℚ),
      (e₀ ((ρ h).val.mulVec u)).val = h.val.val.val.mulVec (e₀ u).val := fun h u =>
    restrictHom_spec H₀_sub (bs.W i₀) hH₀_inv e₀ ⟨h.val.val, ⟨h.val, h.prop, rfl⟩⟩ u
  let B : Subgroup (GL (Fin d) ℚ) := ρ.range
  have hB_fin : Finite B := Set.finite_range ρ
  -- Wreath embedding into GL (Fin n) ℚ via Φ
  let toGL : ((Fin k → Fin d → ℚ) ≃ₗ[ℚ] (Fin k → Fin d → ℚ)) → GL (Fin n) ℚ :=
    fun L => linEquivToGL (Φ.symm.trans (L.trans Φ))
  have htoGL_mulVec : ∀ L v, (toGL L).val.mulVec (Φ v) = Φ (L v) := by
    intro L v
    dsimp only [toGL]
    rw [linEquivToGL_mulVec]
    simp
  have htoGL_det : ∀ L, (toGL L).val.det = LinearMap.det L.toLinearMap := by
    intro L
    dsimp only [toGL]
    rw [linEquivToGL_det]
    have hconj : (Φ.symm.trans (L.trans Φ)).toLinearMap =
        Φ.toLinearMap ∘ₗ L.toLinearMap ∘ₗ Φ.symm.toLinearMap := by
      apply LinearMap.ext; intro v; simp
    rw [hconj, LinearMap.det_conj]
  have htoGL_refl : toGL (LinearEquiv.refl ℚ (Fin k → Fin d → ℚ)) = 1 := by
    dsimp only [toGL]
    have h1 : Φ.symm.trans ((LinearEquiv.refl ℚ (Fin k → Fin d → ℚ)).trans Φ) =
        LinearEquiv.refl ℚ (Fin n → ℚ) := by ext v i; simp
    rw [h1, linEquivToGL_refl]
  have htoGL_trans : ∀ L₁ L₂, toGL (L₂.trans L₁) = toGL L₁ * toGL L₂ := by
    intro L₁ L₂
    dsimp only [toGL]
    rw [← linEquivToGL_trans]
    congr 1
    ext v i
    simp
  let wreathSub : Subgroup (GL (Fin d) ℚ) → Subgroup (GL (Fin n) ℚ) := fun K =>
    { carrier := {M | ∃ (σ : Equiv.Perm (Fin k)) (b : Fin k → K),
        M = toGL (wreathLin σ (fun i => (b i).val))}
      one_mem' := ⟨1, fun _ => 1, by simp only [OneMemClass.coe_one, wreathLin_refl, htoGL_refl]⟩
      mul_mem' := by
        rintro _ _ ⟨σ₁, b₁, rfl⟩ ⟨σ₂, b₂, rfl⟩
        refine ⟨σ₁ * σ₂, fun j => b₁ (σ₂ j) * b₂ j, ?_⟩
        rw [← htoGL_trans, wreathLin_trans]
        rfl
      inv_mem' := by
        rintro _ ⟨σ, b, rfl⟩
        refine ⟨σ⁻¹, fun j => (b (σ⁻¹ j))⁻¹, ?_⟩
        symm
        apply eq_inv_of_mul_eq_one_left
        rw [← htoGL_trans, wreathLin_trans]
        have h1 : σ⁻¹ * σ = 1 := inv_mul_cancel σ
        have h2 : (fun j => ((b (σ⁻¹ (σ j)))⁻¹ : K).val * (b j).val) =
            fun _ => (1 : GL (Fin d) ℚ) := by
          funext j
          have hσj : σ⁻¹ (σ j) = j := Equiv.symm_apply_apply σ j
          simp [hσj]
        rw [h1, h2, wreathLin_refl, htoGL_refl] }
  have hwreath_fin : ∀ K : Subgroup (GL (Fin d) ℚ), Finite K → Finite (wreathSub K) := by
    intro K hK
    have : Finite K := hK
    let mapW : Equiv.Perm (Fin k) × (Fin k → K) → GL (Fin n) ℚ :=
      fun q => toGL (wreathLin q.1 (fun i => (q.2 i).val))
    have hsub : (wreathSub K : Set (GL (Fin n) ℚ)) ⊆ Set.range mapW := by
      rintro M ⟨σ, b, rfl⟩
      exact ⟨(σ, b), rfl⟩
    exact (Set.finite_range mapW).subset hsub
  -- Show H ≤ wreathSub B
  have hH_le_wreathB : H ≤ wreathSub B := by
    intro x hx
    let h : H := ⟨x, hx⟩
    let σ := p h
    have hconj_mem : ∀ j : Fin k, (g (σ j))⁻¹ * h * g j ∈ H₀ := by
      intro j
      show p ((g (σ j))⁻¹ * h * g j) i₀ = i₀
      rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        hg_spec j]
      have : p (g (σ j))⁻¹ (σ j) = i₀ := by
        apply (p (g (σ j))).injective
        have hinv : p (g (σ j)) ((p (g (σ j)))⁻¹ (σ j)) = σ j :=
          Equiv.apply_symm_apply (p (g (σ j))) (σ j)
        rw [map_inv, hinv, hg_spec (σ j)]
      exact this
    let b : Fin k → B := fun j => ⟨ρ ⟨(g (σ j))⁻¹ * h * g j, hconj_mem j⟩, ⟨_, rfl⟩⟩
    refine ⟨σ, b, ?_⟩
    apply Units.ext
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := Φ.surjective w
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, htoGL_mulVec]
    change x.val.mulVec (∑ j : Fin k, (g j).val.val.mulVec (e₀ (v j)).val) =
      ∑ i : Fin k, (g i).val.val.mulVec (e₀ ((b (σ⁻¹ i)).val.val.mulVec (v (σ⁻¹ i)))).val
    rw [Matrix.mulVec_sum]
    refine (Fintype.sum_equiv σ _ _ fun j => ?_)
    have hterm : x.val.mulVec ((g j).val.val.mulVec (e₀ (v j)).val) =
        (g (σ j)).val.val.mulVec (e₀ ((b j).val.val.mulVec (v j))).val := by
      have hspec := hρ_spec ⟨(g (σ j))⁻¹ * h * g j, hconj_mem j⟩ (v j)
      change (e₀ ((b j).val.val.mulVec (v j))).val =
        (((g (σ j))⁻¹ * h * g j).val.val).mulVec (e₀ (v j)).val at hspec
      rw [hspec]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Matrix.mulVec_mulVec]
      have hcancel : (g (σ j)).val.val * ((g (σ j)).val⁻¹.val * h.val.val * (g j).val.val) =
          h.val.val * (g j).val.val := by
        calc (g (σ j)).val.val * ((g (σ j)).val⁻¹.val * h.val.val * (g j).val.val)
            = ((g (σ j)).val.val * (g (σ j)).val⁻¹.val) * (h.val.val * (g j).val.val) := by
                simp only [Matrix.mul_assoc]
          _ = h.val.val * (g j).val.val := by
                rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      rw [hcancel, ← Matrix.mulVec_mulVec]
    simpa [Equiv.symm_apply_apply] using hterm
  -- By maximality of H, H = wreathSub K for every finite K ≥ B
  have hH_eq_wreath : ∀ K : Subgroup (GL (Fin d) ℚ), Finite K → B ≤ K → H = wreathSub K := by
    intro K hK hBK
    have hle : H ≤ wreathSub K := hH_le_wreathB.trans (by
      rintro M ⟨σ, b, rfl⟩
      exact ⟨σ, fun i => ⟨(b i).val, hBK (b i).prop⟩, rfl⟩)
    by_contra hne
    exact hmax (wreathSub K) (hwreath_fin K hK) (lt_of_le_of_ne hle hne)
  have hH_eq_wreathB : H = wreathSub B := hH_eq_wreath B hB_fin le_rfl
  -- Helper: extract diagonal block from equality of wreathLin
  have hwreath_diag_eq : ∀ {σ : Equiv.Perm (Fin k)} {b : Fin k → GL (Fin d) ℚ}
      {x : GL (Fin d) ℚ},
      toGL (wreathLin 1 (Function.update (fun _ => (1 : GL (Fin d) ℚ)) i₀ x)) =
        toGL (wreathLin σ b) → x = b i₀ := by
    intro σ b x hEq
    -- Evaluate both sides on vector supported at i₀
    have hlin : ∀ v : Fin k → Fin d → ℚ,
        wreathLin 1 (Function.update (fun _ => (1 : GL (Fin d) ℚ)) i₀ x) v =
        wreathLin σ b v := by
      intro v
      apply Φ.injective
      rw [← htoGL_mulVec, ← htoGL_mulVec, hEq]
    -- First show σ i₀ = i₀ (otherwise picking nonzero u at i₀ gives contradiction since d > 0)
    have hd_pos : 0 < d := by
      have : 0 < d * k := by omega
      exact Nat.pos_of_mul_pos_right this
    have hσi₀ : σ i₀ = i₀ := by
      by_contra hne
      let u₀ : Fin d → ℚ := fun r => if r = ⟨0, hd_pos⟩ then 1 else 0
      let v : Fin k → Fin d → ℚ := fun i => if i = i₀ then u₀ else 0
      have hv := congrFun (hlin v) (σ i₀)
      have hlhs : wreathLin 1 (Function.update (fun _ => (1 : GL (Fin d) ℚ)) i₀ x) v (σ i₀) = 0 := by
        simp [wreathLin, v, hne]
      have hrhs : wreathLin σ b v (σ i₀) = (b i₀).val.mulVec u₀ := by
        simp [wreathLin, v]
      rw [hlhs, hrhs] at hv
      have hu₀0 : u₀ = 0 := by
        calc u₀ = ((b i₀)⁻¹.val * (b i₀).val).mulVec u₀ := by
                  rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
          _ = (b i₀)⁻¹.val.mulVec ((b i₀).val.mulVec u₀) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [← hv, Matrix.mulVec_zero]
      have := congrFun hu₀0 ⟨0, hd_pos⟩
      simp [u₀] at this
    apply Units.ext
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro u
    let v : Fin k → Fin d → ℚ := fun i => if i = i₀ then u else 0
    have hv := congrFun (hlin v) i₀
    have hσinv : (Equiv.symm σ) i₀ = i₀ := by
      apply σ.injective
      simpa using hσi₀.symm
    have h1inv : (Equiv.symm (1 : Equiv.Perm (Fin k))) i₀ = i₀ := rfl
    simpa [wreathLin, v, hσinv, h1inv, Matrix.toLin'_apply] using hv
  -- (a) det = 1 on B
  have hB_det : ∀ x : B, GeneralLinearGroup.det x.val = 1 := by
    intro x
    rw [gl_det_eq_one_iff]
    let M := toGL (wreathLin (1 : Equiv.Perm (Fin k))
      (Function.update (fun _ => (1 : GL (Fin d) ℚ)) i₀ x.val))
    have hM_mem : M ∈ H := by
      rw [hH_eq_wreathB]
      refine ⟨1, Function.update (fun _ => (1 : B)) i₀ x, ?_⟩
      dsimp only [M]
      congr 2
      funext i
      by_cases hi : i = i₀ <;> simp [hi]
    have hM_det : M.val.det = 1 := (gl_det_eq_one_iff M).mp (hdet ⟨M, hM_mem⟩)
    rw [← det_wreathLin_update i₀ x.val, ← htoGL_det]
    exact hM_det
  -- (b) B is maximal finite in GL (Fin d) ℚ
  have hB_max : ∀ K : Subgroup (GL (Fin d) ℚ), Finite K → ¬ B < K := by
    intro K hK hlt
    obtain ⟨x, hxK, hxB⟩ := SetLike.exists_of_lt hlt
    have hEq := hH_eq_wreath K hK hlt.le
    rw [hH_eq_wreathB] at hEq
    let M := toGL (wreathLin (1 : Equiv.Perm (Fin k))
      (Function.update (fun _ => (1 : GL (Fin d) ℚ)) i₀ x))
    have hMK : M ∈ wreathSub K := by
      refine ⟨1, Function.update (fun _ => (1 : K)) i₀ ⟨x, hxK⟩, ?_⟩
      dsimp only [M]
      congr 2
      funext i
      by_cases hi : i = i₀ <;> simp [hi]
    have hMB : M ∈ wreathSub B := hEq ▸ hMK
    obtain ⟨σ, b, hMb⟩ := hMB
    have hxb : x = (b i₀).val := hwreath_diag_eq hMb
    exact hxB (hxb ▸ (b i₀).prop)
  -- (c) 2 ≤ d and Even d
  have hd_ge2 : 2 ≤ d := by
    have hd_pos : 0 < d := by
      have : 0 < d * k := by omega
      exact Nat.pos_of_mul_pos_right this
    by_contra hlt
    exact not_max_of_det_one_dim1 (by omega) B hB_det hB_max
  have hd_even : Even d := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have hk_even : Even k := by
      obtain ⟨m, hm⟩ := hn_even
      rw [hdim] at hm
      by_contra hk_odd
      rw [Nat.not_even_iff_odd] at hk_odd
      have : Odd (d * k) := hodd.mul hk_odd
      rw [hm] at this
      exact (Nat.not_odd_iff_even.mpr ⟨m, rfl⟩) this
    have hk_ge2 : 2 ≤ k := by
      obtain ⟨m, hm⟩ := hk_even
      omega
    let i₁ : Fin k := ⟨1, by omega⟩
    have hne : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
    let M := toGL (wreathLin (Equiv.swap i₀ i₁) (fun _ => (1 : GL (Fin d) ℚ)))
    have hM_mem : M ∈ H := by
      rw [hH_eq_wreathB]
      exact ⟨Equiv.swap i₀ i₁, fun _ => 1, rfl⟩
    have hM_det1 : M.val.det = 1 := (gl_det_eq_one_iff M).mp (hdet ⟨M, hM_mem⟩)
    have hM_det2 : M.val.det = (-1 : ℚ) ^ d := by
      rw [htoGL_det, det_wreathLin_swap hne]
    rw [hM_det2, hodd.neg_one_pow] at hM_det1
    norm_num at hM_det1
  -- (d) Injective homomorphism f : p.ker →* (Fin k → B)
  have hker_conj : ∀ (h : p.ker) (j : Fin k), (g j)⁻¹ * h.val * g j ∈ H₀ := by
    intro h j
    show p ((g j)⁻¹ * h.val * g j) i₀ = i₀
    have hph : p h.val = 1 := h.prop
    rw [map_mul, map_mul, map_inv, hph, mul_one, Equiv.Perm.mul_apply, hg_spec j]
    apply (p (g j)).injective
    have hinv : p (g j) ((p (g j))⁻¹ j) = j := Equiv.apply_symm_apply (p (g j)) j
    rw [hinv, hg_spec j]
  let f : p.ker →* (Fin k → B) := {
    toFun := fun h j => ⟨ρ ⟨(g j)⁻¹ * h.val * g j, hker_conj h j⟩, ⟨_, rfl⟩⟩
    map_one' := by
      funext j
      apply Subtype.ext
      have h1 : (⟨(g j)⁻¹ * (1 : H) * g j, hker_conj 1 j⟩ : H₀) = 1 := by
        apply Subtype.ext; simp
      change ρ ⟨(g j)⁻¹ * (1 : H) * g j, hker_conj 1 j⟩ = 1
      rw [h1, map_one]
    map_mul' := fun h₁ h₂ => by
      funext j
      apply Subtype.ext
      have hm : (⟨(g j)⁻¹ * (h₁ * h₂).val * g j, hker_conj (h₁ * h₂) j⟩ : H₀) =
          ⟨(g j)⁻¹ * h₁.val * g j, hker_conj h₁ j⟩ *
          ⟨(g j)⁻¹ * h₂.val * g j, hker_conj h₂ j⟩ := by
        apply Subtype.ext
        change (g j)⁻¹ * (h₁.val * h₂.val) * g j =
          ((g j)⁻¹ * h₁.val * g j) * ((g j)⁻¹ * h₂.val * g j)
        group
      change ρ ⟨(g j)⁻¹ * (h₁ * h₂).val * g j, hker_conj (h₁ * h₂) j⟩ = _
      rw [hm, map_mul]
      rfl
  }
  have hf_inj : Function.Injective f := by
    intro h₁ h₂ hEq
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := Φ.surjective w
    change h₁.val.val.val.mulVec (∑ j : Fin k, (g j).val.val.mulVec (e₀ (v j)).val) =
      h₂.val.val.val.mulVec (∑ j : Fin k, (g j).val.val.mulVec (e₀ (v j)).val)
    rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (f h₁ j).val = (f h₂ j).val := congrArg (fun q => (q j).val) hEq
    have h1 := hρ_spec ⟨(g j)⁻¹ * h₁.val * g j, hker_conj h₁ j⟩ (v j)
    have h2 := hρ_spec ⟨(g j)⁻¹ * h₂.val * g j, hker_conj h₂ j⟩ (v j)
    change (e₀ ((f h₁ j).val.val.mulVec (v j))).val = _ at h1
    change (e₀ ((f h₂ j).val.val.mulVec (v j))).val = _ at h2
    have hconj_eq : (((g j)⁻¹ * h₁.val * g j).val.val).mulVec (e₀ (v j)).val =
        (((g j)⁻¹ * h₂.val * g j).val.val).mulVec (e₀ (v j)).val := by
      rw [← h1, ← h2, hj]
    have hcan : ∀ h : H, (g j).val.val.mulVec (((g j)⁻¹ * h * g j).val.val.mulVec (e₀ (v j)).val) =
        h.val.val.mulVec ((g j).val.val.mulVec (e₀ (v j)).val) := by
      intro h
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Matrix.mulVec_mulVec]
      have hmat : (g j).val.val * ((g j).val⁻¹.val * h.val.val * (g j).val.val) =
          h.val.val * (g j).val.val := by
        calc (g j).val.val * ((g j).val⁻¹.val * h.val.val * (g j).val.val)
            = ((g j).val.val * (g j).val⁻¹.val) * (h.val.val * (g j).val.val) := by
                simp only [Matrix.mul_assoc]
          _ = h.val.val * (g j).val.val := by
                rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      rw [hmat]
    rw [← hcan h₁.val, ← hcan h₂.val, hconj_eq]
  -- (e) B is irreducible and primitive on Fin d → ℚ
  have hB_irred : ∀ U : Submodule ℚ (Fin d → ℚ), IsInv B U → U = ⊥ ∨ U = ⊤ := by
    intro U hU
    let liftU : Submodule ℚ (Fin n → ℚ) :=
      Submodule.map Φ.toLinearMap
        { carrier := {v : Fin k → Fin d → ℚ | ∀ i, v i ∈ U}
          zero_mem' := fun _ => U.zero_mem
          add_mem' := fun {_ _} hu hv i => U.add_mem (hu i) (hv i)
          smul_mem' := fun c {_} hv i => U.smul_mem c (hv i) }
    have hlift_inv : IsInv H liftU := by
      intro x hx w hw
      rw [hH_eq_wreathB] at hx
      obtain ⟨σ, b, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hw
      refine ⟨wreathLin σ (fun i => (b i).val) v, ?_, ?_⟩
      · intro i
        exact hU (b (σ⁻¹ i)).val (b (σ⁻¹ i)).prop (v (σ⁻¹ i)) (hv (σ⁻¹ i))
      · exact (htoGL_mulVec _ v).symm
    rcases hH_irred liftU hlift_inv with hbot | htop
    · left
      rw [Submodule.eq_bot_iff]
      intro u hu
      let v : Fin k → Fin d → ℚ := fun _ => u
      have hv : Φ v ∈ liftU := ⟨v, fun _ => hu, rfl⟩
      rw [hbot, Submodule.mem_bot] at hv
      have hv0 : v = 0 := Φ.injective (by simpa using hv)
      exact congrFun hv0 i₀
    · right
      rw [Submodule.eq_top_iff']
      intro u
      let v : Fin k → Fin d → ℚ := fun _ => u
      have hv : Φ v ∈ liftU := by rw [htop]; trivial
      obtain ⟨v', hv', hEq⟩ := hv
      have hvv' : v' = v := Φ.injective hEq
      have hmem : v i₀ ∈ U := hvv' ▸ hv' i₀
      exact hmem
  have hB_prim : ∀ m : ℕ, Nonempty (BlockSystem B m) → m ≤ 1 := by
    intro m ⟨bsB⟩
    -- Lift bsB to a BlockSystem H (k * m)
    let eKM : Fin (k * m) ≃ Fin k × Fin m := finProdFinEquiv.symm
    let liftBlock : Fin k × Fin m → Submodule ℚ (Fin n → ℚ) := fun q =>
      Submodule.map Φ.toLinearMap
        { carrier := {v : Fin k → Fin d → ℚ | v q.1 ∈ bsB.W q.2 ∧ ∀ i ≠ q.1, v i = 0}
          zero_mem' := ⟨(bsB.W q.2).zero_mem, fun _ _ => rfl⟩
          add_mem' := fun {_ _} ⟨h1, h2⟩ ⟨h3, h4⟩ =>
            ⟨(bsB.W q.2).add_mem h1 h3, fun i hi => by simp [h2 i hi, h4 i hi]⟩
          smul_mem' := fun c {_} ⟨h1, h2⟩ =>
            ⟨(bsB.W q.2).smul_mem c h1, fun i hi => by simp [h2 i hi]⟩ }
    have hlift_ne_bot : ∀ q : Fin k × Fin m, liftBlock q ≠ ⊥ := by
      intro ⟨i, j⟩ hbot
      obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (bsB.ne_bot j)
      let v : Fin k → Fin d → ℚ := fun i' => if i' = i then u else 0
      have hv : Φ v ∈ liftBlock (i, j) := ⟨v, ⟨by simp [v, hu], fun i' hi' => by simp [v, hi']⟩, rfl⟩
      rw [hbot, Submodule.mem_bot] at hv
      have hv0 : v = 0 := Φ.injective (by simpa using hv)
      have := congrFun hv0 i
      simp [v] at this
      exact hu0 this
    have hlift_indep : iSupIndep liftBlock := by
      intro ⟨i, j⟩
      rw [Submodule.disjoint_def]
      intro w hw1 hw2
      obtain ⟨v, ⟨hv_mem, hv_zero⟩, rfl⟩ := hw1
      -- Map everything back via Φ.symm
      have hcoord : ∀ q : Fin k × Fin m, q ≠ (i, j) →
          ∀ z ∈ liftBlock q, Φ.symm z i ∈ ⨆ (j' : Fin m) (_ : j' ≠ j), bsB.W j' := by
        intro ⟨i', j'⟩ hne z ⟨vz, ⟨hvz1, hvz2⟩, hEq⟩
        have hEq' : Φ vz = z := hEq
        rw [← hEq', LinearEquiv.symm_apply_apply]
        by_cases hii' : i = i'
        · subst hii'
          have hjj' : j' ≠ j := fun h => hne (by rw [h])
          exact Submodule.mem_iSup_of_mem j' (Submodule.mem_iSup_of_mem hjj' hvz1)
        · rw [hvz2 i hii']
          exact Submodule.zero_mem _
      have hle : (⨆ (q : Fin k × Fin m) (_ : q ≠ (i, j)), liftBlock q) ≤
          Submodule.comap (LinearMap.proj i ∘ₗ Φ.symm.toLinearMap)
            (⨆ (j' : Fin m) (_ : j' ≠ j), bsB.W j') := by
        refine iSup₂_le fun q hne z hz => ?_
        exact hcoord q hne z hz
      have hmem2 : v i ∈ ⨆ (j' : Fin m) (_ : j' ≠ j), bsB.W j' := by
        have := hle hw2
        simpa using this
      have hdisj : Disjoint (bsB.W j) (⨆ (j' : Fin m) (_ : j' ≠ j), bsB.W j') :=
        bsB.indep.disjoint_biSup (x := j) (y := {j' : Fin m | j' ≠ j}) (by simp)
      have hvi0 : v i = 0 := Submodule.disjoint_def.mp hdisj _ hv_mem hmem2
      have hv0 : v = 0 := by
        ext i' r
        by_cases hi' : i' = i
        · subst hi'; simp [hvi0]
        · simp [hv_zero i' hi']
      simp [hv0]
    have hlift_sup : ⨆ q : Fin k × Fin m, liftBlock q = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro w
      obtain ⟨v, rfl⟩ := Φ.surjective w
      have hv_decomp : v = ∑ i : Fin k, fun i' : Fin k => if i' = i then v i else 0 := by
        ext i' r
        rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single i']
        · simp
        · intro c _ hci'; simp [Ne.symm hci']
        · simp
      rw [hv_decomp, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hvi_top : v i ∈ ⨆ j : Fin m, bsB.W j := by rw [bsB.sup_eq]; trivial
      -- Decompose v i into sum over j : Fin m using bsB.sup_eq
      have hsingle : ∀ u ∈ (⨆ j : Fin m, bsB.W j),
          Φ (fun i' => if i' = i then u else 0) ∈ ⨆ q : Fin k × Fin m, liftBlock q := by
        intro u hu
        let M : Submodule ℚ (Fin d → ℚ) :=
          Submodule.comap
            ({ toFun := fun u => Φ (fun i' => if i' = i then u else 0)
               map_add' := fun u₁ u₂ => by
                 rw [← map_add]; apply congrArg Φ; ext i' r; by_cases h : i' = i <;> simp [h]
               map_smul' := fun c u => by
                 rw [← map_smul]; apply congrArg Φ; ext i' r; by_cases h : i' = i <;> simp [h] } :
              (Fin d → ℚ) →ₗ[ℚ] (Fin n → ℚ))
            (⨆ q : Fin k × Fin m, liftBlock q)
        have hle : (⨆ j : Fin m, bsB.W j) ≤ M := by
          refine iSup_le fun j u' hu' => ?_
          show Φ (fun i' => if i' = i then u' else 0) ∈ ⨆ q : Fin k × Fin m, liftBlock q
          refine Submodule.mem_iSup_of_mem (i, j) ?_
          exact ⟨fun i' => if i' = i then u' else 0,
            ⟨by simp [hu'], fun i' hi' => by simp [hi']⟩, rfl⟩
        exact hle hu
      exact hsingle (v i) hvi_top
    have hlift_perm : ∀ x ∈ H, ∀ q : Fin k × Fin m,
        ∃ q' : Fin k × Fin m, (liftBlock q).map (Matrix.toLin' x.val) = liftBlock q' := by
      intro x hx ⟨i, j⟩
      rw [hH_eq_wreathB] at hx
      obtain ⟨σ, b, rfl⟩ := hx
      obtain ⟨j', hj'⟩ := bsB.perm (b i).val (b i).prop j
      refine ⟨(σ i, j'), ?_⟩
      ext w
      simp only [Submodule.mem_map, Matrix.toLin'_apply]
      constructor
      · rintro ⟨w₀, ⟨v, ⟨hv1, hv2⟩, rfl⟩, rfl⟩
        refine ⟨wreathLin σ (fun t => (b t).val) v, ⟨?_, ?_⟩, (htoGL_mulVec _ v).symm⟩
        · have hσi : σ⁻¹ (σ i) = i := Equiv.symm_apply_apply σ i
          simp only [wreathLin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hσi]
          rw [← hj']
          exact ⟨v i, hv1, rfl⟩
        · intro i' hi'
          simp only [wreathLin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
          have hne : σ⁻¹ i' ≠ i := fun h => hi' (by
            have h1 : σ (σ⁻¹ i') = i' := Equiv.apply_symm_apply σ i'
            rw [← h1, h])
          rw [hv2 _ hne, Matrix.mulVec_zero]
      · rintro ⟨v', ⟨hv'1, hv'2⟩, rfl⟩
        rw [← hj'] at hv'1
        obtain ⟨u, hu, hu_eq⟩ := hv'1
        let v : Fin k → Fin d → ℚ := fun t => if t = i then u else 0
        refine ⟨Φ v, ⟨v, ⟨by simpa [v] using hu, fun t ht => by simp [v, ht]⟩, rfl⟩, ?_⟩
        rw [htoGL_mulVec]
        apply congrArg Φ
        ext t r
        by_cases ht : t = σ i
        · subst ht
          have hσi : σ⁻¹ (σ i) = i := Equiv.symm_apply_apply σ i
          simp only [wreathLin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            hσi, v, ↓reduceIte]
          exact congrFun hu_eq r
        · have hne : (Equiv.symm σ) t ≠ i := fun h => ht (by
            have h1 : σ ((Equiv.symm σ) t) = t := Equiv.apply_symm_apply σ t
            rw [← h1, h])
          simp [wreathLin, v, hne, hv'2 t ht]
    let bsKM : BlockSystem H (k * m) := {
      W := fun t => liftBlock (eKM t)
      ne_bot := fun t => hlift_ne_bot (eKM t)
      indep := hlift_indep.comp eKM.injective
      sup_eq := by rw [← hlift_sup]; exact eKM.iSup_comp (g := liftBlock)
      perm := fun x hx t => by
        obtain ⟨q', hq'⟩ := hlift_perm x hx (eKM t)
        exact ⟨eKM.symm q', by simpa using hq'⟩
    }
    have hkm_le : k * m ≤ k := hk_max (k * m) ⟨bsKM⟩
    nlinarith
  -- Assemble final result!
  refine ⟨d, k, hd_ge2, hd_even, hk_pos, hdim, B, p, f, hf_inj, hB_fin, hB_det, hB_max, ?_⟩
  intro A hA_norm hA_comm
  exact normal_abelian_cyclic_totient hd_ge2 B hB_irred hB_prim A hA_norm hA_comm

end A085495H1


theorem OMA.solution : OMA.R_oeis_a085495_R2_H2_R2_H2_R1.H1 :=
  A085495H1.main_proof
