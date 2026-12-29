import OMAStatements.S_mo_397431

namespace OMA.S_mo_397431

open scoped TensorProduct

universe u

variable {k A M N P : Type u} [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]

lemma LeftDModule.ext {d₁ d₂ : LeftDModule k A M}
    (h : ∀ D m, d₁.act D m = d₂.act D m) : d₁ = d₂ := by
  cases d₁
  cases d₂
  congr
  exact funext₂ h

@[simp] lemma LeftDModule.act_zero_right (dM : LeftDModule k A M) (D : Derivation k A A) :
    dM.act D 0 = 0 :=
  (AddMonoidHom.mk' _ (dM.act_add_right D)).map_zero

lemma DModuleHom.ext {dM : LeftDModule k A M} {dN : LeftDModule k A N}
    {f g : DModuleHom dM dN} (h : f.toLinearMap = g.toLinearMap) : f = g := by
  cases f
  cases g
  cases h
  rfl

lemma existsUnique_leibnizTensor (dM : LeftDModule k A M) (dN : LeftDModule k A N) :
    ∃! dT : LeftDModule k A (M ⊗[A] N), IsLeibnizTensor dM dN dT := by
  let T (D : Derivation k A A) : M ⊗[A] N →+ M ⊗[A] N := TensorProduct.liftAddHom
    (.mk' (fun m => .mk' (fun n => dM.act D m ⊗ₜ n + m ⊗ₜ dN.act D n) fun _ _ => by
        simp only [dN.act_add_right, TensorProduct.tmul_add]
        abel) fun _ _ => by
      ext
      simp [dM.act_add_right, TensorProduct.add_tmul]
      abel)
    fun _ _ _ => by
      simp [dM.leibniz, dN.leibniz, TensorProduct.add_tmul, TensorProduct.tmul_add,
        TensorProduct.smul_tmul]
      abel
  refine ⟨⟨fun D => T D, ?_, ?_, fun D => (T D).map_add, ?_, ?_⟩, fun _ _ _ => rfl, fun d h =>
    LeftDModule.ext fun D x => TensorProduct.induction_on x (by simp) (h D) fun x y hx hy => by
      simp [d.act_add_right, hx, hy]⟩
  all_goals
    intro p q x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m n =>
      simp [T, dM.act_add_left, dN.act_add_left, dM.act_smul_left, dN.act_smul_left,
        dM.leibniz, dM.flat, dN.flat, TensorProduct.add_tmul, TensorProduct.tmul_add,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.smul_tmul'] <;> abel
    | add x y hx hy => simp only [map_add, hx, hy, smul_add] <;> abel

def internalHomAct (dN : LeftDModule k A N) (dP : LeftDModule k A P) (D : Derivation k A A)
    (f : N →ₗ[A] P) : N →ₗ[A] P where
  toFun n := dP.act D (f n) - f (dN.act D n)
  map_add' _ _ := by
    simp only [map_add, dP.act_add_right, dN.act_add_right]
    abel
  map_smul' _ _ := by
    simp only [map_smul, dP.leibniz, dN.leibniz, map_add, RingHom.id_apply, smul_sub]
    abel

lemma existsUnique_internalHom (dN : LeftDModule k A N) (dP : LeftDModule k A P) :
    ∃! dH : LeftDModule k A (N →ₗ[A] P), IsInternalHom dN dP dH := by
  have sub : ∀ D x y, dP.act D (x - y) = dP.act D x - dP.act D y := fun D =>
    (AddMonoidHom.mk' _ (dP.act_add_right D)).map_sub
  refine ⟨⟨internalHomAct dN dP, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ _ => rfl, fun d h =>
    LeftDModule.ext fun D f => LinearMap.ext (h D f)⟩
  all_goals
    intro p q r
    ext n
    simp [internalHomAct, dP.act_add_left, dN.act_add_left, dP.act_smul_left, dN.act_smul_left,
      dP.act_add_right, dP.leibniz, dP.flat, dN.flat, sub, smul_sub] <;> abel

lemma curry_iff_dModuleHom (dM : LeftDModule k A M) (dN : LeftDModule k A N)
    (dP : LeftDModule k A P) (dT : LeftDModule k A (M ⊗[A] N))
    (dH : LeftDModule k A (N →ₗ[A] P)) (hT : IsLeibnizTensor dM dN dT)
    (hH : IsInternalHom dN dP dH) (α : M ⊗[A] N →ₗ[A] P) :
    (∀ D x, α (dT.act D x) = dP.act D (α x)) ↔
    (∀ D m, TensorProduct.curry α (dM.act D m) = dH.act D (TensorProduct.curry α m)) := by
  have key : ∀ D m n, TensorProduct.curry α (dM.act D m) n = dH.act D (TensorProduct.curry α m) n ↔
      α (dT.act D (m ⊗ₜ n)) = dP.act D (α (m ⊗ₜ n)) := fun _ _ _ => by
    simp [hH _ _ _, hT _ _ _, eq_sub_iff_add_eq]
  refine ⟨fun h D m => LinearMap.ext fun n => (key D m n).2 (h D _), fun h D x => ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m n => exact (key D m n).1 (LinearMap.congr_fun (h D m) n)
  | add x y hx hy => simp [dT.act_add_right, dP.act_add_right, hx, hy]

lemma existsUnique_unitDModule : ∃! dO : LeftDModule k A A, IsUnitDModule dO :=
  ⟨⟨fun D a => D a, fun _ _ _ => rfl, fun _ _ _ => rfl, fun D => D.map_add,
    fun _ _ _ => by simp [mul_comm, add_comm], fun _ _ _ => Derivation.commutator_apply _⟩,
    fun _ _ => rfl, fun _ h => LeftDModule.ext h⟩

lemma horizontal_sections_equiv (dO : LeftDModule k A A) (dN : LeftDModule k A N)
    (dP : LeftDModule k A P) (dH : LeftDModule k A (N →ₗ[A] P))
    (hO : IsUnitDModule dO) (hH : IsInternalHom dN dP dH) :
    Nonempty (DModuleHom dO dH ≃ DModuleHom dN dP) :=
  ⟨{
    toFun := fun φ => ⟨φ.toLinearMap 1, fun D n => by
      have h := LinearMap.congr_fun (φ.map_act D 1) n
      simp [hO _ _, hH _ _ _] at h
      exact (sub_eq_zero.1 h.symm).symm⟩
    invFun := fun ψ => ⟨LinearMap.toSpanSingleton A _ ψ.toLinearMap, fun _ _ => by
      ext
      simp [hO _ _, hH _ _ _, dP.leibniz, ψ.map_act]⟩
    left_inv := fun _ => DModuleHom.ext (LinearMap.ext_ring (one_smul _ _))
    right_inv := fun _ => DModuleHom.ext (one_smul A _) }⟩

def internalHomUnitIso (dO : LeftDModule k A A) (dP : LeftDModule k A P)
    (dH : LeftDModule k A (A →ₗ[A] P))
    (hO : IsUnitDModule dO) (hH : IsInternalHom dO dP dH) : DModuleIso dH dP where
  toLinearEquiv := LinearMap.ringLmapEquivSelf A A P
  map_act _ _ := by simp [hH _ _ _, hO _ _]

lemma right_adjoint_unique (dN : LeftDModule k A N) (dP : LeftDModule k A P)
    (dH : LeftDModule k A (N →ₗ[A] P)) (dH' : LeftDModule k A M)
    (hH : IsInternalHom dN dP dH)
    (hΦ_ex : ∃ Φ : ∀ (M : Type u) [AddCommGroup M] [Module A M]
          (dM : LeftDModule k A M) (dT : LeftDModule k A (M ⊗[A] N)),
          IsLeibnizTensor dM dN dT → (DModuleHom dT dP ≃ DModuleHom dM dH'),
      ∀ (M₁ M₂ : Type u) [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
          (dM₁ : LeftDModule k A M₁) (dM₂ : LeftDModule k A M₂)
          (dT₁ : LeftDModule k A (M₁ ⊗[A] N)) (dT₂ : LeftDModule k A (M₂ ⊗[A] N))
          (hT₁ : IsLeibnizTensor dM₁ dN dT₁) (hT₂ : IsLeibnizTensor dM₂ dN dT₂)
          (f : DModuleHom dM₁ dM₂) (α₁ : DModuleHom dT₁ dP) (α₂ : DModuleHom dT₂ dP),
          (∀ m₁ n, α₁.toLinearMap (m₁ ⊗ₜ[A] n) = α₂.toLinearMap (f.toLinearMap m₁ ⊗ₜ[A] n)) →
          ∀ m₁, (Φ M₁ dM₁ dT₁ hT₁ α₁).toLinearMap m₁ =
            (Φ M₂ dM₂ dT₂ hT₂ α₂).toLinearMap (f.toLinearMap m₁)) :
    Nonempty (DModuleIso dH' dH) := by
  obtain ⟨Φ, hΦ⟩ := hΦ_ex
  obtain ⟨dT, hT, -⟩ := existsUnique_leibnizTensor dH dN
  obtain ⟨dT', hT', -⟩ := existsUnique_leibnizTensor dH' dN
  let ε' := (Φ M dH' dT' hT').symm ⟨.id, fun _ _ => rfl⟩
  have hε' : Φ M dH' dT' hT' ε' = ⟨.id, fun _ _ => rfl⟩ := Equiv.apply_symm_apply _ _
  let u : DModuleHom dH' dH := ⟨TensorProduct.curry ε'.toLinearMap,
    (curry_iff_dModuleHom _ _ _ _ _ hT' hH _).1 ε'.map_act⟩
  let ε : DModuleHom dT dP := ⟨TensorProduct.lift .id,
    (curry_iff_dModuleHom _ _ _ _ _ hT hH _).2 fun _ _ => rfl⟩
  let v := Φ _ dH dT hT ε
  have huv : (⟨TensorProduct.lift (u.toLinearMap ∘ₗ v.toLinearMap),
      (curry_iff_dModuleHom _ _ _ _ _ hT hH _).2 fun D m =>
        (congrArg u.toLinearMap (v.map_act D m)).trans (u.map_act D _)⟩ : DModuleHom dT dP) = ε := by
    apply (Φ _ dH dT hT).injective
    refine DModuleHom.ext (LinearMap.ext fun h => ?_)
    rw [hΦ _ M dH dH' dT dT' hT hT' v _ ε' (fun _ _ => rfl) h, hε']
    rfl
  refine ⟨⟨.ofLinearMap u.toLinearMap v.toLinearMap
    (LinearMap.ext fun h => LinearMap.ext fun n => congrArg (fun f => f.toLinearMap (h ⊗ₜ n)) huv)
    (LinearMap.ext fun x => ?_), u.map_act⟩⟩
  refine (hΦ M _ dH' dH dT' dT hT' hT u ε' ε (fun _ _ => rfl) x).symm.trans ?_
  rw [hε']

lemma twisted_internalHom_not_iso (dO : LeftDModule k A A) (dL : LeftDModule k A M)
    (dH : LeftDModule k A (A →ₗ[A] A)) (dLH : LeftDModule k A (M ⊗[A] (A →ₗ[A] A)))
    (hO : IsUnitDModule dO) (hH : IsInternalHom dO dO dH) (hLH : IsLeibnizTensor dL dH dLH)
    (hnot : IsEmpty (DModuleIso dL dO)) :
    IsEmpty (DModuleIso dLH dH) := by
  refine ⟨fun e => hnot.false ?_⟩
  let ι := internalHomUnitIso dO dO dH hO hH
  refine ⟨(TensorProduct.rid A M).symm ≪≫ₗ TensorProduct.congr (.refl A M) ι.toLinearEquiv.symm
    ≪≫ₗ e.toLinearEquiv ≪≫ₗ ι.toLinearEquiv, fun D l => ?_⟩
  have h : dH.act D (ι.toLinearEquiv.symm 1) = 0 :=
    ι.toLinearEquiv.injective (by simp [ι.map_act, hO _ _])
  simp [← ι.map_act, ← e.map_act, hLH _ _ _, h]

end OMA.S_mo_397431

theorem OMA.solution : type_of% @OMA.S_mo_397431.main :=
  fun _ _ _ _ _ =>
    ⟨fun _ _ _ _ _ _ => OMA.S_mo_397431.existsUnique_leibnizTensor,
     fun _ _ _ _ _ _ => OMA.S_mo_397431.existsUnique_internalHom,
     fun _ _ _ _ _ _ _ _ _ => OMA.S_mo_397431.curry_iff_dModuleHom,
     OMA.S_mo_397431.existsUnique_unitDModule,
     fun _ _ _ _ _ _ => OMA.S_mo_397431.horizontal_sections_equiv,
     fun _ _ _ _ _ _ hO hH => ⟨OMA.S_mo_397431.internalHomUnitIso _ _ _ hO hH⟩,
     fun _ _ _ _ _ _ _ _ _ => OMA.S_mo_397431.right_adjoint_unique,
     fun _ _ _ => OMA.S_mo_397431.twisted_internalHom_not_iso⟩
