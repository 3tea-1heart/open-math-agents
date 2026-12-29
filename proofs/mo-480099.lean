import OMAStatements.S_mo_480099

open ProfiniteGrp.ProfiniteCompletion

namespace OMA.S_mo_480099

private theorem multiplicative_of_eigen {ι A : Type} [AddCommGroup A]
    (cl : (ι →₀ ℤ) →+ A) (hcl : Function.Surjective cl)
    (f : A → ℂ) (h0 : f 0 = 1)
    (he : ∀ x : ι, ∃ c : ℂ, ∀ D : A, f (cl (Finsupp.single x 1) + D) = c * f D) :
    ∀ a b, f (a + b) = f a * f b := by
  let S : AddSubgroup A := {
    carrier := {a | ∀ b, f (a + b) = f a * f b}
    zero_mem' := by simp [h0]
    add_mem' := by
      intro a b ha hb d
      change ∀ t, f (a + t) = f a * f t at ha
      change ∀ t, f (b + t) = f b * f t at hb
      rw [add_assoc, ha, hb, ha, mul_assoc]
    neg_mem' := by
      intro a ha d
      change ∀ t, f (a + t) = f a * f t at ha
      have hi : f a * f (-a) = 1 := by rw [← ha, add_neg_cancel, h0]
      calc
        f (-a + d) = (f a * f (-a)) * f (-a + d) := by rw [hi, one_mul]
        _ = f (-a) * (f a * f (-a + d)) := by ring
        _ = f (-a) * f d := by rw [← ha, add_neg_cancel_left]
  }
  have hpt (x : ι) : cl (Finsupp.single x 1) ∈ S := by
    obtain ⟨c, hc⟩ := he x
    have h := hc 0
    rw [add_zero, h0, mul_one] at h
    intro b
    rw [hc, h]
  intro a
  change a ∈ S
  obtain ⟨z, rfl⟩ := hcl a
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact S.zero_mem
  | add u v hu hv => rw [map_add]; exact S.add_mem hu hv
  | single x n =>
    rw [← Finsupp.smul_single_one, map_zsmul]
    exact S.zsmul_mem (hpt x) n

-- 在足够小的开子群上，若离 1 的最大距离为正，平方会使它严格增大。
private theorem finite_character (P : ProfiniteGrp.{0}) (χ : P →ₜ* ℂˣ) :
    (Set.range fun x => (χ x : ℂ)).Finite := by
  have hc : Continuous (fun x => (χ x : ℂ)) :=
    Units.continuous_val.comp (map_continuous χ)
  let U := {x : P | 1 < ‖(χ x : ℂ) + 1‖}
  have ho : IsOpen U := isOpen_lt continuous_const (hc.add continuous_const).norm
  have he : (1 : P) ∈ U := by
    change 1 < ‖(χ 1 : ℂ) + 1‖
    rw [map_one, Units.val_one, one_add_one_eq_two]
    norm_num
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho he
  have hcompact : IsCompact (H : Set P) := H.toOpenSubgroup.isClosed.isCompact
  have hdist : Continuous (fun x => ‖(χ x : ℂ) - 1‖) := (hc.sub continuous_const).norm
  obtain ⟨x, hx, hmax⟩ := hcompact.exists_isMaxOn ⟨1, H.one_mem'⟩ hdist.continuousOn
  have hzero : ‖(χ x : ℂ) - 1‖ = 0 := by
    by_contra h
    have hpos := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    have hlarge : 1 < ‖(χ x : ℂ) + 1‖ := hH hx
    have hsq : ‖(χ (x * x) : ℂ) - 1‖ ≤ ‖(χ x : ℂ) - 1‖ :=
      (isMaxOn_iff.mp hmax) _ (H.toSubgroup.mul_mem hx hx)
    rw [map_mul, Units.val_mul, show (χ x : ℂ) * χ x - 1 =
        ((χ x : ℂ) - 1) * ((χ x : ℂ) + 1) by ring, norm_mul] at hsq
    exact (not_lt_of_ge hsq) (by simpa using mul_lt_mul_of_pos_left hlarge hpos)
  have hk : H.toSubgroup ≤ χ.toMonoidHom.ker := by
    intro y hy
    have hy' : ‖(χ y : ℂ) - 1‖ ≤ ‖(χ x : ℂ) - 1‖ := (isMaxOn_iff.mp hmax) _ hy
    rw [hzero] at hy'
    exact Units.ext (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hy' (norm_nonneg _))))
  let : Finite (P ⧸ χ.toMonoidHom.ker) :=
    Subgroup.quotient_finite_of_isOpen _ (Subgroup.isOpen_mono hk H.toOpenSubgroup.isOpen)
  let : Finite χ.toMonoidHom.range :=
    Finite.of_surjective _ (QuotientGroup.quotientKerEquivRange χ.toMonoidHom).surjective
  apply (Set.finite_range (fun z : χ.toMonoidHom.range => (z.val : ℂ))).subset
  rintro _ ⟨y, rfl⟩
  exact ⟨χ.toMonoidHom.rangeRestrict y, rfl⟩

-- 有限像本身是 profinite 群，故可对值域限制使用完备化的泛性质。
private theorem extend_character {A : Type} [AddCommGroup A]
    (f : A → ℂ) (h0 : f 0 = 1) (hfin : (Set.range f).Finite)
    (hm : ∀ a b, f (a + b) = f a * f b) :
    ∃ ψ : completion (GrpCat.of (Multiplicative A)) →ₜ* ℂˣ,
      ∀ a : A, (ψ (etaFn (GrpCat.of (Multiplicative A)) (Multiplicative.ofAdd a)) : ℂ) = f a := by
  let m : Multiplicative A →* ℂ :=
    { toFun := fun a => f a.toAdd
      map_one' := h0
      map_mul' := fun x y => hm x.toAdd y.toAdd }
  let u := m.toHomUnits
  have hr : (u.range : Set ℂˣ).Finite := by
    refine hfin.of_injOn (f := Units.val) ?_ Units.val_injective.injOn
    rintro _ ⟨a, rfl⟩
    exact ⟨a.toAdd, rfl⟩
  let : Finite u.range := hr.to_subtype
  let P := ProfiniteGrp.of u.range
  let φ := GrpCat.ofHom u.rangeRestrict
  let ψ := (lift (P := P) φ).hom
  let incl : P →ₜ* ℂˣ := ⟨u.range.subtype, continuous_subtype_val⟩
  refine ⟨incl.comp ψ, fun a => ?_⟩
  have hψ : ψ (etaFn (GrpCat.of (Multiplicative A)) (Multiplicative.ofAdd a)) =
      u.rangeRestrict (Multiplicative.ofAdd a) :=
    CategoryTheory.ConcreteCategory.congr_hom (lift_eta (P := P) φ) (Multiplicative.ofAdd a)
  change (incl (ψ _) : ℂ) = _
  rw [hψ]
  rfl

-- 连续性保证交换子群的闭包也在核内。
private noncomputable def descend (Γ : ProfiniteGrp.{0}) (χ : Γ →ₜ* ℂˣ) :
    TopologicalAbelianization Γ →ₜ* ℂˣ := by
  have hk : (commutator Γ).topologicalClosure ≤ χ.toMonoidHom.ker :=
    Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker χ.toMonoidHom)
      (isClosed_eq (map_continuous χ) continuous_const)
  refine ⟨QuotientGroup.lift _ χ.toMonoidHom hk, ?_⟩
  apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
  exact map_continuous χ

-- 通过互反同构搬运特征标，同时保留在每个提升上的取值公式。
private theorem via_reciprocity (Γ P : ProfiniteGrp.{0})
    (e : P ≃ₜ* TopologicalAbelianization Γ) :
    ∃ F : (Γ →ₜ* ℂˣ) ≃ (P →ₜ* ℂˣ), ∀ χ p g,
      (QuotientGroup.mk g : TopologicalAbelianization Γ) = e p → F χ p = χ g := by
  let q : Γ →ₜ* TopologicalAbelianization Γ :=
    ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  let push : (Γ →ₜ* ℂˣ) → (P →ₜ* ℂˣ) :=
    fun χ => (descend Γ χ).comp (e : P →ₜ* TopologicalAbelianization Γ)
  let pull : (P →ₜ* ℂˣ) → (Γ →ₜ* ℂˣ) :=
    fun ψ => (ψ.comp (e.symm : TopologicalAbelianization Γ →ₜ* P)).comp q
  have ev (χ : Γ →ₜ* ℂˣ) (p : P) (g : Γ)
      (h : (QuotientGroup.mk g : TopologicalAbelianization Γ) = e p) :
      push χ p = χ g := by
    change descend Γ χ (e p) = χ g
    rw [← h]
    rfl
  have hl : Function.LeftInverse pull push := by
    intro χ
    apply ContinuousMonoidHom.ext
    intro g
    exact ev χ (e.symm (q g)) g (e.apply_symm_apply (q g)).symm
  have hr : Function.RightInverse pull push := by
    intro ψ
    apply ContinuousMonoidHom.ext
    intro p
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (e p)
    rw [ev (pull ψ) p g hg]
    change ψ (e.symm (QuotientGroup.mk g)) = ψ p
    rw [hg, e.symm_apply_apply]
  exact ⟨⟨push, pull, hl, hr⟩, ev⟩

end OMA.S_mo_480099

open OMA.S_mo_480099

theorem OMA.solution : type_of% @OMA.S_mo_480099.main := by
  intro X A inst cl hcl Γ recip
  let B := GrpCat.of (Multiplicative A)
  obtain ⟨F, hF⟩ := via_reciprocity Γ (completion B) recip
  let eval : (completion B →ₜ* ℂˣ) → A → ℂ :=
    fun ψ a => (ψ (etaFn B (Multiplicative.ofAdd a)) : ℂ)
  have h0 (ψ : completion B →ₜ* ℂˣ) : eval ψ 0 = 1 := by
    change (ψ ((eta B).hom 1) : ℂ) = 1
    rw [map_one, map_one, Units.val_one]
  have hmul (ψ : completion B →ₜ* ℂˣ) (a b : A) :
      eval ψ (a + b) = eval ψ a * eval ψ b := by
    change (ψ ((eta B).hom (Multiplicative.ofAdd a * Multiplicative.ofAdd b)) : ℂ) = _
    rw [map_mul, map_mul, Units.val_mul]
    rfl
  have hfin (ψ : completion B →ₜ* ℂˣ) : (Set.range (eval ψ)).Finite := by
    apply (finite_character (completion B) ψ).subset
    rintro _ ⟨a, rfl⟩
    exact ⟨etaFn B (Multiplicative.ofAdd a), rfl⟩
  let T : (completion B →ₜ* ℂˣ) →
      {f : A → ℂ // f 0 = 1 ∧ (Set.range f).Finite ∧
        ∀ x : closedPoints X, ∃ c : ℂ, ∀ D : A,
          f (cl (Finsupp.single x 1) + D) = c * f D} :=
    fun ψ => ⟨eval ψ, h0 ψ, hfin ψ, fun x => ⟨_, hmul ψ (cl (Finsupp.single x 1))⟩⟩
  have hi : Function.Injective T := by
    intro ψ φ h
    have heq : eval ψ = eval φ := congrArg Subtype.val h
    apply ContinuousMonoidHom.ext
    apply congrFun
    apply (denseRange (G := B)).equalizer (map_continuous ψ) (map_continuous φ)
    funext a
    exact Units.ext (congrFun heq (Multiplicative.toAdd a))
  have hs : Function.Surjective T := by
    rintro ⟨f, hf, hfinite, heigen⟩
    have hm := multiplicative_of_eigen cl hcl f hf heigen
    obtain ⟨ψ, hψ⟩ := extend_character f hf hfinite hm
    exact ⟨ψ, Subtype.ext (funext hψ)⟩
  refine ⟨F.trans (Equiv.ofBijective T ⟨hi, hs⟩), ?_⟩
  intro χ x g hg D
  let a := cl (Finsupp.single x 1)
  have hv : eval (F χ) a = (χ g : ℂ) :=
    congrArg Units.val (hF χ (etaFn B (Multiplicative.ofAdd a)) g hg)
  change eval (F χ) (a + D) = (χ g : ℂ) * eval (F χ) D
  rw [hmul, hv]
