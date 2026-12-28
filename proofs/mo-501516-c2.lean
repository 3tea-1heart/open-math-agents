import OMAStatements.S_mo_501516_c2

open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_501516_c2

open OMA.S_mo_501516_c2

variable {𝕜 : Type} [RCLike 𝕜]

/-- Bundle a Banach space. -/
abbrev mk (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] : Ban 𝕜 := ⟨E⟩

/-- A continuous linear map as a morphism. -/
abbrev hom {X Y : Ban 𝕜} (f : X →L[𝕜] Y) : X ⟶ Y := f

/-- A morphism as a continuous linear map. -/
abbrev cl {X Y : Ban 𝕜} (f : X ⟶ Y) : X →L[𝕜] Y := f

theorem comp_app {X Y Z : Ban 𝕜} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    cl (f ≫ g) x = cl g (cl f x) := rfl

theorem zero_app {X Y : Ban 𝕜} (x : X) : cl (0 : X ⟶ Y) x = 0 := rfl

theorem app_eq {X Y : Ban 𝕜} {f g : X ⟶ Y} (h : f = g) (x : X) : cl f x = cl g x := by rw [h]

theorem ext' {X Y : Ban 𝕜} {f g : X ⟶ Y} (h : ∀ x, cl f x = cl g x) : f = g :=
  ContinuousLinearMap.ext h

/-- the closed range of a map, as the kernel of the quotient map -/
noncomputable def coker {X Y : Ban 𝕜} (f : X ⟶ Y) : Ban 𝕜 :=
  haveI : IsClosed ((LinearMap.range (cl f).toLinearMap).topologicalClosure : Set Y) :=
    Submodule.isClosed_topologicalClosure _
  mk (Y ⧸ (LinearMap.range (cl f).toLinearMap).topologicalClosure)

noncomputable def cokerπ {X Y : Ban 𝕜} (f : X ⟶ Y) : Y ⟶ coker f :=
  hom (X := Y) (Y := coker f) (Submodule.mkQL (LinearMap.range (cl f).toLinearMap).topologicalClosure)

theorem cokerπ_surj {X Y : Ban 𝕜} (f : X ⟶ Y) : Function.Surjective (cl (cokerπ f)) :=
  Submodule.mkQ_surjective _

theorem cokerπ_eq_zero {X Y : Ban 𝕜} (f : X ⟶ Y) (y : Y) :
    cl (cokerπ f) y = 0 ↔ y ∈ closure (Set.range (cl f)) := by
  have : cl (cokerπ f) y = 0 ↔ y ∈ (LinearMap.range (cl f).toLinearMap).topologicalClosure :=
    Submodule.Quotient.mk_eq_zero _
  rw [this, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  rfl

theorem comp_cokerπ {X Y : Ban 𝕜} (f : X ⟶ Y) : f ≫ cokerπ f = 0 :=
  ext' fun x => (cokerπ_eq_zero f _).2 (subset_closure ⟨x, rfl⟩)

noncomputable def cokerDesc {X Y Z : Ban 𝕜} (f : X ⟶ Y) (k : Y ⟶ Z) (h : f ≫ k = 0) :
    coker f ⟶ Z :=
  hom (X := coker f) (Y := Z)
    (Submodule.liftQL (LinearMap.range (cl f).toLinearMap).topologicalClosure (cl k) (by
      apply Submodule.topologicalClosure_minimal
      · rintro _ ⟨x, rfl⟩
        exact app_eq h x
      · exact (cl k).isClosed_ker))

theorem cokerπ_desc {X Y Z : Ban 𝕜} (f : X ⟶ Y) (k : Y ⟶ Z) (h : f ≫ k = 0) :
    cokerπ f ≫ cokerDesc f k h = k := ext' fun _ => rfl

theorem epi_of_surj {X Y : Ban 𝕜} (f : X ⟶ Y) (h : Function.Surjective (cl f)) : Epi f :=
  ⟨fun _ _ hab => ext' fun y => by
    obtain ⟨x, rfl⟩ := h y
    exact app_eq hab x⟩

theorem mono_of_inj {X Y : Ban 𝕜} (f : X ⟶ Y) (h : Function.Injective (cl f)) : Mono f :=
  ⟨fun _ _ hab => ext' fun y => h (app_eq hab y)⟩

theorem hasCokernels : HasCokernels (Ban 𝕜) :=
  ⟨fun f => ⟨⟨⟨_, CokernelCofork.IsColimit.ofπ (cokerπ f) (comp_cokerπ f)
    (fun k h => cokerDesc f k h) (fun k h => cokerπ_desc f k h)
    (fun k h m hm => by
      have := epi_of_surj _ (cokerπ_surj f)
      rw [← cancel_epi (cokerπ f), hm, cokerπ_desc])⟩⟩⟩⟩

noncomputable def ker {X Y : Ban 𝕜} (f : X ⟶ Y) : Ban 𝕜 :=
  haveI : CompleteSpace (LinearMap.ker (cl f).toLinearMap) := (cl f).isClosed_ker.completeSpace_coe
  mk (LinearMap.ker (cl f).toLinearMap)

noncomputable def kerι {X Y : Ban 𝕜} (f : X ⟶ Y) : ker f ⟶ X :=
  hom (X := ker f) (Y := X) (LinearMap.ker (cl f).toLinearMap).subtypeL

theorem kerι_inj {X Y : Ban 𝕜} (f : X ⟶ Y) : Function.Injective (cl (kerι f)) :=
  Subtype.val_injective

theorem kerι_comp {X Y : Ban 𝕜} (f : X ⟶ Y) : kerι f ≫ f = 0 :=
  ext' fun x => x.2

noncomputable def kerLift {W X Y : Ban 𝕜} (f : X ⟶ Y) (k : W ⟶ X) (h : k ≫ f = 0) : W ⟶ ker f :=
  hom (X := W) (Y := ker f) ((cl k).codRestrict (LinearMap.ker (cl f).toLinearMap)
    (fun x => app_eq h x))

theorem kerLift_ι {W X Y : Ban 𝕜} (f : X ⟶ Y) (k : W ⟶ X) (h : k ≫ f = 0) :
    kerLift f k h ≫ kerι f = k := ext' fun _ => rfl

theorem hasKernels : HasKernels (Ban 𝕜) :=
  ⟨fun f => ⟨⟨⟨_, KernelFork.IsLimit.ofι (kerι f) (kerι_comp f)
    (fun k h => kerLift f k h) (fun k h => kerLift_ι f k h)
    (fun k h m hm => by
      have := mono_of_inj _ (kerι_inj f)
      rw [← cancel_mono (kerι f), hm, kerLift_ι])⟩⟩⟩⟩

/-- Cokernels are the surjections; the open mapping theorem gives one direction. -/
theorem normalEpi_iff {X Y : Ban 𝕜} (f : X ⟶ Y) :
    Nonempty (NormalEpi f) ↔ Function.Surjective (cl f) := by
  constructor
  · rintro ⟨⟨W, g, w, hc⟩⟩
    have : Epi f := Cofork.IsColimit.epi hc
    let d : Y ⟶ coker g := hc.desc (CokernelCofork.ofπ (cokerπ g) (comp_cokerπ g))
    have hd : f ≫ d = cokerπ g := hc.fac (CokernelCofork.ofπ (cokerπ g) (comp_cokerπ g))
      WalkingParallelPair.one
    have he : d ≫ cokerDesc g f w = 𝟙 Y := by
      rw [← cancel_epi f, ← Category.assoc, hd, cokerπ_desc, Category.comp_id]
    intro y
    obtain ⟨x, hx⟩ := cokerπ_surj g (cl d y)
    refine ⟨x, ?_⟩
    have h1 := app_eq (cokerπ_desc g f w) x
    rw [comp_app, hx] at h1
    rw [← h1]
    exact app_eq he y
  · intro hs
    have := epi_of_surj f hs
    have hq : Topology.IsQuotientMap (cl f) :=
      ((cl f).isOpenMap hs).isQuotientMap (cl f).continuous hs
    have key : ∀ {Z : Ban 𝕜} (k : X ⟶ Z) (h : kerι f ≫ k = 0), ∃ l : Y ⟶ Z, f ≫ l = k := by
      intro Z k h
      have hk : ∀ a b, cl f a = cl f b → cl k a = cl k b := by
        intro a b hab
        have := app_eq h ⟨a - b, by
          change cl f (a - b) = 0
          rw [map_sub, hab, sub_self]⟩
        have h2 : cl k (a - b) = 0 := this
        rwa [map_sub, sub_eq_zero] at h2
      let s := Function.surjInv hs
      have hsf : ∀ y, cl f (s y) = y := Function.surjInv_eq hs
      let l : Y →ₗ[𝕜] Z :=
        { toFun := fun y => cl k (s y)
          map_add' := fun a b => by
            rw [← map_add]; apply hk; rw [map_add, hsf, hsf, hsf]
          map_smul' := fun c a => by
            rw [RingHom.id_apply, ← map_smul]; apply hk; rw [map_smul, hsf, hsf] }
      have hl : ∀ x, l (cl f x) = cl k x := fun x => hk _ _ (hsf _)
      refine ⟨hom ⟨l, ?_⟩, ext' hl⟩
      refine hq.continuous_iff.2 ?_
      have : (l : Y → Z) ∘ cl f = cl k := funext hl
      change Continuous ((l : Y → Z) ∘ cl f)
      rw [this]
      exact (cl k).continuous
    exact ⟨⟨ker f, kerι f, kerι_comp f, CokernelCofork.IsColimit.ofπ f (kerι_comp f)
      (fun k h => (key k h).choose) (fun k h => (key k h).choose_spec)
      (fun k h m hm => by rw [← cancel_epi f, hm, (key k h).choose_spec])⟩⟩

/-- A vector as a map from the scalars. -/
noncomputable def pt {X : Ban 𝕜} (x : X) : mk (𝕜 := 𝕜) 𝕜 ⟶ X :=
  hom (X := mk (𝕜 := 𝕜) 𝕜) (Y := X) (ContinuousLinearMap.toSpanSingleton 𝕜 x)

theorem pt_one {X : Ban 𝕜} (x : X) : cl (pt x) (1 : 𝕜) = x := one_smul 𝕜 x

theorem pt_ext {X : Ban 𝕜} {f g : mk (𝕜 := 𝕜) 𝕜 ⟶ X} (h : cl f (1 : 𝕜) = cl g (1 : 𝕜)) : f = g :=
  ContinuousLinearMap.ext_ring h

theorem pt_comp {X Y : Ban 𝕜} (x : X) (f : X ⟶ Y) : pt x ≫ f = pt (cl f x) :=
  pt_ext (by rw [comp_app, pt_one, pt_one])

/-- Kernels are the injections with closed range. -/
theorem normalMono_iff {X Y : Ban 𝕜} (f : X ⟶ Y) :
    Nonempty (NormalMono f) ↔ Function.Injective (cl f) ∧ IsClosed (Set.range (cl f)) := by
  constructor
  · rintro ⟨⟨W, g, w, hc⟩⟩
    have : Mono f := Fork.IsLimit.mono hc
    constructor
    · intro a b hab
      have : pt a = pt b := by rw [← cancel_mono f, pt_comp, pt_comp, hab]
      rw [← pt_one a, this, pt_one]
    · have : Set.range (cl f) = {y | cl g y = 0} := by
        ext y
        constructor
        · rintro ⟨x, rfl⟩
          exact app_eq w x
        · intro hy
          have h0 : pt y ≫ g = 0 := pt_ext (by rw [comp_app, pt_one]; exact hy)
          have := hc.fac (KernelFork.ofι (pt y) h0) WalkingParallelPair.zero
          refine ⟨cl (hc.lift (KernelFork.ofι (pt y) h0)) (1 : 𝕜), ?_⟩
          rw [← comp_app]
          exact (app_eq this (1 : 𝕜)).trans (pt_one y)
      rw [this]
      exact isClosed_eq (cl g).continuous continuous_const
  · rintro ⟨hi, hcl⟩
    have := mono_of_inj f hi
    have key : ∀ {W : Ban 𝕜} (k : W ⟶ Y) (h : k ≫ cokerπ f = 0), ∃ l : W ⟶ X, l ≫ f = k := by
      intro W k h
      have hk : ∀ w, cl k w ∈ LinearMap.range (cl f).toLinearMap := by
        intro w
        have := (cokerπ_eq_zero f _).1 (app_eq h w)
        rw [hcl.closure_eq] at this
        exact this
      let e := (cl f).equivRange hi hcl
      refine ⟨hom ((e.symm : _ →L[𝕜] X).comp ((cl k).codRestrict _ hk)), ext' fun w => ?_⟩
      have := e.apply_symm_apply ⟨cl k w, hk w⟩
      exact congrArg Subtype.val this
    exact ⟨⟨coker f, cokerπ f, comp_cokerπ f, KernelFork.IsLimit.ofι f (comp_cokerπ f)
      (fun k h => (key k h).choose) (fun k h => (key k h).choose_spec)
      (fun k h m hm => by rw [← cancel_mono f, hm, (key k h).choose_spec])⟩⟩

theorem hasFiniteBiproducts : HasFiniteBiproducts (Ban 𝕜) := by
  have : HasTerminal (Ban 𝕜) := by
    refine IsTerminal.hasTerminal (X := mk PUnit) (IsTerminal.ofUniqueHom (fun X => 0) ?_)
    intro X m
    exact ext' fun x => Subsingleton.elim (α := PUnit) _ _
  have : HasBinaryBiproducts (Ban 𝕜) := ⟨fun X Y => by
    let b : BinaryBicone X Y :=
      { pt := mk (X × Y)
        fst := hom (X := mk (X × Y)) (Y := X) (ContinuousLinearMap.fst 𝕜 X Y)
        snd := hom (X := mk (X × Y)) (Y := Y) (ContinuousLinearMap.snd 𝕜 X Y)
        inl := hom (X := X) (Y := mk (X × Y)) (ContinuousLinearMap.inl 𝕜 X Y)
        inr := hom (X := Y) (Y := mk (X × Y)) (ContinuousLinearMap.inr 𝕜 X Y)
        inl_fst := ext' fun x => rfl
        inl_snd := ext' fun x => rfl
        inr_fst := ext' fun x => rfl
        inr_snd := ext' fun x => rfl }
    refine ⟨⟨⟨b, isBinaryBilimitOfTotal b (ext' fun x => ?_)⟩⟩⟩
    exact Prod.ext (add_zero x.1) (zero_add x.2)⟩
  have := hasFiniteProducts_of_has_binary_and_terminal (C := Ban 𝕜)
  exact HasFiniteBiproducts.of_hasFiniteProducts

theorem pullback_surj {P X Y Z : Ban 𝕜} (h' : P ⟶ X) (g' : P ⟶ Z) (g : X ⟶ Y) (h : Z ⟶ Y)
    (H : IsPullback h' g' g h) (hg : Function.Surjective (cl g)) :
    Function.Surjective (cl g') := by
  intro z
  obtain ⟨x, hx⟩ := hg (cl h z)
  have e : pt x ≫ g = pt z ≫ h := by rw [pt_comp, pt_comp, hx]
  refine ⟨cl (H.lift _ _ e) (1 : 𝕜), ?_⟩
  rw [← comp_app, H.lift_snd, pt_one]

theorem pushout_inj {X Y Z Q : Ban 𝕜} (f : X ⟶ Y) (h : X ⟶ Z) (h' : Y ⟶ Q) (f' : Z ⟶ Q)
    (H : IsPushout f h h' f') (hi : Function.Injective (cl f)) (hc : IsClosed (Set.range (cl f))) :
    Function.Injective (cl f') ∧ IsClosed (Set.range (cl f')) := by
  -- the relations `(f x, - h x)` form a closed subspace of `Y × Z`
  let r : X ⟶ mk (Y × Z) := hom (X := X) (Y := mk (Y × Z)) ((cl f).prod (-(cl h)))
  have hr : ∀ x, cl r x = (cl f x, - cl h x) := fun _ => rfl
  obtain ⟨K, hanti⟩ := (cl f).antilipschitz_of_injective_of_isClosed_range hi hc
  have hrc : IsClosed (Set.range (cl r)) := by
    refine AntilipschitzWith.isClosed_range (f := cl r) (K := K) ?_
      (cl r).uniformContinuous
    intro a b
    refine (hanti a b).trans ?_
    gcongr
    exact le_max_left _ _
  let q := cokerπ r
  let i : Y ⟶ mk (Y × Z) := hom (X := Y) (Y := mk (Y × Z)) (ContinuousLinearMap.inl 𝕜 Y Z)
  let j : Z ⟶ mk (Y × Z) := hom (X := Z) (Y := mk (Y × Z)) (ContinuousLinearMap.inr 𝕜 Y Z)
  have hq : ∀ p, cl q p = 0 ↔ ∃ x, cl r x = p := fun p => by
    rw [cokerπ_eq_zero, hrc.closure_eq]; rfl
  have hsq : f ≫ (i ≫ q) = h ≫ (j ≫ q) := by
    refine ext' fun x => ?_
    change cl q (cl f x, 0) = cl q (0, cl h x)
    rw [← sub_eq_zero, ← map_sub, hq]
    exact ⟨x, by rw [hr]; exact Prod.ext (sub_zero _).symm (zero_sub _).symm⟩
  let d : Q ⟶ coker r := H.desc _ _ hsq
  have hd1 : h' ≫ d = i ≫ q := H.inl_desc _ _ hsq
  have hd2 : f' ≫ d = j ≫ q := H.inr_desc _ _ hsq
  let s : mk (Y × Z) ⟶ Q := hom (X := mk (Y × Z)) (Y := Q) ((cl h').coprod (cl f'))
  have hs : ∀ y z, cl s (y, z) = cl h' y + cl f' z := fun _ _ => rfl
  have hrs : r ≫ s = 0 := ext' fun x => by
    rw [comp_app, hr, hs, map_neg, ← sub_eq_add_neg]
    exact sub_eq_zero.2 (app_eq H.w x)
  let e := cokerDesc r s hrs
  have hqe : q ≫ e = s := cokerπ_desc r s hrs
  have hde : d ≫ e = 𝟙 Q := by
    apply H.hom_ext
    · rw [← Category.assoc, hd1, Category.assoc, hqe, Category.comp_id]
      refine ext' fun y => ?_
      change cl s (y, 0) = _
      rw [hs, map_zero, add_zero]
    · rw [← Category.assoc, hd2, Category.assoc, hqe, Category.comp_id]
      refine ext' fun y => ?_
      change cl s (0, y) = _
      rw [hs, map_zero, zero_add]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    have h1 : cl q (0, z) = 0 := by
      have := app_eq hd2 z
      rw [comp_app, hz, map_zero] at this
      exact this.symm
    obtain ⟨x, hx⟩ := (hq _).1 h1
    rw [hr] at hx
    have hx1 : cl f x = 0 := congrArg Prod.fst hx
    have hx2 : - cl h x = z := congrArg Prod.snd hx
    have : x = 0 := hi (by rw [hx1, map_zero])
    rw [← hx2, this, map_zero, neg_zero]
  · -- in `Y × Z` the preimage of the image of `Z` is `range f × Z`
    have hqm : Topology.IsQuotientMap (cl q) :=
      ((cl q).isOpenMap (cokerπ_surj r)).isQuotientMap (cl q).continuous (cokerπ_surj r)
    have hcl : IsClosed (Set.range (cl (j ≫ q))) := by
      rw [← hqm.isClosed_preimage]
      have : cl q ⁻¹' Set.range (cl (j ≫ q)) = Prod.fst ⁻¹' Set.range (cl f) := by
        ext ⟨y, z⟩
        constructor
        · rintro ⟨z', hz'⟩
          have h2 : cl q (0, z') = cl q (y, z) := hz'
          rw [eq_comm, ← sub_eq_zero, ← map_sub, hq] at h2
          obtain ⟨x, hx⟩ := h2
          rw [hr] at hx
          exact ⟨x, (congrArg Prod.fst hx).trans (sub_zero y)⟩
        · rintro ⟨x, hx⟩
          have hx : cl f x = y := hx
          refine ⟨z + cl h x, ?_⟩
          change cl q (0, z + cl h x) = cl q (y, z)
          rw [eq_comm, ← sub_eq_zero, ← map_sub, hq]
          refine ⟨x, ?_⟩
          rw [hr, hx]
          exact Prod.ext (sub_zero y).symm (sub_add_cancel_left z (cl h x)).symm
      rw [this]
      exact hc.preimage continuous_fst
    have : Set.range (cl f') = cl d ⁻¹' Set.range (cl (j ≫ q)) := by
      ext p
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨z, (app_eq hd2 z).symm⟩
      · rintro ⟨z, hz⟩
        refine ⟨z, ?_⟩
        rw [← hd2] at hz
        have h3 := congrArg (cl e) hz
        have h4 : ∀ p, cl e (cl d p) = p := fun p => app_eq hde p
        rw [comp_app, h4, h4] at h3
        exact h3
    rw [this]
    exact hcl.preimage (cl d).continuous

theorem isQuasiAbelian : IsQuasiAbelian (Ban 𝕜) where
  finiteBiproducts := hasFiniteBiproducts
  kernels := hasKernels
  cokernels := hasCokernels
  pushout_kernel f h h' f' H hf := by
    rw [normalMono_iff] at hf ⊢
    exact pushout_inj f h h' f' H hf.1 hf.2
  pullback_cokernel h' g' g h H hg := by
    rw [normalEpi_iff] at hg ⊢
    exact pullback_surj h' g' g h H hg

open BoundedContinuousFunction in
/-- An injective operator whose range is not closed: multiplication by `1 / (n + 1)` on
bounded sequences. -/
theorem exists_not_closed : ∃ (X Y : Ban 𝕜) (T : X ⟶ Y),
    Function.Injective (cl T) ∧ ¬ IsClosed (Set.range (cl T)) := by
  let w : ℕ →ᵇ 𝕜 := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n => ((1 / ((n : ℝ) + 1) : ℝ) : 𝕜)) 1 (fun n => by
      rw [RCLike.norm_ofReal, abs_of_nonneg (by positivity), div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n])
  have hw : ∀ n, w n = ((1 / ((n : ℝ) + 1) : ℝ) : 𝕜) := fun _ => rfl
  let T : (ℕ →ᵇ 𝕜) →L[𝕜] (ℕ →ᵇ 𝕜) := ContinuousLinearMap.mul 𝕜 (ℕ →ᵇ 𝕜) w
  have hT : ∀ a n, T a n = w n * a n := fun _ _ => rfl
  have hi : Function.Injective T := by
    intro a b hab
    ext n
    have := DFunLike.congr_fun hab n
    rw [hT, hT] at this
    refine mul_left_cancel₀ ?_ this
    rw [hw]
    exact RCLike.ofReal_ne_zero.2 (by positivity)
  refine ⟨mk (ℕ →ᵇ 𝕜), mk (ℕ →ᵇ 𝕜), T, hi, fun hc => ?_⟩
  obtain ⟨K, hanti⟩ := T.antilipschitz_of_injective_of_isClosed_range hi hc
  obtain ⟨n, hn⟩ := exists_nat_gt (K : ℝ)
  let a : ℕ →ᵇ 𝕜 := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun m => if m = n then 1 else 0) 1 (fun m => by split_ifs <;> simp)
  have ha : ∀ m, a m = if m = n then 1 else 0 := fun _ => rfl
  have h1 : 1 ≤ ‖a‖ := by
    have := a.norm_coe_le_norm n
    rwa [ha, if_pos rfl, norm_one] at this
  have h2 : ‖T a‖ ≤ 1 / ((n : ℝ) + 1) := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun m => ?_
    rw [hT, ha]
    split_ifs with hm
    · rw [mul_one, hw, hm, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    · rw [mul_zero, norm_zero]; positivity
  have h3 : ‖a‖ ≤ K * ‖T a‖ := by
    have := hanti.le_mul_dist a 0
    rwa [map_zero, dist_zero_right, dist_zero_right] at this
  have h4 : (K : ℝ) * ‖T a‖ ≤ K * (1 / ((n : ℝ) + 1)) := by gcongr
  have h5 : (K : ℝ) * (1 / ((n : ℝ) + 1)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  linarith

theorem balanced_of_abelian (C : Type 1) [Category.{0} C] [Abelian C] : Balanced C :=
  inferInstance

theorem not_balanced : ¬ Balanced (Ban 𝕜) := by
  intro hb
  obtain ⟨X, Y, T, hi, hc⟩ := exists_not_closed (𝕜 := 𝕜)
  let t : X ⟶ ker (cokerπ T) := kerLift (cokerπ T) T (comp_cokerπ T)
  have ht : t ≫ kerι (cokerπ T) = T := kerLift_ι _ _ _
  have : Mono t := mono_of_inj t fun a b hab => hi (by
    rw [← ht, comp_app, comp_app, hab])
  have hrange : ∀ y : ker (cokerπ T), y ∈ closure (Set.range (cl t)) := by
    intro y
    have hy : cl (kerι (cokerπ T)) y ∈ closure (Set.range (cl T)) :=
      (cokerπ_eq_zero T _).1 y.2
    have hind : Topology.IsInducing (cl (kerι (cokerπ T))) := Topology.IsInducing.subtypeVal
    rw [hind.closure_eq_preimage_closure_image, ← Set.range_comp]
    exact hy
  have : Epi t := ⟨fun a b hab => ext' fun y => by
    have hcl : IsClosed {y | cl a y = cl b y} := isClosed_eq (cl a).continuous (cl b).continuous
    refine closure_minimal ?_ hcl (hrange y)
    rintro _ ⟨x, rfl⟩
    exact app_eq hab x⟩
  have : IsIso t := isIso_of_mono_of_epi t
  apply hc
  have : Set.range (cl T) = {y | cl (cokerπ T) y = 0} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact app_eq (comp_cokerπ T) x
    · intro hy
      refine ⟨cl (inv t) ⟨y, hy⟩, ?_⟩
      have h1 : inv t ≫ T = kerι (cokerπ T) := by rw [IsIso.inv_comp_eq, ht]
      exact app_eq h1 ⟨y, hy⟩
  rw [this]
  exact isClosed_eq (cl (cokerπ T)).continuous continuous_const

end OMA.P_mo_501516_c2

open OMA.P_mo_501516_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_501516_c2.main := by
  intro 𝕜 _
  refine ⟨fun X Y f => normalMono_iff f, fun X Y f => normalEpi_iff f, isQuasiAbelian, ⟨?_⟩⟩
  intro hA
  exact not_balanced (𝕜 := 𝕜) (balanced_of_abelian _)
