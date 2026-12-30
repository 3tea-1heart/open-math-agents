import OMAStatements.S_mo_433840_c2

namespace OMA.P_mo_433840_c2
open OMA.S_mo_433840_c2 CategoryTheory TensorProduct
universe u

section etale
variable {Ω A : Type u} [Field Ω] [IsSepClosed Ω] [CommRing A] [Algebra Ω A] [Module.Finite Ω A]
  [Algebra.FormallyEtale Ω A]

lemma unit_of (x : A) (h : ∀ ψ : A →ₐ[Ω] Ω, ψ x ≠ 0) : IsUnit x := by
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed Ω A
  have h1 : IsUnit (e x) := by
    rw [Pi.isUnit_iff]
    intro p
    exact isUnit_iff_ne_zero.2 (h ((Pi.evalAlgHom _ _ p).comp e.toAlgHom))
  have h2 := h1.map e.symm
  rwa [AlgEquiv.symm_apply_apply] at h2

lemma norm_surj [Nontrivial A] (a : Ωˣ) : ∃ x : Aˣ, Algebra.norm Ω x.1 = a := by
  classical
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed Ω A
  have : IsArtinianRing A := IsArtinianRing.of_finite Ω A
  have : Finite (PrimeSpectrum A) := inferInstance
  have := Fintype.ofFinite (PrimeSpectrum A)
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum A) := inferInstance
  let y : (PrimeSpectrum A → Ω)ˣ := MulEquiv.piUnits.symm (Pi.mulSingle p a)
  refine ⟨Units.map (e.symm : (PrimeSpectrum A → Ω) →* A) y, ?_⟩
  change Algebra.norm _ (e.symm y.1) = _
  rw [Algebra.norm_eq_of_algEquiv, Algebra.norm_eq_matrix_det (Pi.basisFun _ _)]
  have : Algebra.leftMulMatrix (Pi.basisFun Ω (PrimeSpectrum A)) y.1 = Matrix.diagonal y.1 := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [this, Matrix.det_diagonal, Finset.prod_eq_single p]
  · simp [y]
  · intro q _ hq
    simp [y, hq]
  · simp

end etale

section
variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]

lemma exists_lift [Normal K Ω] {F : Type u} [Field F] [Algebra K F]
    (φ₀ φ : F →ₐ[K] Ω) : ∃ τ : Ω ≃ₐ[K] Ω, ∀ x, τ (φ₀ x) = φ x := by
  letI : Algebra F Ω := φ₀.toRingHom.toAlgebra
  haveI : IsScalarTower K F Ω :=
    IsScalarTower.of_algebraMap_eq fun x => (φ₀.commutes x).symm
  refine ⟨AlgEquiv.ofBijective (φ.liftNormal Ω)
    (AlgHom.normal_bijective K _ _ _), fun x => ?_⟩
  exact φ.liftNormal_commutes Ω x

lemma exists_field {X : Type*} [Algebra.IsAlgebraic K Ω] {c : (Ω ≃ₐ[K] Ω) → X}
    (hc : IsLocallyConstant c) :
    ∃ E : IntermediateField K Ω, FiniteDimensional K E ∧
      ∀ τ : Ω ≃ₐ[K] Ω, (∀ x ∈ E, τ x = x) → c τ = c 1 := by
  have h := (hc.isOpen_fiber (c 1)).mem_nhds (show (1 : Ω ≃ₐ[K] Ω) ∈ {x | c x = c 1} from rfl)
  obtain ⟨E, hE, h⟩ := (krullTopology_mem_nhds_one_iff K Ω _).1 h
  exact ⟨E, hE, fun τ hτ => h ((IntermediateField.mem_fixingSubgroup_iff _ _).2 hτ)⟩

variable (L : Type u) [Field L] [Algebra K L]

/-- action on the ring -/
noncomputable def ac (σ : Ω ≃ₐ[K] Ω) : Ω ⊗[K] L →ₐ[K] Ω ⊗[K] L :=
  Algebra.TensorProduct.map (σ : Ω →ₐ[K] Ω) (AlgHom.id K L)

@[simp] lemma ac_tmul (σ : Ω ≃ₐ[K] Ω) (r : Ω) (l : L) : ac L σ (r ⊗ₜ l) = σ r ⊗ₜ l := by
  simp [ac]

lemma ac_mul (σ τ : Ω ≃ₐ[K] Ω) (x) : ac L (σ * τ) x = ac L σ (ac L τ x) := by
  induction x with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul r l => simp

lemma ac_one (x : Ω ⊗[K] L) : ac L 1 x = x := by
  induction x with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul r l => simp

lemma exists_field_fix [Algebra.IsAlgebraic K Ω] (x : Ω ⊗[K] L) :
    ∃ E : IntermediateField K Ω, FiniteDimensional K E ∧
      ∀ τ : Ω ≃ₐ[K] Ω, (∀ x ∈ E, τ x = x) → ac L τ x = x := by
  induction x with
  | zero => exact ⟨⊥, inferInstance, fun τ _ => map_zero _⟩
  | add y z hy hz =>
    obtain ⟨E, _, h⟩ := hy
    obtain ⟨F, _, h'⟩ := hz
    refine ⟨E ⊔ F, inferInstance, fun τ hτ => ?_⟩
    rw [map_add, h τ fun x hx => hτ x (le_sup_left (a := E) hx),
      h' τ fun x hx => hτ x (le_sup_right (b := F) hx)]
  | tmul r l =>
    refine ⟨IntermediateField.adjoin K {r}, IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral r), fun τ hτ => ?_⟩
    simp [hτ r (IntermediateField.mem_adjoin_simple_self K r)]

lemma fixed [IsGalois K Ω] (x : Ω ⊗[K] L) (h : ∀ σ : Ω ≃ₐ[K] Ω, ac L σ x = x) :
    ∃ l : L, x = 1 ⊗ₜ l := by
  let b := Module.Free.chooseBasis K L
  let B := Algebra.TensorProduct.basis Ω b
  have hB : ∀ (σ : Ω ≃ₐ[K] Ω) y i, B.repr (ac L σ y) i = σ (B.repr y i) := by
    intro σ y i
    induction y with
    | zero => simp
    | add y z hy hz => simp only [map_add, Finsupp.add_apply, hy, hz]
    | tmul r l => simp [B, Algebra.TensorProduct.basis_repr_tmul]
  have hk : ∀ i, ∃ k : K, algebraMap K Ω k = B.repr x i := fun i =>
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ => by rw [← hB, h]
  choose k hk using hk
  refine ⟨∑ i ∈ (B.repr x).support, k i • b i, ?_⟩
  conv_lhs => rw [← B.linearCombination_repr x]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hk, Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', ← TensorProduct.smul_tmul,
    Algebra.smul_def, Algebra.smul_def, Algebra.algebraMap_self_apply]

variable [FiniteDimensional K L]

lemma norm_ac (σ : Ω ≃ₐ[K] Ω) (x : Ω ⊗[K] L) :
    Algebra.norm Ω (ac L σ x) = σ (Algebra.norm Ω x) := by
  let b := Module.finBasis K L
  let B := Algebra.TensorProduct.basis Ω b
  rw [Algebra.norm_eq_matrix_det B, Algebra.norm_eq_matrix_det B]
  change _ = (σ : Ω →ₐ[K] Ω) _
  rw [AlgHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul]
  induction x with
  | zero => simp
  | add y z hy hz => simp only [map_add, add_mul, Finsupp.add_apply, hy, hz]
  | tmul r l => simp [B, Algebra.TensorProduct.basis_repr_tmul]

lemma norm_one_tmul (l : L) :
    Algebra.norm Ω ((1 : Ω) ⊗ₜ[K] l) = algebraMap K _ (Algebra.norm K l) := by
  let b := Module.finBasis K L
  let B := Algebra.TensorProduct.basis Ω b
  rw [Algebra.norm_eq_matrix_det B, Algebra.norm_eq_matrix_det b, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul]
  simp [B, Algebra.TensorProduct.basis_repr_tmul, Algebra.smul_def]

/-- action on units -/
noncomputable def ua (σ : Ω ≃ₐ[K] Ω) : (Ω ⊗[K] L)ˣ →* (Ω ⊗[K] L)ˣ :=
  Units.map (ac L σ : Ω ⊗[K] L →* Ω ⊗[K] L)

lemma ua_val (σ : Ω ≃ₐ[K] Ω) (x : (Ω ⊗[K] L)ˣ) : (ua L σ x).1 = ac L σ x.1 := rfl

variable [Algebra.IsSeparable K L] [IsSepClosed Ω] [IsGalois K Ω]

instance etI : Algebra.FormallyEtale Ω (Ω ⊗[K] L) := by
  haveI : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  infer_instance

lemma h90 (c : (Ω ≃ₐ[K] Ω) → (Ω ⊗[K] L)ˣ) (hl : IsLocallyConstant c)
    (hm : ∀ σ τ, c (σ * τ) = c σ * ua L σ (c τ)) :
    ∃ b : (Ω ⊗[K] L)ˣ, ∀ σ, c σ = ua L σ b / b := by
  classical
  let v : (Ω ≃ₐ[K] Ω) → Ω ⊗[K] L := fun σ => (c σ).1
  have hv : ∀ σ τ, v (σ * τ) = v σ * ac L σ (v τ) := fun σ τ => congrArg Units.val (hm σ τ)
  have hu : ∀ σ, IsUnit (v σ) := fun σ => (c σ).isUnit
  have h1 : v 1 = 1 := by
    have h := hv 1 1
    rw [mul_one, ac_one] at h
    exact (hu 1).mul_left_cancel (by rw [← h, mul_one])
  obtain ⟨E, _, hE⟩ := exists_field hl
  have hE' : ∀ σ σ' : Ω ≃ₐ[K] Ω, (∀ x : E, σ x = σ' x) → v σ' = v σ := by
    intro σ σ' h
    have h2 : c (σ⁻¹ * σ') = c 1 := hE _ fun x hx => by
      rw [AlgEquiv.mul_apply, ← h ⟨x, hx⟩]
      exact σ.symm_apply_apply x
    have h3 : v (σ⁻¹ * σ') = 1 := (congrArg Units.val h2).trans h1
    have h4 := hv σ (σ⁻¹ * σ')
    rwa [mul_inv_cancel_left, h3, map_one, mul_one] at h4
  have hs : ∀ f : E →ₐ[K] Ω, ∃ τ : Ω ≃ₐ[K] Ω, ∀ x : E, τ x = f x :=
    fun f => exists_lift E.val f
  choose s hs using hs
  let b : E → Ω ⊗[K] L := fun e => ∑ f, v (s f) * (f e ⊗ₜ 1)
  have hb : ∀ τ e, v τ * ac L τ (b e) = b e := by
    intro τ e
    simp only [b, map_sum, Finset.mul_sum, map_mul]
    refine Fintype.sum_equiv (AlgEquiv.arrowCongr AlgEquiv.refl τ) _ _ fun f => ?_
    rw [← mul_assoc, ← hv, hE' (τ * s f) (s (AlgEquiv.arrowCongr AlgEquiv.refl τ f))]
    · simp [AlgEquiv.arrowCongr]
    · intro x
      rw [hs, AlgEquiv.mul_apply, hs]
      simp [AlgEquiv.arrowCongr]
  let φ₀ : L →ₐ[K] Ω := IsSepClosed.lift
  let P : (Ω ⊗[K] L →ₐ[Ω] Ω) :=
    Algebra.TensorProduct.lift (AlgHom.id _ _) φ₀ fun _ _ => Commute.all _ _
  have hPt : ∀ r l, P (r ⊗ₜ l) = r * φ₀ l := fun r l => by simp [P]
  have hex : ∃ e, P (b e) ≠ 0 := by
    by_contra! h
    have hli := linearIndependent_algHom_toLinearMap K E Ω
    rw [Fintype.linearIndependent_iff] at hli
    have h0 := hli (fun f => P (v (s f))) (by
      ext e
      have := h e
      simp only [b, map_sum, map_mul, hPt, map_one, mul_one] at this
      simpa using this) E.val
    exact ((hu (s E.val)).map P).ne_zero h0
  obtain ⟨e, he⟩ := hex
  have hbu : IsUnit (b e) := by
    refine unit_of (Ω := Ω) _ fun ψ => ?_
    let φ : L →ₐ[K] Ω :=
      (ψ.restrictScalars K).comp Algebra.TensorProduct.includeRight
    obtain ⟨τ, hτ⟩ := exists_lift φ₀ φ
    have hP : ∀ x, ψ (ac L τ x) = τ (P x) := by
      intro x
      induction x with
      | zero => simp
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul r l =>
        have : (τ r ⊗ₜ[K] l : Ω ⊗[K] L) = τ r • (1 ⊗ₜ l) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have h2 : ψ (1 ⊗ₜ l) = φ l := rfl
        rw [ac_tmul, this, map_smul, h2, hPt, map_mul, hτ, smul_eq_mul]
    rw [← hb τ e, map_mul, hP]
    exact mul_ne_zero ((hu τ).map ψ).ne_zero ((map_ne_zero τ).2 he)
  obtain ⟨u, hu'⟩ := hbu
  refine ⟨u⁻¹, fun σ => ?_⟩
  have h5 : c σ * ua L σ u = u := Units.ext (by
    have := hb σ e
    rw [← hu'] at this
    exact this)
  rw [map_inv, eq_mul_inv_of_mul_eq h5, div_inv_eq_mul, mul_comm]

omit [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsSepClosed Ω] in
lemma loc (b : (Ω ⊗[K] L)ˣ) :
    IsLocallyConstant fun σ : Ω ≃ₐ[K] Ω => ua L σ b / b := by
  rw [IsLocallyConstant.iff_exists_open]
  intro σ
  obtain ⟨E, _, hE⟩ := exists_field_fix L b.1
  refine ⟨(fun τ => σ⁻¹ * τ) ⁻¹' (E.fixingSubgroup : Set (Ω ≃ₐ[K] Ω)),
    (E.fixingSubgroup_isOpen).preimage (continuous_const_mul σ⁻¹), ?_, fun τ hτ => ?_⟩
  · simp
  · have h : ac L (σ⁻¹ * τ) b.1 = b.1 :=
      hE _ fun x hx => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ x hx
    have h2 : ac L τ b.1 = ac L σ b.1 := by
      conv_rhs => rw [← h, ← ac_mul, mul_inv_cancel_left]
    have h3 : ua L τ b = ua L σ b := Units.ext h2
    change ua L τ b / b = ua L σ b / b
    rw [h3]

end

/-- the group of units of the tensor product -/
noncomputable abbrev ucg (K Ω L : Type u) [Field K] [Field Ω] [Algebra K Ω] [Field L] [Algebra K L] :
    CommGroup (Ω ⊗[K] L)ˣ := inferInstance

lemma nz {K Ω L : Type u} [Field K] [Field Ω] [Algebra K Ω] [Field L] [Algebra K L]
    (b : (Ω ⊗[K] L)ˣ) : Algebra.norm Ω b.1 ≠ 0 := (b.isUnit.map (Algebra.norm Ω)).ne_zero

lemma nz' {K Ω L : Type u} [Field K] [Field Ω] [Algebra K Ω] [Field L] [Algebra K L]
    (b : (Ω ⊗[K] L)ˣ) : b.1 ≠ 0 := b.ne_zero

theorem abs {K : Type u} [Field K] {G : CommAlgCat.{u} K ⥤ CommGrpCat.{u}}
    {R V X Y : Type u} [CommGroup R] [CommGroup V] [CommGroup X] [CommGroup Y]
    (ρ : Gal K → R →* R) (ι : Pts K G →* R) (N : R →* V) (j : X →* V) (m : Y →* R) (n : Y →* X)
    (hι : Function.Injective ι) (hιρ : ∀ σ x, ι (act K G σ x) = ρ σ (ι x))
    (hker : ∀ r, N r = 1 ↔ ∃ x, ι x = r)
    (hj : Function.Injective j) (hN : Function.Surjective N)
    (hfix : ∀ b, (∀ σ, N (ρ σ b) = N b) → ∃ a, j a = N b)
    (hfix' : ∀ b a, N b = j a → ∀ σ, N (ρ σ b) = N b)
    (hmul : ∀ σ τ r, ρ (σ * τ) r = ρ σ (ρ τ r))
    (hloc : ∀ b, IsLocallyConstant fun σ => ρ σ b / b)
    (h90 : ∀ c : Gal K → R, IsLocallyConstant c → (∀ σ τ, c (σ * τ) = c σ * ρ σ (c τ)) →
      ∃ b, ∀ σ, c σ = ρ σ b / b)
    (hm : ∀ l σ, ρ σ (m l) = m l) (hm' : ∀ b, (∀ σ, ρ σ b = b) → ∃ l, m l = b)
    (hn : ∀ l, N (m l) = j (n l)) :
    Nonempty (H1 K G ≃* X ⧸ n.range) := by
  let PP : Subgroup (R × X) :=
    (N.comp (MonoidHom.fst R X)).eqLocus (j.comp (MonoidHom.snd R X))
  have hPP : ∀ p : PP, N p.1.1 = j p.1.2 := fun p => p.2
  have hd : ∀ (p : PP) σ, ∃ x, ι x = ρ σ p.1.1 / p.1.1 := fun p σ => by
    rw [← hker, map_div, hfix' _ _ (hPP p), div_self']
  choose d hd using hd
  let del : PP →* Z1 K G :=
    { toFun := fun p => ⟨d p, by
        refine ⟨?_, fun σ τ => hι ?_⟩
        · have := hloc p.1.1
          rw [IsLocallyConstant.iff_exists_open] at this ⊢
          intro σ
          obtain ⟨U, h1, h2, h3⟩ := this σ
          exact ⟨U, h1, h2, fun τ hτ => hι (by rw [hd, hd]; exact h3 τ hτ)⟩
        · rw [map_mul, hιρ, hd, hd, hd, hmul, map_div, mul_comm, div_mul_div_cancel]⟩
      map_one' := Subtype.ext (funext fun σ => hι (by
        change ι (d 1 σ) = ι 1
        rw [hd, map_one]
        change ρ σ 1 / 1 = 1
        rw [map_one, div_one]))
      map_mul' := fun p q => Subtype.ext (funext fun σ => hι (by
        change ι (d (p * q) σ) = ι (d p σ * d q σ)
        rw [map_mul, hd, hd, hd]
        change ρ σ (p.1.1 * q.1.1) / (p.1.1 * q.1.1) = _
        rw [map_mul, mul_div_mul_comm])) }
  have hdel : ∀ p σ, ι ((del p).1 σ) = ρ σ p.1.1 / p.1.1 := hd
  let f1 : PP →* H1 K G := (QuotientGroup.mk' _).comp del
  let f2 : PP →* X ⧸ n.range := (QuotientGroup.mk' _).comp ((MonoidHom.snd _ _).comp PP.subtype)
  have s2 : Function.Surjective f2 := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, hx⟩ := hN (j a)
    exact ⟨⟨(x, a), hx⟩, rfl⟩
  have s1 : Function.Surjective f1 := by
    intro q
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨b, hb⟩ := h90 (fun σ => ι (c.1 σ)) (c.2.1.comp ι)
      (fun σ τ => by rw [c.2.2 σ τ, map_mul, hιρ])
    obtain ⟨a, ha⟩ := hfix b fun σ => by
      have h1 : N (ι (c.1 σ)) = 1 := (hker _).2 ⟨_, rfl⟩
      rw [hb σ, map_div, div_eq_one] at h1
      exact h1
    refine ⟨⟨(b, a), ha.symm⟩, congrArg (QuotientGroup.mk' (B1 K G)) ?_⟩
    exact Subtype.ext (funext fun σ => hι ((hdel _ σ).trans (hb σ).symm))
  have hk : f1.ker = f2.ker := by
    ext p
    have e1 : p ∈ f1.ker ↔ del p ∈ B1 K G := QuotientGroup.eq_one_iff _
    have e2 : p ∈ f2.ker ↔ p.1.2 ∈ n.range := QuotientGroup.eq_one_iff _
    rw [e1, e2]
    constructor
    · rintro ⟨t, ht⟩
      have ht' : ∀ σ, ρ σ p.1.1 / p.1.1 = ρ σ (ι t) / ι t := fun σ => by
        rw [← hdel, ht, map_div, hιρ]
      obtain ⟨l, hl⟩ := hm' (p.1.1 / ι t) fun σ => by
        rw [map_div, div_eq_div_iff_div_eq_div, ht']
      refine ⟨l, hj ?_⟩
      rw [← hn, hl, map_div, (hker _).2 ⟨t, rfl⟩, div_one, hPP]
    · rintro ⟨l, hl⟩
      obtain ⟨t, ht⟩ := (hker (p.1.1 / m l)).1 (by rw [map_div, hn, hl, hPP, div_self'])
      refine ⟨t, fun σ => hι ?_⟩
      rw [hdel, map_div, hιρ, ht, map_div, hm, div_div_div_cancel_right]
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective _ s1).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hk).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ s2))⟩

section
variable {K : Type u} [Field K] (L : Type u) [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

theorem partA : Subsingleton (H1 K (resGm K L)) := by
  rw [QuotientGroup.subsingleton_iff, eq_top_iff]
  rintro ⟨c, hc⟩ -
  exact h90 (Ω := SeparableClosure K) L c hc.1 hc.2

theorem partB :
    Nonempty (H1 K (normOne K L) ≃* Kˣ ⧸ (Units.map (Algebra.norm K : L →* K)).range) := by
  letI := ucg K (SeparableClosure K) L
  refine abs (K := K) (G := normOne K L) (R := ((SeparableClosure K) ⊗[K] L)ˣ) (V := (SeparableClosure K)ˣ) (X := Kˣ) (Y := Lˣ)
    (fun σ => ua L σ) (Subgroup.subtype (Nm K L (CommAlgCat.of K (SeparableClosure K))).ker)
    (Nm K L (CommAlgCat.of K (SeparableClosure K))) (Units.map (algebraMap K (SeparableClosure K)).toMonoidHom)
    (Units.map (Algebra.TensorProduct.includeRight : L →ₐ[K] (SeparableClosure K) ⊗[K] L).toRingHom.toMonoidHom)
    (Units.map (Algebra.norm K : L →* K))
    Subtype.val_injective (fun σ x => rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro r
    exact ⟨fun h => ⟨⟨r, h⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩
  · exact Units.map_injective (algebraMap K (SeparableClosure K)).injective
  · intro a
    obtain ⟨x, hx⟩ := norm_surj (Ω := SeparableClosure K) (A := (SeparableClosure K) ⊗[K] L) a
    exact ⟨x, Units.ext hx⟩
  · intro b hb
    have hf : ∀ σ : Gal K, σ (Algebra.norm (SeparableClosure K) b.1) = Algebra.norm (SeparableClosure K) b.1 := fun σ => by
      rw [← norm_ac]
      exact congrArg Units.val (hb σ)
    obtain ⟨k, hk⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 hf
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [map_zero] at hk
      exact nz b hk.symm
    exact ⟨Units.mk0 k hk0, Units.ext hk⟩
  · intro b a h σ
    have h' : Algebra.norm (SeparableClosure K) b.1 = algebraMap K (SeparableClosure K) a.1 := congrArg Units.val h
    refine Units.ext ((norm_ac L σ b.1).trans ?_)
    change σ (Algebra.norm (SeparableClosure K) b.1) = Algebra.norm (SeparableClosure K) b.1
    rw [h', AlgEquiv.commutes]
  · intro σ τ r
    exact Units.ext (ac_mul L σ τ _)
  · exact fun b => loc L b
  · exact fun c h1 h2 => h90 L c h1 h2
  · intro l σ
    refine Units.ext ?_
    change ac L σ (1 ⊗ₜ l.1) = 1 ⊗ₜ l.1
    rw [ac_tmul, map_one]
  · intro b hb
    obtain ⟨l, hl⟩ := fixed L b.1 fun σ => congrArg Units.val (hb σ)
    have hl0 : l ≠ 0 := by
      rintro rfl
      rw [TensorProduct.tmul_zero] at hl
      exact nz' b hl
    exact ⟨Units.mk0 l hl0, Units.ext hl.symm⟩
  · intro l
    exact Units.ext (norm_one_tmul L l.1)

end

theorem partC : Nat.card (H1 ℝ (normOne ℝ ℂ)) = 2 := by
  obtain ⟨e⟩ := partB (K := ℝ) ℂ
  rw [Nat.card_congr e.toEquiv]
  change Subgroup.index _ = 2
  have key : ∀ b : ℝˣ, b ∈ (Units.map (Algebra.norm ℝ : ℂ →* ℝ)).range ↔ 0 < b.1 := by
    intro b
    constructor
    · rintro ⟨z, rfl⟩
      change 0 < Algebra.norm ℝ z.1
      rw [Algebra.norm_complex_apply]
      exact Complex.normSq_pos.2 z.ne_zero
    · intro h
      refine ⟨Units.mk0 ((Real.sqrt b.1 : ℝ) : ℂ) ?_, Units.ext ?_⟩
      · exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 h).ne'
      · change Algebra.norm ℝ ((Real.sqrt b.1 : ℝ) : ℂ) = b.1
        rw [Algebra.norm_complex_apply, Complex.normSq_ofReal, Real.mul_self_sqrt h.le]
  rw [Subgroup.index_eq_two_iff]
  refine ⟨-1, fun b => ?_⟩
  rw [key, key]
  have hb := b.ne_zero
  have : (b * -1).1 = -b.1 := by simp
  rw [this]
  rcases lt_or_gt_of_ne hb with h | h
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨h, by linarith⟩

end OMA.P_mo_433840_c2

theorem OMA.solution : type_of% @OMA.S_mo_433840_c2.main :=
  ⟨fun K L _ _ _ _ _ => ⟨OMA.P_mo_433840_c2.partA L, OMA.P_mo_433840_c2.partB L⟩,
    OMA.P_mo_433840_c2.partC⟩
