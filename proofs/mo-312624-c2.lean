import OMAStatements.S_mo_312624_c2

open Matrix OMA.S_mo_312624_c2

namespace OMA.P_mo_312624_c2

lemma inner {R : Type*} [CommRing R] [IsLocalRing R] {N : ℕ}
    (φ : Matrix (Fin N) (Fin N) R →ₗ[R] Matrix (Fin N) (Fin N) R) (h1 : φ 1 = 1)
    (hm : ∀ A B, φ (A * B) = φ A * φ B) :
    ∃ U : GL (Fin N) R, ∀ A, φ A * U = U * A := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨1, fun A => Subsingleton.elim _ _⟩
  let z : Fin N := ⟨0, hN⟩
  let F : Fin N → Fin N → Matrix (Fin N) (Fin N) R := fun i j => φ (single i j 1)
  have hF : ∀ i j k l, F i j * F k l = if j = k then F i l else 0 := by
    intro i j k l
    simp only [F]
    rw [← hm]
    split_ifs with h
    · subst h; simp
    · rw [single_mul_single_of_ne _ _ _ _ h, map_zero]
  have hex : ∃ p q, IsUnit (F z z p q) := by
    by_contra hcon
    push Not at hcon
    have hs : (1 : Matrix (Fin N) (Fin N) R) = ∑ i, F i z * F z z * F z i := by
      rw [← h1, ← sum_single_one, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hF, if_pos rfl, hF, if_pos rfl]
    have h2 := congrFun (congrFun hs z) z
    rw [one_apply_eq, Matrix.sum_apply] at h2
    have h3 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
      rw [h2]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [mul_apply]
      refine Ideal.sum_mem _ fun q _ => Ideal.mul_mem_right _ _ ?_
      rw [mul_apply]
      exact Ideal.sum_mem _ fun p _ => Ideal.mul_mem_left _ _
        ((IsLocalRing.mem_maximalIdeal _).2 (hcon p q))
    exact (IsLocalRing.mem_maximalIdeal _).1 h3 isUnit_one
  obtain ⟨p, q, u, hu⟩ := hex
  let U : Matrix (Fin N) (Fin N) R := of fun x i => F i z x q
  let W : Matrix (Fin N) (Fin N) R := of fun i x => (↑u⁻¹ : R) * F z i p x
  have hWU : W * U = 1 := by
    ext i j
    have := congrFun (congrFun (hF z i j z) p) q
    simp only [mul_apply, U, W, of_apply, mul_assoc, ← Finset.mul_sum] at this ⊢
    rw [this]
    by_cases h : i = j
    · subst h; simp [← hu]
    · simp [h]
  refine ⟨⟨U, W, mul_eq_one_comm.1 hWU, hWU⟩, fun A => ?_⟩
  ext x i
  have hA : φ A * F i z = ∑ k, A k i • F k z := by
    simp only [F]
    rw [← hm]
    simp only [← map_smul, ← map_sum]
    congr 1
    ext a b
    simp [Matrix.sum_apply, mul_apply, single_apply, ite_and]
  have := congrFun (congrFun hA x) q
  simp only [mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at this
  simp only [mul_apply, U, of_apply]
  rw [this]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- coordinates -/
def P {R G : Type*} {N : ℕ} (r : G → Matrix (Fin N) (Fin N) R) (g : Fin N × Fin N → G) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) R := of fun i k => r (g i) k.1 k.2

lemma gram {R G : Type*} [CommRing R] {N : ℕ} (r : G → Matrix (Fin N) (Fin N) R)
    (g : Fin N × Fin N → G) :
    (of fun i j => (r (g i) * r (g j)).trace) =
      P r g * ((P r g).submatrix (Equiv.refl _) (Equiv.prodComm _ _))ᵀ := by
  ext i j
  simp [P, mul_apply, trace, Fintype.sum_prod_type]

lemma core {R G : Type*} [CommRing R] [IsLocalRing R] [Monoid G] {N : ℕ}
    (r s : G →* Matrix (Fin N) (Fin N) R) (ht : ∀ g, (r g).trace = (s g).trace)
    (g : Fin N × Fin N → G) (hg : IsUnit (P r g)) :
    ∃ U : GL (Fin N) R, ∀ x, s x * U = U * r x := by
  have hs : IsUnit (P s g) := by
    have e : (of fun i j => (r (g i) * r (g j)).trace) =
        (of fun i j => (s (g i) * s (g j)).trace) := by
      ext i j; simp only [of_apply, ← map_mul, ht]
    rw [gram r, gram s] at e
    have h1 : IsUnit (P r g * ((P r g).submatrix (Equiv.refl _) (Equiv.prodComm _ _))ᵀ) :=
      hg.mul (by rw [isUnit_transpose, isUnit_submatrix_equiv]; exact hg)
    rw [e, isUnit_iff_isUnit_det, det_mul] at h1
    rw [isUnit_iff_isUnit_det]
    exact isUnit_of_mul_isUnit_left h1
  have hinj : ∀ D : Matrix (Fin N) (Fin N) R, (∀ j, (D * s (g j)).trace = 0) → D = 0 := by
    intro D hD
    have h0 : P s g *ᵥ (fun k => D k.2 k.1) = 0 := by
      ext j
      rw [Pi.zero_apply, ← hD j, trace_mul_comm]
      simp [P, mulVec, dotProduct, trace, mul_apply, Fintype.sum_prod_type]
    have := mulVec_injective_of_isUnit hs (h0.trans (mulVec_zero _).symm)
    ext a b
    exact congrFun this (b, a)
  obtain ⟨Q, hPQ, hQP⟩ := isUnit_iff_exists.1 hg
  let c : Matrix (Fin N) (Fin N) R → Fin N × Fin N → R := fun A i => ∑ k, A k.1 k.2 * Q k i
  have hc : ∀ A, A = ∑ i, c A i • r (g i) := by
    intro A
    ext a b
    have h : ∀ k, ∑ i, Q k i * r (g i) a b = if k = (a, b) then 1 else 0 := by
      intro k
      have := congrFun (congrFun hQP k) (a, b)
      simpa [mul_apply, P, one_apply] using this
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, c, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, h]
    simp
  let φ : Matrix (Fin N) (Fin N) R →ₗ[R] Matrix (Fin N) (Fin N) R :=
    { toFun := fun A => ∑ i, c A i • s (g i)
      map_add' := fun A B => by
        simp only [c, Matrix.add_apply, add_mul, Finset.sum_add_distrib, add_smul]
      map_smul' := fun t A => by
        simp only [c, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_smul,
          ← Finset.smul_sum, RingHom.id_apply] }
  have hφ : ∀ x, φ (r x) = s x := by
    intro x
    refine sub_eq_zero.1 (hinj _ fun j => ?_)
    have h1 : (r x * r (g j)).trace = ∑ i, c (r x) i * (r (g i) * r (g j)).trace := by
      conv_lhs => rw [hc (r x)]
      simp [Finset.sum_mul, trace_sum]
    simp only [← map_mul, ht] at h1
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, sub_mul, trace_sub, Finset.sum_mul, trace_sum,
      smul_mul_assoc, trace_smul, smul_eq_mul, ← map_mul, h1, sub_self]
  have hφ1 : φ 1 = 1 := by have := hφ 1; rwa [map_one r, map_one s] at this
  have hφm : ∀ A B, φ (A * B) = φ A * φ B := by
    intro A B
    rw [hc A, hc B]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul,
      ← map_mul, hφ]
  obtain ⟨U, hU⟩ := inner φ hφ1 hφm
  exact ⟨U, fun x => by rw [← hφ, hU]⟩
end OMA.P_mo_312624_c2
namespace OMA.P_mo_312624_c2

lemma burnside {K G : Type*} [Field K] [IsAlgClosed K] [Group G] {N : ℕ}
    (ρ : Representation K G (Fin N → K)) (h : ρ.IsIrreducible) :
    Submodule.span K (Set.range fun g => LinearMap.toMatrix' (ρ g)) = ⊤ := by
  have hsp : Submodule.span K (Set.range fun g => ρ g) = ⊤ := by
    rw [eq_top_iff]
    rintro f -
    have := h
    have : IsSimpleModule (MonoidAlgebra K G) ρ.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule ρ).1 h
    have : FiniteDimensional K ρ.asModule := inferInstanceAs (FiniteDimensional K (Fin N → K))
    have hb := IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed (A := MonoidAlgebra K G)
      (V := ρ.asModule) K
    let E := Module.End (MonoidAlgebra K G) ρ.asModule
    have : Module.Finite E ρ.asModule := Module.Finite.of_restrictScalars_finite K E ρ.asModule
    let f' : ρ.asModule →ₗ[K] ρ.asModule := f
    let F : Module.End E ρ.asModule :=
      { toFun := f'
        map_add' := f'.map_add
        map_smul' := fun e v => by
          obtain ⟨c, rfl⟩ := hb.2 e
          exact f'.map_smul c v }
    obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective
      (R := MonoidAlgebra K G) (M := ρ.asModule) F
    have hf : f = ρ.asAlgebraHom a := by
      refine LinearMap.ext fun v => ?_
      exact (congrArg (fun T : Module.End E ρ.asModule => T v) ha).symm
    rw [hf]
    clear ha hf
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | single g c => 
      rw [Representation.asAlgebraHom_single]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  have := congrArg (Submodule.map (LinearMap.toMatrix' : _ ≃ₗ[K] Matrix (Fin N) (Fin N) K).toLinearMap) hsp
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range] at this
  exact this

lemma pick {K G : Type*} [Field K] {N : ℕ} (v : G → Matrix (Fin N) (Fin N) K)
    (h : Submodule.span K (Set.range v) = ⊤) :
    ∃ g : Fin N × Fin N → G, IsUnit (of fun i k => v (g i) k.1 k.2 :
      Matrix (Fin N × Fin N) (Fin N × Fin N) K) := by
  obtain ⟨κ, a, -, hs, hl⟩ := exists_linearIndependent' K v
  let b := Module.Basis.mk hl (by rw [hs, h])
  let e := (Matrix.stdBasis K (Fin N) (Fin N)).indexEquiv b
  refine ⟨a ∘ e, ?_⟩
  let L : Matrix (Fin N) (Fin N) K ≃ₗ[K] (Fin N × Fin N → K) := (Matrix.stdBasis K (Fin N) (Fin N)).equivFun
  have hl2 : LinearIndependent K (fun i => L (v (a (e i)))) :=
    (hl.comp e e.injective).map' L.toLinearMap L.ker
  have : (of fun i k => v ((a ∘ e) i) k.1 k.2 : Matrix (Fin N × Fin N) (Fin N × Fin N) K).row =
      (fun i => L (v (a (e i)))) := by
    ext i k
    simp [L, Matrix.row, Matrix.stdBasis]
  rw [← linearIndependent_rows_iff_isUnit, this]
  exact hl2
end OMA.P_mo_312624_c2
namespace OMA.P_mo_312624_c2

/-- the matrix-valued monoid hom after a change of rings -/
noncomputable def mat {ℓ N : ℕ} [Fact ℓ.Prime] {R : Type*} [CommRing R] (f : ℤ_[ℓ] →+* R)
    (ρ : GaloisRep ℓ N) : Field.absoluteGaloisGroup ℚ →* Matrix (Fin N) (Fin N) R where
  toFun g := (ρ g : Matrix (Fin N) (Fin N) ℤ_[ℓ]).map f
  map_one' := by simp
  map_mul' g h := by rw [map_mul, Units.val_mul, Matrix.map_mul]

lemma exists_good {ℓ N : ℕ} [Fact ℓ.Prime] (ρ : GaloisRep ℓ N)
    (h : ResiduallyAbsolutelyIrreducible ρ) :
    ∃ g : Fin N × Fin N → Field.absoluteGaloisGroup ℚ,
      IsUnit (P (fun x => (ρ x : Matrix (Fin N) (Fin N) ℤ_[ℓ])) g).det := by
  let f := (algebraMap (ZMod ℓ) (AlgebraicClosure (ZMod ℓ))).comp (PadicInt.toZMod (p := ℓ))
  have h1 := burnside _ h
  have h2 : (fun g => LinearMap.toMatrix' (geometricReduction ρ g)) = fun g => mat f ρ g := by
    funext g
    exact LinearMap.toMatrix'_toLin' _
  rw [h2] at h1
  obtain ⟨g, hg⟩ := pick _ h1
  refine ⟨g, ?_⟩
  have h3 : (of fun i k => mat f ρ (g i) k.1 k.2 :
      Matrix (Fin N × Fin N) (Fin N × Fin N) (AlgebraicClosure (ZMod ℓ))) =
      f.mapMatrix (P (fun x => (ρ x : Matrix (Fin N) (Fin N) ℤ_[ℓ])) g) := rfl
  rw [h3, isUnit_iff_isUnit_det, ← RingHom.map_det] at hg
  by_contra hcon
  have h4 : (P (fun x => (ρ x : Matrix (Fin N) (Fin N) ℤ_[ℓ])) g).det ∈
      RingHom.ker (PadicInt.toZMod (p := ℓ)) := by
    rw [PadicInt.ker_toZMod]
    exact (IsLocalRing.mem_maximalIdeal _).2 hcon
  apply hg.ne_zero
  rw [RingHom.comp_apply, (RingHom.mem_ker).1 h4, map_zero]

lemma coreF {ℓ N : ℕ} [Fact ℓ.Prime] {R : Type*} [CommRing R] [IsLocalRing R]
    (f : ℤ_[ℓ] →+* R) (ρ₁ ρ₂ : GaloisRep ℓ N) (h : ResiduallyAbsolutelyIrreducible ρ₁)
    (ht : ∀ g, f (ρ₁ g : Matrix (Fin N) (Fin N) ℤ_[ℓ]).trace =
      f (ρ₂ g : Matrix (Fin N) (Fin N) ℤ_[ℓ]).trace) :
    ∃ U : GL (Fin N) R, ∀ x, mat f ρ₁ x * U = U * mat f ρ₂ x := by
  obtain ⟨g, hg⟩ := exists_good ρ₁ h
  have hu : IsUnit (P (mat f ρ₁) g) := by
    have h3 : P (mat f ρ₁) g =
      f.mapMatrix (P (fun x => (ρ₁ x : Matrix (Fin N) (Fin N) ℤ_[ℓ])) g) := rfl
    rw [h3, isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hg.map f
  obtain ⟨U, hU⟩ := core (mat f ρ₁) (mat f ρ₂) (fun x => by
    have e : ∀ ρ : GaloisRep ℓ N, (mat f ρ x).trace =
        f (ρ x : Matrix (Fin N) (Fin N) ℤ_[ℓ]).trace := fun ρ => by
      simp [mat, trace, map_sum]
    rw [e, e, ht]) g hu
  refine ⟨U⁻¹, fun x => ?_⟩
  have h5 : (U : Matrix (Fin N) (Fin N) R) * ((U⁻¹ : GL (Fin N) R) : Matrix _ _ R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h6 : ((U⁻¹ : GL (Fin N) R) : Matrix _ _ R) * (U : Matrix (Fin N) (Fin N) R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc mat f ρ₁ x * ((U⁻¹ : GL (Fin N) R) : Matrix _ _ R)
      = ((U⁻¹ : GL (Fin N) R) : Matrix _ _ R) * ((U : Matrix (Fin N) (Fin N) R) * mat f ρ₁ x) *
          ((U⁻¹ : GL (Fin N) R) : Matrix _ _ R) := by
        rw [← mul_assoc, h6, one_mul]
    _ = _ := by rw [← hU, ← mul_assoc, mul_assoc _ (U : Matrix (Fin N) (Fin N) R), h5, mul_one]

lemma conj_of_trace {ℓ N : ℕ} [Fact ℓ.Prime] (ρ₁ ρ₂ : GaloisRep ℓ N)
    (h : ResiduallyAbsolutelyIrreducible ρ₁) (k : ℕ) (ht : TraceCongr ρ₁ ρ₂ k) :
    ConjCongr ρ₁ ρ₂ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, fun g i j => by simp⟩
  let I : Ideal ℤ_[ℓ] := Ideal.span {(ℓ : ℤ_[ℓ]) ^ k}
  let f := Ideal.Quotient.mk I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hI : I ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top, isUnit_pow_iff hk.ne']
    exact PadicInt.prime_p.not_isUnit
  have : Nontrivial (ℤ_[ℓ] ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have : IsLocalRing (ℤ_[ℓ] ⧸ I) := IsLocalRing.of_surjective' f hf
  obtain ⟨U, hU⟩ := coreF f ρ₁ ρ₂ h fun g =>
    (Ideal.Quotient.eq).2 (Ideal.mem_span_singleton.2 (ht g))
  choose t ht' using hf
  let V : Matrix (Fin N) (Fin N) ℤ_[ℓ] := of fun i j => t (U.1 i j)
  have hV : V.map f = U.1 := by ext i j; simp [V, ht']
  have hVu : IsUnit V.det := by
    have h1 : IsUnit (f V.det) := by
      rw [RingHom.map_det]
      change IsUnit (V.map f).det
      rw [hV]
      exact (isUnit_iff_isUnit_det _).1 U.isUnit
    by_contra hcon
    have h2 := (IsLocalRing.mem_maximalIdeal _).2 hcon
    obtain ⟨y, hy⟩ := h1.exists_right_inv
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h3 : V.det * y - 1 ∈ I := (Ideal.Quotient.eq).1 (by simpa using hy)
    have h4 := IsLocalRing.le_maximalIdeal hI h3
    have h5 : (1 : ℤ_[ℓ]) ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := by
      have := Ideal.sub_mem _ (Ideal.mul_mem_right y _ h2) h4
      rwa [sub_sub_cancel] at this
    exact (IsLocalRing.mem_maximalIdeal _).1 h5 isUnit_one
  let V' : GL (Fin N) ℤ_[ℓ] := GeneralLinearGroup.mk'' V hVu
  refine ⟨V', fun g i j => ?_⟩
  have hD : ((ρ₁ g).1 * V - V * (ρ₂ g).1).map f = 0 := by
    rw [Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, hV]
    exact sub_eq_zero.2 (hU g)
  have hE : (ρ₁ g).1 - (V' * ρ₂ g * V'⁻¹ : GL (Fin N) ℤ_[ℓ]).1 =
      ((ρ₁ g).1 * V - V * (ρ₂ g).1) * (V'⁻¹).1 := by
    have h5 : V * (V'⁻¹).1 = 1 := by
      change V'.1 * (V'⁻¹).1 = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [sub_mul, mul_assoc _ V, h5, mul_one]
    rfl
  have hF : (((ρ₁ g).1 * V - V * (ρ₂ g).1) * (V'⁻¹).1).map f = 0 := by
    rw [Matrix.map_mul, hD, zero_mul]
  rw [← hE] at hF
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun (congrFun hF i) j))

lemma trace_of_conj {ℓ N : ℕ} [Fact ℓ.Prime] (ρ₁ ρ₂ : GaloisRep ℓ N) (k : ℕ)
    (h : ConjCongr ρ₁ ρ₂ k) : TraceCongr ρ₁ ρ₂ k := by
  obtain ⟨U, hU⟩ := h
  intro g
  have e : (ρ₂ g).1.trace = (U * ρ₂ g * U⁻¹ : GL (Fin N) ℤ_[ℓ]).1.trace := by
    rw [Units.val_mul, trace_mul_comm, ← Units.val_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [e, ← trace_sub]
  exact Finset.dvd_sum fun i _ => hU g i i

lemma conj_of_all {ℓ N : ℕ} [Fact ℓ.Prime] (ρ₁ ρ₂ : GaloisRep ℓ N)
    (h : ResiduallyAbsolutelyIrreducible ρ₁) (ht : ∀ k, TraceCongr ρ₁ ρ₂ k) :
    Conjugate ρ₁ ρ₂ := by
  obtain ⟨U, hU⟩ := coreF (RingHom.id ℤ_[ℓ]) ρ₁ ρ₂ h fun g => by
    refine sub_eq_zero.1 ?_
    rw [RingHom.id_apply, RingHom.id_apply]
    by_contra hne
    obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit PadicInt.prime_p.not_isUnit hne
    exact hn (ht (n + 1) g)
  refine ⟨U, fun g => ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  ext1
  have := hU g
  simpa [mat] using this
end OMA.P_mo_312624_c2

theorem OMA.solution : type_of% @OMA.S_mo_312624_c2.main := by
  intro ℓ N _ ρ₁ ρ₂ h hn
  have hset : {k | ConjCongr ρ₁ ρ₂ k} = {k | TraceCongr ρ₁ ρ₂ k} :=
    Set.ext fun k => ⟨OMA.P_mo_312624_c2.trace_of_conj ρ₁ ρ₂ k, OMA.P_mo_312624_c2.conj_of_trace ρ₁ ρ₂ h k⟩
  have hb : BddAbove {k | TraceCongr ρ₁ ρ₂ k} := by
    by_contra hcon
    refine hn (OMA.P_mo_312624_c2.conj_of_all ρ₁ ρ₂ h fun k g => ?_)
    obtain ⟨m, hm, hkm⟩ := not_bddAbove_iff.1 hcon k
    exact (pow_dvd_pow _ hkm.le).trans (hm g)
  have hne : {k | TraceCongr ρ₁ ρ₂ k}.Nonempty := ⟨0, fun g => by simp⟩
  have hg : IsGreatest {k | TraceCongr ρ₁ ρ₂ k} (sSup {k | TraceCongr ρ₁ ρ₂ k}) :=
    ⟨Nat.sSup_mem hne hb, fun k hk => le_csSup hb hk⟩
  exact ⟨_, _, hg, by rw [hset]; exact hg, rfl⟩
