import OMAReductions.R_mo_327948_R1

noncomputable section

namespace OMA.Mo327948H1Aux

open CategoryTheory AlgebraicGeometry MvPolynomial OMA.S_mo_327948

/-! ### Part 1: Smoothness of the affine diagonal cubic `c₀ + c₁ u³ + c₂ v³ = 0` -/

private def cubicPoly (c₀ c₁ c₂ : ℚ) : MvPolynomial (Fin 2) ℚ :=
  C c₀ + C c₁ * X 0 ^ 3 + C c₂ * X 1 ^ 3

private abbrev CubicRing (c₀ c₁ c₂ : ℚ) :=
  MvPolynomial (Fin 2) ℚ ⧸ Ideal.span ({cubicPoly c₀ c₁ c₂} : Set (MvPolynomial (Fin 2) ℚ))

private lemma smooth_poly_rat : Algebra.Smooth ℚ (Polynomial ℚ) := by
  have hf : Algebra.FormallySmooth ℚ (Polynomial ℚ) := inferInstance
  have hp : Algebra.FinitePresentation ℚ (Polynomial ℚ) :=
    Algebra.FinitePresentation.equiv (MvPolynomial.uniqueAlgEquiv ℚ PUnit.{1})
  exact ⟨hf, hp⟩

private lemma smooth_away_X0 (c₀ c₁ c₂ : ℚ) (h1 : c₁ ≠ 0) :
    Algebra.Smooth ℚ (Localization.Away
      (Ideal.Quotient.mk (Ideal.span ({cubicPoly c₀ c₁ c₂} : Set (MvPolynomial (Fin 2) ℚ))) (X 0))) := by
  let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {cubicPoly c₀ c₁ c₂}
  let Q := MvPolynomial (Fin 2) ℚ ⧸ I
  let u : Q := Ideal.Quotient.mk I (X 0)
  let v : Q := Ideal.Quotient.mk I (X 1)
  let R := Polynomial ℚ
  let P : StandardEtalePair R :=
    { f := Polynomial.X ^ 3 +
        Polynomial.C (Polynomial.C (c₂ / c₁) * Polynomial.X ^ 3 + Polynomial.C (c₀ / c₁))
      monic_f := by
        have hdeg : (Polynomial.C
            (Polynomial.C (c₂ / c₁) * Polynomial.X ^ 3 + Polynomial.C (c₀ / c₁)) :
            Polynomial R).degree < (Polynomial.X ^ 3 : Polynomial R).degree := by
          rw [Polynomial.degree_X_pow]
          exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
        exact (Polynomial.monic_X_pow 3).add_of_left hdeg
      g := Polynomial.X
      cond := ⟨Polynomial.C (Polynomial.C (1 / 3 : ℚ)), 0, 2, by
        simp only [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_C,
          add_zero, mul_zero, Nat.cast_ofNat]
        rw [mul_comm, ← mul_assoc, ← map_mul]
        have h3 : (Polynomial.C (1 / 3 : ℚ) * (3 : R)) = 1 := by
          rw [show (3 : R) = Polynomial.C (3 : ℚ) from rfl, ← map_mul]
          norm_num
        rw [h3, map_one, one_mul]⟩ }
  let toL : Q →ₐ[ℚ] Localization.Away u := IsScalarTower.toAlgHom ℚ Q (Localization.Away u)
  let polyToL : R →ₐ[ℚ] Localization.Away u := Polynomial.aeval (toL v)
  have hpolyC (q : ℚ) : polyToL (Polynomial.C q) = algebraMap ℚ (Localization.Away u) q :=
    polyToL.commutes q
  have hpolyX : polyToL Polynomial.X = toL v := Polynomial.aeval_X (toL v)
  let : Algebra R (Localization.Away u) := polyToL.toRingHom.toAlgebra
  have : IsScalarTower ℚ R (Localization.Away u) :=
    IsScalarTower.of_algebraMap_eq fun q => (hpolyC q).symm
  have hmkC (q : ℚ) : Ideal.Quotient.mk I (C q) = algebraMap ℚ Q q := rfl
  have hu_rel : Polynomial.aeval (toL u) P.f = 0 := by
    have hrel : algebraMap ℚ Q c₀ + algebraMap ℚ Q c₁ * u ^ 3 +
        algebraMap ℚ Q c₂ * v ^ 3 = 0 := by
      have hm : cubicPoly c₀ c₁ c₂ ∈ I := Ideal.subset_span rfl
      have h0 : Ideal.Quotient.mk I (cubicPoly c₀ c₁ c₂) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hm
      simpa [cubicPoly, u, v, hmkC, map_add, map_mul, map_pow] using h0
    have hrelL : algebraMap ℚ (Localization.Away u) c₀ +
        algebraMap ℚ (Localization.Away u) c₁ * (toL u) ^ 3 +
        algebraMap ℚ (Localization.Away u) c₂ * (toL v) ^ 3 = 0 := by
      have := congrArg toL hrel
      simpa [toL, map_add, map_mul, map_pow] using this
    have hcoeff : algebraMap R (Localization.Away u)
        (Polynomial.C (c₂ / c₁) * Polynomial.X ^ 3 + Polynomial.C (c₀ / c₁)) =
        algebraMap ℚ (Localization.Away u) (c₂ / c₁) * (toL v) ^ 3 +
        algebraMap ℚ (Localization.Away u) (c₀ / c₁) := by
      change polyToL (Polynomial.C (c₂ / c₁) * Polynomial.X ^ 3 + Polynomial.C (c₀ / c₁)) = _
      rw [map_add, map_mul, map_pow, hpolyC, hpolyC, hpolyX]
    rw [show Polynomial.aeval (toL u) P.f = (toL u) ^ 3 + algebraMap R (Localization.Away u)
        (Polynomial.C (c₂ / c₁) * Polynomial.X ^ 3 + Polynomial.C (c₀ / c₁)) by
      simp [P, map_add, map_pow]]
    rw [hcoeff]
    have hmul := congrArg (fun x => algebraMap ℚ (Localization.Away u) c₁⁻¹ * x) hrelL
    simp only [mul_zero, mul_add, ← mul_assoc, ← map_mul] at hmul
    rw [inv_mul_cancel₀ h1, map_one, one_mul] at hmul
    have hdiv2 : c₁⁻¹ * c₂ = c₂ / c₁ := by rw [div_eq_mul_inv, mul_comm]
    have hdiv0 : c₁⁻¹ * c₀ = c₀ / c₁ := by rw [div_eq_mul_inv, mul_comm]
    rw [hdiv2, hdiv0] at hmul
    linear_combination hmul
  have hu_unit : IsUnit (Polynomial.aeval (toL u) P.g) := by
    simp only [P, Polynomial.aeval_X]
    exact IsLocalization.Away.algebraMap_isUnit u
  let fwd : P.Ring →ₐ[R] Localization.Away u := P.lift (toL u) ⟨hu_rel, hu_unit⟩
  let : Algebra ℚ P.Ring := ((algebraMap R P.Ring).comp (algebraMap ℚ R)).toAlgebra
  have : IsScalarTower ℚ R P.Ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let polyToP : R →ₐ[ℚ] P.Ring := IsScalarTower.toAlgHom ℚ R P.Ring
  have hpolyPC (q : ℚ) : polyToP (Polynomial.C q) = algebraMap ℚ P.Ring q :=
    polyToP.commutes q
  let mvToP : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] P.Ring :=
    MvPolynomial.aeval ![P.X, polyToP Polynomial.X]
  have hker : I ≤ RingHom.ker mvToP.toRingHom := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change mvToP (cubicPoly c₀ c₁ c₂) = 0
    have hPX : Polynomial.aeval P.X P.f = 0 := P.hasMap_X.1
    rw [show Polynomial.aeval P.X P.f = P.X ^ 3 + algebraMap R P.Ring
        (Polynomial.C (c₂ / c₁) * Polynomial.X ^ 3 + Polynomial.C (c₀ / c₁)) by
      simp [P, map_add, map_pow]] at hPX
    have hmap : algebraMap R P.Ring (Polynomial.C (c₂ / c₁) * Polynomial.X ^ 3 +
        Polynomial.C (c₀ / c₁)) =
        algebraMap ℚ P.Ring (c₂ / c₁) * (polyToP Polynomial.X) ^ 3 +
        algebraMap ℚ P.Ring (c₀ / c₁) := by
      change polyToP _ = _
      rw [map_add, map_mul, map_pow, hpolyPC, hpolyPC]
    rw [hmap] at hPX
    have hmul := congrArg (fun x => algebraMap ℚ P.Ring c₁ * x) hPX
    simp only [mul_zero, mul_add, ← mul_assoc, ← map_mul] at hmul
    have hmul2 : c₁ * (c₂ / c₁) = c₂ := mul_div_cancel₀ c₂ h1
    have hmul0 : c₁ * (c₀ / c₁) = c₀ := mul_div_cancel₀ c₀ h1
    rw [hmul2, hmul0] at hmul
    simp only [cubicPoly, mvToP, map_add, map_mul, map_pow, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hmul
  let qToP : Q →ₐ[ℚ] P.Ring := Ideal.Quotient.liftₐ I mvToP (fun x hx => hker hx)
  have hqToP_u_eq : qToP u = P.X := by
    change mvToP (X 0) = P.X
    simp [mvToP]
  have hqToP_v_eq : qToP v = polyToP Polynomial.X := by
    change mvToP (X 1) = polyToP Polynomial.X
    simp [mvToP]
  have hqToP_u : IsUnit (qToP u) := by
    rw [hqToP_u_eq]
    simpa [P] using P.hasMap_X.2
  let bwd : Localization.Away u →ₐ[ℚ] P.Ring := IsLocalization.Away.liftAlgHom u hqToP_u
  have hbwd_u : bwd (toL u) = P.X := by
    change IsLocalization.Away.lift u hqToP_u (algebraMap Q (Localization.Away u) u) = P.X
    rw [IsLocalization.Away.lift_eq]
    exact hqToP_u_eq
  have hbwd_v : bwd (toL v) = polyToP Polynomial.X := by
    change IsLocalization.Away.lift u hqToP_u (algebraMap Q (Localization.Away u) v) = _
    rw [IsLocalization.Away.lift_eq]
    exact hqToP_v_eq
  have hbwd_R : ∀ r : R, bwd (algebraMap R (Localization.Away u) r) = algebraMap R P.Ring r := by
    intro r
    change bwd (polyToL r) = polyToP r
    induction r using Polynomial.induction_on with
    | C a => rw [hpolyC, bwd.commutes, hpolyPC]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul, hpolyX, hbwd_v, ih, ← map_mul]
  let bwdR : Localization.Away u →ₐ[R] P.Ring :=
    { toRingHom := bwd.toRingHom
      commutes' := hbwd_R }
  have hfb : ∀ x : P.Ring, bwd (fwd x) = x := by
    have hfwdX : fwd P.X = toL u := P.lift_X (toL u) ⟨hu_rel, hu_unit⟩
    have hcomp : bwdR.comp fwd = AlgHom.id R P.Ring := by
      ext
      change bwd (fwd P.X) = P.X
      rw [hfwdX, hbwd_u]
    exact fun x => AlgHom.congr_fun hcomp x
  have hbf : ∀ x : Localization.Away u, fwd (bwd x) = x := by
    have hcomp : (fwd.restrictScalars ℚ).comp bwd = AlgHom.id ℚ (Localization.Away u) := by
      apply IsLocalization.algHom_ext (Submonoid.powers u)
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · change fwd (bwd (toL u)) = toL u
        rw [hbwd_u]
        exact P.lift_X _ _
      · change fwd (bwd (toL v)) = toL v
        rw [hbwd_v]
        change fwd (algebraMap R P.Ring Polynomial.X) = toL v
        rw [fwd.commutes]
        exact hpolyX
    exact fun x => AlgHom.congr_fun hcomp x
  let e : P.Ring ≃ₐ[ℚ] Localization.Away u :=
    AlgEquiv.ofAlgHom (fwd.restrictScalars ℚ) bwd
      (AlgHom.ext hbf) (AlgHom.ext hfb)
  have : Algebra.Smooth ℚ R := smooth_poly_rat
  have : Algebra.Smooth R P.Ring := inferInstance
  have : Algebra.Smooth ℚ P.Ring := Algebra.Smooth.comp ℚ R P.Ring
  exact Algebra.Smooth.of_equiv e

private lemma smooth_diag_cubic (c₀ c₁ c₂ : ℚ) (h0 : c₀ ≠ 0) (h1 : c₁ ≠ 0) (h2 : c₂ ≠ 0) :
    RingHom.Smooth (algebraMap ℚ (CubicRing c₀ c₁ c₂)) := by
  let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {cubicPoly c₀ c₁ c₂}
  let Q := CubicRing c₀ c₁ c₂
  let u : Q := Ideal.Quotient.mk I (X 0)
  let v : Q := Ideal.Quotient.mk I (X 1)
  have hmkC (q : ℚ) : Ideal.Quotient.mk I (C q) = algebraMap ℚ Q q := rfl
  have hspan : Ideal.span ({u, v} : Set Q) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hrel : algebraMap ℚ Q c₀ + algebraMap ℚ Q c₁ * u ^ 3 + algebraMap ℚ Q c₂ * v ^ 3 = 0 := by
      have hm : cubicPoly c₀ c₁ c₂ ∈ I := Ideal.subset_span rfl
      have h0' : Ideal.Quotient.mk I (cubicPoly c₀ c₁ c₂) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hm
      simpa [cubicPoly, u, v, hmkC, map_add, map_mul, map_pow] using h0'
    have h1eq : (1 : Q) = (-algebraMap ℚ Q (c₁ / c₀) * u ^ 2) * u +
        (-algebraMap ℚ Q (c₂ / c₀) * v ^ 2) * v := by
      have hmul := congrArg (fun x => algebraMap ℚ Q c₀⁻¹ * x) hrel
      simp only [mul_zero, mul_add, ← mul_assoc, ← map_mul] at hmul
      rw [inv_mul_cancel₀ h0, map_one] at hmul
      have h1' : c₀⁻¹ * c₁ = c₁ / c₀ := by rw [div_eq_mul_inv, mul_comm]
      have h2' : c₀⁻¹ * c₂ = c₂ / c₀ := by rw [div_eq_mul_inv, mul_comm]
      rw [h1', h2'] at hmul
      linear_combination hmul
    rw [h1eq]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert u {v})))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem u rfl)))
  apply RingHom.Smooth.ofLocalizationSpanTarget (algebraMap ℚ Q) ({u, v} : Set Q) hspan
  rintro ⟨r, hr⟩
  rcases hr with rfl | hr
  · change RingHom.Smooth (algebraMap ℚ (Localization.Away u))
    rw [RingHom.smooth_algebraMap]
    exact smooth_away_X0 c₀ c₁ c₂ h1
  · rcases Set.mem_singleton_iff.mp hr with rfl
    change RingHom.Smooth (algebraMap ℚ (Localization.Away v))
    rw [RingHom.smooth_algebraMap]
    let sw : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)
    let I' : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {cubicPoly c₀ c₂ c₁}
    have hmap : I = Ideal.map sw.toRingHom I' := by
      rw [Ideal.map_span, Set.image_singleton]
      have hpoly : sw (cubicPoly c₀ c₂ c₁) = cubicPoly c₀ c₁ c₂ := by
        simp only [sw, cubicPoly, map_add, map_mul, map_pow, MvPolynomial.renameEquiv_apply,
          MvPolynomial.rename_C, MvPolynomial.rename_X, Equiv.swap_apply_left,
          Equiv.swap_apply_right]
        ring
      change Ideal.span {cubicPoly c₀ c₁ c₂} = Ideal.span {sw (cubicPoly c₀ c₂ c₁)}
      rw [hpoly]
    let eQ : CubicRing c₀ c₂ c₁ ≃ₐ[ℚ] Q := Ideal.quotientEquivAlg I' I sw hmap
    let u' : CubicRing c₀ c₂ c₁ := Ideal.Quotient.mk I' (X 0)
    have heu : eQ u' = v := by
      change Ideal.Quotient.mk I (sw (X 0)) = v
      simp [sw, v]
    have hev : eQ.symm v = u' := by rw [← heu, eQ.symm_apply_apply]
    have hunit1 : IsUnit (((IsScalarTower.toAlgHom ℚ Q (Localization.Away v)).comp eQ.toAlgHom) u') := by
      change IsUnit (algebraMap Q (Localization.Away v) (eQ u'))
      rw [heu]
      exact IsLocalization.Away.algebraMap_isUnit v
    have hunit2 : IsUnit (((IsScalarTower.toAlgHom ℚ (CubicRing c₀ c₂ c₁) (Localization.Away u')).comp eQ.symm.toAlgHom) v) := by
      change IsUnit (algebraMap (CubicRing c₀ c₂ c₁) (Localization.Away u') (eQ.symm v))
      rw [hev]
      exact IsLocalization.Away.algebraMap_isUnit u'
    let fwdLoc : Localization.Away u' →ₐ[ℚ] Localization.Away v :=
      IsLocalization.Away.liftAlgHom u' hunit1
    let bwdLoc : Localization.Away v →ₐ[ℚ] Localization.Away u' :=
      IsLocalization.Away.liftAlgHom v hunit2
    let eLoc : Localization.Away u' ≃ₐ[ℚ] Localization.Away v :=
      AlgEquiv.ofAlgHom fwdLoc bwdLoc
        (by
          apply IsLocalization.algHom_ext (Submonoid.powers v)
          ext x
          change IsLocalization.Away.lift u' hunit1
            (IsLocalization.Away.lift v hunit2 (algebraMap Q (Localization.Away v) x)) =
            algebraMap Q (Localization.Away v) x
          rw [IsLocalization.Away.lift_eq]
          change IsLocalization.Away.lift u' hunit1
            (algebraMap (CubicRing c₀ c₂ c₁) (Localization.Away u') (eQ.symm x)) = _
          rw [IsLocalization.Away.lift_eq]
          change algebraMap Q (Localization.Away v) (eQ (eQ.symm x)) = _
          simp)
        (by
          apply IsLocalization.algHom_ext (Submonoid.powers u')
          ext x
          change IsLocalization.Away.lift v hunit2
            (IsLocalization.Away.lift u' hunit1 (algebraMap (CubicRing c₀ c₂ c₁) (Localization.Away u') x)) =
            algebraMap (CubicRing c₀ c₂ c₁) (Localization.Away u') x
          rw [IsLocalization.Away.lift_eq]
          change IsLocalization.Away.lift v hunit2
            (algebraMap Q (Localization.Away v) (eQ x)) = _
          rw [IsLocalization.Away.lift_eq]
          change algebraMap (CubicRing c₀ c₂ c₁) (Localization.Away u') (eQ.symm (eQ x)) = _
          simp)
    have : Algebra.Smooth ℚ (Localization.Away u') := smooth_away_X0 c₀ c₂ c₁ h2
    exact Algebra.Smooth.of_equiv eLoc

/-! ### Part 2: Graded quotient by `F = a X₀³ + b X₁³ + c X₂³` -/

private def homCubic (a b c : ℚ) : MvPolynomial (Fin 3) ℚ :=
  C a * X (0 : Fin 3) ^ 3 + C b * X (1 : Fin 3) ^ 3 + C c * X (2 : Fin 3) ^ 3

private lemma homCubic_isHomogeneous (a b c : ℚ) : (homCubic a b c).IsHomogeneous 3 := by
  have h0 : (C a * X (0 : Fin 3) ^ 3).IsHomogeneous 3 := by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 3) a).mul ((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 3)).pow 3)
  have h1 : (C b * X (1 : Fin 3) ^ 3).IsHomogeneous 3 := by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 3) b).mul ((MvPolynomial.isHomogeneous_X ℚ (1 : Fin 3)).pow 3)
  have h2 : (C c * X (2 : Fin 3) ^ 3).IsHomogeneous 3 := by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c).mul ((MvPolynomial.isHomogeneous_X ℚ (2 : Fin 3)).pow 3)
  exact (h0.add h1).add h2

private lemma homogeneousComponent_mul_eq (m : ℕ) (f g : MvPolynomial (Fin 3) ℚ) :
    MvPolynomial.homogeneousComponent m (f * g) =
      ∑ i ∈ Finset.range (f.totalDegree + 1),
        ∑ j ∈ Finset.range (g.totalDegree + 1),
          if i + j = m then
            MvPolynomial.homogeneousComponent i f * MvPolynomial.homogeneousComponent j g
          else 0 := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f,
    ← MvPolynomial.sum_homogeneousComponent g]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hhom : (MvPolynomial.homogeneousComponent i f *
      MvPolynomial.homogeneousComponent j g).IsHomogeneous (i + j) :=
    (MvPolynomial.homogeneousComponent_isHomogeneous i f).mul
      (MvPolynomial.homogeneousComponent_isHomogeneous j g)
  rw [MvPolynomial.homogeneousComponent_of_mem hhom]
  split_ifs with h1 h2 h2
  · rfl
  · omega
  · omega
  · rfl

private lemma homCubic_ideal_isHomog (a b c : ℚ) :
    ∀ r ∈ Ideal.span ({homCubic a b c} : Set (MvPolynomial (Fin 3) ℚ)),
      ∀ m : ℕ, MvPolynomial.homogeneousComponent m r ∈
        Ideal.span ({homCubic a b c} : Set (MvPolynomial (Fin 3) ℚ)) := by
  let I : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span {homCubic a b c}
  let H : Ideal (MvPolynomial (Fin 3) ℚ) :=
    { carrier := {r | r ∈ I ∧ ∀ m, MvPolynomial.homogeneousComponent m r ∈ I}
      zero_mem' := ⟨I.zero_mem, fun m => by simp⟩
      add_mem' := fun {x y} hx hy => ⟨I.add_mem hx.1 hy.1, fun m => by
        rw [map_add]; exact I.add_mem (hx.2 m) (hy.2 m)⟩
      smul_mem' := fun s {r} hr => ⟨I.mul_mem_left s hr.1, fun m => by
        rw [smul_eq_mul, homogeneousComponent_mul_eq]
        apply I.sum_mem
        intro i _
        apply I.sum_mem
        intro j _
        split_ifs
        · exact I.mul_mem_left _ (hr.2 j)
        · exact I.zero_mem⟩ }
  have hle : I ≤ H := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    refine ⟨Ideal.subset_span rfl, fun m => ?_⟩
    rw [MvPolynomial.homogeneousComponent_of_mem (homCubic_isHomogeneous a b c)]
    split_ifs
    · exact Ideal.subset_span rfl
    · exact I.zero_mem
  exact fun r hr m => (hle hr).2 m

private abbrev ProjA := MvPolynomial.homogeneousSubmodule (Fin 3) ℚ

private abbrev QuotR (a b c : ℚ) :=
  MvPolynomial (Fin 3) ℚ ⧸ Ideal.span ({homCubic a b c} : Set (MvPolynomial (Fin 3) ℚ))

private def QuotSub (a b c : ℚ) (d : ℕ) : Submodule ℚ (QuotR a b c) :=
  (ProjA d).map (Ideal.Quotient.mkₐ ℚ
    (Ideal.span ({homCubic a b c} : Set (MvPolynomial (Fin 3) ℚ)))).toLinearMap

private lemma decompose_eq_homogeneousComponent (r : MvPolynomial (Fin 3) ℚ) (d : ℕ) :
    letI : GradedAlgebra ProjA := MvPolynomial.gradedAlgebra
    ((DirectSum.decompose ProjA r d : ProjA d) : MvPolynomial (Fin 3) ℚ) =
      MvPolynomial.homogeneousComponent d r := by
  let : GradedAlgebra ProjA := MvPolynomial.gradedAlgebra
  have hsum := DirectSum.sum_support_decompose ProjA r
  conv_rhs => rw [← hsum]
  rw [map_sum]
  have hterm (i : ℕ) : MvPolynomial.homogeneousComponent d ((DirectSum.decompose ProjA r i : ProjA i) : MvPolynomial (Fin 3) ℚ) =
      if d = i then ((DirectSum.decompose ProjA r i : ProjA i) : MvPolynomial (Fin 3) ℚ) else 0 :=
    MvPolynomial.homogeneousComponent_of_mem (DirectSum.decompose ProjA r i).2
  simp_rw [hterm]
  by_cases hd : d ∈ (DirectSum.decompose ProjA r).support
  · rw [Finset.sum_ite_eq (DirectSum.decompose ProjA r).support d, if_pos hd]
  · rw [Finset.sum_ite_eq (DirectSum.decompose ProjA r).support d, if_neg hd]
    have h0 : DirectSum.decompose ProjA r d = 0 := DFinsupp.notMem_support_iff.mp hd
    rw [h0]
    rfl

private def quotDecompMapPiece (a b c : ℚ) (d : ℕ) :
    ProjA d →+ QuotSub a b c d :=
  let I : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span {homCubic a b c}
  let mkₐ : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] QuotR a b c := Ideal.Quotient.mkₐ ℚ I
  ((mkₐ.toLinearMap.domRestrict (ProjA d)).codRestrict (QuotSub a b c d)
    (fun x => ⟨x.1, x.2, rfl⟩)).toAddMonoidHom

private def quotGradedRing (a b c : ℚ) : GradedRing (QuotSub a b c) := by
  let I : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span {homCubic a b c}
  let mkₐ : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] QuotR a b c := Ideal.Quotient.mkₐ ℚ I
  let : GradedAlgebra ProjA := MvPolynomial.gradedAlgebra
  let mapPiece := quotDecompMapPiece a b c
  let raw : MvPolynomial (Fin 3) ℚ →+ DirectSum ℕ (fun d => QuotSub a b c d) :=
    (DirectSum.map mapPiece).comp (DirectSum.decomposeAddEquiv ProjA).toAddMonoidHom
  have hker : ∀ r ∈ I.toAddSubgroup, raw r = 0 := by
    intro r hr
    ext d
    change (DirectSum.map mapPiece (DirectSum.decompose ProjA r) d : QuotR a b c) = 0
    rw [DirectSum.map_apply]
    change Ideal.Quotient.mk I ((DirectSum.decompose ProjA r d : ProjA d) : MvPolynomial (Fin 3) ℚ) = 0
    rw [decompose_eq_homogeneousComponent r d]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (homCubic_ideal_isHomog a b c r hr d)
  let decomp : QuotR a b c →+ DirectSum ℕ (fun d => QuotSub a b c d) :=
    QuotientAddGroup.lift I.toAddSubgroup raw hker
  have hdecomp_mk (r : MvPolynomial (Fin 3) ℚ) : decomp (Ideal.Quotient.mk I r) = raw r := rfl
  refine
    { one_mem := ⟨1, MvPolynomial.isHomogeneous_one (Fin 3) ℚ, rfl⟩
      mul_mem := by
        rintro i j _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x * y, hx.mul hy, map_mul mkₐ x y⟩
      decompose' := decomp
      left_inv := fun y => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [hdecomp_mk]
        have hcoe : DirectSum.coeAddMonoidHom (QuotSub a b c) (raw r) =
            Ideal.Quotient.mk I (DirectSum.coeAddMonoidHom ProjA (DirectSum.decompose ProjA r)) := by
          have h1 : ∀ z : DirectSum ℕ (fun d => ProjA d),
              DirectSum.coeAddMonoidHom (QuotSub a b c) (DirectSum.map mapPiece z) =
              Ideal.Quotient.mk I (DirectSum.coeAddMonoidHom ProjA z) := by
            intro z
            induction z using DirectSum.induction_on with
            | zero => simp
            | of d x =>
              simp only [DirectSum.map_of, DirectSum.coeAddMonoidHom_of]
              rfl
            | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
          exact h1 (DirectSum.decompose ProjA r)
        rw [hcoe]
        exact congrArg (Ideal.Quotient.mk I) (DirectSum.Decomposition.left_inv r)
      right_inv := fun z => by
        induction z using DirectSum.induction_on with
        | zero => simp
        | of d y =>
          obtain ⟨x, hx, hxy⟩ := y.2
          have hy : y = ⟨Ideal.Quotient.mk I x, ⟨x, hx, rfl⟩⟩ := Subtype.ext hxy.symm
          rw [hy, DirectSum.coeAddMonoidHom_of]
          change decomp (Ideal.Quotient.mk I x) = DirectSum.of (fun d => QuotSub a b c d) d _
          rw [hdecomp_mk]
          change DirectSum.map mapPiece (DirectSum.decompose ProjA x) = _
          rw [DirectSum.decompose_of_mem ProjA hx, DirectSum.map_of]
          rfl
        | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂] }

private def quotGradedHom (a b c : ℚ) :
    letI : GradedAlgebra ProjA := MvPolynomial.gradedAlgebra
    letI : GradedRing (QuotSub a b c) := quotGradedRing a b c
    ProjA →+*ᵍ QuotSub a b c :=
  letI : GradedAlgebra ProjA := MvPolynomial.gradedAlgebra
  letI : GradedRing (QuotSub a b c) := quotGradedRing a b c
  { toRingHom := Ideal.Quotient.mk (Ideal.span ({homCubic a b c} : Set (MvPolynomial (Fin 3) ℚ)))
    map_mem := fun hx => ⟨_, hx, rfl⟩ }

private lemma quotGradedRing_decompose_mk (a b c : ℚ) (r : MvPolynomial (Fin 3) ℚ) (d : ℕ) :
    letI : GradedAlgebra ProjA := MvPolynomial.gradedAlgebra
    letI : GradedRing (QuotSub a b c) := quotGradedRing a b c
    ((DirectSum.decompose (QuotSub a b c)
      (Ideal.Quotient.mk (Ideal.span ({homCubic a b c} : Set (MvPolynomial (Fin 3) ℚ))) r) d :
      QuotSub a b c d) : QuotR a b c) =
      Ideal.Quotient.mk (Ideal.span ({homCubic a b c} : Set (MvPolynomial (Fin 3) ℚ)))
        (MvPolynomial.homogeneousComponent d r) := by
  let : GradedAlgebra ProjA := MvPolynomial.gradedAlgebra
  let : GradedRing (QuotSub a b c) := quotGradedRing a b c
  change ((DirectSum.map (quotDecompMapPiece a b c) (DirectSum.decompose ProjA r) d :
    QuotSub a b c d) : QuotR a b c) = _
  rw [DirectSum.map_apply]
  change Ideal.Quotient.mk _ ((DirectSum.decompose ProjA r d : ProjA d) : MvPolynomial (Fin 3) ℚ) = _
  rw [decompose_eq_homogeneousComponent r d]

private lemma quotGradedHom_irrelevant (a b c : ℚ) :
    letI : GradedAlgebra ProjA := MvPolynomial.gradedAlgebra
    letI : GradedRing (QuotSub a b c) := quotGradedRing a b c
    HomogeneousIdeal.irrelevant (QuotSub a b c) ≤
      (HomogeneousIdeal.irrelevant ProjA).map (quotGradedHom a b c) := by
  let : GradedAlgebra ProjA := MvPolynomial.gradedAlgebra
  let : GradedRing (QuotSub a b c) := quotGradedRing a b c
  let I : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span {homCubic a b c}
  let f := quotGradedHom a b c
  intro y hy
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hy0 : ((DirectSum.decompose (QuotSub a b c) (Ideal.Quotient.mk I r) 0 : QuotSub a b c 0) :
      QuotR a b c) = 0 := (HomogeneousIdeal.mem_irrelevant_iff (QuotSub a b c) _).mp hy
  have hcomp0 : Ideal.Quotient.mk I (MvPolynomial.homogeneousComponent 0 r) = 0 := by
    rwa [quotGradedRing_decompose_mk] at hy0
  have hsub : Ideal.Quotient.mk I r =
      Ideal.Quotient.mk I (r - MvPolynomial.homogeneousComponent 0 r) := by
    rw [map_sub, hcomp0, sub_zero]
  rw [hsub]
  apply Ideal.mem_map_of_mem f
  change r - MvPolynomial.homogeneousComponent 0 r ∈ HomogeneousIdeal.irrelevant ProjA
  rw [HomogeneousIdeal.mem_irrelevant_iff]
  change ((DirectSum.decompose ProjA (r - MvPolynomial.homogeneousComponent 0 r) 0 : ProjA 0) :
    MvPolynomial (Fin 3) ℚ) = 0
  rw [decompose_eq_homogeneousComponent, map_sub,
    MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.homogeneousComponent_isHomogeneous 0 r),
    sub_self]

/-! ### Part 3: Closed immersion and set-theoretic image -/

private lemma range_comap_zeroLocus (a b c : ℚ) (S : Set (QuotR a b c)) :
    letI : GradedAlgebra ProjA := MvPolynomial.gradedAlgebra
    letI : GradedRing (QuotSub a b c) := quotGradedRing a b c
    ProjectiveSpectrum.comap (quotGradedHom a b c) (quotGradedHom_irrelevant a b c) ''
        ProjectiveSpectrum.zeroLocus (QuotSub a b c) S =
      ProjectiveSpectrum.zeroLocus ProjA
        ((quotGradedHom a b c) ⁻¹' S ∪ {homCubic a b c}) := by
  let : GradedAlgebra ProjA := MvPolynomial.gradedAlgebra
  let : GradedRing (QuotSub a b c) := quotGradedRing a b c
  let I : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span {homCubic a b c}
  let f := quotGradedHom a b c
  have hf_surj : Function.Surjective f := Ideal.Quotient.mk_surjective
  ext q
  constructor
  · rintro ⟨p, hpS, rfl⟩
    rw [ProjectiveSpectrum.mem_zeroLocus]
    rintro x (hxS | rfl)
    · exact hpS hxS
    · change f (homCubic a b c) ∈ p.asHomogeneousIdeal.toIdeal
      have h0 : f (homCubic a b c) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [h0]
      exact p.asHomogeneousIdeal.toIdeal.zero_mem
  · intro hq
    rw [ProjectiveSpectrum.mem_zeroLocus] at hq
    have hIq : I ≤ q.asHomogeneousIdeal.toIdeal := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hq (Or.inr rfl)
    have hker : RingHom.ker f.toRingHom ≤ q.asHomogeneousIdeal.toIdeal := by
      change RingHom.ker (Ideal.Quotient.mk I) ≤ q.asHomogeneousIdeal.toIdeal
      rwa [Ideal.mk_ker]
    let J : HomogeneousIdeal (QuotSub a b c) := q.asHomogeneousIdeal.map f
    have hJprime : J.toIdeal.IsPrime :=
      Ideal.map_isPrime_of_surjective hf_surj hker
    have hJcomap : J.toIdeal.comap f.toRingHom = q.asHomogeneousIdeal.toIdeal := by
      change (q.asHomogeneousIdeal.toIdeal.map f.toRingHom).comap f.toRingHom = _
      rw [Ideal.comap_map_of_surjective f.toRingHom hf_surj]
      exact sup_eq_left.mpr hker
    have hJirr : ¬ HomogeneousIdeal.irrelevant (QuotSub a b c) ≤ J := by
      intro hle
      apply q.not_irrelevant_le
      intro x hx
      have hx' : f x ∈ HomogeneousIdeal.irrelevant (QuotSub a b c) := by
        have hx0 : ((DirectSum.decompose ProjA x 0 : ProjA 0) : MvPolynomial (Fin 3) ℚ) = 0 :=
          (HomogeneousIdeal.mem_irrelevant_iff ProjA x).mp hx
        rw [HomogeneousIdeal.mem_irrelevant_iff]
        change ((DirectSum.decompose (QuotSub a b c) (Ideal.Quotient.mk I x) 0 : QuotSub a b c 0) :
          QuotR a b c) = 0
        rw [quotGradedRing_decompose_mk, ← decompose_eq_homogeneousComponent, hx0, map_zero]
      have hmem : f x ∈ J.toIdeal := hle hx'
      have : x ∈ J.toIdeal.comap f.toRingHom := hmem
      rwa [hJcomap] at this
    let p : ProjectiveSpectrum (QuotSub a b c) :=
      { asHomogeneousIdeal := J
        isPrime := hJprime
        not_irrelevant_le := hJirr }
    refine ⟨p, ?_, ?_⟩
    · rw [ProjectiveSpectrum.mem_zeroLocus]
      intro y hyS
      obtain ⟨x, rfl⟩ := hf_surj y
      exact Ideal.mem_map_of_mem f.toRingHom (hq (Or.inl hyS))
    · ext x
      change x ∈ J.toIdeal.comap f.toRingHom ↔ x ∈ q.asHomogeneousIdeal.toIdeal
      rw [hJcomap]

private lemma isClosedImmersion_projMap (a b c : ℚ) :
    letI : GradedAlgebra ProjA := MvPolynomial.gradedAlgebra
    letI : GradedRing (QuotSub a b c) := quotGradedRing a b c
    IsClosedImmersion (Proj.map (quotGradedHom a b c) (quotGradedHom_irrelevant a b c)) := by
  let : GradedAlgebra ProjA := MvPolynomial.gradedAlgebra
  let : GradedRing (QuotSub a b c) := quotGradedRing a b c
  let f := quotGradedHom a b c
  let hf := quotGradedHom_irrelevant a b c
  have hf_surj : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hinj : Function.Injective (ProjectiveSpectrum.comap f hf) := by
    intro p₁ p₂ heq
    have hcomap : p₁.asHomogeneousIdeal.toIdeal.comap f.toRingHom =
        p₂.asHomogeneousIdeal.toIdeal.comap f.toRingHom := by
      ext x
      exact iff_of_eq (congrArg (fun p : ProjectiveSpectrum ProjA => x ∈ p.asHomogeneousIdeal.toIdeal) heq)
    ext y
    have hmap := congrArg (Ideal.map f.toRingHom) hcomap
    rw [Ideal.map_comap_of_surjective f.toRingHom hf_surj,
      Ideal.map_comap_of_surjective f.toRingHom hf_surj] at hmap
    exact iff_of_eq (congrArg (fun K : Ideal (QuotR a b c) => y ∈ K) hmap)
  have hclosed : IsClosedMap (ProjectiveSpectrum.comap f hf) := by
    intro U hU
    rw [ProjectiveSpectrum.isClosed_iff_zeroLocus] at hU
    obtain ⟨S, rfl⟩ := hU
    rw [range_comap_zeroLocus a b c S]
    exact ProjectiveSpectrum.isClosed_zeroLocus _ _
  have hemb : Topology.IsClosedEmbedding (Proj.map f hf) :=
    Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      (ProjectiveSpectrum.comap f hf).continuous hinj hclosed
  refine { isClosedEmbedding := hemb, stalkMap_surjective := fun p => ?_ }
  have : p.asHomogeneousIdeal.toIdeal.IsPrime := p.isPrime
  have : (ProjectiveSpectrum.comap f hf p).asHomogeneousIdeal.toIdeal.IsPrime :=
    (ProjectiveSpectrum.comap f hf p).isPrime
  have hlocal_surj : Function.Surjective
      (HomogeneousLocalization.localRingHom f
        (ProjectiveSpectrum.comap f hf p).asHomogeneousIdeal.toIdeal
        p.asHomogeneousIdeal.toIdeal rfl) := by
    intro z
    obtain ⟨⟨d, ⟨numB, hnumB⟩, ⟨denB, hdenB⟩, hden_mem⟩, rfl⟩ := z.mk_surjective
    obtain ⟨numA, hnumA, hnum_eq⟩ := hnumB
    obtain ⟨denA, hdenA, hden_eq⟩ := hdenB
    have hdenA_mem : denA ∈ (ProjectiveSpectrum.comap f hf p).asHomogeneousIdeal.toIdeal.primeCompl := by
      intro hmem
      exact hden_mem (hden_eq ▸ hmem)
    refine ⟨HomogeneousLocalization.mk ⟨d, ⟨numA, hnumA⟩, ⟨denA, hdenA⟩, hdenA_mem⟩, ?_⟩
    apply HomogeneousLocalization.val_injective
    change Localization.mk (f numA) ⟨f denA, _⟩ = Localization.mk numB ⟨denB, _⟩
    exact congrArg₂ Localization.mk hnum_eq (Subtype.ext hden_eq)
  have hcomp := Proj.localRingHom_comp_stalkIso f hf p
  have hsurj_left : Function.Surjective
      ((Proj.stalkIso ProjA (ProjectiveSpectrum.comap f hf p)).hom ≫
        CommRingCat.ofHom (HomogeneousLocalization.localRingHom f _ _ rfl) ≫
        (Proj.stalkIso (QuotSub a b c) p).inv) := by
    have h1 := (ConcreteCategory.bijective_of_isIso (Proj.stalkIso ProjA (ProjectiveSpectrum.comap f hf p)).hom).2
    have h3 := (ConcreteCategory.bijective_of_isIso (Proj.stalkIso (QuotSub a b c) p).inv).2
    exact h3.comp (hlocal_surj.comp h1)
  change Function.Surjective ((Proj.sheafedSpaceMap f hf).hom.stalkMap p)
  rw [← hcomp]
  exact hsurj_left

/-! ### Part 4: Affine charts `CubicRing ≃+* HomogeneousLocalization.Away (QuotSub a b c) (f (X j))` -/

private lemma homCubic_perm (a b c : ℚ) (e : Fin 3 ≃ Fin 3) :
    let coeff : Fin 3 → ℚ := ![a, b, c]
    homCubic a b c = C (coeff (e 0)) * X (e 0) ^ 3 +
      C (coeff (e 1)) * X (e 1) ^ 3 + C (coeff (e 2)) * X (e 2) ^ 3 := by
  intro coeff
  have hsum : homCubic a b c = ∑ i : Fin 3, C (coeff i) * X i ^ 3 := by
    simp [homCubic, coeff, Fin.sum_univ_three]
  rw [hsum, ← Equiv.sum_comp e (fun i => C (coeff i) * X i ^ 3), Fin.sum_univ_three]

private def chartMap (a b c : ℚ) (j : Fin 3) :
    letI : GradedAlgebra ProjA := MvPolynomial.gradedAlgebra
    letI : GradedRing (QuotSub a b c) := quotGradedRing a b c
    ℚ →+* HomogeneousLocalization.Away (QuotSub a b c) (quotGradedHom a b c (X j)) :=
  letI : GradedAlgebra ProjA := MvPolynomial.gradedAlgebra
  letI : GradedRing (QuotSub a b c) := quotGradedRing a b c
  (HomogeneousLocalization.Away.map (quotGradedHom a b c) (X j)).comp
    ((HomogeneousLocalization.fromZeroRingHom ProjA (Submonoid.powers (X j))).comp
      (algebraMap ℚ (ProjA 0)))

private def chartEquiv (a b c : ℚ) (e : Fin 3 ≃ Fin 3) :
    letI : GradedAlgebra ProjA := MvPolynomial.gradedAlgebra
    letI : GradedRing (QuotSub a b c) := quotGradedRing a b c
    let coeff : Fin 3 → ℚ := ![a, b, c]
    CubicRing (coeff (e 0)) (coeff (e 1)) (coeff (e 2)) ≃+*
      HomogeneousLocalization.Away (QuotSub a b c) (quotGradedHom a b c (X (e 0))) := by
  let : GradedAlgebra ProjA := MvPolynomial.gradedAlgebra
  let : GradedRing (QuotSub a b c) := quotGradedRing a b c
  let coeff : Fin 3 → ℚ := ![a, b, c]
  let c₀ := coeff (e 0)
  let c₁ := coeff (e 1)
  let c₂ := coeff (e 2)
  let f := quotGradedHom a b c
  let I3 : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span {homCubic a b c}
  let I2 : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {cubicPoly c₀ c₁ c₂}
  let Q := CubicRing c₀ c₁ c₂
  let W := HomogeneousLocalization.Away (QuotSub a b c) (f (X (e 0)))
  have hX0_deg : (X (e 0) : MvPolynomial (Fin 3) ℚ) ∈ ProjA 1 := MvPolynomial.isHomogeneous_X ℚ (e 0)
  have hX1_deg : (X (e 1) : MvPolynomial (Fin 3) ℚ) ∈ ProjA 1 := MvPolynomial.isHomogeneous_X ℚ (e 1)
  have hX2_deg : (X (e 2) : MvPolynomial (Fin 3) ℚ) ∈ ProjA 1 := MvPolynomial.isHomogeneous_X ℚ (e 2)
  have hfX0_deg : f (X (e 0)) ∈ QuotSub a b c 1 := f.map_mem hX0_deg
  have hfX1_deg : f (X (e 1)) ∈ QuotSub a b c 1 := f.map_mem hX1_deg
  have hfX2_deg : f (X (e 2)) ∈ QuotSub a b c 1 := f.map_mem hX2_deg
  let uW : W := HomogeneousLocalization.Away.mk (QuotSub a b c) hfX0_deg 1 (f (X (e 1))) (by simpa using hfX1_deg)
  let vW : W := HomogeneousLocalization.Away.mk (QuotSub a b c) hfX0_deg 1 (f (X (e 2))) (by simpa using hfX2_deg)
  let cm : ℚ →+* W := chartMap a b c (e 0)
  have hcm (q : ℚ) : cm q = HomogeneousLocalization.Away.mk (QuotSub a b c) hfX0_deg 0 (f (C q))
      (by simpa using f.map_mem (MvPolynomial.isHomogeneous_C (Fin 3) q)) := by
    apply HomogeneousLocalization.val_injective
    rfl
  let fwdMv : MvPolynomial (Fin 2) ℚ →+* W := MvPolynomial.eval₂Hom cm ![uW, vW]
  have hfwd_ker : ∀ r ∈ I2, fwdMv r = 0 := by
    intro r hr
    have hle : I2 ≤ RingHom.ker fwdMv := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      change fwdMv (cubicPoly c₀ c₁ c₂) = 0
      simp only [cubicPoly, fwdMv, map_add, map_mul, map_pow, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one, hcm]
      apply HomogeneousLocalization.val_injective
      dsimp only [W]
      simp only [HomogeneousLocalization.val_add, HomogeneousLocalization.val_mul,
        HomogeneousLocalization.val_pow, HomogeneousLocalization.val_zero,
        HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk, uW, vW,
        Localization.mk_pow, Localization.mk_mul, Localization.add_mk]
      rw [← Localization.mk_zero (1 : Submonoid.powers (f (X (e 0)))),
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      have hF0 : f (C c₀ * X (e 0) ^ 3 + C c₁ * X (e 1) ^ 3 + C c₂ * X (e 2) ^ 3) = 0 :=
        (congrArg f (homCubic_perm a b c e)).symm.trans
          (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
      simp only [map_add, map_mul, map_pow] at hF0
      change 1 * (_ * _) = 1 * (_ * _)
      simp only [one_mul, Submonoid.coe_one, Submonoid.coe_mul, SubmonoidClass.coe_pow,
        pow_zero, pow_one, mul_zero]
      linear_combination (f (X (e 0)) ^ 3) * hF0
    exact hle hr
  let fwd : Q →+* W := Ideal.Quotient.lift I2 fwdMv hfwd_ker
  let img3 : Fin 3 → Q := fun i =>
    if e.symm i = 0 then 1
    else if e.symm i = 1 then Ideal.Quotient.mk I2 (X 0)
    else Ideal.Quotient.mk I2 (X 1)
  have himg0 : img3 (e 0) = 1 := by simp [img3]
  have himg1 : img3 (e 1) = Ideal.Quotient.mk I2 (X 0) := by simp [img3]
  have himg2 : img3 (e 2) = Ideal.Quotient.mk I2 (X 1) := by simp [img3]
  let dehom3 : MvPolynomial (Fin 3) ℚ →+* Q := MvPolynomial.eval₂Hom (algebraMap ℚ Q) img3
  have hdehom_ker : ∀ r ∈ I3, dehom3 r = 0 := by
    intro r hr
    have hle : I3 ≤ RingHom.ker dehom3 := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      change dehom3 (homCubic a b c) = 0
      rw [homCubic_perm a b c e]
      simp only [dehom3, map_add, map_mul, map_pow, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X', himg0, himg1, himg2, one_pow, mul_one]
      have h0 : Ideal.Quotient.mk I2 (cubicPoly c₀ c₁ c₂) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      have hmkC (q : ℚ) : Ideal.Quotient.mk I2 (C q) = algebraMap ℚ Q q := rfl
      simpa [cubicPoly, hmkC, map_add, map_mul, map_pow] using h0
    exact hle hr
  let dehomB : QuotR a b c →+* Q := Ideal.Quotient.lift I3 dehom3 hdehom_ker
  have hdehom_f (r : MvPolynomial (Fin 3) ℚ) : dehomB (f r) = dehom3 r := rfl
  have hdehom_X0 : dehomB (f (X (e 0))) = 1 := by
    rw [hdehom_f]
    simp [dehom3, himg0]
  have hdehom_den : ∀ y : Submonoid.powers (f (X (e 0))), dehomB y.1 = 1 := by
    rintro ⟨_, k, rfl⟩
    rw [map_pow, hdehom_X0, one_pow]
  let bwd : W →+* Q :=
    { toFun := fun w => Quotient.liftOn' w
        (fun c : HomogeneousLocalization.NumDenSameDeg (QuotSub a b c) (Submonoid.powers (f (X (e 0)))) =>
          dehomB c.num.1)
        (fun c₁ c₂ h => by
          have hloc : Localization.mk c₁.num.1 ⟨c₁.den.1, c₁.den_mem⟩ =
              Localization.mk c₂.num.1 ⟨c₂.den.1, c₂.den_mem⟩ := h
          rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hloc
          obtain ⟨t, ht⟩ := hloc
          have hmap := congrArg dehomB ht
          simp only [map_mul, hdehom_den t, hdehom_den ⟨c₁.den.1, c₁.den_mem⟩,
            hdehom_den ⟨c₂.den.1, c₂.den_mem⟩, one_mul] at hmap
          exact hmap)
      map_one' := by
        change dehomB 1 = 1
        exact map_one dehomB
      map_mul' := Quotient.ind₂' fun c₁ c₂ => by
        change dehomB (c₁.num.1 * c₂.num.1) = dehomB c₁.num.1 * dehomB c₂.num.1
        exact map_mul dehomB _ _
      map_zero' := by
        change dehomB 0 = 0
        exact map_zero dehomB
      map_add' := Quotient.ind₂' fun c₁ c₂ => by
        change dehomB (c₁.den.1 * c₂.num.1 + c₂.den.1 * c₁.num.1) = dehomB c₁.num.1 + dehomB c₂.num.1
        rw [map_add, map_mul, map_mul, hdehom_den ⟨c₁.den.1, c₁.den_mem⟩,
          hdehom_den ⟨c₂.den.1, c₂.den_mem⟩, one_mul, one_mul, add_comm] }
  have hbwd_mk (d : ℕ) (x : QuotR a b c) (hx : x ∈ QuotSub a b c (d • 1)) :
      bwd (HomogeneousLocalization.Away.mk (QuotSub a b c) hfX0_deg d x hx) = dehomB x := rfl
  have hleft : Function.LeftInverse bwd fwd := by
    have hcomp : bwd.comp fwd = RingHom.id Q := by
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro q
        simp only [RingHom.comp_apply]
        change bwd (fwd (Ideal.Quotient.mk I2 (C q))) = Ideal.Quotient.mk I2 (C q)
        have h1 : fwd (Ideal.Quotient.mk I2 (C q)) = cm q := by
          change fwdMv (C q) = cm q
          simp [fwdMv]
        rw [h1, hcm, hbwd_mk, hdehom_f]
        simp [dehom3]
        rfl
      · intro i
        fin_cases i
        · simp only [RingHom.comp_apply]
          change bwd (fwd (Ideal.Quotient.mk I2 (X 0))) = Ideal.Quotient.mk I2 (X 0)
          have h1 : fwd (Ideal.Quotient.mk I2 (X 0)) = uW := by
            change fwdMv (X 0) = uW
            simp [fwdMv]
          rw [h1, hbwd_mk, hdehom_f]
          simp [dehom3, himg1]
        · simp only [RingHom.comp_apply]
          change bwd (fwd (Ideal.Quotient.mk I2 (X 1))) = Ideal.Quotient.mk I2 (X 1)
          have h1 : fwd (Ideal.Quotient.mk I2 (X 1)) = vW := by
            change fwdMv (X 1) = vW
            simp [fwdMv]
          rw [h1, hbwd_mk, hdehom_f]
          simp [dehom3, himg2]
    exact fun x => RingHom.congr_fun hcomp x
  have hright : Function.RightInverse bwd fwd := by
    intro w
    obtain ⟨d, y, hy, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (QuotSub a b c) hfX0_deg w
    rw [hbwd_mk]
    obtain ⟨p, hp, hp_eq⟩ := hy
    have hfp : f p = y := hp_eq
    rw [show dehomB y = dehom3 p by rw [← hfp, hdehom_f]]
    -- Show fwd (dehom3 p) = Away.mk (f p) for homogeneous p of degree d
    have hp_deg : p.IsHomogeneous d := by simpa using hp
    have hmon_deg (m : Fin 3 →₀ ℕ) (hm : m ∈ p.support) : m.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp_deg (MvPolynomial.mem_support_iff.mp hm)
    have hmon_hom (m : Fin 3 →₀ ℕ) (hm : m ∈ p.support) :
        f (MvPolynomial.monomial m (p.coeff m)) ∈ QuotSub a b c (d • 1) := by
      simpa using f.map_mem (MvPolynomial.isHomogeneous_monomial (p.coeff m) (hmon_deg m hm))
    have hterm (m : Fin 3 →₀ ℕ) (hm : m ∈ p.support) :
        fwd (dehom3 (MvPolynomial.monomial m (p.coeff m))) =
          HomogeneousLocalization.Away.mk (QuotSub a b c) hfX0_deg d
            (f (MvPolynomial.monomial m (p.coeff m))) (hmon_hom m hm) := by
      have hmd : m (e 0) + m (e 1) + m (e 2) = d := by
        have h1 : m.degree = d := hmon_deg m hm
        have h2 : m.degree = ∑ i : Fin 3, m i := by
          rw [Finsupp.degree_apply,
            Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
        rw [h2, ← Equiv.sum_comp e m, Fin.sum_univ_three] at h1
        exact h1
      have hmon_eq : MvPolynomial.monomial m (p.coeff m) =
          C (p.coeff m) * X (e 0) ^ m (e 0) * X (e 1) ^ m (e 1) * X (e 2) ^ m (e 2) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          ← Equiv.prod_comp e (fun i => X i ^ m i), Fin.prod_univ_three]
        ring
      conv_lhs => rw [hmon_eq]
      simp only [dehom3, map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
        himg0, himg1, himg2, one_pow, mul_one]
      have hfwdC (q : ℚ) : fwd (algebraMap ℚ Q q) = cm q := by
        change fwdMv (C q) = cm q
        simp [fwdMv]
      have hfwdX0 : fwd (Ideal.Quotient.mk I2 (X 0)) = uW := by
        change fwdMv (X 0) = uW
        simp [fwdMv]
      have hfwdX1 : fwd (Ideal.Quotient.mk I2 (X 1)) = vW := by
        change fwdMv (X 1) = vW
        simp [fwdMv]
      rw [hfwdC, hfwdX0, hfwdX1, hcm]
      apply HomogeneousLocalization.val_injective
      dsimp only [W]
      simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
        HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk, uW, vW,
        Localization.mk_pow, Localization.mk_mul, hmon_eq]
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      change 1 * (_ * _) = 1 * (_ * _)
      simp only [one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow,
        pow_zero, pow_one, map_mul, map_pow]
      have hpow : f (X (e 0)) ^ d = f (X (e 0)) ^ m (e 0) * f (X (e 0)) ^ m (e 1) * f (X (e 0)) ^ m (e 2) := by
        rw [← pow_add, ← pow_add, hmd]
      rw [hpow]
      ring
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum, map_sum]
    have hsum_ind : ∀ (S : Finset (Fin 3 →₀ ℕ)) (hS : S ⊆ p.support),
        (∑ m ∈ S, fwd (dehom3 (MvPolynomial.monomial m (p.coeff m)))) =
          HomogeneousLocalization.Away.mk (QuotSub a b c) hfX0_deg d
            (f (∑ m ∈ S, MvPolynomial.monomial m (p.coeff m)))
            (by
              rw [map_sum]
              exact sum_mem (fun m hm => hmon_hom m (hS hm))) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty =>
        intro _
        apply HomogeneousLocalization.val_injective
        simp [HomogeneousLocalization.Away.mk, Localization.mk_zero]
      | insert m S hm ih =>
        intro hS
        rw [Finset.sum_insert hm, hterm m (hS (Finset.mem_insert_self m S)),
          ih (fun m' hm' => hS (Finset.mem_insert_of_mem hm'))]
        apply HomogeneousLocalization.val_injective
        dsimp only [W]
        simp only [HomogeneousLocalization.val_add, HomogeneousLocalization.Away.mk,
          HomogeneousLocalization.val_mk, Localization.add_mk_self, Finset.sum_insert hm, map_add]
    rw [hsum_ind p.support (Finset.Subset.refl _)]
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk, ← MvPolynomial.as_sum p, hfp]
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := hleft
      right_inv := hright
      map_mul' := fwd.map_mul
      map_add' := fwd.map_add }

private lemma chartEquiv_comp_algebraMap (a b c : ℚ) (e : Fin 3 ≃ Fin 3) :
    letI : GradedAlgebra ProjA := MvPolynomial.gradedAlgebra
    letI : GradedRing (QuotSub a b c) := quotGradedRing a b c
    let coeff : Fin 3 → ℚ := ![a, b, c]
    (chartEquiv a b c e).toRingHom.comp (algebraMap ℚ (CubicRing (coeff (e 0)) (coeff (e 1)) (coeff (e 2)))) =
      chartMap a b c (e 0) := by
  let : GradedAlgebra ProjA := MvPolynomial.gradedAlgebra
  let : GradedRing (QuotSub a b c) := quotGradedRing a b c
  apply RingHom.ext
  intro q
  exact MvPolynomial.eval₂Hom_C (chartMap a b c (e 0)) _ q

private lemma exists_chartEquiv_aux (a b c : ℚ) (e : Fin 3 ≃ Fin 3) (j : Fin 3) (hj : e 0 = j) :
    letI : GradedAlgebra ProjA := MvPolynomial.gradedAlgebra
    letI : GradedRing (QuotSub a b c) := quotGradedRing a b c
    let coeff : Fin 3 → ℚ := ![a, b, c]
    ∃ eqv : CubicRing (coeff (e 0)) (coeff (e 1)) (coeff (e 2)) ≃+*
        HomogeneousLocalization.Away (QuotSub a b c) (quotGradedHom a b c (X j)),
      eqv.toRingHom.comp (algebraMap ℚ _) = chartMap a b c j := by
  subst hj
  exact ⟨chartEquiv a b c e, chartEquiv_comp_algebraMap a b c e⟩

/-! ### Part 5: Putting it all together for `mo-327948.R1.H1` -/

private lemma irrelevant_le_span_X :
    letI : GradedAlgebra ProjA := MvPolynomial.gradedAlgebra
    (HomogeneousIdeal.irrelevant ProjA).toIdeal ≤
      Ideal.span (Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℚ)) := by
  let : GradedAlgebra ProjA := MvPolynomial.gradedAlgebra
  intro p hp
  have hp0 : MvPolynomial.homogeneousComponent 0 p = 0 := by
    have h0 : ((DirectSum.decompose ProjA p 0 : ProjA 0) : MvPolynomial (Fin 3) ℚ) = 0 :=
      (HomogeneousIdeal.mem_irrelevant_iff ProjA p).mp hp
    rwa [decompose_eq_homogeneousComponent p 0] at h0
  have hc0 : p.coeff 0 = 0 := by
    have := congrArg (MvPolynomial.coeff 0) hp0
    simpa using this
  have hp_sum : p = ∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s) := MvPolynomial.as_sum p
  rw [hp_sum]
  apply Ideal.sum_mem
  intro s hs
  have hs0 : s ≠ 0 := by
    intro h
    subst h
    exact MvPolynomial.mem_support_iff.mp hs hc0
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, s i ≠ 0 := by
    by_contra h
    push Not at h
    exact hs0 (Finsupp.ext h)
  have hmon : MvPolynomial.monomial s (p.coeff s) =
      X i * MvPolynomial.monomial (s - Finsupp.single i 1) (p.coeff s) := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    exact congrArg (fun u => MvPolynomial.monomial u (p.coeff s)) (by
      ext j
      by_cases hji : j = i
      · subst hji; simp; omega
      · simp [Finsupp.single_eq_of_ne hji])
  rw [hmon]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

private def cyclicPerm (j : Fin 3) : Fin 3 ≃ Fin 3 :=
  Equiv.addLeft j

private lemma cyclicPerm_zero (j : Fin 3) : cyclicPerm j 0 = j := by
  simp [cyclicPerm]

theorem h1_proof : OMA.R_mo_327948_R1.H1 := by
  dsimp only [OMA.R_mo_327948_R1.H1]
  let : GradedAlgebra ProjA := MvPolynomial.gradedAlgebra
  intro a b c ha hb hc
  let : GradedRing (QuotSub a b c) := quotGradedRing a b c
  let f := quotGradedHom a b c
  let hf := quotGradedHom_irrelevant a b c
  let T : Over Base := Over.mk (Proj.map f hf ≫ (projectiveSpace 2).hom)
  let iMor : T ⟶ projectiveSpace 2 := Over.homMk (Proj.map f hf) rfl
  have hfX_deg (j : Fin 3) : f (X j) ∈ QuotSub a b c 1 := f.map_mem (MvPolynomial.isHomogeneous_X ℚ j)
  have hirrB : (HomogeneousIdeal.irrelevant (QuotSub a b c)).toIdeal ≤
      Ideal.span (Set.range (fun j : Fin 3 => f (X j))) := by
    refine le_trans (show (HomogeneousIdeal.irrelevant (QuotSub a b c)).toIdeal ≤
      ((HomogeneousIdeal.irrelevant ProjA).map f).toIdeal from hf) ?_
    change (HomogeneousIdeal.irrelevant ProjA).toIdeal.map f.toRingHom ≤ _
    have hr : (Set.range (fun j : Fin 3 => f (X j))) = f.toRingHom '' Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℚ) := by
      ext y
      simp
    rw [hr, ← Ideal.map_span]
    exact Ideal.map_mono irrelevant_le_span_X
  let 𝒰 : (Proj (QuotSub a b c)).AffineOpenCover :=
    Proj.affineOpenCoverOfIrrelevantLESpan (QuotSub a b c) (fun j : Fin 3 => f (X j))
      hfX_deg (fun _ => Nat.zero_lt_one) hirrB
  have hchart_comp (j : Fin 3) :
      Proj.awayι (QuotSub a b c) (f (X j)) (hfX_deg j) Nat.zero_lt_one ≫ T.hom =
        Spec.map (CommRingCat.ofHom (chartMap a b c j)) := by
    have hXj : (X j : MvPolynomial (Fin 3) ℚ) ∈ ProjA 1 := MvPolynomial.isHomogeneous_X ℚ j
    change Proj.awayι (QuotSub a b c) (f (X j)) (hfX_deg j) Nat.zero_lt_one ≫
      Proj.map f hf ≫ Proj.toSpecZero ProjA ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (ProjA 0))) = _
    rw [Proj.awayι_comp_map_assoc f hf Nat.zero_lt_one (X j) hXj,
      Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
    rfl
  have hsmooth : Smooth T.hom := by
    have : ∀ j : 𝒰.openCover.I₀, IsAffine (𝒰.openCover.X j) := fun j =>
      inferInstanceAs (IsAffine (Spec _))
    apply HasRingHomProperty.of_source_openCover (P := @Smooth) 𝒰.openCover
    intro j
    rw [← HasRingHomProperty.iff_of_isAffine (P := @Smooth)]
    change Smooth (Proj.awayι (QuotSub a b c) (f (X j)) (hfX_deg j) Nat.zero_lt_one ≫ T.hom)
    rw [hchart_comp j, HasRingHomProperty.Spec_iff (P := @Smooth)]
    let e := cyclicPerm j
    have he0 : e 0 = j := cyclicPerm_zero j
    let coeff : Fin 3 → ℚ := ![a, b, c]
    have hcoeff_ne (r : Fin 3) : coeff r ≠ 0 := by fin_cases r <;> assumption
    have hsm_cubic : RingHom.Smooth (algebraMap ℚ (CubicRing (coeff (e 0)) (coeff (e 1)) (coeff (e 2)))) :=
      smooth_diag_cubic _ _ _ (hcoeff_ne (e 0)) (hcoeff_ne (e 1)) (hcoeff_ne (e 2))
    obtain ⟨eqv, hcomp⟩ := exists_chartEquiv_aux a b c e j he0
    change RingHom.Smooth (chartMap a b c j)
    rw [← hcomp]
    exact RingHom.Smooth.respectsIso.1 _ eqv hsm_cubic
  have hrange : Set.range (fun t : T.left => (show ProjectiveSpectrum ProjA from iMor.left t)) =
      ProjectiveSpectrum.zeroLocus ProjA {homCubic a b c} := by
    have h := range_comap_zeroLocus a b c ∅
    change Set.range (ProjectiveSpectrum.comap f hf) = ProjectiveSpectrum.zeroLocus ProjA {homCubic a b c}
    rw [← Set.image_univ]
    simpa [ProjectiveSpectrum.zeroLocus_empty] using h
  refine ⟨T, ⟨hsmooth, iMor, isClosedImmersion_projMap a b c, hrange⟩, ?_⟩
  constructor
  · rintro ⟨s, hs⟩
    let pt0 : Base := ⟨⊥, Ideal.isPrime_bot⟩
    have hcov := 𝒰.openCover.covers (s pt0)
    let j : Fin 3 := 𝒰.openCover.idx (s pt0)
    have hj_mem : s pt0 ∈ Set.range (Proj.awayι (QuotSub a b c) (f (X j)) (hfX_deg j) Nat.zero_lt_one) := hcov
    have hrange_s : Set.range s ⊆ Set.range (Proj.awayι (QuotSub a b c) (f (X j)) (hfX_deg j) Nat.zero_lt_one) := by
      rintro _ ⟨q, rfl⟩
      have hq : q = pt0 := by
        apply PrimeSpectrum.ext
        exact (Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top
      rw [hq]
      exact hj_mem
    let t : Base ⟶ Spec (CommRingCat.of (HomogeneousLocalization.Away (QuotSub a b c) (f (X j)))) :=
      IsOpenImmersion.lift (Proj.awayι (QuotSub a b c) (f (X j)) (hfX_deg j) Nat.zero_lt_one) s hrange_s
    have ht_fac : t ≫ Proj.awayι (QuotSub a b c) (f (X j)) (hfX_deg j) Nat.zero_lt_one = s :=
      IsOpenImmersion.lift_fac _ _ _
    let ψ : HomogeneousLocalization.Away (QuotSub a b c) (f (X j)) →+* ℚ := (Spec.preimage t).hom
    have hψ_comp : ψ.comp (chartMap a b c j) = RingHom.id ℚ := by
      have hspec : Spec.map (Spec.preimage t) ≫ Spec.map (CommRingCat.ofHom (chartMap a b c j)) = 𝟙 Base := by
        rw [Spec.map_preimage, ← hchart_comp j, ← Category.assoc, ht_fac, hs]
      rw [← Spec.map_comp, ← Spec.map_id] at hspec
      have hring := Spec.map_injective hspec
      exact congrArg CommRingCat.Hom.hom hring
    let e := cyclicPerm j
    have he0 : e 0 = j := cyclicPerm_zero j
    let coeff : Fin 3 → ℚ := ![a, b, c]
    obtain ⟨eqv, heqv_comp⟩ := exists_chartEquiv_aux a b c e j he0
    let φ : CubicRing (coeff (e 0)) (coeff (e 1)) (coeff (e 2)) →+* ℚ := ψ.comp eqv.toRingHom
    have hφ_rat (q : ℚ) : φ (algebraMap ℚ _ q) = q := by
      have h1 : eqv (algebraMap ℚ _ q) = chartMap a b c j q := RingHom.congr_fun heqv_comp q
      change ψ (eqv (algebraMap ℚ _ q)) = q
      rw [h1]
      exact RingHom.congr_fun hψ_comp q
    let I2 : Ideal (MvPolynomial (Fin 2) ℚ) :=
      Ideal.span {cubicPoly (coeff (e 0)) (coeff (e 1)) (coeff (e 2))}
    let u := φ (Ideal.Quotient.mk I2 (X 0))
    let v := φ (Ideal.Quotient.mk I2 (X 1))
    have hrel : coeff (e 0) + coeff (e 1) * u ^ 3 + coeff (e 2) * v ^ 3 = 0 := by
      have h0 : Ideal.Quotient.mk I2
          (C (coeff (e 0)) + C (coeff (e 1)) * X 0 ^ 3 + C (coeff (e 2)) * X 1 ^ 3) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      have h1 := congrArg φ h0
      have hmkC (q : ℚ) : Ideal.Quotient.mk I2 (C q) = algebraMap ℚ _ q := rfl
      simp only [map_add, map_mul, map_pow, map_zero] at h1
      rw [hmkC, hmkC, hmkC, hφ_rat, hφ_rat, hφ_rat] at h1
      exact h1
    let pt : Fin 3 → ℚ := fun k =>
      if e.symm k = 0 then 1
      else if e.symm k = 1 then u
      else v
    refine ⟨pt 0, pt 1, pt 2, ?_, ?_⟩
    · have hpt_j : pt j ≠ 0 := by
        have : pt j = 1 := by simp [pt, ← he0]
        rw [this]
        exact one_ne_zero
      generalize j = k at hpt_j
      fin_cases k
      · exact Or.inl hpt_j
      · exact Or.inr (Or.inl hpt_j)
      · exact Or.inr (Or.inr hpt_j)
    · have hsum : a * pt 0 ^ 3 + b * pt 1 ^ 3 + c * pt 2 ^ 3 =
          ∑ k : Fin 3, coeff k * pt k ^ 3 := by
        simp [coeff, Fin.sum_univ_three]
      rw [hsum, ← Equiv.sum_comp e (fun k => coeff k * pt k ^ 3), Fin.sum_univ_three]
      simp only [pt, Equiv.symm_apply_apply, ↓reduceIte, one_pow, mul_one]
      exact hrel
  · rintro ⟨x, y, z, hne, hxyz⟩
    let pt : Fin 3 → ℚ := ![x, y, z]
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, pt j ≠ 0 := by
      rcases hne with hx | hy | hz
      · exact ⟨0, hx⟩
      · exact ⟨1, hy⟩
      · exact ⟨2, hz⟩
    let e := cyclicPerm j
    have he0 : e 0 = j := cyclicPerm_zero j
    let coeff : Fin 3 → ℚ := ![a, b, c]
    let u := pt (e 1) / pt (e 0)
    let v := pt (e 2) / pt (e 0)
    have hpt0 : pt (e 0) ≠ 0 := by rwa [he0]
    have hrel : coeff (e 0) + coeff (e 1) * u ^ 3 + coeff (e 2) * v ^ 3 = 0 := by
      have hsum : ∑ k : Fin 3, coeff k * pt k ^ 3 = 0 := by
        simpa [coeff, pt, Fin.sum_univ_three] using hxyz
      rw [← Equiv.sum_comp e (fun k => coeff k * pt k ^ 3), Fin.sum_univ_three] at hsum
      dsimp only [u, v]
      field_simp [hpt0]
      linear_combination hsum
    let I2 : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {cubicPoly (coeff (e 0)) (coeff (e 1)) (coeff (e 2))}
    let ev2 : MvPolynomial (Fin 2) ℚ →+* ℚ := MvPolynomial.eval₂Hom (RingHom.id ℚ) ![u, v]
    have hker2 : ∀ r ∈ I2, ev2 r = 0 := by
      intro r hr
      have hle : I2 ≤ RingHom.ker ev2 := by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        change ev2 (cubicPoly (coeff (e 0)) (coeff (e 1)) (coeff (e 2))) = 0
        simpa [cubicPoly, ev2, map_add, map_mul, map_pow] using hrel
      exact hle hr
    let φ : CubicRing (coeff (e 0)) (coeff (e 1)) (coeff (e 2)) →+* ℚ := Ideal.Quotient.lift I2 ev2 hker2
    have hφ_rat (q : ℚ) : φ (algebraMap ℚ _ q) = q := by
      change ev2 (C q) = q
      simp [ev2]
    obtain ⟨eqv, heqv_comp⟩ := exists_chartEquiv_aux a b c e j he0
    let ψ : HomogeneousLocalization.Away (QuotSub a b c) (f (X j)) →+* ℚ := φ.comp eqv.symm.toRingHom
    have hψ_comp : ψ.comp (chartMap a b c j) = RingHom.id ℚ := by
      ext q
      have h1 : eqv (algebraMap ℚ _ q) = chartMap a b c j q := RingHom.congr_fun heqv_comp q
      change φ (eqv.symm (chartMap a b c j q)) = q
      rw [← h1, eqv.symm_apply_apply, hφ_rat]
    refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ Proj.awayι (QuotSub a b c) (f (X j)) (hfX_deg j) Nat.zero_lt_one, ?_⟩
    rw [Category.assoc, hchart_comp j, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (ψ.comp (chartMap a b c j))) = 𝟙 Base
    rw [hψ_comp]
    exact Spec.map_id _

end OMA.Mo327948H1Aux

theorem OMA.solution : OMA.R_mo_327948_R1.H1 := OMA.Mo327948H1Aux.h1_proof
