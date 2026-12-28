import OMAReductions.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07) & sphere-eversion (9c53f91e); see mo-78026.R1. -/
namespace OAI
section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.PeriodicExpansion
open CovarianceCorrector
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem mixed_profile_of_coefficients {F : A → E} (hF : ContDiff ℝ ∞ F)
    (U : ℕ → Family A E) (ℓ : A →L[ℝ] ℝ) (n : ℕ) {dx dy : A}
    (hx : ℓ dx = 1) (hy : ℓ dy = 0) {z C : ℝ} {p : A}
    (hz : 0 < z) (hz1 : z ≤ 1) (hC : 0 ≤ C)
    (hU : ∀ i < n+1, ‖(((U i).slow dx).slow dy).fastValue ℓ z p‖ ≤ C)
    (hA : ∀ i < n+1, ‖((U i).angle.slow dy).fastValue ℓ z p‖ ≤ C) :
    ‖directionalMap (directionalMap (finiteAnsatz F U ℓ (n+1) z) dx) dy p-
      (directionalMap (directionalMap F dx) dy p+((U 0).angle.slow dy).fastValue ℓ z p)‖ ≤
        (2*(n+1)*C)*z := by
  have he : directionalMap (directionalMap (finiteAnsatz F U ℓ (n+1) z) dx) dy p-
      (directionalMap (directionalMap F dx) dy p+((U 0).angle.slow dy).fastValue ℓ z p) =
      z • phaseSum (fun i => ((U i).slow dx).slow dy) ℓ (n+1) z p+
        (phaseSum (fun i => (U i).angle.slow dy) ℓ (n+1) z p-
          ((U 0).angle.slow dy).fastValue ℓ z p) := by
    rw [finiteAnsatz_second_transverse hF U ℓ (n+1) hz.ne' dx hy]
    simp only [hx,one_smul]
    abel
  rw [he]
  have hs := phaseSum_bound_of_coefficients (fun i => ((U i).slow dx).slow dy)
    ℓ (n+1) hz.le hz1 hC hU
  have ha := phaseSum_tail_bound_of_coefficients (fun i => (U i).angle.slow dy)
    ℓ n hz.le hz1 hC hA
  calc
    _ ≤ ‖z • phaseSum (fun i => ((U i).slow dx).slow dy) ℓ (n+1) z p‖+
        ‖phaseSum (fun i => (U i).angle.slow dy) ℓ (n+1) z p-
          ((U 0).angle.slow dy).fastValue ℓ z p‖ := norm_add_le _ _
    _ ≤ z*((n+1 : ℕ)*C)+(n*C)*z := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hz]
      exact add_le_add (mul_le_mul_of_nonneg_left hs hz.le) ha
    _ ≤ (2*(n+1)*C)*z := by
      push_cast
      nlinarith [mul_nonneg hC hz.le]
theorem scaled_longitudinal_profile_of_coefficients {F : A → E} (hF : ContDiff ℝ ∞ F)
    (U : ℕ → Family A E) (ℓ : A →L[ℝ] ℝ) (n : ℕ) {dx : A}
    (hx : ℓ dx = 1) {z C : ℝ} {p : A} (hz : 0 < z) (hz1 : z ≤ 1) (hC : 0 ≤ C)
    (hFxx : ‖directionalMap (directionalMap F dx) dx p‖ ≤ C)
    (hss : ∀ i < n+1, ‖(((U i).slow dx).slow dx).fastValue ℓ z p‖ ≤ C)
    (hsa : ∀ i < n+1, ‖((U i).slow dx).angle.fastValue ℓ z p‖ ≤ C)
    (has : ∀ i < n+1, ‖((U i).angle.slow dx).fastValue ℓ z p‖ ≤ C)
    (haa : ∀ i < n+1, ‖(U i).angle.angle.fastValue ℓ z p‖ ≤ C) :
    ‖z • directionalMap (directionalMap (finiteAnsatz F U ℓ (n+1) z) dx) dx p-
      (U 0).angle.angle.fastValue ℓ z p‖ ≤ (4*(n+1)*C)*z := by
  have hs := phaseSum_bound_of_coefficients (fun i => ((U i).slow dx).slow dx)
    ℓ (n+1) hz.le hz1 hC hss
  have ha := phaseSum_bound_of_coefficients (fun i => ((U i).slow dx).angle)
    ℓ (n+1) hz.le hz1 hC hsa
  have hb := phaseSum_bound_of_coefficients (fun i => (U i).angle.slow dx)
    ℓ (n+1) hz.le hz1 hC has
  have ht := phaseSum_tail_bound_of_coefficients (fun i => (U i).angle.angle)
    ℓ n hz.le hz1 hC haa
  simp only [Nat.cast_add,Nat.cast_one] at hs ha hb ht
  have hscaled : ‖z • phaseSum (fun i => ((U i).slow dx).slow dx) ℓ (n+1) z p‖ ≤ (n+1)*C := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hz]
    exact (mul_le_mul_of_nonneg_left hs hz.le).trans
      (mul_le_of_le_one_left (mul_nonneg (show (0 : ℝ) ≤ (n : ℝ)+1 by positivity) hC) hz1)
  have hi : ‖directionalMap (directionalMap F dx) dx p+
      z • phaseSum (fun i => ((U i).slow dx).slow dx) ℓ (n+1) z p+
      phaseSum (fun i => ((U i).slow dx).angle) ℓ (n+1) z p+
      phaseSum (fun i => (U i).angle.slow dx) ℓ (n+1) z p‖ ≤ C+3*((n+1)*C) := by
    have hh := (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add hFxx hscaled)) ha)) hb)
    linarith
  have he : z • directionalMap (directionalMap (finiteAnsatz F U ℓ (n+1) z) dx) dx p-
      (U 0).angle.angle.fastValue ℓ z p =
      z • (directionalMap (directionalMap F dx) dx p+
        z • phaseSum (fun i => ((U i).slow dx).slow dx) ℓ (n+1) z p+
        phaseSum (fun i => ((U i).slow dx).angle) ℓ (n+1) z p+
        phaseSum (fun i => (U i).angle.slow dx) ℓ (n+1) z p)+
      (phaseSum (fun i => (U i).angle.angle) ℓ (n+1) z p-
        (U 0).angle.angle.fastValue ℓ z p) := by
    rw [finiteAnsatz_second_longitudinal hF U ℓ (n+1) hz.ne' hx]
    abel
  rw [he]
  calc
    _ ≤ ‖z • (directionalMap (directionalMap F dx) dx p+
        z • phaseSum (fun i => ((U i).slow dx).slow dx) ℓ (n+1) z p+
        phaseSum (fun i => ((U i).slow dx).angle) ℓ (n+1) z p+
        phaseSum (fun i => (U i).angle.slow dx) ℓ (n+1) z p)‖+
      ‖phaseSum (fun i => (U i).angle.angle) ℓ (n+1) z p-
        (U 0).angle.angle.fastValue ℓ z p‖ := norm_add_le _ _
    _ ≤ z*(C+3*((n+1)*C))+(n*C)*z := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hz]
      exact add_le_add (mul_le_mul_of_nonneg_left hi hz.le) ht
    _ = (4*(n+1)*C)*z := by ring
end ClosedSurfaceR4.PeriodicExpansion
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.LocalPeriodicExpansion
open CovarianceCorrector JetPolynomial
lemma global_angle_eq_local_of_eqOn {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {O : TopologicalSpace.Opens A}
    (W : PeriodicExpansion.Family A E) (U : Family O E)
    (hW : ∀ p ∈ O, ∀ t : Period, W.val p t = U.val p t)
    {p : A} (hp : p ∈ O) (t : Period) : W.angle.val p t = U.angle.val p t := by
  refine Quotient.inductionOn' t ?_
  intro s
  rw [PeriodicExpansion.Family.angle_apply,Family.angle_apply U hp]
  have he : (fun z : A × ℝ => W.val z.1 (z.2 : Period)) =ᶠ[nhds (p,s)]
      (fun z => U.val z.1 (z.2 : Period)) := by
    filter_upwards [(O.isOpen.prod isOpen_univ).mem_nhds ⟨hp,mem_univ s⟩] with z hz
    exact hW z.1 hz.1 (z.2 : Period)
  exact congrArg (fun L : (A × ℝ) →L[ℝ] E => L (0,1)) he.fderiv_eq
public def globalCoefficientDerivative (W : PeriodicExpansion.Family Base JetVelocityCoordinates.Euclidean)
    (k : Fin 3) : PeriodicExpansion.Family Base JetVelocityCoordinates.Euclidean :=
  ![W.slow (coordinateVector 0),W.slow (coordinateVector 1),W.angle] k
lemma global_coefficientDerivative_eq_local {S : TopologicalSpace.Opens Base}
    (W : PeriodicExpansion.Family Base JetVelocityCoordinates.Euclidean)
    (U : Family S JetVelocityCoordinates.Euclidean)
    (hW : ∀ p ∈ S, ∀ t : Period, W.val p t = U.val p t)
    (k : Fin 3) {p : Base} (hp : p ∈ S) (t : Period) :
    (globalCoefficientDerivative W k).val p t =
      (VectorExpression.coefficientFamilyDerivative U k).val p t := by
  fin_cases k
  · exact global_slow_eq_local_of_eqOn W U hW _ hp t
  · exact global_slow_eq_local_of_eqOn W U hW _ hp t
  · exact global_angle_eq_local_of_eqOn W U hW hp t
lemma global_second_coefficientDerivative_eq_local {S : TopologicalSpace.Opens Base}
    (W : PeriodicExpansion.Family Base JetVelocityCoordinates.Euclidean)
    (U : Family S JetVelocityCoordinates.Euclidean) (hW : W.val = U.val)
    (k j : Fin 3) {p : Base} (hp : p ∈ S) (t : Period) :
    (globalCoefficientDerivative (globalCoefficientDerivative W k) j).val p t =
      (VectorExpression.coefficientFamilyDerivative
        (VectorExpression.coefficientFamilyDerivative U k) j).val p t := by
  apply global_coefficientDerivative_eq_local _ _ _ j hp t
  intro q hq r
  exact global_coefficientDerivative_eq_local W U (by intro q _ t; rw [hW]) k hq r
end ClosedSurfaceR4.LocalPeriodicExpansion
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open JetPolynomial JetVelocityCoordinates LocalPeriodicExpansion CovarianceCorrector WeightedEstimates
variable {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
theorem uniform_mixed_profile {S : TopologicalSpace.Opens JetPolynomial.Base}
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (n : ℕ) (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hx : ℓ (coordinateVector 0) = 1) (hy : ℓ (coordinateVector 1) = 0) :
    ∃ loss : ℕ, ∀ B : ℝ, 1 ≤ B → ∃ D : ℝ, 0 ≤ D ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (_hG : ContDiff ℝ ∞ G),
      MapsTo (lowJet G) S Q → ∀ (s z : ℝ), 0 < z → z ≤ s → s ≤ 1 →
      WeightedBound S s ((2*n+2)+2) B (lowJet G) →
      ∀ U : ℕ → Family S Euclidean,
        (∀ i, ContDiff ℝ ∞ (fun y : JetPolynomial.Base × ℝ => (U i).val y.1 (y.2 : Period))) →
        (∀ i, VectorExpression.Represents G (l.coefficientExpressions n i) (U i)) →
      ∀ p ∈ S,
        let F := fun q => JetVelocityCoordinates.toEuclidean (G q)
        let f := finiteAnsatz F U ℓ (n+1) z
        ‖PeriodicExpansion.directionalMap (PeriodicExpansion.directionalMap f (coordinateVector 0))
            (coordinateVector 1) p-
          (PeriodicExpansion.directionalMap (PeriodicExpansion.directionalMap F (coordinateVector 0))
            (coordinateVector 1) p+((U 0).angle.slow (coordinateVector 1)).fastValue ℓ z p)‖ ≤
          D*z/s^loss := by
  obtain ⟨loss,hb⟩ := VectorExpression.compact_coefficient_two_jets (S := S) O.isOpen hQ hQO
    (l.coefficientExpressions n) (n+1) (2*n+2) (by omega)
    (fun i _ => l.coefficientExpressions_smooth n i)
    (fun i hi a => (MetricPolynomial.coefficients_order _ _ _ _ _ 0 1 n i a).trans (by omega)) ℓ
  refine ⟨loss,?_⟩
  intro B hB
  obtain ⟨D,hD,hd⟩ := hb B hB
  refine ⟨2*(n+1)*D,mul_nonneg (by positivity) hD,?_⟩
  intro G hG hGQ s z hz hzs hs1 hGb U hU hrep p hp
  let W := globalCoefficients U hU
  have hc := hd G s z hz hzs hs1 hG hGQ hGb U (fun i _ => hrep i)
  have hC : 0 ≤ D/s^loss := div_nonneg hD (pow_nonneg (hz.le.trans hzs) _)
  have hss (i : ℕ) (hi : i < n+1) :
      ‖(((W i).slow (coordinateVector 0)).slow (coordinateVector 1)).fastValue ℓ z p‖ ≤ D/s^loss := by
    change ‖(globalCoefficientDerivative (globalCoefficientDerivative (W i) 0) 1).val p
      ((ℓ p/z : ℝ) : Period)‖ ≤ _
    rw [global_second_coefficientDerivative_eq_local (W i) (U i) rfl 0 1 hp]
    exact (hc i hi 0 1 p hp).2
  have has (i : ℕ) (hi : i < n+1) :
      ‖((W i).angle.slow (coordinateVector 1)).fastValue ℓ z p‖ ≤ D/s^loss := by
    change ‖(globalCoefficientDerivative (globalCoefficientDerivative (W i) 2) 1).val p
      ((ℓ p/z : ℝ) : Period)‖ ≤ _
    rw [global_second_coefficientDerivative_eq_local (W i) (U i) rfl 2 1 hp]
    exact (hc i hi 2 1 p hp).2
  have hout := PeriodicExpansion.mixed_profile_of_coefficients
    (JetVelocityCoordinates.toEuclidean.contDiff.comp hG) W ℓ n hx hy hz (hzs.trans hs1) hC hss has
  have he : (2*((n : ℝ)+1))*(D/s^loss)*z = (2*((n : ℝ)+1))*D*z/s^loss := by ring
  rw [he] at hout
  have hlead : ((W 0).angle.slow (coordinateVector 1)).fastValue ℓ z p =
      ((U 0).angle.slow (coordinateVector 1)).fastValue ℓ z p :=
    global_second_coefficientDerivative_eq_local (W 0) (U 0) rfl 2 1 hp _
  rw [hlead] at hout
  simpa only [W,globalCoefficients_finiteAnsatz,Function.comp_def,
    Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using hout
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.JetVelocityCoordinates
open JetPolynomial
lemma slot_x_derivative {G : Base → JetPolynomial.Space} (hG : ContDiff ℝ ∞ G) (p : Base) :
    fderiv ℝ (fun q => slot 1 (lowJet G q)) p (coordinateVector 0) = slot 3 (lowJet G p) := by
  funext a
  have hs := (slot_smooth 1).comp (lowJet_smooth hG)
  have he := congrArg (fun L : Base →L[ℝ] ℝ => L (coordinateVector 0))
    (fderiv_apply (hs.differentiable (by simp) p) a)
  calc
    _ = fderiv ℝ (fun q => lowJet G q (.inr (1,a))) p (coordinateVector 0) := he.symm
    _ = lowDerivative G 0 p (.inr (1,a)) := lowJet_coordinate_derivative G 0 _ p
    _ = slot 3 (lowJet G p) a := rfl
lemma euclidean_x_derivative {G : Base → JetPolynomial.Space} (hG : ContDiff ℝ ∞ G) (p : Base) :
    fderiv ℝ (fun q => JetVelocityCoordinates.toEuclidean (slot 1 (lowJet G q))) p
      (coordinateVector 0) = JetVelocityCoordinates.toEuclidean (slot 3 (lowJet G p)) := by
  have hs := (slot_smooth 1).comp (lowJet_smooth hG)
  have hd := (JetVelocityCoordinates.toEuclidean.hasFDerivAt.comp p
    (hs.differentiable (by simp) p).hasFDerivAt).fderiv
  calc
    _ = JetVelocityCoordinates.toEuclidean
        (fderiv ℝ (fun q => slot 1 (lowJet G q)) p (coordinateVector 0)) :=
      congrArg (fun L : Base →L[ℝ] Euclidean => L (coordinateVector 0)) hd
    _ = _ := congrArg JetVelocityCoordinates.toEuclidean (slot_x_derivative hG p)
lemma norm_slot_le (j : Fin 7) (J : LowJet) : ‖slot j J‖ ≤ ‖J‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg J)).mpr
  intro a
  exact norm_le_pi_norm J (.inr (j,a))
end ClosedSurfaceR4.JetVelocityCoordinates
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open JetPolynomial JetVelocityCoordinates LocalPeriodicExpansion CovarianceCorrector WeightedEstimates
variable {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
theorem uniform_scaled_longitudinal_profile {S : TopologicalSpace.Opens JetPolynomial.Base}
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (n : ℕ) (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (hx : ℓ (coordinateVector 0) = 1) :
    ∃ loss : ℕ, ∀ B : ℝ, 1 ≤ B → ∃ D : ℝ, 0 ≤ D ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (_hG : ContDiff ℝ ∞ G),
      MapsTo (lowJet G) S Q → ∀ (s z : ℝ), 0 < z → z ≤ s → s ≤ 1 →
      WeightedBound S s ((2*n+2)+2) B (lowJet G) →
      ∀ U : ℕ → Family S Euclidean,
        (∀ i, ContDiff ℝ ∞ (fun y : JetPolynomial.Base × ℝ => (U i).val y.1 (y.2 : Period))) →
        (∀ i, VectorExpression.Represents G (l.coefficientExpressions n i) (U i)) →
      ∀ p ∈ S,
        let F := fun q => JetVelocityCoordinates.toEuclidean (G q)
        let f := finiteAnsatz F U ℓ (n+1) z
        ‖z • PeriodicExpansion.directionalMap (PeriodicExpansion.directionalMap f (coordinateVector 0))
            (coordinateVector 0) p-(U 0).angle.angle.fastValue ℓ z p‖ ≤ D*z/s^loss := by
  obtain ⟨loss,hb⟩ := VectorExpression.compact_coefficient_two_jets (S := S) O.isOpen hQ hQO
    (l.coefficientExpressions n) (n+1) (2*n+2) (by omega)
    (fun i _ => l.coefficientExpressions_smooth n i)
    (fun i hi a => (MetricPolynomial.coefficients_order _ _ _ _ _ 0 1 n i a).trans (by omega)) ℓ
  refine ⟨loss,?_⟩
  intro B hB
  obtain ⟨D,hD,hd⟩ := hb B hB
  let K := ‖JetVelocityCoordinates.toEuclidean.toContinuousLinearMap‖
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hK : 0 ≤ K := norm_nonneg _
  have hsum : 0 ≤ D+K*B := add_nonneg hD (mul_nonneg hK hB0)
  refine ⟨4*(n+1)*(D+K*B),mul_nonneg (by positivity) hsum,?_⟩
  intro G hG hGQ s z hz hzs hs1 hGb U hU hrep p hp
  let W := globalCoefficients U hU
  have hs : 0 < s := hz.trans_le hzs
  have hc := hd G s z hz hzs hs1 hG hGQ hGb U (fun i _ => hrep i)
  have hC : 0 ≤ (D+K*B)/s^loss := div_nonneg hsum (pow_nonneg hs.le _)
  have hCD : D/s^loss ≤ (D+K*B)/s^loss := div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg hK hB0)) (pow_nonneg hs.le _)
  have hb2 (i : ℕ) (hi : i < n+1) (k j : Fin 3) :
      ‖(globalCoefficientDerivative (globalCoefficientDerivative (W i) k) j).fastValue ℓ z p‖ ≤
        (D+K*B)/s^loss := by
    change ‖(globalCoefficientDerivative (globalCoefficientDerivative (W i) k) j).val p
      ((ℓ p/z : ℝ) : Period)‖ ≤ _
    rw [global_second_coefficientDerivative_eq_local (W i) (U i) rfl k j hp]
    exact (hc i hi k j p hp).2.trans hCD
  have hfirst : PeriodicExpansion.directionalMap (fun q => JetVelocityCoordinates.toEuclidean (G q))
      (coordinateVector 0) = fun q => JetVelocityCoordinates.toEuclidean (slot 1 (lowJet G q)) :=
    funext (euclidean_first_derivative hG 0)
  have hFxx : ‖PeriodicExpansion.directionalMap
      (PeriodicExpansion.directionalMap (fun q => JetVelocityCoordinates.toEuclidean (G q))
        (coordinateVector 0)) (coordinateVector 0) p‖ ≤ (D+K*B)/s^loss := by
    rw [hfirst]
    change ‖fderiv ℝ (fun q => JetVelocityCoordinates.toEuclidean (slot 1 (lowJet G q))) p
      (coordinateVector 0)‖ ≤ _
    rw [euclidean_x_derivative hG]
    have hv : ‖JetVelocityCoordinates.toEuclidean (slot 3 (lowJet G p))‖ ≤ K*B :=
      (JetVelocityCoordinates.toEuclidean.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((norm_slot_le 3 _).trans (hGb.norm_le hp)) hK)
    apply hv.trans
    apply (le_div_iff₀ (pow_pos hs _)).mpr
    exact (mul_le_of_le_one_right (mul_nonneg hK hB0) (pow_le_one₀ hs.le hs1)).trans
      (le_add_of_nonneg_left hD)
  have hout := PeriodicExpansion.scaled_longitudinal_profile_of_coefficients
    (JetVelocityCoordinates.toEuclidean.contDiff.comp hG) W ℓ n hx hz (hzs.trans hs1) hC hFxx
    (fun i hi => hb2 i hi 0 0) (fun i hi => hb2 i hi 0 2)
    (fun i hi => hb2 i hi 2 0) (fun i hi => hb2 i hi 2 2)
  have he : (4*((n : ℝ)+1))*((D+K*B)/s^loss)*z = (4*((n : ℝ)+1))*(D+K*B)*z/s^loss := by ring
  rw [he] at hout
  have hlead : (W 0).angle.angle.fastValue ℓ z p = (U 0).angle.angle.fastValue ℓ z p :=
    global_second_coefficientDerivative_eq_local (W 0) (U 0) rfl 2 2 hp _
  rw [hlead] at hout
  simpa only [W,globalCoefficients_finiteAnsatz,Function.comp_def,
    Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using hout
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix Topology
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open JetPolynomial JetVelocityCoordinates LocalPeriodicExpansion CovarianceCorrector WeightedEstimates
variable {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
public def primitiveJetProfile (f : JetPolynomial.Base → Euclidean) (z : ℝ)
    (p : JetPolynomial.Base) : Fin 5 → Euclidean :=
  ![PeriodicExpansion.directionalMap f (coordinateVector 0) p,
    PeriodicExpansion.directionalMap f (coordinateVector 1) p,
    PeriodicExpansion.directionalMap (PeriodicExpansion.directionalMap f (coordinateVector 1))
      (coordinateVector 1) p,
    PeriodicExpansion.directionalMap (PeriodicExpansion.directionalMap f (coordinateVector 0))
      (coordinateVector 1) p,
    z • PeriodicExpansion.directionalMap (PeriodicExpansion.directionalMap f (coordinateVector 0))
      (coordinateVector 0) p]
theorem uniform_primitive_five_profiles {S : TopologicalSpace.Opens JetPolynomial.Base}
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (n : ℕ) (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hx : ℓ (coordinateVector 0) = 1) (hy : ℓ (coordinateVector 1) = 0) :
    ∃ loss : ℕ, ∀ B : ℝ, 1 ≤ B → ∃ D : ℝ, 0 ≤ D ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (hG : ContDiff ℝ ∞ G)
        (hGQ : MapsTo (lowJet G) S Q),
      ∀ (s z : ℝ), 0 < z → z ≤ s → s ≤ 1 →
      WeightedBound S s ((2*n+2)+2) B (lowJet G) →
      ∀ U : ℕ → Family S Euclidean,
        (∀ i, ContDiff ℝ ∞ (fun y : JetPolynomial.Base × ℝ => (U i).val y.1 (y.2 : Period))) →
        (∀ i, VectorExpression.Represents G (l.coefficientExpressions n i) (U i)) →
        U 0 = (l.geometry G hG (fun _ hp => hQO (hGQ hp))).initial →
      ∀ p ∈ S,
        let g := l.geometry G hG (fun _ hp => hQO (hGQ hp))
        let t : Period := ((ℓ p/z : ℝ) : Period)
        ‖primitiveJetProfile (finiteAnsatz (fun q => JetVelocityCoordinates.toEuclidean (G q))
            U ℓ (n+1) z) z p-
          ![g.longitudinal.val p t,g.Y p,g.C p,
            (g.longitudinal.slow (coordinateVector 1)).val p t,g.V.angle.val p t]‖ ≤ D*z/s^loss := by
  obtain ⟨lx,hxb⟩ := l.uniform_longitudinal_profile (S := S) hQ hQO n ℓ hx
  obtain ⟨ly,hyb⟩ := l.uniform_transverse_profiles (S := S) hQ hQO n ℓ hy
  obtain ⟨lm,hmb⟩ := l.uniform_mixed_profile (S := S) hQ hQO n ℓ hx hy
  obtain ⟨la,hab⟩ := l.uniform_scaled_longitudinal_profile (S := S) hQ hQO n ℓ hx
  let loss := max (max lx ly) (max lm la)
  refine ⟨loss,?_⟩
  intro B hB
  obtain ⟨Dx,hDx,hxbound⟩ := hxb B hB
  obtain ⟨Dy,hDy,hybound⟩ := hyb B hB
  obtain ⟨Dm,hDm,hmbound⟩ := hmb B hB
  obtain ⟨Da,hDa,habound⟩ := hab B hB
  let D := Dx+Dy+Dm+Da
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro G hG hGQ s z hz hzs hs1 hb U hU hrep hinit p hp
  have hs : 0 < s := hz.trans_le hzs
  have hbound (C : ℝ) (hC : 0 ≤ C) (hCD : C ≤ D) (d : ℕ) (hd : d ≤ loss) :
      C*z/s^d ≤ D*z/s^loss := by
    exact (div_le_div_of_nonneg_left (mul_nonneg hC hz.le) (pow_pos hs _)
      (pow_le_pow_of_le_one hs.le hs1 hd)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCD hz.le) (pow_nonneg hs.le _))
  have hxd : lx ≤ loss := (le_max_left lx ly).trans (le_max_left _ _)
  have hyd : ly ≤ loss := (le_max_right lx ly).trans (le_max_left _ _)
  have hmd : lm ≤ loss := (le_max_left lm la).trans (le_max_right _ _)
  have had : la ≤ loss := (le_max_right lm la).trans (le_max_right _ _)
  have hxerr := (hxbound G hG hGQ s z hz hzs hs1 hb U hU hrep p hp).trans
    (hbound Dx hDx (by dsimp [D]; linarith) lx hxd)
  obtain ⟨hyerr,hyyerr⟩ := hybound G hG hGQ s z hz hzs hs1 hb U hU hrep p hp
  have hdy := hbound Dy hDy (by dsimp [D]; linarith) ly hyd
  replace hyerr := hyerr.trans hdy
  replace hyyerr := hyyerr.trans hdy
  have hmerr := (hmbound G hG hGQ s z hz hzs hs1 hb U hU hrep p hp).trans
    (hbound Dm hDm (by dsimp [D]; linarith) lm hmd)
  have haerr := (habound G hG hGQ s z hz hzs hs1 hb U hU hrep p hp).trans
    (hbound Da hDa (by dsimp [D]; linarith) la had)
  let F := fun q => JetVelocityCoordinates.toEuclidean (G q)
  have hFs : ContDiff ℝ ∞ F := JetVelocityCoordinates.toEuclidean.contDiff.comp hG
  have hGO : MapsTo (lowJet G) S O := fun _ hq => hQO (hGQ hq)
  let g := l.geometry G hG hGO
  let W := globalCoefficients U hU
  have hW : (W 0).val = g.initial.val := by
    change (U 0).val = g.initial.val
    rw [hinit]
  have hx0 := g.initial_global_longitudinal (W 0) hW (coordinateVector 0)
    (fun q hq => l.geometry_dx hG hGO hq) hp ((ℓ p/z : ℝ) : Period)
  rw [global_angle_eq_local (W 0) (U 0) rfl hp] at hx0
  change PeriodicExpansion.directionalMap F (coordinateVector 0) p+
    (U 0).angle.fastValue ℓ z p = g.longitudinal.val p ((ℓ p/z : ℝ) : Period) at hx0
  rw [hx0] at hxerr
  have hy0 : PeriodicExpansion.directionalMap F (coordinateVector 1) =ᶠ[𝓝 p] g.Y := by
    filter_upwards [S.isOpen.mem_nhds hp] with q hq
    exact l.geometry_dy hG hGO q
  have hyy0 : PeriodicExpansion.directionalMap
      (PeriodicExpansion.directionalMap F (coordinateVector 1)) (coordinateVector 1) p = g.C p :=
    (congrArg (fun L : JetPolynomial.Base →L[ℝ] Euclidean => L (coordinateVector 1))
      hy0.fderiv_eq).trans (g.derivativeY p hp)
  rw [hy0.eq_of_nhds] at hyerr
  rw [hyy0] at hyyerr
  have hm0 := g.initial_global_longitudinal_slow hFs (W 0) hW (coordinateVector 0)
    (fun q hq => l.geometry_dx hG hGO hq) hp (ℓ p/z)
  rw [global_slow_eq_local_of_eqOn (W 0).angle (U 0).angle
    (fun q hq t => global_angle_eq_local (W 0) (U 0) rfl hq t) (coordinateVector 1) hp] at hm0
  change PeriodicExpansion.directionalMap (PeriodicExpansion.directionalMap F (coordinateVector 0))
    (coordinateVector 1) p+((U 0).angle.slow (coordinateVector 1)).fastValue ℓ z p = _ at hm0
  rw [hm0] at hmerr
  have ha0 := g.initial_global_angle_angle (W 0) hW hp ((ℓ p/z : ℝ) : Period)
  have haLocal : (W 0).angle.angle.val p ((ℓ p/z : ℝ) : Period) =
      (U 0).angle.angle.val p ((ℓ p/z : ℝ) : Period) :=
    global_second_coefficientDerivative_eq_local (W 0) (U 0) rfl 2 2 hp _
  rw [haLocal] at ha0
  change (U 0).angle.angle.fastValue ℓ z p = _ at ha0
  rw [ha0] at haerr
  apply (pi_norm_le_iff_of_nonneg (div_nonneg (mul_nonneg hD hz.le) (pow_nonneg hs.le _))).mpr
  intro k
  fin_cases k
  · exact hxerr
  · exact hyerr
  · exact hyyerr
  · exact hmerr
  · exact haerr
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open RealModes NormalFrame SurfaceJetCoordinates JetVelocityCoordinates
open SurfaceVelocityFamily.Loop
public abbrev EuclideanBoundaryProfile := Fin 5 → Euclidean
public def boundaryProfileMap : EuclideanBoundaryProfile →L[ℝ] BoundaryProfile :=
  ContinuousLinearMap.pi fun i =>
    spaceCoordinates.toContinuousLinearMap.comp (ContinuousLinearMap.proj i)
@[simp] lemma boundaryProfileMap_apply (J : EuclideanBoundaryProfile) (i : Fin 5) :
    boundaryProfileMap J i = spaceCoordinates (J i) := rfl
private lemma directional_euclidean_chart {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (v : JetPolynomial.Base) :
    PeriodicExpansion.directionalMap (fun q => JetVelocityCoordinates.toEuclidean (F (baseEquiv q))) v =
      fun q => JetVelocityCoordinates.toEuclidean (SmallModes.coordDeriv (baseEquiv v) F (baseEquiv q)) := by
  funext q
  change fderiv ℝ ((JetVelocityCoordinates.toEuclidean ∘ F) ∘ baseEquiv) q v = _
  rw [fderiv_comp q ((JetVelocityCoordinates.toEuclidean.contDiff.comp hF).differentiable (by simp) _)
    baseEquiv.differentiableAt,ContinuousLinearMap.comp_apply,baseEquiv.fderiv]
  rw [fderiv_comp (baseEquiv q) JetVelocityCoordinates.toEuclidean.differentiableAt
    (hF.differentiable (by simp) _),ContinuousLinearMap.comp_apply,JetVelocityCoordinates.toEuclidean.fderiv]
  rfl
lemma boundaryProfileMap_chart {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (z : ℝ) (p : JetPolynomial.Base) :
    boundaryProfileMap (primitiveJetProfile (fun q => JetVelocityCoordinates.toEuclidean (F (baseEquiv q))) z p) =
      realBoundaryProfile F z (baseEquiv p) := by
  have hfirst (v : JetPolynomial.Base) := directional_euclidean_chart hF v
  have hsecond (v w : JetPolynomial.Base) :
      PeriodicExpansion.directionalMap
        (PeriodicExpansion.directionalMap (fun q => JetVelocityCoordinates.toEuclidean (F (baseEquiv q))) v) w =
      fun q => JetVelocityCoordinates.toEuclidean (SmallModes.coordDeriv (baseEquiv w)
        (SmallModes.coordDeriv (baseEquiv v) F) (baseEquiv q)) := by
    rw [hfirst]
    exact directional_euclidean_chart (contDiff_real_coordDeriv hF _) w
  funext j
  fin_cases j
  · change spaceCoordinates (PeriodicExpansion.directionalMap _ (JetPolynomial.coordinateVector 0) p) = _
    rw [hfirst]
    simp only [baseEquiv_zero,JetVelocityCoordinates.toEuclidean,ContinuousLinearEquiv.apply_symm_apply]
    rfl
  · change spaceCoordinates (PeriodicExpansion.directionalMap _ (JetPolynomial.coordinateVector 1) p) = _
    rw [hfirst]
    simp only [baseEquiv_one,JetVelocityCoordinates.toEuclidean,ContinuousLinearEquiv.apply_symm_apply]
    rfl
  · change spaceCoordinates (PeriodicExpansion.directionalMap
      (PeriodicExpansion.directionalMap _ (JetPolynomial.coordinateVector 1))
      (JetPolynomial.coordinateVector 1) p) = _
    rw [hsecond]
    simp only [baseEquiv_one,JetVelocityCoordinates.toEuclidean,ContinuousLinearEquiv.apply_symm_apply]
    rfl
  · change spaceCoordinates (PeriodicExpansion.directionalMap
      (PeriodicExpansion.directionalMap _ (JetPolynomial.coordinateVector 0))
      (JetPolynomial.coordinateVector 1) p) = _
    rw [hsecond]
    simp only [baseEquiv_zero,baseEquiv_one,JetVelocityCoordinates.toEuclidean,
      ContinuousLinearEquiv.apply_symm_apply]
    exact real_second_coordDeriv_comm hF (baseEquiv p) SmallModes.dy SmallModes.dx
  · change spaceCoordinates (z • PeriodicExpansion.directionalMap
      (PeriodicExpansion.directionalMap _ (JetPolynomial.coordinateVector 0))
      (JetPolynomial.coordinateVector 0) p) = _
    rw [hsecond,map_smul]
    simp only [baseEquiv_zero,JetVelocityCoordinates.toEuclidean,ContinuousLinearEquiv.apply_symm_apply]
    rfl
theorem compact_euclidean_boundary_stability {K : Set EuclideanBoundaryProfile}
    (hK : IsCompact K) (hregular : ∀ J ∈ K, boundaryProfileMap J ∈ regularBoundaryProfiles) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ J ∈ K, ∀ H : EuclideanBoundaryProfile, ‖H-J‖ ≤ δ →
        boundaryProfileMap H ∈ regularBoundaryProfiles ∧
        ‖profileGeometry (boundaryProfileMap H)-profileGeometry (boundaryProfileMap J)‖ < ε := by
  intro ε hε
  obtain ⟨r,hr,hclose⟩ := compact_boundary_profile_stability
    (hK.image boundaryProfileMap.continuous)
    (by rintro _ ⟨J,hJ,rfl⟩; exact hregular J hJ) ε hε
  let C := ‖boundaryProfileMap‖
  have hC : 0 ≤ C := norm_nonneg _
  refine ⟨r/(2*(C+1)),div_pos hr (by positivity),?_⟩
  intro J hJ H hHJ
  apply hclose (boundaryProfileMap J) (mem_image_of_mem boundaryProfileMap hJ)
  rw [← map_sub]
  calc
    ‖boundaryProfileMap (H-J)‖ ≤ C*‖H-J‖ := boundaryProfileMap.le_opNorm _
    _ ≤ C*(r/(2*(C+1))) := mul_le_mul_of_nonneg_left hHJ hC
    _ < r := by
      have hp : 0 < 2*(C+1) := by positivity
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ hp).mpr
      nlinarith
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open JetPolynomial JetVelocityCoordinates GeometryPreservation
variable {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
public abbrev LeadingProfileInput := (LowJet × ℝ) × LowJet
public def leadingVelocity (z : LowJet × ℝ) : RealModes.RVec 4 := tangent z.1+l.velocity z
public def leadingProfileMap (z : LeadingProfileInput) : EuclideanBoundaryProfile :=
  ![JetVelocityCoordinates.toEuclidean (l.leadingVelocity z.1),
    JetVelocityCoordinates.toEuclidean (slot 2 z.1.1),
    JetVelocityCoordinates.toEuclidean (slot 6 z.1.1),
    JetVelocityCoordinates.toEuclidean (fderiv ℝ l.leadingVelocity z.1 (z.2,0)),
    JetVelocityCoordinates.toEuclidean (fderiv ℝ l.velocity z.1 (0,1))]
lemma leadingVelocity_smooth : ContDiffOn ℝ ∞ l.leadingVelocity (O ×ˢ univ) :=
  (l.smoothTangent.comp contDiffOn_fst (fun _ hz => hz.1)).add l.smoothVelocity
lemma leadingProfileMap_smooth :
    ContDiffOn ℝ ∞ l.leadingProfileMap ((O ×ˢ univ) ×ˢ univ) := by
  have hJ : ContDiffOn ℝ ∞ (fun z : LeadingProfileInput => z.1.1) ((O ×ˢ univ) ×ˢ univ) :=
    contDiffOn_fst.fst
  have hV : ContDiffOn ℝ ∞ (fun z : LeadingProfileInput => l.leadingVelocity z.1)
      ((O ×ˢ univ) ×ˢ univ) :=
    l.leadingVelocity_smooth.comp contDiffOn_fst (fun _ hz => hz.1)
  have hdV : ContDiffOn ℝ ∞ (fun z : LeadingProfileInput => fderiv ℝ l.leadingVelocity z.1)
      ((O ×ˢ univ) ×ˢ univ) := (l.leadingVelocity_smooth.fderiv_of_isOpen
    (O.isOpen.prod isOpen_univ) (m := ∞) (by simp)).comp contDiffOn_fst (fun _ hz => hz.1)
  have hdW : ContDiffOn ℝ ∞ (fun z : LeadingProfileInput => fderiv ℝ l.velocity z.1)
      ((O ×ˢ univ) ×ˢ univ) := (l.smoothVelocity.fderiv_of_isOpen
    (O.isOpen.prod isOpen_univ) (m := ∞) (by simp)).comp contDiffOn_fst (fun _ hz => hz.1)
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact JetVelocityCoordinates.toEuclidean.contDiff.comp_contDiffOn hV
  · exact JetVelocityCoordinates.toEuclidean.contDiff.comp_contDiffOn ((slot_smooth 2).contDiffOn.comp hJ (fun _ _ => mem_univ _))
  · exact JetVelocityCoordinates.toEuclidean.contDiff.comp_contDiffOn ((slot_smooth 6).contDiffOn.comp hJ (fun _ _ => mem_univ _))
  · exact JetVelocityCoordinates.toEuclidean.contDiff.comp_contDiffOn
      (hdV.clm_apply (contDiffOn_snd.prodMk contDiffOn_const))
  · exact JetVelocityCoordinates.toEuclidean.contDiff.comp_contDiffOn
      (hdW.clm_apply contDiffOn_const)
lemma leadingProfileMap_continuousAt {z : LeadingProfileInput} (hz : z.1.1 ∈ O) :
    ContinuousAt l.leadingProfileMap z :=
  (l.leadingProfileMap_smooth.contDiffAt
    (((O.isOpen.prod isOpen_univ).prod isOpen_univ).mem_nhds
      ⟨⟨hz,mem_univ _⟩,mem_univ _⟩)).continuousAt
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Matrix Topology
namespace ClosedSurfaceR4.GeometryPreservation
open NormalFrame VelocityFrame RealModes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma circular_angular_derivative {R : E → ℝ} {e₁ e₂ : E → Vec}
    {α : E × ℝ → ℝ} {x : E} {t : ℝ}
    (hR : DifferentiableAt ℝ R x) (h₁ : DifferentiableAt ℝ e₁ x)
    (h₂ : DifferentiableAt ℝ e₂ x) (hα : DifferentiableAt ℝ α (x,t)) :
    fderiv ℝ (fun z : E × ℝ => R z.1 • direction (e₁ z.1) (e₂ z.1) (α z))
      (x,t) (0,1) = (R x*fderiv ℝ α (x,t) (0,1)) •
        angularDirection (e₁ x) (e₂ x) (α (x,t)) := by
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (p := (x,t))
  have hd := (hR.hasFDerivAt.comp (x,t) hf).smul
    ((hα.hasFDerivAt.cos.smul (h₁.hasFDerivAt.comp (x,t) hf)).add
      (hα.hasFDerivAt.sin.smul (h₂.hasFDerivAt.comp (x,t) hf)))
  change HasFDerivAt (fun z : E × ℝ =>
    R z.1 • direction (e₁ z.1) (e₂ z.1) (α z)) _ (x,t) at hd
  rw [hd.fderiv]
  ext i
  simp [angularDirection,ContinuousLinearMap.comp_apply,ContinuousLinearMap.fst,
    Function.comp_def]
  ring
end GeometryPreservation
namespace SurfaceVelocityFamily.Loop
open NormalFrame VelocityFrame RealModes JetPolynomial JetVelocityCoordinates GeometryPreservation
variable {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
theorem circular_leadingProfileMap {R : LowJet → ℝ} {e₁ e₂ : LowJet → Vec}
    {α : LowJet × ℝ → ℝ} (hR : ContDiffOn ℝ ∞ R O)
    (h₁ : ContDiffOn ℝ ∞ e₁ O) (h₂ : ContDiffOn ℝ ∞ e₂ O)
    (hα : ContDiffOn ℝ ∞ α (O ×ˢ univ))
    (hvel : ∀ J ∈ O, ∀ t, l.velocity (J,t) =
      R J • direction (e₁ J) (e₂ J) (α (J,t)))
    {J : LowJet} (hJ : J ∈ O) (t : ℝ) (D : LowJet) :
    boundaryProfileMap (l.leadingProfileMap ((J,t),D)) =
      circularFamilyProfile tangent (slot 1) (slot 2) (slot 6) R e₁ e₂ α D (J,t) := by
  have hnb : (O : Set LowJet) ×ˢ (univ : Set ℝ) ∈ 𝓝 (J,t) :=
    (O.isOpen.prod isOpen_univ).mem_nhds ⟨hJ,mem_univ t⟩
  have hvgerm : l.velocity =ᶠ[𝓝 (J,t)]
      (fun z : LowJet × ℝ => R z.1 • direction (e₁ z.1) (e₂ z.1) (α z)) := by
    filter_upwards [hnb] with z hz
    exact hvel z.1 hz.1 z.2
  have hlgerm : l.leadingVelocity =ᶠ[𝓝 (J,t)]
      (fun z : LowJet × ℝ => tangent z.1+
        R z.1 • direction (e₁ z.1) (e₂ z.1) (α z)) := by
    filter_upwards [hvgerm] with z hz
    exact congrArg (fun v => tangent z.1+v) hz
  have hangle := circular_angular_derivative
    ((hR.contDiffAt (O.isOpen.mem_nhds hJ)).differentiableAt (by simp))
    ((h₁.contDiffAt (O.isOpen.mem_nhds hJ)).differentiableAt (by simp))
    ((h₂.contDiffAt (O.isOpen.mem_nhds hJ)).differentiableAt (by simp))
    ((hα.contDiffAt hnb).differentiableAt (by simp))
  funext i
  fin_cases i
  · change spaceCoordinates (JetVelocityCoordinates.toEuclidean (l.leadingVelocity (J,t))) = _
    rw [JetVelocityCoordinates.toEuclidean,ContinuousLinearEquiv.apply_symm_apply]
    exact hlgerm.eq_of_nhds
  · change spaceCoordinates (JetVelocityCoordinates.toEuclidean (slot 2 J)) = _
    exact spaceCoordinates.apply_symm_apply _
  · change spaceCoordinates (JetVelocityCoordinates.toEuclidean (slot 6 J)) = _
    exact spaceCoordinates.apply_symm_apply _
  · change spaceCoordinates (JetVelocityCoordinates.toEuclidean
      (fderiv ℝ l.leadingVelocity (J,t) (D,0))) = _
    rw [JetVelocityCoordinates.toEuclidean,ContinuousLinearEquiv.apply_symm_apply]
    exact congrArg (fun L : (LowJet × ℝ) →L[ℝ] Vec => L (D,0)) hlgerm.fderiv_eq
  · change spaceCoordinates (JetVelocityCoordinates.toEuclidean
      (fderiv ℝ l.velocity (J,t) (0,1))) = _
    rw [JetVelocityCoordinates.toEuclidean,ContinuousLinearEquiv.apply_symm_apply,hvgerm.fderiv_eq]
    exact hangle
end SurfaceVelocityFamily.Loop
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open NormalFrame VelocityFrame RealModes
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem circularFamilyProfile_comp {φ : E → F} {Q X Y C e₁ e₂ : F → Vec}
    {R : F → ℝ} {α : F × ℝ → ℝ} {x : E} {t : ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hQ : DifferentiableAt ℝ Q (φ x))
    (hR : DifferentiableAt ℝ R (φ x)) (h₁ : DifferentiableAt ℝ e₁ (φ x))
    (h₂ : DifferentiableAt ℝ e₂ (φ x)) (hα : DifferentiableAt ℝ α (φ x,t)) (d : E) :
    circularFamilyProfile (Q ∘ φ) (X ∘ φ) (Y ∘ φ) (C ∘ φ) (R ∘ φ)
      (e₁ ∘ φ) (e₂ ∘ φ) (fun z => α (φ z.1,z.2)) d (x,t) =
    circularFamilyProfile Q X Y C R e₁ e₂ α (fderiv ℝ φ x d) (φ x,t) := by
  have hσ := (hφ.hasFDerivAt.comp (x,t)
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (x,t)))).prodMk
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,t)))
  have hβ : fderiv ℝ (fun z : E × ℝ => α (φ z.1,z.2)) (x,t) (0,1) =
      fderiv ℝ α (φ x,t) (0,1) := by
    simpa [Function.comp_def,ContinuousLinearMap.comp_apply,ContinuousLinearMap.fst,
      ContinuousLinearMap.snd] using
      congrArg (fun L : (E × ℝ) →L[ℝ] ℝ => L (0,1)) (hα.hasFDerivAt.comp (x,t) hσ).fderiv
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (p := (φ x,t))
  have hV := (hQ.hasFDerivAt.comp (φ x,t) hf).add ((hR.hasFDerivAt.comp (φ x,t) hf).smul
    ((hα.hasFDerivAt.cos.smul (h₁.hasFDerivAt.comp (φ x,t) hf)).add
      (hα.hasFDerivAt.sin.smul (h₂.hasFDerivAt.comp (φ x,t) hf))))
  change HasFDerivAt (fun z : F × ℝ => Q z.1+
    R z.1 • direction (e₁ z.1) (e₂ z.1) (α z)) _ (φ x,t) at hV
  have hW :
      fderiv ℝ (fun z : E × ℝ => Q (φ z.1)+
        R (φ z.1) • direction (e₁ (φ z.1)) (e₂ (φ z.1)) (α (φ z.1,z.2))) (x,t) (d,0) =
      fderiv ℝ (fun z : F × ℝ => Q z.1+
        R z.1 • direction (e₁ z.1) (e₂ z.1) (α z)) (φ x,t) (fderiv ℝ φ x d,0) := by
    simpa [Function.comp_def,ContinuousLinearMap.comp_apply,ContinuousLinearMap.fst,
      ContinuousLinearMap.snd] using
      congrArg (fun L : (E × ℝ) →L[ℝ] Vec => L (d,0)) (hV.differentiableAt.hasFDerivAt.comp (x,t) hσ).fderiv
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact hW
  · change ((R ∘ φ) x * fderiv ℝ (fun z => α (φ z.1,z.2)) (x,t) (0,1)) • _ = _
    rw [hβ]
    rfl
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Matrix Topology
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open JetPolynomial JetVelocityCoordinates GeometryPreservation CovarianceCorrector
open LocalPeriodicExpansion
variable {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
private lemma jet_parameter_pullback_derivative {G : JetPolynomial.Base → JetPolynomial.Space}
    (hG : ContDiff ℝ ∞ G) (c : LowJet × ℝ → RealModes.RVec 4)
    (p : JetPolynomial.Base) (t : ℝ) (hc : DifferentiableAt ℝ c (lowJet G p,t))
    (v : JetPolynomial.Base) (a : ℝ) :
    fderiv ℝ (fun q : JetPolynomial.Base × ℝ =>
      JetVelocityCoordinates.toEuclidean (c (lowJet G q.1,q.2))) (p,t) (v,a) =
      JetVelocityCoordinates.toEuclidean (fderiv ℝ c (lowJet G p,t)
        (fderiv ℝ (lowJet G) p v,a)) := by
  have hlow : HasFDerivAt (lowJet G) (fderiv ℝ (lowJet G) p) p :=
    ((lowJet_smooth hG).differentiable (by simp) p).hasFDerivAt
  have hfirst : HasFDerivAt (fun q : JetPolynomial.Base × ℝ => lowJet G q.1)
      ((fderiv ℝ (lowJet G) p).comp (ContinuousLinearMap.fst ℝ JetPolynomial.Base ℝ)) (p,t) :=
    by
      simpa only [Function.comp_def] using
        (hlow.comp (p,t) (hasFDerivAt_fst (𝕜 := ℝ) (p := (p,t))))
  have hP : HasFDerivAt (fun q : JetPolynomial.Base × ℝ => (lowJet G q.1,q.2))
      (((fderiv ℝ (lowJet G) p).comp (ContinuousLinearMap.fst ℝ JetPolynomial.Base ℝ)).prod
        (ContinuousLinearMap.snd ℝ JetPolynomial.Base ℝ)) (p,t) :=
    hfirst.prodMk (ContinuousLinearMap.snd ℝ JetPolynomial.Base ℝ).hasFDerivAt
  have hd := ((JetVelocityCoordinates.toEuclidean.hasFDerivAt.comp (lowJet G p,t)
    hc.hasFDerivAt).comp (p,t) hP).fderiv
  change (fderiv ℝ ((JetVelocityCoordinates.toEuclidean ∘ c) ∘
    (fun q : JetPolynomial.Base × ℝ => (lowJet G q.1,q.2))) (p,t)) (v,a) = _
  rw [hd]
  rfl
lemma geometry_longitudinal_value {S : TopologicalSpace.Opens JetPolynomial.Base}
    {G : JetPolynomial.Base → JetPolynomial.Space} (hG : ContDiff ℝ ∞ G)
    (hGO : MapsTo (lowJet G) S O) {p : JetPolynomial.Base} (hp : p ∈ S) (t : ℝ) :
    (l.geometry G hG hGO).longitudinal.val p (t : Period) =
      JetVelocityCoordinates.toEuclidean (l.leadingVelocity (lowJet G p,t)) := by
  rw [Geometry.longitudinal,Family.add_apply,Family.constant_apply _ _ hp,
    l.geometry_velocity hG hGO hp,l.euclideanVelocity_apply (hGO hp)]
  exact (map_add JetVelocityCoordinates.toEuclidean _ _).symm
theorem leadingProfileMap_geometry {S : TopologicalSpace.Opens JetPolynomial.Base}
    {G : JetPolynomial.Base → JetPolynomial.Space} (hG : ContDiff ℝ ∞ G)
    (hGO : MapsTo (lowJet G) S O) {p : JetPolynomial.Base} (hp : p ∈ S) (t : ℝ) :
    l.leadingProfileMap ((lowJet G p,t),lowDerivative G 1 p) =
      ![(l.geometry G hG hGO).longitudinal.val p (t : Period),
        (l.geometry G hG hGO).Y p,(l.geometry G hG hGO).C p,
        ((l.geometry G hG hGO).longitudinal.slow (coordinateVector 1)).val p (t : Period),
        (l.geometry G hG hGO).V.angle.val p (t : Period)] := by
  have hlong : (fun q : JetPolynomial.Base × ℝ =>
      (l.geometry G hG hGO).longitudinal.val q.1 (q.2 : Period)) =ᶠ[𝓝 (p,t)]
      (fun q => JetVelocityCoordinates.toEuclidean (l.leadingVelocity (lowJet G q.1,q.2))) := by
    filter_upwards [(S.isOpen.prod isOpen_univ).mem_nhds ⟨hp,mem_univ t⟩] with q hq
    exact l.geometry_longitudinal_value hG hGO hq.1 q.2
  have hvel : (fun q : JetPolynomial.Base × ℝ =>
      (l.geometry G hG hGO).V.val q.1 (q.2 : Period)) =ᶠ[𝓝 (p,t)]
      (fun q => JetVelocityCoordinates.toEuclidean (l.velocity (lowJet G q.1,q.2))) := by
    filter_upwards [(S.isOpen.prod isOpen_univ).mem_nhds ⟨hp,mem_univ t⟩] with q hq
    rw [l.geometry_velocity hG hGO hq.1,l.euclideanVelocity_apply (hGO hq.1)]
  have hmem : (lowJet G p,t) ∈ (O : Set LowJet) ×ˢ univ := ⟨hGO hp,mem_univ t⟩
  have hW := (l.leadingVelocity_smooth.contDiffAt
    ((O.isOpen.prod isOpen_univ).mem_nhds hmem)).differentiableAt (by simp)
  have hV := (l.smoothVelocity.contDiffAt
    ((O.isOpen.prod isOpen_univ).mem_nhds hmem)).differentiableAt (by simp)
  funext i
  fin_cases i
  · exact (l.geometry_longitudinal_value hG hGO hp t).symm
  · rfl
  · rfl
  · change JetVelocityCoordinates.toEuclidean
        (fderiv ℝ l.leadingVelocity (lowJet G p,t) (lowDerivative G 1 p,0)) =
      ((l.geometry G hG hGO).longitudinal.slow (coordinateVector 1)).val p (t : Period)
    rw [Family.slow_apply _ _ hp]
    change _ = fderiv ℝ _ (p,t) (coordinateVector 1,0)
    rw [hlong.fderiv_eq,jet_parameter_pullback_derivative hG _ p t hW,
      lowJet_derivative hG]
  · change JetVelocityCoordinates.toEuclidean (fderiv ℝ l.velocity (lowJet G p,t) (0,1)) =
      (l.geometry G hG hGO).V.angle.val p (t : Period)
    rw [Family.angle_apply _ hp]
    change _ = fderiv ℝ _ (p,t) (0,1)
    rw [hvel.fderiv_eq,jet_parameter_pullback_derivative hG _ p t hV,map_zero]
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates SurfaceVelocityFamily.Loop
lemma lowJet_sub_variation {F G : Base → Space}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    (fun p => lowJet G p-lowJet F p) = variationLowJet (fun x => G x-F x) := by
  funext p
  have he := lowJet_affine hF (hG.sub hF) 1 p
  have hf : (fun q => F q+(1 : ℝ) • (G q-F q)) = G := by
    funext q
    simp only [one_smul]
    abel
  rw [hf,one_smul] at he
  rw [he]
  abel
lemma lowDerivative_sub_variation {F G : Base → Space}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (i : Fin 2) (p : Base) :
    lowDerivative G i p-lowDerivative F i p =
      fderiv ℝ (variationLowJet (fun x => G x-F x)) p (coordinateVector i) := by
  rw [← lowJet_derivative hG,← lowJet_derivative hF]
  have he := congrArg (fun L : Base →L[ℝ] LowJet => L (coordinateVector i))
    (fderiv_fun_sub ((lowJet_smooth hG).differentiable (by simp) p)
      ((lowJet_smooth hF).differentiable (by simp) p))
  have hh : (fderiv ℝ (fun q => lowJet G q-lowJet F q) p) (coordinateVector i) =
      (fderiv ℝ (lowJet G) p) (coordinateVector i)-
        (fderiv ℝ (lowJet F) p) (coordinateVector i) := he
  rw [lowJet_sub_variation hF hG] at hh
  exact hh.symm
lemma leadingInput_sub_bound {F G : Base → Space} {U : Set Base}
    (hU : IsOpen U) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    {C : ℝ} (hC : 0 ≤ C) (hb : WeightedBound U 1 3 C (fun x => G x-F x))
    {p : Base} (hp : p ∈ U) (t : ℝ) :
    ‖(((lowJet G p,t),lowDerivative G 1 p) : LeadingProfileInput)-
      ((lowJet F p,t),lowDerivative F 1 p)‖ ≤ C := by
  have hv : WeightedBound U 1 1 C (variationLowJet (fun x => G x-F x)) := by
    simpa using weighted_variationLowJet hU (hG.sub hF) zero_lt_one le_rfl hC 1 hb
  have hlow : ‖lowJet G p-lowJet F p‖ ≤ C := by
    rw [show lowJet G p-lowJet F p = variationLowJet (fun x => G x-F x) p from
      congrFun (lowJet_sub_variation hF hG) p]
    exact hv.norm_le hp
  have hd := hv.directional hU zero_lt_one (variationLowJet_smooth (hG.sub hF)).contDiffOn
    (coordinateVector 1)
  have hder : ‖lowDerivative G 1 p-lowDerivative F 1 p‖ ≤ C := by
    rw [lowDerivative_sub_variation hF hG]
    apply (hd.norm_le hp).trans
    simpa only [div_one] using mul_le_of_le_one_left hC (norm_coordinateVector_le 1)
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero] using
    (max_le (max_le hlow hC) hder)
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open JetPolynomial JetVelocityCoordinates GeometryPreservation CovarianceCorrector
open LocalPeriodicExpansion WeightedEstimates
variable {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
lemma leadingProfileMap_uniform_near {K : Set LeadingProfileInput} (hK : IsCompact K)
    (hKO : ∀ J ∈ K, J.1.1 ∈ O) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ J ∈ K, ∀ H : LeadingProfileInput,
      ‖H-J‖ < δ → ‖l.leadingProfileMap H-l.leadingProfileMap J‖ < ε := by
  have hh := hK.uniformContinuousAt_of_continuousAt l.leadingProfileMap
    (fun J hJ => l.leadingProfileMap_continuousAt (hKO J hJ)) (Metric.dist_mem_uniformity hε)
  obtain ⟨δ,hδ,hclose⟩ := Metric.mem_uniformity_dist.mp hh
  refine ⟨δ,hδ,?_⟩
  intro J hJ H hHJ
  have hd : dist J H < δ := by simpa only [dist_eq_norm,norm_sub_rev] using hHJ
  simpa only [Set.mem_ofPred_eq,Prod.fst,Prod.snd,dist_eq_norm,norm_sub_rev] using hclose hd hJ
public def geometricLeadingProfile {S : TopologicalSpace.Opens JetPolynomial.Base}
    (G : JetPolynomial.Base → JetPolynomial.Space) (hG : ContDiff ℝ ∞ G)
    (hGO : MapsTo (lowJet G) S O) (p : JetPolynomial.Base) (t : Period) :
    EuclideanBoundaryProfile :=
  ![(l.geometry G hG hGO).longitudinal.val p t,(l.geometry G hG hGO).Y p,
    (l.geometry G hG hGO).C p,
    ((l.geometry G hG hGO).longitudinal.slow (coordinateVector 1)).val p t,
    (l.geometry G hG hGO).V.angle.val p t]
theorem geometricLeadingProfile_stability {S : TopologicalSpace.Opens JetPolynomial.Base}
    {F : JetPolynomial.Base → JetPolynomial.Space} (hF : ContDiff ℝ ∞ F)
    (hFO : MapsTo (lowJet F) S O) {K : Set JetPolynomial.Base}
    (hK : IsCompact K) (hKS : K ⊆ S) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ G : JetPolynomial.Base → JetPolynomial.Space,
      ∀ hG : ContDiff ℝ ∞ G, ∀ hGO : MapsTo (lowJet G) S O,
      WeightedBound S 1 3 δ (fun p => G p-F p) → ∀ p ∈ K, ∀ t : Period,
        ‖l.geometricLeadingProfile G hG hGO p t-l.geometricLeadingProfile F hF hFO p t‖ < ε := by
  let B : JetPolynomial.Base × ℝ → LeadingProfileInput := fun z =>
    ((lowJet F z.1,z.2),lowDerivative F 1 z.1)
  have hD : Continuous (lowDerivative F 1) := by
    have hh : ContDiff ℝ ∞ (fun p => fderiv ℝ (lowJet F) p (coordinateVector 1)) :=
      ((lowJet_smooth hF).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have he : (fun p => fderiv ℝ (lowJet F) p (coordinateVector 1)) = lowDerivative F 1 :=
      funext (lowJet_derivative hF 1)
    rw [he] at hh
    exact hh.continuous
  have hB : Continuous B :=
    (((lowJet_smooth hF).continuous.comp continuous_fst).prodMk continuous_snd).prodMk
      (hD.comp continuous_fst)
  have hBK : IsCompact (B '' (K ×ˢ Icc (0 : ℝ) 1)) :=
    (hK.prod isCompact_Icc).image hB
  obtain ⟨r,hr,hclose⟩ := l.leadingProfileMap_uniform_near hBK
    (by rintro _ ⟨z,hz,rfl⟩; exact hFO (hKS hz.1)) ε hε
  refine ⟨r/2,half_pos hr,?_⟩
  intro G hG hGO hb p hp t
  have ht : t ∈ ((↑) : ℝ → Period) '' Icc (0 : ℝ) (0+1) := by
    rw [AddCircle.coe_image_Icc_eq]
    trivial
  obtain ⟨s,hs,hst⟩ := ht
  have hinput := leadingInput_sub_bound S.isOpen hF hG (half_pos hr).le hb (hKS hp) s
  have hinput' : ‖(((lowJet G p,s),lowDerivative G 1 p) : LeadingProfileInput)-B (p,s)‖ < r :=
    hinput.trans_lt (half_lt_self hr)
  have he := hclose (B (p,s)) (mem_image_of_mem B ⟨hp,by simpa only [zero_add] using hs⟩)
    ((lowJet G p,s),lowDerivative G 1 p) hinput'
  rw [l.leadingProfileMap_geometry hG hGO (hKS hp) s] at he
  change ‖_ - l.leadingProfileMap ((lowJet F p,s),lowDerivative F 1 p)‖ < ε at he
  rw [l.leadingProfileMap_geometry hF hFO (hKS hp) s] at he
  simpa only [geometricLeadingProfile,hst] using he
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open NormalFrame VelocityFrame RealModes JetPolynomial JetVelocityCoordinates GeometryPreservation
variable {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
theorem circular_geometricLeadingProfile {R : LowJet → ℝ} {e₁ e₂ : LowJet → Vec}
    {α : LowJet × ℝ → ℝ} (hR : ContDiffOn ℝ ∞ R O)
    (h₁ : ContDiffOn ℝ ∞ e₁ O) (h₂ : ContDiffOn ℝ ∞ e₂ O)
    (hα : ContDiffOn ℝ ∞ α (O ×ˢ univ))
    (hvel : ∀ J ∈ O, ∀ t, l.velocity (J,t) =
      R J • direction (e₁ J) (e₂ J) (α (J,t)))
    {S : TopologicalSpace.Opens JetPolynomial.Base}
    {G : JetPolynomial.Base → JetPolynomial.Space} (hG : ContDiff ℝ ∞ G)
    (hGO : MapsTo (lowJet G) S O) {p : JetPolynomial.Base} (hp : p ∈ S) (t : ℝ) :
    boundaryProfileMap (l.geometricLeadingProfile G hG hGO p (t : CovarianceCorrector.Period)) =
      circularFamilyProfile (tangent ∘ lowJet G) ((slot 1) ∘ lowJet G)
        ((slot 2) ∘ lowJet G) ((slot 6) ∘ lowJet G) (R ∘ lowJet G)
        (e₁ ∘ lowJet G) (e₂ ∘ lowJet G) (fun z => α (lowJet G z.1,z.2))
        (coordinateVector 1) (p,t) := by
  have hj := hGO hp
  have he : l.geometricLeadingProfile G hG hGO p (t : CovarianceCorrector.Period) =
      l.leadingProfileMap ((lowJet G p,t),lowDerivative G 1 p) :=
    (l.leadingProfileMap_geometry hG hGO hp t).symm
  rw [he,l.circular_leadingProfileMap hR h₁ h₂ hα hvel hj]
  have hQ : DifferentiableAt ℝ tangent (lowJet G p) :=
    (l.smoothTangent.contDiffAt (O.isOpen.mem_nhds hj)).differentiableAt (by simp)
  have hh := circularFamilyProfile_comp (t := t) (X := slot 1) (Y := slot 2) (C := slot 6)
    ((lowJet_smooth hG).differentiable (by simp) p) hQ
    ((hR.contDiffAt (O.isOpen.mem_nhds hj)).differentiableAt (by simp))
    ((h₁.contDiffAt (O.isOpen.mem_nhds hj)).differentiableAt (by simp))
    ((h₂.contDiffAt (O.isOpen.mem_nhds hj)).differentiableAt (by simp))
    ((hα.contDiffAt ((O.isOpen.prod isOpen_univ).mem_nhds ⟨hj,mem_univ t⟩)).differentiableAt (by simp))
    (coordinateVector 1)
  rw [lowJet_derivative hG] at hh
  exact hh.symm
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem jetPlaneRead_bound (i : A.centers) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (F : M → Space), ContMDiff planeModel spaceModel ∞ F →
      ∀ τ C : ℝ, 0 < τ → τ ≤ 1 → 0 ≤ C → A.WeightedBound τ m C F →
      WeightedEstimates.WeightedBound univ τ m (D*C)
        (A.jetChartMap i F ∘ planeCoordinateIsometry.symm) := by
  obtain ⟨D,hD,hd⟩ := A.vectorPlaneRead_bound (V := Space) i m
  refine ⟨‖spaceCoordinates.toContinuousLinearMap‖*D,mul_nonneg (norm_nonneg _) hD,?_⟩
  intro F hF τ C hτ hτ1 hC hb
  rw [A.jetChartMap_plane]
  have hh := (hd F τ C hτ hτ1 hC hF hb).linear uniqueDiffOn_univ hτ.le
    (A.vectorPlaneRead_smooth i hF).contDiffOn spaceCoordinates.toContinuousLinearMap
  simpa only [mul_assoc,ContinuousLinearEquiv.coe_coe] using hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates
lemma coordinatePolynomialValue_smooth {n : ℕ} {P : Fin 3 → Fin n → Expression}
    (hP : ∀ k l, (P k l).SmoothCoeffs Set.univ) {G : Base → Space}
    (hG : ContDiff ℝ ∞ G) (ε : ℝ) :
    ContDiff ℝ ∞ (coordinatePolynomialValue P ε G 0) := by
  apply contDiff_pi.mpr
  intro k
  have hs : ContDiff ℝ ∞ (fun p : Base => eval (P k) ε G (p,0)) := by
    have he : ContDiff ℝ ∞ (eval (P k) ε G) := contDiffOn_univ.mp (by
      simpa only [Set.univ_prod_univ] using
        (eval_smooth (U := Set.univ) (hP k) ε hG (fun _ _ => Set.mem_univ _)))
    exact he.comp (contDiff_id.prodMk contDiff_const)
  change ContDiff ℝ ∞ ((fun p : Base => eval (P k) ε G (p,0)) ∘ planeCoordinateIsometry.symm)
  exact hs.comp planeCoordinateIsometry.symm.contDiff
theorem coordinatePolynomialValue_bound {n : ℕ} {Q : Set LowJet}
    (hQ : IsCompact Q) (P : Fin 3 → Fin n → Expression)
    (hP : ∀ k l, (P k l).SmoothCoeffs Set.univ) (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (U : Set Base), IsOpen U →
      ∀ {G : Base → Space}, ContDiff ℝ ∞ G → Set.MapsTo (lowJet G) U Q →
      ∀ (s ε : ℝ), 0 < s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 →
      WeightedBound U s (m + tensorOrder P) B (lowJet G) →
      WeightedBound (planeCoordinateIsometry.symm ⁻¹' U) s m
        (D * ε / s ^ tensorLoss P) (coordinatePolynomialValue P ε G 0) := by
  classical
  choose D hD hd using fun k l => Expression.compact_phase_bound isOpen_univ hQ
    (Set.subset_univ _) (P k l) (hP k l) m B 1 hB le_rfl
  let E : ℝ := ∑ k, ∑ l, D k l
  have hE : 0 ≤ E := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => hD k l
  refine ⟨E,hE,?_⟩
  intro U hU G hG hGQ s ε hs hs1 hε hε1 hGb
  have ho (k : Fin 3) (l : Fin n) : (P k l).order ≤ tensorOrder P :=
    (Finset.le_sup (f := fun l => (P k l).order) (Finset.mem_univ l)).trans
      (Finset.le_sup (f := fun k => order (P k)) (Finset.mem_univ k))
  have hl (k : Fin 3) (l : Fin n) : (P k l).loss ≤ tensorLoss P := by
    have h₁ := Finset.le_sup (f := fun l => (P k l).loss + 6) (Finset.mem_univ l)
    change (P k l).loss + 6 ≤ loss (P k) at h₁
    have h₂ := Finset.le_sup (f := fun k => loss (P k)) (Finset.mem_univ k)
    change _ ≤ tensorLoss P at h₂
    exact (by omega : (P k l).loss ≤ loss (P k)).trans h₂
  have hsmooth (k : Fin 3) (l : Fin n) :
      ContDiff ℝ ∞ (fun p : Base => (P k l).eval G (p,0)) := by
    have hh := (P k l).eval_smooth (S := Set.univ) hG
      (fun _ _ => Set.mem_univ _) (hP k l)
    have hh' : ContDiff ℝ ∞ ((P k l).eval G) :=
      contDiffOn_univ.mp (by simpa only [Set.univ_prod_univ] using hh)
    exact hh'.comp (contDiff_id.prodMk contDiff_const)
  have hb (k : Fin 3) (l : Fin n) : WeightedBound U s m
      (D k l * ε / s ^ tensorLoss P) (fun x => ε^(l.val+1) * (P k l).eval G (x,0)) := by
    have he := hd k l U hU G (fun _ => 0) s s hs le_rfl hs1 hG contDiffOn_const hGQ
      (fun _ _ => by constructor <;> norm_num)
      (hGb.mono_order (Nat.add_le_add_left (ho k l) m))
      ((weightedBound_zero U s m (F := ℝ)).mono_const zero_le_one)
    have he' := he.const_smul hU.uniqueDiffOn (hsmooth k l).contDiffOn (ε^(l.val+1))
    apply (he'.congr (fun _ _ => by simp only [smul_eq_mul])).mono_const
    rw [abs_of_nonneg (pow_nonneg hε _)]
    have hp : ε^(l.val+1) ≤ ε := by
      simpa only [pow_one] using
        pow_le_pow_of_le_one hε hε1 (by omega : 1 ≤ l.val+1)
    calc
      _ ≤ ε * (D k l / s^(P k l).loss) := mul_le_mul_of_nonneg_right hp
        (div_nonneg (hD k l) (pow_nonneg hs.le _))
      _ ≤ ε * (D k l / s^tensorLoss P) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (hD k l) (pow_pos hs _)
          (pow_le_pow_of_le_one hs.le hs1 (hl k l))) hε
      _ = _ := by ring
  have hsum (k : Fin 3) : WeightedBound U s m
      ((∑ l, D k l) * ε / s^tensorLoss P) (fun x => eval (P k) ε G (x,0)) := by
    have hh := WeightedBound.finset_sum hU.uniqueDiffOn hs.le Finset.univ
      (fun l => D k l * ε / s^tensorLoss P)
      (fun l x => ε^(l.val+1) * (P k l).eval G (x,0))
      (fun l _ => ((hsmooth k l).const_smul (ε^(l.val+1))).contDiffOn)
      (fun l _ => hb k l)
    simpa only [eval,← Finset.sum_mul,← Finset.sum_div] using hh
  have hsource : WeightedBound U s m (E*ε/s^tensorLoss P)
      (fun x k => eval (P k) ε G (x,0)) := by
    apply WeightedBound.pi hU.uniqueDiffOn hs (by positivity)
    · intro k
      exact (ContDiff.sum (fun l _ => (hsmooth k l).const_smul (ε^(l.val+1)))).contDiffOn
    · intro k
      apply (hsum k).mono_const
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => hD k l)
            (Finset.mem_univ k)) hε) (pow_nonneg hs.le _)
  have hsourceSmooth : ContDiff ℝ ∞ (fun x k => eval (P k) ε G (x,0)) := by
    apply contDiff_pi.mpr
    intro k
    exact ContDiff.sum (fun l _ => (hsmooth k l).const_smul (ε^(l.val+1)))
  exact weightedBound_comp_isometry_on planeCoordinateIsometry.symm hU hsourceSmooth hsource
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
lemma coordinate_polynomial_taylor_identity {n : ℕ}
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) {G : Base → Space}
    {X : RealModes.RField 4} (hG : ContDiff ℝ ∞ G) (hX : ContDiff ℝ ∞ X) :
    coordinatePolynomialValue P ε (fun x => G x+X (planeCoordinateIsometry x)) 0-
      coordinatePolynomialValue P ε G 0 =
      coordinateRealLinearized P ε G X 0 + coordinateQuadraticPolynomial P ε G X 0 +
        coordinateTaylorRemainder P ε G X := by
  funext p k
  simp only [coordinateRealLinearized,coordinateQuadraticPolynomial,coordinatePolynomialValue,
    coordinateTaylorRemainder,linearized,Pi.add_apply,Pi.sub_apply,Expression.taylorRemainder]
  simp only [second_diagonal_eq_pair _ hG (hX.comp planeCoordinateIsometry.contDiff),
    mul_sub,Finset.sum_sub_distrib,Function.comp_apply]
  ring
end ClosedSurfaceR4.JetPolynomial.Perturbation
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance polynomialMetricFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polynomialMetricFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance polynomialMetricDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polynomialMetricDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polynomialMetricSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polynomialMetricSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
variable {n : A.centers → ℕ}
public def atlasPolynomialValue (P : (i : A.centers) → Fin 3 → Fin (n i) → Expression)
    (ε : ℝ) (G : M → Space) : ∀ x : M, CovariantTwoTensor x :=
  A.tensorPlaneRestore (fun i => coordinatePolynomialValue (P i) ε (A.jetChartMap i G) 0)
public def atlasPolynomialMetric (P : (i : A.centers) → Fin 3 → Fin (n i) → Expression)
    (ε : ℝ) (G : M → Space) : ∀ x : M, CovariantTwoTensor x :=
  inducedTensor G+A.atlasPolynomialValue P ε G
public def atlasPolynomialVariation (P : (i : A.centers) → Fin 3 → Fin (n i) → Expression)
    (ε : ℝ) (G X : M → Space) : ∀ x : M, CovariantTwoTensor x :=
  A.tensorPlaneRestore (fun i => coordinateRealLinearized (P i) ε (A.jetChartMap i G)
    (A.jetChartMap i X ∘ planeCoordinateIsometry.symm) 0)
public def atlasPolynomialQuadratic (P : (i : A.centers) → Fin 3 → Fin (n i) → Expression)
    (ε : ℝ) (G X : M → Space) : ∀ x : M, CovariantTwoTensor x :=
  A.tensorPlaneRestore (fun i => coordinateQuadraticPolynomial (P i) ε (A.jetChartMap i G)
    (A.jetChartMap i X ∘ planeCoordinateIsometry.symm) 0)
public def atlasPolynomialRemainder (P : (i : A.centers) → Fin 3 → Fin (n i) → Expression)
    (ε : ℝ) (G X : M → Space) : ∀ x : M, CovariantTwoTensor x :=
  A.tensorPlaneRestore (fun i => coordinateTaylorRemainder (P i) ε (A.jetChartMap i G)
    (A.jetChartMap i X ∘ planeCoordinateIsometry.symm))
omit [CompactSpace M] in
lemma atlasPolynomialValue_symmetric
    (P : (i : A.centers) → Fin 3 → Fin (n i) → Expression) (ε : ℝ) (G : M → Space) :
    ∀ x v w, A.atlasPolynomialValue P ε G x v w = A.atlasPolynomialValue P ε G x w v :=
  A.tensorPlaneRestore_symmetric _
omit [CompactSpace M] in
lemma atlasPolynomialMetric_symmetric
    (P : (i : A.centers) → Fin 3 → Fin (n i) → Expression) (ε : ℝ) (G : M → Space) :
    ∀ x v w, A.atlasPolynomialMetric P ε G x v w = A.atlasPolynomialMetric P ε G x w v := by
  intro x v w
  change inducedTensor G x v w+A.atlasPolynomialValue P ε G x v w =
    inducedTensor G x w v+A.atlasPolynomialValue P ε G x w v
  rw [inducedTensor_symmetric G x v w,A.atlasPolynomialValue_symmetric P ε G x v w]
lemma atlasPolynomialValue_smooth
    {P : (i : A.centers) → Fin 3 → Fin (n i) → Expression}
    (hP : ∀ i k l, (P i k l).SmoothCoeffs univ) {G : M → Space}
    (hG : ContMDiff planeModel spaceModel ∞ G) (ε : ℝ) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (A.atlasPolynomialValue P ε G x)) :=
  A.tensorPlaneRestore_smooth (fun i => coordinatePolynomialValue_smooth (hP i)
    (A.jetChartMap_smooth i hG) ε)
lemma atlasPolynomialMetric_smooth
    {P : (i : A.centers) → Fin 3 → Fin (n i) → Expression}
    (hP : ∀ i k l, (P i k l).SmoothCoeffs univ) {G : M → Space}
    (hG : ContMDiff planeModel spaceModel ∞ G) (ε : ℝ) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (A.atlasPolynomialMetric P ε G x)) :=
  (A.inducedTensor_smooth hG).add_section (A.atlasPolynomialValue_smooth hP hG ε)
omit [CompactSpace M] in
lemma jetChartMap_add (i : A.centers) (G X : M → Space) :
    A.jetChartMap i (G+X) = A.jetChartMap i G+A.jetChartMap i X := by
  have h := A.vectorPlaneRead_add i G X
  funext x
  have hh := congrFun h (planeCoordinateIsometry x)
  change spaceCoordinates (A.vectorChartRead i (G+X) x) =
    spaceCoordinates (A.vectorChartRead i G x)+spaceCoordinates (A.vectorChartRead i X x)
  simpa only [vectorPlaneRead,Function.comp_apply,planeCoordinateIsometry.symm_apply_apply,
    Pi.add_apply,map_add] using congrArg spaceCoordinates hh
lemma atlas_polynomial_taylor_identity
    (P : (i : A.centers) → Fin 3 → Fin (n i) → Expression) (ε : ℝ)
    {G X : M → Space} (hG : ContMDiff planeModel spaceModel ∞ G)
    (hX : ContMDiff planeModel spaceModel ∞ X) :
    A.atlasPolynomialValue P ε (G+X)-A.atlasPolynomialValue P ε G =
      A.atlasPolynomialVariation P ε G X+A.atlasPolynomialQuadratic P ε G X+
        A.atlasPolynomialRemainder P ε G X := by
  unfold atlasPolynomialValue atlasPolynomialVariation atlasPolynomialQuadratic atlasPolynomialRemainder
  rw [← A.tensorPlaneRestore_sub,← A.tensorPlaneRestore_add,← A.tensorPlaneRestore_add]
  congr 1
  funext i
  simp only [Pi.sub_apply,Pi.add_apply]
  rw [A.jetChartMap_add]
  have hh := coordinate_polynomial_taylor_identity (P i) ε (A.jetChartMap_smooth i hG)
    ((A.jetChartMap_smooth i hX).comp planeCoordinateIsometry.symm.contDiff)
  change coordinatePolynomialValue (P i) ε (fun x => A.jetChartMap i G x+A.jetChartMap i X x) 0-
    coordinatePolynomialValue (P i) ε (A.jetChartMap i G) 0 = _
  simpa only [Function.comp_apply,planeCoordinateIsometry.symm_apply_apply] using hh
lemma atlas_polynomial_metric_taylor_identity
    (P : (i : A.centers) → Fin 3 → Fin (n i) → Expression) (ε : ℝ)
    {G X : M → Space} (hG : ContMDiff planeModel spaceModel ∞ G)
    (hX : ContMDiff planeModel spaceModel ∞ X) :
    A.atlasPolynomialMetric P ε (G+X)-A.atlasPolynomialMetric P ε G =
      (linearMetricTensor G X+A.atlasPolynomialVariation P ε G X)+
      (inducedTensor X+A.atlasPolynomialQuadratic P ε G X)+
        A.atlasPolynomialRemainder P ε G X := by
  have hp := A.atlas_polynomial_taylor_identity P ε hG hX
  have hm := inducedTensor_add hG hX
  unfold atlasPolynomialMetric
  rw [hm]
  have hi : (inducedTensor G+linearMetricTensor G X+inducedTensor X+
      A.atlasPolynomialValue P ε (G+X))-(inducedTensor G+A.atlasPolynomialValue P ε G) =
      linearMetricTensor G X+inducedTensor X+
        (A.atlasPolynomialValue P ε (G+X)-A.atlasPolynomialValue P ε G) := by abel
  rw [hi,hp]
  abel
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
lemma lowJet_segment_bound {U : Set Base} (hU : IsOpen U)
    {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    {s B C : ℝ} {m : ℕ} (hs : 0 < s) (hs1 : s ≤ 1) (hC : 0 ≤ C)
    (hGb : WeightedBound U s m B (lowJet G))
    (hHb : WeightedBound U s (m + 2) C H) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    WeightedBound U s m (B + C / s ^ 2) (lowJet (fun p => G p + t • H p)) := by
  have hv := weighted_variationLowJet hU hH hs hs1 hC m hHb
  have hscl := hv.const_smul hU.uniqueDiffOn (variationLowJet_smooth hH).contDiffOn t
  have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  have hb := hscl.mono_const (mul_le_of_le_one_left (div_nonneg hC (sq_nonneg s)) ht1)
  have ha := hGb.add hU.uniqueDiffOn hs.le (lowJet_smooth hG).contDiffOn
    ((variationLowJet_smooth hH).const_smul t).contDiffOn hb
  exact ha.congr (fun p _ => lowJet_affine hG hH t p)
lemma lowJet_segment_dist {U : Set Base} (hU : IsOpen U)
    {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    {s C : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hC : 0 ≤ C)
    (hHb : WeightedBound U s 2 C H) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    {p : Base} (hp : p ∈ U) :
    dist (lowJet (fun q => G q + t • H q) p) (lowJet G p) ≤ C / s ^ 2 := by
  have hv := weighted_variationLowJet hU hH hs hs1 hC 0 hHb
  rw [lowJet_affine hG hH t p, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans (hv.norm_le hp)
theorem exists_lowJet_segment_margin {Q O : Set LowJet}
    (hQ : IsCompact Q) (hO : IsOpen O) (hQO : Q ⊆ O) :
    ∃ (ρ : ℝ) (Q' : Set LowJet), 0 < ρ ∧ IsCompact Q' ∧ Q ⊆ Q' ∧ Q' ⊆ O ∧
      ∀ {U : Set Base}, IsOpen U → ∀ {G H : Base → Space},
      ContDiff ℝ ∞ G → ContDiff ℝ ∞ H → Set.MapsTo (lowJet G) U Q →
      ∀ {s C : ℝ}, 0 < s → s ≤ 1 → 0 ≤ C → C / s ^ 2 ≤ ρ →
      WeightedBound U s 2 C H → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Set.MapsTo (lowJet (fun p => G p + t • H p)) U Q' := by
  obtain ⟨ρ,hρ,hsub⟩ := hQ.exists_cthickening_subset_open hO hQO
  refine ⟨ρ,Metric.cthickening ρ Q,hρ,hQ.cthickening,Metric.self_subset_cthickening Q,hsub,?_⟩
  intro U hU G H hG hH hGQ s C hs hs1 hC hsmall hHb t ht p hp
  exact Metric.mem_cthickening_of_dist_le _ (lowJet G p) ρ Q (hGQ hp)
    ((lowJet_segment_dist hU hG hH hs hs1 hC hHb ht hp).trans hsmall)
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem lowJet_neighborhood_of_C2 (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) {S : Set JetPolynomial.Base} (hS : IsOpen S)
    {Q O : Set LowJet} (hQ : IsCompact Q) (hO : IsOpen O) (hQO : Q ⊆ O)
    (hFQ : MapsTo (lowJet (A.jetChartMap i F)) S Q) :
    ∃ (ρ : ℝ) (Q' : Set LowJet), 0 < ρ ∧ IsCompact Q' ∧ Q' ⊆ O ∧
      ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G →
        A.WeightedBound 1 2 ρ (G-F) → MapsTo (lowJet (A.jetChartMap i G)) S Q' := by
  obtain ⟨r,Q',hr,hQ',_,hQ'O,hnear⟩ := exists_lowJet_segment_margin hQ hO hQO
  obtain ⟨D,hD,hd⟩ := A.jetPlaneRead_bound i 2
  let ρ := r/(1+D)
  have hρ : 0 < ρ := div_pos hr (by positivity)
  refine ⟨ρ,Q',hρ,hQ',hQ'O,?_⟩
  intro G hG hclose
  have hdiff := hd (G-F) (hG.sub hF) 1 ρ zero_lt_one le_rfl hρ.le hclose
  have hc := weightedBound_comp_isometry planeCoordinateIsometry
    ((A.jetChartMap_smooth i (hG.sub hF)).comp planeCoordinateIsometry.symm.contDiff) hdiff
  have he : (A.jetChartMap i (G-F) ∘ planeCoordinateIsometry.symm) ∘
      planeCoordinateIsometry = A.jetChartMap i (G-F) := by
    funext x
    simp
  change WeightedEstimates.WeightedBound univ 1 2 (D*ρ)
    ((A.jetChartMap i (G-F) ∘ planeCoordinateIsometry.symm) ∘ planeCoordinateIsometry) at hc
  rw [he] at hc
  have hc' : WeightedEstimates.WeightedBound S 1 2 (D*ρ) (A.jetChartMap i (G-F)) :=
    hc.restrict_open hS
  have hsmall : D*ρ/1^2 ≤ r := by
    dsimp [ρ]
    have hh : r/(1+D)*(1+D) = r := div_mul_cancel₀ r (by positivity)
    simp only [one_pow,div_one]
    nlinarith [div_nonneg hr.le (show 0 ≤ 1+D by positivity)]
  have hh := hnear hS (A.jetChartMap_smooth i hF) (A.jetChartMap_smooth i (hG.sub hF))
    hFQ zero_lt_one le_rfl (mul_nonneg hD hρ.le) hsmall hc' 1 ⟨by norm_num,le_rfl⟩
  have hsum : (fun p => A.jetChartMap i F p+(1 : ℝ) • A.jetChartMap i (G-F) p) =
      A.jetChartMap i G := by
    have had := A.jetChartMap_add i F (G-F)
    have hfg : F+(G-F) = G := by abel
    rw [hfg] at had
    funext p
    simpa only [one_smul,Pi.add_apply] using congrFun had.symm p
  change MapsTo (lowJet (fun p => A.jetChartMap i F p+(1 : ℝ) • A.jetChartMap i (G-F) p)) S Q' at hh
  exact Eq.mp (congrArg (fun f : JetPolynomial.Base → JetPolynomial.Space => MapsTo (lowJet f) S Q') hsum) hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
theorem compact_composition_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Base → Base} (hT : ContDiff ℝ ∞ T)
    {S : Set Base} (hS : IsOpen S) (hSc : IsCompact (closure S)) (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (f : Base → E) (C : ℝ),
      0 ≤ C → ContDiff ℝ ∞ f → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 m C f →
      WeightedBound S 1 m (D*C) (f ∘ T) := by
  obtain ⟨B,hB,hTb⟩ := compact_local_weighted_bound hS isOpen_univ hSc
    subset_closure (subset_univ _) hT.contDiffOn m
  let D : ℝ := (m.factorial : ℝ)*B^m
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos m) (one_le_pow₀ hB)
  refine ⟨D,hD,?_⟩
  intro f C hC hf hb
  have hcoord : ∀ k, 1 ≤ k → k ≤ m → ∀ x ∈ S,
      ‖iteratedFDerivWithin ℝ k T S x‖ ≤ B := by
    intro k _ hk x hx
    simpa only [one_pow,one_mul] using hTb 1 zero_le_one le_rfl k hk x hx
  have hh := hb.comp_coordinates hS.uniqueDiffOn uniqueDiffOn_univ zero_lt_one le_rfl
    hB hC hT.contDiffOn hf.contDiffOn (fun _ _ => mem_univ _) hcoord
  convert hh using 1
  dsimp only [D]
  ring
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open JetPolynomial JetVelocityCoordinates WeightedEstimates PeriodicExpansion
lemma primitiveJetProfile_bound {f : JetPolynomial.Base → Euclidean}
    (hf : ContDiff ℝ ∞ f) {C z : ℝ} (hC : 0 ≤ C) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hb : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 C f) (p : JetPolynomial.Base) :
    ‖primitiveJetProfile f z p‖ ≤ C := by
  have hw (vs : List (Fin 2)) (hlen : vs.length ≤ 2) :
      ‖iteratedDirectional (vs.map coordinateVector) f p‖ ≤ C := by
    have hv : ∀ v ∈ vs.map coordinateVector, ‖v‖ ≤ 1 := by
      intro v hv
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
      exact norm_coordinateVector_le j
    have hb' : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 (0+(vs.map coordinateVector).length) C f :=
      hb.mono_order (by simpa only [zero_add,List.length_map] using hlen)
    have hh := hb'.iteratedDirectional isOpen_univ zero_lt_one hC hf.contDiffOn
      (vs.map coordinateVector) hv 0
    simpa only [one_pow,div_one] using hh.norm_le (mem_univ p)
  have hx : ‖directionalMap f (coordinateVector 0) p‖ ≤ C := by
    dsimp only [directionalMap]
    simpa only [List.map_cons,List.map_nil,iteratedDirectional,directionalMap] using hw [0] (by decide)
  have hy : ‖directionalMap f (coordinateVector 1) p‖ ≤ C := by
    dsimp only [directionalMap]
    simpa only [List.map_cons,List.map_nil,iteratedDirectional,directionalMap] using hw [1] (by decide)
  have hdir (v : JetPolynomial.Base) : directionalMap f v = (fun q => fderiv ℝ f q v) := rfl
  have hxx : ‖directionalMap (directionalMap f (coordinateVector 0)) (coordinateVector 0) p‖ ≤ C := by
    dsimp only [directionalMap]
    rw [hdir]
    simpa only [List.map_cons,List.map_nil,iteratedDirectional,directionalMap] using hw [0,0] (by decide)
  have hxy : ‖directionalMap (directionalMap f (coordinateVector 0)) (coordinateVector 1) p‖ ≤ C := by
    dsimp only [directionalMap]
    rw [hdir]
    simpa only [List.map_cons,List.map_nil,iteratedDirectional,directionalMap] using hw [1,0] (by decide)
  have hyy : ‖directionalMap (directionalMap f (coordinateVector 1)) (coordinateVector 1) p‖ ≤ C := by
    dsimp only [directionalMap]
    rw [hdir]
    simpa only [List.map_cons,List.map_nil,iteratedDirectional,directionalMap] using hw [1,1] (by decide)
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hyy
  · exact hxy
  · change ‖z • directionalMap (directionalMap f (coordinateVector 0)) (coordinateVector 0) p‖ ≤ C
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hz]
    exact (mul_le_mul_of_nonneg_left hxx hz).trans (mul_le_of_le_one_left hC hz1)
private lemma directional_sub {f g : JetPolynomial.Base → Euclidean}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : JetPolynomial.Base) :
    directionalMap (f-g) v = directionalMap f v-directionalMap g v := by
  funext p
  change (fderiv ℝ (fun q => f q-g q) p) v = (fderiv ℝ f p) v-(fderiv ℝ g p) v
  rw [fderiv_fun_sub (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl
lemma primitiveJetProfile_sub {f g : JetPolynomial.Base → Euclidean}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : ℝ) (p : JetPolynomial.Base) :
    primitiveJetProfile (f-g) z p = primitiveJetProfile f z p-primitiveJetProfile g z p := by
  have hsecond (v w : JetPolynomial.Base) :
      directionalMap (directionalMap (f-g) v) w =
        directionalMap (directionalMap f v) w-directionalMap (directionalMap g v) w := by
    rw [directional_sub hf hg,directional_sub (directionalMap_smooth hf v) (directionalMap_smooth hg v)]
  unfold primitiveJetProfile
  simp only [hsecond]
  simp only [directional_sub hf hg]
  ext i
  fin_cases i <;> simp [smul_sub]
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceVelocityFamily.Loop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma vectorChartRead_sub (i : A.centers) (F G : M → Space) :
    A.vectorChartRead i (G-F) = A.vectorChartRead i G-A.vectorChartRead i F := by
  funext x
  unfold vectorChartRead localize
  by_cases hx : x ∈ (chart (i : M)).target <;> simp [hx,smul_sub]
theorem primitive_profile_correction_bound (i : A.centers) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ F G : M → Space,
      ContMDiff planeModel spaceModel ∞ F → ContMDiff planeModel spaceModel ∞ G →
      ∀ C z : ℝ, 0 ≤ C → 0 ≤ z → z ≤ 1 → A.WeightedBound 1 2 C (G-F) →
      ∀ p : JetPolynomial.Base,
      ‖primitiveJetProfile (A.vectorChartRead i G) z p-
        primitiveJetProfile (A.vectorChartRead i F) z p‖ ≤ D*C := by
  obtain ⟨D,hD,hd⟩ := A.vectorChartRead_bound (V := Space) i 2
  refine ⟨D,hD,?_⟩
  intro F G hF hG C z hC hz hz1 hdiff p
  have hb := hd (G-F) 1 C zero_lt_one le_rfl hC (hG.sub hF) hdiff
  rw [A.vectorChartRead_sub] at hb
  rw [← primitiveJetProfile_sub (A.vectorChartRead_smooth i hG) (A.vectorChartRead_smooth i hF)]
  exact primitiveJetProfile_bound ((A.vectorChartRead_smooth i hG).sub
    (A.vectorChartRead_smooth i hF)) (mul_nonneg hD hC) hz hz1 hb p
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetVelocityCoordinates WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma jetChartMap_sub (i : A.centers) (F G : M → Space) :
    A.jetChartMap i (G-F) = fun p => A.jetChartMap i G p-A.jetChartMap i F p := by
  unfold jetChartMap
  rw [A.vectorChartRead_sub]
  funext p
  exact map_sub spaceCoordinates _ _
theorem jetChartMap_bound (i : A.centers) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (F : M → Space), ContMDiff planeModel spaceModel ∞ F →
      ∀ C : ℝ, 0 ≤ C → A.WeightedBound 1 m C F →
      WeightedEstimates.WeightedBound univ 1 m (D*C) (A.jetChartMap i F) := by
  obtain ⟨D,hD,hd⟩ := A.vectorChartRead_bound (V := Space) i m
  refine ⟨‖spaceCoordinates.toContinuousLinearMap‖*D,mul_nonneg (norm_nonneg _) hD,?_⟩
  intro F hF C hC hb
  have hh := (hd F 1 C zero_lt_one le_rfl hC hF hb).linear uniqueDiffOn_univ zero_le_one
    (A.vectorChartRead_smooth i hF).contDiffOn spaceCoordinates.toContinuousLinearMap
  simpa only [jetChartMap,Function.comp_def,mul_assoc,ContinuousLinearEquiv.coe_coe] using hh
theorem geometricLeadingProfile_stability (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    {S : TopologicalSpace.Opens JetPolynomial.Base}
    (hFO : MapsTo (lowJet (A.jetChartMap i F)) S O) {K : Set JetPolynomial.Base}
    (hK : IsCompact K) (hKS : K ⊆ S) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ G : M → Space, ∀ hG : ContMDiff planeModel spaceModel ∞ G,
      ∀ hGO : MapsTo (lowJet (A.jetChartMap i G)) S O,
      A.WeightedBound 1 3 ρ (G-F) → ∀ p ∈ K, ∀ t : CovarianceCorrector.Period,
      ‖l.geometricLeadingProfile (A.jetChartMap i G) (A.jetChartMap_smooth i hG) hGO p t-
        l.geometricLeadingProfile (A.jetChartMap i F) (A.jetChartMap_smooth i hF) hFO p t‖ < ε := by
  obtain ⟨δ,hδ,hclose⟩ := l.geometricLeadingProfile_stability
    (A.jetChartMap_smooth i hF) hFO hK hKS ε hε
  obtain ⟨D,hD,hd⟩ := A.jetChartMap_bound i 3
  let ρ := δ/(D+1)
  have hρ : 0 < ρ := div_pos hδ (by positivity)
  refine ⟨ρ,hρ,?_⟩
  intro G hG hGO hb p hp t
  have hbound := hd (G-F) (hG.sub hF) ρ hρ.le hb
  rw [A.jetChartMap_sub] at hbound
  apply hclose _ (A.jetChartMap_smooth i hG) hGO _ p hp t
  apply (hbound.restrict_open S.isOpen).mono_const
  have he : ρ*(D+1) = δ := div_mul_cancel₀ δ (by positivity)
  nlinarith
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetVelocityCoordinates WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem phase_geometricLeadingProfile_stability (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    {T : JetPolynomial.Base → JetPolynomial.Base} (hT : ContDiff ℝ ∞ T)
    {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    {S : TopologicalSpace.Opens JetPolynomial.Base}
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base)))
    (hFO : MapsTo (lowJet (A.jetChartMap i F ∘ T)) S O) {K : Set JetPolynomial.Base}
    (hK : IsCompact K) (hKS : K ⊆ S) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ G : M → Space, ∀ hG : ContMDiff planeModel spaceModel ∞ G,
      ∀ hGO : MapsTo (lowJet (A.jetChartMap i G ∘ T)) S O,
      A.WeightedBound 1 3 ρ (G-F) → ∀ p ∈ K, ∀ t : CovarianceCorrector.Period,
      ‖l.geometricLeadingProfile (A.jetChartMap i G ∘ T) ((A.jetChartMap_smooth i hG).comp hT) hGO p t-
        l.geometricLeadingProfile (A.jetChartMap i F ∘ T) ((A.jetChartMap_smooth i hF).comp hT) hFO p t‖ < ε := by
  obtain ⟨δ,hδ,hclose⟩ := l.geometricLeadingProfile_stability
    ((A.jetChartMap_smooth i hF).comp hT) hFO hK hKS ε hε
  obtain ⟨D₀,hD₀,hd⟩ := A.jetChartMap_bound i 3
  obtain ⟨D₁,hD₁,hcomp⟩ := compact_composition_bound (E := JetPolynomial.Space) hT S.isOpen hSc 3
  let ρ := δ/(D₁*D₀+1)
  have hD : 0 ≤ D₁*D₀ := mul_nonneg (by linarith) hD₀
  have hρ : 0 < ρ := div_pos hδ (by positivity)
  refine ⟨ρ,hρ,?_⟩
  intro G hG hGO hb p hp t
  have hbound := hd (G-F) (hG.sub hF) ρ hρ.le hb
  have hc := hcomp (A.jetChartMap i (G-F)) (D₀*ρ)
    (mul_nonneg hD₀ hρ.le) (A.jetChartMap_smooth i (hG.sub hF)) hbound
  rw [A.jetChartMap_sub] at hc
  apply hclose _ ((A.jetChartMap_smooth i hG).comp hT) hGO _ p hp t
  apply hc.mono_const
  have he : ρ*(D₁*D₀+1) = δ := div_mul_cancel₀ δ (by positivity)
  nlinarith
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open RealModes SurfaceJetCoordinates GeometryPreservation
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def phaseRealChartMap (i : A.centers) (T : JetPolynomial.Base → JetPolynomial.Base) (F : M → Space) : RField 4 :=
  A.jetChartMap i F ∘ T ∘ baseEquiv.symm
lemma phaseRealChartMap_smooth (i : A.centers)
    {T : JetPolynomial.Base → JetPolynomial.Base} (hT : ContDiff ℝ ∞ T) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) :
    ContDiff ℝ ∞ (A.phaseRealChartMap i T F) :=
  (A.jetChartMap_smooth i hF).comp (hT.comp baseEquiv.symm.contDiff)
lemma phaseRealChartMap_profile (i : A.centers)
    {T : JetPolynomial.Base → JetPolynomial.Base} (hT : ContDiff ℝ ∞ T) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (z : ℝ) (p : JetPolynomial.Base) :
    boundaryProfileMap (SurfaceVelocityFamily.Loop.primitiveJetProfile (A.vectorChartRead i F ∘ T) z p) =
      realBoundaryProfile (A.phaseRealChartMap i T F) z (baseEquiv p) := by
  have he : (fun q => JetVelocityCoordinates.toEuclidean (A.phaseRealChartMap i T F (baseEquiv q))) =
      A.vectorChartRead i F ∘ T := by
    funext q
    change spaceCoordinates.symm
      (A.jetChartMap i F (T (baseEquiv.symm (baseEquiv q)))) = A.vectorChartRead i F (T q)
    rw [baseEquiv.symm_apply_apply]
    exact spaceCoordinates.symm_apply_apply _
  simpa only [he] using boundaryProfileMap_chart (A.phaseRealChartMap_smooth i hT hF) z p
lemma phaseRealChartMap_profile_error (i : A.centers)
    {T : JetPolynomial.Base → JetPolynomial.Base} (hT : ContDiff ℝ ∞ T) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (z : ℝ) (p : JetPolynomial.Base)
    (J : EuclideanBoundaryProfile) {ε : ℝ} (hε : 0 < ε)
    (hclose : ‖SurfaceVelocityFamily.Loop.primitiveJetProfile (A.vectorChartRead i F ∘ T) z p - J‖ <
      ε / (‖boundaryProfileMap‖ + 1)) :
    ‖realBoundaryProfile (A.phaseRealChartMap i T F) z (baseEquiv p) - boundaryProfileMap J‖ < ε := by
  rw [← A.phaseRealChartMap_profile i hT hF z p, ← map_sub]
  calc
    ‖boundaryProfileMap _‖ ≤ ‖boundaryProfileMap‖ *
        ‖SurfaceVelocityFamily.Loop.primitiveJetProfile (A.vectorChartRead i F ∘ T) z p - J‖ :=
      boundaryProfileMap.le_opNorm _
    _ < (‖boundaryProfileMap‖ + 1) * (ε / (‖boundaryProfileMap‖ + 1)) := by
      have hn := norm_nonneg boundaryProfileMap
      have hd : 0 < ‖boundaryProfileMap‖ + 1 := by positivity
      have he : 0 < ε / (‖boundaryProfileMap‖ + 1) := div_pos hε hd
      nlinarith [mul_le_mul_of_nonneg_left hclose.le hn]
    _ = ε := mul_div_cancel₀ ε (by positivity)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4
open SurfaceJetCoordinates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
public def surfacePhaseChart (q : M)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base) :
    OpenPartialHomeomorph M SmallModes.Base :=
  ((FiniteOrderSmoothing.chart q).trans e).transHomeomorph baseEquiv.toHomeomorph
omit [IsManifold planeModel ∞ M] in
lemma surfacePhaseChart_apply (q : M)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base) (p : M) :
    surfacePhaseChart q e p = baseEquiv (e (FiniteOrderSmoothing.chart q p)) := rfl
omit [IsManifold planeModel ∞ M] in
lemma surfacePhaseChart_symm_apply (q : M)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base) (x : SmallModes.Base) :
    (surfacePhaseChart q e).symm x =
      (FiniteOrderSmoothing.chart q).symm (e.symm (baseEquiv.symm x)) := rfl
lemma surfacePhaseChart_smooth (q : M)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) :
    ContMDiffOn planeModel 𝓘(ℝ,SmallModes.Base) ∞ (surfacePhaseChart q e)
      (surfacePhaseChart q e).source := by
  exact (baseEquiv.contDiff.comp he).contMDiff.comp_contMDiffOn
    ((FiniteOrderSmoothing.chart_smooth q).mono (fun _ hx => hx.1))
lemma surfacePhaseChart_symm_smooth (q : M)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (hi : ContDiff ℝ ∞ e.symm) :
    ContMDiffOn 𝓘(ℝ,SmallModes.Base) planeModel ∞ (surfacePhaseChart q e).symm
      (surfacePhaseChart q e).target := by
  exact (FiniteOrderSmoothing.chart_symm_smooth q).comp
    (hi.comp baseEquiv.symm.contDiff).contMDiff.contMDiffOn (fun _ hx => hx.2)
public def surfacePhaseTransition (p : M)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base) (q : M)
    (f : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base) :
    OpenPartialHomeomorph SmallModes.Base SmallModes.Base :=
  (surfacePhaseChart p e).symm.trans (surfacePhaseChart q f)
lemma surfacePhaseTransition_smooth (p : M)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (hi : ContDiff ℝ ∞ e.symm) (q : M)
    (f : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (surfacePhaseTransition p e q f) (surfacePhaseTransition p e q f).source := by
  apply ContMDiffOn.contDiffOn
  exact (surfacePhaseChart_smooth q f hf).comp
    ((surfacePhaseChart_symm_smooth p e hi).mono (fun _ hx => hx.1)) (fun _ hx => hx.2)
lemma surfacePhaseTransition_det_ne (p : M)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm) (q : M)
    (f : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    {x : SmallModes.Base} (hx : x ∈ (surfacePhaseTransition p e q f).source) :
    RealModes.coordDet (fderiv ℝ (surfacePhaseTransition p e q f) x) ≠ 0 := by
  let T := surfacePhaseTransition p e q f
  have hs : ContDiffOn ℝ ∞ T T.source := surfacePhaseTransition_smooth p e hi q f hf
  have ht : ContDiffOn ℝ ∞ T.symm T.target := by
    change ContDiffOn ℝ ∞ (surfacePhaseTransition q f p e) (surfacePhaseTransition q f p e).source
    exact surfacePhaseTransition_smooth q f hfi p e he
  exact RealModes.coordDet_fderiv_ne_zero_of_local_inverse T.open_source T.open_target
    hs ht T.mapsTo (fun y hy => T.left_inv hy) hx
public def surfacePhaseMap (q : M)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base) (F : M → Space) :
    SmallModes.Base → NormalFrame.Vec := spaceCoordinates ∘ F ∘ (surfacePhaseChart q e).symm
omit [IsManifold planeModel ∞ M] in
lemma surfacePhaseMap_transition_germ (p q : M)
    (e f : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base) (F : M → Space)
    {x : SmallModes.Base} (hx : x ∈ (surfacePhaseTransition p e q f).source) :
    surfacePhaseMap p e F =ᶠ[𝓝 x]
      surfacePhaseMap q f F ∘ surfacePhaseTransition p e q f := by
  filter_upwards [(surfacePhaseTransition p e q f).open_source.mem_nhds hx] with y hy
  change spaceCoordinates (F ((surfacePhaseChart p e).symm y)) =
    spaceCoordinates (F ((surfacePhaseChart q f).symm
      ((surfacePhaseChart q f) ((surfacePhaseChart p e).symm y))))
  have hyj : (surfacePhaseChart p e).symm y ∈ (surfacePhaseChart q f).source := hy.2
  rw [(surfacePhaseChart q f).left_inv hyj]
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry Set Filter
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
lemma coordinateInverse_mfderiv_injective (p : M) {x : SmallModes.Base}
    (hx : x ∈ coordinateDomain p) :
    Function.Injective (mfderiv 𝓘(ℝ,SmallModes.Base) planeModel (coordinateInverse p) x) := by
  have hxt : x ∈ (coordinateChart p).target := by rwa [coordinateChart_target]
  have hs : coordinateInverse p x ∈ (coordinateChart p).source := by
    rw [← coordinateChart_symm_apply]
    exact (coordinateChart p).map_target hxt
  have hi := ((coordinateInverse_smoothOn p) x hx).contMDiffAt
    ((coordinateDomain_open p).mem_nhds hx)
  have hc := ((coordinateChart_smoothOn p) (coordinateInverse p x) hs).contMDiffAt
    ((coordinateChart p).open_source.mem_nhds hs)
  have he : coordinateChart p ∘ coordinateInverse p =ᶠ[𝓝 x] id := by
    filter_upwards [(coordinateDomain_open p).mem_nhds hx] with y hy
    change coordinateChart p (coordinateInverse p y) = y
    rw [← coordinateChart_symm_apply]
    exact (coordinateChart p).right_inv (by rwa [coordinateChart_target])
  have hd : (mfderiv planeModel 𝓘(ℝ,SmallModes.Base) (coordinateChart p) (coordinateInverse p x)).comp
      (mfderiv 𝓘(ℝ,SmallModes.Base) planeModel (coordinateInverse p) x) =
      ContinuousLinearMap.id ℝ SmallModes.Base := by
    rw [← mfderiv_comp x (hc.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp)),
      he.mfderiv_eq,mfderiv_id]
    rfl
  intro v w hv
  have hvw := congrArg (mfderiv planeModel 𝓘(ℝ,SmallModes.Base)
    (coordinateChart p) (coordinateInverse p x)) hv
  have hdv := congrArg (fun L : SmallModes.Base →L[ℝ] SmallModes.Base => L v) hd
  have hdw := congrArg (fun L : SmallModes.Base →L[ℝ] SmallModes.Base => L w) hd
  exact hdv.symm.trans (hvw.trans hdw)
lemma coordinateMetric_continuousOn (g : SmoothMetric M) (p : M) :
    ContinuousOn (coordinateMetric g p) (coordinateDomain p) := by
  apply continuousOn_pi.mpr
  intro i
  exact metricPullback_continuousOn g (coordinateDomain_open p) (coordinateInverse_smoothOn p) _ _
lemma coordinateMetric_positive (g : SmoothMetric M) (p : M) {x : SmallModes.Base}
    (hx : x ∈ coordinateDomain p) :
    0 < coordinateMetric g p x 0 ∧
      0 < coordinateMetric g p x 0 * coordinateMetric g p x 2 - (coordinateMetric g p x 1)^2 := by
  apply (tensor_positive_iff _).mp
  intro v hv
  rw [coordinateMetric_evaluate]
  exact metricPullback_pos g (coordinateInverse_mfderiv_injective p hx) hv
theorem coordinateMetric_compact_positive (g : SmoothMetric M) (p : M) {K : Set SmallModes.Base}
    (hK : IsCompact K) (hKs : K ⊆ coordinateDomain p) :
    IsCompact (coordinateMetric g p '' K) ∧
      (∀ H ∈ coordinateMetric g p '' K, 0 < H 0) ∧
      (∀ H ∈ coordinateMetric g p '' K, 0 < H 0*H 2-(H 1)^2) := by
  refine ⟨hK.image_of_continuousOn ((coordinateMetric_continuousOn g p).mono hKs),?_,?_⟩
  · rintro H ⟨x,hx,rfl⟩
    exact (coordinateMetric_positive g p (hKs hx)).1
  · rintro H ⟨x,hx,rfl⟩
    exact (coordinateMetric_positive g p (hKs hx)).2
end ClosedSurfaceR4
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry Set Bundle Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
lemma metricPullback_smoothOn (g : SmoothMetric M) {φ : Base → M} {O : Set Base}
    (hO : IsOpen O) (hφ : ContMDiffOn 𝓘(ℝ, Base) planeModel ∞ φ O) (v w : Base) :
    ContDiffOn ℝ ∞ (fun x => metricPullback g φ x v w) O := by
  let : RiemannianBundle (fun p : M => TangentSpace planeModel p) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle planeModel ∞ Plane (fun p : M => TangentSpace planeModel p) :=
    ⟨g.inner,g.contMDiff,fun _ _ _ => rfl⟩
  have htm := hφ.contMDiffOn_tangentMapWithin (m := (∞ : ℕ∞ω)) (by simp) hO.uniqueMDiffOn
  have hs (v : Base) : ContMDiff 𝓘(ℝ,Base) (𝓘(ℝ,Base)).tangent ∞ (fun x : Base =>
      (⟨x,v⟩ : TangentBundle 𝓘(ℝ, Base) Base)) := by
    exact contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hv (v : Base) : ContMDiffOn 𝓘(ℝ,Base) planeModel.tangent ∞ (fun x : Base =>
      (⟨φ x,mfderiv 𝓘(ℝ, Base) planeModel φ x v⟩ : TangentBundle planeModel M)) O := by
    have hh := htm.comp (hs v).contMDiffOn (fun x hx => hx)
    apply hh.congr
    intro x hx
    simp only [Function.comp_apply, tangentMapWithin]
    rw [mfderivWithin_of_mem_nhds (hO.mem_nhds hx)]
  exact ((hv v).inner_bundle (hv w)).contDiffOn
lemma coordinateMetric_smoothOn (g : SmoothMetric M) (p : M) :
    ContDiffOn ℝ ∞ (coordinateMetric g p) (coordinateDomain p) := by
  apply contDiffOn_pi.mpr
  intro i
  exact metricPullback_smoothOn g (coordinateDomain_open p) (coordinateInverse_smoothOn p) _ _
end ClosedSurfaceR4
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry Set
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
theorem coordinateMetric_ball_bounds (g : SmoothMetric M) (p : M) {r : ℝ}
    (hball : Metric.closedBall (coordinateCenter p) r ⊆ coordinateDomain p) :
    let U := Metric.ball (coordinateCenter p) r
    let T := coordinateMetric g p '' Metric.closedBall (coordinateCenter p) r
    IsCompact T ∧ (∀ H ∈ T, 0 < H 0) ∧ (∀ H ∈ T, 0 < H 0*H 2-(H 1)^2) ∧
      (∀ x ∈ U, coordinateMetric g p x ∈ T) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ U, ∀ y ∈ U,
        ‖coordinateMetric g p y-coordinateMetric g p x‖ ≤ L*‖y-x‖ := by
  dsimp only
  obtain ⟨hT,hT0,hTd⟩ := coordinateMetric_compact_positive g p
    (isCompact_closedBall (coordinateCenter p) r) hball
  refine ⟨hT,hT0,hTd,fun x hx => ⟨x,Metric.ball_subset_closedBall hx,rfl⟩,?_⟩
  have hc := (coordinateMetric_smoothOn g p).continuousOn_fderiv_of_isOpen
    (coordinateDomain_open p) (by simp)
  obtain ⟨L,hL⟩ := (isCompact_closedBall (coordinateCenter p) r).exists_bound_of_continuousOn
    (hc.mono hball)
  refine ⟨max 0 L,le_max_left _ _,fun x hx y hy => ?_⟩
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) _ _ (convex_ball _ _) hx hy
  · intro a ha
    exact (((coordinateMetric_smoothOn g p) a (hball (Metric.ball_subset_closedBall ha))).contDiffAt
      ((coordinateDomain_open p).mem_nhds (hball (Metric.ball_subset_closedBall ha)))).differentiableAt
      (by simp)
  · intro a ha
    exact (hL a (Metric.ball_subset_closedBall ha)).trans (le_max_right _ _)
end ClosedSurfaceR4
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry Set
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
theorem finite_atlas_metric_bounds {ι : Type*} [Fintype ι]
    (g : SmoothMetric M) (p : ι → M) (r : ι → ℝ)
    (hball : ∀ i, Metric.closedBall (coordinateCenter (p i)) (r i) ⊆ coordinateDomain (p i)) :
    ∃ T : Set PhaseMean.Tensor, ∃ L : ℝ,
      IsCompact T ∧ (∀ H ∈ T, 0 < H 0) ∧ (∀ H ∈ T, 0 < H 0*H 2-(H 1)^2) ∧ 0 ≤ L ∧
      (∀ i x, x ∈ Metric.ball (coordinateCenter (p i)) (r i) → coordinateMetric g (p i) x ∈ T) ∧
      (∀ i x, x ∈ Metric.ball (coordinateCenter (p i)) (r i) → ∀ y,
        y ∈ Metric.ball (coordinateCenter (p i)) (r i) →
        ‖coordinateMetric g (p i) y-coordinateMetric g (p i) x‖ ≤ L*‖y-x‖) := by
  classical
  have hb (i : ι) := coordinateMetric_ball_bounds g (p i) (hball i)
  choose L hL hLip using fun i => (hb i).2.2.2.2
  let T : Set PhaseMean.Tensor := ⋃ i, coordinateMetric g (p i) '' Metric.closedBall (coordinateCenter (p i)) (r i)
  refine ⟨T,∑ i, L i,?_,?_,?_,Finset.sum_nonneg (fun i _ => hL i),?_,?_⟩
  · exact isCompact_iUnion (fun i => (hb i).1)
  · intro H hH
    obtain ⟨i,hi⟩ := mem_iUnion.mp hH
    exact (hb i).2.1 H hi
  · intro H hH
    obtain ⟨i,hi⟩ := mem_iUnion.mp hH
    exact (hb i).2.2.1 H hi
  · intro i x hx
    exact mem_iUnion.mpr ⟨i,(hb i).2.2.2.1 x hx⟩
  · intro i x hx y hy
    apply (hLip i x hx y hy).trans
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hL j) (Finset.mem_univ i)) (norm_nonneg _)
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M]
theorem exists_smoothingAtlas_subordinate_locally_one (V : M → Set M)
    (hV : ∀ p, IsOpen (V p)) (hpV : ∀ p, p ∈ V p) :
    ∃ A : SmoothingAtlas M,
      (∀ i : A.centers, tsupport (A.weight i) ⊆ V (i : M)) ∧
      ∀ (i : A.centers) (x : M), x ∈ tsupport (A.weight i) →
        A.outer i =ᶠ[𝓝 x] (fun _ => 1) := by
  classical
  obtain ⟨t,ψ,hψ,hsupp,_,_,hsum⟩ :=
    PhaseGeometry.exists_finite_smooth_square_partition (E := Plane)
      (fun p : M => V p ∩ (chart p).source)
      (fun p => (hV p).inter (chart p).open_source)
      (fun p => ⟨hpV p,by rw [chart_source]; exact mem_chart_source Plane p⟩)
  have hchart (i : t) : tsupport (ψ i) ⊆ (chart (i : M)).source :=
    fun x hx => (hsupp i hx).2
  have hout : ∀ i : t, ∃ χ : M → ℝ,
      ContMDiff planeModel 𝓘(ℝ) ∞ χ ∧
      tsupport χ ⊆ (chart (i : M)).source ∧
      ∀ x ∈ tsupport (ψ i), χ =ᶠ[𝓝 x] (fun _ => 1) := by
    intro i
    have hc : IsCompact (tsupport (ψ i)) := (isClosed_tsupport _).isCompact
    obtain ⟨B,hB,hKB,hBc⟩ := hc.exists_isOpen_closure_subset
      (((hV (i : M)).inter (chart (i : M)).open_source).mem_nhdsSet.mpr (hsupp i))
    obtain ⟨O,hO,hKO,hOc⟩ := hc.exists_isOpen_closure_subset (hB.mem_nhdsSet.mpr hKB)
    obtain ⟨χ,hχ,_,hχs,hχone⟩ :=
      exists_contMDiff_support_eq_eq_one_iff (I := planeModel) (n := (⊤ : ℕ∞))
        hB isClosed_closure hOc
    refine ⟨χ,hχ,?_,?_⟩
    · change closure (Function.support χ) ⊆ _
      rw [hχs]
      exact fun x hx => (hBc hx).2
    · intro x hx
      filter_upwards [hO.mem_nhds (hKO hx)] with y hy
      exact (hχone y).mp (subset_closure hy)
  choose χ hχ hχs hχone using hout
  let A : SmoothingAtlas M :=
    ⟨t,ψ,χ,hψ,hchart,hχ,hχs,fun i x hx => (hχone i x hx).eq_of_nhds,hsum⟩
  exact ⟨A,(fun i x hx => (hsupp i hx).1),hχone⟩
theorem exists_smoothingAtlas_subordinate (V : M → Set M)
    (hV : ∀ p, IsOpen (V p)) (hpV : ∀ p, p ∈ V p) :
    ∃ A : SmoothingAtlas M, ∀ i : A.centers, tsupport (A.weight i) ⊆ V (i : M) := by
  obtain ⟨A,hA,_⟩ := exists_smoothingAtlas_subordinate_locally_one V hV hpV
  exact ⟨A,hA⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Filter TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
public def PhasePatch.phaseBasis {F : M → Space} {H : Base → PhaseMean.Tensor} {p : M}
    (P : PhasePatch F H p) : PhaseBasis where
  ξ := P.ξ
  Q := P.Q
  decomposition := P.decomposition
  nonzero := fun j => ((P.admissible _ P.centerO).2.2.1 j).1
namespace FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation
omit [IsManifold planeModel ∞ M] in
lemma planeCoordinateIsometry_chart (p x : M) :
    planeCoordinateIsometry (chart p x) = planeCoordinates (chartAt Plane p x) := rfl
omit [IsManifold planeModel ∞ M] in
lemma coordinateMap_chart_symm (F : M → Space) (p : M) (x : SmallModes.Base) :
    coordinateMap F p x = spaceCoordinates (F ((chart p).symm (planeCoordinateIsometry.symm x))) := rfl
variable [T2Space M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [T2Space M] [CompactSpace M] in
lemma vectorPlaneRead_eventually_coordinateMap
    (F : M → Space) (i : A.centers)
    (houter : ∀ x ∈ tsupport (A.weight i), A.outer i =ᶠ[𝓝 x] (fun _ => 1))
    {p : M} (hp : p ∈ tsupport (A.weight i)) :
    (spaceCoordinates ∘ A.vectorPlaneRead i F) =ᶠ[
      𝓝 (planeCoordinateIsometry (chart (i : M) p))] coordinateMap F (i : M) := by
  let x := planeCoordinateIsometry (chart (i : M) p)
  let inv : SmallModes.Base → M := fun z => (chart (i : M)).symm (planeCoordinateIsometry.symm z)
  have hpS := A.weight_support i hp
  have hinv : inv x = p := by
    dsimp [inv,x]
    rw [LinearIsometryEquiv.symm_apply_apply,(chart (i : M)).left_inv hpS]
  have hc : ContinuousAt inv x := by
    apply ContinuousAt.comp
    · apply (chart (i : M)).continuousAt_symm
      simpa only [x,LinearIsometryEquiv.symm_apply_apply] using (chart (i : M)).map_source hpS
    · exact planeCoordinateIsometry.symm.continuous.continuousAt
  have ht : Tendsto inv (𝓝 x) (𝓝 p) := by simpa only [ContinuousAt,hinv] using hc
  have ho : ∀ᶠ z in 𝓝 x, A.outer i (inv z) = 1 := (houter p hp).comp_tendsto ht
  have htarget : ∀ᶠ z in 𝓝 x,
      planeCoordinateIsometry.symm z ∈ (chart (i : M)).target :=
    ((chart (i : M)).open_target.preimage planeCoordinateIsometry.symm.continuous).mem_nhds
      (by simpa only [Set.mem_preimage,x,LinearIsometryEquiv.symm_apply_apply] using
        (chart (i : M)).map_source hpS)
  filter_upwards [ho,htarget] with z hz htgt
  change spaceCoordinates (localize (i : M) (A.outer i) F (planeCoordinateIsometry.symm z)) = _
  rw [localize,indicator_of_mem htgt]
  change spaceCoordinates (A.outer i (inv z)^2 • F (inv z)) = _
  rw [hz,one_pow,one_smul]
  exact (coordinateMap_chart_symm F (i : M) z).symm
end SmoothingAtlas
theorem exists_good_smoothingAtlas {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (hImm : ∀ p, Function.Injective (mfderiv planeModel spaceModel F p))
    (hB : ∀ p, ∃ v w : SmallModes.Base,
      realSecondForm (coordinateMap F p) v w (coordinateCenter p) ≠ 0)
    (H : M → SmallModes.Base → PhaseMean.Tensor)
    (hH : ∀ p, ContinuousAt (H p) (coordinateCenter p))
    (hH0 : ∀ p, 0 < H p (coordinateCenter p) 0)
    (hHdet : ∀ p, 0 < H p (coordinateCenter p) 0 * H p (coordinateCenter p) 2 -
      (H p (coordinateCenter p) 1)^2) :
    ∃ (A : SmoothingAtlas M) (P : ∀ p, PhasePatch F (H p) p),
      (∀ i : A.centers, tsupport (A.weight i) ⊆ (P (i : M)).V) ∧
      (∀ i x, x ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 x] (fun _ => 1)) ∧
      ∀ (i : A.centers) (x : SmallModes.Base),
        x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
        Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) x) ∧
        (∀ j, 0 < (P (i : M)).Q j (H (i : M) x)) ∧
        (∀ j, Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x)
          ((P (i : M)).ξ j)) ∧
        (∀ j k, j ≠ k →
          Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x)
            ((P (i : M)).ξ j + (P (i : M)).ξ k) ∧
          Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x)
            ((P (i : M)).ξ j - (P (i : M)).ξ k)) := by
  classical
  let P : ∀ p, PhasePatch F (H p) p := fun p =>
    Classical.choice (exists_phasePatch hF p (hImm p) (hB p) (hH p) (hH0 p) (hHdet p))
  obtain ⟨A,hsub,houter⟩ := exists_smoothingAtlas_subordinate_locally_one
    (fun p => (P p).V) (fun p => (P p).openV) (fun p => (P p).centerV)
  refine ⟨A,P,hsub,houter,?_⟩
  intro i x hx
  change x ∈ planeCoordinateIsometry '' ((chart (i : M)) '' tsupport (A.weight i)) at hx
  rcases hx with ⟨y,⟨p,hp,rfl⟩,rfl⟩
  have hO : planeCoordinateIsometry (chart (i : M) p) ∈ (P (i : M)).O := by
    simpa only [planeCoordinateIsometry_chart] using (P (i : M)).mapsV p (hsub i hp)
  have he := A.vectorPlaneRead_eventually_coordinateMap F i (houter i) hp
  have hder := he.fderiv_eq (𝕜 := ℝ)
  have hsecond := (realSecondTensor_eventuallyEq he).eq_of_nhds
  have ha := (P (i : M)).admissible _ hO
  rw [← hder,← hsecond] at ha
  exact ha
end FiniteOrderSmoothing
end ClosedSurfaceR4
end
end

section
noncomputable section
open scoped ContDiff Convolution Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open MeasureTheory Set Filter ContinuousLinearMap
open JetPolynomial (Base)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
lemma fderiv_smooth_C1 (r : ℕ) {s : ℝ} (hs : 0 < s) {f : Base → E}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (x : Base) :
    fderiv ℝ (smooth r s f) x = smooth r s (fderiv ℝ f) x := by
  let L : ℝ →L[ℝ] E →L[ℝ] E := lsmul ℝ ℝ
  have hk : LocallyIntegrable (dilate (kernel r) s) volume :=
    (((smooth_dilate (kernel_smooth r) s).continuous).integrable_of_hasCompactSupport
      (compact_dilate (kernel_compact r) hs.ne')).locallyIntegrable
  have h := hfc.hasFDerivAt_convolution_right L hk hf x
  have heq : ((dilate (kernel r) s) ⋆[L.precompR Base, volume] fderiv ℝ f) x =
      smooth r s (fderiv ℝ f) x := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => by ext v; rfl)
  exact h.fderiv.trans heq
theorem smooth_uniform_approximation (r : ℕ) {f : Base → E}
    (hf : UniformContinuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ, 0 < s → s < η →
      ∀ x : Base, ‖smooth r s f x-f x‖ ≤ ε := by
  let C : ℝ := ∫ y, ‖kernel r y‖
  have hC : 0 ≤ C := integral_nonneg (fun _ => norm_nonneg _)
  have ha : 0 < ε/(C+1) := div_pos hε (by linarith)
  obtain ⟨δ,hδ,hδf⟩ := Metric.uniformContinuous_iff.mp hf (ε/(C+1)) ha
  obtain ⟨R,hR,hRK⟩ := (kernel_compact r).isCompact.isBounded.exists_pos_norm_le
  refine ⟨δ/(R+1),div_pos hδ (by linarith),?_⟩
  intro s hs hsη x
  let k := dilate (kernel r) s
  have hk : HasCompactSupport k := compact_dilate (kernel_compact r) hs.ne'
  have hkc : Continuous k := (smooth_dilate (kernel_smooth r) s).continuous
  have hki : Integrable k volume := hkc.integrable_of_hasCompactSupport hk
  have hloc : LocallyIntegrable f volume := hf.continuous.locallyIntegrable
  have hif := hk.convolutionExists_left (lsmul ℝ ℝ) hkc hloc x
  have hif' : Integrable (fun y => k y • f (x-y)) volume := hif
  have heq : smooth r s f x-f x = ∫ y, k y • (f (x-y)-f x) := by
    symm
    simp_rw [smul_sub]
    rw [integral_sub hif' (hki.smul_const (f x)),integral_smul_const]
    change smooth r s f x-(∫ y, dilate (kernel r) s y) • f x = _
    rw [mass_dilate _ hs,kernel_mass,one_smul]
  have hbound (y : Base) : ‖k y • (f (x-y)-f x)‖ ≤ ‖k y‖*(ε/(C+1)) := by
    by_cases hy : k y = 0
    · simp [hy]
    have hyn : kernel r (s⁻¹ • y) ≠ 0 := (mul_ne_zero_iff.mp hy).2
    have hyR := hRK (s⁻¹ • y) (subset_tsupport _ hyn)
    have hn : ‖y‖ ≤ R*s := by
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hs] at hyR
      have hh : ‖y‖/s ≤ R := by simpa only [div_eq_mul_inv,mul_comm] using hyR
      exact (div_le_iff₀ hs).mp hh
    have hsR : R*s < δ := by
      have hh := (lt_div_iff₀ (show 0 < R+1 by linarith)).mp hsη
      nlinarith
    have hd : dist (x-y) x < δ := by
      simpa only [dist_eq_norm,sub_sub_cancel_left,norm_neg] using hn.trans_lt hsR
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (le_of_lt (by
      simpa only [dist_eq_norm] using hδf hd)) (norm_nonneg _)
  rw [heq]
  calc
    ‖∫ y, k y • (f (x-y)-f x)‖ ≤ ∫ y, ‖k y‖*(ε/(C+1)) :=
      norm_integral_le_of_norm_le (hki.norm.mul_const _) (Eventually.of_forall hbound)
    _ = C*(ε/(C+1)) := by rw [integral_mul_const,norm_mass_dilate _ hs]
    _ ≤ ε := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (show 0 < C+1 by linarith)).mpr
      nlinarith
theorem smooth_C1_approximation (r : ℕ) {f : Base → E}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ, 0 < s → s < η →
      ContDiff ℝ ∞ (smooth r s f) ∧
      ∀ x, ‖smooth r s f x-f x‖ ≤ ε ∧
        ‖fderiv ℝ (smooth r s f) x-fderiv ℝ f x‖ ≤ ε := by
  have hu := hfc.uniformContinuous_of_continuous hf.continuous
  have hd : UniformContinuous (fderiv ℝ f) :=
    (hfc.fderiv ℝ).uniformContinuous_of_continuous (hf.continuous_fderiv one_ne_zero)
  obtain ⟨η₁,hη₁,h₁⟩ := smooth_uniform_approximation r hu hε
  obtain ⟨η₂,hη₂,h₂⟩ := smooth_uniform_approximation r hd hε
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,?_⟩
  intro s hs hsη
  refine ⟨smooth_smooth r hs hf.continuous.locallyIntegrable,?_⟩
  intro x
  refine ⟨h₁ s hs (hsη.trans_le (min_le_left _ _)) x,?_⟩
  rw [fderiv_smooth_C1 r hs hf hfc]
  exact h₂ s hs (hsη.trans_le (min_le_right _ _)) x
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Filter WeightedEstimates
open JetPolynomial (Base)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma localizedComposition_C1 {O : Set Base} (hO : IsOpen O)
    {χ : Base → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ O)
    {T : Base → Base} (hT : ContDiffOn ℝ ∞ T O)
    {f : Base → V} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (fun x => χ x • f (T x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport χ
  · have ht : ContDiffAt ℝ 1 T x :=
      (hT.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt (hO.mem_nhds (hs hx))
    exact (hχ.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt.smul (hf.contDiffAt.comp x ht)
  · apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [Pi.zero_apply] at hy
    rw [hy,zero_smul]
theorem compact_localized_C1_bound {O K : Set Base}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    {χ : Base → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    {T : Base → Base} (hT : ContDiffOn ℝ ∞ T O) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : Base → V) (C : ℝ), 0 ≤ C →
      ContDiff ℝ 1 f → (∀ x, ‖f x‖ ≤ C ∧ ‖fderiv ℝ f x‖ ≤ C) →
      ∀ x, ‖χ x • f (T x)‖ ≤ D*C ∧
        ‖fderiv ℝ (fun y => χ y • f (T y)) x‖ ≤ D*C := by
  obtain ⟨A,hA,hAb⟩ := compact_coefficient_bound hO.uniqueDiffOn hK hKO hχ.contDiffOn 1
  obtain ⟨B,hB,hBb⟩ := compact_coefficient_bound hO.uniqueDiffOn hK hKO hT 1
  refine ⟨A+A*B,by positivity,?_⟩
  intro f C hC hf hb x
  by_cases hx : x ∈ tsupport χ
  · have hxO := hKO (hχK hx)
    have hAx : ‖χ x‖ ≤ A := by
      simpa only [norm_iteratedFDerivWithin_zero] using hAb 0 (by omega) x (hχK hx)
    have hA' : ‖fderiv ℝ χ x‖ ≤ A := by
      have hh := hAb 1 le_rfl x (hχK hx)
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn
        ((hχ.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt) hxO] at hh
      simpa only [norm_iteratedFDeriv_one] using hh
    have ht : ContDiffAt ℝ 1 T x := (hT.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (hO.mem_nhds hxO)
    have hB' : ‖fderiv ℝ T x‖ ≤ B := by
      have hh := hBb 1 le_rfl x (hχK hx)
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn ht hxO] at hh
      simpa only [norm_iteratedFDeriv_one] using hh
    refine ⟨?_,?_⟩
    · calc
        ‖χ x • f (T x)‖ = ‖χ x‖*‖f (T x)‖ := norm_smul _ _
        _ ≤ A*C := mul_le_mul hAx (hb _).1 (norm_nonneg _) (by linarith)
        _ ≤ (A+A*B)*C := by nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ A) (by linarith : 0 ≤ B)) hC]
    · have htc := (hf.differentiable one_ne_zero (T x)).comp x
        (ht.differentiableAt one_ne_zero)
      rw [fderiv_fun_smul (f := fun y => f (T y)) (hχ.differentiable (by simp) x) htc]
      change ‖χ x • fderiv ℝ (f ∘ T) x + (fderiv ℝ χ x).smulRight (f (T x))‖ ≤ _
      rw [fderiv_comp x (hf.differentiable one_ne_zero (T x)) (ht.differentiableAt one_ne_zero)]
      calc
        _ ≤ ‖χ x • ((fderiv ℝ f (T x)).comp (fderiv ℝ T x))‖+
            ‖(fderiv ℝ χ x).smulRight (f (T x))‖ := norm_add_le _ _
        _ ≤ ‖χ x‖*(‖fderiv ℝ f (T x)‖*‖fderiv ℝ T x‖)+‖fderiv ℝ χ x‖*‖f (T x)‖ := by
          rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply]
          exact add_le_add (mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)) le_rfl
        _ ≤ A*(C*B)+A*C := by gcongr; exact (hb _).2; exact (hb _).1
        _ = (A+A*B)*C := by ring
  · have hz := notMem_tsupport_iff_eventuallyEq.mp hx
    have heq : (fun y => χ y • f (T y)) =ᶠ[𝓝 x] (fun _ => (0 : V)) := by
      filter_upwards [hz] with y hy
      simp only [Pi.zero_apply] at hy
      rw [hy,zero_smul]
    have hval : χ x • f (T x) = 0 := heq.self_of_nhds
    have hd : fderiv ℝ (fun y => χ y • f (T y)) x = 0 := by
      rw [heq.fderiv_eq]
      exact fderiv_const_apply (0 : V)
    rw [hval,hd,norm_zero,norm_zero]
    constructor <;> positivity
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma localize_C1 (p : M) {ψ : M → ℝ} (hψ : ContMDiff planeModel 𝓘(ℝ) ∞ ψ)
    (hsupp : tsupport ψ ⊆ (chart p).source) {f : M → V}
    (hf : ContMDiff planeModel 𝓘(ℝ, V) 1 f) : ContDiff ℝ 1 (localize p ψ f) := by
  have hchart : ContMDiffOn 𝓘(ℝ, Base) planeModel 1 (chart p).symm (chart p).target := (chart_symm_smooth p).of_le (WithTop.coe_le_coe.mpr le_top)
  have hlocal : ContDiffOn ℝ 1
      (fun x => (ψ ((chart p).symm x)) ^ 2 • f ((chart p).symm x)) (chart p).target :=
    ((((hψ.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).comp_contMDiffOn hchart).pow 2).smul
      (hf.comp_contMDiffOn hchart)).contDiffOn
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport (localize p ψ f)
  · obtain ⟨y,hy,hxy⟩ := localize_tsupport p hsupp f hx
    have hxT : x ∈ (chart p).target := hxy ▸ (chart p).map_source (hsupp hy)
    apply (hlocal.contDiffAt ((chart p).open_target.mem_nhds hxT)).congr_of_eventuallyEq
    filter_upwards [(chart p).open_target.mem_nhds hxT] with z hz
    exact indicator_of_mem hz _
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)
omit [CompactSpace M] in
lemma restore_C1 (p : M) {χ : M → ℝ} (hχ : ContMDiff planeModel 𝓘(ℝ) ∞ χ)
    (hs : tsupport χ ⊆ (chart p).source) {h : Base → V} (hh : ContDiff ℝ 1 h) :
    ContMDiff planeModel 𝓘(ℝ, V) 1 (restore p χ h) := by
  have heq : restore p χ h = fun x => χ x • h (chart p x) := by
    funext x
    by_cases hx : x ∈ (chart p).source
    · simp [restore,hx]
    · have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
      simp [restore,hx,hz]
  rw [heq]
  apply contMDiff_of_tsupport
  intro x hx
  have hxχ : x ∈ tsupport χ := tsupport_smul_subset_left χ (fun y => h (chart p y)) hx
  have hxs := hs hxχ
  have hlocal : ContMDiffOn planeModel 𝓘(ℝ,V) 1
      (fun x => χ x • h (chart p x)) (chart p).source :=
    (hχ.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contMDiffOn.smul
      (hh.contMDiff.comp_contMDiffOn ((chart_smooth p).of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)))
  exact (hlocal x hxs).contMDiffAt ((chart p).open_source.mem_nhds hxs)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma smooth_C1_input {s : ℝ} (hs : 0 < s) {f : M → V}
    (hf : ContMDiff planeModel 𝓘(ℝ, V) 1 f) :
    ContMDiff planeModel 𝓘(ℝ, V) ∞ (A.smooth 1 s f) := by
  have heq : A.smooth 1 s f = fun x => ∑ i : A.centers,
      restore (i : M) (A.outer i) (finiteSmooth 1 s (localize (i : M) (A.weight i) f)) x := by
    funext x
    simp only [smooth,Finset.sum_apply]
  rw [heq]
  apply ContMDiff.sum
  intro i _
  apply restore_smooth (i : M) (A.outer_smooth i) (A.outer_support i)
  have hi := localize_C1 (i : M) (A.weight_smooth i) (A.weight_support i) hf
  simpa only [finiteSmooth,Finset.sum_range_one,residual] using
    (FiniteOrderSmoothing.smooth_smooth 0 hs hi.continuous.locallyIntegrable)
public def C1Bound (C : ℝ) (f : M → V) : Prop :=
  ∀ i : A.centers, ∀ x : Base,
    ‖localize (i : M) (A.weight i) f x‖ ≤ C ∧
    ‖fderiv ℝ (localize (i : M) (A.weight i) f) x‖ ≤ C
theorem restoration_C1_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ (h : A.centers → Base → V) (C : ℝ), 0 ≤ C →
      (∀ i, ContDiff ℝ 1 (h i)) →
      (∀ i x, ‖h i x‖ ≤ C ∧ ‖fderiv ℝ (h i) x‖ ≤ C) →
      A.C1Bound (D*C) (∑ i : A.centers, restore (i : M) (A.outer i) (h i)) := by
  classical
  choose D hD hb using fun i j : A.centers => compact_localized_C1_bound (V := V)
    (transition (i : M) (j : M)).open_source (A.pairSupport_compact i j)
    (A.pairSupport_transition i j) (A.pairWeight_smooth i j) (A.pairWeight_support i j)
    (transition_smooth (i : M) (j : M))
  let S := ∑ i : A.centers, ∑ j : A.centers, D i j
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hD i j))
  refine ⟨1+S,by linarith,?_⟩
  intro h C hC hh hnorm i x
  let H : A.centers → Base → V := fun j =>
    localize (i : M) (A.weight i) (restore (j : M) (A.outer j) (h j))
  have hH (j : A.centers) : ContDiff ℝ 1 (H j) := by
    dsimp [H]
    rw [A.localize_restore]
    exact localizedComposition_C1 (transition (i : M) (j : M)).open_source
      (A.pairWeight_smooth i j) ((A.pairWeight_support i j).trans (A.pairSupport_transition i j))
      (transition_smooth (i : M) (j : M)) (hh j)
  have hHb (j : A.centers) : ‖H j x‖ ≤ D i j*C ∧ ‖fderiv ℝ (H j) x‖ ≤ D i j*C := by
    dsimp [H]
    rw [A.localize_restore]
    exact hb i j (h j) C hC (hh j) (hnorm j) x
  have hsum : (∑ j : A.centers, D i j)*C ≤ (1+S)*C := by
    apply mul_le_mul_of_nonneg_right _ hC
    have ht : (∑ j : A.centers, D i j) ≤ S :=
      Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun j _ => hD k j)) (Finset.mem_univ i)
    linarith
  change ‖localize (i : M) (A.weight i) (∑ j : A.centers, restore (j : M) (A.outer j) (h j)) x‖ ≤ _ ∧ _
  rw [localize_sum]
  constructor
  · exact ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => (hHb j).1))).trans
      (by simpa only [Finset.sum_mul] using hsum)
  · rw [fderiv_fun_sum (fun j _ => (hH j).differentiable one_ne_zero x)]
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => (hHb j).2))).trans
      (by simpa only [Finset.sum_mul] using hsum)
variable [CompleteSpace V]
theorem smooth_C1_approximation {f : M → V}
    (hf : ContMDiff planeModel 𝓘(ℝ,V) 1 f) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ, 0 < s → s < η →
      ContMDiff planeModel 𝓘(ℝ,V) ∞ (A.smooth 1 s f) ∧
      A.C1Bound ε (A.smooth 1 s f-f) := by
  classical
  obtain ⟨D,hD,hrestore⟩ := A.restoration_C1_bound (V := V)
  let l : A.centers → Base → V := fun i => localize (i : M) (A.weight i) f
  have hl (i : A.centers) : ContDiff ℝ 1 (l i) :=
    localize_C1 (i : M) (A.weight_smooth i) (A.weight_support i) hf
  have hlc (i : A.centers) : HasCompactSupport (l i) :=
    localize_compact (i : M) (A.weight_support i) f
  choose η hη hb using fun i : A.centers =>
    FiniteOrderSmoothing.smooth_C1_approximation 0 (hl i) (hlc i) (div_pos hε hD)
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i : A.centers, s < η i :=
    Filter.eventually_all.mpr (fun i => gt_mem_nhds (hη i))
  obtain ⟨r,hr,hrb⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨r,hr,?_⟩
  intro s hs hsr
  have hsi (i : A.centers) : s < η i :=
    hrb (by simpa only [Real.dist_eq,sub_zero,abs_of_pos hs] using hsr) i
  let e : A.centers → Base → V := fun i => FiniteOrderSmoothing.smooth 0 s (l i)-l i
  have he (i : A.centers) : ContDiff ℝ 1 (e i) :=
    ((hb i s hs (hsi i)).1.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).sub (hl i)
  have heb (i : A.centers) (x : Base) :
      ‖e i x‖ ≤ ε/D ∧ ‖fderiv ℝ (e i) x‖ ≤ ε/D := by
    have hh := (hb i s hs (hsi i)).2 x
    refine ⟨hh.1,?_⟩
    change ‖fderiv ℝ (FiniteOrderSmoothing.smooth 0 s (l i)-l i) x‖ ≤ _
    rw [fderiv_sub ((hb i s hs (hsi i)).1.differentiable (by simp) x)
      ((hl i).differentiable one_ne_zero x)]
    exact hh.2
  have hsum := hrestore e (ε/D) (div_nonneg hε.le hD.le) he heb
  have heq : (∑ i : A.centers, restore (i : M) (A.outer i) (e i)) = A.smooth 1 s f-f := by
    simp only [e,restore_sub,Finset.sum_sub_distrib]
    change (∑ i : A.centers, restore (i : M) (A.outer i)
      (FiniteOrderSmoothing.smooth 0 s (l i))) -
      (∑ i : A.centers, restore (i : M) (A.outer i)
        (localize (i : M) (A.weight i) f)) = _
    rw [A.sum_restore_localize]
    congr 1
    simp only [l,smooth,finiteSmooth,Finset.sum_range_one,residual]
  refine ⟨A.smooth_C1_input hs hf,?_⟩
  rw [heq] at hsum
  simpa only [mul_div_cancel₀ _ hD.ne'] using hsum
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
public def weightedJet (w : Base → ℝ) (l : Base → V) (x : Base) : Base →L[ℝ] V :=
  w x • fderiv ℝ l x - (fderiv ℝ w x).smulRight (l x)
lemma continuous_weightedJet {w : Base → ℝ} {l : Base → V}
    (hw : ContDiff ℝ 1 w) (hl : ContDiff ℝ 1 l) : Continuous (weightedJet w l) := by
  exact (hw.continuous.smul (hl.continuous_fderiv one_ne_zero)).sub
    ((ContinuousLinearMap.smulRightL ℝ Base V).continuous₂.comp
      ((hw.continuous_fderiv one_ne_zero).prodMk hl.continuous))
lemma weightedJet_eq_smul {w : Base → ℝ} {l h : Base → V} {x : Base}
    (hw : DifferentiableAt ℝ w x) (hh : DifferentiableAt ℝ h x)
    (he : l =ᶠ[𝓝 x] fun y => w y • h y) :
    weightedJet w l x = (w x)^2 • fderiv ℝ h x := by
  unfold weightedJet
  rw [he.fderiv_eq, fderiv_fun_smul hw hh, he.self_of_nhds]
  ext v
  simp only [sub_apply,smul_apply,add_apply,ContinuousLinearMap.smulRight_apply]
  simp only [smul_add,smul_smul,pow_two,mul_comm (w x) ((fderiv ℝ w x) v)]
  abel
lemma weightedJet_sub {w : Base → ℝ} {f g : Base → V} {x : Base}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    weightedJet w (g-f) x = weightedJet w g x-weightedJet w f x := by
  unfold weightedJet
  rw [fderiv_sub hg hf]
  ext v
  simp only [sub_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,Pi.sub_apply,smul_sub]
  abel
lemma norm_weightedJet_le {w : Base → ℝ} {l : Base → V} {x : Base} {C : ℝ}
    (hl : ‖l x‖ ≤ C) (hd : ‖fderiv ℝ l x‖ ≤ C) :
    ‖weightedJet w l x‖ ≤ (‖w x‖+‖fderiv ℝ w x‖)*C := by
  calc
    _ ≤ ‖w x • fderiv ℝ l x‖+‖(fderiv ℝ w x).smulRight (l x)‖ := norm_sub_le _ _
    _ = ‖w x‖*‖fderiv ℝ l x‖+‖fderiv ℝ w x‖*‖l x‖ := by
      rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply]
    _ ≤ ‖w x‖*C+‖fderiv ℝ w x‖*C := by gcongr
    _ = _ := by ring
theorem compact_injective_stability {K : Set (Base →L[ℝ] V)}
    (hK : IsCompact K) (hI : ∀ L ∈ K, Function.Injective L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L ∈ K, ∀ H : Base →L[ℝ] V,
      ‖H-L‖ < ε → Function.Injective H := by
  obtain ⟨ε,hε,he⟩ := hK.exists_thickening_subset_open
    ContinuousLinearMap.isOpen_injective hI
  exact ⟨ε,hε,fun L hL H hH => he
    (Metric.mem_thickening_iff.mpr ⟨L,hL,by simpa only [dist_eq_norm] using hH⟩)⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
public def localizedWeight (p : M) (ψ : M → ℝ) : Base → ℝ := localize p ψ (fun _ => 1)
lemma localizedWeight_smooth (p : M) {ψ : M → ℝ}
    (hψ : ContMDiff planeModel 𝓘(ℝ) ∞ ψ) (hs : tsupport ψ ⊆ (chart p).source) :
    ContDiff ℝ ∞ (localizedWeight p ψ) := localize_smooth p hψ hs contMDiff_const
omit [CompactSpace M] in
lemma chart_mdifferentiable (p : M) : (chart p).MDifferentiable planeModel 𝓘(ℝ,Base) :=
  ⟨(chart_smooth p).mdifferentiableOn (by simp),
    (chart_symm_smooth p).mdifferentiableOn (by simp)⟩
omit [CompactSpace M] in
lemma fderiv_comp_chart_symm {f : M → V}
    (hf : ContMDiff planeModel 𝓘(ℝ,V) 1 f) (p : M) {x : Base}
    (hx : x ∈ (chart p).target) :
    fderiv ℝ (f ∘ (chart p).symm) x =
      (mfderiv planeModel 𝓘(ℝ,V) f ((chart p).symm x)).comp
        (mfderiv 𝓘(ℝ,Base) planeModel (chart p).symm x) := by
  rw [← mfderiv_eq_fderiv]
  exact mfderiv_comp x (hf.mdifferentiable one_ne_zero).mdifferentiableAt
    ((chart_mdifferentiable p).mdifferentiableAt_symm hx)
lemma localized_weightedJet {f : M → V}
    (hf : ContMDiff planeModel 𝓘(ℝ,V) 1 f) (p : M) {ψ : M → ℝ}
    (hψ : ContMDiff planeModel 𝓘(ℝ) ∞ ψ) (hs : tsupport ψ ⊆ (chart p).source)
    {x : Base} (hx : x ∈ (chart p).target) :
    weightedJet (localizedWeight p ψ) (localize p ψ f) x =
      (ψ ((chart p).symm x))^4 •
        ((mfderiv planeModel 𝓘(ℝ,V) f ((chart p).symm x)).comp
          (mfderiv 𝓘(ℝ,Base) planeModel (chart p).symm x)) := by
  have hh : DifferentiableAt ℝ (f ∘ (chart p).symm) x :=
    ((hf.mdifferentiable one_ne_zero).mdifferentiableAt.comp x
      ((chart_mdifferentiable p).mdifferentiableAt_symm hx)).differentiableAt
  have he : localize p ψ f =ᶠ[𝓝 x]
      fun y => localizedWeight p ψ y • (f ∘ (chart p).symm) y := by
    filter_upwards [(chart p).open_target.mem_nhds hx] with y hy
    simp only [localizedWeight,localize,indicator_of_mem hy,smul_eq_mul,mul_one,
      Function.comp_apply]
  rw [weightedJet_eq_smul ((localizedWeight_smooth p hψ hs).differentiable (by simp) x) hh he,
    fderiv_comp_chart_symm hf p hx]
  have hw : localizedWeight p ψ x = (ψ ((chart p).symm x))^2 := by
    simp only [localizedWeight,localize,indicator_of_mem hx,smul_eq_mul,mul_one]
  rw [hw,← pow_mul]
  norm_num
  rfl
lemma localized_weightedJet_injective_iff {f : M → V}
    (hf : ContMDiff planeModel 𝓘(ℝ,V) 1 f) (p : M) {ψ : M → ℝ}
    (hψ : ContMDiff planeModel 𝓘(ℝ) ∞ ψ) (hs : tsupport ψ ⊆ (chart p).source)
    {x : Base} (hx : x ∈ (chart p).target) (hw : ψ ((chart p).symm x) ≠ 0) :
    Function.Injective (weightedJet (localizedWeight p ψ) (localize p ψ f) x) ↔
      Function.Injective (mfderiv planeModel 𝓘(ℝ,V) f ((chart p).symm x)) := by
  rw [localized_weightedJet hf p hψ hs hx]
  constructor
  · intro hi
    have hcomp : Function.Injective
        ((mfderiv planeModel 𝓘(ℝ,V) f ((chart p).symm x)).comp
          (mfderiv 𝓘(ℝ,Base) planeModel (chart p).symm x)) := by
      intro v u h
      apply hi
      change (ψ ((chart p).symm x))^4 •
          ((mfderiv planeModel 𝓘(ℝ,V) f ((chart p).symm x)).comp
            (mfderiv 𝓘(ℝ,Base) planeModel (chart p).symm x)) v = _
      exact congrArg ((ψ ((chart p).symm x))^4 • ·) h
    change Function.Injective
      ((mfderiv planeModel 𝓘(ℝ,V) f ((chart p).symm x)) ∘
        (mfderiv 𝓘(ℝ,Base) planeModel (chart p).symm x)) at hcomp
    exact hcomp.of_comp_right ((chart_mdifferentiable p).symm.mfderiv_surjective hx)
  · intro hi
    exact (smul_right_injective V (pow_ne_zero 4 hw)).comp
      (hi.comp ((chart_mdifferentiable p).symm.mfderiv_injective hx))
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology Matrix
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
lemma coordinateMap_injective_of_immersion {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (hI : ∀ p, Function.Injective (mfderiv planeModel spaceModel F p))
    (q : M) {x : SmallModes.Base} (hx : x ∈ coordinateDomain q) :
    Function.Injective (fderiv ℝ (coordinateMap F q) x) := by
  have hi := ((coordinateInverse_smoothOn q) x hx).contMDiffAt
    ((coordinateDomain_open q).mem_nhds hx)
  have hm := (hF (coordinateInverse q x)).mdifferentiableAt (by simp)
  have hic := hi.mdifferentiableAt (by simp)
  have hd := mfderiv_comp x hm hic
  rw [mfderiv_eq_fderiv] at hd
  have hs : DifferentiableAt ℝ (F ∘ coordinateInverse q) x :=
    (hm.comp x hic).differentiableAt
  change Function.Injective (fderiv ℝ (spaceCoordinates ∘ (F ∘ coordinateInverse q)) x)
  rw [fderiv_comp x spaceCoordinates.differentiableAt hs,spaceCoordinates.fderiv,hd]
  exact spaceCoordinates.injective.comp ((hI _).comp (coordinateInverse_mfderiv_injective q hx))
lemma nonzero_secondForm_of_chart_good {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (q p : M)
    (hp : p ∈ (coordinateChart q).source)
    (hI : Function.Injective (fderiv ℝ (coordinateMap F q) (coordinateChart q p)))
    {ξ : SmallModes.Base}
    (hg : Good (realSecondTensor (coordinateMap F q) (coordinateChart q p)) ξ) :
    ∃ v w : SmallModes.Base,
      realSecondForm (coordinateMap F p) v w (coordinateCenter p) ≠ 0 := by
  let B := realSecondTensor (coordinateMap F q) (coordinateChart q p)
  have hB : B ≠ 0 := by
    intro h
    exact hg.2 (by simp only [B,h,secondQuadratic,Pi.zero_apply,smul_zero,add_zero])
  have hbn : 0 < ‖B‖ := norm_pos_iff.mpr hB
  have hqn : 0 < ‖secondQuadratic B (-ξ.2,ξ.1)‖ := norm_pos_iff.mpr hg.2
  let ε := ‖secondQuadratic B (-ξ.2,ξ.1)‖/‖B‖
  have hε : 0 < ε := div_pos hqn hbn
  have hm : ε*‖B‖ ≤ ‖secondQuadratic B (-ξ.2,ξ.1)‖ :=
    le_of_eq (div_mul_cancel₀ _ hbn.ne')
  have hpp : p ∈ (coordinateChart p).source := by
    rw [coordinateChart_source]
    exact mem_chart_source Plane p
  have hx : coordinateCenter p ∈ (coordinateTransition q p).source := by
    have hh := coordinateTransition_mem_chart q p hpp hp
    simpa only [coordinateChart_apply,chartCoordinates_center] using hh
  obtain ⟨d,C,hd,hC,hbound⟩ := coordinateTransition_compact_bounds q p
    (isCompact_singleton (x := coordinateCenter p)) (singleton_subset_iff.mpr hx)
  have hb := hbound (coordinateCenter p) (mem_singleton _)
  have he : coordinateTransition q p (coordinateCenter p) = coordinateChart q p := by
    have hh := coordinateTransition_apply_chart q p hpp
    simpa only [coordinateChart_apply,chartCoordinates_center] using hh
  have hD := gramDet_ne_zero_of_injective (fderiv ℝ (coordinateMap F q) (coordinateChart q p)) hI
  have ht := actual_chart_phase_margin hF q p hx ξ hd hC hε
    (by simpa only [he,coordDeriv] using hD) hb.1 hb.2
    (by simpa only [he] using hB) (by simpa only [he] using hm)
  have hn : realSecondTensor (coordinateMap F p) (coordinateCenter p) ≠ 0 := ht.2.2.2
  by_contra! hzero
  apply hn
  funext i
  fin_cases i
  · exact hzero dx dx
  · exact hzero dx dy
  · exact hzero dy dy
namespace FiniteOrderSmoothing.SmoothingAtlas
open JetPolynomial
variable [CompactSpace M] (A : SmoothingAtlas M)
lemma immersion_of_planeRead_injective (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) {p : M}
    (hp : p ∈ tsupport (A.weight i))
    (hI : Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F)
      (planeCoordinateIsometry (chart (i : M) p)))) :
    Function.Injective (mfderiv planeModel spaceModel F p) := by
  have hread : Function.Injective (fderiv ℝ (A.vectorPlaneRead i F)
      (planeCoordinateIsometry (chart (i : M) p))) := by
    have he := (spaceCoordinates.hasFDerivAt.comp (planeCoordinateIsometry (chart (i : M) p))
      ((A.vectorPlaneRead_smooth i hF).differentiable (by simp)
        (planeCoordinateIsometry (chart (i : M) p))).hasFDerivAt).fderiv
    rw [he] at hI
    intro v w hv
    apply hI
    exact congrArg spaceCoordinates hv
  change Function.Injective (surfaceDifferential F p)
  rw [A.vectorPlaneRead_differential i hF hp]
  exact hread.comp (planeCoordinateIsometry.injective.comp
    ((chart_mdifferentiable (i : M)).mfderiv_injective (A.weight_support i hp)))
theorem geometry_of_chartwise_good {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (houter : ∀ i x, x ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 x] (fun _ => 1))
    (hgeom : ∀ p : M, ∃ i : A.centers, p ∈ tsupport (A.weight i) ∧
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F)
        (planeCoordinateIsometry (chart (i : M) p))) ∧
      ∃ ξ : SmallModes.Base,
        Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F)
          (planeCoordinateIsometry (chart (i : M) p))) ξ) :
    (∀ p, Function.Injective (mfderiv planeModel spaceModel F p)) ∧
    (∀ p, ∃ v w : SmallModes.Base,
      realSecondForm (coordinateMap F p) v w (coordinateCenter p) ≠ 0) := by
  constructor
  · intro p
    obtain ⟨i,hp,hi,_⟩ := hgeom p
    exact A.immersion_of_planeRead_injective i hF hp hi
  · intro p
    obtain ⟨i,hp,hi,ξ,hg⟩ := hgeom p
    have he := A.vectorPlaneRead_eventually_coordinateMap F i (houter i) hp
    have hpoint : coordinateChart (i : M) p = planeCoordinateIsometry (chart (i : M) p) := by
      rw [planeCoordinateIsometry_chart]
      rfl
    have hI : Function.Injective (fderiv ℝ (coordinateMap F (i : M))
        (coordinateChart (i : M) p)) := by
      rw [hpoint,← he.fderiv_eq]
      exact hi
    have hgood : Good (realSecondTensor (coordinateMap F (i : M))
        (coordinateChart (i : M) p)) ξ := by
      rw [hpoint,← (realSecondTensor_eventuallyEq he).eq_of_nhds]
      exact hg
    exact nonzero_secondForm_of_chart_good hF (i : M) p
      (by simpa [coordinateChart_source,chart] using A.weight_support i hp) hI hgood
end FiniteOrderSmoothing.SmoothingAtlas
end ClosedSurfaceR4
end
end

section
noncomputable section
open Manifold Filter
open scoped Topology
open scoped ContDiff
namespace ClosedSurfaceR4
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public structure PreferredNormal (F : M → Space) where
  vector : M → Space
  smooth : ContMDiff planeModel spaceModel ∞ vector
  unit : ∀ p, ‖vector p‖ = 1
  normal : ∀ p (v : TangentSpace planeModel p),
    inner ℝ (show Space from mfderiv planeModel spaceModel F p v) (vector p) = 0
lemma spherical_inward_normal {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hunit : ∀ p, ‖F p‖ = 1)
    (p : M) (v : TangentSpace planeModel p) :
    inner ℝ (show Space from mfderiv planeModel spaceModel F p v) (-F p) = 0 := by
  let q : Space → ℝ := fun y => inner ℝ y y
  have hq : ContDiff ℝ ∞ q := contDiff_id.inner ℝ contDiff_id
  have he : q ∘ F = fun _ => (1 : ℝ) := by
    funext x
    change inner ℝ (F x) (F x) = 1
    rw [real_inner_self_eq_norm_sq,hunit]
    norm_num
  have heq : q ∘ F =ᶠ[𝓝 p] (fun _ => (1 : ℝ)) := Filter.Eventually.of_forall (congrFun he)
  have hd := heq.mfderiv_eq (I := planeModel) (I' := 𝓘(ℝ))
  rw [mfderiv_comp p (hq.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (hF.mdifferentiable (by simp)).mdifferentiableAt,mfderiv_eq_fderiv] at hd
  have hv := congrArg (fun L : TangentSpace planeModel p →L[ℝ] ℝ => L v) hd
  let w : Space := mfderiv planeModel spaceModel F p v
  simp only [mfderiv_const] at hv
  change fderiv ℝ q (F p) w = 0 at hv
  have hderiv : fderiv ℝ q (F p) w = 2 * inner ℝ w (F p) := by
    change fderiv ℝ (fun y : Space => inner ℝ y y) (F p) w = _
    rw [fderiv_inner_apply ℝ (f := fun y : Space => y) (g := fun y : Space => y)
      differentiableAt_id differentiableAt_id]
    simp only [fderiv_fun_id,ContinuousLinearMap.id_apply]
    change inner ℝ (F p) w + inner ℝ w (F p) = _
    rw [real_inner_comm (F p) w]
    ring
  change inner ℝ w (-F p) = 0
  rw [inner_neg_right]
  linarith
public def sphericalPreferredNormal {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hunit : ∀ p, ‖F p‖ = 1) :
    PreferredNormal F where
  vector p := -F p
  smooth := hF.neg
  unit p := by simpa only [norm_neg] using hunit p
  normal := spherical_inward_normal hF hunit
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial RealModes SmallModes NormalFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def localizedNormalField (i : A.centers) (n : M → Space) : RField 4 :=
  spaceCoordinates ∘ localize (i : M) (A.weight i) n ∘ planeCoordinateIsometry.symm
public def localProjectedNormal (i : A.centers) (F n : M → Space) : RField 4 := fun x =>
  realNormalPart
    (coordDeriv dx (spaceCoordinates ∘ A.vectorPlaneRead i F) x)
    (coordDeriv dy (spaceCoordinates ∘ A.vectorPlaneRead i F) x)
    (A.localizedNormalField i n x)
lemma localizedNormalField_smooth (i : A.centers) {n : M → Space}
    (hn : ContMDiff planeModel spaceModel ∞ n) :
    ContDiff ℝ ∞ (A.localizedNormalField i n) :=
  spaceCoordinates.contDiff.comp
    ((localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hn).comp
      planeCoordinateIsometry.symm.contDiff)
omit [CompactSpace M] in
lemma localizedNormalField_support (i : A.centers) (n : M → Space) :
    tsupport (A.localizedNormalField i n) ⊆ tsupport (A.planeWeight i) := by
  apply closure_mono
  intro x hx
  contrapose! hx
  apply not_not.mpr
  have hw : A.planeWeight i x = 0 := by
    simpa only [Function.mem_support,not_not] using hx
  clear hx
  have hx := hw
  dsimp [localizedNormalField]
  by_cases hxt : planeCoordinateIsometry.symm x ∈ (chart (i : M)).target
  · simp only [planeWeight,chartWeight,Function.comp_apply,indicator_of_mem hxt] at hx
    simp [localize,hxt,hx]
  · simp [localize,hxt]
lemma localProjectedNormal_smooth (i : A.centers) {F n : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hn : ContMDiff planeModel spaceModel ∞ n)
    (hD : ∀ x ∈ tsupport (A.planeWeight i),
      gramDet (coordDeriv dx (spaceCoordinates ∘ A.vectorPlaneRead i F) x)
        (coordDeriv dy (spaceCoordinates ∘ A.vectorPlaneRead i F) x) ≠ 0) :
    ContDiff ℝ ∞ (A.localProjectedNormal i F n) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport (A.planeWeight i)
  · exact contDiffAt_realNormalPart
      (contDiff_real_coordDeriv (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hF)) dx).contDiffAt
      (contDiff_real_coordDeriv (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hF)) dy).contDiffAt
      (A.localizedNormalField_smooth i hn).contDiffAt (hD x hx)
  · have hz : A.localizedNormalField i n =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun hs => hx (A.localizedNormalField_support i n hs))
    apply (contDiffAt_const (c := (0 : RVec 4))).congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    simp [localProjectedNormal,hy,realNormalPart]
public def projectedNormalField (F n : M → Space) : M → Space :=
  A.vectorPlaneRestore (fun i => spaceCoordinates.symm ∘ A.localProjectedNormal i F n)
lemma projectedNormalField_smooth {F n : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hn : ContMDiff planeModel spaceModel ∞ n)
    (hD : ∀ i x, x ∈ tsupport (A.planeWeight i) →
      gramDet (coordDeriv dx (spaceCoordinates ∘ A.vectorPlaneRead i F) x)
        (coordDeriv dy (spaceCoordinates ∘ A.vectorPlaneRead i F) x) ≠ 0) :
    ContMDiff planeModel spaceModel ∞ (A.projectedNormalField F n) :=
  A.vectorPlaneRestore_smooth _ (fun i => spaceCoordinates.symm.contDiff.comp
    (A.localProjectedNormal_smooth i hF hn (hD i)))
omit [CompactSpace M] in
lemma localProjectedNormal_zero (i : A.centers) (F n : M → Space) {x : SmallModes.Base}
    (hx : A.planeWeight i x = 0) : A.localProjectedNormal i F n x = 0 := by
  have hz : A.localizedNormalField i n x = 0 := by
    dsimp [localizedNormalField]
    by_cases hxt : planeCoordinateIsometry.symm x ∈ (chart (i : M)).target
    · simp only [planeWeight,chartWeight,Function.comp_apply,indicator_of_mem hxt] at hx
      simp [localize,hxt,hx]
    · simp [localize,hxt]
  simp [localProjectedNormal,hz,realNormalPart]
lemma vectorPlaneRead_fderiv_at_weight (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) {p : M} (hp : p ∈ tsupport (A.weight i)) :
    fderiv ℝ (A.vectorPlaneRead i F) (planeCoordinateIsometry (chart (i : M) p)) =
      (mfderiv planeModel spaceModel F p).comp
        ((mfderiv 𝓘(ℝ,JetPolynomial.Base) planeModel (chart (i : M)).symm
          (chart (i : M) p)).comp planeCoordinateIsometry.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  have hs := A.weight_support i hp
  unfold vectorPlaneRead
  rw [fderiv_comp _ ((A.vectorChartRead_smooth i hF).differentiable (by simp) _)
    planeCoordinateIsometry.symm.differentiableAt]
  simp only [LinearIsometryEquiv.symm_apply_apply,planeCoordinateIsometry.symm.fderiv]
  rw [A.vectorChartRead_fderiv i hF ⟨p,hp,rfl⟩,
    fderiv_comp_chart_symm (hF.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) (i : M) ((chart (i : M)).map_source hs),
    (chart (i : M)).left_inv hs]
  rfl
lemma vectorPlaneRead_normal (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (n : M → Space)
    (hn : ∀ p v, inner ℝ (show Space from mfderiv planeModel spaceModel F p v) (n p) = 0)
    {p : M} (hp : p ∈ tsupport (A.weight i)) (u : SmallModes.Base) :
    coordDeriv u (spaceCoordinates ∘ A.vectorPlaneRead i F)
      (planeCoordinateIsometry (chart (i : M) p)) ⬝ᵥ spaceCoordinates (n p) = 0 := by
  rw [coordDeriv,fderiv_comp _ spaceCoordinates.differentiableAt
    ((A.vectorPlaneRead_smooth i hF).differentiable (by simp) _),spaceCoordinates.fderiv,
    ContinuousLinearMap.comp_apply,A.vectorPlaneRead_fderiv_at_weight i hF hp]
  change spaceCoordinates (surfaceDifferential F p _) ⬝ᵥ spaceCoordinates (n p) = 0
  rw [spaceCoordinates_dot]
  exact hn p _
lemma localProjectedNormal_normal (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (n : M → Space)
    (p : M) (hp : p ∈ tsupport (A.weight i))
    (hD : gramDet
      (coordDeriv dx (spaceCoordinates ∘ A.vectorPlaneRead i F)
        (planeCoordinateIsometry (chart (i : M) p)))
      (coordDeriv dy (spaceCoordinates ∘ A.vectorPlaneRead i F)
        (planeCoordinateIsometry (chart (i : M) p))) ≠ 0)
    (v : TangentSpace planeModel p) :
    inner ℝ (show Space from mfderiv planeModel spaceModel F p v)
      (spaceCoordinates.symm (A.localProjectedNormal i F n
        (planeCoordinateIsometry (chart (i : M) p)))) = 0 := by
  let x := planeCoordinateIsometry (chart (i : M) p)
  let u := planeCoordinateIsometry (surfaceDifferential (chart (i : M)) p v)
  have hd := congrArg (fun L : TangentSpace planeModel p →L[ℝ] Space => L v)
    (A.vectorPlaneRead_differential i hF hp)
  simp only [ContinuousLinearMap.comp_apply] at hd
  have hc := fderiv_comp x spaceCoordinates.differentiableAt
    ((A.vectorPlaneRead_smooth i hF).differentiable (by simp) x)
  have hpj := realNormalPart_perp
    (coordDeriv dx (spaceCoordinates ∘ A.vectorPlaneRead i F) x)
    (coordDeriv dy (spaceCoordinates ∘ A.vectorPlaneRead i F) x)
    (A.localizedNormalField i n x) hD
  rw [← spaceCoordinates_dot,ContinuousLinearEquiv.apply_symm_apply]
  change spaceCoordinates (surfaceDifferential F p v) ⬝ᵥ _ = 0
  rw [hd]
  change spaceCoordinates (fderiv ℝ (A.vectorPlaneRead i F) x u) ⬝ᵥ
    A.localProjectedNormal i F n x = 0
  have heval : coordDeriv u (spaceCoordinates ∘ A.vectorPlaneRead i F) x =
      spaceCoordinates (fderiv ℝ (A.vectorPlaneRead i F) x u) := by
    rw [coordDeriv,hc,spaceCoordinates.fderiv]
    rfl
  rw [← heval,coordDeriv_eq_basis]
  simp only [add_dotProduct,smul_dotProduct,localProjectedNormal,hpj.1,hpj.2,
    smul_eq_mul,mul_zero,add_zero]
lemma projectedNormalField_normal {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (n : M → Space)
    (hD : ∀ i x, x ∈ tsupport (A.planeWeight i) →
      gramDet (coordDeriv dx (spaceCoordinates ∘ A.vectorPlaneRead i F) x)
        (coordDeriv dy (spaceCoordinates ∘ A.vectorPlaneRead i F) x) ≠ 0)
    (p : M) (v : TangentSpace planeModel p) :
    inner ℝ (show Space from mfderiv planeModel spaceModel F p v) (A.projectedNormalField F n p) = 0 := by
  classical
  change inner ℝ (surfaceDifferential F p v) (A.projectedNormalField F n p) = 0
  unfold projectedNormalField vectorPlaneRestore
  rw [Finset.sum_apply,inner_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hz : A.weight i p = 0
  · by_cases hs : p ∈ (chart (i : M)).source
    · have hx : A.planeWeight i (planeCoordinateIsometry (chart (i : M) p)) = 0 := by
        simp [planeWeight,chartWeight,(chart (i : M)).map_source hs,
          (chart (i : M)).left_inv hs,hz]
      simp [restore,hs,A.localProjectedNormal_zero i F n hx]
    · simp [restore,hs]
  · have hp := subset_tsupport (A.weight i) hz
    have hs := A.weight_support i hp
    have hx : planeCoordinateIsometry (chart (i : M) p) ∈ tsupport (A.planeWeight i) := by
      apply subset_tsupport
      simpa [planeWeight,chartWeight,(chart (i : M)).map_source hs,
        (chart (i : M)).left_inv hs] using hz
    simp only [restore,indicator_of_mem hs,Function.comp_apply,real_inner_smul_right]
    have hn := A.localProjectedNormal_normal i hF n p hp (hD i _ hx) v
    change inner ℝ (surfaceDifferential F p v)
      (spaceCoordinates.symm (A.localProjectedNormal i F n
        (planeCoordinateIsometry (chart (i : M) p)))) = 0 at hn
    rw [hn,mul_zero]
lemma projectedNormalField_fixed {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (n : M → Space)
    (hn : ∀ p v, inner ℝ (show Space from mfderiv planeModel spaceModel F p v) (n p) = 0) :
    A.projectedNormalField F n = n := by
  funext p
  have he (i : A.centers) :
      restore (i : M) (A.outer i)
        ((spaceCoordinates.symm ∘ A.localProjectedNormal i F n) ∘ planeCoordinateIsometry) p =
        (A.weight i p)^2 • n p := by
    by_cases hs : p ∈ (chart (i : M)).source
    · simp only [restore,indicator_of_mem hs,Function.comp_apply]
      by_cases hz : A.weight i p = 0
      · have hx : A.planeWeight i (planeCoordinateIsometry (chart (i : M) p)) = 0 := by
          simp [planeWeight,chartWeight,(chart (i : M)).map_source hs,
            (chart (i : M)).left_inv hs,hz]
        simp [A.localProjectedNormal_zero i F n hx,hz]
      · have hp := subset_tsupport (A.weight i) hz
        rw [A.outer_one i p hp,one_smul]
        have hL : A.localizedNormalField i n (planeCoordinateIsometry (chart (i : M) p)) =
            (A.weight i p)^2 • spaceCoordinates (n p) := by
          simp [localizedNormalField,localize,(chart (i : M)).map_source hs,
            (chart (i : M)).left_inv hs]
        rw [localProjectedNormal,hL,(realNormalPart_linear _ _).map_smul,
          realNormalPart_of_perp _ _ _ (A.vectorPlaneRead_normal i hF n hn hp dx)
            (A.vectorPlaneRead_normal i hF n hn hp dy),map_smul,
          ContinuousLinearEquiv.symm_apply_apply]
    · have hz : A.weight i p = 0 := image_eq_zero_of_notMem_tsupport
        (fun hp => hs (A.weight_support i hp))
      simp [restore,hs,hz]
  simp only [projectedNormalField,vectorPlaneRestore,Finset.sum_apply,he,
    ← Finset.sum_smul,A.partition,one_smul]
public def projectedPreferredNormal {F n : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hn : ContMDiff planeModel spaceModel ∞ n)
    (hD : ∀ i x, x ∈ tsupport (A.planeWeight i) →
      gramDet (coordDeriv dx (spaceCoordinates ∘ A.vectorPlaneRead i F) x)
        (coordDeriv dy (spaceCoordinates ∘ A.vectorPlaneRead i F) x) ≠ 0)
    (hne : ∀ p, A.projectedNormalField F n p ≠ 0) : PreferredNormal F where
  vector p := ‖A.projectedNormalField F n p‖⁻¹ • A.projectedNormalField F n p
  smooth := by
    have hP := A.projectedNormalField_smooth hF hn hD
    intro p
    have hi := ((contDiffAt_norm ℝ (n := (∞ : ℕ∞ω)) (hne p)).inv
      (norm_ne_zero_iff.mpr (hne p))).contMDiffAt.comp p (hP p)
    exact hi.smul (hP p)
  unit p := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne p))]
  normal p v := by
    rw [real_inner_smul_right,A.projectedNormalField_normal hF n hD p v,mul_zero]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open NormalFrame RealModes VelocityFrame
lemma compact_exterior_normal_projection {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {A B n : X → Vec} (hA : Continuous A) (hB : Continuous B) (hn : Continuous n)
    (hD : ∀ x, gramDet (A x) (B x) ≠ 0)
    (hunit : ∀ x, n x ⬝ᵥ n x = 1)
    (hAn : ∀ x, A x ⬝ᵥ n x = 0) (hBn : ∀ x, B x ⬝ᵥ n x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, ∀ A' B' : Vec,
      ‖A'-A x‖ < δ → ‖B'-B x‖ < δ →
      gramDet A' B' ≠ 0 ∧ realNormalPart A' B' (n x) ≠ 0 ∧
      ‖normalize (realNormalPart A' B' (n x))-n x‖ < ε := by
  let J : X → BoundaryProfile := fun x => ![A x,B x,n x,0,0]
  have hJ : Continuous J := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact hA
    · exact hB
    · exact hn
    · exact continuous_const
    · exact continuous_const
  have hnormal (x : X) : profileNormalPart (J x) = n x :=
    realNormalPart_of_perp _ _ _ (hAn x) (hBn x)
  have hreg (x : X) : J x ∈ regularBoundaryProfiles := by
    refine ⟨hD x,?_⟩
    rw [hnormal]
    intro hz
    have hh := hunit x
    norm_num [hz] at hh
  have hpref (x : X) : profilePreferred (J x) = n x := by
    change normalize (profileNormalPart (J x)) = n x
    rw [hnormal,normalize_of_unit (hunit x)]
  obtain ⟨δ,hδ,hclose⟩ := compact_boundary_profile_stability (isCompact_range hJ)
    (by rintro _ ⟨x,rfl⟩; exact hreg x) ε hε
  refine ⟨δ,hδ,?_⟩
  intro x A' B' hA' hB'
  let H : BoundaryProfile := ![A',B',n x,0,0]
  have herr : ‖H-J x‖ < δ := by
    have hbnd : ‖H-J x‖ ≤ max ‖A'-A x‖ ‖B'-B x‖ := by
      apply (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) (le_max_left _ _))).mpr
      intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
      · simp [H,J]
      · simp [H,J]
      · simp [H,J]
    exact hbnd.trans_lt (max_lt hA' hB')
  obtain ⟨hregular,hnear⟩ := hclose (J x) (mem_range_self x) H herr
  have hnnear : ‖profilePreferred H-profilePreferred (J x)‖ < ε := by
    exact ((norm_fst_le (profileGeometry H-profileGeometry (J x)).1).trans
      (norm_fst_le (profileGeometry H-profileGeometry (J x)))).trans_lt hnear
  rw [hpref] at hnnear
  exact ⟨hregular.1,hregular.2,hnnear⟩
lemma normalized_projection_smoothOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {A B n : E → Vec}
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) (hn : ContDiffOn ℝ ∞ n U)
    (hD : ∀ x ∈ U, gramDet (A x) (B x) ≠ 0)
    (hp : ∀ x ∈ U, realNormalPart (A x) (B x) (n x) ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => normalize (realNormalPart (A x) (B x) (n x))) U := by
  intro x hx
  exact (normalize_smoothAt
    (contDiffAt_realNormalPart (hA.contDiffAt (hU.mem_nhds hx))
      (hB.contDiffAt (hU.mem_nhds hx)) (hn.contDiffAt (hU.mem_nhds hx)) (hD x hx))
    (hp x hx)).contDiffWithinAt
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set Manifold Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial RealModes SmallModes NormalFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def chartProjectedNormal (i : A.centers) (F n : M → Space) (p : M) : Space :=
  spaceCoordinates.symm (realNormalPart
    (coordDeriv dx (spaceCoordinates ∘ A.vectorPlaneRead i F)
      (planeCoordinateIsometry (chart (i : M) p)))
    (coordDeriv dy (spaceCoordinates ∘ A.vectorPlaneRead i F)
      (planeCoordinateIsometry (chart (i : M) p))) (spaceCoordinates (n p)))
lemma localizedNormalField_at_source (i : A.centers) (n : M → Space) {p : M}
    (hp : p ∈ (chart (i : M)).source) :
    A.localizedNormalField i n (planeCoordinateIsometry (chart (i : M) p)) =
      (A.weight i p)^2 • spaceCoordinates (n p) := by
  simp [localizedNormalField,localize,(chart (i : M)).map_source hp,
    (chart (i : M)).left_inv hp]
lemma restored_localProjectedNormal (i : A.centers) (F n : M → Space) (p : M) :
    restore (i : M) (A.outer i)
      ((spaceCoordinates.symm ∘ A.localProjectedNormal i F n) ∘ planeCoordinateIsometry) p =
        (A.weight i p)^2 • A.chartProjectedNormal i F n p := by
  by_cases hs : p ∈ (chart (i : M)).source
  · simp only [restore,indicator_of_mem hs,Function.comp_apply]
    by_cases hz : A.weight i p = 0
    · have hx : A.planeWeight i (planeCoordinateIsometry (chart (i : M) p)) = 0 := by
        simp [planeWeight,chartWeight,(chart (i : M)).map_source hs,
          (chart (i : M)).left_inv hs,hz]
      simp [A.localProjectedNormal_zero i F n hx,hz]
    · have hp := subset_tsupport (A.weight i) hz
      rw [A.outer_one i p hp,one_smul,localProjectedNormal,
        A.localizedNormalField_at_source i n hs,(realNormalPart_linear _ _).map_smul,
        map_smul]
      rfl
  · have hz : A.weight i p = 0 := image_eq_zero_of_notMem_tsupport
      (fun hp => hs (A.weight_support i hp))
    simp [restore,hs,hz]
lemma projectedNormalField_eq_sum (F n : M → Space) (p : M) :
    A.projectedNormalField F n p =
      ∑ i : A.centers, (A.weight i p)^2 • A.chartProjectedNormal i F n p := by
  unfold projectedNormalField vectorPlaneRestore
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact A.restored_localProjectedNormal i F n p
lemma projectedNormalField_sub_eq (F n : M → Space) (p : M) :
    A.projectedNormalField F n p - n p =
      ∑ i : A.centers, (A.weight i p)^2 • (A.chartProjectedNormal i F n p - n p) := by
  rw [A.projectedNormalField_eq_sum]
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,A.partition,one_smul]
theorem projectedNormalField_sub_bound (F n : M → Space) (p : M) {ε : ℝ}
    (hlocal : ∀ i : A.centers, A.weight i p ≠ 0 →
      ‖A.chartProjectedNormal i F n p - n p‖ ≤ ε) :
    ‖A.projectedNormalField F n p - n p‖ ≤ ε := by
  rw [A.projectedNormalField_sub_eq]
  calc
    _ ≤ ∑ i : A.centers, ‖(A.weight i p)^2 • (A.chartProjectedNormal i F n p - n p)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : A.centers, (A.weight i p)^2 * ε := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hz : A.weight i p = 0
      · simp [hz]
      · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hlocal i hz) (sq_nonneg _)
    _ = ε := by rw [← Finset.sum_mul,A.partition,one_mul]
lemma projectedNormalField_ne_zero (F n : M → Space) (p : M)
    (hn : ‖n p‖ = 1) (hclose : ‖A.projectedNormalField F n p - n p‖ < 1) :
    A.projectedNormalField F n p ≠ 0 := by
  intro hz
  simp [hz,hn] at hclose
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
namespace ClosedSurfaceR4.GeometryPreservation
open RealModes NormalFrame VelocityFrame
theorem compact_raw_normal_projection {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {A B n : X → Vec} (hA : Continuous A) (hB : Continuous B) (hn : Continuous n)
    (hD : ∀ x, gramDet (A x) (B x) ≠ 0)
    (hunit : ∀ x, n x ⬝ᵥ n x = 1)
    (hAn : ∀ x, A x ⬝ᵥ n x = 0) (hBn : ∀ x, B x ⬝ᵥ n x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, ∀ A' B' : Vec,
      ‖A'-A x‖ < δ → ‖B'-B x‖ < δ →
      gramDet A' B' ≠ 0 ∧ ‖realNormalPart A' B' (n x)-n x‖ < ε := by
  let J : X → BoundaryProfile := fun x => ![A x,B x,n x,0,0]
  have hJ : Continuous J := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact hA
    · exact hB
    · exact hn
    · exact continuous_const
    · exact continuous_const
  have he (x : X) : profileNormalPart (J x) = n x :=
    realNormalPart_of_perp _ _ _ (hAn x) (hBn x)
  have hreg : Set.range J ⊆ regularBoundaryProfiles := by
    rintro _ ⟨x,rfl⟩
    refine ⟨hD x,?_⟩
    rw [he]
    intro hz
    have hh := hunit x
    norm_num [hz] at hh
  have hK := isCompact_range hJ
  obtain ⟨r,hr,hsub⟩ := hK.exists_cthickening_subset_open isOpen_regularBoundaryProfiles hreg
  have hc : ContinuousOn profileNormalPart (Metric.cthickening r (Set.range J)) :=
    fun H hH => (contDiffAt_profileNormalPart (hsub hH).1).continuousAt.continuousWithinAt
  obtain ⟨d,hd,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.cthickening.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨min r d,lt_min hr hd,?_⟩
  intro x A' B' hA' hB'
  let H : BoundaryProfile := ![A',B',n x,0,0]
  have herr : ‖H-J x‖ < min r d := by
    have hbnd : ‖H-J x‖ ≤ max ‖A'-A x‖ ‖B'-B x‖ := by
      apply (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) (le_max_left _ _))).mpr
      intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
      · simp [H,J]
      · simp [H,J]
      · simp [H,J]
    exact hbnd.trans_lt (max_lt hA' hB')
  have hH : H ∈ Metric.cthickening r (Set.range J) :=
    Metric.thickening_subset_cthickening r (Set.range J)
      (Metric.mem_thickening_iff.mpr ⟨J x,mem_range_self x,by
        simpa only [dist_eq_norm] using herr.trans_le (min_le_left r d)⟩)
  have hJ' : J x ∈ Metric.cthickening r (Set.range J) :=
    Metric.self_subset_cthickening (Set.range J) (mem_range_self x)
  have hh := hclose H hH (J x) hJ' (by
    simpa only [dist_eq_norm] using herr.trans_le (min_le_right r d))
  refine ⟨(hsub hH).1,?_⟩
  change ‖profileNormalPart H-n x‖ < ε
  simpa only [dist_eq_norm,he] using hh
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff
namespace ClosedSurfaceR4.SphericalJets
lemma radialNormalize_unit {u : Space} (hu : u ≠ 0) : ‖radialNormalize u‖ = 1 := by
  rw [radialNormalize,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
lemma radialNormalize_sub_unit_bound {u v : Space} (hu : u ≠ 0) (hv : ‖v‖ = 1) :
    ‖radialNormalize u-v‖ ≤ 2*‖u-v‖ := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have he : ‖radialNormalize u-u‖ = |1-‖u‖| := by
    have he : ‖u‖⁻¹ • u-u = (‖u‖⁻¹-1) • u := by rw [sub_smul,one_smul]
    rw [radialNormalize,he,norm_smul,Real.norm_eq_abs]
    calc
      |‖u‖⁻¹-1| *‖u‖ = |(‖u‖⁻¹-1)*‖u‖| := by rw [abs_mul,abs_of_nonneg hn.le]
      _ = |1-‖u‖| := by congr 1; field_simp
  have habs : |1-‖u‖| ≤ ‖u-v‖ := by
    rw [abs_sub_comm,← hv]
    exact abs_norm_sub_norm_le u v
  calc
    ‖radialNormalize u-v‖ ≤ ‖radialNormalize u-u‖+‖u-v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2*‖u-v‖ := by rw [he]; linarith
end ClosedSurfaceR4.SphericalJets
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial RealModes SmallModes NormalFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def unitProjectedNormalField (F n : M → Space) : M → Space :=
  SphericalJets.radialNormalize ∘ A.projectedNormalField F n
theorem unitProjectedNormalField_properties {F n : M → Space} {U : Set M}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hn : ContMDiff planeModel spaceModel ∞ n)
    (hD : ∀ i x, x ∈ tsupport (A.planeWeight i) →
      gramDet (coordDeriv dx (spaceCoordinates ∘ A.vectorPlaneRead i F) x)
        (coordDeriv dy (spaceCoordinates ∘ A.vectorPlaneRead i F) x) ≠ 0)
    (hne : ∀ p ∈ U, A.projectedNormalField F n p ≠ 0) :
    ContMDiffOn planeModel spaceModel ∞ (A.unitProjectedNormalField F n) U ∧
      (∀ p ∈ U, ‖A.unitProjectedNormalField F n p‖ = 1) ∧
      (∀ p ∈ U, ∀ v : TangentSpace planeModel p,
        inner ℝ (surfaceDifferential F p v) (A.unitProjectedNormalField F n p) = 0) := by
  have hP := A.projectedNormalField_smooth hF hn hD
  refine ⟨?_,?_,?_⟩
  · intro p hp
    exact ((SphericalJets.radialNormalize_smoothAt (hne p hp)).contMDiffAt.comp p (hP p)).contMDiffWithinAt
  · intro p hp
    exact SphericalJets.radialNormalize_unit (hne p hp)
  · intro p hp v
    change inner ℝ (surfaceDifferential F p v)
      (‖A.projectedNormalField F n p‖⁻¹ • A.projectedNormalField F n p) = 0
    have hh := A.projectedNormalField_normal hF n hD p v
    change inner ℝ (surfaceDifferential F p v) (A.projectedNormalField F n p) = 0 at hh
    rw [real_inner_smul_right,hh,mul_zero]
omit [CompactSpace M] in
theorem unitProjectedNormalField_sub_bound {F n : M → Space} {p : M} {δ : ℝ}
    (hn : ‖n p‖ = 1) (hδ : δ < 1)
    (hlocal : ∀ i : A.centers, A.weight i p ≠ 0 →
      ‖A.chartProjectedNormal i F n p - n p‖ ≤ δ) :
    A.projectedNormalField F n p ≠ 0 ∧
      ‖A.unitProjectedNormalField F n p-n p‖ ≤ 2*δ := by
  have hb := A.projectedNormalField_sub_bound F n p hlocal
  have hne := A.projectedNormalField_ne_zero F n p hn (hb.trans_lt hδ)
  exact ⟨hne,(SphericalJets.radialNormalize_sub_unit_bound hne hn).trans
    (mul_le_mul_of_nonneg_left hb (by norm_num))⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial RealModes SmallModes NormalFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma compact_chart_projection_stability (i : A.centers) {F n : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hn : ContMDiff planeModel spaceModel ∞ n)
    (hunit : ∀ p, ‖n p‖ = 1)
    (hN : ∀ p v, inner ℝ (surfaceDifferential F p v) (n p) = 0)
    (hD : ∀ p ∈ tsupport (A.weight i),
      gramDet (coordDeriv dx (spaceCoordinates ∘ A.vectorPlaneRead i F)
        (planeCoordinateIsometry (chart (i : M) p)))
      (coordDeriv dy (spaceCoordinates ∘ A.vectorPlaneRead i F)
        (planeCoordinateIsometry (chart (i : M) p))) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ G : M → Space, ∀ p ∈ tsupport (A.weight i),
      ‖coordDeriv dx (spaceCoordinates ∘ A.vectorPlaneRead i G)
        (planeCoordinateIsometry (chart (i : M) p))-
        coordDeriv dx (spaceCoordinates ∘ A.vectorPlaneRead i F)
        (planeCoordinateIsometry (chart (i : M) p))‖ < δ →
      ‖coordDeriv dy (spaceCoordinates ∘ A.vectorPlaneRead i G)
        (planeCoordinateIsometry (chart (i : M) p))-
        coordDeriv dy (spaceCoordinates ∘ A.vectorPlaneRead i F)
        (planeCoordinateIsometry (chart (i : M) p))‖ < δ →
      ‖A.chartProjectedNormal i G n p-n p‖ < ε := by
  let S := {p : M // p ∈ tsupport (A.weight i)}
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isClosed_tsupport (A.weight i)).isCompact
  let c : S → SmallModes.Base := fun p => planeCoordinateIsometry (chart (i : M) p.1)
  have hc : Continuous c := planeCoordinateIsometry.continuous.comp
    (((chart (i : M)).continuousOn.mono (A.weight_support i)).domRestrict)
  have hread := spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hF)
  have hX := (contDiff_real_coordDeriv hread dx).continuous.comp hc
  have hY := (contDiff_real_coordDeriv hread dy).continuous.comp hc
  have hnn : Continuous (fun p : S => spaceCoordinates (n p.1)) :=
    spaceCoordinates.continuous.comp (hn.continuous.comp continuous_subtype_val)
  let L := ‖spaceCoordinates.symm.toContinuousLinearMap‖
  have hL : 0 ≤ L := norm_nonneg _
  obtain ⟨δ,hδ,hnear⟩ := GeometryPreservation.compact_raw_normal_projection hX hY hnn
    (fun p => hD p.1 p.2) (fun p => by
      rw [spaceCoordinates_dot,real_inner_self_eq_norm_sq,hunit]; norm_num)
    (fun p => A.vectorPlaneRead_normal i hF n hN p.2 dx)
    (fun p => A.vectorPlaneRead_normal i hF n hN p.2 dy) (div_pos hε (by positivity : 0 < L+1))
  refine ⟨δ,hδ,?_⟩
  intro G p hp hx hy
  have hh := (hnear ⟨p,hp⟩ _ _ hx hy).2
  let r := realNormalPart
    (coordDeriv dx (spaceCoordinates ∘ A.vectorPlaneRead i G) (c ⟨p,hp⟩))
    (coordDeriv dy (spaceCoordinates ∘ A.vectorPlaneRead i G) (c ⟨p,hp⟩))
    (spaceCoordinates (n p))-spaceCoordinates (n p)
  change ‖r‖ < ε/(L+1) at hh
  have he : A.chartProjectedNormal i G n p-n p = spaceCoordinates.symm r := by
    simp only [r,chartProjectedNormal,map_sub,ContinuousLinearEquiv.symm_apply_apply,c]
  rw [he]
  calc
    ‖spaceCoordinates.symm r‖ ≤ L*‖r‖ := spaceCoordinates.symm.toContinuousLinearMap.le_opNorm r
    _ ≤ (L+1)*‖r‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L+1)*(ε/(L+1)) := mul_lt_mul_of_pos_left hh (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)
theorem compact_atlas_projection_stability {F n : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hn : ContMDiff planeModel spaceModel ∞ n)
    (hunit : ∀ p, ‖n p‖ = 1)
    (hN : ∀ p v, inner ℝ (surfaceDifferential F p v) (n p) = 0)
    (hD : ∀ i p, p ∈ tsupport (A.weight i) →
      gramDet (coordDeriv dx (spaceCoordinates ∘ A.vectorPlaneRead i F)
        (planeCoordinateIsometry (chart (i : M) p)))
      (coordDeriv dy (spaceCoordinates ∘ A.vectorPlaneRead i F)
        (planeCoordinateIsometry (chart (i : M) p))) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ G : M → Space, ∀ p : M,
      (∀ i : A.centers, A.weight i p ≠ 0 → ∀ v ∈ ({dx,dy} : Set SmallModes.Base),
        ‖coordDeriv v (spaceCoordinates ∘ A.vectorPlaneRead i G)
          (planeCoordinateIsometry (chart (i : M) p))-
          coordDeriv v (spaceCoordinates ∘ A.vectorPlaneRead i F)
          (planeCoordinateIsometry (chart (i : M) p))‖ < δ) →
      A.projectedNormalField G n p ≠ 0 ∧
        ‖A.unitProjectedNormalField G n p-n p‖ < ε := by
  classical
  let η := min (1/2 : ℝ) (ε/3)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hi := fun i => A.compact_chart_projection_stability i hF hn hunit hN (hD i) hη
  choose d hd hnear using hi
  obtain ⟨δ,hδ,_,hle⟩ := finite_positive_threshold d hd
  refine ⟨δ,hδ,?_⟩
  intro G p hp
  have hh := A.unitProjectedNormalField_sub_bound (F := G) (p := p) (hunit p)
    (lt_of_le_of_lt (min_le_left _ _) (by norm_num : (1/2:ℝ)<1)) (fun i hz =>
      (hnear i G p (subset_tsupport _ hz)
        ((hp i hz dx (by simp)).trans_le (hle i))
        ((hp i hz dy (by simp)).trans_le (hle i))).le)
  exact ⟨hh.1,hh.2.trans_lt (by have := min_le_right (1/2:ℝ) (ε/3); dsimp [η] at *; linarith)⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry
lemma PhaseGeometry.Good.tensor_ne_zero {n : ℕ} {B : Fin 3 → RVec n} {ξ : Base}
    (h : Good B ξ) : B ≠ 0 := by
  intro hz
  apply h.2
  simp [hz,secondQuadratic]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
theorem actual_phase_good_at {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (q p : M) {a : M}
    (hap : a ∈ (coordinateChart p).source) (haq : a ∈ (coordinateChart q).source)
    (ξ : Base)
    (hD : NormalFrame.gramDet
      (coordDeriv dx (coordinateMap F q) (coordinateChart q a))
      (coordDeriv dy (coordinateMap F q) (coordinateChart q a)) ≠ 0)
    (hgood : Good (realSecondTensor (coordinateMap F q) (coordinateChart q a)) ξ) :
    Good (realSecondTensor (coordinateMap F p) (coordinateChart p a))
      (atlasPhaseCovector q p ξ a) := by
  let B := realSecondTensor (coordinateMap F q) (coordinateChart q a)
  let c := ‖secondQuadratic B (-ξ.2,ξ.1)‖
  let ε := c/(‖B‖+1)
  have hc : 0 < c := norm_pos_iff.mpr hgood.2
  have hd : 0 < ‖B‖+1 := by positivity
  have hε : 0 < ε := div_pos hc hd
  have hm : ε*‖B‖ ≤ c := by
    calc
      ε*‖B‖ ≤ ε*(‖B‖+1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
      _ = c := by dsimp [ε]; field_simp
  obtain ⟨η,L,_,_,ht⟩ := compact_overlap_phase_margin
    (K := ({a} : Set M)) isCompact_singleton q p
    (fun x hx => by simpa only [mem_singleton_iff.mp hx] using hap)
    (fun x hx => by simpa only [mem_singleton_iff.mp hx] using haq)
  have hx : coordinateChart p a ∈ coordinateChart p '' ({a} : Set M) :=
    ⟨a,by simp,rfl⟩
  have he := coordinateTransition_apply_chart q p hap
  have hresult := ht F hF (coordinateChart p a) hx ξ ε hε
    (by simpa only [he] using hD)
    (by simpa only [he] using hgood.tensor_ne_zero)
    (by simpa only [he] using hm)
  have hx' := coordinateTransition_mem_chart q p hap haq
  simpa only [atlasPhaseCovector,actual_phase_differential q p ξ hx'] using hresult.2.2.1
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes RealModes PhaseGeometry
open JetPolynomial (planeCoordinateIsometry)
open JetPolynomial.Perturbation (modeSupport)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem linearAtlasPhase_unit_read_good {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (Q : A.centers → PhaseBasis)
    (houter : ∀ i x, x ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 x] (fun _ => 1))
    (hImm : ∀ i x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) x))
    (hpure : ∀ i j x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
      Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x) ((Q i).ξ j))
    (a : A.centers × Fin 3) (k : A.centers)
    {p : M} (hpa : p ∈ tsupport (A.weight a.1)) (hpk : p ∈ tsupport (A.weight k)) :
    Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) (coordinateChart (k : M) p))
      (phaseDerivative (A.vectorPlaneRead k (A.linearAtlasPhase Q (fun _ _ => 1) a))
        (coordinateChart (k : M) p)) := by
  have hpA : p ∈ (coordinateChart (a.1 : M)).source := by
    simpa only [coordinateChart_source,chart_source] using A.weight_support a.1 hpa
  have hpK : p ∈ (coordinateChart (k : M)).source := by
    simpa only [coordinateChart_source,chart_source] using A.weight_support k hpk
  have hxA : coordinateChart (a.1 : M) p ∈
      (modeSupport (A.chartWeightCompact a.1) : Set SmallModes.Base) := by
    exact ⟨chart (a.1 : M) p,⟨p,hpa,rfl⟩,rfl⟩
  have heA := A.vectorPlaneRead_eventually_coordinateMap F a.1 (houter a.1) hpa
  have hdA := heA.fderiv_eq (𝕜 := ℝ)
  have hsA := (realSecondTensor_eventuallyEq heA).eq_of_nhds
  have hi := hImm a.1 _ hxA
  have hg := hpure a.1 a.2 _ hxA
  change fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead a.1 F) (coordinateChart (a.1 : M) p) =
    fderiv ℝ (coordinateMap F (a.1 : M)) (coordinateChart (a.1 : M) p) at hdA
  change realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead a.1 F) (coordinateChart (a.1 : M) p) =
    realSecondTensor (coordinateMap F (a.1 : M)) (coordinateChart (a.1 : M) p) at hsA
  rw [hdA] at hi
  rw [hsA] at hg
  have ht := actual_phase_good_at hF (a.1 : M) (k : M) hpK hpA ((Q a.1).ξ a.2)
    (gramDet_ne_zero_of_injective _ hi) hg
  have heK := A.vectorPlaneRead_eventually_coordinateMap F k (houter k) hpk
  have hsK := (realSecondTensor_eventuallyEq heK).eq_of_nhds
  change realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) (coordinateChart (k : M) p) =
    realSecondTensor (coordinateMap F (k : M)) (coordinateChart (k : M) p) at hsK
  rw [hsK,A.linearAtlasPhase_read_phaseDerivative Q (fun _ _ => 1) a k houter hpa hpk,
    one_smul]
  exact ht
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes
theorem finite_set_compact_good_weights {ι X : Type*} [TopologicalSpace X] {n : ℕ}
    (K : ι → ι → Set X) (hK : ∀ a b, IsCompact (K a b))
    (hKs : ∀ a b, K a b = K b a)
    (B : X → Fin 3 → RVec n) (ξ : ι → X → Base)
    (hB : Continuous B) (hξ : ∀ a, Continuous (ξ a))
    (hgood : ∀ a b, a ≠ b → ∀ x ∈ K a b, Good (B x) (ξ a x))
    (s : Finset ι) :
    ∃ w : ι → ℝ, (∀ a ∈ s, 0 < w a) ∧
      ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ x ∈ K a b,
        Good (B x) (w a • ξ a x + w b • ξ b x) ∧
        Good (B x) (w a • ξ a x - w b • ξ b x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨fun _ => 1, ?_, ?_⟩ <;> simp
  | @insert a s ha ih =>
      obtain ⟨w, hw, hpairs⟩ := ih
      let : ∀ b : {b // b ∈ s}, CompactSpace (K a b.1) :=
        fun b => isCompact_iff_compactSpace.mp (hK a b.1)
      obtain ⟨lam, hlam, hdominant⟩ := exists_dominant_weight
        (ι := {b // b ∈ s}) (X := fun b => K a b.1)
        (fun _ x => B x.1) (fun _ x => ξ a x.1) (fun b x => ξ b.1 x.1)
        (fun _ => hB.comp continuous_subtype_val)
        (fun _ => (hξ a).comp continuous_subtype_val)
        (fun b => (hξ b.1).comp continuous_subtype_val)
        (fun b x => hgood a b.1 (fun hab => ha (hab.symm ▸ b.2)) x.1 x.2)
        (fun b => w b.1)
      let w' := Function.update w a lam
      have hw'a : w' a = lam := Function.update_self a lam w
      have hw'old (b : ι) (hb : b ∈ s) : w' b = w b := by
        exact Function.update_of_ne (fun hba : b = a => ha (hba ▸ hb)) lam w
      refine ⟨w', ?_, ?_⟩
      · intro b hb
        rcases Finset.mem_insert.mp hb with hba | hb
        · rw [hba,hw'a]
          exact hlam
        · rw [hw'old b hb]
          exact hw b hb
      · intro b hb c hc hbc x hx
        rcases Finset.mem_insert.mp hb with hba | hb
        · subst b
          have hc' : c ∈ s := (Finset.mem_insert.mp hc).resolve_left hbc.symm
          rw [hw'a, hw'old c hc']
          exact hdominant ⟨c,hc'⟩ ⟨x,hx⟩
        · rcases Finset.mem_insert.mp hc with hca | hc
          · subst c
            have hxa : x ∈ K a b := by rwa [hKs a b]
            have hh := hdominant ⟨b,hb⟩ ⟨x,hxa⟩
            rw [hw'old b hb, hw'a]
            refine ⟨?_, ?_⟩
            · simpa only [add_comm] using hh.1
            · simpa only [neg_sub] using good_neg hh.2
          · rw [hw'old b hb, hw'old c hc]
            exact hpairs b hb c hc hbc x hx
theorem finite_compact_good_weights {ι X : Type*} [Finite ι] [TopologicalSpace X] {n : ℕ}
    (K : ι → ι → Set X) (hK : ∀ a b, IsCompact (K a b))
    (hKs : ∀ a b, K a b = K b a)
    (B : X → Fin 3 → RVec n) (ξ : ι → X → Base)
    (hB : Continuous B) (hξ : ∀ a, Continuous (ξ a))
    (hgood : ∀ a b, a ≠ b → ∀ x ∈ K a b, Good (B x) (ξ a x)) :
    ∃ w : ι → ℝ, (∀ a, 0 < w a) ∧
      ∀ a b, a ≠ b → ∀ x ∈ K a b,
        Good (B x) (w a • ξ a x + w b • ξ b x) ∧
        Good (B x) (w a • ξ a x - w b • ξ b x) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨w,hw,hpairs⟩ := finite_set_compact_good_weights K hK hKs B ξ hB hξ hgood
    (Finset.univ : Finset ι)
  exact ⟨w,fun a => hw a (Finset.mem_univ a),
    fun a b => hpairs a (Finset.mem_univ a) b (Finset.mem_univ b)⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes RealModes PhaseGeometry
open JetPolynomial.Perturbation (modeSupport)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem exists_overlap_phase_weights {ι : Type*} [Finite ι]
    {F : M → Space} (hF : ContMDiff planeModel spaceModel ∞ F)
    (φ : ι → M → ℝ) (hφ : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (φ a))
    (S : ι → Set M) (hS : ∀ a, IsClosed (S a))
    (hImm : ∀ k p, p ∈ tsupport (A.weight k) → Function.Injective
      (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead k F) (coordinateChart (k : M) p)))
    (hgood : ∀ k a p, p ∈ tsupport (A.weight k) → p ∈ S a →
      Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F)
        (coordinateChart (k : M) p))
        (phaseDerivative (A.vectorPlaneRead k (φ a)) (coordinateChart (k : M) p))) :
    ∃ w : ι → ℝ, (∀ a, 0 < w a) ∧
      ∀ k a b, a ≠ b → ∀ p, p ∈ tsupport (A.weight k) → p ∈ S a → p ∈ S b →
        Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F)
          (coordinateChart (k : M) p))
          (w a • phaseDerivative (A.vectorPlaneRead k (φ a)) (coordinateChart (k : M) p) +
           w b • phaseDerivative (A.vectorPlaneRead k (φ b)) (coordinateChart (k : M) p)) ∧
        Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F)
          (coordinateChart (k : M) p))
          (w a • phaseDerivative (A.vectorPlaneRead k (φ a)) (coordinateChart (k : M) p) -
           w b • phaseDerivative (A.vectorPlaneRead k (φ b)) (coordinateChart (k : M) p)) := by
  classical
  let X := Σ k : A.centers, ↥(tsupport (A.weight k))
  let : ∀ k : A.centers, CompactSpace ↥(tsupport (A.weight k)) :=
    fun k => isCompact_iff_compactSpace.mp (isClosed_tsupport (A.weight k)).isCompact
  let point : X → M := fun x => x.2.1
  have hpoint : Continuous point := continuous_sigma fun _ => continuous_subtype_val
  let B : X → Fin 3 → RVec 4 := fun x =>
    realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead x.1 F)
      (coordinateChart (x.1 : M) x.2.1)
  let ξ : ι → X → Base := fun a x =>
    phaseDerivative (A.vectorPlaneRead x.1 (φ a)) (coordinateChart (x.1 : M) x.2.1)
  have hc (k : A.centers) : Continuous
      (fun p : ↥(tsupport (A.weight k)) => coordinateChart (k : M) p.1) :=
    (coordinateChart (k : M)).continuousOn.comp_continuous continuous_subtype_val
      (fun p => by simpa only [coordinateChart_source,chart_source] using A.weight_support k p.2)
  have hB : Continuous B := by
    apply continuous_sigma
    intro k
    apply continuous_iff_continuousAt.mpr
    intro p
    exact ContinuousAt.comp (f := fun p : ↥(tsupport (A.weight k)) =>
      coordinateChart (k : M) p.1) ((contDiffAt_realSecondTensor
      (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth k hF)) _
      (gramDet_ne_zero_of_injective _ (hImm k p.1 p.2))).continuousAt) (hc k).continuousAt
  have hξ (a : ι) : Continuous (ξ a) := continuous_sigma fun k =>
    (continuous_phaseDerivative (A.vectorPlaneRead_smooth k (hφ a))).comp (hc k)
  let K : ι → ι → Set X := fun a b => point ⁻¹' (S a ∩ S b)
  have hK (a b : ι) : IsCompact (K a b) :=
    ((hS a).inter (hS b)).preimage hpoint |>.isCompact
  have hKs (a b : ι) : K a b = K b a := by simp only [K,inter_comm]
  obtain ⟨w,hw,hpairs⟩ := finite_compact_good_weights K hK hKs B ξ hB hξ
    (fun a _ _ x hx => hgood x.1 a x.2.1 x.2.2 hx.1)
  refine ⟨w,hw,?_⟩
  intro k a b hab p hp hpa hpb
  exact hpairs a b hab ⟨k,⟨p,hp⟩⟩ ⟨hpa,hpb⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4
lemma phaseLinear_smul (c : ℝ) (ξ : SmallModes.Base) :
    phaseLinear (c • ξ) = c • phaseLinear ξ := by
  apply ContinuousLinearMap.ext
  intro x
  change phaseLinear (c • ξ) x = c * phaseLinear ξ x
  simp only [phaseLinear_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring
namespace FiniteOrderSmoothing
open PhaseGeometry
open JetPolynomial (planeCoordinateIsometry)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma linearAtlasPhase_smooth (Q : A.centers → PhaseBasis)
    (w : A.centers → Fin 3 → ℝ) (a : A.centers × Fin 3) :
    ContMDiff planeModel 𝓘(ℝ) ∞ (A.linearAtlasPhase Q w a) :=
  restore_smooth (a.1 : M) (A.outer_smooth a.1) (A.outer_support a.1)
    ((phaseLinear (w a.1 a.2 • (Q a.1).ξ a.2)).contDiff.comp planeCoordinateIsometry.contDiff)
lemma linearAtlasPhase_smul_unit (Q : A.centers → PhaseBasis)
    (w : A.centers → Fin 3 → ℝ) (a : A.centers × Fin 3) :
    A.linearAtlasPhase Q w a = w a.1 a.2 • A.linearAtlasPhase Q (fun _ _ => 1) a := by
  unfold linearAtlasPhase
  simp only [one_smul]
  have he : phaseLinear (w a.1 a.2 • (Q a.1).ξ a.2) ∘ planeCoordinateIsometry =
      w a.1 a.2 • (phaseLinear ((Q a.1).ξ a.2) ∘ planeCoordinateIsometry) := by
    funext x
    rw [phaseLinear_smul]
    rfl
  rw [he,restore_smul]
lemma vectorPlaneRead_real_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : A.centers) (c : ℝ) (F : M → V) :
    A.vectorPlaneRead k (c • F) = c • A.vectorPlaneRead k F := by
  funext x
  change localize (k : M) (A.outer k) (c • F) (planeCoordinateIsometry.symm x) = _
  rw [localize_smul]
  rfl
variable [CompactSpace M]
lemma linearAtlasPhase_read_derivative_smul_unit (Q : A.centers → PhaseBasis)
    (w : A.centers → Fin 3 → ℝ) (a : A.centers × Fin 3) (k : A.centers)
    (x : SmallModes.Base) :
    phaseDerivative (A.vectorPlaneRead k (A.linearAtlasPhase Q w a)) x =
      w a.1 a.2 •
        phaseDerivative (A.vectorPlaneRead k (A.linearAtlasPhase Q (fun _ _ => 1) a)) x := by
  rw [A.linearAtlasPhase_smul_unit Q w a,A.vectorPlaneRead_real_smul]
  exact phaseDerivative_const_smul
    ((A.vectorPlaneRead_smooth k (A.linearAtlasPhase_smooth Q (fun _ _ => 1) a)).differentiable
      (by simp) x) _
end SmoothingAtlas
end FiniteOrderSmoothing
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes RealModes PhaseGeometry
open JetPolynomial JetPolynomial.Perturbation
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem exists_good_quadratic_atlas_phases {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (Q : A.centers → PhaseBasis)
    (houter : ∀ i x, x ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 x] (fun _ => 1))
    (hImm : ∀ i x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) x))
    (hpure : ∀ i j x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
      Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x) ((Q i).ξ j)) :
    ∃ w : A.centers → Fin 3 → ℝ, (∀ i j, 0 < w i j) ∧
      ∀ k l x, x ∈ (modeSupport
        (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
          (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
        Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) x)
          (phaseDerivative (coordinatePhase (A.globalQuadraticPhase (A.linearAtlasPhase Q w) k l)) x) := by
  classical
  let φ := A.linearAtlasPhase Q (fun _ _ => 1)
  have hφ (a : A.centers × Fin 3) : ContMDiff planeModel 𝓘(ℝ) ∞ (φ a) :=
    A.linearAtlasPhase_smooth Q (fun _ _ => 1) a
  have hpoint (k : A.centers) (p : M) (hp : p ∈ tsupport (A.weight k)) :
      coordinateChart (k : M) p ∈ (modeSupport (A.chartWeightCompact k) : Set SmallModes.Base) :=
    ⟨chart (k : M) p,⟨p,hp,rfl⟩,rfl⟩
  obtain ⟨v,hv,hpairs⟩ := A.exists_overlap_phase_weights hF φ hφ
    (fun a : A.centers × Fin 3 => tsupport (A.weight a.1)) (fun _ => isClosed_tsupport _)
    (fun k p hp => hImm k _ (hpoint k p hp))
    (fun k a p hpk hpa => A.linearAtlasPhase_unit_read_good hF Q houter hImm hpure a k hpa hpk)
  let w : A.centers → Fin 3 → ℝ := fun i j => v (i,j)
  refine ⟨w,fun i j => hv (i,j),?_⟩
  intro k l x hx
  change x ∈ planeCoordinateIsometry '' ((chart (k : M)) ''
    (tsupport (A.weight k) ∩ globalQuadraticSupport
      (fun a : A.centers × Fin 3 => tsupport (A.weight a.1)) l)) at hx
  rcases hx with ⟨y,⟨p,⟨hpk,hpl⟩,rfl⟩,rfl⟩
  have he : coordinatePhase (A.globalQuadraticPhase (A.linearAtlasPhase Q w) k l) =
      quadraticPhase (fun a => A.vectorPlaneRead k (A.linearAtlasPhase Q w a)) l := by
    funext z
    simp only [coordinatePhase,globalQuadraticPhase,Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply]
  rw [he]
  change Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F)
    (coordinateChart (k : M) p))
    (phaseDerivative (quadraticPhase (fun a => A.vectorPlaneRead k (A.linearAtlasPhase Q w a)) l)
      (coordinateChart (k : M) p))
  have hd (a : A.centers × Fin 3) :=
    (A.vectorPlaneRead_smooth k (A.linearAtlasPhase_smooth Q w a)).differentiable (by simp)
      (coordinateChart (k : M) p)
  have hscale (a : A.centers × Fin 3) :
      phaseDerivative (A.vectorPlaneRead k (A.linearAtlasPhase Q w a)) (coordinateChart (k : M) p) =
        v a • phaseDerivative (A.vectorPlaneRead k (φ a)) (coordinateChart (k : M) p) := by
    exact A.linearAtlasPhase_read_derivative_smul_unit Q w a k _
  rcases l with a | ⟨a,b,c⟩
  · change Good _ (phaseDerivative ((2 : ℝ) • A.vectorPlaneRead k (A.linearAtlasPhase Q w a)) _)
    rw [phaseDerivative_const_smul (hd a) 2,hscale]
    exact good_smul (by norm_num : (2 : ℝ) ≠ 0)
      (good_smul (hv a).ne' (A.linearAtlasPhase_unit_read_good hF Q houter hImm hpure a k hpl hpk))
  · have hpairs' := hpairs k a b.1 b.2.symm p hpk hpl.1 hpl.2
    cases c
    · change Good _ (phaseDerivative
        (A.vectorPlaneRead k (A.linearAtlasPhase Q w a) +
         A.vectorPlaneRead k (A.linearAtlasPhase Q w b.1)) _)
      rw [phaseDerivative_add (hd a) (hd b.1),hscale,hscale]
      exact hpairs'.1
    · change Good _ (phaseDerivative
        (A.vectorPlaneRead k (A.linearAtlasPhase Q w a) -
         A.vectorPlaneRead k (A.linearAtlasPhase Q w b.1)) _)
      rw [phaseDerivative_sub (hd a) (hd b.1),hscale,hscale]
      exact hpairs'.2
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseMean
open JetPolynomial (planeCoordinateIsometry)
open JetPolynomial.Perturbation (modeSupport)
local instance metricReferenceFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance metricReferenceFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance metricReferenceDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance metricReferenceDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance metricReferenceSectionNormed (p : M) :
    NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance metricReferenceSectionSpace (p : M) :
    NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
lemma metric_inner_smooth (g : SmoothMetric M) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (g.inner p)) := g.contMDiff
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma tensorComponent_metric (g : SmoothMetric M) (i : A.centers)
    {p : M} (hp : p ∈ (chart (i : M)).source) (v w : Plane) :
    A.bundleComponent A.tensorTriv i g.inner p v w =
      evaluate (coordinateMetric g (i : M) (coordinateChart (i : M) p))
        (planeCoordinates v) (planeCoordinates w) := by
  have ht : p ∈ (trivializationAt Plane (TangentSpace planeModel) (i : M)).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, chart_source] using hp
  have hp' : p ∈ (coordinateChart (i : M)).source := by
    simpa only [coordinateChart_source, chart_source] using hp
  have hc := A.tensorComponent_tangentCoordinates i g.inner hp
    ((trivializationAt Plane (TangentSpace planeModel) (i : M)).symmL ℝ p v)
    ((trivializationAt Plane (TangentSpace planeModel) (i : M)).symmL ℝ p w)
  simp only [Trivialization.continuousLinearMapAt_symmL _ ht] at hc
  have hm := coordinateMetric_pullback_chart g (i : M) hp'
    ((trivializationAt Plane (TangentSpace planeModel) (i : M)).symmL ℝ p v)
    ((trivializationAt Plane (TangentSpace planeModel) (i : M)).symmL ℝ p w)
  rw [A.coordinateChart_tangentCoordinates i hp] at hm
  change evaluate (coordinateMetric g (i : M) (coordinateChart (i : M) p))
      (planeCoordinates
        ((trivializationAt Plane (TangentSpace planeModel) (i : M)).continuousLinearMapAt ℝ p
          ((trivializationAt Plane (TangentSpace planeModel) (i : M)).symmL ℝ p v)))
      (planeCoordinates
        ((trivializationAt Plane (TangentSpace planeModel) (i : M)).continuousLinearMapAt ℝ p
          ((trivializationAt Plane (TangentSpace planeModel) (i : M)).symmL ℝ p w))) =
      g.inner p
        ((trivializationAt Plane (TangentSpace planeModel) (i : M)).symmL ℝ p v)
        ((trivializationAt Plane (TangentSpace planeModel) (i : M)).symmL ℝ p w) at hm
  simp only [Trivialization.continuousLinearMapAt_symmL _ ht] at hm
  exact hc.trans hm.symm
lemma tensorPlaneRead_metric_on_weight (g : SmoothMetric M) (i : A.centers)
    {p : M} (hp : p ∈ tsupport (A.weight i)) :
    A.tensorPlaneRead i g.inner (planeCoordinateIsometry (chart (i : M) p)) =
      coordinateMetric g (i : M) (coordinateChart (i : M) p) := by
  change A.tensorChartRead i g.inner
    (planeCoordinateIsometry.symm (planeCoordinateIsometry (chart (i : M) p))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, A.tensorChartRead_on_weight i g.inner hp]
  ext k
  rw [fiberToThree_apply, A.tensorComponent_metric g i (A.weight_support i hp)]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  fin_cases k <;> simp [evaluate, firstDirection, secondDirection, SmallModes.dx, SmallModes.dy]
variable [CompactSpace M]
lemma tensorPlaneRead_metric (g : SmoothMetric M) (i : A.centers)
    {x : SmallModes.Base} (hx : x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    A.tensorPlaneRead i g.inner x = coordinateMetric g (i : M) x := by
  change x ∈ planeCoordinateIsometry '' ((chart (i : M)) '' tsupport (A.weight i)) at hx
  rcases hx with ⟨y, ⟨p, hp, rfl⟩, rfl⟩
  exact A.tensorPlaneRead_metric_on_weight g i hp
lemma tensorPlaneRead_metric_smooth (g : SmoothMetric M) (i : A.centers) :
    ContDiff ℝ ∞ (A.tensorPlaneRead i g.inner) :=
  A.tensorPlaneRead_smooth i (metric_inner_smooth g)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes RealModes PhaseGeometry
open JetPolynomial.Perturbation (modeSupport)
local instance metricGoodFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance metricGoodFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M]
local instance metricGoodDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance metricGoodDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance metricGoodSectionNormed (p : M) :
    NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance metricGoodSectionSpace (p : M) :
    NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
theorem exists_metric_good_smoothingAtlas (g : SmoothMetric M) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (hImm : ∀ p, Function.Injective (mfderiv planeModel spaceModel F p))
    (hB : ∀ p, ∃ v w : SmallModes.Base,
      realSecondForm (coordinateMap F p) v w (coordinateCenter p) ≠ 0) :
    ∃ (A : SmoothingAtlas M)
      (P : ∀ p, PhasePatch F (coordinateMetric g p) p),
      (∀ i : A.centers, tsupport (A.weight i) ⊆ (P (i : M)).V) ∧
      (∀ i x, x ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 x] (fun _ => 1)) ∧
      ∀ (i : A.centers) (x : SmallModes.Base),
        x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
        Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) x) ∧
        (∀ j, 0 < (P (i : M)).phaseBasis.Q j (A.tensorPlaneRead i g.inner x)) ∧
        (∀ j, Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x)
          ((P (i : M)).phaseBasis.ξ j)) ∧
        (∀ j k, j ≠ k →
          Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x)
            ((P (i : M)).phaseBasis.ξ j + (P (i : M)).phaseBasis.ξ k) ∧
          Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x)
            ((P (i : M)).phaseBasis.ξ j - (P (i : M)).phaseBasis.ξ k)) := by
  obtain ⟨A,P,hsub,houter,hgood⟩ := exists_good_smoothingAtlas hF hImm hB
    (coordinateMetric g) (coordinateMetric_continuousAt_center g)
    (fun p => (coordinateMetric_positive_center g p).1)
    (fun p => (coordinateMetric_positive_center g p).2)
  refine ⟨A,P,hsub,houter,?_⟩
  intro i x hx
  obtain ⟨hi,hpos,hpure,hmixed⟩ := hgood i x hx
  refine ⟨hi,?_,hpure,hmixed⟩
  intro j
  rw [A.tensorPlaneRead_metric g i hx]
  exact hpos j
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes RealModes PhaseGeometry
open JetPolynomial JetPolynomial.Perturbation
local instance metricPhaseDataFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance metricPhaseDataFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance metricPhaseDataDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance metricPhaseDataDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance metricPhaseDataSectionNormed (p : M) :
    NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance metricPhaseDataSectionSpace (p : M) :
    NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
public structure MetricGoodPhaseData (g : SmoothMetric M) (F : M → Space) where
  A : SmoothingAtlas M
  Q : A.centers → PhaseBasis
  w : A.centers → Fin 3 → ℝ
  weight_pos : ∀ i j, 0 < w i j
  outer_locally_one : ∀ i x, x ∈ tsupport (A.weight i) →
    A.outer i =ᶠ[𝓝 x] (fun _ => 1)
  immersion : ∀ i x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
    Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) x)
  pure_good : ∀ i j x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
    Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x) ((Q i).ξ j)
  metric_positive : ∀ i j x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
    0 < (Q i).Q j (A.tensorPlaneRead i g.inner x)
  quadratic_good : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
    Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) x)
      (phaseDerivative (coordinatePhase (A.globalQuadraticPhase (A.linearAtlasPhase Q w) k l)) x)
namespace MetricGoodPhaseData
variable [T2Space M]
theorem nonempty (g : SmoothMetric M) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (hImm : ∀ p, Function.Injective (mfderiv planeModel spaceModel F p))
    (hB : ∀ p, ∃ v w : SmallModes.Base,
      realSecondForm (coordinateMap F p) v w (coordinateCenter p) ≠ 0) :
    Nonempty (MetricGoodPhaseData g F) := by
  obtain ⟨A,P,_,houter,hgeometry⟩ := exists_metric_good_smoothingAtlas g hF hImm hB
  let Q : A.centers → PhaseBasis := fun i => (P (i : M)).phaseBasis
  have hi : ∀ i x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) x) :=
    fun i x hx => (hgeometry i x hx).1
  have hp : ∀ i j x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
      Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x) ((Q i).ξ j) :=
    fun i j x hx => (hgeometry i x hx).2.2.1 j
  obtain ⟨w,hw,hquad⟩ := A.exists_good_quadratic_atlas_phases hF Q houter hi hp
  exact ⟨{
    A := A
    Q := Q
    w := w
    weight_pos := hw
    outer_locally_one := houter
    immersion := hi
    pure_good := hp
    metric_positive := fun i j x hx => (hgeometry i x hx).2.1 j
    quadratic_good := hquad
  }⟩
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes RealModes PhaseGeometry WeightedEstimates
open JetPolynomial JetPolynomial.Perturbation
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma compact_read_phase_C2_stability {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (i : A.centers)
    (K : TopologicalSpace.Compacts SmallModes.Base) (φ : SmallModes.Base → ℝ)
    (hφ : ContDiff ℝ ∞ φ)
    (hImm : ∀ x ∈ (K : Set SmallModes.Base),
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) x))
    (hgood : ∀ x ∈ (K : Set SmallModes.Base),
      Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x) (phaseDerivative φ x)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ G : M → Space, ContMDiff planeModel spaceModel ∞ G →
      ∀ b : ℝ, 0 ≤ b → b < ρ → A.WeightedBound 1 2 b (G-F) →
      ∀ x ∈ (K : Set SmallModes.Base),
        Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i G) x) ∧
        Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i G) x) (phaseDerivative φ x) := by
  obtain ⟨r,hr,hnear⟩ := compact_good_phase_C2_stability
    (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hF)) hφ K hImm hgood
  obtain ⟨D,hD,hd⟩ := A.vectorPlaneRead_bound (V := Space) i 2
  let L := ‖spaceCoordinates.toContinuousLinearMap‖*D
  have hL : 0 ≤ L := mul_nonneg (norm_nonneg _) hD
  have hLp : 0 < 1+L := by linarith
  refine ⟨r/(1+L),div_pos hr hLp,?_⟩
  intro G hG b hb hbr hclose
  have hread := hd (G-F) 1 b zero_lt_one le_rfl hb (hG.sub hF) hclose
  have hlocal := hread.linear uniqueDiffOn_univ zero_le_one
    (A.vectorPlaneRead_smooth i (hG.sub hF)).contDiffOn spaceCoordinates.toContinuousLinearMap
  change WeightedEstimates.WeightedBound univ 1 2 _
    (spaceCoordinates ∘ A.vectorPlaneRead i (G-F)) at hlocal
  have he : spaceCoordinates ∘ A.vectorPlaneRead i (G-F) =
      (spaceCoordinates ∘ A.vectorPlaneRead i G) - (spaceCoordinates ∘ A.vectorPlaneRead i F) := by
    rw [A.vectorPlaneRead_sub]
    funext x
    exact map_sub spaceCoordinates _ _
  rw [he] at hlocal
  have hsize : L*b < r := by
    have hh := (lt_div_iff₀ hLp).mp hbr
    nlinarith
  exact hnear (spaceCoordinates ∘ A.vectorPlaneRead i G)
    (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hG)) (L*b)
    (mul_nonneg hL hb) hsize (by simpa only [L,mul_assoc] using hlocal)
end SmoothingAtlas
private lemma phaseDerivative_linear (ξ x : SmallModes.Base) :
    phaseDerivative (phaseLinear ξ) x = ξ := by
  unfold phaseDerivative
  rw [(phaseLinear ξ).hasFDerivAt.fderiv]
  ext <;> simp [phaseLinear_apply,dx,dy]
namespace MetricGoodPhaseData
theorem uniform_C2_geometry {g : SmoothMetric M} {F : M → Space}
    (d : MetricGoodPhaseData g F) (hF : ContMDiff planeModel spaceModel ∞ F) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ G : M → Space, ContMDiff planeModel spaceModel ∞ G →
      ∀ b : ℝ, 0 ≤ b → b < ρ → d.A.WeightedBound 1 2 b (G-F) →
      (∀ i x, x ∈ (modeSupport (d.A.chartWeightCompact i) : Set SmallModes.Base) →
        Function.Injective (fderiv ℝ (spaceCoordinates ∘ d.A.vectorPlaneRead i G) x)) ∧
      (∀ i j x, x ∈ (modeSupport (d.A.chartWeightCompact i) : Set SmallModes.Base) →
        Good (realSecondTensor (spaceCoordinates ∘ d.A.vectorPlaneRead i G) x) ((d.Q i).ξ j)) ∧
      (∀ k l x, x ∈ (modeSupport
        (d.A.quadraticOverlapCompact (fun a : d.A.centers × Fin 3 => tsupport (d.A.weight a.1))
          (fun a => isClosed_tsupport (d.A.weight a.1)) k l) : Set SmallModes.Base) →
        Good (realSecondTensor (spaceCoordinates ∘ d.A.vectorPlaneRead k G) x)
          (phaseDerivative (coordinatePhase (d.A.globalQuadraticPhase
            (d.A.linearAtlasPhase d.Q d.w) k l)) x)) := by
  classical
  have hpure (a : d.A.centers × Fin 3) := d.A.compact_read_phase_C2_stability hF a.1
    (modeSupport (d.A.chartWeightCompact a.1)) (phaseLinear ((d.Q a.1).ξ a.2))
    (phaseLinear ((d.Q a.1).ξ a.2)).contDiff (d.immersion a.1)
    (fun x hx => by simpa only [phaseDerivative_linear] using d.pure_good a.1 a.2 x hx)
  choose rp hrp hp using hpure
  let J := d.A.centers × QuadraticLabel (d.A.centers × Fin 3)
  have hquad (a : J) := d.A.compact_read_phase_C2_stability hF a.1
    (modeSupport (d.A.quadraticOverlapCompact
      (fun b : d.A.centers × Fin 3 => tsupport (d.A.weight b.1))
      (fun b => isClosed_tsupport (d.A.weight b.1)) a.1 a.2))
    (coordinatePhase (d.A.globalQuadraticPhase (d.A.linearAtlasPhase d.Q d.w) a.1 a.2))
    ((d.A.globalQuadraticPhase_smooth (d.A.linearAtlasPhase d.Q d.w)
      (d.A.linearAtlasPhase_smooth d.Q d.w) a.1 a.2).comp planeCoordinateIsometry.symm.contDiff)
    (fun x hx => d.immersion a.1 x (Set.image_mono (d.A.quadraticOverlapCompact_subset
      (fun b : d.A.centers × Fin 3 => tsupport (d.A.weight b.1))
      (fun b => isClosed_tsupport (d.A.weight b.1)) a.1 a.2) hx))
    (d.quadratic_good a.1 a.2)
  choose rq hrq hq using hquad
  obtain ⟨ρp,hρp,_,hρps⟩ := finite_positive_threshold rp hrp
  obtain ⟨ρq,hρq,_,hρqs⟩ := finite_positive_threshold rq hrq
  refine ⟨min ρp ρq,lt_min hρp hρq,?_⟩
  intro G hG b hb hbr hclose
  have hbp (a : d.A.centers × Fin 3) : b < rp a :=
    (hbr.trans_le (min_le_left _ _)).trans_le (hρps a)
  have hbq (a : J) : b < rq a :=
    (hbr.trans_le (min_le_right _ _)).trans_le (hρqs a)
  refine ⟨?_,?_,?_⟩
  · intro i x hx
    exact (hp (i,0) G hG b hb (hbp (i,0)) hclose x hx).1
  · intro i j x hx
    have hh := (hp (i,j) G hG b hb (hbp (i,j)) hclose x hx).2
    simpa only [phaseDerivative_linear] using hh
  · intro i l x hx
    exact (hq (i,l) G hG b hb (hbq (i,l)) hclose x hx).2
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetVelocityCoordinates RealModes SurfaceJetCoordinates
open SurfaceVelocityFamily.Loop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma vectorChartRead_from_plane (i : A.centers) (F : M → Space) :
    (fun q => JetVelocityCoordinates.toEuclidean
      ((spaceCoordinates ∘ A.vectorPlaneRead i F) (baseEquiv q))) = A.vectorChartRead i F := by
  funext q
  change spaceCoordinates.symm (spaceCoordinates
    (A.vectorChartRead i F (planeCoordinateIsometry.symm (baseEquiv q)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [show baseEquiv q = planeCoordinateIsometry q from rfl,
    LinearIsometryEquiv.symm_apply_apply]
theorem phase_of_primitive_normal (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (p : JetPolynomial.Base) {c : ℝ} (hc : 0 < c)
    (hD :
      let H := primitiveNormalTriple (A.vectorChartRead i F) p
      NormalFrame.gramDet (H 0) (H 1) ≠ 0)
    (hN :
      let H := primitiveNormalTriple (A.vectorChartRead i F) p
      c < ‖realNormalPart (H 0) (H 1) (H 2)‖) :
    Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) (baseEquiv p)) ∧
      PhaseGeometry.Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) (baseEquiv p))
        SmallModes.dx ∧
      c < ‖realSecondForm (spaceCoordinates ∘ A.vectorPlaneRead i F)
        SmallModes.dy SmallModes.dy (baseEquiv p)‖ := by
  have hFs := spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hF)
  have hn : realNormalPart (primitiveNormalTriple (A.vectorChartRead i F) p 0)
      (primitiveNormalTriple (A.vectorChartRead i F) p 1)
      (primitiveNormalTriple (A.vectorChartRead i F) p 2) ≠ 0 := norm_pos_iff.mp (hc.trans hN)
  have hg := good_phase_of_primitive_normal hFs p
    (by rw [A.vectorChartRead_from_plane]; exact hD)
    (by rw [A.vectorChartRead_from_plane]; exact hn)
  refine ⟨hg.1,hg.2,?_⟩
  have he := primitiveNormalTriple_chart hFs p
  rw [A.vectorChartRead_from_plane] at he
  dsimp only at hN
  rw [he] at hN
  exact hN
theorem secondTensor_margin_of_primitive_normal (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (p : JetPolynomial.Base) {c : ℝ} (hc : 0 < c)
    (hD :
      let H := primitiveNormalTriple (A.vectorChartRead i F) p
      NormalFrame.gramDet (H 0) (H 1) ≠ 0)
    (hN :
      let H := primitiveNormalTriple (A.vectorChartRead i F) p
      c < ‖realNormalPart (H 0) (H 1) (H 2)‖) :
    c < ‖realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) (baseEquiv p)‖ := by
  have h := (A.phase_of_primitive_normal i hF p hc hD hN).2.2
  exact h.trans_le (norm_le_pi_norm
    (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) (baseEquiv p)) (2 : Fin 3))
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
omit [IsManifold planeModel ∞ M] in
lemma coordinateMap_eventuallyEq_at {F G : M → Space} {p : M}
    (hFG : F =ᶠ[𝓝 p] G) (q : M) (hp : p ∈ (coordinateChart q).source) :
    coordinateMap F q =ᶠ[𝓝 (coordinateChart q p)] coordinateMap G q := by
  have ht : Tendsto (coordinateChart q).symm (𝓝 (coordinateChart q p)) (𝓝 p) := by
    simpa only [(coordinateChart q).left_inv hp] using
      ((coordinateChart q).continuousAt_symm ((coordinateChart q).map_source hp)).tendsto
  filter_upwards [hFG.comp_tendsto ht] with x hx
  change spaceCoordinates (F (coordinateInverse q x)) = spaceCoordinates (G (coordinateInverse q x))
  rw [← coordinateChart_symm_apply]
  exact congrArg spaceCoordinates hx
namespace FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation JetVelocityCoordinates SurfaceJetCoordinates SurfaceVelocityFamily.Loop
variable [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma planeRead_eventuallyEq_on_weight {F G : M → Space} {p : M}
    (hFG : F =ᶠ[𝓝 p] G) (i : A.centers) (hp : p ∈ tsupport (A.weight i))
    (houter : ∀ x ∈ tsupport (A.weight i), A.outer i =ᶠ[𝓝 x] (fun _ => 1)) :
    (spaceCoordinates ∘ A.vectorPlaneRead i F) =ᶠ[
      𝓝 (planeCoordinateIsometry (chart (i : M) p))]
        (spaceCoordinates ∘ A.vectorPlaneRead i G) := by
  have he := coordinateMap_eventuallyEq_at hFG (i : M)
    (by simpa [coordinateChart_source,chart] using A.weight_support i hp)
  have hpoint : coordinateChart (i : M) p = planeCoordinateIsometry (chart (i : M) p) := by
    rw [planeCoordinateIsometry_chart]
    rfl
  rw [hpoint] at he
  exact (A.vectorPlaneRead_eventually_coordinateMap F i houter hp).trans
    (he.trans (A.vectorPlaneRead_eventually_coordinateMap G i houter hp).symm)
end SmoothingAtlas
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem supported_primitive_geometry (data : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) (i : data.A.centers) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ (G V : M → Space), ContMDiff planeModel spaceModel ∞ G →
        ContMDiff planeModel spaceModel ∞ V → ∀ b : ℝ, 0 ≤ b → b < ρ →
      data.A.WeightedBound 1 2 b (G-F) →
      (∀ p ∈ tsupport (data.A.weight i),
        let H := primitiveNormalTriple (data.A.vectorChartRead i V) (chart (i : M) p)
        NormalFrame.gramDet (H 0) (H 1) ≠ 0 ∧ realNormalPart (H 0) (H 1) (H 2) ≠ 0) →
      (∀ p ∉ tsupport (data.A.weight i), V =ᶠ[𝓝 p] G) →
      (∀ p, Function.Injective (mfderiv planeModel spaceModel V p)) ∧
      (∀ p, ∃ v w : SmallModes.Base,
        realSecondForm (coordinateMap V p) v w (coordinateCenter p) ≠ 0) := by
  obtain ⟨ρ,hρ,hnear⟩ := data.uniform_C2_geometry hF
  refine ⟨ρ,hρ,?_⟩
  intro G V hG hV b hb hbρ hclose hnormal hexterior
  obtain ⟨hImm,hgood,_⟩ := hnear G hG b hb hbρ hclose
  apply data.A.geometry_of_chartwise_good hV data.outer_locally_one
  intro p
  by_cases hp : p ∈ tsupport (data.A.weight i)
  · obtain ⟨hD,hN⟩ := hnormal p hp
    have hh := good_phase_of_primitive_normal
      (spaceCoordinates.contDiff.comp (data.A.vectorPlaneRead_smooth i hV))
      (chart (i : M) p)
      (by rw [data.A.vectorChartRead_from_plane]; exact hD)
      (by rw [data.A.vectorChartRead_from_plane]; exact hN)
    exact ⟨i,hp,hh.1,dx,hh.2⟩
  · obtain ⟨j,hj⟩ : ∃ j : data.A.centers, data.A.weight j p ≠ 0 := by
      by_contra! hzero
      have hh := data.A.partition p
      simp only [hzero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] at hh
      norm_num at hh
    have hjp : p ∈ tsupport (data.A.weight j) := subset_tsupport _ hj
    have hx : planeCoordinateIsometry (chart (j : M) p) ∈
        (modeSupport (data.A.chartWeightCompact j) : Set SmallModes.Base) :=
      ⟨chart (j : M) p,⟨p,hjp,rfl⟩,rfl⟩
    have he := data.A.planeRead_eventuallyEq_on_weight (hexterior p hp) j hjp
      (data.outer_locally_one j)
    refine ⟨j,hjp,?_,(data.Q j).ξ 0,?_⟩
    · rw [he.fderiv_eq]
      exact hImm j _ hx
    · rw [(realSecondTensor_eventuallyEq he).eq_of_nhds]
      exact hgood j 0 _ hx
end MetricGoodPhaseData
end FiniteOrderSmoothing
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem exterior_read_C2_bound (j : A.centers)
    (houter : ∀ x ∈ tsupport (A.weight j), A.outer j =ᶠ[𝓝 x] (fun _ => 1)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ F G V W : M → Space,
      ContMDiff planeModel spaceModel ∞ F → ContMDiff planeModel spaceModel ∞ G →
      ContMDiff planeModel spaceModel ∞ V → ContMDiff planeModel spaceModel ∞ W →
      ∀ b c : ℝ, 0 ≤ b → 0 ≤ c →
      A.WeightedBound 1 2 b (G-F) → A.WeightedBound 1 2 c (W-V) →
      ∀ p ∈ tsupport (A.weight j), V =ᶠ[𝓝 p] G →
      ∀ m ≤ 2,
      ‖iteratedFDeriv ℝ m (spaceCoordinates ∘ A.vectorPlaneRead j (W-F))
        (planeCoordinateIsometry (chart (j : M) p))‖ ≤ D*(b+c) := by
  obtain ⟨D,hD,hd⟩ := A.vectorPlaneRead_bound (V := Space) j 2
  refine ⟨‖spaceCoordinates.toContinuousLinearMap‖*D,
    mul_nonneg (norm_nonneg _) hD,?_⟩
  intro F G V W hF hG hV hW b c hb hc hGF hWV p hp he m hm
  let H := (G-F)+(W-V)
  have hH : ContMDiff planeModel spaceModel ∞ H := (hG.sub hF).add (hW.sub hV)
  have hbound : A.WeightedBound 1 2 (b+c) H := by
    intro i
    change WeightedEstimates.WeightedBound univ 1 2 (b+c)
      (localize (i : M) (A.weight i) ((G-F)+(W-V)))
    rw [localize_add]
    exact WeightedEstimates.WeightedBound.add uniqueDiffOn_univ zero_le_one
      (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) (hG.sub hF)).contDiffOn
      (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) (hW.sub hV)).contDiffOn
      (hGF i) (hWV i)
  have hread := hd H 1 (b+c) zero_lt_one le_rfl (add_nonneg hb hc) hH hbound
  have hlinear := hread.linear uniqueDiffOn_univ zero_le_one
    (A.vectorPlaneRead_smooth j hH).contDiffOn spaceCoordinates.toContinuousLinearMap
  change WeightedEstimates.WeightedBound univ 1 2 _
    (spaceCoordinates ∘ A.vectorPlaneRead j H) at hlinear
  have he' : W-F =ᶠ[𝓝 p] H := by
    filter_upwards [he] with x hx
    dsimp [H]
    rw [hx]
    abel
  have hjet := (A.planeRead_eventuallyEq_on_weight he' j hp houter).iteratedFDeriv ℝ m
  rw [hjet.eq_of_nhds]
  simpa only [one_pow,one_mul,iteratedFDerivWithin_univ,mul_assoc] using
    hlinear m hm (planeCoordinateIsometry (chart (j : M) p)) (mem_univ _)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial RealModes SmallModes NormalFrame WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem exterior_projected_normal_close {F n : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hn : ContMDiff planeModel spaceModel ∞ n)
    (hunit : ∀ p, ‖n p‖ = 1)
    (hN : ∀ p v, inner ℝ (surfaceDifferential F p v) (n p) = 0)
    (hD : ∀ i p, p ∈ tsupport (A.weight i) →
      gramDet (coordDeriv dx (spaceCoordinates ∘ A.vectorPlaneRead i F)
        (planeCoordinateIsometry (chart (i : M) p)))
      (coordDeriv dy (spaceCoordinates ∘ A.vectorPlaneRead i F)
        (planeCoordinateIsometry (chart (i : M) p))) ≠ 0)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ G V W : M → Space,
      ContMDiff planeModel spaceModel ∞ G → ContMDiff planeModel spaceModel ∞ V →
      ContMDiff planeModel spaceModel ∞ W → ∀ b c : ℝ, 0 ≤ b → 0 ≤ c → b+c < ρ →
      A.WeightedBound 1 2 b (G-F) → A.WeightedBound 1 2 c (W-V) →
      ∀ p, V =ᶠ[𝓝 p] G →
      A.projectedNormalField W n p ≠ 0 ∧ ‖A.unitProjectedNormalField W n p-n p‖ < ε := by
  classical
  obtain ⟨δ,hδ,hnear⟩ := A.compact_atlas_projection_stability hF hn hunit hN hD hε
  choose D hD0 hbound using fun i => A.exterior_read_C2_bound i (houter i)
  obtain ⟨ρ,hρ,_,hle⟩ := finite_positive_threshold (fun i => δ/(D i+1))
    (fun i => div_pos hδ (by have := hD0 i; positivity))
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV hW b c hb hc hbc hGF hWV p he
  apply hnear W p
  intro i hi v hv
  have hp := subset_tsupport (A.weight i) hi
  have hd := hbound i F G V W hF hG hV hW b c hb hc hGF hWV p hp he 1 (by omega)
  rw [norm_iteratedFDeriv_one] at hd
  have hs : D i*(b+c) < δ := by
    have ht := (lt_div_iff₀ (by have := hD0 i; positivity : 0 < D i+1)).mp
      (hbc.trans_le (hle i))
    nlinarith
  have hnV : ‖v‖ ≤ 1 := by
    rcases hv with rfl | hv
    · simp [dx]
    · have hv' : v = dy := by simpa only [mem_singleton_iff] using hv
      subst v
      simp [dy]
  have hre : spaceCoordinates ∘ A.vectorPlaneRead i (W-F) =
      (spaceCoordinates ∘ A.vectorPlaneRead i W)-(spaceCoordinates ∘ A.vectorPlaneRead i F) := by
    rw [A.vectorPlaneRead_sub]
    funext y
    exact map_sub spaceCoordinates _ _
  rw [hre,fderiv_sub
    (spaceCoordinates.differentiableAt.comp _ ((A.vectorPlaneRead_smooth i hW).differentiable (by simp) _))
    (spaceCoordinates.differentiableAt.comp _ ((A.vectorPlaneRead_smooth i hF).differentiable (by simp) _))] at hd
  change ‖((fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i W) _)-
    (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) _)) v‖ < δ
  exact ((ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_left hnV (norm_nonneg _)).trans (by simpa only [mul_one] using hd))).trans_lt hs
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial RealModes SmallModes NormalFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma planeRead_gram_of_immersion {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (hI : ∀ p, Function.Injective (surfaceDifferential F p))
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (i : A.centers) {p : M} (hp : p ∈ tsupport (A.weight i)) :
    gramDet (coordDeriv dx (spaceCoordinates ∘ A.vectorPlaneRead i F)
      (planeCoordinateIsometry (chart (i : M) p)))
    (coordDeriv dy (spaceCoordinates ∘ A.vectorPlaneRead i F)
      (planeCoordinateIsometry (chart (i : M) p))) ≠ 0 := by
  have he := A.vectorPlaneRead_eventually_coordinateMap F i (houter i) hp
  change gramDet (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) _ dx)
    (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) _ dy) ≠ 0
  rw [he.fderiv_eq]
  apply gramDet_ne_zero_of_injective
  apply coordinateMap_injective_of_immersion hF hI (i : M)
  change planeCoordinateIsometry (chart (i : M) p) ∈ (coordinateChart (i : M)).target
  rw [planeCoordinateIsometry_chart]
  exact (coordinateChart (i : M)).map_source (A.weight_support i hp)
lemma planeWeight_gram_of_immersion {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (hI : ∀ p, Function.Injective (surfaceDifferential F p))
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (i : A.centers) {x : SmallModes.Base} (hx : x ∈ tsupport (A.planeWeight i)) :
    gramDet (coordDeriv dx (spaceCoordinates ∘ A.vectorPlaneRead i F) x)
      (coordDeriv dy (spaceCoordinates ∘ A.vectorPlaneRead i F) x) ≠ 0 := by
  have hh := (A.supportedPlaneWeight i).tsupport_subset hx
  rcases hh with ⟨q,hq,rfl⟩
  rcases hq with ⟨p,hp,rfl⟩
  exact A.planeRead_gram_of_immersion hF hI houter i hp
theorem exterior_preferred_normal {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (hI : ∀ p, Function.Injective (surfaceDifferential F p)) (n : PreferredNormal F)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ G V W : M → Space,
      ContMDiff planeModel spaceModel ∞ G → ContMDiff planeModel spaceModel ∞ V →
      ContMDiff planeModel spaceModel ∞ W →
      (∀ p, Function.Injective (surfaceDifferential W p)) →
      ∀ b c : ℝ, 0 ≤ b → 0 ≤ c → b+c < ρ →
      A.WeightedBound 1 2 b (G-F) → A.WeightedBound 1 2 c (W-V) →
      ∀ U : Set M, (∀ p ∈ U, V =ᶠ[𝓝 p] G) →
      ContMDiffOn planeModel spaceModel ∞ (A.unitProjectedNormalField W n.vector) U ∧
      (∀ p ∈ U, ‖A.unitProjectedNormalField W n.vector p‖ = 1) ∧
      (∀ p ∈ U, ∀ v : TangentSpace planeModel p,
        inner ℝ (surfaceDifferential W p v) (A.unitProjectedNormalField W n.vector p) = 0) ∧
      (∀ p ∈ U, ‖A.unitProjectedNormalField W n.vector p-n.vector p‖ < ε) := by
  obtain ⟨ρ,hρ,hclose⟩ := A.exterior_projected_normal_close hF n.smooth n.unit n.normal
    (fun i p hp => A.planeRead_gram_of_immersion hF hI houter i hp) houter hε
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV hW hWI b c hb hc hbc hGF hWV U hext
  have hc := fun p hp => hclose G V W hG hV hW b c hb hc hbc hGF hWV p (hext p hp)
  obtain ⟨hs,hu,hn⟩ := A.unitProjectedNormalField_properties hW n.smooth
    (fun i x hx => A.planeWeight_gram_of_immersion hW hWI houter i hx) (fun p hp => (hc p hp).1)
  exact ⟨hs,hu,hn,fun p hp => (hc p hp).2⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma vectorChartRead_comp_chart_of_outer (i : A.centers) (F : M → Space)
    {p : M} (hp : p ∈ (chart (i : M)).source)
    (houter : A.outer i =ᶠ[𝓝 p] fun _ => (1 : ℝ)) :
    F =ᶠ[𝓝 p] A.vectorChartRead i F ∘ chart (i : M) := by
  filter_upwards [(chart (i : M)).open_source.mem_nhds hp,houter] with q hq hone
  simp only [Function.comp_apply,vectorChartRead,localize,
    indicator_of_mem ((chart (i : M)).map_source hq),
    (chart (i : M)).left_inv hq,hone,one_pow,one_smul]
lemma vectorChartRead_differential_of_outer (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    {p : M} (hp : p ∈ (chart (i : M)).source)
    (houter : A.outer i =ᶠ[𝓝 p] fun _ => (1 : ℝ)) :
    surfaceDifferential F p = (fderiv ℝ (A.vectorChartRead i F) (chart (i : M) p)).comp
      (surfaceDifferential (chart (i : M)) p) := by
  have hc := ((chart_smooth (i : M)) p hp).contMDiffAt
    ((chart (i : M)).open_source.mem_nhds hp)
  have he := A.vectorChartRead_comp_chart_of_outer i F hp houter
  unfold surfaceDifferential
  rw [he.mfderiv_eq,mfderiv_comp p
    ((A.vectorChartRead_smooth i hF).differentiable (by simp) _).mdifferentiableAt
    (hc.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
  rfl
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame
lemma dot_gt_neg_one_of_ne_antipode {u v : Vec}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hne : u ≠ -v) : -1 < u ⬝ᵥ v := by
  have hsum : u+v ≠ 0 := by
    intro hz
    exact hne (eq_neg_of_add_eq_zero_left hz)
  have hp := dot_self_pos hsum
  simp only [add_dotProduct,dotProduct_add,hu,hv,dotProduct_comm v u] at hp
  linarith
lemma first_pairing_pos {u v w : Vec} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hu : 0 < w ⬝ᵥ u) (hv : 0 < w ⬝ᵥ v) :
    0 < w ⬝ᵥ first u v t := by
  have hp : 0 < w ⬝ᵥ blend u v t := by
    simp only [blend,dotProduct_add,dotProduct_smul,smul_eq_mul]
    by_cases ht0 : t = 0
    · simpa only [ht0,sub_zero,one_mul,zero_mul,add_zero] using hu
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht.2) hu.le) (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hv)
  have hn : blend u v t ≠ 0 := by
    intro hz
    rw [hz,dotProduct_zero] at hp
    exact lt_irrefl 0 hp
  change 0 < w ⬝ᵥ normalize (blend u v t)
  rw [normalize,dotProduct_smul]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (dot_self_pos hn))) hp
theorem normal_interpolation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {u v : E → Vec} {t : E → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) (ht : ContDiffOn ℝ ∞ t U)
    (hu1 : ∀ x ∈ U, u x ⬝ᵥ u x = 1) (hv1 : ∀ x ∈ U, v x ⬝ᵥ v x = 1)
    (hne : ∀ x ∈ U, u x ≠ -v x) (htr : ∀ x ∈ U, t x ∈ Icc (0 : ℝ) 1) :
    let n := fun x => first (u x) (v x) (t x)
    ContDiffOn ℝ ∞ n U ∧ (∀ x ∈ U, n x ⬝ᵥ n x = 1) ∧
      (∀ x ∈ U, t x = 0 → n x = u x) ∧
      (∀ x ∈ U, t x = 1 → n x = v x) ∧
      (∀ x ∈ U, ∀ w : Vec, w ⬝ᵥ u x = 0 → w ⬝ᵥ v x = 0 → w ⬝ᵥ n x = 0) ∧
      (∀ x ∈ U, ∀ w : Vec, 0 < w ⬝ᵥ u x → 0 < w ⬝ᵥ v x → 0 < w ⬝ᵥ n x) := by
  dsimp only
  have hdot (x : E) (hx : x ∈ U) : -1 < u x ⬝ᵥ v x :=
    dot_gt_neg_one_of_ne_antipode (hu1 x hx) (hv1 x hx) (hne x hx)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact (first_smoothAt (hu.contDiffAt (hU.mem_nhds hx))
      (hv.contDiffAt (hU.mem_nhds hx)) (ht.contDiffAt (hU.mem_nhds hx))
      (hu1 x hx) (hv1 x hx) (hdot x hx) (htr x hx)).contDiffWithinAt
  · intro x hx
    exact first_unit (hu1 x hx) (hv1 x hx) (hdot x hx) (htr x hx)
  · intro x hx hzero
    rw [hzero,first_zero (hu1 x hx)]
  · intro x hx hone
    rw [hone,first_one (hv1 x hx)]
  · intro x _ w hwu hwv
    exact first_perp hwu hwv _
  · intro x hx w hwu hwv
    exact first_pairing_pos (htr x hx) hwu hwv
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set Manifold Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma first_contMDiffAt {a b : M → Vec} {t : M → ℝ} {p : M}
    (ha : ContMDiffAt planeModel 𝓘(ℝ,Vec) ∞ a p)
    (hb : ContMDiffAt planeModel 𝓘(ℝ,Vec) ∞ b p)
    (ht : ContMDiffAt planeModel 𝓘(ℝ) ∞ t p)
    (ha1 : a p ⬝ᵥ a p = 1) (hb1 : b p ⬝ᵥ b p = 1)
    (hne : a p ≠ -b p) (htr : t p ∈ Icc (0 : ℝ) 1) :
    ContMDiffAt planeModel 𝓘(ℝ,Vec) ∞ (fun x => first (a x) (b x) (t x)) p := by
  let H : Vec × (Vec × ℝ) → Vec := fun x => first x.1 x.2.1 x.2.2
  have hH : ContDiffAt ℝ ∞ H (a p,b p,t p) :=
    first_smoothAt contDiffAt_fst (contDiffAt_snd.fst) (contDiffAt_snd.snd)
      ha1 hb1 (dot_gt_neg_one_of_ne_antipode ha1 hb1 hne) htr
  have hm : ContMDiffAt 𝓘(ℝ,Vec × (Vec × ℝ)) 𝓘(ℝ,Vec) ∞ H (a p,b p,t p) :=
    hH.contMDiffAt
  have hout := hm.comp (g := H) p (ha.prodMk_space (hb.prodMk_space ht))
  exact hout
theorem normal_collar_gluing {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    {a b : M → Vec} {chi : M → ℝ}
    (ha : ContMDiffOn planeModel 𝓘(ℝ,Vec) ∞ a U)
    (hb : ContMDiffOn planeModel 𝓘(ℝ,Vec) ∞ b V)
    (hchi : ContMDiff planeModel 𝓘(ℝ) ∞ chi)
    (hchiu : tsupport chi ⊆ U) (hchiv : tsupport (fun x => 1-chi x) ⊆ V)
    (hchi01 : ∀ x, chi x ∈ Icc (0 : ℝ) 1)
    (ha1 : ∀ x ∈ U, a x ⬝ᵥ a x = 1) (hb1 : ∀ x ∈ V, b x ⬝ᵥ b x = 1)
    (hne : ∀ x ∈ U ∩ V, b x ≠ -a x) :
    let g := fun x => first (b x) (a x) (chi x)
    ContMDiff planeModel 𝓘(ℝ,Vec) ∞ g ∧ (∀ x, g x ⬝ᵥ g x = 1) ∧
      (∀ x, chi x = 1 → g x = a x) ∧ (∀ x, chi x = 0 → g x = b x) ∧
      (∀ x (w : Vec), (x ∈ U → w ⬝ᵥ a x = 0) →
        (x ∈ V → w ⬝ᵥ b x = 0) → w ⬝ᵥ g x = 0) ∧
      (∀ x (w : Vec), (x ∈ U → 0 < w ⬝ᵥ a x) →
        (x ∈ V → 0 < w ⬝ᵥ b x) → 0 < w ⬝ᵥ g x) := by
  dsimp only
  have ha_mem (x : M) (hx : chi x ≠ 0) : x ∈ U :=
    hchiu (subset_tsupport chi hx)
  have hb_mem (x : M) (hx : chi x ≠ 1) : x ∈ V := by
    apply hchiv
    apply subset_tsupport
    change 1-chi x ≠ 0
    exact sub_ne_zero.mpr (Ne.symm hx)
  have ha_eq (x : M) (hx : chi x = 1) : first (b x) (a x) (chi x) = a x := by
    rw [hx,first_one (ha1 x (ha_mem x (by simpa only [hx] using one_ne_zero)))]
  have hb_eq (x : M) (hx : chi x = 0) : first (b x) (a x) (chi x) = b x := by
    rw [hx,first_zero (hb1 x (hb_mem x (by simpa only [hx] using zero_ne_one)))]
  refine ⟨?_,?_,ha_eq,hb_eq,?_,?_⟩
  · intro x
    by_cases hxU : x ∈ U
    · by_cases hxV : x ∈ V
      · exact first_contMDiffAt (hb.contMDiffAt (hV.mem_nhds hxV))
          (ha.contMDiffAt (hU.mem_nhds hxU)) (hchi x) (hb1 x hxV) (ha1 x hxU)
          (hne x ⟨hxU,hxV⟩) (hchi01 x)
      · have hz : (fun y => 1-chi y) =ᶠ[𝓝 x] 0 :=
          notMem_tsupport_iff_eventuallyEq.mp (fun hs => hxV (hchiv hs))
        apply (ha.contMDiffAt (hU.mem_nhds hxU)).congr_of_eventuallyEq
        filter_upwards [hz] with y hy
        exact ha_eq y (sub_eq_zero.mp hy).symm
    · have hz : chi =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun hs => hxU (hchiu hs))
      have hxV : x ∈ V := hb_mem x (by rw [hz.eq_of_nhds]; exact zero_ne_one)
      apply (hb.contMDiffAt (hV.mem_nhds hxV)).congr_of_eventuallyEq
      filter_upwards [hz] with y hy
      exact hb_eq y hy
  · intro x
    by_cases h0 : chi x = 0
    · rw [hb_eq x h0]; exact hb1 x (hb_mem x (by rw [h0]; exact zero_ne_one))
    by_cases h1 : chi x = 1
    · rw [ha_eq x h1]; exact ha1 x (ha_mem x h0)
    exact first_unit (hb1 x (hb_mem x h1)) (ha1 x (ha_mem x h0))
      (dot_gt_neg_one_of_ne_antipode (hb1 x (hb_mem x h1)) (ha1 x (ha_mem x h0))
        (hne x ⟨ha_mem x h0,hb_mem x h1⟩)) (hchi01 x)
  · intro x w hwa hwb
    by_cases h0 : chi x = 0
    · rw [hb_eq x h0]; exact hwb (hb_mem x (by rw [h0]; exact zero_ne_one))
    by_cases h1 : chi x = 1
    · rw [ha_eq x h1]; exact hwa (ha_mem x h0)
    exact first_perp (hwb (hb_mem x h1)) (hwa (ha_mem x h0)) _
  · intro x w hwa hwb
    by_cases h0 : chi x = 0
    · rw [hb_eq x h0]; exact hwb (hb_mem x (by rw [h0]; exact zero_ne_one))
    by_cases h1 : chi x = 1
    · rw [ha_eq x h1]; exact hwa (ha_mem x h0)
    exact first_pairing_pos (hchi01 x) (hwb (hb_mem x h1)) (hwa (ha_mem x h0))
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set Manifold Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4
open RealModes VelocityFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma coordinate_dot_self_of_unit {v : Space} (hv : ‖v‖ = 1) :
    spaceCoordinates v ⬝ᵥ spaceCoordinates v = 1 := by
  rw [spaceCoordinates_dot,real_inner_self_eq_norm_sq,hv]
  norm_num
lemma norm_coordinate_inverse_of_dot_self {v : NormalFrame.Vec} (hv : v ⬝ᵥ v = 1) :
    ‖spaceCoordinates.symm v‖ = 1 := by
  have he : ‖spaceCoordinates.symm v‖^2 = (1 : ℝ)^2 := by
    rw [← real_inner_self_eq_norm_sq,← spaceCoordinates_dot,
      ContinuousLinearEquiv.apply_symm_apply,hv,one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp he
theorem preferredNormal_collar {F a b : M → Space} {U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V)
    (ha : ContMDiffOn planeModel spaceModel ∞ a U)
    (hb : ContMDiffOn planeModel spaceModel ∞ b V)
    (ha1 : ∀ p ∈ U, ‖a p‖ = 1) (hb1 : ∀ p ∈ V, ‖b p‖ = 1)
    (haN : ∀ p ∈ U, ∀ v : TangentSpace planeModel p,
      inner ℝ (surfaceDifferential F p v) (a p) = 0)
    (hbN : ∀ p ∈ V, ∀ v : TangentSpace planeModel p,
      inner ℝ (surfaceDifferential F p v) (b p) = 0)
    (hne : ∀ p ∈ U ∩ V, b p ≠ -a p)
    {chi : M → ℝ} (hchi : ContMDiff planeModel 𝓘(ℝ) ∞ chi)
    (hchiu : tsupport chi ⊆ U) (hchiv : tsupport (fun p => 1-chi p) ⊆ V)
    (hchi01 : ∀ p, chi p ∈ Icc (0 : ℝ) 1) :
    ∃ N : PreferredNormal F,
      (∀ p, chi p = 1 → N.vector p = a p) ∧
      (∀ p, chi p = 0 → N.vector p = b p) ∧
      (∀ p (w : Space), (p ∈ U → 0 < inner ℝ w (a p)) →
        (p ∈ V → 0 < inner ℝ w (b p)) → 0 < inner ℝ w (N.vector p)) := by
  let ac := spaceCoordinates ∘ a
  let bc := spaceCoordinates ∘ b
  have hac : ContMDiffOn planeModel 𝓘(ℝ,NormalFrame.Vec) ∞ ac U :=
    spaceCoordinates.contDiff.contMDiff.comp_contMDiffOn ha
  have hbc : ContMDiffOn planeModel 𝓘(ℝ,NormalFrame.Vec) ∞ bc V :=
    spaceCoordinates.contDiff.contMDiff.comp_contMDiffOn hb
  have hne' : ∀ p ∈ U ∩ V, bc p ≠ -ac p := by
    intro p hp hh
    apply hne p hp
    apply spaceCoordinates.injective
    simpa only [ac,bc,Function.comp_apply,map_neg] using hh
  obtain ⟨hsmooth,hunit,h1,h0,hperp,hpos⟩ := normal_collar_gluing hU hV hac hbc hchi hchiu hchiv
    hchi01 (fun p hp => coordinate_dot_self_of_unit (ha1 p hp))
    (fun p hp => coordinate_dot_self_of_unit (hb1 p hp)) hne'
  let n : M → Space := fun p => spaceCoordinates.symm (first (bc p) (ac p) (chi p))
  let hn : PreferredNormal F := {
    vector := n
    smooth := spaceCoordinates.symm.contDiff.contMDiff.comp hsmooth
    unit := fun p => norm_coordinate_inverse_of_dot_self (hunit p)
    normal := by
      intro p v
      change inner ℝ (surfaceDifferential F p v) (n p) = 0
      rw [← spaceCoordinates_dot]
      change spaceCoordinates (surfaceDifferential F p v) ⬝ᵥ first (bc p) (ac p) (chi p) = 0
      apply hperp
      · intro hp
        exact (spaceCoordinates_dot _ _).trans (haN p hp v)
      · intro hp
        exact (spaceCoordinates_dot _ _).trans (hbN p hp v)
  }
  refine ⟨hn,?_,?_,?_⟩
  · intro p hp
    change spaceCoordinates.symm (first (bc p) (ac p) (chi p)) = a p
    exact (congrArg spaceCoordinates.symm (h1 p hp)).trans
      (spaceCoordinates.symm_apply_apply (a p))
  · intro p hp
    change spaceCoordinates.symm (first (bc p) (ac p) (chi p)) = b p
    exact (congrArg spaceCoordinates.symm (h0 p hp)).trans
      (spaceCoordinates.symm_apply_apply (b p))
  · intro p w hwa hwb
    change inner ℝ w (n p) > 0
    rw [← spaceCoordinates_dot]
    change 0 < spaceCoordinates w ⬝ᵥ first (bc p) (ac p) (chi p)
    apply hpos
    · intro hp
      simpa only [ac,Function.comp_apply,spaceCoordinates_dot] using hwa hp
    · intro hp
      simpa only [bc,Function.comp_apply,spaceCoordinates_dot] using hwb hp
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates RealModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma phase_chart_normal_at_weight (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {p : M} (hp : p ∈ tsupport (A.weight i))
    (hx : chart (i : M) p ∈ e.source) (n : NormalFrame.Vec)
    (hn : ∀ v : SmallModes.Base,
      SmallModes.coordDeriv v (A.phaseRealChartMap i e.symm F)
        (baseEquiv (e (chart (i : M) p))) ⬝ᵥ n = 0)
    (v : TangentSpace planeModel p) :
    inner ℝ (surfaceDifferential F p v) (spaceCoordinates.symm n) = 0 := by
  let x := chart (i : M) p
  let H : JetPolynomial.Base → JetPolynomial.Space :=
    (spaceCoordinates ∘ A.vectorChartRead i F) ∘ e.symm
  have hH : ContDiff ℝ ∞ H :=
    (spaceCoordinates.contDiff.comp (A.vectorChartRead_smooth i hF)).comp hi
  have hHnormal (u : JetPolynomial.Base) : fderiv ℝ H (e x) u ⬝ᵥ n = 0 := by
    have hh := hn (baseEquiv u)
    change fderiv ℝ (H ∘ baseEquiv.symm) (baseEquiv (e x)) (baseEquiv u) ⬝ᵥ n = 0 at hh
    rw [fderiv_comp _ (hH.differentiable (by simp) _) baseEquiv.symm.differentiableAt,
      baseEquiv.symm.fderiv,ContinuousLinearMap.comp_apply] at hh
    simpa only [baseEquiv.symm_apply_apply,ContinuousLinearEquiv.coe_coe] using hh
  have hrel : H ∘ e =ᶠ[𝓝 x] spaceCoordinates ∘ A.vectorChartRead i F := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    simp only [H,Function.comp_apply,e.left_inv hy]
  have hd := hrel.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (hH.differentiable (by simp) _) (he.differentiable (by simp) _)] at hd
  have hd' := fderiv_comp x spaceCoordinates.differentiableAt
    ((A.vectorChartRead_smooth i hF).differentiable (by simp) _)
  rw [spaceCoordinates.fderiv] at hd'
  have hnormal (u : JetPolynomial.Base) :
      spaceCoordinates (fderiv ℝ (A.vectorChartRead i F) x u) ⬝ᵥ n = 0 := by
    have hh := hHnormal (fderiv ℝ e x u)
    have hh' := congrArg (fun L : JetPolynomial.Base →L[ℝ] JetPolynomial.Space => L u) hd
    rw [hd'] at hh'
    change fderiv ℝ H (e x) (fderiv ℝ e x u) =
      spaceCoordinates (fderiv ℝ (A.vectorChartRead i F) x u) at hh'
    rw [← hh']
    exact hh
  rw [← spaceCoordinates_dot,spaceCoordinates.apply_symm_apply,
    A.vectorChartRead_differential i hF hp]
  exact hnormal (surfaceDifferential (chart (i : M)) p v)
lemma phase_chart_normal_of_outer (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {p : M} (hp : p ∈ (chart (i : M)).source)
    (houter : A.outer i =ᶠ[𝓝 p] fun _ => (1 : ℝ))
    (hx : chart (i : M) p ∈ e.source) (n : NormalFrame.Vec)
    (hn : ∀ v : SmallModes.Base,
      SmallModes.coordDeriv v (A.phaseRealChartMap i e.symm F)
        (baseEquiv (e (chart (i : M) p))) ⬝ᵥ n = 0)
    (v : TangentSpace planeModel p) :
    inner ℝ (surfaceDifferential F p v) (spaceCoordinates.symm n) = 0 := by
  let x := chart (i : M) p
  let H : JetPolynomial.Base → JetPolynomial.Space :=
    (spaceCoordinates ∘ A.vectorChartRead i F) ∘ e.symm
  have hH : ContDiff ℝ ∞ H :=
    (spaceCoordinates.contDiff.comp (A.vectorChartRead_smooth i hF)).comp hi
  have hHnormal (u : JetPolynomial.Base) : fderiv ℝ H (e x) u ⬝ᵥ n = 0 := by
    have hh := hn (baseEquiv u)
    change fderiv ℝ (H ∘ baseEquiv.symm) (baseEquiv (e x)) (baseEquiv u) ⬝ᵥ n = 0 at hh
    rw [fderiv_comp _ (hH.differentiable (by simp) _) baseEquiv.symm.differentiableAt,
      baseEquiv.symm.fderiv,ContinuousLinearMap.comp_apply] at hh
    simpa only [baseEquiv.symm_apply_apply,ContinuousLinearEquiv.coe_coe] using hh
  have hrel : H ∘ e =ᶠ[𝓝 x] spaceCoordinates ∘ A.vectorChartRead i F := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    simp only [H,Function.comp_apply,e.left_inv hy]
  have hd := hrel.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (hH.differentiable (by simp) _) (he.differentiable (by simp) _)] at hd
  have hd' := fderiv_comp x spaceCoordinates.differentiableAt
    ((A.vectorChartRead_smooth i hF).differentiable (by simp) _)
  rw [spaceCoordinates.fderiv] at hd'
  have hnormal (u : JetPolynomial.Base) :
      spaceCoordinates (fderiv ℝ (A.vectorChartRead i F) x u) ⬝ᵥ n = 0 := by
    have hh := hHnormal (fderiv ℝ e x u)
    have hh' := congrArg (fun L : JetPolynomial.Base →L[ℝ] JetPolynomial.Space => L u) hd
    rw [hd'] at hh'
    change fderiv ℝ H (e x) (fderiv ℝ e x u) =
      spaceCoordinates (fderiv ℝ (A.vectorChartRead i F) x u) at hh'
    rw [← hh']
    exact hh
  rw [← spaceCoordinates_dot,spaceCoordinates.apply_symm_apply,
    A.vectorChartRead_differential_of_outer i hF hp houter]
  exact hnormal (surfaceDifferential (chart (i : M)) p v)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates RealModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def phaseNormalLift (i : A.centers) (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (n : SmallModes.Base → NormalFrame.Vec) : M → Space :=
  fun p => spaceCoordinates.symm (n (baseEquiv (e (chart (i : M) p))))
theorem phaseNormalLift_properties (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {U : Set SmallModes.Base} {W : Set M} {n : SmallModes.Base → NormalFrame.Vec}
    (hn : ContDiffOn ℝ ∞ n U) (hnunit : ∀ x ∈ U, n x ⬝ᵥ n x = 1)
    (hnnormal : ∀ x ∈ U, ∀ v : SmallModes.Base,
      SmallModes.coordDeriv v (A.phaseRealChartMap i e.symm F) x ⬝ᵥ n x = 0)
    (hW : W ⊆ (chart (i : M)).source)
    (hWe : MapsTo (chart (i : M)) W e.source)
    (hWU : MapsTo (fun p => baseEquiv (e (chart (i : M) p))) W U)
    (houter : ∀ p ∈ W, A.outer i =ᶠ[𝓝 p] fun _ => (1 : ℝ)) :
    ContMDiffOn planeModel spaceModel ∞ (A.phaseNormalLift i e n) W ∧
      (∀ p ∈ W, ‖A.phaseNormalLift i e n p‖ = 1) ∧
      ∀ p ∈ W, ∀ v : TangentSpace planeModel p,
        inner ℝ (surfaceDifferential F p v) (A.phaseNormalLift i e n p) = 0 := by
  have hcoord : ContMDiffOn planeModel 𝓘(ℝ,SmallModes.Base) ∞
      (fun p => baseEquiv (e (chart (i : M) p))) W :=
    (baseEquiv.contDiff.comp he).contMDiff.comp_contMDiffOn ((chart_smooth (i : M)).mono hW)
  have hlift := spaceCoordinates.symm.contDiff.contMDiff.comp_contMDiffOn
    (hn.contMDiffOn.comp hcoord hWU)
  refine ⟨hlift,?_,?_⟩
  · intro p hp
    exact norm_coordinate_inverse_of_dot_self (hnunit _ (hWU hp))
  · intro p hp v
    exact A.phase_chart_normal_of_outer i hF e he hi (hW hp) (houter p hp) (hWe hp)
      (n (baseEquiv (e (chart (i : M) p)))) (hnnormal _ (hWU hp)) v
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma phaseNormalLift_coordinates (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (ν : SmallModes.Base → NormalFrame.Vec) (p : M) :
    spaceCoordinates (A.phaseNormalLift i e ν p) = ν (baseEquiv (e (chart (i : M) p))) :=
  spaceCoordinates.apply_symm_apply _
theorem phase_normal_neighborhood (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {U₀ : Set SmallModes.Base} (hU₀ : IsOpen U₀) {ν : SmallModes.Base → NormalFrame.Vec}
    (hν : ContDiffOn ℝ ∞ ν U₀) (hunit : ∀ x ∈ U₀, ν x ⬝ᵥ ν x = 1)
    (hnormal : ∀ x ∈ U₀, ∀ v : SmallModes.Base,
      SmallModes.coordDeriv v (A.phaseRealChartMap i e.symm F) x ⬝ᵥ ν x = 0)
    {K : Set M}
    (hKs : K ⊆ (chart (i : M)).source)
    (hKe : MapsTo (chart (i : M)) K e.source)
    (hKU : MapsTo (fun p => baseEquiv (e (chart (i : M) p))) K U₀)
    (hKw : ∀ p ∈ K, A.weight i p ≠ 0) :
    ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧ U ⊆ (chart (i : M)).source ∧
      MapsTo (chart (i : M)) U e.source ∧
      MapsTo (fun p => baseEquiv (e (chart (i : M) p))) U U₀ ∧
      ContMDiffOn planeModel spaceModel ∞ (A.phaseNormalLift i e ν) U ∧
      (∀ p ∈ U, ‖A.phaseNormalLift i e ν p‖ = 1) ∧
      ∀ p ∈ U, ∀ v : TangentSpace planeModel p,
        inner ℝ (surfaceDifferential F p v) (A.phaseNormalLift i e ν p) = 0 := by
  let V := e.source ∩ (fun x => baseEquiv (e x)) ⁻¹' U₀
  have hV : IsOpen V := e.open_source.inter
    (hU₀.preimage (baseEquiv.continuous.comp he.continuous))
  let U := ((chart (i : M)).source ∩ (chart (i : M)) ⁻¹' V) ∩ {p | A.weight i p ≠ 0}
  have hU : IsOpen U := ((chart (i : M)).isOpen_inter_preimage hV).inter
    (isOpen_ne.preimage (A.weight_smooth i).continuous)
  have hKU' : K ⊆ U := fun p hp => ⟨⟨hKs hp,⟨hKe hp,hKU hp⟩⟩,hKw p hp⟩
  have hUs : U ⊆ (chart (i : M)).source := fun _ hp => hp.1.1
  have hUe : MapsTo (chart (i : M)) U e.source := fun _ hp => hp.1.2.1
  have hUU : MapsTo (fun p => baseEquiv (e (chart (i : M) p))) U U₀ := fun _ hp => hp.1.2.2
  obtain ⟨hs,hu,hn⟩ := A.phaseNormalLift_properties i hF e he hi hν hunit hnormal hUs hUe hUU
    (fun p hp => A.outer_eventually_one_of_weight_ne_zero i hp.2)
  exact ⟨U,hU,hKU',hUs,hUe,hUU,hs,hu,hn⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M]
theorem smooth_cover_cutoff {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) :
    ∃ χ : M → ℝ, ContMDiff planeModel 𝓘(ℝ) ∞ χ ∧
      tsupport χ ⊆ U ∧ tsupport (fun p => 1-χ p) ⊆ V ∧
      ∀ p, χ p ∈ Icc (0 : ℝ) 1 := by
  have hd : Disjoint Uᶜ Vᶜ := by
    apply disjoint_left.mpr
    intro p hpU hpV
    have hp : p ∈ U ∪ V := by rw [hcover]; trivial
    exact hp.elim hpU hpV
  obtain ⟨χ,hzero,hone,hrange⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    planeModel hU.isClosed_compl hV.isClosed_compl hd (n := (⊤ : ℕ∞))
  refine ⟨χ,χ.contMDiff,?_,?_,hrange⟩
  · intro p hp
    by_contra hnot
    have hz : (χ : M → ℝ) =ᶠ[𝓝 p] 0 := hzero.filter_mono (nhds_le_nhdsSet hnot)
    exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hp
  · intro p hp
    by_contra hnot
    have ho := hone.filter_mono (nhds_le_nhdsSet hnot)
    have hz : (fun q => 1-χ q) =ᶠ[𝓝 p] (0 : M → ℝ) := by
      filter_upwards [ho] with q hq
      simp only [hq,sub_self,Pi.zero_apply]
    exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hp
end ClosedSurfaceR4
end
end

section
noncomputable section
namespace ClosedSurfaceR4.GeometryPreservation
public def frameXX (S D N L k : ℝ) : ℝ × ℝ := ((k+D^2+N^2)/S,L)
public def frameXY (D N : ℝ) : ℝ × ℝ := (D,N)
public def frameYY (S : ℝ) : ℝ × ℝ := (S,0)
public def pureComponents (S D N L k b c : ℝ) : ℝ × ℝ :=
  b^2 • frameXX S D N L k + (2*b*c) • frameXY D N + c^2 • frameYY S
public def slopePure (S D N L k t : ℝ) : ℝ × ℝ :=
  ((N^2+k+(D+S*t)^2)/S,L+2*N*t)
public def slopeMixed (S D N L k t u : ℝ) : ℝ × ℝ :=
  ((N^2+k+(D+S*t)*(D+S*u))/S,L+N*(t+u))
lemma frame_gauss {S D N L k : ℝ} (hS : S ≠ 0) :
    (frameXX S D N L k).1*S-((frameXY D N).1^2+(frameXY D N).2^2) = k := by
  dsimp [frameXX,frameXY]
  field_simp; ring
lemma pure_first_identity {S D N L k b c : ℝ} (hS : S ≠ 0) :
    S*(pureComponents S D N L k b c).1 = (D*b+S*c)^2+(k+N^2)*b^2 := by
  dsimp [pureComponents,frameXX,frameXY,frameYY]
  field_simp; ring
lemma pure_second_identity (S D N L k b c : ℝ) :
    (pureComponents S D N L k b c).2 = L*b^2+2*N*b*c := by
  simp only [pureComponents,frameXX,frameXY,frameYY,Prod.snd_add,
    Prod.smul_snd,smul_eq_mul]
  ring
lemma pure_unit_slope {S D N L k t : ℝ} (hS : S ≠ 0) :
    pureComponents S D N L k 1 t = slopePure S D N L k t := by
  ext <;> dsimp [pureComponents,frameXX,frameXY,frameYY,slopePure] <;> field_simp <;> ring
lemma mixed_sub_left {S D N L k t u : ℝ} (hS : S ≠ 0) :
    slopeMixed S D N L k t u-slopePure S D N L k t =
      (u-t) • (D+S*t,N) := by
  ext <;> dsimp [slopeMixed,slopePure] <;> field_simp <;> ring
lemma mixed_sub_right {S D N L k t u : ℝ} (hS : S ≠ 0) :
    slopeMixed S D N L k t u-slopePure S D N L k u =
      (t-u) • (D+S*u,N) := by
  ext <;> dsimp [slopeMixed,slopePure] <;> field_simp <;> ring
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
namespace ClosedSurfaceR4.GeometryPreservation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma mixed_projection_lower {P Z : E} (hP : P ≠ 0) :
    ‖P‖-‖Z-P‖ ≤ inner ℝ Z (‖P‖⁻¹ • P) := by
  have hp : 0 < ‖P‖ := norm_pos_iff.mpr hP
  have hi : -‖Z-P‖*‖P‖ ≤ inner ℝ (Z-P) P := by
    have h := (neg_abs_le (inner ℝ (Z-P) P)).trans' (neg_le_neg (abs_real_inner_le_norm (Z-P) P))
    simpa only [neg_mul] using h
  have he : inner ℝ Z P = inner ℝ (Z-P) P+‖P‖^2 := by
    rw [inner_sub_left,real_inner_self_eq_norm_sq]
    ring
  rw [real_inner_smul_right,he]
  calc
    ‖P‖-‖Z-P‖ = (‖P‖^2-‖Z-P‖*‖P‖)/‖P‖ := by field_simp
    _ ≤ (inner ℝ (Z-P) P+‖P‖^2)/‖P‖ :=
      div_le_div_of_nonneg_right (by linarith) hp.le
    _ = ‖P‖⁻¹*(inner ℝ (Z-P) P+‖P‖^2) := by ring
public def frameVector (n m : E) (v : ℝ × ℝ) : E := v.1 • n+v.2 • m
lemma frameVector_sub (n m : E) (v w : ℝ × ℝ) :
    frameVector n m (v-w) = frameVector n m v-frameVector n m w := by
  simp only [frameVector,Prod.fst_sub,Prod.snd_sub,sub_smul]
  abel
lemma frameVector_smul (n m : E) (a : ℝ) (v : ℝ × ℝ) :
    frameVector n m (a • v) = a • frameVector n m v := by
  simp only [frameVector,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_add,smul_smul]
lemma frameVector_norm_le {n m : E} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (v : ℝ × ℝ) :
    ‖frameVector n m v‖ ≤ |v.1|+|v.2| := by
  simpa only [frameVector,norm_smul,Real.norm_eq_abs,hn,hm,mul_one] using
    norm_add_le (v.1 • n) (v.2 • m)
lemma frameVector_inner_first {n m : E} (hn : ‖n‖ = 1) (hmn : inner ℝ m n = 0)
    (v : ℝ × ℝ) : inner ℝ (frameVector n m v) n = v.1 := by
  simp only [frameVector,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    hn,one_pow,hmn,mul_one,mul_zero,add_zero]
theorem crossing_projection_lower {n m : E} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (hmn : inner ℝ m n = 0) {S D N L k t u : ℝ} (hS : S ≠ 0)
    (hp : 0 < (slopePure S D N L k t).1) :
    (slopePure S D N L k t).1-|u-t| *(|D+S*t|+|N|) ≤
      inner ℝ (frameVector n m (slopeMixed S D N L k t u))
        (‖frameVector n m (slopePure S D N L k t)‖⁻¹ •
          frameVector n m (slopePure S D N L k t)) := by
  let P := frameVector n m (slopePure S D N L k t)
  let Z := frameVector n m (slopeMixed S D N L k t u)
  have hip : inner ℝ P n = (slopePure S D N L k t).1 := frameVector_inner_first hn hmn _
  have hP : P ≠ 0 := by
    intro h
    rw [h,inner_zero_left] at hip
    linarith
  have hPn : (slopePure S D N L k t).1 ≤ ‖P‖ := by
    rw [← hip]
    simpa only [hn,mul_one] using real_inner_le_norm P n
  have he : Z-P = (u-t) • frameVector n m (D+S*t,N) := by
    change frameVector n m (slopeMixed S D N L k t u)-
      frameVector n m (slopePure S D N L k t) = _
    rw [← frameVector_sub,mixed_sub_left hS,frameVector_smul]
  have hdiff : ‖Z-P‖ ≤ |u-t| *(|D+S*t|+|N|) := by
    rw [he,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (frameVector_norm_le hn hm _) (abs_nonneg _)
  exact (sub_le_sub hPn hdiff).trans (mixed_projection_lower hP)
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
namespace ClosedSurfaceR4.GeometryPreservation
lemma crossing_first_lower {S D N L k t sLo sHi K : ℝ}
    (hmin : 0 < sLo) (hSmin : sLo ≤ S) (hSmax : S ≤ sHi) (hK : 0 ≤ K) (hk : -K ≤ k) :
    N^2/sHi-K/sLo ≤ (slopePure S D N L k t).1 := by
  have hS : 0 < S := hmin.trans_le hSmin
  have hN := div_le_div_of_nonneg_left (sq_nonneg N) hS hSmax
  have hK' := div_le_div_of_nonneg_left hK hmin hSmin
  have hk' := div_le_div_of_nonneg_right hk hS.le
  have hsquare := div_nonneg (sq_nonneg (D+S*t)) hS.le
  change _ ≤ (N^2+k+(D+S*t)^2)/S
  rw [add_div,add_div]
  rw [neg_div] at hk'
  linarith
lemma crossing_slope_bound {S D N t u sHi d T : ℝ}
    (hS : 0 ≤ S) (hSmax : S ≤ sHi) (hd : |D| ≤ d)
    (ht : |t| ≤ T) (hu : |u| ≤ T) :
    |u-t| * (|D+S*t|+|N|) ≤ 2*T*(d+sHi*T+|N|) := by
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have hsHi : 0 ≤ sHi := hS.trans hSmax
  have hdiff : |u-t| ≤ 2*T := by
    have hh := (abs_sub u t).trans (add_le_add hu ht)
    linarith
  have hlinear : |D+S*t| ≤ d+sHi*T := by
    calc
      |D+S*t| ≤ |D|+|S*t| := abs_add_le _ _
      _ = |D|+S*|t| := by rw [abs_mul,abs_of_nonneg hS]
      _ ≤ d+sHi*T := add_le_add hd (mul_le_mul hSmax ht (abs_nonneg _) hsHi)
  exact mul_le_mul hdiff (add_le_add hlinear le_rfl) (by positivity) (by positivity)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem uniform_crossing_projection_lower {n m : E}
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hmn : inner ℝ m n = 0)
    {S D N L k t u sLo sHi K d T : ℝ}
    (hmin : 0 < sLo) (hSmin : sLo ≤ S) (hSmax : S ≤ sHi)
    (hK : 0 ≤ K) (hk : -K ≤ k) (hd : |D| ≤ d) (ht : |t| ≤ T) (hu : |u| ≤ T)
    (hlarge : K/sLo < N^2/sHi) :
    0 < (slopePure S D N L k t).1 ∧
    N^2/sHi-K/sLo-2*T*(d+sHi*T+|N|) ≤
      inner ℝ (frameVector n m (slopeMixed S D N L k t u))
        (‖frameVector n m (slopePure S D N L k t)‖⁻¹ •
          frameVector n m (slopePure S D N L k t)) := by
  have hfirst := crossing_first_lower (N := N) (D := D) (L := L) (t := t) hmin hSmin hSmax hK hk
  have hpos : 0 < (slopePure S D N L k t).1 := by linarith
  refine ⟨hpos,?_⟩
  have hbound := crossing_slope_bound (N := N) (hmin.le.trans hSmin) hSmax hd ht hu
  exact (sub_le_sub hfirst hbound).trans
    (crossing_projection_lower hn hm hmn (hmin.trans_le hSmin).ne' hpos)
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
namespace ClosedSurfaceR4.GeometryPreservation
lemma quadratic_dominates_linear (A P Q R : ℝ)
    (hA : 0 < A) (hQ : 0 ≤ Q) (hR : 0 ≤ R) :
    ∃ H : ℝ, 0 < H ∧ ∀ N : ℝ, H < |N| → R < N^2/A-Q-P*|N| := by
  let H := max 1 (A*(P+Q+R+1))
  refine ⟨H,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro N hN
  have hx1 : 1 < |N| := (le_max_left _ _).trans_lt hN
  have hx : 0 < |N| := zero_lt_one.trans hx1
  have hlin : A*(P+Q+R+1) < |N| := (le_max_right _ _).trans_lt hN
  have hdiv : P+Q+R+1 < |N|/A := (lt_div_iff₀ hA).mpr (by simpa only [mul_comm] using hlin)
  have hmul := mul_lt_mul_of_pos_right hdiv hx
  have hsq : |N|/A*|N| = N^2/A := by rw [div_mul_eq_mul_div,← sq, sq_abs]
  rw [hsq] at hmul
  have hsmall : P*|N|+Q+R < (P+Q+R+1)*|N| := by
    nlinarith [mul_nonneg (add_nonneg hQ hR) (sub_nonneg.mpr hx1.le)]
  linarith
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem uniform_crossing_threshold (sLo sHi K d T R : ℝ)
    (hmin : 0 < sLo) (hmax : 0 < sHi) (hK : 0 ≤ K)
    (hd : 0 ≤ d) (hT : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ H : ℝ, 0 < H ∧ ∀ n m : E, ‖n‖ = 1 → ‖m‖ = 1 → inner ℝ m n = 0 →
    ∀ S D N L k t u : ℝ, sLo ≤ S → S ≤ sHi → -K ≤ k → |D| ≤ d →
      |t| ≤ T → |u| ≤ T → H < |N| →
      0 < (slopePure S D N L k t).1 ∧
      R < inner ℝ (frameVector n m (slopeMixed S D N L k t u))
        (‖frameVector n m (slopePure S D N L k t)‖⁻¹ •
          frameVector n m (slopePure S D N L k t)) := by
  let Q := K/sLo+2*T*(d+sHi*T)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  obtain ⟨H,hH,hh⟩ := quadratic_dominates_linear sHi (2*T) Q R hmax hQ hR
  refine ⟨H,hH,?_⟩
  intro n m hn hm hmn S D N L k t u hSmin hSmax hk hDb htb hub hN
  have hlarge := hh N hN
  have he : N^2/sHi-Q-(2*T)*|N| = N^2/sHi-K/sLo-2*T*(d+sHi*T+|N|) := by
    dsimp [Q]; ring
  rw [he] at hlarge
  have htail : 0 ≤ 2*T*(d+sHi*T+|N|) := by positivity
  have hfirst : K/sLo < N^2/sHi := by linarith
  obtain ⟨hp,hbound⟩ := uniform_crossing_projection_lower hn hm hmn
    hmin hSmin hSmax hK hk hDb htb hub hfirst
  exact ⟨hp,hlarge.trans_le hbound⟩
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
namespace ClosedSurfaceR4.GeometryPreservation
lemma crossing_positive_of_projection {K T k t u p : ℝ}
    (hK : 0 ≤ K) (hk : -K ≤ k) (ht : |t| ≤ T) (hu : |u| ≤ T)
    (hp : Real.sqrt (K*(2*T)^2)+1 < p) : 0 < p^2+k*(t-u)^2 := by
  have hab : |t-u| ≤ 2*T := by
    have hh := (abs_sub t u).trans (add_le_add ht hu)
    linarith
  have hsq : (t-u)^2 ≤ (2*T)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (t-u)) hab 2
  have hcurv : -K*(2*T)^2 ≤ k*(t-u)^2 := by
    have h₁ := mul_le_mul_of_nonneg_left hsq hK
    have h₂ := mul_le_mul_of_nonneg_right hk (sq_nonneg (t-u))
    nlinarith
  have hs := Real.sq_sqrt (mul_nonneg hK (sq_nonneg (2*T)))
  have hs0 := Real.sqrt_nonneg (K*(2*T)^2)
  nlinarith
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def modelOrderedCrossing (n m : E) (S D N L k t u : ℝ) : ℝ :=
  (inner ℝ (frameVector n m (slopeMixed S D N L k t u))
    (‖frameVector n m (slopePure S D N L k t)‖⁻¹ •
      frameVector n m (slopePure S D N L k t)))^2+k*(t-u)^2
theorem ordered_crossing_threshold (sLo sHi K d T : ℝ)
    (hmin : 0 < sLo) (hmax : 0 < sHi) (hK : 0 ≤ K) (hd : 0 ≤ d) (hT : 0 ≤ T) :
    ∃ H : ℝ, 0 < H ∧ ∀ n m : E, ‖n‖ = 1 → ‖m‖ = 1 → inner ℝ m n = 0 →
    ∀ S D N L k t u : ℝ, sLo ≤ S → S ≤ sHi → -K ≤ k → |D| ≤ d →
      |t| ≤ T → |u| ≤ T → H < |N| →
      0 < (slopePure S D N L k t).1 ∧ 0 < (slopePure S D N L k u).1 ∧
      0 < modelOrderedCrossing n m S D N L k t u ∧
      0 < modelOrderedCrossing n m S D N L k u t := by
  let R := Real.sqrt (K*(2*T)^2)+1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨H,hH,hh⟩ := uniform_crossing_threshold (E := E) sLo sHi K d T R hmin hmax hK hd hT hR
  refine ⟨H,hH,?_⟩
  intro n m hn hm hmn S D N L k t u hSmin hSmax hk hDb htb hub hN
  obtain ⟨hpt,hqt⟩ := hh n m hn hm hmn S D N L k t u hSmin hSmax hk hDb htb hub hN
  obtain ⟨hpu,hqu⟩ := hh n m hn hm hmn S D N L k u t hSmin hSmax hk hDb hub htb hN
  exact ⟨hpt,hpu,crossing_positive_of_projection hK hk htb hub hqt,
    crossing_positive_of_projection hK hk hub htb hqu⟩
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
namespace ClosedSurfaceR4.GeometryPreservation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma frameVector_inner_second {n m : E} (hm : ‖m‖ = 1) (hmn : inner ℝ m n = 0)
    (v : ℝ × ℝ) : inner ℝ (frameVector n m v) m = v.2 := by
  have hnm : inner ℝ n m = 0 := by rw [real_inner_comm]; exact hmn
  simp only [frameVector,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    hm,one_pow,hnm,mul_one,mul_zero,zero_add]
lemma crossing_projection_of_nonzero {n m : E} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    {S D N L k t u : ℝ} (hS : S ≠ 0)
    (hP : frameVector n m (slopePure S D N L k t) ≠ 0) :
    ‖frameVector n m (slopePure S D N L k t)‖-|u-t| * (|D+S*t|+|N|) ≤
      inner ℝ (frameVector n m (slopeMixed S D N L k t u))
        (‖frameVector n m (slopePure S D N L k t)‖⁻¹ •
          frameVector n m (slopePure S D N L k t)) := by
  let P := frameVector n m (slopePure S D N L k t)
  let Z := frameVector n m (slopeMixed S D N L k t u)
  have he : Z-P = (u-t) • frameVector n m (D+S*t,N) := by
    change frameVector n m (slopeMixed S D N L k t u)-
      frameVector n m (slopePure S D N L k t) = _
    rw [← frameVector_sub,mixed_sub_left hS,frameVector_smul]
  have hdiff : ‖Z-P‖ ≤ |u-t| * (|D+S*t|+|N|) := by
    rw [he,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (frameVector_norm_le hn hm _) (abs_nonneg _)
  exact (sub_le_sub_left hdiff ‖P‖).trans (mixed_projection_lower hP)
lemma longitudinal_norm_lower {n m : E} (hm : ‖m‖ = 1) (hmn : inner ℝ m n = 0)
    {S D N L k t B T : ℝ} (hB : 0 ≤ B) (hN : |N| ≤ B) (ht : |t| ≤ T) :
    |L|-2*B*T ≤ ‖frameVector n m (slopePure S D N L k t)‖ := by
  let P := frameVector n m (slopePure S D N L k t)
  have hi : inner ℝ P m = L+2*N*t := frameVector_inner_second hm hmn _
  have hnorm : |L+2*N*t| ≤ ‖P‖ := by
    rw [← hi]
    simpa only [hm,mul_one] using abs_real_inner_le_norm P m
  have hadd := abs_sub (L+2*N*t) (2*N*t)
  have hNt : |2*N*t| ≤ 2*B*T := by
    simp only [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hN (by norm_num)) ht (abs_nonneg _) (by positivity)
  simp only [add_sub_cancel_right] at hadd
  linarith
theorem longitudinal_projection_threshold (sHi d B T R : ℝ)
    (hsHi : 0 ≤ sHi) (hd : 0 ≤ d) (hB : 0 ≤ B) (hT : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ H : ℝ, 0 < H ∧ ∀ n m : E, ‖n‖ = 1 → ‖m‖ = 1 → inner ℝ m n = 0 →
    ∀ S D N L k t u : ℝ, 0 < S → S ≤ sHi → |D| ≤ d → |N| ≤ B →
      |t| ≤ T → |u| ≤ T → H < |L| →
      R < inner ℝ (frameVector n m (slopeMixed S D N L k t u))
        (‖frameVector n m (slopePure S D N L k t)‖⁻¹ •
          frameVector n m (slopePure S D N L k t)) := by
  let H := R+2*T*(d+sHi*T+2*B)+1
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨H,hH,?_⟩
  intro n m hn hm hmn S D N L k t u hS hSmax hDb hNb htb hub hL
  have hp := longitudinal_norm_lower (S := S) (D := D) (L := L) (k := k) hm hmn hB hNb htb
  have hP : frameVector n m (slopePure S D N L k t) ≠ 0 := by
    intro hz
    rw [hz,norm_zero] at hp
    have hrest : 0 ≤ 2*T*(d+sHi*T) := by positivity
    dsimp [H] at hL
    nlinarith
  have hdiff := crossing_slope_bound hS.le hSmax hDb htb hub (N := N)
  have hbd : |u-t| * (|D+S*t|+|N|) ≤ 2*T*(d+sHi*T+B) :=
    hdiff.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hNb) (by positivity))
  have hproj := crossing_projection_of_nonzero hn hm hS.ne' hP (u := u)
  dsimp [H] at hL
  nlinarith
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set
namespace ClosedSurfaceR4.GeometryPreservation
lemma compact_away_from_turns {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {A N₀ : X → ℝ}
    (hA : Continuous A) (hN₀ : Continuous N₀) (H : ℝ)
    (hturn : ∀ x ∈ K, A x = 0 → H+2 < |N₀ x|) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, |N₀ x| ≤ H+1 → δ ≤ |A x| := by
  let C := K ∩ {x | |N₀ x| ≤ H+1}
  have hC : IsCompact C := hK.inter_right (isClosed_le hN₀.abs continuous_const)
  by_cases hne : C.Nonempty
  · obtain ⟨x,hx,hmin⟩ := hC.exists_isMinOn hne hA.abs.continuousOn
    have hp : 0 < |A x| := by
      apply abs_pos.mpr
      intro hz
      have hh := hturn x hx.1 hz
      have hxN : |N₀ x| ≤ H+1 := hx.2
      linarith
    exact ⟨|A x|,hp,fun y hy hn => hmin ⟨hy,hn⟩⟩
  · refine ⟨1,by norm_num,?_⟩
    intro x hx hn
    exact False.elim (hne ⟨x,hx,hn⟩)
theorem small_scale_turn_or_longitudinal {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {A N₀ : X → ℝ}
    (hA : Continuous A) (hN₀ : Continuous N₀) (H J : ℝ) (hJ : 0 ≤ J)
    (hturn : ∀ x ∈ K, A x = 0 → H+2 < |N₀ x|) :
    ∃ η : ℝ, 0 < η ∧ ∀ z : ℝ, 0 < z → z < η →
      ∀ x ∈ K, ∀ N L : ℝ, |N-N₀ x| < 1 → |z*L-A x| < η →
        H < |N| ∨ J < |L| := by
  obtain ⟨δ,hδ,haway⟩ := compact_away_from_turns hK hA hN₀ H hturn
  let η := δ/(2*(J+1))
  have hη : 0 < η := div_pos hδ (by positivity)
  have heq : η*(J+1) = δ/2 := by
    dsimp [η]
    field_simp
  refine ⟨η,hη,?_⟩
  intro z hz hzη x hx N L hN hL
  by_cases hn : H < |N|
  · exact Or.inl hn
  · right
    by_contra hl
    have hn' : |N| ≤ H := le_of_not_gt hn
    have hl' : |L| ≤ J := le_of_not_gt hl
    have hn₀ : |N₀ x| ≤ H+1 := by
      have hh := abs_sub_le (N₀ x) N 0
      simp only [sub_zero,abs_sub_comm] at hh
      linarith
    have ha := haway x hx hn₀
    have hb : |A x| ≤ |z*L-A x|+z*|L| := by
      have hh := abs_sub_le (A x) (z*L) 0
      simpa only [sub_zero,abs_sub_comm,abs_mul,abs_of_pos hz] using hh
    have hmul := mul_le_mul_of_nonneg_left hl' hz.le
    have hmul' := mul_le_mul_of_nonneg_right hzη.le hJ
    nlinarith
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
namespace ClosedSurfaceR4.GeometryPreservation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem longitudinal_ordered_crossing_threshold (sHi K d B T : ℝ)
    (hsHi : 0 ≤ sHi) (hK : 0 ≤ K) (hd : 0 ≤ d) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    ∃ J : ℝ, 0 < J ∧ ∀ n m : E, ‖n‖ = 1 → ‖m‖ = 1 → inner ℝ m n = 0 →
    ∀ S D N L k t u : ℝ, 0 < S → S ≤ sHi → -K ≤ k → |D| ≤ d → |N| ≤ B →
      |t| ≤ T → |u| ≤ T → J < |L| →
      0 < modelOrderedCrossing n m S D N L k t u ∧
      0 < modelOrderedCrossing n m S D N L k u t := by
  let R := Real.sqrt (K*(2*T)^2)+1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨J,hJ,hproj⟩ := longitudinal_projection_threshold
    (E := E) sHi d B T R hsHi hd hB hT hR
  refine ⟨J,hJ,?_⟩
  intro n m hn hm hmn S D N L k t u hS hSmax hk hD hN ht hu hL
  exact ⟨crossing_positive_of_projection hK hk ht hu
      (hproj n m hn hm hmn S D N L k t u hS hSmax hD hN ht hu hL),
    crossing_positive_of_projection hK hk hu ht
      (hproj n m hn hm hmn S D N L k u t hS hSmax hD hN hu ht hL)⟩
theorem two_mechanism_crossing_threshold (sLo sHi K d T : ℝ)
    (hmin : 0 < sLo) (hmax : 0 < sHi) (hK : 0 ≤ K) (hd : 0 ≤ d) (hT : 0 ≤ T) :
    ∃ H : ℝ, 0 < H ∧ ∀ B : ℝ, 0 ≤ B → ∃ J : ℝ, 0 < J ∧
    ∀ n m : E, ‖n‖ = 1 → ‖m‖ = 1 → inner ℝ m n = 0 →
    ∀ S D N L k t u : ℝ, sLo ≤ S → S ≤ sHi → -K ≤ k → |D| ≤ d → |N| ≤ B →
      |t| ≤ T → |u| ≤ T → (H < |N| ∨ J < |L|) →
      0 < modelOrderedCrossing n m S D N L k t u ∧
      0 < modelOrderedCrossing n m S D N L k u t := by
  obtain ⟨H,hH,hturn⟩ := ordered_crossing_threshold (E := E) sLo sHi K d T
    hmin hmax hK hd hT
  refine ⟨H,hH,?_⟩
  intro B hB
  obtain ⟨J,hJ,hlong⟩ := longitudinal_ordered_crossing_threshold (E := E)
    sHi K d B T hmax.le hK hd hB hT
  refine ⟨J,hJ,?_⟩
  intro n m hn hm hmn S D N L k t u hSmin hSmax hk hD hN ht hu halt
  rcases halt with hlargeN | hlargeL
  · exact (hturn n m hn hm hmn S D N L k t u hSmin hSmax hk hD ht hu hlargeN).2.2
  · exact hlong n m hn hm hmn S D N L k t u (hmin.trans_le hSmin)
      hSmax hk hD hN ht hu hlargeL
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set
namespace ClosedSurfaceR4.GeometryPreservation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace X]
theorem compact_crossing_preservation (sLo sHi K d T : ℝ)
    (hmin : 0 < sLo) (hmax : 0 < sHi) (hK : 0 ≤ K) (hd : 0 ≤ d) (hT : 0 ≤ T) :
    ∃ H : ℝ, 0 < H ∧ ∀ (C : Set X), IsCompact C →
    ∀ A N₀ : X → ℝ, Continuous A → Continuous N₀ →
    (∀ x ∈ C, A x = 0 → H+2 < |N₀ x|) →
    ∃ η : ℝ, 0 < η ∧ ∀ z : ℝ, 0 < z → z < η → ∀ x ∈ C,
    ∀ n m : E, ‖n‖ = 1 → ‖m‖ = 1 → inner ℝ m n = 0 →
    ∀ S D N L k t u : ℝ, sLo ≤ S → S ≤ sHi → -K ≤ k → |D| ≤ d →
      |t| ≤ T → |u| ≤ T → |N-N₀ x| < η → |z*L-A x| < η →
      0 < modelOrderedCrossing n m S D N L k t u ∧
      0 < modelOrderedCrossing n m S D N L k u t := by
  obtain ⟨H,hH,hthreshold⟩ := two_mechanism_crossing_threshold (E := E)
    sLo sHi K d T hmin hmax hK hd hT
  refine ⟨H,hH,?_⟩
  intro C hC A N₀ hA hN₀ hturn
  obtain ⟨B,hB⟩ := (hC.image hN₀.abs).bddAbove
  let B₀ := max 0 B
  have hB₀ : 0 ≤ B₀ := le_max_left _ _
  have hbound : ∀ x ∈ C, |N₀ x| ≤ B₀ := fun x hx =>
    (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  obtain ⟨J,hJ,hcross⟩ := hthreshold (B₀+1) (by positivity)
  obtain ⟨η₀,hη₀,hdichotomy⟩ := small_scale_turn_or_longitudinal hC hA hN₀ H J hJ.le hturn
  refine ⟨min 1 η₀,lt_min (by norm_num) hη₀,?_⟩
  intro z hz hzη x hx n m hn hm hmn S D N L k t u hSmin hSmax hk hD ht hu hN hL
  have hNsmall : |N-N₀ x| < 1 := hN.trans_le (min_le_left _ _)
  have hNbound : |N| ≤ B₀+1 := by
    have ha := abs_sub_le N (N₀ x) 0
    simp only [sub_zero] at ha
    linarith [hbound x hx]
  apply hcross n m hn hm hmn S D N L k t u hSmin hSmax hk hD hNbound ht hu
  exact hdichotomy z hz (hzη.trans_le (min_le_right _ _)) x hx N L hNsmall
    (hL.trans_le (min_le_right _ _))
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
namespace ClosedSurfaceR4.GeometryPreservation
lemma slope_first_positive {S D N L k t K : ℝ} (hS : 0 < S)
    (hk : -K ≤ k) (hN : K < N^2) : 0 < (slopePure S D N L k t).1 := by
  change 0 < (N^2+k+(D+S*t)^2)/S
  exact div_pos (by nlinarith [sq_nonneg (D+S*t)]) hS
lemma slope_ray_avoidance_longitudinal {sLo S D N L k t K d B : ℝ}
    (hmin : 0 < sLo) (hS : sLo ≤ S) (hK : 0 ≤ K) (hk : -K ≤ k)
    (hd : |D| ≤ d) (hB : 0 ≤ B) (hN : |N| ≤ B)
    (hL : 2*B*((Real.sqrt K+d)/sLo) < |L|) :
    0 < (slopePure S D N L k t).1 ∨ (slopePure S D N L k t).2 ≠ 0 := by
  by_cases hp : 0 < (slopePure S D N L k t).1
  · exact Or.inl hp
  · right
    intro hz
    have hSpos : 0 < S := hmin.trans_le hS
    have hnum : N^2+k+(D+S*t)^2 ≤ 0 := by
      have hh : (N^2+k+(D+S*t)^2)/S ≤ 0 := le_of_not_gt hp
      simpa only [zero_mul] using (div_le_iff₀ hSpos).mp hh
    have hsq : (D+S*t)^2 ≤ K := by nlinarith [sq_nonneg N]
    have hsqrt := Real.sq_sqrt hK
    have habs : |D+S*t| ≤ Real.sqrt K := by
      apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
      simpa only [sq_abs,hsqrt] using hsq
    have hSt : S*|t| ≤ Real.sqrt K+d := by
      have hh := abs_sub_le (D+S*t) 0 D
      simp only [sub_zero,zero_sub,abs_neg,add_sub_cancel_left,abs_mul,abs_of_pos hSpos] at hh
      linarith
    have ht : |t| ≤ (Real.sqrt K+d)/sLo := by
      apply (le_div_iff₀ hmin).mpr
      nlinarith [mul_le_mul_of_nonneg_right hS (abs_nonneg t)]
    have hLt : L = -(2*N*t) := by
      change L+2*N*t = 0 at hz
      linarith
    have hprod : |L| ≤ 2*B*((Real.sqrt K+d)/sLo) := by
      rw [hLt,abs_neg,abs_mul,abs_mul]
      norm_num only [show |(2 : ℝ)| = 2 by norm_num]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hN (by norm_num)) ht
        (abs_nonneg _) (by positivity)
    linarith
lemma pure_slope_scale {S D N L k b t : ℝ} (hS : S ≠ 0) :
    pureComponents S D N L k b (b*t) = b^2 • slopePure S D N L k t := by
  ext <;> dsimp [pureComponents,frameXX,frameXY,frameYY,slopePure] <;>
    field_simp <;> ring
lemma pure_vertical_positive {S D N L k c : ℝ} (hS : 0 < S) (hc : c ≠ 0) :
    0 < (pureComponents S D N L k 0 c).1 := by
  have h := pure_first_identity (D := D) (N := N) (L := L) (k := k)
    (b := 0) (c := c) hS.ne'
  have hsq : 0 < (S*c)^2 := sq_pos_of_ne_zero (mul_ne_zero hS.ne' hc)
  simp only [mul_zero,zero_add,zero_pow (by norm_num : 2 ≠ 0),mul_zero,add_zero] at h
  nlinarith
lemma pure_ray_avoidance_of_slopes {S D N L k b c : ℝ} (hS : 0 < S)
    (hv : b ≠ 0 ∨ c ≠ 0)
    (hslopes : ∀ t : ℝ, 0 < (slopePure S D N L k t).1 ∨
      (slopePure S D N L k t).2 ≠ 0) :
    0 < (pureComponents S D N L k b c).1 ∨
      (pureComponents S D N L k b c).2 ≠ 0 := by
  by_cases hb : b = 0
  · subst b
    exact Or.inl (pure_vertical_positive hS (hv.resolve_left (by simp)))
  · have hc : b*(c/b) = c := by field_simp
    rw [← hc,pure_slope_scale hS.ne']
    rcases hslopes (c/b) with hp | hz
    · exact Or.inl (mul_pos (sq_pos_of_ne_zero hb) hp)
    · exact Or.inr (mul_ne_zero (pow_ne_zero 2 hb) hz)
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set
namespace ClosedSurfaceR4.GeometryPreservation
lemma pure_first_positive_of_collar {S D N L k b c : ℝ} (hS : 0 < S)
    (hcollar : 0 < (D*b+S*c)^2+k*b^2) :
    0 < (pureComponents S D N L k b c).1 := by
  have hid := pure_first_identity (D := D) (N := N) (L := L) (k := k)
    (b := b) (c := c) hS.ne'
  nlinarith [mul_nonneg (sq_nonneg N) (sq_nonneg b)]
theorem compact_curve_avoidance {X : Type*} [TopologicalSpace X]
    (sLo K d : ℝ) (hmin : 0 < sLo) (hK : 0 ≤ K) (hd : 0 ≤ d) :
    ∃ H : ℝ, 0 < H ∧ ∀ C : Set X, IsCompact C →
    ∀ A N₀ : X → ℝ, Continuous A → Continuous N₀ →
    (∀ x ∈ C, A x = 0 → H+2 < |N₀ x|) →
    ∃ η : ℝ, 0 < η ∧ ∀ z : ℝ, 0 < z → z < η → ∀ x ∈ C,
    ∀ S D N L k b c : ℝ, sLo ≤ S → -K ≤ k → |D| ≤ d →
      (b ≠ 0 ∨ c ≠ 0) → |N-N₀ x| < η → |z*L-A x| < η →
      0 < (pureComponents S D N L k b c).1 ∨
        (pureComponents S D N L k b c).2 ≠ 0 := by
  let H := K+2
  refine ⟨H,by dsimp [H]; positivity,?_⟩
  intro C hC A N₀ hA hN₀ hturn
  obtain ⟨B,hB⟩ := (hC.image hN₀.abs).bddAbove
  let B₀ := max 0 B+1
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hbound : ∀ x ∈ C, |N₀ x| ≤ max 0 B := fun x hx =>
    (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  let J := 2*B₀*((Real.sqrt K+d)/sLo)+1
  have hJ : 0 < J := by dsimp [J]; positivity
  obtain ⟨η₀,hη₀,halt⟩ := small_scale_turn_or_longitudinal hC hA hN₀ H J hJ.le hturn
  refine ⟨min 1 η₀,lt_min (by norm_num) hη₀,?_⟩
  intro z hz hzη x hx S D N L k b c hS hk hD hv hN hL
  have hNsmall : |N-N₀ x| < 1 := hN.trans_le (min_le_left _ _)
  have hNbound : |N| ≤ B₀ := by
    have hh := abs_sub_le N (N₀ x) 0
    simp only [sub_zero] at hh
    dsimp [B₀]
    linarith [hbound x hx]
  apply pure_ray_avoidance_of_slopes (hmin.trans_le hS) hv
  intro t
  rcases halt z hz (hzη.trans_le (min_le_right _ _)) x hx N L hNsmall
      (hL.trans_le (min_le_right _ _)) with hlargeN | hlargeL
  · apply Or.inl
    apply slope_first_positive (hmin.trans_le hS) hk
    dsimp [H] at hlargeN
    nlinarith [sq_abs N,abs_nonneg N]
  · exact slope_ray_avoidance_longitudinal hmin hS hK hk hD hB₀ hNbound
      (by dsimp [J] at hlargeL; linarith)
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes
lemma spaceCoordinates_symm_inner (v w : RVec 4) :
    inner ℝ (spaceCoordinates.symm v) (spaceCoordinates.symm w) = v ⬝ᵥ w := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    (spaceCoordinates_dot (spaceCoordinates.symm v) (spaceCoordinates.symm w)).symm
lemma spaceCoordinates_norm_unit {v : RVec 4} (hv : v ⬝ᵥ v = 1) :
    ‖spaceCoordinates.symm v‖ = 1 := by
  have h := spaceCoordinates_symm_inner v v
  rw [real_inner_self_eq_norm_sq,hv] at h
  nlinarith [norm_nonneg (spaceCoordinates.symm v)]
namespace SecondFormFrame
variable {F : RField 4} {p : Base} {k : ℝ} (d : SecondFormFrame F p k)
lemma pure_components (hF : ContDiff ℝ ∞ F) (b c : ℝ) :
    realSecondForm F (b,c) (b,c) p =
      (pureComponents d.S d.D d.N d.L k b c).1 • d.n+
        (pureComponents d.S d.D d.N d.L k b c).2 • d.m := by
  rw [realSecondForm_bilinear hF]
  simp only [realSecondTensor,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    d.xx,d.xy,d.yy]
  ext j
  simp only [pureComponents,frameXX,frameXY,frameYY,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma pure_space_components (hF : ContDiff ℝ ∞ F) (b c : ℝ) :
    spaceCoordinates.symm (realSecondForm F (b,c) (b,c) p) =
      frameVector (spaceCoordinates.symm d.n) (spaceCoordinates.symm d.m)
        (pureComponents d.S d.D d.N d.L k b c) := by
  rw [d.pure_components hF]
  simp only [map_add,map_smul,frameVector]
lemma slope_space_components (hF : ContDiff ℝ ∞ F) (t : ℝ) :
    spaceCoordinates.symm (realSecondForm F (1,t) (1,t) p) =
      frameVector (spaceCoordinates.symm d.n) (spaceCoordinates.symm d.m)
        (slopePure d.S d.D d.N d.L k t) := by
  rw [d.pure_space_components hF,pure_unit_slope d.size_pos.ne']
lemma mixed_space_components (hF : ContDiff ℝ ∞ F) (t u : ℝ) :
    spaceCoordinates.symm (realSecondForm F (1,t) (1,u) p) =
      frameVector (spaceCoordinates.symm d.n) (spaceCoordinates.symm d.m)
        (slopeMixed d.S d.D d.N d.L k t u) := by
  have hvec : realSecondForm F (1,t) (1,u) p =
      (slopeMixed d.S d.D d.N d.L k t u).1 • d.n+
        (slopeMixed d.S d.D d.N d.L k t u).2 • d.m := by
    rw [realSecondForm_bilinear hF]
    simp only [realSecondTensor,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
      d.xx,d.xy,d.yy]
    ext j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,slopeMixed]
    field_simp [d.size_pos.ne']
    ring
  rw [hvec]
  simp only [map_add,map_smul,frameVector]
end SecondFormFrame
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes VelocityFrame
lemma spaceCoordinates_norm (v : RVec 4) :
    ‖spaceCoordinates.symm v‖ = Real.sqrt (v ⬝ᵥ v) := by
  rw [← spaceCoordinates_symm_inner,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
lemma spaceCoordinates_symm_normalize (v : RVec 4) :
    spaceCoordinates.symm (normalize v) = ‖spaceCoordinates.symm v‖⁻¹ • spaceCoordinates.symm v := by
  simp only [VelocityFrame.normalize,map_smul,spaceCoordinates_norm]
namespace SecondFormFrame
variable {F : RField 4} {p : Base} {k : ℝ} (d : SecondFormFrame F p k)
lemma orderedCrossing_eq (hF : ContDiff ℝ ∞ F) (κ t u : ℝ)
    (hk : k = κ*NormalFrame.gramDet (coordDeriv dx F p) (coordDeriv dy F p)) :
    orderedCrossing F (1,t) (1,u) p κ =
      modelOrderedCrossing (spaceCoordinates.symm d.n) (spaceCoordinates.symm d.m)
        d.S d.D d.N d.L k t u := by
  have hg : NormalFrame.gramDet (coordDeriv (1,t) F p) (coordDeriv (1,u) F p) =
      (u-t)^2*NormalFrame.gramDet (coordDeriv dx F p) (coordDeriv dy F p) := by
    rw [coordDeriv_eq_basis F (1,t),coordDeriv_eq_basis F (1,u)]
    simpa only [one_mul,mul_one] using gramDet_change_basis (coordDeriv dx F p)
      (coordDeriv dy F p) 1 t 1 u
  unfold orderedCrossing
  rw [← spaceCoordinates_symm_inner,spaceCoordinates_symm_normalize,
    d.mixed_space_components hF,d.slope_space_components hF,hg]
  unfold modelOrderedCrossing
  congr 1
  rw [hk]
  ring
end SecondFormFrame
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes VelocityFrame
lemma frameVector_avoids_negative_axis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n m : E} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hmn : inner ℝ m n = 0)
    {v : ℝ × ℝ} (hv : 0 < v.1 ∨ v.2 ≠ 0) :
    frameVector n m v ≠ 0 ∧ ‖frameVector n m v‖⁻¹ • frameVector n m v ≠ -n := by
  let P := frameVector n m v
  have hfirst : inner ℝ P n = v.1 := frameVector_inner_first hn hmn v
  have hsecond : inner ℝ P m = v.2 := frameVector_inner_second hm hmn v
  have hP : P ≠ 0 := by
    intro hz
    rw [hz,inner_zero_left] at hfirst hsecond
    rcases hv with hp | hs
    · linarith
    · exact hs hsecond.symm
  refine ⟨hP,?_⟩
  intro heq
  have hscale : ‖P‖ • (‖P‖⁻¹ • P) = P := by
    rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hP),one_smul]
  have hPeq : P = (-‖P‖) • n := by
    rw [heq] at hscale
    simpa only [smul_neg,neg_smul] using hscale.symm
  have hnm : inner ℝ n m = 0 := by rw [real_inner_comm]; exact hmn
  rw [hPeq,real_inner_smul_left,real_inner_self_eq_norm_sq,hn,one_pow,mul_one] at hfirst
  rw [hPeq,real_inner_smul_left,hnm,mul_zero] at hsecond
  rcases hv with hp | hs
  · linarith [norm_nonneg P]
  · exact hs hsecond.symm
namespace SecondFormFrame
variable {F : RField 4} {p : Base} {k : ℝ} (d : SecondFormFrame F p k)
lemma actual_curve_avoidance (hF : ContDiff ℝ ∞ F) (b c : ℝ)
    (hcomp : 0 < (pureComponents d.S d.D d.N d.L k b c).1 ∨
      (pureComponents d.S d.D d.N d.L k b c).2 ≠ 0) :
    realSecondForm F (b,c) (b,c) p ≠ 0 ∧
      normalize (realSecondForm F (b,c) (b,c) p) ≠ -d.n := by
  have hmn : inner ℝ (spaceCoordinates.symm d.m) (spaceCoordinates.symm d.n) = 0 := by
    rw [spaceCoordinates_symm_inner, dotProduct_comm]
    exact d.orthogonal
  obtain ⟨hneq,hanti⟩ := frameVector_avoids_negative_axis
    (spaceCoordinates_norm_unit d.unit_n) (spaceCoordinates_norm_unit d.unit_m) hmn hcomp
  rw [← d.pure_space_components hF b c] at hneq hanti
  constructor
  · intro hz
    rw [hz,map_zero] at hneq
    exact hneq rfl
  · intro heq
    apply hanti
    have he := congrArg spaceCoordinates.symm heq
    simpa only [spaceCoordinates_symm_normalize,map_neg] using he
end SecondFormFrame
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame
lemma nonzero_of_dot_pos {v m : Vec} (h : 0 < v ⬝ᵥ m) : v ≠ 0 := by
  intro hz
  rw [hz,zero_dotProduct] at h
  exact (lt_irrefl _ h)
lemma normalize_dot_pos {v m : Vec} (h : 0 < v ⬝ᵥ m) : 0 < normalize v ⬝ᵥ m := by
  have hv := nonzero_of_dot_pos h
  have hnorm : 0 < Real.sqrt (v ⬝ᵥ v) := Real.sqrt_pos.mpr (dot_self_pos hv)
  simpa only [normalize,smul_dotProduct,smul_eq_mul] using mul_pos (inv_pos.mpr hnorm) h
lemma crossing_blend_nonzero {n p m : Vec} {t : ℝ} (hn : n ⬝ᵥ n = 1)
    (hnm : n ⬝ᵥ m = 0) (hp : 0 < p ⬝ᵥ m) (ht : t ∈ Icc (0 : ℝ) 1) :
    blend n (normalize p) t ≠ 0 := by
  by_cases ht0 : t = 0
  · intro hz
    have hzero : n = 0 := by simpa only [blend,ht0,sub_zero,one_smul,zero_smul,add_zero] using hz
    rw [hzero,zero_dotProduct] at hn
    norm_num at hn
  · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    apply nonzero_of_dot_pos (m := m)
    simp only [blend,add_dotProduct,smul_dotProduct,smul_eq_mul,hnm,mul_zero,zero_add]
    exact mul_pos htp (normalize_dot_pos hp)
theorem crossing_normal_path {n p q m : Vec} (hn : n ⬝ᵥ n = 1)
    (hnm : n ⬝ᵥ m = 0) (hp : 0 < p ⬝ᵥ m) (hq : 0 < q ⬝ᵥ m)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    first n (normalize p) t ⬝ᵥ first n (normalize p) t = 1 ∧
    first n (normalize p) t ≠ -normalize p ∧
    first n (normalize p) t ≠ -normalize q := by
  have hb := crossing_blend_nonzero hn hnm hp ht
  have hbm : 0 ≤ blend n (normalize p) t ⬝ᵥ m := by
    simp only [blend,add_dotProduct,smul_dotProduct,smul_eq_mul,hnm,mul_zero,zero_add]
    exact mul_nonneg ht.1 (normalize_dot_pos hp).le
  have hfm : 0 ≤ first n (normalize p) t ⬝ᵥ m := by
    change 0 ≤ normalize (blend n (normalize p) t) ⬝ᵥ m
    simp only [normalize,smul_dotProduct,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hbm
  refine ⟨normalize_unit hb,?_,?_⟩
  · intro he
    rw [he,neg_dotProduct] at hfm
    linarith [normalize_dot_pos hp]
  · intro he
    rw [he,neg_dotProduct] at hfm
    linarith [normalize_dot_pos hq]
theorem crossing_normal_path_endpoint {n p q m : Vec}
    (hp : 0 < p ⬝ᵥ m) (hpq : 0 < p ⬝ᵥ q) :
    0 < p ⬝ᵥ first n (normalize p) 1 ∧ 0 < q ⬝ᵥ first n (normalize p) 1 := by
  rw [first_one (normalize_unit (nonzero_of_dot_pos hp))]
  constructor
  · rw [dotProduct_comm]
    exact normalize_dot_pos (dot_self_pos (nonzero_of_dot_pos hp))
  · rw [dotProduct_comm]
    exact normalize_dot_pos hpq
lemma crossing_normal_path_smoothAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n p m : E → Vec} {t : E → ℝ} {x : E}
    (hn : ContDiffAt ℝ ∞ n x) (hp : ContDiffAt ℝ ∞ p x) (ht : ContDiffAt ℝ ∞ t x)
    (hnn : n x ⬝ᵥ n x = 1) (hnm : n x ⬝ᵥ m x = 0)
    (hpm : 0 < p x ⬝ᵥ m x) (ht01 : t x ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun y => first (n y) (normalize (p y)) (t y)) x :=
  first_smoothAt_of_nonzero hn (normalize_smoothAt hp (nonzero_of_dot_pos hpm)) ht
    (crossing_blend_nonzero hnn hnm hpm ht01)
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff
namespace ClosedSurfaceR4
open VelocityFrame NormalFrame
variable {M κ : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma ne_neg_normalize_of_pairing_pos {w n : Vec} (hp : 0 < w ⬝ᵥ n) :
    n ≠ -normalize w := by
  have hw : w ≠ 0 := nonzero_of_dot_pos hp
  have hs : 0 < normalize w ⬝ᵥ w := normalize_dot_pos (dot_self_pos hw)
  intro he
  rw [he,dotProduct_neg,dotProduct_comm w (normalize w)] at hp
  linarith
theorem preferredNormal_collar_avoidance {F a b : M → Space} {U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V)
    (ha : ContMDiffOn planeModel spaceModel ∞ a U)
    (hb : ContMDiffOn planeModel spaceModel ∞ b V)
    (ha1 : ∀ p ∈ U, ‖a p‖ = 1) (hb1 : ∀ p ∈ V, ‖b p‖ = 1)
    (haN : ∀ p ∈ U, ∀ v : TangentSpace planeModel p,
      inner ℝ (surfaceDifferential F p v) (a p) = 0)
    (hbN : ∀ p ∈ V, ∀ v : TangentSpace planeModel p,
      inner ℝ (surfaceDifferential F p v) (b p) = 0)
    (hne : ∀ p ∈ U ∩ V, b p ≠ -a p)
    {χ : M → ℝ} (hχ : ContMDiff planeModel 𝓘(ℝ) ∞ χ)
    (hχU : tsupport χ ⊆ U) (hχV : tsupport (fun p => 1-χ p) ⊆ V)
    (hχ01 : ∀ p, χ p ∈ Icc (0 : ℝ) 1)
    (C : κ → Set M) (B : κ → M → Vec)
    (haAvoid : ∀ k p, p ∈ C k → p ∈ U → spaceCoordinates (a p) ≠ -normalize (B k p))
    (hbAvoid : ∀ k p, p ∈ C k → p ∈ V → spaceCoordinates (b p) ≠ -normalize (B k p))
    (hpositive : ∀ k p, p ∈ C k → 0 < χ p → χ p < 1 →
      0 < inner ℝ (spaceCoordinates.symm (B k p)) (a p) ∧
      0 < inner ℝ (spaceCoordinates.symm (B k p)) (b p)) :
    ∃ N : PreferredNormal F,
      (∀ p, χ p = 1 → N.vector p = a p) ∧
      (∀ p, χ p = 0 → N.vector p = b p) ∧
      ∀ k p, p ∈ C k → spaceCoordinates (N.vector p) ≠ -normalize (B k p) := by
  obtain ⟨N,hNa,hNb,hNp⟩ := preferredNormal_collar hU hV ha hb ha1 hb1 haN hbN hne
    hχ hχU hχV hχ01
  refine ⟨N,hNa,hNb,?_⟩
  intro k p hp
  by_cases h0 : χ p = 0
  · rw [hNb p h0]
    apply hbAvoid k p hp
    apply hχV
    apply subset_tsupport
    change 1-χ p ≠ 0
    simp only [h0,sub_zero,ne_eq,one_ne_zero,not_false_eq_true]
  by_cases h1 : χ p = 1
  · rw [hNa p h1]
    exact haAvoid k p hp (hχU (subset_tsupport χ (by change χ p ≠ 0; rw [h1]; exact one_ne_zero)))
  have hpos := hpositive k p hp (lt_of_le_of_ne (hχ01 p).1 (Ne.symm h0))
    (lt_of_le_of_ne (hχ01 p).2 h1)
  have hglobal := hNp p (spaceCoordinates.symm (B k p)) (fun _ => hpos.1) (fun _ => hpos.2)
  apply ne_neg_normalize_of_pairing_pos
  simpa only [← spaceCoordinates_dot,spaceCoordinates.apply_symm_apply] using hglobal
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff
namespace ClosedSurfaceR4
open VelocityFrame NormalFrame
variable {M κ : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M]
theorem preferredNormal_from_cover {F a b : M → Space} {U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V)
    (ha : ContMDiffOn planeModel spaceModel ∞ a U)
    (hb : ContMDiffOn planeModel spaceModel ∞ b V)
    (ha1 : ∀ p ∈ U, ‖a p‖ = 1) (hb1 : ∀ p ∈ V, ‖b p‖ = 1)
    (haN : ∀ p ∈ U, ∀ v : TangentSpace planeModel p,
      inner ℝ (surfaceDifferential F p v) (a p) = 0)
    (hbN : ∀ p ∈ V, ∀ v : TangentSpace planeModel p,
      inner ℝ (surfaceDifferential F p v) (b p) = 0)
    (hne : ∀ p ∈ U ∩ V, b p ≠ -a p)
    (hcover : U ∪ V = univ)
    (C : κ → Set M) (B : κ → M → Vec)
    (haAvoid : ∀ k p, p ∈ C k → p ∈ U → spaceCoordinates (a p) ≠ -normalize (B k p))
    (hbAvoid : ∀ k p, p ∈ C k → p ∈ V → spaceCoordinates (b p) ≠ -normalize (B k p))
    (hpositive : ∀ k p, p ∈ C k → p ∈ U ∩ V →
      0 < inner ℝ (spaceCoordinates.symm (B k p)) (a p) ∧
      0 < inner ℝ (spaceCoordinates.symm (B k p)) (b p)) :
    ∃ N : PreferredNormal F,
      (∀ p ∈ U \ V, N.vector p = a p) ∧
      (∀ p ∈ V \ U, N.vector p = b p) ∧
      ∀ k p, p ∈ C k → spaceCoordinates (N.vector p) ≠ -normalize (B k p) := by
  obtain ⟨χ,hχ,hχU,hχV,hχ01⟩ := smooth_cover_cutoff hU hV hcover
  obtain ⟨N,hNa,hNb,havoid⟩ := preferredNormal_collar_avoidance hU hV ha hb ha1 hb1 haN hbN hne
    hχ hχU hχV hχ01 C B haAvoid hbAvoid (by
      intro k p hp h0 h1
      apply hpositive k p hp
      constructor
      · exact hχU (subset_tsupport χ (by change χ p ≠ 0; exact h0.ne'))
      · apply hχV
        apply subset_tsupport
        change 1-χ p ≠ 0
        linarith)
  refine ⟨N,?_,?_,havoid⟩
  · intro p hp
    apply hNa
    have hz : 1-χ p = 0 := image_eq_zero_of_notMem_tsupport (f := fun q : M => (1:ℝ)-χ q) (fun h => hp.2 (hχV h))
    linarith
  · intro p hp
    exact hNb p (image_eq_zero_of_notMem_tsupport (fun h => hp.2 (hχU h)))
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff
namespace ClosedSurfaceR4
variable {M κ : Type*} [TopologicalSpace M] [Fintype κ]
lemma normal_boundary_collar {D U V : Set M} (hD : IsOpen D) (hU : IsOpen U) (hV : IsOpen V)
    (hDU : closure D ⊆ U) (hDV : Dᶜ ⊆ V)
    {a b : M → Space} (ha : ContinuousOn a U) (hb : ContinuousOn b V)
    (hne : ∀ p ∈ frontier D, b p ≠ -a p)
    (C : κ → Set M) (hC : ∀ k, IsClosed (C k)) (B : κ → M → Space)
    (hB : ∀ k, ContinuousOn (B k) (U ∩ V))
    (hpositive : ∀ k p, p ∈ C k → p ∈ frontier D →
      0 < inner ℝ (B k p) (a p) ∧ 0 < inner ℝ (B k p) (b p)) :
    ∃ W : Set M, IsOpen W ∧ frontier D ⊆ W ∧ W ⊆ U ∩ V ∧
      (∀ p ∈ W, b p ≠ -a p) ∧
      ∀ k p, p ∈ C k → p ∈ W →
        0 < inner ℝ (B k p) (a p) ∧ 0 < inner ℝ (B k p) (b p) := by
  classical
  have hfUV : frontier D ⊆ U ∩ V := by
    intro p hp
    refine ⟨hDU (frontier_subset_closure hp),hDV ?_⟩
    change p ∉ D
    simpa only [hD.interior_eq] using hp.2
  let Ω := U ∩ V
  have hΩ : IsOpen Ω := hU.inter hV
  let O := Ω ∩ (fun p => b p-(-a p)) ⁻¹' ({0} : Set Space)ᶜ
  have hO : IsOpen O := ((hb.mono inter_subset_right).sub
    (ha.mono inter_subset_left).neg).isOpen_inter_preimage hΩ isClosed_singleton.isOpen_compl
  let P : κ → Set M := fun k => Ω ∩
    (fun p => (inner ℝ (B k p) (a p),inner ℝ (B k p) (b p))) ⁻¹' (Ioi 0 ×ˢ Ioi 0)
  have hP (k : κ) : IsOpen (P k) :=
    (((hB k).inner (ha.mono inter_subset_left)).prodMk
      ((hB k).inner (hb.mono inter_subset_right))).isOpen_inter_preimage hΩ
      (isOpen_Ioi.prod isOpen_Ioi)
  let W := O ∩ ⋂ k : κ, (C k)ᶜ ∪ P k
  refine ⟨W,hO.inter (isOpen_iInter_of_finite (fun k => (hC k).isOpen_compl.union (hP k))),?_,?_,?_,?_⟩
  · intro p hp
    refine ⟨⟨hfUV hp,sub_ne_zero.mpr (hne p hp)⟩,mem_iInter.mpr ?_⟩
    intro k
    by_cases hpk : p ∈ C k
    · exact Or.inr ⟨hfUV hp,hpositive k p hpk hp⟩
    · exact Or.inl hpk
  · exact fun _ hp => hp.1.1
  · intro p hp
    exact sub_ne_zero.mp hp.1.2
  · intro k p hpC hpW
    exact (Or.resolve_left (mem_iInter.mp hpW.2 k) (not_not.mpr hpC)).2
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff
namespace ClosedSurfaceR4
open VelocityFrame NormalFrame
variable {M κ : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M] [Fintype κ]
theorem preferredNormal_disk_gluing_within {F a b : M → Space} {D U V : Set M}
    (O : Set M) (hO : IsOpen O) (hfO : frontier D ⊆ O)
    (hD : IsOpen D) (hU : IsOpen U) (hV : IsOpen V)
    (hDU : closure D ⊆ U) (hDV : Dᶜ ⊆ V)
    (ha : ContMDiffOn planeModel spaceModel ∞ a U)
    (hb : ContMDiffOn planeModel spaceModel ∞ b V)
    (ha1 : ∀ p ∈ U, ‖a p‖ = 1) (hb1 : ∀ p ∈ V, ‖b p‖ = 1)
    (haN : ∀ p ∈ U, ∀ v : TangentSpace planeModel p,
      inner ℝ (surfaceDifferential F p v) (a p) = 0)
    (hbN : ∀ p ∈ V, ∀ v : TangentSpace planeModel p,
      inner ℝ (surfaceDifferential F p v) (b p) = 0)
    (hne : ∀ p ∈ frontier D, b p ≠ -a p)
    (C : κ → Set M) (hC : ∀ k, IsClosed (C k)) (B : κ → M → Vec)
    (hB : ∀ k, ContinuousOn (B k) (U ∩ V))
    (haAvoid : ∀ k p, p ∈ C k → p ∈ D → spaceCoordinates (a p) ≠ -normalize (B k p))
    (hbAvoid : ∀ k p, p ∈ C k → p ∉ closure D → spaceCoordinates (b p) ≠ -normalize (B k p))
    (hpositive : ∀ k p, p ∈ C k → p ∈ frontier D →
      0 < inner ℝ (spaceCoordinates.symm (B k p)) (a p) ∧
      0 < inner ℝ (spaceCoordinates.symm (B k p)) (b p)) :
    ∃ W : Set M, IsOpen W ∧ frontier D ⊆ W ∧ W ⊆ O ∧ ∃ N : PreferredNormal F,
      (∀ p ∈ D \ W, N.vector p = a p) ∧
      (∀ p ∈ (closure D)ᶜ \ W, N.vector p = b p) ∧
      ∀ k p, p ∈ C k → spaceCoordinates (N.vector p) ≠ -normalize (B k p) := by
  obtain ⟨W₀,hW₀,hfW₀,hW₀UV,hneW₀,hposW₀⟩ := normal_boundary_collar hD hU hV hDU hDV
    ha.continuousOn hb.continuousOn hne C hC (fun k p => spaceCoordinates.symm (B k p))
    (fun k => spaceCoordinates.symm.continuous.comp_continuousOn (hB k)) hpositive
  let W := W₀ ∩ O
  have hW : IsOpen W := hW₀.inter hO
  have hfW : frontier D ⊆ W := fun _ hp => ⟨hfW₀ hp,hfO hp⟩
  have hWUV : W ⊆ U ∩ V := fun _ hp => hW₀UV hp.1
  have hneW : ∀ p ∈ W, b p ≠ -a p := fun p hp => hneW₀ p hp.1
  have hposW : ∀ k p, p ∈ C k → p ∈ W →
      0 < inner ℝ (spaceCoordinates.symm (B k p)) (a p) ∧
      0 < inner ℝ (spaceCoordinates.symm (B k p)) (b p) :=
    fun k p hpC hpW => hposW₀ k p hpC hpW.1
  let U' := D ∪ W
  let V' := (closure D)ᶜ ∪ W
  have hU' : IsOpen U' := hD.union hW
  have hV' : IsOpen V' := isClosed_closure.isOpen_compl.union hW
  have hUU : U' ⊆ U := by
    intro p hp
    rcases hp with hp | hp
    · exact hDU (subset_closure hp)
    · exact (hWUV hp).1
  have hVV : V' ⊆ V := by
    intro p hp
    rcases hp with hp | hp
    · exact hDV (fun h => hp (subset_closure h))
    · exact (hWUV hp).2
  have hcover : U' ∪ V' = univ := by
    apply eq_univ_of_forall
    intro p
    by_cases hp : p ∈ D
    · exact Or.inl (Or.inl hp)
    by_cases hpc : p ∈ closure D
    · have hf : p ∈ frontier D := by
        rw [hD.frontier_eq]
        exact ⟨hpc,hp⟩
      exact Or.inl (Or.inr (hfW hf))
    · exact Or.inr (Or.inl hpc)
  have hUV' : U' ∩ V' ⊆ W := by
    intro p hp
    rcases hp.1 with hpD | hpW
    · rcases hp.2 with hpcl | hpW
      · exact False.elim (hpcl (subset_closure hpD))
      · exact hpW
    · exact hpW
  have havoidW (k : κ) (p : M) (hpC : p ∈ C k) (hpW : p ∈ W) :
      spaceCoordinates (a p) ≠ -normalize (B k p) ∧
      spaceCoordinates (b p) ≠ -normalize (B k p) := by
    have hh := hposW k p hpC hpW
    have hid (t : Space) : B k p ⬝ᵥ spaceCoordinates t = inner ℝ (spaceCoordinates.symm (B k p)) t := by
      rw [← spaceCoordinates_dot,ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨ne_neg_normalize_of_pairing_pos (by rw [hid]; exact hh.1),
      ne_neg_normalize_of_pairing_pos (by rw [hid]; exact hh.2)⟩
  obtain ⟨N,hNa,hNb,havoid⟩ := preferredNormal_from_cover hU' hV' (ha.mono hUU) (hb.mono hVV)
    (fun p hp => ha1 p (hUU hp)) (fun p hp => hb1 p (hVV hp))
    (fun p hp => haN p (hUU hp)) (fun p hp => hbN p (hVV hp))
    (fun p hp => hneW p (hUV' hp)) hcover C B
    (by
      intro k p hpC hpU
      rcases hpU with hpD | hpW
      · exact haAvoid k p hpC hpD
      · exact (havoidW k p hpC hpW).1)
    (by
      intro k p hpC hpV
      rcases hpV with hpcl | hpW
      · exact hbAvoid k p hpC hpcl
      · exact (havoidW k p hpC hpW).2)
    (fun k p hpC hpUV => hposW k p hpC (hUV' hpUV))
  refine ⟨W,hW,hfW,inter_subset_right,N,?_,?_,havoid⟩
  · intro p hp
    exact hNa p ⟨Or.inl hp.1,by
      intro h
      rcases h with hcl | hW
      · exact hcl (subset_closure hp.1)
      · exact hp.2 hW⟩
  · intro p hp
    exact hNb p ⟨Or.inl hp.1,by
      intro h
      rcases h with hD | hW
      · exact hp.1 (subset_closure hD)
      · exact hp.2 hW⟩
theorem preferredNormal_disk_gluing {F a b : M → Space} {D U V : Set M}
    (hD : IsOpen D) (hU : IsOpen U) (hV : IsOpen V)
    (hDU : closure D ⊆ U) (hDV : Dᶜ ⊆ V)
    (ha : ContMDiffOn planeModel spaceModel ∞ a U)
    (hb : ContMDiffOn planeModel spaceModel ∞ b V)
    (ha1 : ∀ p ∈ U, ‖a p‖ = 1) (hb1 : ∀ p ∈ V, ‖b p‖ = 1)
    (haN : ∀ p ∈ U, ∀ v : TangentSpace planeModel p,
      inner ℝ (surfaceDifferential F p v) (a p) = 0)
    (hbN : ∀ p ∈ V, ∀ v : TangentSpace planeModel p,
      inner ℝ (surfaceDifferential F p v) (b p) = 0)
    (hne : ∀ p ∈ frontier D, b p ≠ -a p)
    (C : κ → Set M) (hC : ∀ k, IsClosed (C k)) (B : κ → M → Vec)
    (hB : ∀ k, ContinuousOn (B k) (U ∩ V))
    (haAvoid : ∀ k p, p ∈ C k → p ∈ D → spaceCoordinates (a p) ≠ -normalize (B k p))
    (hbAvoid : ∀ k p, p ∈ C k → p ∉ closure D → spaceCoordinates (b p) ≠ -normalize (B k p))
    (hpositive : ∀ k p, p ∈ C k → p ∈ frontier D →
      0 < inner ℝ (spaceCoordinates.symm (B k p)) (a p) ∧
      0 < inner ℝ (spaceCoordinates.symm (B k p)) (b p)) :
    ∃ W : Set M, IsOpen W ∧ frontier D ⊆ W ∧ ∃ N : PreferredNormal F,
      (∀ p ∈ D \ W, N.vector p = a p) ∧
      (∀ p ∈ (closure D)ᶜ \ W, N.vector p = b p) ∧
      ∀ k p, p ∈ C k → spaceCoordinates (N.vector p) ≠ -normalize (B k p) := by
  obtain ⟨W,hW,hfW,_,N,hNa,hNb,havoid⟩ := preferredNormal_disk_gluing_within
    univ isOpen_univ (subset_univ _) hD hU hV hDU hDV ha hb ha1 hb1 haN hbN hne
    C hC B hB haAvoid hbAvoid hpositive
  exact ⟨W,hW,hfW,N,hNa,hNb,havoid⟩
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates NormalFrame VelocityFrame
variable {M κ : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M] [Fintype κ]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem phase_disk_normal_gluing_within (i : A.centers) {F n : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (hI : ∀ p, Function.Injective (surfaceDifferential F p))
    (hn : ContMDiff planeModel spaceModel ∞ n)
    (houter : ∀ j p, p ∈ tsupport (A.weight j) → A.outer j =ᶠ[𝓝 p] (fun _ => 1))
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    (O : Set M) (hO : IsOpen O)
    {D : Set M} (hD : IsOpen D) (hfO : frontier D ⊆ O)
    {U₀ : Set SmallModes.Base} (hU₀ : IsOpen U₀) {ν : SmallModes.Base → Vec}
    (hν : ContDiffOn ℝ ∞ ν U₀) (hunit : ∀ x ∈ U₀, ν x ⬝ᵥ ν x = 1)
    (hnormal : ∀ x ∈ U₀, ∀ v : SmallModes.Base,
      SmallModes.coordDeriv v (A.phaseRealChartMap i e.symm F) x ⬝ᵥ ν x = 0)
    (hDs : closure D ⊆ (chart (i : M)).source)
    (hDe : MapsTo (chart (i : M)) (closure D) e.source)
    (hDU : MapsTo (fun p => baseEquiv (e (chart (i : M) p))) (closure D) U₀)
    (hDw : ∀ p ∈ closure D, A.weight i p ≠ 0)
    (hproj : ∀ p ∉ D, A.projectedNormalField F n p ≠ 0)
    (hanti : ∀ p ∈ frontier D, spaceCoordinates (A.unitProjectedNormalField F n p) ≠
      -ν (baseEquiv (e (chart (i : M) p))))
    (C : κ → Set M) (hC : ∀ k, IsClosed (C k)) (B : κ → M → Vec)
    (hB : ∀ k, Continuous (B k))
    (hin : ∀ k p, p ∈ C k → p ∈ D →
      ν (baseEquiv (e (chart (i : M) p))) ≠ -normalize (B k p))
    (hout : ∀ k p, p ∈ C k → p ∉ closure D →
      spaceCoordinates (A.unitProjectedNormalField F n p) ≠ -normalize (B k p))
    (hpair : ∀ k p, p ∈ C k → p ∈ frontier D →
      0 < B k p ⬝ᵥ ν (baseEquiv (e (chart (i : M) p))) ∧
      0 < B k p ⬝ᵥ spaceCoordinates (A.unitProjectedNormalField F n p)) :
    ∃ W : Set M, IsOpen W ∧ frontier D ⊆ W ∧ W ⊆ O ∧ ∃ N : PreferredNormal F,
      (∀ p ∈ D \ W, N.vector p = A.phaseNormalLift i e ν p) ∧
      (∀ p ∈ (closure D)ᶜ \ W, N.vector p = A.unitProjectedNormalField F n p) ∧
      ∀ k p, p ∈ C k → spaceCoordinates (N.vector p) ≠ -normalize (B k p) := by
  obtain ⟨U,hU,hDU',_,_,_,ha,haunit,hanormal⟩ :=
    A.phase_normal_neighborhood i hF e he hi hU₀ hν hunit hnormal hDs hDe hDU hDw
  let V := {p | A.projectedNormalField F n p ≠ 0}
  have hgram := fun (j : A.centers) (x : SmallModes.Base) (hx : x ∈ tsupport (A.planeWeight j)) =>
    A.planeWeight_gram_of_immersion hF hI houter j hx
  have hV : IsOpen V := isOpen_ne.preimage (A.projectedNormalField_smooth hF hn hgram).continuous
  have hDV : Dᶜ ⊆ V := hproj
  obtain ⟨hb,hbunit,hbnormal⟩ := A.unitProjectedNormalField_properties hF hn hgram
    (show ∀ p ∈ V, A.projectedNormalField F n p ≠ 0 from fun _ hp => hp)
  apply preferredNormal_disk_gluing_within O hO hfO hD hU hV hDU' hDV ha hb haunit hbunit hanormal hbnormal
    ?_ C hC B (fun k => (hB k).continuousOn) ?_ hout ?_
  · intro p hp heq
    apply hanti p hp
    have h := congrArg spaceCoordinates heq
    simpa only [map_neg,A.phaseNormalLift_coordinates] using h
  · intro k p hp hpd
    rw [A.phaseNormalLift_coordinates]
    exact hin k p hp hpd
  · intro k p hp hpf
    have hh := hpair k p hp hpf
    constructor
    · rw [← spaceCoordinates_dot,spaceCoordinates.apply_symm_apply,A.phaseNormalLift_coordinates]
      exact hh.1
    · rw [← spaceCoordinates_dot,spaceCoordinates.apply_symm_apply]
      exact hh.2
theorem phase_disk_normal_gluing (i : A.centers) {F n : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (hI : ∀ p, Function.Injective (surfaceDifferential F p))
    (hn : ContMDiff planeModel spaceModel ∞ n)
    (houter : ∀ j p, p ∈ tsupport (A.weight j) → A.outer j =ᶠ[𝓝 p] (fun _ => 1))
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {D : Set M} (hD : IsOpen D)
    {U₀ : Set SmallModes.Base} (hU₀ : IsOpen U₀) {ν : SmallModes.Base → Vec}
    (hν : ContDiffOn ℝ ∞ ν U₀) (hunit : ∀ x ∈ U₀, ν x ⬝ᵥ ν x = 1)
    (hnormal : ∀ x ∈ U₀, ∀ v : SmallModes.Base,
      SmallModes.coordDeriv v (A.phaseRealChartMap i e.symm F) x ⬝ᵥ ν x = 0)
    (hDs : closure D ⊆ (chart (i : M)).source)
    (hDe : MapsTo (chart (i : M)) (closure D) e.source)
    (hDU : MapsTo (fun p => baseEquiv (e (chart (i : M) p))) (closure D) U₀)
    (hDw : ∀ p ∈ closure D, A.weight i p ≠ 0)
    (hproj : ∀ p ∉ D, A.projectedNormalField F n p ≠ 0)
    (hanti : ∀ p ∈ frontier D, spaceCoordinates (A.unitProjectedNormalField F n p) ≠
      -ν (baseEquiv (e (chart (i : M) p))))
    (C : κ → Set M) (hC : ∀ k, IsClosed (C k)) (B : κ → M → Vec)
    (hB : ∀ k, Continuous (B k))
    (hin : ∀ k p, p ∈ C k → p ∈ D →
      ν (baseEquiv (e (chart (i : M) p))) ≠ -normalize (B k p))
    (hout : ∀ k p, p ∈ C k → p ∉ closure D →
      spaceCoordinates (A.unitProjectedNormalField F n p) ≠ -normalize (B k p))
    (hpair : ∀ k p, p ∈ C k → p ∈ frontier D →
      0 < B k p ⬝ᵥ ν (baseEquiv (e (chart (i : M) p))) ∧
      0 < B k p ⬝ᵥ spaceCoordinates (A.unitProjectedNormalField F n p)) :
    ∃ W : Set M, IsOpen W ∧ frontier D ⊆ W ∧ ∃ N : PreferredNormal F,
      (∀ p ∈ D \ W, N.vector p = A.phaseNormalLift i e ν p) ∧
      (∀ p ∈ (closure D)ᶜ \ W, N.vector p = A.unitProjectedNormalField F n p) ∧
      ∀ k p, p ∈ C k → spaceCoordinates (N.vector p) ≠ -normalize (B k p) := by
  obtain ⟨W,hW,hfW,_,N,hNa,hNb,havoid⟩ := A.phase_disk_normal_gluing_within i
    hF hI hn houter e he hi univ isOpen_univ hD (subset_univ _) hU₀ hν hunit hnormal
    hDs hDe hDU hDw hproj hanti C hC B hB hin hout hpair
  exact ⟨W,hW,hfW,N,hNa,hNb,havoid⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance metricReadExactFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance metricReadExactFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance metricReadExactDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance metricReadExactDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance metricReadExactSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance metricReadExactSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma metric_component_on_weight (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) {p : M}
    (hp : p ∈ tsupport (A.weight i)) :
    A.bundleComponent A.tensorTriv i (inducedTensor F) p =
      fiberFromThree (RealModes.realMetricTensor (spaceCoordinates ∘ A.vectorPlaneRead i F)
        (planeCoordinateIsometry (chart (i : M) p))) := by
  have hsource := A.weight_support i hp
  let f : Base → TensorFiber := fun y => fiberFromThree
    (RealModes.realMetricTensor (spaceCoordinates ∘ A.vectorPlaneRead i F)
      (planeCoordinateIsometry y))
  have he : A.bundleRestore A.tensorTriv i f p = inducedTensor F p := by
    ext v w
    rw [A.tensorRestore_apply i f hsource,A.outer_one i p hp,one_mul]
    change fiberFromThree
      (RealModes.realMetricTensor (spaceCoordinates ∘ A.vectorPlaneRead i F)
        (planeCoordinateIsometry (chart (i : M) p)))
      ((trivializationAt Plane (TangentSpace planeModel) (i : M)).continuousLinearMapAt ℝ p v)
      ((trivializationAt Plane (TangentSpace planeModel) (i : M)).continuousLinearMapAt ℝ p w) =
        inducedForm F p v w
    rw [fiberFromThree_apply]
    have hd := A.vectorPlaneRead_differential i hF hp
    rw [A.plane_chart_differential i hsource] at hd
    have hv := congrArg (fun L => L v) hd
    have hw := congrArg (fun L => L w) hd
    simp only [ContinuousLinearMap.comp_apply] at hv hw
    rw [euclidean_metric_coordinate_value (A.vectorPlaneRead i F)
      ((A.vectorPlaneRead_smooth i hF).differentiable (by simp) _)]
    exact congrArg₂ (inner ℝ) hv.symm hw.symm
  have hc := congrArg ((A.tensorTriv i).continuousLinearMapAt ℝ p) he
  simp only [bundleRestore,A.outer_one i p hp,one_smul,
    (A.tensorTriv i).continuousLinearMapAt_symmL (A.tensorTriv_domain i hsource)] at hc
  exact hc.symm
lemma metric_read_on_weight (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) {x : Base}
    (hx : A.chartWeight i x ≠ 0) :
    RealModes.realMetricTensor (A.jetChartMap i F ∘ planeCoordinateIsometry.symm)
        (planeCoordinateIsometry x) = A.tensorChartRead i (inducedTensor F) x := by
  have hxt : x ∈ (chart (i : M)).target := by
    by_contra hn
    exact hx (by simp only [chartWeight,indicator_of_notMem hn])
  have hw : A.weight i ((chart (i : M)).symm x) ≠ 0 := by
    simpa only [chartWeight,indicator_of_mem hxt] using hx
  have hp := subset_tsupport (A.weight i) hw
  have hread := A.tensorChartRead_on_weight i (inducedTensor F) hp
  rw [(chart (i : M)).right_inv hxt,A.metric_component_on_weight i hF hp,
    fiberToThree_fromThree,(chart (i : M)).right_inv hxt] at hread
  exact hread.symm
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base planeCoordinateIsometry)
open PhaseMean
local instance tensorDerivativeFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance tensorDerivativeFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance tensorDerivativeDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance tensorDerivativeDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance tensorDerivativeSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance tensorDerivativeSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma tensorPlaneRestore_hasDerivAt
    {f : ℝ → A.centers → SmallModes.Base → Tensor}
    {f' : A.centers → SmallModes.Base → Tensor} {s : ℝ} (p : M)
    (hf : ∀ i, HasDerivAt (fun r => f r i (planeCoordinateIsometry (chart (i : M) p)))
      (f' i (planeCoordinateIsometry (chart (i : M) p))) s) :
    HasDerivAt (fun r => A.tensorPlaneRestore (f r) p) (A.tensorPlaneRestore f' p) s := by
  have hi (i : A.centers) :=
    (((A.tensorTriv i).symmL ℝ p).hasFDerivAt.comp_hasDerivAt s
      (fiberFromThree.hasFDerivAt.comp_hasDerivAt s (hf i))).const_smul (A.outer i p)
  exact HasDerivAt.fun_sum (fun i _ => hi i)
lemma tensorChartRead_hasDerivAt
    {f : ℝ → ∀ p : M, CovariantTwoTensor p}
    {f' : ∀ p : M, CovariantTwoTensor p} {s : ℝ} (i : A.centers) (x : Base)
    (hf : HasDerivAt (fun r => f r ((chart (i : M)).symm x))
      (f' ((chart (i : M)).symm x)) s) :
    HasDerivAt (fun r => A.tensorChartRead i (f r) x) (A.tensorChartRead i f' x) s := by
  by_cases hx : x ∈ (chart (i : M)).target
  · have hc := (((A.tensorTriv i).continuousLinearMapAt ℝ ((chart (i : M)).symm x)).hasFDerivAt).comp_hasDerivAt s hf
    have h := fiberToThree.hasFDerivAt.comp_hasDerivAt s
      (hc.const_smul ((A.outer i ((chart (i : M)).symm x))^2))
    simp only [tensorChartRead,Function.comp_apply,bundleCutoff,localize,
      indicator_of_mem hx,bundleComponent]
    exact h
  · simp only [tensorChartRead,Function.comp_apply,bundleCutoff,localize,
      indicator_of_notMem hx,map_zero]
    exact hasDerivAt_const s 0
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
lemma coordinatePolynomialValue_hasDerivAt {n : ℕ}
    {P : Fin 3 → Fin n → Expression} (hP : ∀ k l, (P k l).SmoothCoeffs univ)
    (ε t : ℝ) {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (x : Base) :
    HasDerivAt (fun s : ℝ => coordinatePolynomialValue P ε (G+s • H) t
        (planeCoordinateIsometry x))
      (coordinateRealLinearized P ε G (H ∘ planeCoordinateIsometry.symm) t
        (planeCoordinateIsometry x)) 0 := by
  have hcomp : (H ∘ planeCoordinateIsometry.symm) ∘ planeCoordinateIsometry = H := by
    funext y
    simp only [Function.comp_apply,planeCoordinateIsometry.symm_apply_apply]
  apply hasDerivAt_pi.mpr
  intro k
  have hd := variation_hasDerivAt isOpen_univ (hP k) ε hG hH (x,t) (mem_univ _)
  simp only [coordinatePolynomialValue,coordinateRealLinearized,linearized,variation,
    eval,hcomp,planeCoordinateIsometry.symm_apply_apply] at hd ⊢
  refine hasDerivAt_iff_tendsto_slope.mpr ?_
  have hts := hasDerivAt_iff_tendsto_slope.mp hd
  refine hts.congr (fun s => ?_)
  simp only [slope_def_module, smul_eq_mul]
  rfl
lemma coordinateRealLinearized_hasDerivAt {n : ℕ}
    {P : Fin 3 → Fin n → Expression} (hP : ∀ k l, (P k l).SmoothCoeffs univ)
    (ε t : ℝ) {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (x : Base) :
    HasDerivAt (fun s : ℝ => coordinateRealLinearized P ε (G+s • H)
        (H ∘ planeCoordinateIsometry.symm) t (planeCoordinateIsometry x))
      ((2 : ℝ) • coordinateQuadraticPolynomial P ε G (H ∘ planeCoordinateIsometry.symm) t
        (planeCoordinateIsometry x)) 0 := by
  have hf : ∀ i : Fin 4, ContDiff ℝ ∞ (![G,H,H,0] i) := by
    intro i
    fin_cases i
    · exact hG
    · exact hH
    · exact hH
    · exact contDiff_const
  apply hasDerivAt_pi.mpr
  intro k
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ =>
    ((P k l).second_variation_hasDerivAt isOpen_univ (hP k l) hf
      (x,t) (mem_univ _)).const_mul (ε^(l.val+1)))
  change HasDerivAt (fun s : ℝ => ∑ l, ε^(l.val+1) *
    (P k l).variation (G+s • H) H (x,t))
    (∑ l, ε^(l.val+1) * ((P k l).variations 1).eval ![G,H,H,0] (x,t)) 0 at hd
  have hcomp : (H ∘ planeCoordinateIsometry.symm) ∘ planeCoordinateIsometry = H := by
    funext y
    simp only [Function.comp_apply,planeCoordinateIsometry.symm_apply_apply]
  have hsecond : ((2 : ℝ) • coordinateQuadraticPolynomial P ε G
      (H ∘ planeCoordinateIsometry.symm) t (planeCoordinateIsometry x)) k =
      ∑ l, ε^(l.val+1) * ((P k l).variations 1).eval ![G,H,H,0] (x,t) := by
    simp only [coordinateQuadraticPolynomial,hcomp,
      planeCoordinateIsometry.symm_apply_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [hsecond]
  simpa only [coordinateRealLinearized,linearized,hcomp,
    planeCoordinateIsometry.symm_apply_apply] using hd
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance polynomialDerivativeFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polynomialDerivativeFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance polynomialDerivativeDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polynomialDerivativeDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polynomialDerivativeSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polynomialDerivativeSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma jetChartMap_affine (i : A.centers) (F X : M → Space) (s : ℝ) :
    A.jetChartMap i (F+s • X) = A.jetChartMap i F+s • A.jetChartMap i X := by
  rw [A.jetChartMap_add]
  congr 1
  funext x
  change spaceCoordinates (localize (i : M) (A.outer i) (s • X) x) =
    s • spaceCoordinates (localize (i : M) (A.outer i) X x)
  rw [localize_smul]
  exact map_smul spaceCoordinates s _
lemma atlasPolynomialValue_hasDerivAt {n : A.centers → ℕ}
    {P : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression}
    (hP : ∀ i k l, (P i k l).SmoothCoeffs univ) (ε : ℝ)
    {F X : M → Space} (hF : ContMDiff planeModel spaceModel ∞ F)
    (hX : ContMDiff planeModel spaceModel ∞ X) (p : M) :
    HasDerivAt (fun s : ℝ => A.atlasPolynomialValue P ε (F+s • X) p)
      (A.atlasPolynomialVariation P ε F X p) 0 := by
  unfold atlasPolynomialValue atlasPolynomialVariation
  apply A.tensorPlaneRestore_hasDerivAt
  intro i
  simp only [A.jetChartMap_affine]
  exact coordinatePolynomialValue_hasDerivAt (hP i) ε 0
    (A.jetChartMap_smooth i hF) (A.jetChartMap_smooth i hX) (chart (i : M) p)
lemma atlasPolynomialVariation_hasDerivAt {n : A.centers → ℕ}
    {P : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression}
    (hP : ∀ i k l, (P i k l).SmoothCoeffs univ) (ε : ℝ)
    {F X : M → Space} (hF : ContMDiff planeModel spaceModel ∞ F)
    (hX : ContMDiff planeModel spaceModel ∞ X) (p : M) :
    HasDerivAt (fun s : ℝ => A.atlasPolynomialVariation P ε (F+s • X) X p)
      ((2 : ℝ) • A.atlasPolynomialQuadratic P ε F X p) 0 := by
  have hd := A.tensorPlaneRestore_hasDerivAt
    (f := fun s i => coordinateRealLinearized (P i) ε
      (A.jetChartMap i F+s • A.jetChartMap i X)
      (A.jetChartMap i X ∘ planeCoordinateIsometry.symm) 0)
    (f' := fun i => (2 : ℝ) • coordinateQuadraticPolynomial (P i) ε (A.jetChartMap i F)
      (A.jetChartMap i X ∘ planeCoordinateIsometry.symm) 0) p (fun i =>
    coordinateRealLinearized_hasDerivAt (hP i) ε 0
      (A.jetChartMap_smooth i hF) (A.jetChartMap_smooth i hX) (chart (i : M) p))
  change HasDerivAt _ (A.tensorPlaneRestore ((2 : ℝ) • fun i =>
    coordinateQuadraticPolynomial (P i) ε (A.jetChartMap i F)
      (A.jetChartMap i X ∘ planeCoordinateIsometry.symm) 0) p) 0 at hd
  rw [A.tensorPlaneRestore_smul] at hd
  simpa only [atlasPolynomialVariation,atlasPolynomialQuadratic,A.jetChartMap_affine,
    Pi.smul_apply] using hd
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff BigOperators Topology
namespace ClosedSurfaceR4.JetPolynomial
public def coordinatePartial (f : Base → ℝ) (v : Fin 2) : Base → ℝ :=
  fun x => fderiv ℝ f x (coordinateVector v)
lemma coordinatePartial_smooth {f : Base → ℝ} (hf : ContDiff ℝ ∞ f) (v : Fin 2) :
    ContDiff ℝ ∞ (coordinatePartial f v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
private lemma coordinateVector_expansion (v : Base) :
    v = ∑ i : Fin 2, v i • coordinateVector i := by
  ext i
  simp [coordinateVector,Pi.single_apply]
private lemma coordinatePartial_component {T : Base → Base} (hT : ContDiff ℝ ∞ T)
    (v i : Fin 2) (x : Base) :
    coordinatePartial (fun y => T y i) v x = (fderiv ℝ T x (coordinateVector v)) i := by
  have h := congrArg (fun L : Base →L[ℝ] ℝ => L (coordinateVector v))
    (fderiv_apply (hT.differentiable (by simp) x) i)
  simpa only [coordinatePartial,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply] using h
lemma coordinatePartial_comp {f : Base → ℝ} {T : Base → Base}
    (hf : ContDiff ℝ ∞ f) (hT : ContDiff ℝ ∞ T) (v : Fin 2) (x : Base) :
    coordinatePartial (f ∘ T) v x =
      ∑ i : Fin 2, coordinatePartial (fun y => T y i) v x * coordinatePartial f i (T x) := by
  change fderiv ℝ (f ∘ T) x (coordinateVector v) = _
  rw [fderiv_comp x (hf.differentiable (by simp) _) (hT.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply]
  conv_lhs => arg 2; rw [coordinateVector_expansion (fderiv ℝ T x (coordinateVector v))]
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [coordinatePartial_component hT]
  rfl
lemma coordinatePartial_coordinatePartial_comp {f : Base → ℝ} {T : Base → Base}
    (hf : ContDiff ℝ ∞ f) (hT : ContDiff ℝ ∞ T) (v w : Fin 2) (x : Base) :
    coordinatePartial (coordinatePartial (f ∘ T) w) v x =
      ∑ i : Fin 2,
        (coordinatePartial (fun y => T y i) w x *
          (∑ j : Fin 2, coordinatePartial (fun y => T y j) v x *
            coordinatePartial (coordinatePartial f i) j (T x)) +
        coordinatePartial (coordinatePartial (fun y => T y i) w) v x *
          coordinatePartial f i (T x)) := by
  have he : coordinatePartial (f ∘ T) w = fun y =>
      ∑ i : Fin 2, coordinatePartial (fun z => T z i) w y * coordinatePartial f i (T y) :=
    funext (coordinatePartial_comp hf hT w)
  have hTi (i : Fin 2) : ContDiff ℝ ∞ (coordinatePartial (fun y => T y i) w) :=
    coordinatePartial_smooth (contDiff_pi.mp hT i) w
  have hfi (i : Fin 2) : ContDiff ℝ ∞ (fun y => coordinatePartial f i (T y)) :=
    (coordinatePartial_smooth hf i).comp hT
  change fderiv ℝ (coordinatePartial (f ∘ T) w) x (coordinateVector v) = _
  rw [he,fderiv_fun_sum (fun i _ => ((hTi i).mul (hfi i)).differentiable (by simp) x)]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_mul ((hTi i).differentiable (by simp) x) ((hfi i).differentiable (by simp) x)]
  simp only [add_apply,smul_apply,smul_eq_mul]
  change coordinatePartial (fun y => T y i) w x *
      coordinatePartial (coordinatePartial f i ∘ T) v x +
      coordinatePartial f i (T x) *
        coordinatePartial (coordinatePartial (fun y => T y i) w) v x = _
  rw [coordinatePartial_comp (coordinatePartial_smooth hf i) hT]
  ring
public def firstJetSlot : Fin 2 → Fin 7 := ![1,2]
public def secondJetSlot : Fin 2 → Fin 2 → Fin 7 := ![![3,4],![5,6]]
lemma lowJet_first_slot (G : Base → Space) (v : Fin 2) (a : Fin 4) (x : Base) :
    lowJet G x (.inr (firstJetSlot v,a)) = coordinatePartial (fun y => G y a) v x := by
  fin_cases v <;> rfl
lemma lowJet_second_slot (G : Base → Space) (v w : Fin 2) (a : Fin 4) (x : Base) :
    lowJet G x (.inr (secondJetSlot v w,a)) =
      coordinatePartial (coordinatePartial (fun y => G y a) w) v x := by
  fin_cases v <;> fin_cases w <;> rfl
public def coordinateChangeFirst (T : Base → Base) (x : Base) (J : LowJet)
    (v : Fin 2) (a : Fin 4) : ℝ :=
  ∑ i : Fin 2, coordinatePartial (fun y => T y i) v x * J (.inr (firstJetSlot i,a))
public def coordinateChangeSecond (T : Base → Base) (x : Base) (J : LowJet)
    (v w : Fin 2) (a : Fin 4) : ℝ :=
  ∑ i : Fin 2,
    (coordinatePartial (fun y => T y i) w x *
      (∑ j : Fin 2, coordinatePartial (fun y => T y j) v x * J (.inr (secondJetSlot j i,a))) +
    coordinatePartial (coordinatePartial (fun y => T y i) w) v x * J (.inr (firstJetSlot i,a)))
public def lowJetCoordinateChange (T : Base → Base) (p : Base × LowJet) : LowJet
  | .inl i => p.1 i
  | .inr (w,a) => ![p.2 (.inr (0,a)),
      coordinateChangeFirst T p.1 p.2 0 a,
      coordinateChangeFirst T p.1 p.2 1 a,
      coordinateChangeSecond T p.1 p.2 0 0 a,
      coordinateChangeSecond T p.1 p.2 0 1 a,
      coordinateChangeSecond T p.1 p.2 1 0 a,
      coordinateChangeSecond T p.1 p.2 1 1 a] w
lemma coordinateChangeFirst_smooth {T : Base → Base} (hT : ContDiff ℝ ∞ T)
    (v : Fin 2) (a : Fin 4) :
    ContDiff ℝ ∞ (fun p : Base × LowJet => coordinateChangeFirst T p.1 p.2 v a) := by
  apply ContDiff.sum
  intro i _
  exact ((coordinatePartial_smooth (contDiff_pi.mp hT i) v).comp contDiff_fst).mul
    ((ContinuousLinearMap.proj (.inr (firstJetSlot i,a)) : LowJet →L[ℝ] ℝ).contDiff.comp contDiff_snd)
lemma coordinateChangeSecond_smooth {T : Base → Base} (hT : ContDiff ℝ ∞ T)
    (v w : Fin 2) (a : Fin 4) :
    ContDiff ℝ ∞ (fun p : Base × LowJet => coordinateChangeSecond T p.1 p.2 v w a) := by
  apply ContDiff.sum
  intro i _
  apply ContDiff.add
  · apply ContDiff.mul
    · exact (coordinatePartial_smooth (contDiff_pi.mp hT i) w).comp contDiff_fst
    · apply ContDiff.sum
      intro j _
      exact ((coordinatePartial_smooth (contDiff_pi.mp hT j) v).comp contDiff_fst).mul
        ((ContinuousLinearMap.proj (.inr (secondJetSlot j i,a)) : LowJet →L[ℝ] ℝ).contDiff.comp
          contDiff_snd)
  · exact ((coordinatePartial_smooth
      (coordinatePartial_smooth (contDiff_pi.mp hT i) w) v).comp contDiff_fst).mul
      ((ContinuousLinearMap.proj (.inr (firstJetSlot i,a)) : LowJet →L[ℝ] ℝ).contDiff.comp contDiff_snd)
lemma lowJetCoordinateChange_smooth {T : Base → Base} (hT : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (lowJetCoordinateChange T) := by
  apply contDiff_pi.mpr
  intro i
  cases i with
  | inl i =>
    exact (ContinuousLinearMap.proj i : Base →L[ℝ] ℝ).contDiff.comp
      (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Base × LowJet → Base))
  | inr i =>
    rcases i with ⟨w,a⟩
    fin_cases w
    · exact (ContinuousLinearMap.proj (.inr (0,a)) : LowJet →L[ℝ] ℝ).contDiff.comp
        (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Base × LowJet → LowJet))
    · exact coordinateChangeFirst_smooth hT 0 a
    · exact coordinateChangeFirst_smooth hT 1 a
    · exact coordinateChangeSecond_smooth hT 0 0 a
    · exact coordinateChangeSecond_smooth hT 0 1 a
    · exact coordinateChangeSecond_smooth hT 1 0 a
    · exact coordinateChangeSecond_smooth hT 1 1 a
theorem lowJetCoordinateChange_eval {G : Base → Space} {T : Base → Base}
    (hG : ContDiff ℝ ∞ G) (hT : ContDiff ℝ ∞ T) (x : Base) :
    lowJetCoordinateChange T (x,lowJet G (T x)) = lowJet (G ∘ T) x := by
  funext i
  cases i with
  | inl i => rfl
  | inr i =>
    rcases i with ⟨w,a⟩
    have hfirst (v : Fin 2) : coordinateChangeFirst T x (lowJet G (T x)) v a =
        coordinatePartial ((fun y => G y a) ∘ T) v x := by
      rw [coordinatePartial_comp (contDiff_pi.mp hG a) hT]
      simp only [coordinateChangeFirst,lowJet_first_slot]
    have hsecond (v w : Fin 2) : coordinateChangeSecond T x (lowJet G (T x)) v w a =
        coordinatePartial (coordinatePartial ((fun y => G y a) ∘ T) w) v x := by
      rw [coordinatePartial_coordinatePartial_comp (contDiff_pi.mp hG a) hT]
      simp only [coordinateChangeSecond,lowJet_first_slot,lowJet_second_slot]
    fin_cases w
    · rfl
    · exact hfirst 0
    · exact hfirst 1
    · exact hsecond 0 0
    · exact hsecond 0 1
    · exact hsecond 1 0
    · exact hsecond 1 1
private lemma iteratedDirectional_eventuallyEq {f g : Base → ℝ} {x : Base}
    (h : f =ᶠ[𝓝 x] g) (vs : List Base) :
    WeightedEstimates.iteratedDirectional vs f =ᶠ[𝓝 x]
      WeightedEstimates.iteratedDirectional vs g := by
  induction vs with
  | nil => exact h
  | cons v vs ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    exact congrArg (fun L : Base →L[ℝ] ℝ => L v) hy
lemma lowJet_eventuallyEq {G H : Base → Space} {x : Base}
    (h : G =ᶠ[𝓝 x] H) : lowJet G x = lowJet H x := by
  funext i
  cases i with
  | inl i => rfl
  | inr i =>
    have ha : (fun y => G y i.2) =ᶠ[𝓝 x] (fun y => H y i.2) :=
      h.mono (fun _ he => congrFun he i.2)
    exact (iteratedDirectional_eventuallyEq ha ((lowWord i.1).map coordinateVector)).self_of_nhds
lemma lowJetCoordinateChange_inverse_eval {G H : Base → Space} {T S : Base → Base}
    (hH : ContDiff ℝ ∞ H) (hS : ContDiff ℝ ∞ S) (x : Base)
    (hST : S (T x) = x) (hrel : (H ∘ S) =ᶠ[𝓝 (T x)] G) :
    lowJetCoordinateChange S (T x,lowJet H x) = lowJet G (T x) := by
  have h := lowJetCoordinateChange_eval hH hS (T x)
  rw [hST] at h
  exact h.trans (lowJet_eventuallyEq hrel)
lemma lowJetCoordinateChange_local_inverse {G H : Base → Space} {T S : Base → Base}
    (hH : ContDiff ℝ ∞ H) (hS : ContDiff ℝ ∞ S) (x : Base)
    (hST : S (T x) = x) (hTS : (T ∘ S) =ᶠ[𝓝 (T x)] id)
    (hrel : H =ᶠ[𝓝 x] (G ∘ T)) :
    lowJetCoordinateChange S (T x,lowJet H x) = lowJet G (T x) := by
  apply lowJetCoordinateChange_inverse_eval hH hS x hST
  have ht : Filter.Tendsto S (𝓝 (T x)) (𝓝 x) := by
    have hc : ContinuousAt S (T x) := hS.continuous.continuousAt
    change Filter.Tendsto S (𝓝 (T x)) (𝓝 (S (T x))) at hc
    rw [hST] at hc
    exact hc
  filter_upwards [hrel.comp_tendsto ht,hTS] with y hy hz
  change H (S y) = G y
  change H (S y) = G (T (S y)) at hy
  change T (S y) = y at hz
  simpa only [hz] using hy
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set
open scoped ContDiff BigOperators Topology
namespace ClosedSurfaceR4.JetPolynomial
public def lowPosition : LowJet →L[ℝ] Base :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (.inl i))
@[simp] lemma lowPosition_lowJet (G : Base → Space) (x : Base) :
    lowPosition (lowJet G x) = x := rfl
public def inverseCoordinateCoefficient (T S : Base → Base) (i k : Fin 2) : LowJet × ℝ → ℝ :=
  fun z => (fderiv ℝ S (T (lowPosition z.1)) (coordinateVector i)) k
lemma inverseCoordinateCoefficient_smooth {T S : Base → Base}
    (hT : ContDiff ℝ ∞ T) (hS : ContDiff ℝ ∞ S) (i k : Fin 2) :
    ContDiff ℝ ∞ (inverseCoordinateCoefficient T S i k) := by
  have hs : ContDiff ℝ ∞ (fun x => (fderiv ℝ S x (coordinateVector i)) k) :=
    contDiff_pi.mp ((hS.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const) k
  exact hs.comp (hT.comp (lowPosition.contDiff.comp contDiff_fst))
public def jetPullback (T S : Base → Base) : List (Fin 2) → Fin 4 → Expression
  | [],a => .coeff (fun z => z.1 (.inr (0,a)))
  | i::w,a => Expression.sumList Finset.univ.toList (fun k : Fin 2 =>
      (Expression.coeff (inverseCoordinateCoefficient T S i k)).mul ((jetPullback T S w a).slow k))
lemma jetPullback_smooth {T S : Base → Base}
    (hT : ContDiff ℝ ∞ T) (hS : ContDiff ℝ ∞ S) (w : List (Fin 2)) (a : Fin 4) :
    (jetPullback T S w a).SmoothCoeffs univ := by
  induction w with
  | nil =>
    change ContDiffOn ℝ ∞ (fun z : LowJet × ℝ => z.1 (.inr (0,a))) (univ ×ˢ univ)
    exact ((ContinuousLinearMap.proj (.inr (0,a)) : LowJet →L[ℝ] ℝ).contDiff.comp
      (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : LowJet × ℝ → LowJet))).contDiffOn
  | cons i w ih =>
    apply Expression.smoothCoeffs_sumList
    intro k _
    exact Expression.smoothCoeffs_mul (inverseCoordinateCoefficient_smooth hT hS i k).contDiffOn
      (Expression.smoothCoeffs_slow isOpen_univ k ih)
lemma jetPullback_order (T S : Base → Base) (w : List (Fin 2)) (a : Fin 4) :
    (jetPullback T S w a).order ≤ w.length+2 := by
  induction w with
  | nil => exact le_rfl
  | cons i w ih =>
    apply Expression.order_sumList_le _ _ _ (by simp)
    intro k _
    apply (Expression.order_mul_le _ _).trans
    apply max_le
    · simp [Expression.order]
    · exact (Expression.order_slow_le k _).trans (by
        simp only [List.length_cons]
        omega)
lemma jetPullback_loss (T S : Base → Base) (w : List (Fin 2)) (a : Fin 4) :
    (jetPullback T S w a).loss ≤ w.length := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons i w ih =>
    apply Expression.loss_sumList_le
    intro k _
    apply (Expression.loss_mul_le _ _).trans
    simp only [Expression.loss,zero_add,List.length_cons]
    exact (Expression.loss_slow_le k _).trans (Nat.add_le_add_right ih 1)
lemma coordinate_basis_expansion (v : Base) :
    (∑ k : Fin 2, v k • coordinateVector k) = v := by
  ext i
  simp [coordinateVector,Pi.single_apply]
theorem jetPullback_eval {T S : Base → Base}
    (hT : ContDiff ℝ ∞ T) (hS : ContDiff ℝ ∞ S)
    {U : Set Base} (hU : IsOpen U)
    (hinv : ∀ x ∈ U, (fderiv ℝ T x).comp (fderiv ℝ S (T x)) = ContinuousLinearMap.id ℝ Base)
    {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (hrel : ∀ x ∈ U, H x = G (T x))
    (w : List (Fin 2)) (a : Fin 4) (t : ℝ) :
    ∀ x ∈ U, (jetPullback T S w a).eval H (x,t) = jet G w a (T x) := by
  induction w with
  | nil =>
    intro x hx
    change H x a = G (T x) a
    exact congrFun (hrel x hx) a
  | cons i w ih =>
    intro x hx
    have heq : (fun y => (jetPullback T S w a).eval H (y,t)) =ᶠ[𝓝 x]
        (fun y => jet G w a (T y)) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih y hy
    have hs := jet_smooth hG w a
    have hd : fderiv ℝ (fun y => (jetPullback T S w a).eval H (y,t)) x =
        (fderiv ℝ (jet G w a) (T x)).comp (fderiv ℝ T x) := by
      rw [heq.fderiv_eq]
      exact fderiv_comp x (hs.differentiable (by simp) _) (hT.differentiable (by simp) x)
    rw [jetPullback,Expression.eval_sumList,← List.sum_toFinset _ Finset.univ.nodup_toList,
      Finset.toList_toFinset]
    simp only [Expression.eval_mul,Expression.eval,inverseCoordinateCoefficient,lowPosition_lowJet]
    simp_rw [Expression.eval_slow isOpen_univ hU hH (mapsTo_univ _ _) _
      (jetPullback_smooth hT hS w a) hx,hd,ContinuousLinearMap.comp_apply]
    have hsum : (∑ k : Fin 2, (fderiv ℝ S (T x) (coordinateVector i)) k *
        fderiv ℝ (jet G w a) (T x) (fderiv ℝ T x (coordinateVector k))) =
        fderiv ℝ (jet G w a) (T x)
          (fderiv ℝ T x (fderiv ℝ S (T x) (coordinateVector i))) := by
      conv_rhs => rw [← coordinate_basis_expansion (fderiv ℝ S (T x) (coordinateVector i))]
      simp only [map_sum,map_smul,smul_eq_mul]
    rw [hsum]
    have hi := congrArg (fun L : Base →L[ℝ] Base => L (coordinateVector i)) (hinv x hx)
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at hi
    rw [hi]
    rfl
namespace Expression
public def coordinatePullback (T S : Base → Base) (K : LowJet → LowJet) : Expression → Expression
  | .coeff c => .coeff (fun z => c (K z.1,z.2))
  | .atom w a e => (jetPullback T S w a).mul (coordinatePullback T S K e)
  | .add e f => .add (coordinatePullback T S K e) (coordinatePullback T S K f)
lemma coordinatePullback_order (T S : Base → Base) (K : LowJet → LowJet)
    (e : Expression) : (e.coordinatePullback T S K).order ≤ e.order+2 := by
  induction e with
  | coeff c => simp [coordinatePullback,order]
  | atom w a e ih =>
    apply (order_mul_le _ _).trans
    simp only [order]
    exact max_le
      ((jetPullback_order T S w a).trans (by omega)) (ih.trans (by omega))
  | add e f ihe ihf => simp only [coordinatePullback,order] at *; omega
lemma coordinatePullback_smooth {T S : Base → Base} {K : LowJet → LowJet}
    (hT : ContDiff ℝ ∞ T) (hS : ContDiff ℝ ∞ S) (hK : ContDiff ℝ ∞ K)
    {e : Expression} (he : e.SmoothCoeffs univ) :
    (e.coordinatePullback T S K).SmoothCoeffs univ := by
  induction e with
  | coeff c =>
    have hc : ContDiff ℝ ∞ c := contDiffOn_univ.mp (by simpa only [SmoothCoeffs,univ_prod_univ] using he)
    exact (hc.comp ((hK.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
  | atom w a e ih => exact smoothCoeffs_mul (jetPullback_smooth hT hS w a) (ih he)
  | add e f ihe ihf => exact ⟨ihe he.1,ihf he.2⟩
lemma coordinatePullback_eval {T S : Base → Base} {K : LowJet → LowJet}
    (hT : ContDiff ℝ ∞ T) (hS : ContDiff ℝ ∞ S)
    {U : Set Base} (hU : IsOpen U)
    (hinv : ∀ x ∈ U, (fderiv ℝ T x).comp (fderiv ℝ S (T x)) = ContinuousLinearMap.id ℝ Base)
    {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (hrel : ∀ x ∈ U, H x = G (T x))
    (hjet : ∀ x ∈ U, lowJet G (T x) = K (lowJet H x))
    (e : Expression) (t : ℝ) {x : Base} (hx : x ∈ U) :
    (e.coordinatePullback T S K).eval H (x,t) = e.eval G (T x,t) := by
  induction e with
  | coeff c =>
    change c (K (lowJet H x),t) = c (lowJet G (T x),t)
    rw [hjet x hx]
  | atom w a e ih =>
    rw [coordinatePullback,eval_mul,jetPullback_eval hT hS hU hinv hG hH hrel w a t x hx,ih]
    rfl
  | add e f ihe ihf =>
    change (e.coordinatePullback T S K).eval H (x,t)+
      (f.coordinatePullback T S K).eval H (x,t) = _
    rw [ihe,ihf]
    rfl
end Expression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.JetPolynomial
public def coordinateLowJetSubstitution (T S : Base → Base) (J : LowJet) : LowJet :=
  lowJetCoordinateChange S (T (lowPosition J),J)
lemma coordinateLowJetSubstitution_smooth {T S : Base → Base}
    (hT : ContDiff ℝ ∞ T) (hS : ContDiff ℝ ∞ S) :
    ContDiff ℝ ∞ (coordinateLowJetSubstitution T S) :=
  (lowJetCoordinateChange_smooth hS).comp
    ((hT.comp lowPosition.contDiff).prodMk contDiff_id)
lemma inverse_differential_of_local_inverse {T S : Base → Base}
    (hT : ContDiff ℝ ∞ T) (hS : ContDiff ℝ ∞ S) (x : Base)
    (hST : S (T x) = x) (hTS : (T ∘ S) =ᶠ[𝓝 (T x)] id) :
    (fderiv ℝ T x).comp (fderiv ℝ S (T x)) = ContinuousLinearMap.id ℝ Base := by
  have hd := hTS.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp (T x) (hT.differentiable (by simp) _) (hS.differentiable (by simp) _),
    hST,fderiv_id] at hd
  exact hd
namespace Expression
public def localCoordinatePullback (e : Expression) (T S : Base → Base) : Expression :=
  e.coordinatePullback T S (coordinateLowJetSubstitution T S)
lemma localCoordinatePullback_smooth {T S : Base → Base}
    (hT : ContDiff ℝ ∞ T) (hS : ContDiff ℝ ∞ S)
    {e : Expression} (he : e.SmoothCoeffs univ) :
    (e.localCoordinatePullback T S).SmoothCoeffs univ :=
  coordinatePullback_smooth hT hS (coordinateLowJetSubstitution_smooth hT hS) he
lemma localCoordinatePullback_eval {T S : Base → Base}
    (hT : ContDiff ℝ ∞ T) (hS : ContDiff ℝ ∞ S)
    {U : Set Base} (hU : IsOpen U)
    (hST : ∀ x ∈ U, S (T x) = x)
    (hTS : ∀ x ∈ U, (T ∘ S) =ᶠ[𝓝 (T x)] id)
    {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (hrel : ∀ x ∈ U, H x = G (T x))
    (e : Expression) (t : ℝ) {x : Base} (hx : x ∈ U) :
    (e.localCoordinatePullback T S).eval H (x,t) = e.eval G (T x,t) := by
  apply coordinatePullback_eval hT hS hU
    (fun y hy => inverse_differential_of_local_inverse hT hS y (hST y hy) (hTS y hy))
    hG hH hrel _ e t hx
  intro y hy
  have hgerm : H =ᶠ[𝓝 y] (G ∘ T) := by
    filter_upwards [hU.mem_nhds hy] with z hz
    exact hrel z hz
  exact (lowJetCoordinateChange_local_inverse hH hS y (hST y hy) (hTS y hy) hgerm).symm
lemma localCoordinatePullback_eval_germ {T S : Base → Base}
    (hT : ContDiff ℝ ∞ T) (hS : ContDiff ℝ ∞ S)
    {U : Set Base} (hU : IsOpen U)
    (hST : ∀ x ∈ U, S (T x) = x)
    (hTS : ∀ x ∈ U, (T ∘ S) =ᶠ[𝓝 (T x)] id)
    {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    {x : Base} (hx : x ∈ U) (hrel : H =ᶠ[𝓝 x] (G ∘ T))
    (e : Expression) (t : ℝ) :
    (e.localCoordinatePullback T S).eval H (x,t) = e.eval G (T x,t) := by
  have hn : {y | H y = G (T y)} ∩ U ∈ 𝓝 x :=
    Filter.inter_mem hrel (hU.mem_nhds hx)
  obtain ⟨V,hVsub,hV,hxV⟩ := mem_nhds_iff.mp hn
  exact localCoordinatePullback_eval hT hS hV
    (fun y hy => hST y (hVsub hy).2) (fun y hy => hTS y (hVsub hy).2)
    hG hH (fun y hy => (hVsub hy).1) e t hxV
end Expression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set
open scoped ContDiff BigOperators Matrix Topology
namespace ClosedSurfaceR4.JetPolynomial
public abbrev TensorExpression := Fin 3 → Expression
public def tensorCoordinateDerivative (T : Base → Base) (x : Base) :
    SmallModes.Base →L[ℝ] SmallModes.Base :=
  planeCoordinateIsometry.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((fderiv ℝ T x).comp
      planeCoordinateIsometry.symm.toContinuousLinearEquiv.toContinuousLinearMap)
public def tensorCoordinatePullbackValue (T : Base → Base) (x : Base) :
    PhaseMean.Tensor →L[ℝ] PhaseMean.Tensor :=
  PhaseMean.pullback (tensorCoordinateDerivative T x)
public def tensorCoordinateJacobian (T : Base → Base) (k l : Fin 3) (x : Base) : ℝ :=
  let u := fderiv ℝ T x (planeCoordinateIsometry.symm (PhaseMean.firstDirection k))
  let v := fderiv ℝ T x (planeCoordinateIsometry.symm (PhaseMean.secondDirection k))
  ![u 0 * v 0,u 0 * v 1 + u 1 * v 0,u 1 * v 1] l
lemma tensorCoordinateJacobian_smooth {T : Base → Base} (hT : ContDiff ℝ ∞ T)
    (k l : Fin 3) : ContDiff ℝ ∞ (tensorCoordinateJacobian T k l) := by
  have hd (v : Base) (a : Fin 2) : ContDiff ℝ ∞ (fun x => fderiv ℝ T x v a) :=
    contDiff_pi.mp ((hT.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const) a
  fin_cases l
  · exact (hd _ 0).mul (hd _ 0)
  · exact ((hd _ 0).mul (hd _ 1)).add ((hd _ 1).mul (hd _ 0))
  · exact (hd _ 1).mul (hd _ 1)
lemma tensorCoordinateJacobian_sum (T : Base → Base) (x : Base)
    (A : PhaseMean.Tensor) (k : Fin 3) :
    (∑ l : Fin 3, tensorCoordinateJacobian T k l x * A l) =
      tensorCoordinatePullbackValue T x A k := by
  rw [Fin.sum_univ_three]
  let u := fderiv ℝ T x (planeCoordinateIsometry.symm (PhaseMean.firstDirection k))
  let v := fderiv ℝ T x (planeCoordinateIsometry.symm (PhaseMean.secondDirection k))
  change u 0 * v 0 * A 0 + (u 0 * v 1 + u 1 * v 0) * A 1 + u 1 * v 1 * A 2 =
    A 0 * u 0 * v 0 + A 1 * (u 0 * v 1 + u 1 * v 0) + A 2 * u 1 * v 1
  ring
public def tensorJacobianCoefficient (T : Base → Base) (k l : Fin 3) : LowJet × ℝ → ℝ :=
  fun z => tensorCoordinateJacobian T k l (lowPosition z.1)
lemma tensorJacobianCoefficient_smooth {T : Base → Base} (hT : ContDiff ℝ ∞ T)
    (k l : Fin 3) : ContDiff ℝ ∞ (tensorJacobianCoefficient T k l) :=
  (tensorCoordinateJacobian_smooth hT k l).comp (lowPosition.contDiff.comp contDiff_fst)
namespace TensorExpression
public def eval (E : TensorExpression) (G : Base → Space) (z : Base × ℝ) : PhaseMean.Tensor :=
  fun k => (E k).eval G z
public def coordinatePullback (E : TensorExpression) (T S : Base → Base) : TensorExpression :=
  fun k => Expression.sumFinset Finset.univ (fun l : Fin 3 =>
    (Expression.coeff (tensorJacobianCoefficient T k l)).mul ((E l).localCoordinatePullback T S))
lemma coordinatePullback_smooth {T S : Base → Base}
    (hT : ContDiff ℝ ∞ T) (hS : ContDiff ℝ ∞ S)
    {E : TensorExpression} (hE : ∀ k, (E k).SmoothCoeffs univ) (k : Fin 3) :
    (coordinatePullback E T S k).SmoothCoeffs univ := by
  apply Expression.smoothCoeffs_sumFinset
  intro l _
  exact Expression.smoothCoeffs_mul (tensorJacobianCoefficient_smooth hT k l).contDiffOn
    (Expression.localCoordinatePullback_smooth hT hS (hE l))
theorem coordinatePullback_eval {T S : Base → Base}
    (hT : ContDiff ℝ ∞ T) (hS : ContDiff ℝ ∞ S)
    {U : Set Base} (hU : IsOpen U)
    (hST : ∀ x ∈ U, S (T x) = x)
    (hTS : ∀ x ∈ U, (T ∘ S) =ᶠ[𝓝 (T x)] id)
    {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (hrel : ∀ x ∈ U, H x = G (T x))
    (E : TensorExpression) (t : ℝ) {x : Base} (hx : x ∈ U) :
    eval (coordinatePullback E T S) H (x,t) =
      tensorCoordinatePullbackValue T x (eval E G (T x,t)) := by
  funext k
  change (Expression.sumFinset Finset.univ (fun l : Fin 3 =>
    (Expression.coeff (tensorJacobianCoefficient T k l)).mul ((E l).localCoordinatePullback T S))).eval
      H (x,t) = _
  rw [Expression.sumFinset,Expression.eval_sumList,
    ← List.sum_toFinset _ Finset.univ.nodup_toList,Finset.toList_toFinset]
  simp only [Expression.eval_mul,Expression.eval,tensorJacobianCoefficient,lowPosition_lowJet]
  simp_rw [Expression.localCoordinatePullback_eval hT hS hU hST hTS hG hH hrel _ t hx]
  exact tensorCoordinateJacobian_sum T x (eval E G (T x,t)) k
end TensorExpression
namespace Perturbation
public def tensorPolynomialCoordinatePullback {n : ℕ} (P : Fin 3 → Fin n → Expression)
    (T S : Base → Base) : Fin 3 → Fin n → Expression :=
  fun k r => TensorExpression.coordinatePullback (fun l => P l r) T S k
lemma tensorPolynomialCoordinatePullback_smooth {n : ℕ}
    {P : Fin 3 → Fin n → Expression} (hP : ∀ k r, (P k r).SmoothCoeffs univ)
    {T S : Base → Base} (hT : ContDiff ℝ ∞ T) (hS : ContDiff ℝ ∞ S)
    (k : Fin 3) (r : Fin n) :
    (tensorPolynomialCoordinatePullback P T S k r).SmoothCoeffs univ :=
  TensorExpression.coordinatePullback_smooth hT hS (fun l => hP l r) k
lemma coordinatePolynomialValue_eq_tensor_sum {n : ℕ}
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) (G : Base → Space) (t : ℝ) (x : Base) :
    coordinatePolynomialValue P ε G t (planeCoordinateIsometry x) =
      ∑ r : Fin n, ε ^ (r.val+1) • TensorExpression.eval (fun k => P k r) G (x,t) := by
  funext k
  simp only [coordinatePolynomialValue,LinearIsometryEquiv.symm_apply_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,TensorExpression.eval]
theorem tensorPolynomialCoordinatePullback_eval {n : ℕ}
    (P : Fin 3 → Fin n → Expression) {T S : Base → Base}
    (hT : ContDiff ℝ ∞ T) (hS : ContDiff ℝ ∞ S)
    {U : Set Base} (hU : IsOpen U)
    (hST : ∀ x ∈ U, S (T x) = x)
    (hTS : ∀ x ∈ U, (T ∘ S) =ᶠ[𝓝 (T x)] id)
    {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (hrel : ∀ x ∈ U, H x = G (T x))
    (ε t : ℝ) {x : Base} (hx : x ∈ U) :
    coordinatePolynomialValue (tensorPolynomialCoordinatePullback P T S) ε H t
        (planeCoordinateIsometry x) =
      tensorCoordinatePullbackValue T x
        (coordinatePolynomialValue P ε G t (planeCoordinateIsometry (T x))) := by
  rw [coordinatePolynomialValue_eq_tensor_sum,coordinatePolynomialValue_eq_tensor_sum,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul]
  congr 1
  exact TensorExpression.coordinatePullback_eval hT hS hU hST hTS hG hH hrel
    (fun k => P k r) t hx
end Perturbation
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.JetPolynomial
theorem compact_coordinate_representatives
    (e : OpenPartialHomeomorph Base Base)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    {K : Set Base} (hK : IsCompact K) (hKe : K ⊆ e.source) :
    ∃ U : Set Base, IsOpen U ∧ K ⊆ U ∧ U ⊆ e.source ∧
      ∃ T S : Base → Base, ContDiff ℝ ∞ T ∧ ContDiff ℝ ∞ S ∧ EqOn T e U ∧
        (∀ x ∈ U, S (T x) = x) ∧
        (∀ x ∈ U, (T ∘ S) =ᶠ[𝓝 (T x)] id) := by
  obtain ⟨W,hW,hKW,hWe,T,hT,hTe⟩ :=
    CollarVelocity.compact_smooth_extension hK e.open_source hKe he
  have himage : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKe)
  obtain ⟨V,hV,hKV,hVe,S,hS,hSe⟩ :=
    CollarVelocity.compact_smooth_extension himage e.open_target
      (by rintro y ⟨x,hx,rfl⟩; exact e.map_source (hKe hx)) hi
  let U := W ∩ T ⁻¹' V
  have hU : IsOpen U := hW.inter (hV.preimage hT.continuous)
  have hUK : K ⊆ U := by
    intro x hx
    refine ⟨hKW hx,?_⟩
    change T x ∈ V
    rw [hTe (hKW hx)]
    exact hKV (mem_image_of_mem e hx)
  have hST : ∀ x ∈ U, S (T x) = x := by
    intro x hx
    rw [hSe hx.2,hTe hx.1,e.left_inv (hWe hx.1)]
  refine ⟨U,hU,hUK,fun _ hx => hWe hx.1,T,S,hT,hS,
    fun _ hx => hTe hx.1,hST,?_⟩
  intro x hx
  have hn : T x ∈ S ⁻¹' W := by
    change S (T x) ∈ W
    rw [hST x hx]
    exact hx.1
  filter_upwards [hV.mem_nhds hx.2,(hW.preimage hS.continuous).mem_nhds hn] with y hy hsy
  change T (S y) = y
  rw [hTe hsy,hSe hy,e.right_inv (hVe hy)]
theorem compact_tensor_polynomial_pullback {n : ℕ}
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k r, (P k r).SmoothCoeffs univ)
    (e : OpenPartialHomeomorph Base Base)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    {K : Set Base} (hK : IsCompact K) (hKe : K ⊆ e.source) :
    ∃ U : Set Base, IsOpen U ∧ K ⊆ U ∧ U ⊆ e.source ∧
        ∃ P' : Fin 3 → Fin n → Expression, (∀ k r, (P' k r).SmoothCoeffs univ) ∧
          ∀ (G H : Base → Space), ContDiff ℝ ∞ G → ContDiff ℝ ∞ H →
            (∀ x ∈ U, H x = G (e x)) → ∀ (ε t : ℝ) (x : Base), x ∈ U →
              Perturbation.coordinatePolynomialValue P' ε H t (planeCoordinateIsometry x) =
                tensorCoordinatePullbackValue e x
                  (Perturbation.coordinatePolynomialValue P ε G t
                    (planeCoordinateIsometry (e x))) := by
  obtain ⟨U,hU,hKU,hUe,T,S,hT,hS,hTe,hST,hTS⟩ :=
    compact_coordinate_representatives e he hi hK hKe
  refine ⟨U,hU,hKU,hUe,
    Perturbation.tensorPolynomialCoordinatePullback P T S,
    Perturbation.tensorPolynomialCoordinatePullback_smooth hP hT hS,?_⟩
  intro G H hG hH hrel ε t x hx
  have hr : ∀ y ∈ U, H y = G (T y) := by
    intro y hy
    rw [hTe hy]
    exact hrel y hy
  have heq : T =ᶠ[𝓝 x] e := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hTe hy
  have hd : tensorCoordinatePullbackValue T x = tensorCoordinatePullbackValue e x := by
    unfold tensorCoordinatePullbackValue tensorCoordinateDerivative
    rw [heq.fderiv_eq]
  simpa only [hTe hx,hd] using
    Perturbation.tensorPolynomialCoordinatePullback_eval P hT hS hU hST hTS hG hH hr ε t hx
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial
lemma coordinatePartial_mul {a f : Base → ℝ}
    (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (v : Fin 2) (x : Base) :
    coordinatePartial (fun y => a y * f y) v x =
      a x * coordinatePartial f v x + f x * coordinatePartial a v x := by
  change fderiv ℝ (fun y => a y * f y) x (coordinateVector v) = _
  rw [fderiv_fun_mul (ha.differentiable (by simp) x) (hf.differentiable (by simp) x)]
  simp only [add_apply,smul_apply,smul_eq_mul]
  rfl
lemma coordinatePartial_coordinatePartial_mul {a f : Base → ℝ}
    (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (v w : Fin 2) (x : Base) :
    coordinatePartial (coordinatePartial (fun y => a y * f y) w) v x =
      a x * coordinatePartial (coordinatePartial f w) v x +
      coordinatePartial f w x * coordinatePartial a v x +
      coordinatePartial a w x * coordinatePartial f v x +
      f x * coordinatePartial (coordinatePartial a w) v x := by
  have he : coordinatePartial (fun y => a y * f y) w =
      fun y => a y * coordinatePartial f w y + f y * coordinatePartial a w y :=
    funext (coordinatePartial_mul ha hf w)
  change fderiv ℝ (coordinatePartial (fun y => a y * f y) w) x (coordinateVector v) = _
  rw [he,fderiv_fun_add
    ((ha.mul (coordinatePartial_smooth hf w)).differentiable (by simp) x)
    ((hf.mul (coordinatePartial_smooth ha w)).differentiable (by simp) x)]
  simp only [add_apply]
  change coordinatePartial (fun y => a y * coordinatePartial f w y) v x +
      coordinatePartial (fun y => f y * coordinatePartial a w y) v x = _
  rw [coordinatePartial_mul ha (coordinatePartial_smooth hf w),
    coordinatePartial_mul hf (coordinatePartial_smooth ha w)]
  ring
public def scalarJetFirst (a : Base → ℝ) (x : Base) (J : LowJet) (v : Fin 2) (k : Fin 4) : ℝ :=
  a x * J (.inr (firstJetSlot v,k)) + J (.inr (0,k)) * coordinatePartial a v x
public def scalarJetSecond (a : Base → ℝ) (x : Base) (J : LowJet)
    (v w : Fin 2) (k : Fin 4) : ℝ :=
  a x * J (.inr (secondJetSlot v w,k)) +
    J (.inr (firstJetSlot w,k)) * coordinatePartial a v x +
    coordinatePartial a w x * J (.inr (firstJetSlot v,k)) +
    J (.inr (0,k)) * coordinatePartial (coordinatePartial a w) v x
public def lowJetScalarProduct (a : Base → ℝ) (p : Base × LowJet) : LowJet
  | .inl i => p.1 i
  | .inr (w,k) => ![a p.1 * p.2 (.inr (0,k)),
      scalarJetFirst a p.1 p.2 0 k,
      scalarJetFirst a p.1 p.2 1 k,
      scalarJetSecond a p.1 p.2 0 0 k,
      scalarJetSecond a p.1 p.2 0 1 k,
      scalarJetSecond a p.1 p.2 1 0 k,
      scalarJetSecond a p.1 p.2 1 1 k] w
lemma scalarJetFirst_smooth {a : Base → ℝ} (ha : ContDiff ℝ ∞ a)
    (v : Fin 2) (k : Fin 4) :
    ContDiff ℝ ∞ (fun p : Base × LowJet => scalarJetFirst a p.1 p.2 v k) := by
  exact ((ha.comp contDiff_fst).mul
    ((ContinuousLinearMap.proj (.inr (firstJetSlot v,k)) : LowJet →L[ℝ] ℝ).contDiff.comp contDiff_snd)).add
    (((ContinuousLinearMap.proj (.inr (0,k)) : LowJet →L[ℝ] ℝ).contDiff.comp contDiff_snd).mul
      ((coordinatePartial_smooth ha v).comp contDiff_fst))
lemma scalarJetSecond_smooth {a : Base → ℝ} (ha : ContDiff ℝ ∞ a)
    (v w : Fin 2) (k : Fin 4) :
    ContDiff ℝ ∞ (fun p : Base × LowJet => scalarJetSecond a p.1 p.2 v w k) := by
  have hp (i : Fin 7) : ContDiff ℝ ∞ (fun p : Base × LowJet => p.2 (.inr (i,k))) :=
    (ContinuousLinearMap.proj (.inr (i,k)) : LowJet →L[ℝ] ℝ).contDiff.comp contDiff_snd
  exact ((((ha.comp contDiff_fst).mul (hp (secondJetSlot v w))).add
    ((hp (firstJetSlot w)).mul ((coordinatePartial_smooth ha v).comp contDiff_fst))).add
    (((coordinatePartial_smooth ha w).comp contDiff_fst).mul (hp (firstJetSlot v)))).add
    ((hp 0).mul ((coordinatePartial_smooth (coordinatePartial_smooth ha w) v).comp contDiff_fst))
lemma lowJetScalarProduct_smooth {a : Base → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (lowJetScalarProduct a) := by
  apply contDiff_pi.mpr
  intro i
  cases i with
  | inl i =>
    exact (ContinuousLinearMap.proj i : Base →L[ℝ] ℝ).contDiff.comp
      (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Base × LowJet → Base))
  | inr i =>
    rcases i with ⟨w,k⟩
    fin_cases w
    · have hp : ContDiff ℝ ∞
          (fun p : Base × LowJet => p.2 (Sum.inr ((0 : Fin 7),k))) :=
        (ContinuousLinearMap.proj (Sum.inr ((0 : Fin 7),k) : LowIndex) : LowJet →L[ℝ] ℝ).contDiff.comp
          (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Base × LowJet → LowJet))
      exact (ha.comp
        (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Base × LowJet → Base))).mul hp
    · exact scalarJetFirst_smooth ha 0 k
    · exact scalarJetFirst_smooth ha 1 k
    · exact scalarJetSecond_smooth ha 0 0 k
    · exact scalarJetSecond_smooth ha 0 1 k
    · exact scalarJetSecond_smooth ha 1 0 k
    · exact scalarJetSecond_smooth ha 1 1 k
lemma lowJetScalarProduct_eval {a : Base → ℝ} {G : Base → Space}
    (ha : ContDiff ℝ ∞ a) (hG : ContDiff ℝ ∞ G) (x : Base) :
    lowJetScalarProduct a (x,lowJet G x) = lowJet (fun y => a y • G y) x := by
  funext i
  cases i with
  | inl i => rfl
  | inr i =>
    rcases i with ⟨w,k⟩
    have hfirst (v : Fin 2) : scalarJetFirst a x (lowJet G x) v k =
        coordinatePartial (fun y => a y * G y k) v x := by
      rw [coordinatePartial_mul ha (contDiff_pi.mp hG k)]
      simp only [scalarJetFirst,lowJet_first_slot]
      rfl
    have hsecond (v w : Fin 2) : scalarJetSecond a x (lowJet G x) v w k =
        coordinatePartial (coordinatePartial (fun y => a y * G y k) w) v x := by
      rw [coordinatePartial_coordinatePartial_mul ha (contDiff_pi.mp hG k)]
      simp only [scalarJetSecond,lowJet_first_slot,lowJet_second_slot]
      rfl
    fin_cases w
    · rfl
    · exact hfirst 0
    · exact hfirst 1
    · exact hsecond 0 0
    · exact hsecond 0 1
    · exact hsecond 1 0
    · exact hsecond 1 1
public def scalarLowJetSubstitution (a : Base → ℝ) (J : LowJet) : LowJet :=
  lowJetScalarProduct a (lowPosition J,J)
lemma scalarLowJetSubstitution_smooth {a : Base → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (scalarLowJetSubstitution a) :=
  (lowJetScalarProduct_smooth ha).comp (lowPosition.contDiff.prodMk contDiff_id)
@[simp] lemma scalarLowJetSubstitution_eval {a : Base → ℝ} {G : Base → Space}
    (ha : ContDiff ℝ ∞ a) (hG : ContDiff ℝ ∞ G) (x : Base) :
    scalarLowJetSubstitution a (lowJet G x) = lowJet (fun y => a y • G y) x := by
  simpa only [scalarLowJetSubstitution,lowPosition_lowJet] using lowJetScalarProduct_eval ha hG x
public def scalarProductAtom (a : Base → ℝ) : List (Fin 2) → Fin 4 → Expression
  | [],k => .atom [] k (.coeff (fun z => a (lowPosition z.1)))
  | v::w,k => (scalarProductAtom a w k).slow v
lemma scalarProductAtom_smooth {a : Base → ℝ} (ha : ContDiff ℝ ∞ a)
    (w : List (Fin 2)) (k : Fin 4) : (scalarProductAtom a w k).SmoothCoeffs univ := by
  induction w with
  | nil => exact (ha.comp (lowPosition.contDiff.comp contDiff_fst)).contDiffOn
  | cons v w ih => exact Expression.smoothCoeffs_slow isOpen_univ v ih
lemma scalarProductAtom_eval {a : Base → ℝ} {G : Base → Space}
    (ha : ContDiff ℝ ∞ a) (hG : ContDiff ℝ ∞ G)
    (w : List (Fin 2)) (k : Fin 4) (t : ℝ) (x : Base) :
    (scalarProductAtom a w k).eval G (x,t) = jet (fun y => a y • G y) w k x := by
  induction w generalizing x with
  | nil =>
    change G x k * a (lowPosition (lowJet G x)) = a x * G x k
    rw [lowPosition_lowJet]
    ring
  | cons v w ih =>
    rw [scalarProductAtom,Expression.eval_slow isOpen_univ isOpen_univ hG
      (mapsTo_univ _ _) v (scalarProductAtom_smooth ha w k) (mem_univ x) t]
    have he : (fun y => (scalarProductAtom a w k).eval G (y,t)) =
        jet (fun y => a y • G y) w k := funext ih
    rw [he]
    rfl
namespace Expression
public def scalarProductPullback (a : Base → ℝ) : Expression → Expression
  | .coeff c => .coeff (fun z => c (scalarLowJetSubstitution a z.1,z.2))
  | .atom w k e => (scalarProductAtom a w k).mul (scalarProductPullback a e)
  | .add e f => .add (scalarProductPullback a e) (scalarProductPullback a f)
lemma scalarProductPullback_smooth {a : Base → ℝ} (ha : ContDiff ℝ ∞ a)
    {e : Expression} (he : e.SmoothCoeffs univ) :
    (scalarProductPullback a e).SmoothCoeffs univ := by
  induction e with
  | coeff c =>
    have hc : ContDiff ℝ ∞ c :=
      contDiffOn_univ.mp (by simpa only [SmoothCoeffs,univ_prod_univ] using he)
    exact (hc.comp (((scalarLowJetSubstitution_smooth ha).comp contDiff_fst).prodMk
      contDiff_snd)).contDiffOn
  | atom w k e ih => exact smoothCoeffs_mul (scalarProductAtom_smooth ha w k) (ih he)
  | add e f ihe ihf => exact ⟨ihe he.1,ihf he.2⟩
lemma scalarProductPullback_eval {a : Base → ℝ} {G : Base → Space}
    (ha : ContDiff ℝ ∞ a) (hG : ContDiff ℝ ∞ G) (e : Expression) (t : ℝ) (x : Base) :
    (scalarProductPullback a e).eval G (x,t) = e.eval (fun y => a y • G y) (x,t) := by
  induction e with
  | coeff c =>
    change c (scalarLowJetSubstitution a (lowJet G x),t) = _
    rw [scalarLowJetSubstitution_eval ha hG]
    rfl
  | atom w k e ih =>
    rw [scalarProductPullback,eval_mul,scalarProductAtom_eval ha hG,ih]
    rfl
  | add e f ihe ihf =>
    change (scalarProductPullback a e).eval G (x,t) +
      (scalarProductPullback a f).eval G (x,t) = _
    rw [ihe,ihf]
    rfl
end Expression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.JetPolynomial
namespace Expression
public def localizedCoordinatePullback (e : Expression) (T S : Base → Base)
    (a : Base → ℝ) : Expression :=
  (e.localCoordinatePullback T S).scalarProductPullback a
lemma localizedCoordinatePullback_smooth {T S : Base → Base} {a : Base → ℝ}
    (hT : ContDiff ℝ ∞ T) (hS : ContDiff ℝ ∞ S) (ha : ContDiff ℝ ∞ a)
    {e : Expression} (he : e.SmoothCoeffs univ) :
    (e.localizedCoordinatePullback T S a).SmoothCoeffs univ :=
  scalarProductPullback_smooth ha (localCoordinatePullback_smooth hT hS he)
lemma localizedCoordinatePullback_eval {T S : Base → Base} {a : Base → ℝ}
    (hT : ContDiff ℝ ∞ T) (hS : ContDiff ℝ ∞ S) (ha : ContDiff ℝ ∞ a)
    {U : Set Base} (hU : IsOpen U)
    (hST : ∀ x ∈ U, S (T x) = x)
    (hTS : ∀ x ∈ U, (T ∘ S) =ᶠ[𝓝 (T x)] id)
    {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    {x : Base} (hx : x ∈ U)
    (hrel : (fun y => a y • H y) =ᶠ[𝓝 x] (G ∘ T))
    (e : Expression) (t : ℝ) :
    (e.localizedCoordinatePullback T S a).eval H (x,t) = e.eval G (T x,t) := by
  rw [localizedCoordinatePullback,scalarProductPullback_eval ha hH]
  exact localCoordinatePullback_eval_germ hT hS hU hST hTS hG (ha.smul hH) hx hrel e t
end Expression
namespace Perturbation
public def localizedPolynomialPullback {n : ℕ} (P : Fin 3 → Fin n → Expression)
    (T S : Base → Base) (a : Base → ℝ) : Fin 3 → Fin n → Expression :=
  fun k r => (P k r).localizedCoordinatePullback T S a
lemma localizedPolynomialPullback_smooth {n : ℕ} {P : Fin 3 → Fin n → Expression}
    (hP : ∀ k r, (P k r).SmoothCoeffs univ)
    {T S : Base → Base} {a : Base → ℝ}
    (hT : ContDiff ℝ ∞ T) (hS : ContDiff ℝ ∞ S) (ha : ContDiff ℝ ∞ a)
    (k : Fin 3) (r : Fin n) :
    (localizedPolynomialPullback P T S a k r).SmoothCoeffs univ :=
  Expression.localizedCoordinatePullback_smooth hT hS ha (hP k r)
lemma localizedPolynomialPullback_eval {n : ℕ} (P : Fin 3 → Fin n → Expression)
    {T S : Base → Base} {a : Base → ℝ}
    (hT : ContDiff ℝ ∞ T) (hS : ContDiff ℝ ∞ S) (ha : ContDiff ℝ ∞ a)
    {U : Set Base} (hU : IsOpen U)
    (hST : ∀ x ∈ U, S (T x) = x)
    (hTS : ∀ x ∈ U, (T ∘ S) =ᶠ[𝓝 (T x)] id)
    {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    {x : Base} (hx : x ∈ U)
    (hrel : (fun y => a y • H y) =ᶠ[𝓝 x] (G ∘ T)) (ε t : ℝ) :
    coordinatePolynomialValue (localizedPolynomialPullback P T S a) ε H t
        (planeCoordinateIsometry x) =
      coordinatePolynomialValue P ε G t (planeCoordinateIsometry (T x)) := by
  funext k
  simp only [coordinatePolynomialValue,LinearIsometryEquiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro r _
  rw [localizedPolynomialPullback,
    Expression.localizedCoordinatePullback_eval hT hS ha hU hST hTS hG hH hx hrel]
end Perturbation
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base Expression)
open JetPolynomial.Perturbation
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem compact_polynomial_coordinate_read (i j : A.centers) {n : ℕ}
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k r, (P k r).SmoothCoeffs univ)
    {K : Set Base} (hK : IsCompact K)
    (hKe : K ⊆ (transition (i : M) (j : M)).source) :
    ∃ U : Set Base, IsOpen U ∧ K ⊆ U ∧
      U ⊆ (transition (i : M) (j : M)).source ∧
      ∃ P' : Fin 3 → Fin n → Expression, (∀ k r, (P' k r).SmoothCoeffs univ) ∧
        ∀ (F : M → Space), ContMDiff planeModel spaceModel ∞ F →
          ∀ (x : Base), x ∈ U → A.weight i ((chart (i : M)).symm x) ≠ 0 →
            ∀ ε t : ℝ,
              coordinatePolynomialValue P' ε (A.jetChartMap i F) t (JetPolynomial.planeCoordinateIsometry x) =
                coordinatePolynomialValue P ε (A.jetChartMap j F) t
                  (JetPolynomial.planeCoordinateIsometry (transition (i : M) (j : M) x)) := by
  let e := transition (i : M) (j : M)
  have hei : ContDiffOn ℝ ∞ e.symm e.target := by
    have hs : e.symm = transition (j : M) (i : M) := by
      simp [e,transition,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
    rw [hs]
    exact transition_smooth (j : M) (i : M)
  obtain ⟨U₁,hU₁,hKU₁,hU₁e,T,S,hT,hS,hTe,hST,hTS⟩ :=
    JetPolynomial.compact_coordinate_representatives e (transition_smooth (i : M) (j : M)) hei hK hKe
  obtain ⟨U₂,hU₂,hKU₂,hU₂e,a,ha,hae,_,hrel⟩ := A.compact_jetChartMap_transition i j hK hKe
  let U := U₁ ∩ U₂
  refine ⟨U,hU₁.inter hU₂,fun x hx => ⟨hKU₁ hx,hKU₂ hx⟩,
    fun x hx => hU₁e hx.1,localizedPolynomialPullback P T S a,
    localizedPolynomialPullback_smooth hP hT hS ha,?_⟩
  intro F hF x hx hw ε t
  have hgerm : (fun y => a y • A.jetChartMap i F y) =ᶠ[𝓝 x]
      (A.jetChartMap j F ∘ T) := by
    filter_upwards [hrel F x hx.2 hw,hU₁.mem_nhds hx.1] with y hy hyU
    change a y • A.jetChartMap i F y = A.jetChartMap j F (T y)
    rw [hTe hyU]
    exact hy.symm
  have hv := localizedPolynomialPullback_eval P hT hS ha hU₁ hST hTS
    (A.jetChartMap_smooth j hF) (A.jetChartMap_smooth i hF) hx.1 hgerm ε t
  simpa only [hTe hx.1] using hv
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial
public def tensorLinearCoefficient (L : Base → PhaseMean.Tensor →L[ℝ] PhaseMean.Tensor)
    (k l : Fin 3) : LowJet × ℝ → ℝ :=
  fun z => L (lowPosition z.1) (Pi.single l 1) k
lemma tensorLinearCoefficient_smooth
    {L : Base → PhaseMean.Tensor →L[ℝ] PhaseMean.Tensor}
    (hL : ContDiff ℝ ∞ L) (k l : Fin 3) :
    ContDiff ℝ ∞ (tensorLinearCoefficient L k l) := by
  have hs : ContDiff ℝ ∞ (fun x => L x (Pi.single l 1) k) :=
    contDiff_pi.mp (hL.clm_apply contDiff_const) k
  exact hs.comp (lowPosition.contDiff.comp contDiff_fst)
namespace TensorExpression
public def mapLinear (L : Base → PhaseMean.Tensor →L[ℝ] PhaseMean.Tensor)
    (E : TensorExpression) : TensorExpression := fun k =>
  Expression.sumFinset Finset.univ (fun l : Fin 3 =>
    (Expression.coeff (tensorLinearCoefficient L k l)).mul (E l))
lemma mapLinear_smooth {L : Base → PhaseMean.Tensor →L[ℝ] PhaseMean.Tensor}
    (hL : ContDiff ℝ ∞ L) {E : TensorExpression}
    (hE : ∀ k, (E k).SmoothCoeffs univ) (k : Fin 3) :
    (mapLinear L E k).SmoothCoeffs univ := by
  apply Expression.smoothCoeffs_sumFinset
  intro l _
  exact Expression.smoothCoeffs_mul (tensorLinearCoefficient_smooth hL k l).contDiffOn (hE l)
lemma mapLinear_eval (L : Base → PhaseMean.Tensor →L[ℝ] PhaseMean.Tensor)
    (E : TensorExpression) (G : Base → Space) (x : Base) (t : ℝ) :
    eval (mapLinear L E) G (x,t) = L x (eval E G (x,t)) := by
  have hb : (∑ l : Fin 3, (eval E G (x,t)) l • Pi.single l (1 : ℝ)) = eval E G (x,t) := by
    ext k
    simp [Pi.single_apply]
  rw [← hb,map_sum]
  funext k
  change (Expression.sumFinset Finset.univ (fun l : Fin 3 =>
    (Expression.coeff (tensorLinearCoefficient L k l)).mul (E l))).eval G (x,t) = _
  rw [Expression.sumFinset,Expression.eval_sumList,
    ← List.sum_toFinset _ Finset.univ.nodup_toList,Finset.toList_toFinset]
  simp only [Expression.eval_mul,Expression.eval,tensorLinearCoefficient,lowPosition_lowJet,
    map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l _
  exact mul_comm _ _
end TensorExpression
namespace Perturbation
public def mapTensorPolynomial {n : ℕ} (L : Base → PhaseMean.Tensor →L[ℝ] PhaseMean.Tensor)
    (P : Fin 3 → Fin n → Expression) : Fin 3 → Fin n → Expression :=
  fun k r => TensorExpression.mapLinear L (fun l => P l r) k
lemma mapTensorPolynomial_smooth {n : ℕ}
    {L : Base → PhaseMean.Tensor →L[ℝ] PhaseMean.Tensor} (hL : ContDiff ℝ ∞ L)
    {P : Fin 3 → Fin n → Expression} (hP : ∀ k r, (P k r).SmoothCoeffs univ)
    (k : Fin 3) (r : Fin n) : (mapTensorPolynomial L P k r).SmoothCoeffs univ :=
  TensorExpression.mapLinear_smooth hL (fun l => hP l r) k
lemma mapTensorPolynomial_eval {n : ℕ}
    (L : Base → PhaseMean.Tensor →L[ℝ] PhaseMean.Tensor) (P : Fin 3 → Fin n → Expression)
    (ε : ℝ) (G : Base → Space) (t : ℝ) (x : Base) :
    coordinatePolynomialValue (mapTensorPolynomial L P) ε G t (planeCoordinateIsometry x) =
      L x (coordinatePolynomialValue P ε G t (planeCoordinateIsometry x)) := by
  rw [coordinatePolynomialValue_eq_tensor_sum,coordinatePolynomialValue_eq_tensor_sum,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul]
  congr 1
  exact TensorExpression.mapLinear_eval L (fun l => P l r) G x t
end Perturbation
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base Expression)
open JetPolynomial.Perturbation
local instance restoredReadFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance restoredReadFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance restoredReadDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance restoredReadDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance restoredReadSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance restoredReadSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem compact_restored_polynomial_read (i j : A.centers) {n : ℕ}
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k r, (P k r).SmoothCoeffs univ)
    {K : Set Base} (hK : IsCompact K)
    (hKe : K ⊆ (transition (i : M) (j : M)).source) :
    ∃ U : Set Base, IsOpen U ∧ K ⊆ U ∧
      U ⊆ (transition (i : M) (j : M)).source ∧
      ∃ P' : Fin 3 → Fin n → Expression, (∀ k r, (P' k r).SmoothCoeffs univ) ∧
        ∀ (F : M → Space), ContMDiff planeModel spaceModel ∞ F →
          ∀ (x : Base), x ∈ U → A.weight i ((chart (i : M)).symm x) ≠ 0 →
            ∀ ε t : ℝ,
              coordinatePolynomialValue P' ε (A.jetChartMap i F) t
                  (JetPolynomial.planeCoordinateIsometry x) =
                A.tensorChartRead i (A.bundleRestore A.tensorTriv j
                  (fun y => fiberFromThree (coordinatePolynomialValue P ε
                    (A.jetChartMap j F) t (JetPolynomial.planeCoordinateIsometry y)))) x := by
  obtain ⟨U₁,hU₁,hKU₁,hU₁e,Q,hQ,hvalue⟩ :=
    A.compact_polynomial_coordinate_read i j P hP hK hKe
  obtain ⟨U₂,hU₂,hKU₂,hU₂e,L,hL,hLe,_⟩ :=
    A.compact_tensorRestoreTransition i j hK hKe
  refine ⟨U₁ ∩ U₂,hU₁.inter hU₂,fun x hx => ⟨hKU₁ hx,hKU₂ hx⟩,
    fun x hx => hU₁e hx.1,mapTensorPolynomial L Q,
    mapTensorPolynomial_smooth hL hQ,?_⟩
  intro F hF x hx hw ε t
  have hq := hvalue F hF x hx.1 hw ε t
  have hr := A.tensorChartRead_restoreThree i j
    (fun y => coordinatePolynomialValue P ε (A.jetChartMap j F) t
      (JetPolynomial.planeCoordinateIsometry y)) (hU₁e hx.1)
    (A.outer_one i _ (subset_tsupport (A.weight i) hw))
  calc
    _ = L x (coordinatePolynomialValue Q ε (A.jetChartMap i F) t
        (JetPolynomial.planeCoordinateIsometry x)) :=
      mapTensorPolynomial_eval L Q ε (A.jetChartMap i F) t x
    _ = L x (coordinatePolynomialValue P ε (A.jetChartMap j F) t
        (JetPolynomial.planeCoordinateIsometry (transition (i : M) (j : M) x))) :=
      congrArg (L x) hq
    _ = A.tensorRestoreTransition i j x
        (coordinatePolynomialValue P ε (A.jetChartMap j F) t
          (JetPolynomial.planeCoordinateIsometry (transition (i : M) (j : M) x))) :=
      congrArg (fun C : PhaseMean.Tensor →L[ℝ] PhaseMean.Tensor => C
        (coordinatePolynomialValue P ε (A.jetChartMap j F) t
          (JetPolynomial.planeCoordinateIsometry (transition (i : M) (j : M) x)))) (hLe hx.2)
    _ = _ := hr.symm
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base Expression)
open JetPolynomial.Perturbation
local instance restoredPolyFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance restoredPolyFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance restoredPolyDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance restoredPolyDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance restoredPolySectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance restoredPolySectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma tensorChartRead_restore_zero (i j : A.centers) (f : Base → TensorFiber)
    {x : Base} (hx : x ∈ (chart (i : M)).target)
    (hz : A.outer j ((chart (i : M)).symm x) = 0) :
    A.tensorChartRead i (A.bundleRestore A.tensorTriv j f) x = 0 := by
  simp only [tensorChartRead,Function.comp_apply,bundleCutoff,localize,
    indicator_of_mem hx,bundleComponent,bundleRestore,hz,zero_smul,map_zero,smul_zero]
theorem restored_polynomial_representation (i j : A.centers) {n : ℕ}
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k r, (P k r).SmoothCoeffs univ) :
    ∃ P' : Fin 3 → Fin n → Expression, (∀ k r, (P' k r).SmoothCoeffs univ) ∧
      ∀ (F : M → Space), ContMDiff planeModel spaceModel ∞ F →
        ∀ (x : Base), A.chartWeight i x ≠ 0 → ∀ ε t : ℝ,
          coordinatePolynomialValue P' ε (A.jetChartMap i F) t (JetPolynomial.planeCoordinateIsometry x) =
            A.tensorChartRead i (A.bundleRestore A.tensorTriv j
              (fun y => fiberFromThree (coordinatePolynomialValue P ε
                (A.jetChartMap j F) t (JetPolynomial.planeCoordinateIsometry y)))) x := by
  obtain ⟨U,hU,hKU,hUe,Q,hQ,hread⟩ := A.compact_restored_polynomial_read i j P hP
    (A.pairSupport_compact i j) (A.pairSupport_transition i j)
  obtain ⟨χ,hχ,_,_,hχU,hχone⟩ :=
    CollarVelocity.compact_cutoff (A.pairSupport_compact i j) hU hKU
  let L : Base → PhaseMean.Tensor →L[ℝ] PhaseMean.Tensor :=
    fun x => χ x • ContinuousLinearMap.id ℝ PhaseMean.Tensor
  have hL : ContDiff ℝ ∞ L := hχ.smul contDiff_const
  refine ⟨mapTensorPolynomial L Q,mapTensorPolynomial_smooth hL hQ,?_⟩
  intro F hF x hx ε t
  have hxt : x ∈ (chart (i : M)).target := by
    by_contra hn
    exact hx (by simp only [chartWeight,indicator_of_notMem hn])
  have hw : A.weight i ((chart (i : M)).symm x) ≠ 0 := by
    simpa only [chartWeight,indicator_of_mem hxt] using hx
  have hvalue := mapTensorPolynomial_eval L Q ε (A.jetChartMap i F) t x
  rw [hvalue]
  change χ x • coordinatePolynomialValue Q ε (A.jetChartMap i F) t
    (JetPolynomial.planeCoordinateIsometry x) = _
  by_cases hz : A.outer j ((chart (i : M)).symm x) = 0
  · have hzero := A.tensorChartRead_restore_zero i j
      (fun y => fiberFromThree (coordinatePolynomialValue P ε (A.jetChartMap j F) t
        (JetPolynomial.planeCoordinateIsometry y))) hxt hz
    by_cases hxU : x ∈ U
    · rw [hread F hF x hxU hw ε t,hzero,smul_zero]
    · have hχx : χ x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hxU (hχU h))
      rw [hχx,zero_smul,hzero]
  · have hxK : x ∈ A.pairSupport i j := by
      refine ⟨(chart (i : M)).symm x,⟨subset_tsupport _ hw,subset_tsupport _ hz⟩,?_⟩
      exact (chart (i : M)).right_inv hxt
    rw [hχone x hxK,one_smul,hread F hF x (hKU hxK) hw ε t]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial
namespace Expression
lemma eval_sumFinset {ι : Type*} (s : Finset ι) (e : ι → Expression)
    (G : Base → Space) (z : Base × ℝ) :
    (sumFinset s e).eval G z = ∑ i ∈ s, (e i).eval G z := by
  classical
  rw [sumFinset,eval_sumList,← List.sum_toFinset _ s.nodup_toList,
    Finset.toList_toFinset]
end Expression
namespace Perturbation
private lemma sum_fin_zero_extension {α : Type*} [AddCommMonoid α]
    {n N : ℕ} (hnN : n ≤ N) (f : Fin n → α) :
    (∑ r : Fin N, if h : r.val < n then f ⟨r.val,h⟩ else 0) = ∑ r : Fin n, f r := by
  classical
  let g : ℕ → α := fun r => if h : r < n then f ⟨r,h⟩ else 0
  calc
    (∑ r : Fin N, if h : r.val < n then f ⟨r.val,h⟩ else 0) =
        ∑ r ∈ Finset.range N, g r := Fin.sum_univ_eq_sum_range g N
    _ = ∑ r ∈ Finset.range n, g r := by
      symm
      apply Finset.sum_subset (Finset.range_mono hnN)
      intro r _ hr
      have hn : ¬ r < n := fun h => hr (Finset.mem_range.mpr h)
      simp only [g,dif_neg hn]
    _ = ∑ r : Fin n, f r := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro r _
      change (if h : r.val < n then f ⟨r.val,h⟩ else 0) = f r
      rw [dif_pos r.isLt]
public def padTensorPolynomial {n N : ℕ} (P : Fin 3 → Fin n → Expression) :
    Fin 3 → Fin N → Expression :=
  fun k r => if h : r.val < n then P k ⟨r.val,h⟩ else .coeff (fun _ => 0)
lemma padTensorPolynomial_smooth {n N : ℕ} {P : Fin 3 → Fin n → Expression}
    (hP : ∀ k r, (P k r).SmoothCoeffs univ) (k : Fin 3) (r : Fin N) :
    (padTensorPolynomial P k r).SmoothCoeffs univ := by
  unfold padTensorPolynomial
  split
  · exact hP _ _
  · exact contDiffOn_const
lemma padTensorPolynomial_value {n N : ℕ} (P : Fin 3 → Fin n → Expression)
    (hnN : n ≤ N) (ε : ℝ) (G : Base → Space) (t : ℝ) :
    coordinatePolynomialValue (padTensorPolynomial (N := N) P) ε G t =
      coordinatePolynomialValue P ε G t := by
  classical
  funext p k
  change (∑ r : Fin N, ε ^ (r.val+1) * (padTensorPolynomial P k r).eval G
      (planeCoordinateIsometry.symm p,t)) =
    ∑ r : Fin n, ε ^ (r.val+1) * (P k r).eval G (planeCoordinateIsometry.symm p,t)
  calc
    _ = ∑ r : Fin N, if h : r.val < n then
        ε ^ (r.val+1) * (P k ⟨r.val,h⟩).eval G (planeCoordinateIsometry.symm p,t)
        else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : r.val < n
      · simp only [padTensorPolynomial,dif_pos hr]
      · simp only [padTensorPolynomial,dif_neg hr,Expression.eval,mul_zero]
    _ = _ := sum_fin_zero_extension hnN
      (fun r => ε ^ (r.val+1) * (P k r).eval G (planeCoordinateIsometry.symm p,t))
public def polynomialFamilyDegree {ι : Type*} [Fintype ι] (n : ι → ℕ) : ℕ :=
  Finset.univ.sup n
lemma le_polynomialFamilyDegree {ι : Type*} [Fintype ι] (n : ι → ℕ) (i : ι) :
    n i ≤ polynomialFamilyDegree n :=
  Finset.le_sup (f := n) (Finset.mem_univ i)
public def sumTensorPolynomials {ι : Type*} [Fintype ι] {n : ι → ℕ}
    (P : (i : ι) → Fin 3 → Fin (n i) → Expression) :
    Fin 3 → Fin (polynomialFamilyDegree n) → Expression :=
  fun k r => Expression.sumFinset Finset.univ (fun i => padTensorPolynomial (P i) k r)
lemma sumTensorPolynomials_smooth {ι : Type*} [Fintype ι] {n : ι → ℕ}
    {P : (i : ι) → Fin 3 → Fin (n i) → Expression}
    (hP : ∀ i k r, (P i k r).SmoothCoeffs univ) (k : Fin 3)
    (r : Fin (polynomialFamilyDegree n)) :
    (sumTensorPolynomials P k r).SmoothCoeffs univ := by
  apply Expression.smoothCoeffs_sumFinset
  intro i _
  exact padTensorPolynomial_smooth (hP i) k r
lemma sumTensorPolynomials_value {ι : Type*} [Fintype ι] {n : ι → ℕ}
    (P : (i : ι) → Fin 3 → Fin (n i) → Expression)
    (ε : ℝ) (G : Base → Space) (t : ℝ) :
    coordinatePolynomialValue (sumTensorPolynomials P) ε G t =
      ∑ i, coordinatePolynomialValue (P i) ε G t := by
  classical
  funext p k
  simp only [Finset.sum_apply]
  change (∑ r : Fin (polynomialFamilyDegree n), ε ^ (r.val+1) *
      (Expression.sumFinset Finset.univ (fun i => padTensorPolynomial (P i) k r)).eval G
        (planeCoordinateIsometry.symm p,t)) =
    ∑ i, coordinatePolynomialValue (P i) ε G t p k
  simp_rw [Expression.eval_sumFinset,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (congrFun (padTensorPolynomial_value (P i)
    (le_polynomialFamilyDegree n i) ε G t) p) k
end Perturbation
end ClosedSurfaceR4.JetPolynomial
end
end
end OAI

namespace OAI.SM
open scoped Classical ContDiff Topology
open Bundle Manifold
public def m9 : Prop := ∀ {n p q m : OAI.ClosedSurfaceR4.NormalFrame.Vec}, 0 < dotProduct p m → 0 < dotProduct p q → 0 < dotProduct p (OAI.ClosedSurfaceR4.VelocityFrame.first n (OAI.ClosedSurfaceR4.VelocityFrame.normalize p) 1) ∧ 0 < dotProduct q (OAI.ClosedSurfaceR4.VelocityFrame.first n (OAI.ClosedSurfaceR4.VelocityFrame.normalize p) 1)
end OAI.SM

section
open Bundle Manifold
open scoped ContDiff
namespace OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.SM.m9
def H2 : Prop := OAI.SM.m1 → OAI.SM.m2 → OAI.SM.m3 → OAI.SM.m4 → OAI.SM.m5 → OAI.SM.m6 → OAI.SM.m7 → OAI.SM.m8 → OAI.SM.m9 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace OMA.S_mo_78026.Plane M] [IsManifold OMA.S_mo_78026.I₂ ∞ M] [CompactSpace M] (g : Bundle.ContMDiffRiemannianMetric OMA.S_mo_78026.I₂ ∞ OMA.S_mo_78026.Plane (fun p : M ↦ TangentSpace OMA.S_mo_78026.I₂ p)), ∃ F : M → OMA.S_mo_78026.Space, ContMDiff OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ ∞ F ∧ (∀ p, Function.Injective (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p)) ∧ ∀ p (v w : TangentSpace OMA.S_mo_78026.I₂ p), @inner ℝ OMA.S_mo_78026.Space _ (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p v) (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p w) = g.inner p v w
theorem main : H1 → H2 → OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 => h a0 a1 a2 a3 a4 a5 a6 a7 hk
end OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
