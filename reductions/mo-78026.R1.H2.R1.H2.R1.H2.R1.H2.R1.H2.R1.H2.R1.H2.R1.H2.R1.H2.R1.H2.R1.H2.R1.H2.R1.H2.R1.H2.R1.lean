import OMAReductions.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07) & sphere-eversion (9c53f91e); see mo-78026.R1. -/
namespace OAI
section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation
local instance atlasPrimitiveFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance atlasPrimitiveFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance atlasPrimitiveDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance atlasPrimitiveDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance atlasPrimitiveSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance atlasPrimitiveSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M) {n : A.centers → ℕ}
public def normalizedPolynomialDefect
    (P : (i : A.centers) → Fin 3 → Fin (n i) → Expression) (ε δ : ℝ)
    (γ : ∀ x : M, CovariantTwoTensor x) (G : M → Space) : ∀ x : M, CovariantTwoTensor x :=
  (δ^2)⁻¹ • (γ-A.atlasPolynomialMetric P ε G)-γ
public def polynomialMeanTarget
    (P : (i : A.centers) → Fin 3 → Fin (n i) → Expression) (ε δ δ' : ℝ)
    (γ : ∀ x : M, CovariantTwoTensor x) (G : M → Space) : ∀ x : M, CovariantTwoTensor x :=
  (δ^2)⁻¹ • (γ-A.atlasPolynomialMetric P ε G-δ'^2 • γ)
omit [CompactSpace M] in
lemma polynomialMeanTarget_eq
    (P : (i : A.centers) → Fin 3 → Fin (n i) → Expression) (ε δ δ' : ℝ)
    (γ : ∀ x : M, CovariantTwoTensor x) (G : M → Space) :
    A.polynomialMeanTarget P ε δ δ' γ G =
      γ+A.normalizedPolynomialDefect P ε δ γ G-(δ'^2/δ^2) • γ := by
  funext x
  ext v w
  change (δ^2)⁻¹*(γ x v w-A.atlasPolynomialMetric P ε G x v w-δ'^2*γ x v w) =
    γ x v w+((δ^2)⁻¹*(γ x v w-A.atlasPolynomialMetric P ε G x v w)-γ x v w)-
      (δ'^2/δ^2)*γ x v w
  ring
lemma normalizedPolynomialDefect_smooth
    {P : (i : A.centers) → Fin 3 → Fin (n i) → Expression}
    (hP : ∀ i k l, (P i k l).SmoothCoeffs univ) {ε δ : ℝ}
    {γ : ∀ x : M, CovariantTwoTensor x}
    (hγ : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (γ x)))
    {G : M → Space} (hG : ContMDiff planeModel spaceModel ∞ G) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (A.normalizedPolynomialDefect P ε δ γ G x)) :=
  (((hγ.sub_section (A.atlasPolynomialMetric_smooth hP hG ε)).const_smul_section).sub_section hγ)
lemma polynomialMeanTarget_smooth
    {P : (i : A.centers) → Fin 3 → Fin (n i) → Expression}
    (hP : ∀ i k l, (P i k l).SmoothCoeffs univ) {ε δ δ' : ℝ}
    {γ : ∀ x : M, CovariantTwoTensor x}
    (hγ : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (γ x)))
    {G : M → Space} (hG : ContMDiff planeModel spaceModel ∞ G) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (A.polynomialMeanTarget P ε δ δ' γ G x)) :=
  ((hγ.sub_section (A.atlasPolynomialMetric_smooth hP hG ε)).sub_section
    (hγ.const_smul_section (a := δ'^2))).const_smul_section
omit [CompactSpace M] in
lemma normalizedPolynomialDefect_seed
    (P : (i : A.centers) → Fin 3 → Fin (n i) → Expression) (ε : ℝ)
    {F : M → Space} (hF : ContMDiff planeModel spaceModel ∞ F)
    {δ : ℝ} (hδ : δ ≠ 0) (hδ1 : δ^2 ≤ 1) :
    A.normalizedPolynomialDefect P ε δ (inducedTensor F) (Real.sqrt (1-δ^2) • F) =
      (-(δ^2)⁻¹) • A.atlasPolynomialValue P ε (Real.sqrt (1-δ^2) • F) := by
  unfold normalizedPolynomialDefect atlasPolynomialMetric
  rw [inducedTensor_const_smul hF,Real.sq_sqrt (sub_nonneg.mpr hδ1)]
  funext x
  ext v w
  change (δ^2)⁻¹*(inducedTensor F x v w-
    ((1-δ^2)*inducedTensor F x v w+
      A.atlasPolynomialValue P ε (Real.sqrt (1-δ^2) • F) x v w))-inducedTensor F x v w =
        -(δ^2)⁻¹*A.atlasPolynomialValue P ε (Real.sqrt (1-δ^2) • F) x v w
  field_simp
  ring
lemma normalizedPolynomialDefect_after_step
    {P : (i : A.centers) → Fin 3 → Fin (n i) → Expression}
    (hP : ∀ i k l, (P i k l).SmoothCoeffs univ)
    {ε δ δ' s C : ℝ} {m : ℕ} (hδ : δ ≠ 0) (hδ' : δ' ≠ 0)
    {γ : ∀ x : M, CovariantTwoTensor x}
    (hγ : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (γ x)))
    {G G' : M → Space} (hG : ContMDiff planeModel spaceModel ∞ G)
    (hG' : ContMDiff planeModel spaceModel ∞ G')
    (hb : A.TensorWeightedBound s m C
      (A.atlasPolynomialMetric P ε G'-A.atlasPolynomialMetric P ε G-
        δ^2 • A.polynomialMeanTarget P ε δ δ' γ G)) :
    A.TensorWeightedBound s m (C/δ'^2) (A.normalizedPolynomialDefect P ε δ' γ G') := by
  have he : A.normalizedPolynomialDefect P ε δ' γ G' =
      (-(δ'^2)⁻¹) • (A.atlasPolynomialMetric P ε G'-A.atlasPolynomialMetric P ε G-
        δ^2 • A.polynomialMeanTarget P ε δ δ' γ G) := by
    funext x
    ext v w
    change (δ'^2)⁻¹*(γ x v w-A.atlasPolynomialMetric P ε G' x v w)-γ x v w =
      -(δ'^2)⁻¹*(A.atlasPolynomialMetric P ε G' x v w-A.atlasPolynomialMetric P ε G x v w-
        δ^2*((δ^2)⁻¹*(γ x v w-A.atlasPolynomialMetric P ε G x v w-δ'^2*γ x v w)))
    field_simp
    ring
  have hT := A.polynomialMeanTarget_smooth (ε := ε) (δ := δ) (δ' := δ') hP hγ hG
  have hsmooth := ((A.atlasPolynomialMetric_smooth hP hG' ε).sub_section
    (A.atlasPolynomialMetric_smooth hP hG ε)).sub_section
      (hT.const_smul_section (a := δ^2))
  have hh := A.tensorWeightedBound_const_smul hsmooth hb (-(δ'^2)⁻¹)
  rw [← he] at hh
  convert hh using 1
  rw [abs_neg,abs_of_pos (inv_pos.mpr (sq_pos_of_ne_zero hδ'))]
  ring
lemma polynomialMeanTarget_bound
    {P : (i : A.centers) → Fin 3 → Fin (n i) → Expression}
    (hP : ∀ i k l, (P i k l).SmoothCoeffs univ)
    {ε δ δ' s A₀ B₀ : ℝ} {m : ℕ} (hδ : 0 < δ) (hδ' : 0 ≤ δ')
    (hδδ : δ' ≤ δ) (hs : 0 ≤ s) (hA₀ : 0 ≤ A₀)
    {γ : ∀ x : M, CovariantTwoTensor x}
    (hγ : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (γ x)))
    {G : M → Space} (hG : ContMDiff planeModel spaceModel ∞ G)
    (hγb : A.TensorWeightedBound s m A₀ γ)
    (hDb : A.TensorWeightedBound s m B₀ (A.normalizedPolynomialDefect P ε δ γ G)) :
    A.TensorWeightedBound s m (2*A₀+B₀) (A.polynomialMeanTarget P ε δ δ' γ G) := by
  have hr : 0 ≤ δ'^2/δ^2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hr1 : δ'^2/δ^2 ≤ 1 := (div_le_one (sq_pos_of_pos hδ)).2 (by nlinarith)
  have hscaled := A.tensorWeightedBound_const_smul hγ hγb (δ'^2/δ^2)
  have hscaled' : A.TensorWeightedBound s m A₀ ((δ'^2/δ^2) • γ) := by
    intro i
    apply (hscaled i).mono_const
    rw [abs_of_nonneg hr]
    exact mul_le_of_le_one_left hA₀ hr1
  have hD := A.normalizedPolynomialDefect_smooth (ε := ε) (δ := δ) hP hγ hG
  have hsum := A.tensorWeightedBound_add hγ hD hs hγb hDb
  have hsub := A.tensorWeightedBound_sub (hγ.add_section hD)
    (hγ.const_smul_section (a := δ'^2/δ^2)) hs hsum hscaled'
  rw [A.polynomialMeanTarget_eq]
  convert hsub using 1
  ring
omit [CompactSpace M] in
lemma polynomialMeanTarget_distance
    (P : (i : A.centers) → Fin 3 → Fin (n i) → Expression) (ε δ δ' : ℝ)
    (γ : ∀ x : M, CovariantTwoTensor x) (G : M → Space)
    (x : JetPolynomial.Base) {a b : ℝ}
    (hD : ‖A.tensorEncode (A.normalizedPolynomialDefect P ε δ γ G) x‖ ≤ a)
    (hγ : ‖A.tensorEncode γ x‖ ≤ b) :
    ‖A.tensorEncode (A.polynomialMeanTarget P ε δ δ' γ G) x-A.tensorEncode γ x‖ ≤
      a+(δ'^2/δ^2)*b := by
  rw [A.polynomialMeanTarget_eq,A.tensorEncode_sub,A.tensorEncode_add,A.tensorEncode_smul]
  change ‖(A.tensorEncode γ x+A.tensorEncode (A.normalizedPolynomialDefect P ε δ γ G) x-
    (δ'^2/δ^2) • A.tensorEncode γ x)-A.tensorEncode γ x‖ ≤ _
  have he : (A.tensorEncode γ x+A.tensorEncode (A.normalizedPolynomialDefect P ε δ γ G) x-
    (δ'^2/δ^2) • A.tensorEncode γ x)-A.tensorEncode γ x =
    A.tensorEncode (A.normalizedPolynomialDefect P ε δ γ G) x-
      (δ'^2/δ^2) • A.tensorEncode γ x := by abel
  rw [he]
  calc
    _ ≤ ‖A.tensorEncode (A.normalizedPolynomialDefect P ε δ γ G) x‖+
        ‖(δ'^2/δ^2) • A.tensorEncode γ x‖ := norm_sub_le _ _
    _ = ‖A.tensorEncode (A.normalizedPolynomialDefect P ε δ γ G) x‖+
        (δ'^2/δ^2)*‖A.tensorEncode γ x‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    _ ≤ _ := add_le_add hD (mul_le_mul_of_nonneg_left hγ
      (div_nonneg (sq_nonneg _) (sq_nonneg _)))
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma weighted_increment_unscaled {X : M → Space} {τ C : ℝ} {m : ℕ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hC : 0 ≤ C)
    (hX : A.WeightedBound τ m C X) : A.WeightedBound 1 m (C/τ^m) X := by
  intro i j hj x hx
  simp only [one_pow,one_mul]
  exact ((hX i).deriv_le hτ hj hx).trans
    (div_le_div_of_nonneg_left hC (pow_pos hτ _)
      (pow_le_pow_of_le_one hτ.le hτ1 hj))
theorem polynomial_increment_propagation {n : A.centers → ℕ}
    {Pol : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression}
    (hPol : ∀ i k l, (Pol i k l).SmoothCoeffs univ)
    {γ : ∀ x : M, CovariantTwoTensor x}
    (hγ : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (γ x)))
    {F G X : M → Space} (hF : ContMDiff planeModel spaceModel ∞ F)
    (hG : ContMDiff planeModel spaceModel ∞ G) (hX : ContMDiff planeModel spaceModel ∞ X)
    {s τ δ δ' ε c : ℝ} (hs : 0 < s) (hτ : 0 < τ) (hτs : τ ≤ s) (hτ1 : τ ≤ 1)
    (hδ : 0 < δ) (hδ' : 0 < δ')
    (P B E : ℕ → ℝ) (hP : ∀ m, 0 ≤ P m) (hB : ∀ m, 0 ≤ B m)
    (hclose : A.WeightedBound 1 2 c (G-F))
    (hmap : ∀ m, A.ShiftedBound 2 m s (P m) G)
    (hinc : ∀ m, A.WeightedBound τ m (B m*(δ*τ)) X)
    (herr : ∀ m, A.TensorWeightedBound τ m (E m)
      (A.atlasPolynomialMetric Pol ε (G+X)-A.atlasPolynomialMetric Pol ε G-
        δ^2 • A.polynomialMeanTarget Pol ε δ δ' γ G)) :
    A.WeightedBound 1 2 (c+B 2*δ/τ) (G+X-F) ∧
    (∀ m, A.ShiftedBound 2 m τ (P 0+P m+B (2+m)*δ/τ) (G+X)) ∧
    (∀ m, A.TensorWeightedBound τ m (E m/δ'^2)
      (A.normalizedPolynomialDefect Pol ε δ' γ (G+X))) := by
  have htC (m : ℕ) : 0 ≤ B m*(δ*τ) := mul_nonneg (hB m) (mul_nonneg hδ.le hτ.le)
  have hcX := A.weighted_increment_unscaled hτ hτ1 (htC 2) (hinc 2)
  have hcX' : A.WeightedBound 1 2 (B 2*δ/τ) X := by
    convert hcX using 1
    field_simp
  have hc := A.weightedBound_add (hG.sub hF) hX zero_le_one hclose hcX'
  have heq : G+X-F = (G-F)+X := by abel
  rw [heq]
  refine ⟨hc,?_,?_⟩
  · intro m
    have hx := A.weighted_to_shifted hτ hτ1 (htC (2+m)) (hinc (2+m))
    have hx' : A.ShiftedBound 2 m τ (B (2+m)*δ/τ) X := by
      convert hx using 1
      field_simp
    have hm := A.shifted_map_recurrence hG hX (hmap 0) (hmap m) hx'
      hs hτ.le hτs (hP 0) (hP m)
    intro i j hj x
    exact (hm i j hj x).trans (by
      have hr : τ/s ≤ 1 := (div_le_one hs).2 hτs
      have hh := mul_le_of_le_one_left (hP m) hr
      linarith)
  · intro m
    exact A.normalizedPolynomialDefect_after_step hPol hδ.ne' hδ'.ne'
      hγ hG (hG.add hX) (herr m)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
namespace ClosedSurfaceR4.PrimitiveRealization
public def amplitudeExponent (j : ℕ) : ℝ := (1/4)*(6/5 : ℝ)^j
public def scaleExponent (σ : ℝ) (steps j : ℕ) : ℝ := (j : ℝ)*σ/(steps : ℝ)
lemma amplitudeExponent_pos (j : ℕ) : 0 < amplitudeExponent j := by
  unfold amplitudeExponent
  positivity
lemma amplitudeExponent_zero : amplitudeExponent 0 = 1/4 := by
  simp [amplitudeExponent]
lemma amplitudeExponent_succ (j : ℕ) :
    amplitudeExponent (j+1) = (6/5)*amplitudeExponent j := by
  simp only [amplitudeExponent,pow_succ]
  ring
lemma amplitudeExponent_lower (j : ℕ) : 1/4 ≤ amplitudeExponent j := by
  induction j with
  | zero => rw [amplitudeExponent_zero]
  | succ j ih => rw [amplitudeExponent_succ]; linarith
lemma exists_amplitude_steps (R N : ℕ) :
    ∃ steps : ℕ, 1 ≤ steps ∧ (N : ℝ)+R+1 < 2*amplitudeExponent steps := by
  obtain ⟨j,hj⟩ := exists_nat_gt (10*((N : ℝ)+R+1))
  have hpow : 1+(j : ℝ)/5 ≤ (6/5 : ℝ)^j := by
    have h := one_add_mul_le_pow (a := (1/5 : ℝ)) (by norm_num) j
    rw [show 1 + (j : ℝ) / 5 = 1 + (j : ℝ) * (1 / 5) by ring,
        show (6 / 5 : ℝ) ^ j = (1 + 1 / 5) ^ j by norm_num]
    exact h
  refine ⟨j+1,by omega,?_⟩
  rw [amplitudeExponent_succ]
  have hp : 0 < (6/5 : ℝ)^j := by positivity
  dsimp [amplitudeExponent]
  nlinarith
theorem exists_slow_exponent (R N L : ℕ) (hL : N+R < L) (p p₁ : ℝ) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ σ*(p₁+2) < 1 ∧ σ*p < 1/2 ∧
      σ < 1/16 ∧ (L : ℝ)-R-σ*p₁ > N := by
  have hgap : 0 < (L : ℝ)-R-N := by
    have hh : (N : ℝ)+R < L := by exact_mod_cast hL
    linarith
  obtain ⟨η₁,hη₁,_,hb₁⟩ := ExactCorrection.positive_power_threshold (p₁+2) 1 1
    zero_lt_one zero_lt_one
  obtain ⟨η₂,hη₂,_,hb₂⟩ := ExactCorrection.positive_power_threshold p 1 (1/2)
    zero_lt_one (by norm_num)
  obtain ⟨η₃,hη₃,_,hb₃⟩ := ExactCorrection.positive_power_threshold p₁ 1
    ((L : ℝ)-R-N) zero_lt_one hgap
  let η := min (1/32) (min η₁ (min η₂ η₃))
  have hη : 0 < η := lt_min (by norm_num) (lt_min hη₁ (lt_min hη₂ hη₃))
  let σ := η/2
  have hσ : 0 < σ := half_pos hη
  have hση : σ < η := half_lt_self hη
  have hσ32 : σ < 1/32 := hση.trans_le (min_le_left _ _)
  have hσ₁ : σ < η₁ := hση.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hσ₂ : σ < η₂ := hση.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hσ₃ : σ < η₃ := hση.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h₁ := hb₁ σ hσ hσ₁
  have h₂ := hb₂ σ hσ hσ₂
  have h₃ := hb₃ σ hσ hσ₃
  simp only [Real.rpow_one] at h₁ h₂ h₃
  refine ⟨σ,hσ,by linarith,by linarith,by linarith,by linarith,by linarith⟩
lemma scaleExponent_bounds {σ : ℝ} (hσ : 0 < σ) {steps j : ℕ}
    (hs : 1 ≤ steps) (hj : j ≤ steps) :
    0 ≤ scaleExponent σ steps j ∧ scaleExponent σ steps j ≤ σ := by
  have hs' : 0 < (steps : ℝ) := by exact_mod_cast (by omega : 0 < steps)
  have hj' : (j : ℝ) ≤ steps := by exact_mod_cast hj
  unfold scaleExponent
  constructor
  · positivity
  · apply (div_le_iff₀ hs').mpr
    nlinarith
lemma scaleExponent_step {σ : ℝ} {steps j : ℕ} :
    scaleExponent σ steps (j+1)-scaleExponent σ steps j = σ/(steps : ℝ) := by
  simp only [scaleExponent,Nat.cast_add,Nat.cast_one]
  ring
theorem slow_step_positive_powers {σ : ℝ} (hσ : 0 < σ) (hσsmall : σ < 1/16)
    {steps j : ℕ} (hs : 1 ≤ steps) (hj : j < steps) :
    0 < 3*amplitudeExponent j-scaleExponent σ steps (j+1)-2*amplitudeExponent (j+1) ∧
    0 < amplitudeExponent j-2*scaleExponent σ steps (j+1) ∧
    0 < min (σ/(steps : ℝ)) (1/2) := by
  have he := (scaleExponent_bounds hσ hs (Nat.succ_le_of_lt hj)).2
  have hd := amplitudeExponent_lower j
  have hs' : 0 < (steps : ℝ) := by exact_mod_cast (by omega : 0 < steps)
  rw [amplitudeExponent_succ]
  refine ⟨by linarith,by linarith,lt_min (div_pos hσ hs') (by norm_num)⟩
theorem exists_step_accuracy {κ : ℝ} (hκ : 0 < κ) (j : ℕ) :
    ∃ q : ℕ, amplitudeExponent j+κ*q > 2*amplitudeExponent (j+1) := by
  obtain ⟨q,hq⟩ := exists_nat_gt ((2*amplitudeExponent (j+1)-amplitudeExponent j)/κ)
  refine ⟨q,?_⟩
  have hh := (div_lt_iff₀ hκ).mp hq
  nlinarith
theorem slow_parameter_bound {σ p z : ℝ} (hσ : 0 < σ) (hp : 0 ≤ p)
    (hσp : σ*p < 1/2) (hz : 0 < z) (hz1 : z ≤ 1)
    {steps j : ℕ} (hs : 1 ≤ steps) (hj : j < steps) :
    z^(scaleExponent σ steps (j+1))/z^(scaleExponent σ steps j)+
      z/(z^(scaleExponent σ steps (j+1)))^p ≤
        2*z^(min (σ/(steps : ℝ)) (1/2)) := by
  let κ := min (σ/(steps : ℝ)) (1/2)
  have hscale := (scaleExponent_bounds hσ hs (Nat.succ_le_of_lt hj)).2
  have hgap : κ ≤ 1-scaleExponent σ steps (j+1)*p := by
    have hm := mul_le_mul_of_nonneg_right hscale hp
    have hk : κ ≤ 1/2 := min_le_right _ _
    linarith
  have hfirst : z^(σ/(steps : ℝ)) ≤ z^κ :=
    Real.rpow_le_rpow_of_exponent_ge hz hz1 (min_le_left _ _)
  have hsecond : z^(1-scaleExponent σ steps (j+1)*p) ≤ z^κ :=
    Real.rpow_le_rpow_of_exponent_ge hz hz1 hgap
  rw [← Real.rpow_sub hz,scaleExponent_step,← Real.rpow_mul hz.le]
  have hratio (a : ℝ) : z/z^a = z^(1-a) := by
    rw [Real.rpow_sub hz,Real.rpow_one]
  rw [hratio]
  linarith
theorem normalized_slow_error_threshold {d d' b κ C e : ℝ} {q : ℕ}
    (hC : 0 ≤ C) (he : 0 < e)
    (ha : 0 < d+κ*q-2*d') (hb : 0 < 3*d-b-2*d') :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1 ∧ ∀ z : ℝ, 0 < z → z < ζ →
      ∀ η : ℝ, 0 ≤ η → η ≤ 2*z^κ →
      (C*(z^d*η^q+(z^d)^3/z^b))/(z^d')^2 < e := by
  obtain ⟨ζ₁,hζ₁,hζ₁1,h₁⟩ := ExactCorrection.positive_power_threshold
    (C*2^q) (d+κ*q-2*d') (e/2) ha (half_pos he)
  obtain ⟨ζ₂,hζ₂,_,h₂⟩ := ExactCorrection.positive_power_threshold
    C (3*d-b-2*d') (e/2) hb (half_pos he)
  refine ⟨min ζ₁ ζ₂,lt_min hζ₁ hζ₂,(min_le_left _ _).trans hζ₁1,?_⟩
  intro z hz hzζ η hη hηb
  have hpa : z^d*(z^κ)^q/(z^d')^2 = z^(d+κ*q-2*d') := by
    simpa only [Real.rpow_zero,div_one,Real.rpow_natCast,sub_zero] using
      ExactCorrection.scale_ratio_power hz d κ 0 (q : ℝ) d'
  have hpb := ExactCorrection.scale_cubic_quotient hz d b d'
  have hbound : (C*(z^d*η^q+(z^d)^3/z^b))/(z^d')^2 ≤
      (C*2^q)*z^(d+κ*q-2*d')+C*z^(3*d-b-2*d') := by
    calc
      _ ≤ (C*(z^d*(2*z^κ)^q+(z^d)^3/z^b))/(z^d')^2 := by
        gcongr
      _ = (C*2^q)*(z^d*(z^κ)^q/(z^d')^2)+
          C*(((z^d)^3/z^b)/(z^d')^2) := by rw [mul_pow]; ring
      _ = _ := by rw [hpa,hpb]
  exact hbound.trans_lt (by
    have h₁' := h₁ z hz (hzζ.trans_le (min_le_left _ _))
    have h₂' := h₂ z hz (hzζ.trans_le (min_le_right _ _))
    linarith)
end ClosedSurfaceR4.PrimitiveRealization
end
end

section
noncomputable section
namespace ClosedSurfaceR4.PrimitiveRealization
lemma normalized_slow_error_profile {z d d' b κ a η C : ℝ} {q : ℕ}
    (hz : 0 < z) (hz1 : z ≤ 1) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hηb : η ≤ 2*z^κ)
    (ha : a ≤ d+κ*q-2*d') (hb : a ≤ 3*d-b-2*d') :
    (C*(z^d*η^q+(z^d)^3/z^b))/(z^d')^2 ≤ C*(2^q+1)*z^a := by
  have hpa : z^d*(z^κ)^q/(z^d')^2 = z^(d+κ*q-2*d') := by
    simpa only [Real.rpow_zero,div_one,Real.rpow_natCast,sub_zero] using
      ExactCorrection.scale_ratio_power hz d κ 0 (q : ℝ) d'
  have hpb := ExactCorrection.scale_cubic_quotient hz d b d'
  calc
    _ ≤ (C*(z^d*(2*z^κ)^q+(z^d)^3/z^b))/(z^d')^2 := by gcongr
    _ = C*2^q*z^(d+κ*q-2*d')+C*z^(3*d-b-2*d') := by
      rw [mul_pow]
      calc
        _ = (C*2^q)*(z^d*(z^κ)^q/(z^d')^2)+C*(((z^d)^3/z^b)/(z^d')^2) := by ring
        _ = _ := by rw [hpa,hpb]
    _ ≤ C*2^q*z^a+C*z^a := add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hz hz1 ha)
        (mul_nonneg hC (pow_nonneg (by norm_num) _)))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hz hz1 hb) hC)
    _ = _ := by ring
lemma slow_parameter_bound_of_exponents {z b b' : ℝ} {loss : ℕ}
    (hz : 0 < z) (hz1 : z ≤ 1) :
    z^b'/z^b+z/(z^b')^loss ≤ 2*z^(min (b'-b) (1-b'*loss)) := by
  have hfirst : z^b'/z^b = z^(b'-b) := (Real.rpow_sub hz _ _).symm
  have hsecond : z/(z^b')^loss = z^(1-b'*(loss : ℝ)) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hz.le,Real.rpow_sub hz,Real.rpow_one]
  rw [hfirst,hsecond]
  have h₁ := Real.rpow_le_rpow_of_exponent_ge hz hz1
    (min_le_left (b'-b) (1-b'*loss))
  have h₂ := Real.rpow_le_rpow_of_exponent_ge hz hz1
    (min_le_right (b'-b) (1-b'*loss))
  linarith
end ClosedSurfaceR4.PrimitiveRealization
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation WeightedEstimates PrimitiveRealization
local instance slowPolynomialFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance slowPolynomialFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance slowPolynomialDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance slowPolynomialDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance slowPolynomialSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance slowPolynomialSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem polynomial_slow_step (data : MetricGoodPhaseData g F)
    {n : data.A.centers → ℕ}
    (Pol : ∀ i : data.A.centers, Fin 3 → Fin (n i) → Expression)
    (hPol : ∀ i k l, (Pol i k l).SmoothCoeffs univ)
    (hF : ContMDiff planeModel spaceModel ∞ F) :
    ∃ loss : ℕ, ∀ (b b' d d' a u : ℝ), 0 ≤ b → b < b' → b'*(loss : ℝ) < 1 →
      2*b' < d → d < d' → 2*d' < 3*d-b' → 0 < a → 0 < u →
    ∀ (P D : ℕ → ℝ) (L : ℝ), (∀ m, 0 ≤ P m) → (∀ m, 0 ≤ D m) → 0 ≤ L →
      (∀ m, data.A.ShiftedBound 2 m 1 (P m) F) →
    ∃ (a' η L' : ℝ) (P' D' : ℕ → ℝ), 0 < a' ∧ 0 < η ∧ η ≤ 1 ∧ 0 ≤ L' ∧
      (∀ m, 0 ≤ P' m) ∧ (∀ m, 0 ≤ D' m) ∧
    ∀ z : ℝ, 0 < z → z < η → ∀ G : M → Space,
      ContMDiff planeModel spaceModel ∞ G →
      data.A.WeightedBound 1 3 (L*z^u) (G-F) →
      (∀ m, data.A.ShiftedBound 2 m (z^b) (P m) G) →
      (∀ m, data.A.TensorWeightedBound (z^b) m (D m*z^a)
        (data.A.normalizedPolynomialDefect Pol z (z^d) g.inner G)) →
      ∃ G' : M → Space, ContMDiff planeModel spaceModel ∞ G' ∧
        data.A.WeightedBound 1 3 (L'*z^(min u (d-2*b'))) (G'-F) ∧
        (∀ m, data.A.ShiftedBound 2 m (z^b') (P' m) G') ∧
        (∀ m, data.A.TensorWeightedBound (z^b') m (D' m*z^a')
          (data.A.normalizedPolynomialDefect Pol z (z^d') g.inner G')) := by
  classical
  obtain ⟨loss,hstep⟩ := data.polynomial_small_increment Pol hPol hF
  refine ⟨loss,?_⟩
  intro b b' d d' a u hb hbb hloss hbd2 hdd hcubic ha hu P D L hP hD hL hPF
  have hbd : b' < d := by linarith
  let κ : ℝ := min (b'-b) (1-b'*(loss : ℝ))
  have hκ : 0 < κ := lt_min (sub_pos.mpr hbb) (sub_pos.mpr hloss)
  obtain ⟨q,hq⟩ := exists_nat_gt ((2*d'-d)/κ)
  have hlinear : 0 < d+κ*(q+1)-2*d' := by
    have hh := (div_lt_iff₀ hκ).mp hq
    nlinarith
  let a' := min (d+κ*(q+1)-2*d') (3*d-b'-2*d')
  have ha' : 0 < a' := lt_min hlinear (by linarith)
  choose K hK hKg using fun m => data.A.exists_bundle_bound data.A.tensorTriv
    data.A.tensorTriv_domain m g.contMDiff
  let C : ℕ → ℝ := fun m => 1+2*K m+D m
  have hC (m : ℕ) : 1 ≤ C m := by
    dsimp [C]
    linarith [hK m,hD m]
  obtain ⟨r,hr,hprof⟩ := hstep P hP hPF q
  obtain ⟨ρ,η₀,B,T,hρ,hη₀,hη₀1,hB,hT,hsolve⟩ := hprof C hC
  obtain ⟨η₁,hη₁,_,h₁⟩ := ExactCorrection.positive_power_threshold L u ρ hu hρ
  obtain ⟨η₂,hη₂,_,h₂⟩ := ExactCorrection.positive_power_threshold (D 0) a (r/4) ha (by positivity)
  obtain ⟨η₃,hη₃,_,h₃⟩ := ExactCorrection.positive_power_threshold (K 0) (2*d'-2*d)
    (r/4) (by linarith) (by positivity)
  obtain ⟨η₄,hη₄,_,h₄⟩ := ExactCorrection.positive_power_threshold 2 κ η₀ hκ hη₀
  let η := min 1 (min η₁ (min η₂ (min η₃ η₄)))
  have hη : 0 < η := lt_min zero_lt_one (lt_min hη₁ (lt_min hη₂ (lt_min hη₃ hη₄)))
  let P' : ℕ → ℝ := fun m => P 0+P m+B (2+m)
  let D' : ℕ → ℝ := fun m => T m*(2^(q+1)+1)
  refine ⟨a',η,L+B 3,P',D',ha',hη,min_le_left _ _,add_nonneg hL (hB 3),
    fun m => add_nonneg (add_nonneg (hP 0) (hP m)) (hB (2+m)),
    fun m => mul_nonneg (hT m) (by positivity),?_⟩
  intro z hz hzη G hG hclose hmap hdefect
  have hclose2 : data.A.WeightedBound 1 2 (L*z^u) (G-F) :=
    fun i => (hclose i).mono_order (by omega)
  have hz1 : z ≤ 1 := hzη.le.trans (min_le_left _ _)
  have hzη₁ : z < η₁ := hzη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hzη₂ : z < η₂ := hzη.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hzη₃ : z < η₃ := hzη.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hzη₄ : z < η₄ := hzη.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hs : 0 < z^b := Real.rpow_pos_of_pos hz _
  have hτ : 0 < z^b' := Real.rpow_pos_of_pos hz _
  have hδ : 0 < z^d := Real.rpow_pos_of_pos hz _
  have hδ' : 0 < z^d' := Real.rpow_pos_of_pos hz _
  have hs1 : z^b ≤ 1 := Real.rpow_le_one hz.le hz1 hb
  have hτs : z^b' ≤ z^b := Real.rpow_le_rpow_of_exponent_ge hz hz1 hbb.le
  have hτ1 : z^b' ≤ 1 := hτs.trans hs1
  have hδτ : z^d ≤ z^b' := Real.rpow_le_rpow_of_exponent_ge hz hz1 hbd.le
  have hδδ : z^d' ≤ z^d := Real.rpow_le_rpow_of_exponent_ge hz hz1 hdd.le
  have hza : z^a ≤ 1 := Real.rpow_le_one hz.le hz1 ha.le
  let H := data.A.polynomialMeanTarget Pol z (z^d) (z^d') g.inner G
  have hH := data.A.polynomialMeanTarget_smooth (ε := z) (δ := z^d) (δ' := z^d') hPol g.contMDiff hG
  have hHs : ∀ x v w, H x v w = H x w v := by
    intro x v w
    change ((z^d)^2)⁻¹*(g.inner x v w-data.A.atlasPolynomialMetric Pol z G x v w-
      (z^d')^2*g.inner x v w) =
      ((z^d)^2)⁻¹*(g.inner x w v-data.A.atlasPolynomialMetric Pol z G x w v-
        (z^d')^2*g.inner x w v)
    rw [g.symm x v w,data.A.atlasPolynomialMetric_symmetric Pol z G x v w]
  have hHbound (m : ℕ) : data.A.TensorWeightedBound (z^b) m (C m) H := by
    have hbase : data.A.TensorWeightedBound (z^b) m (K m) g.inner :=
      fun i => (hKg m i).shrink_scale hs.le hs1
    have hd := data.A.polynomialMeanTarget_bound hPol hδ hδ'.le hδδ hs.le (hK m)
      g.contMDiff hG hbase (hdefect m)
    intro i
    apply (hd i).mono_const
    dsimp [C]
    have hh := mul_le_of_le_one_right (hD m) hza
    linarith
  have hratio : (z^d')^2/(z^d)^2 = z^(2*d'-2*d) := by
    rw [← Real.rpow_mul_natCast hz.le,← Real.rpow_mul_natCast hz.le,← Real.rpow_sub hz]
    congr 1
    ring
  have hHnear (x : JetPolynomial.Base) :
      ‖data.A.tensorEncode H x-data.A.tensorEncode g.inner x‖ ≤ r/2 := by
    have hnorm := (data.A.tensorEncode_bound
      (data.A.normalizedPolynomialDefect_smooth (ε := z) (δ := z^d) hPol g.contMDiff hG)
      hs (mul_nonneg (hD 0) (Real.rpow_nonneg hz.le _)) (hdefect 0)).norm_le (mem_univ x)
    have hnormg := (data.A.tensorEncode_bound g.contMDiff zero_lt_one (hK 0) (hKg 0)).norm_le (mem_univ x)
    have hh := data.A.polynomialMeanTarget_distance Pol z (z^d) (z^d') g.inner G x hnorm hnormg
    rw [hratio] at hh
    dsimp [H]
    exact hh.trans (by
      have hd := h₂ z hz hzη₂
      have hg := h₃ z hz hzη₃
      nlinarith)
  let ratio := z^b'/z^b+z/(z^b')^loss
  have hratio0 : 0 ≤ ratio := add_nonneg (div_nonneg hτ.le hs.le)
    (div_nonneg hz.le (pow_nonneg hτ.le _))
  have hratioB : ratio ≤ 2*z^κ := slow_parameter_bound_of_exponents hz hz1
  have hratioη : ratio ≤ η₀ := hratioB.trans (h₄ z hz hzη₄).le
  obtain ⟨X,hX,hXb,hXe⟩ := hsolve G hG (L*z^u)
    (mul_nonneg hL (Real.rpow_nonneg hz.le _)) (h₁ z hz hzη₁) hclose2
    ⟨z^b,hs.le⟩ hs hs1 hmap H hH hHs hHnear hHbound
    (z^b') (z^d) z hτ hτs hz.le hz1 hratioη hδ hδτ
  have hprop := data.A.polynomial_increment_propagation hPol g.contMDiff hF hG hX
    hs hτ hτs hτ1 hδ hδ' P B
    (fun m => T m*(z^d*ratio^(q+1)+(z^d)^3/z^b')) hP hB hclose2 hmap hXb hXe
  have hX3 := data.A.weighted_increment_unscaled hτ hτ1
    (mul_nonneg (hB 3) (mul_nonneg hδ.le hτ.le)) (hXb 3)
  have hX3' : data.A.WeightedBound 1 3 (B 3*z^(d-2*b')) X := by
    have heq : B 3*(z^d*z^b')/(z^b')^3 = B 3*z^(d-2*b') := by
      rw [← Real.rpow_mul_natCast hz.le,← Real.rpow_add hz, mul_div_assoc,← Real.rpow_sub hz]
      congr 2
      ring
    simpa only [heq] using hX3
  have hclose3 := data.A.weightedBound_add (hG.sub hF) hX zero_le_one hclose hX3'
  change data.A.WeightedBound 1 3 (L*z^u+B 3*z^(d-2*b')) ((G-F)+X) at hclose3
  have hadd : (G-F)+X = G+X-F := by abel
  rw [hadd] at hclose3
  refine ⟨G+X,hG.add hX,?_,?_,?_⟩
  · intro i
    apply (hclose3 i).mono_const
    have hu' := Real.rpow_le_rpow_of_exponent_ge hz hz1 (min_le_left u (d-2*b'))
    have hd' := Real.rpow_le_rpow_of_exponent_ge hz hz1 (min_le_right u (d-2*b'))
    exact (add_le_add (mul_le_mul_of_nonneg_left hu' hL)
      (mul_le_mul_of_nonneg_left hd' (hB 3))).trans_eq (by ring)
  · intro m i j hj x
    apply (hprop.2.1 m i j hj x).trans
    change P 0+P m+B (2+m)*z^d/z^b' ≤ P 0+P m+B (2+m)
    rw [mul_div_assoc,← Real.rpow_sub hz]
    have hh := Real.rpow_le_one hz.le hz1 (sub_nonneg.mpr hbd.le)
    linarith [mul_le_of_le_one_right (hB (2+m)) hh]
  · intro m i
    apply (hprop.2.2 m i).mono_const
    exact normalized_slow_error_profile hz hz1 (hT m) hratio0 hratioB
      (by simpa only [Nat.cast_add,Nat.cast_one] using
        (min_le_left (d+κ*(q+1)-2*d') (3*d-b'-2*d')))
      (min_le_right _ _)
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.PrimitiveRealization
open WeightedEstimates PhaseMean
public def normalizedMeanDefect (δ : ℝ) (γ P : SmallModes.Base → Tensor) :
    SmallModes.Base → Tensor := fun x => (δ^2)⁻¹ • (γ x-P x)-γ x
public def primitiveMeanTarget (δ δ' : ℝ) (γ P : SmallModes.Base → Tensor) :
    SmallModes.Base → Tensor := fun x => (δ^2)⁻¹ • (γ x-P x-δ'^2 • γ x)
lemma primitiveMeanTarget_eq (δ δ' : ℝ) (γ P : SmallModes.Base → Tensor) :
    primitiveMeanTarget δ δ' γ P = fun x =>
      γ x + normalizedMeanDefect δ γ P x - (δ'^2 / δ^2) • γ x := by
  ext x k
  simp only [primitiveMeanTarget,normalizedMeanDefect,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul]
  ring
lemma primitiveMeanTarget_smooth {δ δ' : ℝ} {γ P : SmallModes.Base → Tensor}
    (hγ : ContDiff ℝ ∞ γ) (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (primitiveMeanTarget δ δ' γ P) :=
  ((hγ.sub hP).sub (hγ.const_smul (δ'^2))).const_smul _
lemma normalizedMeanDefect_smooth {δ : ℝ} {γ P : SmallModes.Base → Tensor}
    (hγ : ContDiff ℝ ∞ γ) (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (normalizedMeanDefect δ γ P) :=
  ((hγ.sub hP).const_smul _).sub hγ
lemma primitiveMeanTarget_identity {δ δ' : ℝ} (hδ : δ ≠ 0)
    (γ P : SmallModes.Base → Tensor) :
    (δ^2 : ℝ) • primitiveMeanTarget δ δ' γ P = γ-P-(δ'^2 : ℝ) • γ := by
  ext x k
  simp only [primitiveMeanTarget,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
lemma primitiveMeanTarget_distance {δ δ' : ℝ} {γ P : SmallModes.Base → Tensor}
    {x : SmallModes.Base} {a b : ℝ}
    (hD : ‖normalizedMeanDefect δ γ P x‖ ≤ a) (hγ : ‖γ x‖ ≤ b) :
    ‖primitiveMeanTarget δ δ' γ P x - γ x‖ ≤ a + (δ'^2 / δ^2) * b := by
  have hid : primitiveMeanTarget δ δ' γ P x - γ x =
      normalizedMeanDefect δ γ P x - (δ'^2 / δ^2) • γ x := by
    rw [primitiveMeanTarget_eq]
    ext k
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hid]
  calc
    _ ≤ ‖normalizedMeanDefect δ γ P x‖ + ‖(δ'^2 / δ^2) • γ x‖ := norm_sub_le _ _
    _ = ‖normalizedMeanDefect δ γ P x‖ + (δ'^2 / δ^2) * ‖γ x‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg δ') (sq_nonneg δ))]
    _ ≤ _ := add_le_add hD (mul_le_mul_of_nonneg_left hγ
      (div_nonneg (sq_nonneg δ') (sq_nonneg δ)))
lemma primitiveMeanTarget_bound {U : Set SmallModes.Base} (hU : IsOpen U)
    {γ P : SmallModes.Base → Tensor} (hγ : ContDiff ℝ ∞ γ) (hP : ContDiff ℝ ∞ P)
    {δ δ' s A B : ℝ} {m : ℕ} (hδ : 0 < δ) (hδ' : 0 ≤ δ') (hδδ : δ' ≤ δ)
    (hs : 0 ≤ s) (hA : 0 ≤ A)
    (hγb : WeightedBound U s m A γ)
    (hDb : WeightedBound U s m B (normalizedMeanDefect δ γ P)) :
    WeightedBound U s m (2*A+B) (primitiveMeanTarget δ δ' γ P) := by
  have hr : 0 ≤ δ'^2 / δ^2 := div_nonneg (sq_nonneg δ') (sq_nonneg δ)
  have hr1 : δ'^2 / δ^2 ≤ 1 := (div_le_one (sq_pos_of_pos hδ)).2 (by nlinarith)
  have hscaled := hγb.const_smul hU.uniqueDiffOn hγ.contDiffOn (δ'^2 / δ^2)
  have hscaled' : WeightedBound U s m A (fun x => (δ'^2 / δ^2) • γ x) := by
    apply hscaled.mono_const
    rw [abs_of_nonneg hr]
    exact mul_le_of_le_one_left hA hr1
  have hD := normalizedMeanDefect_smooth (δ := δ) hγ hP
  have hb := (hγb.add hU.uniqueDiffOn hs hγ.contDiffOn hD.contDiffOn hDb).sub
    hU.uniqueDiffOn hs (hγ.add hD).contDiffOn (hγ.const_smul _).contDiffOn hscaled'
  have he : A+B+A = 2*A+B := by ring
  rw [he] at hb
  exact hb.congr (fun x _ => congrFun (primitiveMeanTarget_eq δ δ' γ P) x)
lemma normalizedMeanDefect_after_step {U : Set SmallModes.Base} (hU : IsOpen U)
    {γ P Q : SmallModes.Base → Tensor} (hγ : ContDiff ℝ ∞ γ)
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    {δ δ' s C : ℝ} {m : ℕ} (hδ : δ ≠ 0) (hδ' : δ' ≠ 0)
    (hb : WeightedBound U s m C (Q-P-(δ^2 : ℝ) • primitiveMeanTarget δ δ' γ P)) :
    WeightedBound U s m (C / δ'^2) (normalizedMeanDefect δ' γ Q) := by
  have hT := primitiveMeanTarget_smooth (δ := δ) (δ' := δ') hγ hP
  have hsmooth : ContDiff ℝ ∞ (Q-P-(δ^2 : ℝ) • primitiveMeanTarget δ δ' γ P) :=
    (hQ.sub hP).sub (by
      change ContDiff ℝ ∞ (fun x => (δ^2 : ℝ) • primitiveMeanTarget δ δ' γ P x)
      exact hT.const_smul _)
  have hh := hb.const_smul hU.uniqueDiffOn hsmooth.contDiffOn (-(δ'^2)⁻¹)
  have hc : |-(δ'^2)⁻¹| * C = C/δ'^2 := by
    rw [abs_neg,abs_of_pos (inv_pos.mpr (sq_pos_of_ne_zero hδ'))]
    ring
  rw [hc] at hh
  apply hh.congr
  intro x _
  ext k
  simp only [normalizedMeanDefect,primitiveMeanTarget,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring
lemma normalizedMeanDefect_after_local_step {U : Set SmallModes.Base} (hU : IsOpen U)
    {γ P Q H : SmallModes.Base → Tensor} (hγ : ContDiff ℝ ∞ γ)
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    {δ δ' s C : ℝ} {m : ℕ} (hδ : δ ≠ 0) (hδ' : δ' ≠ 0)
    (hH : ∀ x ∈ U, H x = primitiveMeanTarget δ δ' γ P x)
    (hb : WeightedBound U s m C (Q-P-(δ^2 : ℝ) • H)) :
    WeightedBound U s m (C / δ'^2) (normalizedMeanDefect δ' γ Q) := by
  apply normalizedMeanDefect_after_step hU hγ hP hQ hδ hδ'
  exact hb.congr (fun x hx => by simp only [Pi.sub_apply,Pi.smul_apply,hH x hx])
end ClosedSurfaceR4.PrimitiveRealization
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.PrimitiveRealization
open JetPolynomial JetPolynomial.Perturbation WeightedEstimates PhaseMean
public def primitiveSeed (δ : ℝ) (F : JetPolynomial.Base → JetPolynomial.Space) :
    JetPolynomial.Base → JetPolynomial.Space := fun x => Real.sqrt (1-δ^2) • F x
lemma primitiveSeed_smooth (δ : ℝ) {F : JetPolynomial.Base → JetPolynomial.Space}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (primitiveSeed δ F) := hF.const_smul _
lemma realMetricTensor_const_smul {F : RealModes.RField 4}
    (hF : ContDiff ℝ ∞ F) (a : ℝ) :
    RealModes.realMetricTensor (fun x => a • F x) =
      fun x => a^2 • RealModes.realMetricTensor F x := by
  have hd (p v : SmallModes.Base) : SmallModes.coordDeriv v (fun x => a • F x) p =
      a • SmallModes.coordDeriv v F p := by
    change (fderiv ℝ (fun x => a • F x) p) v = a • (fderiv ℝ F p) v
    rw [fderiv_fun_const_smul (hF.differentiable (by simp) p),smul_apply]
  ext x k
  simp only [RealModes.realMetricTensor_apply,RealModes.realMetric,hd,Pi.smul_apply,
    smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring
lemma primitiveSeed_metric {F : JetPolynomial.Base → JetPolynomial.Space}
    (hF : ContDiff ℝ ∞ F) {δ : ℝ} (hδ : δ^2 ≤ 1) :
    RealModes.realMetricTensor (primitiveSeed δ F ∘ planeCoordinateIsometry.symm) =
      fun x => (1-δ^2) • RealModes.realMetricTensor (F ∘ planeCoordinateIsometry.symm) x := by
  have hh := realMetricTensor_const_smul (hF.comp planeCoordinateIsometry.symm.contDiff)
    (Real.sqrt (1-δ^2))
  rw [Real.sq_sqrt (sub_nonneg.mpr hδ)] at hh
  exact hh
lemma primitiveSeed_defect {n : ℕ} (P : Fin 3 → Fin n → Expression) (ε : ℝ)
    {F : JetPolynomial.Base → JetPolynomial.Space} (hF : ContDiff ℝ ∞ F)
    {δ : ℝ} (hδ : δ ≠ 0) (hδ1 : δ^2 ≤ 1) :
    normalizedMeanDefect δ (RealModes.realMetricTensor (F ∘ planeCoordinateIsometry.symm))
      (coordinateMetricMap P ε (primitiveSeed δ F)) =
        fun x => (-(δ^2)⁻¹) • coordinatePolynomialValue P ε (primitiveSeed δ F) 0 x := by
  ext x k
  simp only [normalizedMeanDefect,coordinateMetricMap,primitiveSeed_metric hF hδ1,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring
theorem primitiveSeed_defect_bound {n : ℕ} {Q : Set LowJet} (hQ : IsCompact Q)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k l, (P k l).SmoothCoeffs Set.univ)
    (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set JetPolynomial.Base), IsOpen U →
      ∀ {F : JetPolynomial.Base → JetPolynomial.Space}, ContDiff ℝ ∞ F →
      ∀ (δ ε : ℝ), δ ≠ 0 → δ^2 ≤ 1 → 0 ≤ ε → ε ≤ 1 →
      Set.MapsTo (lowJet (primitiveSeed δ F)) U Q →
      WeightedBound U 1 (m + tensorOrder P) B (lowJet (primitiveSeed δ F)) →
      WeightedBound (planeCoordinateIsometry.symm ⁻¹' U) 1 m (C*ε/δ^2)
        (normalizedMeanDefect δ (RealModes.realMetricTensor (F ∘ planeCoordinateIsometry.symm))
          (coordinateMetricMap P ε (primitiveSeed δ F))) := by
  obtain ⟨C,hC,hb⟩ := coordinatePolynomialValue_bound hQ P hP m B hB
  refine ⟨C,hC,?_⟩
  intro U hU F hF δ ε hδ hδ1 hε hε1 hGQ hGb
  have hSeed := primitiveSeed_smooth δ hF
  have hvalue := hb U hU hSeed hGQ 1 ε zero_lt_one le_rfl hε hε1 hGb
  have hvalueS := coordinatePolynomialValue_smooth hP hSeed ε
  have hscaled := hvalue.const_smul (hU.preimage planeCoordinateIsometry.symm.continuous).uniqueDiffOn
    hvalueS.contDiffOn (-(δ^2)⁻¹)
  have hc : |-(δ^2)⁻¹| * (C*ε/1^tensorLoss P) = C*ε/δ^2 := by
    rw [abs_neg,abs_of_pos (inv_pos.mpr (sq_pos_of_ne_zero hδ))]
    simp only [one_pow,div_one]
    ring
  rw [hc]
    at hscaled
  exact hscaled.congr (fun x _ => congrFun (primitiveSeed_defect P ε hF hδ hδ1) x)
end ClosedSurfaceR4.PrimitiveRealization
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff
namespace ClosedSurfaceR4.PrimitiveRealization
open JetPolynomial WeightedEstimates
lemma primitiveSeed_factor_bound {δ : ℝ} (hδ : δ^2 ≤ 1) :
    |Real.sqrt (1-δ^2)| ≤ 1 ∧ |Real.sqrt (1-δ^2)-1| ≤ δ^2 := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr hδ)
  have hn := Real.sqrt_nonneg (1-δ^2)
  have hu : Real.sqrt (1-δ^2) ≤ 1 := by nlinarith [sq_nonneg δ]
  rw [abs_of_nonneg hn,abs_of_nonpos (sub_nonpos.mpr hu)]
  exact ⟨hu,by nlinarith⟩
theorem compact_primitiveSeed_bounds {U : Set Base} (hU : IsOpen U)
    (K : Compacts Base) (hUK : U ⊆ K) {F : JetPolynomial.Base → JetPolynomial.Space}
    (hF : ContDiff ℝ ∞ F) :
    ∃ Q : Set LowJet, IsCompact Q ∧ ∃ A B : ℕ → ℝ,
      (∀ m, 1 ≤ A m) ∧ (∀ m, 1 ≤ B m) ∧
      ∀ δ : ℝ, δ^2 ≤ 1 → Set.MapsTo (lowJet (primitiveSeed δ F)) U Q ∧
        (∀ m, WeightedBound U 1 m (B m) (lowJet (primitiveSeed δ F))) ∧
        (∀ m, WeightedBound U 1 (m+2) (A m) (primitiveSeed δ F)) ∧
        (∀ m, WeightedBound U 1 m (A m * δ^2) (primitiveSeed δ F-F)) := by
  choose A hA ha using fun m => compact_local_weighted_bound hU isOpen_univ K.isCompact
    hUK (Set.subset_univ _) hF.contDiffOn (m+2)
  choose D hD hd using fun m => bounded_lowJet_prefix hU K hUK m
  obtain ⟨Q,hQ,hQG⟩ := bounded_lowJet_range hU K hUK (zero_le_one.trans (hA 0))
  refine ⟨Q,hQ,A,(fun m => D m+A m),hA,?_,?_⟩
  · intro m
    exact (hD m).trans (le_add_of_nonneg_right (zero_le_one.trans (hA m)))
  · intro δ hδ
    have hfactor := primitiveSeed_factor_bound hδ
    have hseed (m : ℕ) : WeightedBound U 1 (m+2) (A m) (primitiveSeed δ F) := by
      apply ((ha m 1 zero_le_one le_rfl).const_smul hU.uniqueDiffOn hF.contDiffOn
        (Real.sqrt (1-δ^2))).mono_const
      exact mul_le_of_le_one_left (zero_le_one.trans (hA m)) hfactor.1
    refine ⟨hQG _ (primitiveSeed_smooth δ hF) (hseed 0),?_,hseed,?_⟩
    · intro m
      apply hd m _ (primitiveSeed_smooth δ hF) 1 (A m) zero_lt_one le_rfl
        (zero_le_one.trans (hA m))
      intro j hj
      simpa only [one_pow,div_one] using (hseed m).mono_order hj
    · intro m
      have hb := ((ha m 1 zero_le_one le_rfl).mono_order (by omega : m ≤ m+2)).const_smul
        hU.uniqueDiffOn hF.contDiffOn (Real.sqrt (1-δ^2)-1)
      apply (hb.mono_const (by
        calc
          |Real.sqrt (1-δ^2)-1| * A m ≤ δ^2 * A m :=
            mul_le_mul_of_nonneg_right hfactor.2 (zero_le_one.trans (hA m))
          _ = A m * δ^2 := mul_comm _ _)).congr
      intro x _
      ext k
      simp only [primitiveSeed,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
end ClosedSurfaceR4.PrimitiveRealization
end
end

section
noncomputable section
open Set Manifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation WeightedEstimates PrimitiveRealization
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance primitiveSeedFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance primitiveSeedFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance primitiveSeedDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance primitiveSeedDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance primitiveSeedSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance primitiveSeedSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma jetChartMap_const_smul (i : A.centers) (c : ℝ) (F : M → Space) :
    A.jetChartMap i (c • F) = c • A.jetChartMap i F := by
  funext x
  change spaceCoordinates (localize (i : M) (A.outer i) (c • F) x) =
    c • spaceCoordinates (localize (i : M) (A.outer i) F x)
  rw [localize_smul]
  exact map_smul spaceCoordinates c _
omit [CompactSpace M] in
lemma jetChartMap_primitiveSeed (i : A.centers) (δ : ℝ) (F : M → Space) :
    A.jetChartMap i (Real.sqrt (1-δ^2) • F) = primitiveSeed δ (A.jetChartMap i F) := by
  rw [A.jetChartMap_const_smul]
  rfl
theorem atlas_primitive_seed_bounds
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
    (U : A.centers → Set JetPolynomial.Base) (hU : ∀ i, IsOpen (U i))
    (K : A.centers → Compacts JetPolynomial.Base) (hUK : ∀ i, U i ⊆ K i) :
    ∃ Q : Set LowJet, IsCompact Q ∧
    ∃ J B : A.centers → ℕ → ℝ, ∃ D : ℕ → ℝ,
      (∀ i m, 1 ≤ J i m) ∧ (∀ i m, 1 ≤ B i m) ∧ (∀ m, 0 ≤ D m) ∧
      ∀ δ : ℝ, δ^2 ≤ 1 →
        ContMDiff planeModel spaceModel ∞ (Real.sqrt (1-δ^2) • F) ∧
        (∀ i, MapsTo (lowJet (A.jetChartMap i (Real.sqrt (1-δ^2) • F))) (U i) Q) ∧
        (∀ i m, WeightedEstimates.WeightedBound (U i) 1 m (B i m)
          (lowJet (A.jetChartMap i (Real.sqrt (1-δ^2) • F)))) ∧
        (∀ i m, WeightedEstimates.WeightedBound (U i) 1 (m+2) (J i m)
          (A.jetChartMap i (Real.sqrt (1-δ^2) • F))) ∧
        (∀ m, A.WeightedBound 1 m (D m * δ^2) (Real.sqrt (1-δ^2) • F-F)) := by
  classical
  choose Q hQ J B hJ hB hlocal using fun i =>
    compact_primitiveSeed_bounds (hU i) (K i) (hUK i) (A.jetChartMap_smooth i hF)
  choose D hD hglobal using fun m => A.exists_shifted_bound m 0 hF
  let Q₀ : Set LowJet := ⋃ i, Q i
  refine ⟨Q₀,isCompact_iUnion hQ,J,B,D,hJ,hB,hD,?_⟩
  intro δ hδ
  have hseed (i) := hlocal i δ hδ
  have hid (i) := A.jetChartMap_primitiveSeed i δ F
  refine ⟨space_smul_contMDiff hF _,?_,?_,?_,?_⟩
  · intro i x hx
    rw [hid i]
    exact mem_iUnion.mpr ⟨i,(hseed i).1 hx⟩
  · intro i m
    rw [hid i]
    exact (hseed i).2.1 m
  · intro i m
    rw [hid i]
    exact (hseed i).2.2.1 m
  · intro m
    have hb : A.WeightedBound 1 m (D m) F := A.shifted_zero_to_weighted (hglobal m)
    have hh := A.weightedBound_const_smul hF hb (Real.sqrt (1-δ^2)-1)
    have heq : Real.sqrt (1-δ^2) • F-F = (Real.sqrt (1-δ^2)-1) • F := by
      rw [sub_smul,one_smul]
    rw [heq]
    intro i
    apply (hh i).mono_const
    calc
      |Real.sqrt (1-δ^2)-1| * D m ≤ δ^2 * D m :=
        mul_le_mul_of_nonneg_right (primitiveSeed_factor_bound hδ).2 (hD m)
      _ = D m * δ^2 := mul_comm _ _
theorem atlas_primitive_seed_defect_bounds {n : A.centers → ℕ}
    (P : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression)
    (hP : ∀ i k l, (P i k l).SmoothCoeffs univ)
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
    (U : A.centers → Set JetPolynomial.Base) (hU : ∀ i, IsOpen (U i))
    (K : A.centers → Compacts JetPolynomial.Base) (hUK : ∀ i, U i ⊆ K i)
    (houter : ∀ i : A.centers, (chart (i : M)) '' tsupport (A.outer i) ⊆ U i) :
    ∃ D E : ℕ → ℝ, (∀ m, 0 ≤ D m) ∧ (∀ m, 0 ≤ E m) ∧
      ∀ (δ ε : ℝ), δ ≠ 0 → δ^2 ≤ 1 → 0 ≤ ε → ε ≤ 1 →
        (∀ m, A.WeightedBound 1 m (D m * δ^2) (Real.sqrt (1-δ^2) • F-F)) ∧
        (∀ m, A.TensorWeightedBound 1 m (E m * ε / δ^2)
          (A.normalizedPolynomialDefect P ε δ (inducedTensor F)
            (Real.sqrt (1-δ^2) • F))) := by
  obtain ⟨Q,hQ,J,B,D,hJ,hB,hD,hseed⟩ := A.atlas_primitive_seed_bounds F hF U hU K hUK
  obtain ⟨E,hE,hvalue⟩ := A.atlas_polynomial_value_bounds P hP U hU houter (fun _ => Q)
    (fun _ => hQ) (fun i m => B i (m+tensorOrder (P i)))
    (fun i m => hB i (m+tensorOrder (P i)))
  refine ⟨D,E,hD,hE,?_⟩
  intro δ ε hδ hδ1 hε hε1
  obtain ⟨hG,hGQ,hGb,_,hdisp⟩ := hseed δ hδ1
  refine ⟨hdisp,?_⟩
  intro m
  have hv := hvalue (Real.sqrt (1-δ^2) • F) hG hGQ 1 ε zero_lt_one le_rfl hε hε1
    (fun i m => hGb i (m+tensorOrder (P i))) m
  have hh := A.tensorWeightedBound_const_smul (A.atlasPolynomialValue_smooth hP hG ε) hv
    (-(δ^2)⁻¹)
  rw [← A.normalizedPolynomialDefect_seed P ε hF hδ hδ1] at hh
  convert hh using 1
  rw [abs_neg,abs_of_pos (inv_pos.mpr (sq_pos_of_ne_zero hδ))]
  simp only [one_pow,div_one]
  ring
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff
namespace ClosedSurfaceR4.PrimitiveRealization
open JetPolynomial JetPolynomial.Perturbation WeightedEstimates
lemma initial_amplitude_square {z : ℝ} (hz : 0 < z) :
    (z^(1/4 : ℝ))^2 = z^(1/2 : ℝ) := by
  rw [← Real.rpow_mul_natCast hz.le]
  norm_num
lemma initial_error_quotient {z : ℝ} (hz : 0 < z) :
    z/(z^(1/4 : ℝ))^2 = z^(1/2 : ℝ) := by
  rw [initial_amplitude_square hz]
  calc
    z / z^(1/2 : ℝ) = z^(1 : ℝ)/z^(1/2 : ℝ) := by rw [Real.rpow_one]
    _ = z^((1 : ℝ)-1/2) := (Real.rpow_sub hz _ _).symm
    _ = z^(1/2 : ℝ) := by norm_num
theorem primitive_initial_family {n : ℕ} {U : Set JetPolynomial.Base}
    (hU : IsOpen U) (K : Compacts JetPolynomial.Base) (hUK : U ⊆ K)
    {F : JetPolynomial.Base → JetPolynomial.Space} (hF : ContDiff ℝ ∞ F)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k l, (P k l).SmoothCoeffs Set.univ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ B E : ℕ → ℝ, (∀ m, 1 ≤ B m) ∧ (∀ m, 1 ≤ E m) ∧
      ∀ z : ℝ, 0 < z → z ≤ 1 →
      ContDiff ℝ ∞ (primitiveSeed (z^(1/4 : ℝ)) F) ∧
      WeightedBound U 1 2 (A*z^(1/2 : ℝ)) (primitiveSeed (z^(1/4 : ℝ)) F-F) ∧
      (∀ m, WeightedBound U 1 m (B m) (lowJet (primitiveSeed (z^(1/4 : ℝ)) F))) ∧
      (∀ m, WeightedBound (planeCoordinateIsometry.symm ⁻¹' U) 1 m (E m*z^(1/2 : ℝ))
        (normalizedMeanDefect (z^(1/4 : ℝ))
          (RealModes.realMetricTensor (F ∘ planeCoordinateIsometry.symm))
          (coordinateMetricMap P z (primitiveSeed (z^(1/4 : ℝ)) F)))) := by
  obtain ⟨Q,hQ,A,B,hA,hB,hseed⟩ := compact_primitiveSeed_bounds hU K hUK hF
  choose E hE he using fun m => primitiveSeed_defect_bound hQ P hP m
    (B (m+tensorOrder P)) (hB (m+tensorOrder P))
  refine ⟨A 2,hA 2,B,(fun m => 1+E m),hB,?_,?_⟩
  · intro m
    exact le_add_of_nonneg_right (hE m)
  · intro z hz hz1
    have hδ : 0 < z^(1/4 : ℝ) := Real.rpow_pos_of_pos hz _
    have hδ1 : (z^(1/4 : ℝ))^2 ≤ 1 := by
      rw [initial_amplitude_square hz]
      exact Real.rpow_le_one hz.le hz1 (by norm_num)
    obtain ⟨hGQ,hGb,_,hclose⟩ := hseed (z^(1/4 : ℝ)) hδ1
    refine ⟨primitiveSeed_smooth _ hF,?_,hGb,?_⟩
    · simpa only [initial_amplitude_square hz] using hclose 2
    · intro m
      have hb := he m U hU hF (z^(1/4 : ℝ)) z hδ.ne' hδ1 hz.le hz1 hGQ
        (hGb (m+tensorOrder P))
      apply hb.mono_const
      calc
        E m*z/(z^(1/4 : ℝ))^2 = E m*(z/(z^(1/4 : ℝ))^2) := by ring
        _ = E m*z^(1/2 : ℝ) := by rw [initial_error_quotient hz]
        _ ≤ (1+E m)*z^(1/2 : ℝ) := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left zero_le_one) (Real.rpow_pos_of_pos hz _).le
end ClosedSurfaceR4.PrimitiveRealization
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PrimitiveRealization
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def HasPolynomialSlowFamily {n : A.centers → ℕ}
    (Pol : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression)
    (γ : ∀ x : M, CovariantTwoTensor x) (F : M → Space) (d b : ℝ) : Prop :=
  ∃ (a u η L : ℝ) (P D : ℕ → ℝ), 0 < a ∧ 0 < u ∧ 0 < η ∧ η ≤ 1 ∧ 0 ≤ L ∧
    (∀ m, 0 ≤ P m) ∧ (∀ m, 0 ≤ D m) ∧
    (∀ m, A.ShiftedBound 2 m 1 (P m) F) ∧
    ∀ z : ℝ, 0 < z → z < η → ∃ G : M → Space,
      ContMDiff planeModel spaceModel ∞ G ∧
      A.WeightedBound 1 3 (L*z^u) (G-F) ∧
      (∀ m, A.ShiftedBound 2 m (z^b) (P m) G) ∧
      (∀ m, A.TensorWeightedBound (z^b) m (D m*z^a)
        (A.normalizedPolynomialDefect Pol z (z^d) γ G))
lemma polynomial_slow_seed {n : A.centers → ℕ}
    (Pol : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression)
    (hPol : ∀ i k l, (Pol i k l).SmoothCoeffs univ)
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F) :
    A.HasPolynomialSlowFamily Pol (inducedTensor F) F (1/4) 0 := by
  classical
  obtain ⟨U,K,hU,hUK,_,houter⟩ := A.exists_outer_domains
  obtain ⟨L,D,hL,hD,hseed⟩ := A.atlas_primitive_seed_defect_bounds Pol hPol F hF U hU K hUK houter
  choose P hP hPF using fun m => A.exists_shifted_bound 2 m hF
  refine ⟨1/2,1/2,1,L 3,P,D,by norm_num,by norm_num,zero_lt_one,le_rfl,
    hL 3,hP,hD,hPF,?_⟩
  intro z hz hz1
  have hδ : 0 < z^(1/4 : ℝ) := Real.rpow_pos_of_pos hz _
  have hδ1 : (z^(1/4 : ℝ))^2 ≤ 1 := by
    rw [initial_amplitude_square hz]
    exact Real.rpow_le_one hz.le hz1.le (by norm_num)
  obtain ⟨hclose,hdefect⟩ := hseed (z^(1/4 : ℝ)) z hδ.ne' hδ1 hz.le hz1.le
  have hsqrt : |Real.sqrt (1-(z^(1/4 : ℝ))^2)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr hδ1),Real.sqrt_nonneg (1-(z^(1/4 : ℝ))^2)]
  refine ⟨Real.sqrt (1-(z^(1/4 : ℝ))^2) • F,space_smul_contMDiff hF _,?_,?_,?_⟩
  · simpa only [initial_amplitude_square hz] using hclose 3
  · intro m
    simpa only [Real.rpow_zero] using
      A.shiftedBound_smul_of_abs_le_one hF zero_le_one (hP m) hsqrt (hPF m)
  · intro m
    have he : D m*z/(z^(1/4 : ℝ))^2 = D m*z^(1/2 : ℝ) := by
      rw [mul_div_assoc,initial_error_quotient hz]
    simpa only [Real.rpow_zero,he] using hdefect m
end SmoothingAtlas
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem polynomial_finite_slow_family (data : MetricGoodPhaseData g F)
    {n : data.A.centers → ℕ}
    (Pol : ∀ i : data.A.centers, Fin 3 → Fin (n i) → Expression)
    (hPol : ∀ i k l, (Pol i k l).SmoothCoeffs univ)
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (steps : ℕ) (hsteps : 1 ≤ steps) (σmax : ℝ) (hσmax : 0 < σmax) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1/16 ∧ σ < σmax ∧ ∀ j : ℕ, j ≤ steps →
      data.A.HasPolynomialSlowFamily Pol g.inner F (amplitudeExponent j) (scaleExponent σ steps j) := by
  obtain ⟨loss,hstep⟩ := data.polynomial_slow_step Pol hPol hF
  obtain ⟨σ₀,hσ₀,_,_,hσ₀loss,hσ₀16,_⟩ := exists_slow_exponent 0 0 1 (by norm_num) (loss : ℝ) 0
  let σ := min σ₀ (σmax/2)
  have hσ : 0 < σ := lt_min hσ₀ (half_pos hσmax)
  have hσ16 : σ < 1/16 := (min_le_left _ _).trans_lt hσ₀16
  have hσσmax : σ < σmax := (min_le_right _ _).trans_lt (half_lt_self hσmax)
  have hσloss : σ*(loss : ℝ) < 1/2 := (mul_le_mul_of_nonneg_right
    (min_le_left σ₀ (σmax/2)) (Nat.cast_nonneg loss : (0 : ℝ) ≤ loss)).trans_lt hσ₀loss
  refine ⟨σ,hσ,hσ16,hσσmax,?_⟩
  intro j hj
  induction j with
  | zero =>
      simpa only [amplitudeExponent_zero,scaleExponent,Nat.cast_zero,zero_mul,zero_div,hmetric] using
        data.A.polynomial_slow_seed Pol hPol F hF
  | succ j ih =>
      have hjlt : j < steps := by omega
      obtain ⟨a,u,η,L,P,D,ha,hu,hη,hη1,hL,hP,hD,hPF,hfamily⟩ := ih (by omega)
      have hb := (scaleExponent_bounds hσ hsteps (by omega : j ≤ steps)).1
      have hb' := (scaleExponent_bounds hσ hsteps (by omega : j+1 ≤ steps)).2
      have hscale : scaleExponent σ steps j < scaleExponent σ steps (j+1) := by
        have hdiff := scaleExponent_step (σ := σ) (steps := steps) (j := j)
        have hd : 0 < σ/(steps : ℝ) := div_pos hσ (by exact_mod_cast (by omega : 0 < steps))
        linarith
      have hloss : scaleExponent σ steps (j+1)*(loss : ℝ) < 1 := by
        have hh := mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg loss : (0 : ℝ) ≤ loss)
        linarith
      have hpositives := slow_step_positive_powers hσ hσ16 hsteps hjlt
      have hbd : 2*scaleExponent σ steps (j+1) < amplitudeExponent j := by
        have hd := amplitudeExponent_lower j
        linarith
      have hdd : amplitudeExponent j < amplitudeExponent (j+1) := by
        rw [amplitudeExponent_succ]
        linarith [amplitudeExponent_pos j]
      obtain ⟨a',η',L',P',D',ha',hη',hη'1,hL',hP',hD',hnext⟩ :=
        hstep (scaleExponent σ steps j) (scaleExponent σ steps (j+1))
          (amplitudeExponent j) (amplitudeExponent (j+1)) a u hb hscale hloss hbd hdd
          (by linarith [hpositives.1]) ha hu P D L hP hD hL hPF
      let R : ℕ → ℝ := fun m => max (P' m) (P m)
      refine ⟨a',min u (amplitudeExponent j-2*scaleExponent σ steps (j+1)),min η η',L',R,D',
        ha',lt_min hu (sub_pos.mpr hbd),lt_min hη hη',
        (min_le_left _ _).trans hη1,hL',?_,hD',?_,?_⟩
      · intro m
        exact (hP' m).trans (le_max_left _ _)
      · intro m i k hk x
        exact (hPF m i k hk x).trans (le_max_right _ _)
      · intro z hz hzmin
        obtain ⟨G,hG,hclose,hmap,hdefect⟩ := hfamily z hz (hzmin.trans_le (min_le_left _ _))
        obtain ⟨G',hG',hclose',hmap',hdefect'⟩ := hnext z hz
          (hzmin.trans_le (min_le_right _ _)) G hG hclose hmap hdefect
        refine ⟨G',hG',hclose',?_,hdefect'⟩
        intro m i k hk x
        exact (hmap' m i k hk x).trans (le_max_left _ _)
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PrimitiveRealization WeightedEstimates
local instance meanApproxFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance meanApproxFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance meanApproxDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance meanApproxDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance meanApproxSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance meanApproxSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma tensorWeightedBound_unscaled {H : ∀ x : M, CovariantTwoTensor x}
    {s C : ℝ} {m : ℕ} (hs : 0 < s) (hs1 : s ≤ 1) (hC : 0 ≤ C)
    (hH : A.TensorWeightedBound s m C H) : A.TensorWeightedBound 1 m (C/s^m) H := by
  intro i j hj x hx
  simp only [one_pow,one_mul]
  exact ((hH i).deriv_le hs hj hx).trans (div_le_div_of_nonneg_left hC (pow_pos hs _)
    (pow_le_pow_of_le_one hs.le hs1 hj))
lemma polynomial_metric_error_of_defect {n : A.centers → ℕ}
    {Pol : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression}
    (hPol : ∀ i k l, (Pol i k l).SmoothCoeffs univ)
    {γ : ∀ x : M, CovariantTwoTensor x}
    (hγ : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (γ x)))
    {G : M → Space} (hG : ContMDiff planeModel spaceModel ∞ G)
    {ε δ s C D : ℝ} {m : ℕ} (hs : 0 ≤ s) (hδ : δ ≠ 0)
    (hbase : A.TensorWeightedBound s m C γ)
    (hdefect : A.TensorWeightedBound s m D (A.normalizedPolynomialDefect Pol ε δ γ G)) :
    A.TensorWeightedBound s m (δ^2*(C+D)) (A.atlasPolynomialMetric Pol ε G-γ) := by
  have hd := A.normalizedPolynomialDefect_smooth (ε := ε) (δ := δ) hPol hγ hG
  have hh := A.tensorWeightedBound_const_smul (hγ.add_section hd)
    (A.tensorWeightedBound_add hγ hd hs hbase hdefect) (-(δ^2))
  have heq : A.atlasPolynomialMetric Pol ε G-γ =
      (-(δ^2)) • (γ+A.normalizedPolynomialDefect Pol ε δ γ G) := by
    funext x
    ext v w
    change A.atlasPolynomialMetric Pol ε G x v w-γ x v w =
      -(δ^2)*(γ x v w+((δ^2)⁻¹*(γ x v w-A.atlasPolynomialMetric Pol ε G x v w)-γ x v w))
    field_simp
    ring
  rw [heq]
  simpa only [abs_neg,abs_of_nonneg (sq_nonneg δ)] using hh
end SmoothingAtlas
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem polynomial_mean_approximation (data : MetricGoodPhaseData g F)
    {n : data.A.centers → ℕ}
    (Pol : ∀ i : data.A.centers, Fin 3 → Fin (n i) → Expression)
    (hPol : ∀ i k l, (Pol i k l).SmoothCoeffs univ)
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (R N : ℕ) (σmax : ℝ) (hσmax : 0 < σmax) :
    ∃ (b u η L C : ℝ) (P : ℕ → ℝ), 0 ≤ b ∧ b < 1/16 ∧ b < σmax ∧ 0 < u ∧
      0 < η ∧ η ≤ 1 ∧ 0 ≤ L ∧ 0 ≤ C ∧ (∀ m, 0 ≤ P m) ∧
    ∀ z : ℝ, 0 < z → z < η → ∃ G : M → Space,
      ContMDiff planeModel spaceModel ∞ G ∧
      data.A.WeightedBound 1 3 (L*z^u) (G-F) ∧
      (∀ m, data.A.ShiftedBound 2 m (z^b) (P m) G) ∧
      data.A.TensorWeightedBound 1 R (C*z^N) (data.A.atlasPolynomialMetric Pol z G-g.inner) := by
  obtain ⟨steps,hsteps,horder⟩ := exists_amplitude_steps R N
  obtain ⟨σ,hσ,hσ16,hσσmax,hfamily⟩ :=
    data.polynomial_finite_slow_family Pol hPol hF hmetric steps hsteps σmax hσmax
  obtain ⟨a,u,η,L,P,D,ha,hu,hη,hη1,hL,hP,hD,_,hfamily⟩ := hfamily steps le_rfl
  obtain ⟨K,hK,hbase⟩ := data.A.exists_bundle_bound data.A.tensorTriv data.A.tensorTriv_domain R g.contMDiff
  let b := scaleExponent σ steps steps
  have hb := (scaleExponent_bounds hσ hsteps (le_refl steps)).1
  have hbσ := (scaleExponent_bounds hσ hsteps (le_refl steps)).2
  have hpow : (N : ℝ) ≤ 2*amplitudeExponent steps-b*(R : ℝ) := by
    have hR : 0 ≤ (R : ℝ) := Nat.cast_nonneg R
    have hb1 : b ≤ 1 := by dsimp [b]; linarith
    have hh : b*(R : ℝ) ≤ R := by nlinarith
    linarith
  refine ⟨b,u,η,L,K+D R,P,hb,hbσ.trans_lt hσ16,hbσ.trans_lt hσσmax,hu,hη,hη1,hL,add_nonneg hK (hD R),hP,?_⟩
  intro z hz hzη
  have hz1 := hzη.le.trans hη1
  have hs : 0 < z^b := Real.rpow_pos_of_pos hz _
  have hs1 : z^b ≤ 1 := Real.rpow_le_one hz.le hz1 hb
  obtain ⟨G,hG,hclose,hmap,hdefect⟩ := hfamily z hz hzη
  have hδ : 0 < z^amplitudeExponent steps := Real.rpow_pos_of_pos hz _
  have hDb : data.A.TensorWeightedBound (z^b) R (D R)
      (data.A.normalizedPolynomialDefect Pol z (z^amplitudeExponent steps) g.inner G) := by
    intro i
    apply (hdefect R i).mono_const
    exact mul_le_of_le_one_right (hD R) (Real.rpow_le_one hz.le hz1 ha.le)
  have herror := data.A.polynomial_metric_error_of_defect hPol g.contMDiff hG hs.le hδ.ne'
    (fun i => (hbase i).shrink_scale hs.le hs1) hDb
  have he := data.A.tensorWeightedBound_unscaled hs hs1
    (mul_nonneg (sq_nonneg _) (add_nonneg hK (hD R))) herror
  refine ⟨G,hG,hclose,hmap,fun i => (he i).mono_const ?_⟩
  have heq : (z^amplitudeExponent steps)^2*(K+D R)/(z^b)^R =
      (K+D R)*z^(2*amplitudeExponent steps-b*R) := by
    rw [← Real.rpow_mul_natCast hz.le,← Real.rpow_mul_natCast hz.le]
    rw [mul_comm (z^_) _,mul_div_assoc,← Real.rpow_sub hz]
    congr 2
    ring
  rw [heq]
  simpa only [Real.rpow_natCast] using mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hz hz1 hpow) (add_nonneg hK (hD R))
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial WeightedEstimates
local instance singleTensorFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance singleTensorFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance singleTensorDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance singleTensorDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance singleTensorSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance singleTensorSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
local instance singleTensorCentersDecidableEq : DecidableEq A.centers := Classical.decEq _
omit [CompactSpace M] in
lemma tensorPlaneRestore_single (i : A.centers) (f : SmallModes.Base → PhaseMean.Tensor) :
    A.tensorPlaneRestore (fun j => if j = i then f else 0) =
      A.bundleRestore A.tensorTriv i (fun y => fiberFromThree (f (planeCoordinateIsometry y))) := by
  classical
  funext p
  unfold tensorPlaneRestore
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji,bundleRestore]
  · exact fun hi => False.elim (hi (Finset.mem_univ _))
lemma single_tensor_restore_bound (i : A.centers) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : SmallModes.Base → PhaseMean.Tensor) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContDiff ℝ ∞ f → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m C f →
      A.TensorWeightedBound s m (D*C)
        (A.bundleRestore A.tensorTriv i (fun y => fiberFromThree (f (planeCoordinateIsometry y)))) := by
  classical
  obtain ⟨D,hD,hd⟩ := A.tensorPlaneRestore_bound m
  refine ⟨D,hD,?_⟩
  intro f s C hs hs1 hC hf hb
  rw [← A.tensorPlaneRestore_single i f]
  apply hd _ s C hs hs1 hC
  · intro j
    split_ifs
    · exact hf
    · exact contDiff_const
  · intro j
    split_ifs
    · exact hb
    · exact (weightedBound_zero univ s m).mono_const hC
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial WeightedEstimates
local instance localSingleTensorFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance localSingleTensorFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance localSingleTensorDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance localSingleTensorDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance localSingleTensorSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance localSingleTensorSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem single_tensor_restore_bound_on_outer (i : A.centers)
    {U : Set JetPolynomial.Base} (hU : IsOpen U)
    (houter : (chart (i : M)) '' tsupport (A.outer i) ⊆ U) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : SmallModes.Base → PhaseMean.Tensor) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContDiff ℝ ∞ f →
      WeightedEstimates.WeightedBound (planeCoordinateIsometry.symm ⁻¹' U) s m C f →
      A.TensorWeightedBound s m (D*C)
        (A.bundleRestore A.tensorTriv i (fun y => fiberFromThree (f (planeCoordinateIsometry y)))) := by
  classical
  let V : A.centers → Set JetPolynomial.Base := fun j => if j = i then U else univ
  have hV : ∀ j, IsOpen (V j) := by
    intro j
    by_cases hji : j = i <;> simp [V,hji,hU]
  have hout : ∀ j : A.centers, (chart (j : M)) '' tsupport (A.outer j) ⊆ V j := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [V,ite_true] using houter
    · simp only [V,if_neg hji]
      exact subset_univ _
  obtain ⟨D,hD,hd⟩ := A.tensorPlaneRestore_bound_on_outer V hV hout m
  refine ⟨D,hD,?_⟩
  intro f s C hs hs1 hC hf hb
  rw [← A.tensorPlaneRestore_single i f]
  apply hd _ (by intro j; split_ifs; exact hf; exact contDiff_const) s C hs hs1 hC
  intro j
  by_cases hji : j = i
  · subst j
    simpa only [V,ite_true] using hb
  · simp only [if_neg hji]
    exact (weightedBound_zero _ s m).mono_const hC
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open RealModes JetPolynomial JetVelocityCoordinates LocalPeriodicExpansion CovarianceCorrector
open WeightedEstimates
variable {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
public def meanOperator (n : ℕ) (b c : Bool) (z : ℝ) (G : JetPolynomial.Base → JetPolynomial.Space) (p : Base) : ℝ :=
  inner ℝ
    (fderiv ℝ (fun q => JetVelocityCoordinates.toEuclidean (G q)) p
      (MetricPolynomial.metricDirection (coordinateVector 0) (coordinateVector 1) b))
    (fderiv ℝ (fun q => JetVelocityCoordinates.toEuclidean (G q)) p
      (MetricPolynomial.metricDirection (coordinateVector 0) (coordinateVector 1) c)) +
  Perturbation.eval (l.meanPolynomial n b c) z G (p,0)
lemma meanOperator_smooth {S : TopologicalSpace.Opens Base}
    {G : JetPolynomial.Base → JetPolynomial.Space} (hG : ContDiff ℝ ∞ G) (hGO : MapsTo (lowJet G) S O)
    (n : ℕ) (b c : Bool) (z : ℝ) : ContDiffOn ℝ ∞ (l.meanOperator n b c z G) S := by
  have hF := JetVelocityCoordinates.toEuclidean.contDiff.comp hG
  have hd := hF.fderiv_right (m := ∞) (by simp)
  apply ((hd.clm_apply contDiff_const).inner ℝ (hd.clm_apply contDiff_const)).contDiffOn.add
  have he := Perturbation.eval_smooth (fun r => l.meanPolynomial_smooth n b c r) z hG hGO
  exact he.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun p hp => ⟨hp,mem_univ _⟩)
lemma meanMetric_eq_meanOperator {a : Base → ℝ} (ha : l.HasSpatialAmplitude a)
    {S : TopologicalSpace.Opens Base} {G : JetPolynomial.Base → JetPolynomial.Space} (hG : ContDiff ℝ ∞ G)
    (hGO : MapsTo (lowJet G) S O) (n : ℕ) (b c : Bool) (z : ℝ)
    (U : ℕ → Family S Euclidean)
    (hU : ∀ i, VectorExpression.Represents G (l.coefficientExpressions n i) (U i))
    {p : Base} (hp : p ∈ S) :
    MetricPolynomial.meanMetric (l.geometry G hG hGO) (coordinateVector 0) U n b c z p =
      l.meanOperator n b c z G p+(if b && c then a p^2 else 0) := by
  rw [l.meanMetric_eq_spatial_polynomial ha hG hGO n b c U hU z hp]
  unfold meanOperator
  ring
theorem compact_primitive_error {a : Base → ℝ} (ha : ContDiff ℝ ∞ a)
    (hamp : l.HasSpatialAmplitude a) {S : TopologicalSpace.Opens Base}
    {K : Set LowJet} (hK : IsCompact K) (hKO : K ⊆ O)
    (n : ℕ) (b c : Bool) (ℓ : Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0) :
    ∃ d : ℕ, ∀ (m : ℕ) (B : ℝ), 1 ≤ B → ∃ D : ℝ, 0 ≤ D ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (hG : ContDiff ℝ ∞ G) (hGK : MapsTo (lowJet G) S K)
        (s z : ℝ), 0 < z → z ≤ s → s ≤ 1 →
      WeightedBound S s (m+(2*(n+1)+1)) B (lowJet G) →
      let g := l.geometry G hG (fun _ hp => hKO (hGK hp))
      ∀ U : ℕ → Family S Euclidean,
        (∀ i, VectorExpression.Represents G (l.coefficientExpressions n i) (U i)) →
        U 0 = g.initial → (g.yyCoefficient U 1).fluct = 0 →
        (∀ r, 1 ≤ r → r ≤ n →
          (g.xxCoefficient (coordinateVector 0) U r).fluct = 0 ∧
          (g.xyCoefficient (coordinateVector 0) U r).fluct = 0 ∧
          (g.yyCoefficient U (r+1)).fluct = 0) →
      ∀ (H : Base → ℝ), ContDiffOn ℝ ∞ H S → ∀ E : ℝ,
      WeightedBound S s m E (l.meanOperator n b c z G-H) →
      WeightedBound S z m (D*z^(n+1)/s^d+E)
        (fun p => inner ℝ
          (fderiv ℝ (finiteAnsatz (fun q => JetVelocityCoordinates.toEuclidean (G q))
            U ℓ (n+1) z) p
            (MetricPolynomial.metricDirection (coordinateVector 0) (coordinateVector 1) b))
          (fderiv ℝ (finiteAnsatz (fun q => JetVelocityCoordinates.toEuclidean (G q))
            U ℓ (n+1) z) p
            (MetricPolynomial.metricDirection (coordinateVector 0) (coordinateVector 1) c)) -
          (H p+(if b && c then a p^2 else 0))) := by
  obtain ⟨d,hd⟩ := l.compact_surface_metric_error (S := S) hK hKO n b c ℓ hℓx hℓy
  refine ⟨d,?_⟩
  intro m B hB
  obtain ⟨D,hD,hbound⟩ := hd m B hB
  refine ⟨D,hD,?_⟩
  intro G hG hGK s z hz hzs hs1 hGb g U hU hinit hy hc H hH E hErr
  have hGO : MapsTo (lowJet G) S O := fun _ hp => hKO (hGK hp)
  have htail := hbound G hG hGK s z hz hzs hs1 hGb U hU hinit hy hc
  have hbase : ContDiffOn ℝ ∞ (fun q => JetVelocityCoordinates.toEuclidean (G q)) S :=
    (JetVelocityCoordinates.toEuclidean.contDiff.comp hG).contDiffOn
  have hfinite := finiteAnsatz_smooth hbase U ℓ (n+1) z
  have hfd := hfinite.fderiv_of_isOpen S.isOpen (m := ∞) (by simp)
  have hmetric : ContDiffOn ℝ ∞ (fun p => inner ℝ
      (fderiv ℝ (finiteAnsatz (fun q => JetVelocityCoordinates.toEuclidean (G q))
        U ℓ (n+1) z) p
        (MetricPolynomial.metricDirection (coordinateVector 0) (coordinateVector 1) b))
      (fderiv ℝ (finiteAnsatz (fun q => JetVelocityCoordinates.toEuclidean (G q))
        U ℓ (n+1) z) p
        (MetricPolynomial.metricDirection (coordinateVector 0) (coordinateVector 1) c))) S :=
    (hfd.clm_apply contDiffOn_const).inner ℝ (hfd.clm_apply contDiffOn_const)
  have hmean := l.meanOperator_smooth hG hGO n b c z
  have hAmp : ContDiffOn ℝ ∞ (fun p => if b && c then a p^2 else 0) S := by
    split_ifs
    · exact (ha.pow 2).contDiffOn
    · exact contDiffOn_const
  have hMeanMetric : ContDiffOn ℝ ∞
      (MetricPolynomial.meanMetric g (coordinateVector 0) U n b c z) S := by
    apply (hmean.add hAmp).congr
    intro p hp
    exact l.meanMetric_eq_meanOperator hamp hG hGO n b c z U hU hp
  have hsErr := hErr.shrink_scale hz.le hzs
  have hb := htail.add S.isOpen.uniqueDiffOn hz.le (hmetric.sub hMeanMetric)
    (hmean.sub hH) hsErr
  apply hb.congr
  intro p hp
  dsimp only [g]
  rw [l.meanMetric_eq_meanOperator hamp hG hGO n b c z U hU hp]
  ring
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
end
end

section
noncomputable section
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open RealModes JetPolynomial JetVelocityCoordinates LocalPeriodicExpansion
open CovarianceCorrector
variable {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
public def meanTensorPolynomial (n : ℕ) : Fin 3 → Fin n → Expression :=
  ![l.meanPolynomial n true true,l.meanPolynomial n true false,l.meanPolynomial n false false]
public def meanTensorOperator (n : ℕ) (z : ℝ) (G : JetPolynomial.Base → JetPolynomial.Space) :
    SmallModes.Base → PhaseMean.Tensor := fun p =>
  ![l.meanOperator n true true z G (planeCoordinateIsometry.symm p),
    l.meanOperator n true false z G (planeCoordinateIsometry.symm p),
    l.meanOperator n false false z G (planeCoordinateIsometry.symm p)]
lemma meanTensorPolynomial_smooth (n : ℕ) (k : Fin 3) (r : Fin n) :
    (l.meanTensorPolynomial n k r).SmoothCoeffs O := by
  fin_cases k <;> exact l.meanPolynomial_smooth n _ _ r
lemma meanTensorPolynomial_order (n : ℕ) (k : Fin 3) (r : Fin n) :
    (l.meanTensorPolynomial n k r).order ≤ 2*(n+1)+1 := by
  fin_cases k <;> exact l.meanPolynomial_order n _ _ r
private lemma realMetric_coordinate {G : JetPolynomial.Base → JetPolynomial.Space}
    (hG : ContDiff ℝ ∞ G) (p : SmallModes.Base) (b c : Bool) :
    RealModes.realMetric (G ∘ planeCoordinateIsometry.symm)
        (if b then SmallModes.dx else SmallModes.dy)
        (if c then SmallModes.dx else SmallModes.dy) p =
      inner ℝ
        (fderiv ℝ (fun q => JetVelocityCoordinates.toEuclidean (G q))
          (planeCoordinateIsometry.symm p)
          (MetricPolynomial.metricDirection (coordinateVector 0) (coordinateVector 1) b))
        (fderiv ℝ (fun q => JetVelocityCoordinates.toEuclidean (G q))
          (planeCoordinateIsometry.symm p)
          (MetricPolynomial.metricDirection (coordinateVector 0) (coordinateVector 1) c)) := by
  have hcomp (v : SmallModes.Base) :
      fderiv ℝ (G ∘ planeCoordinateIsometry.symm) p v =
        fderiv ℝ G (planeCoordinateIsometry.symm p) (planeCoordinateIsometry.symm v) := by
    rw [fderiv_comp p (hG.differentiable (by simp) _) planeCoordinateIsometry.symm.differentiableAt]
    change (fderiv ℝ G (planeCoordinateIsometry.symm p))
      ((fderiv ℝ planeCoordinateIsometry.symm.toContinuousLinearEquiv.toContinuousLinearMap p) v) = _
    rw [planeCoordinateIsometry.symm.toContinuousLinearEquiv.toContinuousLinearMap.fderiv]
    rfl
  have heuc (v : JetPolynomial.Base) :
      fderiv ℝ (fun q => JetVelocityCoordinates.toEuclidean (G q))
        (planeCoordinateIsometry.symm p) v =
      JetVelocityCoordinates.toEuclidean (fderiv ℝ G (planeCoordinateIsometry.symm p) v) := by
    change (fderiv ℝ ((JetVelocityCoordinates.toEuclidean : JetPolynomial.Space → Euclidean) ∘ G)
      (planeCoordinateIsometry.symm p)) v = _
    rw [fderiv_comp (planeCoordinateIsometry.symm p)
      JetVelocityCoordinates.toEuclidean.differentiableAt (hG.differentiable (by simp) _)]
    change (fderiv ℝ JetVelocityCoordinates.toEuclidean.toContinuousLinearMap
      (G (planeCoordinateIsometry.symm p))) ((fderiv ℝ G (planeCoordinateIsometry.symm p)) v) = _
    rw [JetVelocityCoordinates.toEuclidean.toContinuousLinearMap.fderiv]
    rfl
  have hdir (d : Bool) :
      planeCoordinateIsometry.symm (if d then SmallModes.dx else SmallModes.dy) =
        MetricPolynomial.metricDirection (coordinateVector 0) (coordinateVector 1) d := by
    cases d <;> ext i <;> fin_cases i <;> rfl
  change (fderiv ℝ (G ∘ planeCoordinateIsometry.symm) p
    (if b then SmallModes.dx else SmallModes.dy)) ⬝ᵥ
    (fderiv ℝ (G ∘ planeCoordinateIsometry.symm) p
      (if c then SmallModes.dx else SmallModes.dy)) = _
  rw [hcomp,hcomp,heuc,heuc,inner_toEuclidean,hdir,hdir]
theorem coordinateMetricMap_eq_meanTensorOperator
    {G : JetPolynomial.Base → JetPolynomial.Space} (hG : ContDiff ℝ ∞ G)
    (n : ℕ) (z : ℝ) :
    Perturbation.coordinateMetricMap (l.meanTensorPolynomial n) z G =
      l.meanTensorOperator n z G := by
  funext p k
  fin_cases k
  all_goals
    dsimp only [Perturbation.coordinateMetricMap,RealModes.realMetricTensor,
      Perturbation.coordinatePolynomialValue,meanTensorOperator,meanTensorPolynomial,
      meanOperator,Perturbation.eval,Pi.add_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two]
  · change RealModes.realMetric (G ∘ planeCoordinateIsometry.symm)
      SmallModes.dx SmallModes.dx p + _ = _
    have hh := realMetric_coordinate hG p true true
    simp only [↓reduceIte] at hh
    rw [hh]
    rfl
  · change RealModes.realMetric (G ∘ planeCoordinateIsometry.symm)
      SmallModes.dx SmallModes.dy p + _ = _
    have hh := realMetric_coordinate hG p true false
    simp only [Bool.false_eq_true, ↓reduceIte] at hh
    rw [hh]
    rfl
  · change RealModes.realMetric (G ∘ planeCoordinateIsometry.symm)
      SmallModes.dy SmallModes.dy p + _ = _
    have hh := realMetric_coordinate hG p false false
    simp only [Bool.false_eq_true, ↓reduceIte] at hh
    rw [hh]
    rfl
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open JetPolynomial JetPolynomial.Perturbation
variable {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
lemma meanTensorPolynomial_global_extension {Q : Set LowJet} (hQ : IsCompact Q)
    (hQO : Q ⊆ O) (n : ℕ) :
    ∃ P : Fin 3 → Fin n → Expression,
      (∀ k r, (P k r).SmoothCoeffs univ) ∧
      (∀ k r, (P k r).order = (l.meanTensorPolynomial n k r).order) ∧
      (∀ k r, (P k r).loss = (l.meanTensorPolynomial n k r).loss) ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space), ContDiff ℝ ∞ G →
        ∀ (z : ℝ) (p : JetPolynomial.Base), lowJet G p ∈ Q →
        coordinateMetricMap P z G (planeCoordinateIsometry p) =
          l.meanTensorOperator n z G (planeCoordinateIsometry p) := by
  classical
  choose P hs ho hl he using fun k r => Expression.exists_global_extension O.isOpen
    (l.meanTensorPolynomial_smooth n k r) hQ hQO
  refine ⟨P,hs,ho,hl,?_⟩
  intro G hG z p hp
  rw [← l.coordinateMetricMap_eq_meanTensorOperator hG]
  have hpoly : coordinatePolynomialValue P z G 0 (planeCoordinateIsometry p) =
      coordinatePolynomialValue (l.meanTensorPolynomial n) z G 0 (planeCoordinateIsometry p) := by
    funext k
    unfold coordinatePolynomialValue
    apply Finset.sum_congr rfl
    intro r _
    rw [he k r G (planeCoordinateIsometry.symm (planeCoordinateIsometry p),0)
      (by simpa only [planeCoordinateIsometry.symm_apply_apply] using hp)]
  change RealModes.realMetricTensor (G ∘ planeCoordinateIsometry.symm) (planeCoordinateIsometry p)+
    coordinatePolynomialValue P z G 0 (planeCoordinateIsometry p) = _
  rw [hpoly]
  rfl
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation
local instance primitivePolyFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance primitivePolyFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance primitivePolyDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance primitivePolyDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance primitivePolySectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance primitivePolySectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def primitiveAtlasPolynomial {n : ℕ} (i : A.centers) (P : Fin 3 → Fin n → Expression)
    (j : A.centers) : Fin 3 → Fin n → Expression := by
  classical
  exact if j = i then P else fun _ _ => Expression.coeff (fun _ => 0)
omit [CompactSpace M] in
lemma primitiveAtlasPolynomial_smooth {n : ℕ} (i : A.centers)
    {P : Fin 3 → Fin n → Expression} (hP : ∀ k r, (P k r).SmoothCoeffs univ) :
    ∀ j k r, (A.primitiveAtlasPolynomial i P j k r).SmoothCoeffs univ := by
  classical
  intro j k r
  by_cases hji : j = i
  · simpa only [primitiveAtlasPolynomial,if_pos hji] using hP k r
  · simp only [primitiveAtlasPolynomial,if_neg hji,Expression.SmoothCoeffs]
    exact contDiffOn_const
omit [CompactSpace M] in
lemma atlasPolynomialValue_primitive {n : ℕ} (i : A.centers)
    (P : Fin 3 → Fin n → Expression) (z : ℝ) (G : M → Space) :
    A.atlasPolynomialValue (A.primitiveAtlasPolynomial i P) z G =
      A.bundleRestore A.tensorTriv i (fun y => fiberFromThree
        (coordinatePolynomialValue P z (A.jetChartMap i G) 0 (planeCoordinateIsometry y))) := by
  classical
  funext p
  unfold atlasPolynomialValue tensorPlaneRestore
  rw [Finset.sum_eq_single i]
  · simp [primitiveAtlasPolynomial]
  · intro j _ hji
    have hz : coordinatePolynomialValue (A.primitiveAtlasPolynomial i P j) z (A.jetChartMap j G) 0 = 0 := by
      funext x k
      simp only [primitiveAtlasPolynomial,if_neg hji,coordinatePolynomialValue,Expression.eval,
        mul_zero,Finset.sum_const_zero,Pi.zero_apply]
    simp only [hz,Pi.zero_apply,map_zero,bundleRestore,smul_zero]
  · exact fun hi => False.elim (hi (Finset.mem_univ _))
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation LocalPeriodicExpansion CovarianceCorrector
local instance periodicMetricFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance periodicMetricFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance periodicMetricDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance periodicMetricDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance periodicMetricSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance periodicMetricSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma restored_metric_increment (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (f : SmallModes.Base → Space)
    (hf : ContDiff ℝ ∞ f)
    (hsp : tsupport f ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    inducedTensor (F+restore (i : M) (A.outer i) (f ∘ planeCoordinateIsometry))-inducedTensor F =
      A.bundleRestore A.tensorTriv i (fun y => fiberFromThree
        (RealModes.realMetricTensor (spaceCoordinates ∘ (A.vectorPlaneRead i F+f)) (planeCoordinateIsometry y)-
          RealModes.realMetricTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) (planeCoordinateIsometry y))) := by
  have hrest := restore_smooth (i : M) (A.outer_smooth i) (A.outer_support i)
    (hf.comp planeCoordinateIsometry.contDiff)
  rw [inducedTensor_add hF hrest]
  have he : (inducedTensor F+linearMetricTensor F (restore (i : M) (A.outer i) (f ∘ planeCoordinateIsometry))+
      inducedTensor (restore (i : M) (A.outer i) (f ∘ planeCoordinateIsometry)))-inducedTensor F =
      linearMetricTensor F (restore (i : M) (A.outer i) (f ∘ planeCoordinateIsometry))+
        inducedTensor (restore (i : M) (A.outer i) (f ∘ planeCoordinateIsometry)) := by abel
  rw [he,A.restored_linearized_metric i hF f hf hsp,A.restored_metric_tensor i f hf hsp,
    ← A.bundleRestore_add]
  congr 1
  funext y
  have hcoord : spaceCoordinates ∘ (A.vectorPlaneRead i F+f) =
      (fun x => spaceCoordinates (A.vectorPlaneRead i F x)+spaceCoordinates (f x)) := by
    funext x
    exact map_add spaceCoordinates _ _
  rw [hcoord]
  have hadd := RealModes.realMetricTensor_add
    ((spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hF)).differentiable
      (by simp) (planeCoordinateIsometry y))
    ((spaceCoordinates.contDiff.comp hf).differentiable (by simp) (planeCoordinateIsometry y))
  change RealModes.realMetricTensor
    (fun x => spaceCoordinates (A.vectorPlaneRead i F x)+spaceCoordinates (f x))
    (planeCoordinateIsometry y) = _ at hadd
  rw [hadd]
  simp only [Pi.add_apply]
  rw [← map_add]
  congr 1
  abel
lemma periodicAtlasAnsatz_metric (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    {O : TopologicalSpace.Opens JetPolynomial.Base} (U : ℕ → Family O Space)
    {K : Set JetPolynomial.Base} (hK : IsClosed K) (hKO : K ⊆ O)
    (hKA : K ⊆ (A.chartWeightCompact i : Set JetPolynomial.Base))
    (hzero : ∀ j x, x ∉ K → (U j).val x = 0)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ) :
    inducedTensor (A.periodicAtlasAnsatz i F U ℓ L z)-inducedTensor F =
      A.bundleRestore A.tensorTriv i (fun y => fiberFromThree
        (RealModes.realMetricTensor
          (spaceCoordinates ∘ finiteAnsatz (A.vectorChartRead i F) U ℓ L z ∘ planeCoordinateIsometry.symm)
          (planeCoordinateIsometry y)-
          RealModes.realMetricTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) (planeCoordinateIsometry y))) := by
  let H := finiteAnsatz (A.vectorChartRead i F) U ℓ L z-A.vectorChartRead i F
  have hH := (finiteAnsatz_smooth_global (A.vectorChartRead_smooth i hF) U hK hKO
    (fun j x _ hx => hzero j x hx) ℓ L z).sub (A.vectorChartRead_smooth i hF)
  have hs := (finiteAnsatz_tsupport_sub (A.vectorChartRead i F) U hK hzero ℓ L z).trans hKA
  have hsp : tsupport (H ∘ planeCoordinateIsometry.symm) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) := by
    intro x hx
    have hh := hs (tsupport_comp_preimage H planeCoordinateIsometry.symm
      planeCoordinateIsometry.symm.continuous hx)
    exact ⟨planeCoordinateIsometry.symm x,hh,planeCoordinateIsometry.apply_symm_apply x⟩
  have hr := A.restored_metric_increment i hF (H ∘ planeCoordinateIsometry.symm)
    (hH.comp planeCoordinateIsometry.symm.contDiff) hsp
  have he : (H ∘ planeCoordinateIsometry.symm) ∘ planeCoordinateIsometry = H := by
    funext x
    simp
  have hb : A.vectorPlaneRead i F+H ∘ planeCoordinateIsometry.symm =
      finiteAnsatz (A.vectorChartRead i F) U ℓ L z ∘ planeCoordinateIsometry.symm := by
    funext x
    change A.vectorChartRead i F (planeCoordinateIsometry.symm x)+
      (finiteAnsatz (A.vectorChartRead i F) U ℓ L z (planeCoordinateIsometry.symm x)-
        A.vectorChartRead i F (planeCoordinateIsometry.symm x)) = _
    simp only [Function.comp_apply]
    abel
  rw [he,hb] at hr
  exact hr
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation LocalPeriodicExpansion CovarianceCorrector
local instance primitiveErrorFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance primitiveErrorFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance primitiveErrorDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance primitiveErrorDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance primitiveErrorSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance primitiveErrorSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma periodicAtlasAnsatz_defect (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    {O : TopologicalSpace.Opens JetPolynomial.Base} (U : ℕ → Family O Space)
    {K : Set JetPolynomial.Base} (hK : IsClosed K) (hKO : K ⊆ O)
    (hKA : K ⊆ (A.chartWeightCompact i : Set JetPolynomial.Base))
    (hzero : ∀ j x, x ∉ K → (U j).val x = 0)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ)
    {n : ℕ} (P : Fin 3 → Fin n → Expression)
    (γ : ∀ x : M, CovariantTwoTensor x) (H : SmallModes.Base → PhaseMean.Tensor) :
    inducedTensor (A.periodicAtlasAnsatz i F U ℓ L z)-
        (γ+A.bundleRestore A.tensorTriv i (fun y => fiberFromThree (H (planeCoordinateIsometry y)))) =
      (A.atlasPolynomialMetric (A.primitiveAtlasPolynomial i P) z F-γ)+
        A.bundleRestore A.tensorTriv i (fun y => fiberFromThree
          (RealModes.realMetricTensor
            (spaceCoordinates ∘ finiteAnsatz (A.vectorChartRead i F) U ℓ L z ∘ planeCoordinateIsometry.symm)
              (planeCoordinateIsometry y)-
            RealModes.realMetricTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) (planeCoordinateIsometry y)-
            coordinatePolynomialValue P z (A.jetChartMap i F) 0 (planeCoordinateIsometry y)-
            H (planeCoordinateIsometry y))) := by
  have hm := A.periodicAtlasAnsatz_metric i hF U hK hKO hKA hzero ℓ L z
  have hp := A.atlasPolynomialValue_primitive i P z F
  have he : inducedTensor (A.periodicAtlasAnsatz i F U ℓ L z) = inducedTensor F+
      A.bundleRestore A.tensorTriv i (fun y => fiberFromThree
        (RealModes.realMetricTensor
          (spaceCoordinates ∘ finiteAnsatz (A.vectorChartRead i F) U ℓ L z ∘ planeCoordinateIsometry.symm)
            (planeCoordinateIsometry y)-
          RealModes.realMetricTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) (planeCoordinateIsometry y))) := by
    rw [← hm]
    abel
  rw [he,atlasPolynomialMetric,hp]
  funext p
  simp only [Pi.add_apply,Pi.sub_apply,bundleRestore,map_sub,smul_sub]
  abel
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation LocalPeriodicExpansion CovarianceCorrector WeightedEstimates
local instance primitiveBoundFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance primitiveBoundFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance primitiveBoundDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance primitiveBoundDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance primitiveBoundSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance primitiveBoundSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def periodicAtlasRemainder (i : A.centers) (F : M → Space)
    {O : TopologicalSpace.Opens JetPolynomial.Base} (U : ℕ → Family O Space)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ)
    {n : ℕ} (P : Fin 3 → Fin n → Expression) (H : SmallModes.Base → PhaseMean.Tensor) :
    SmallModes.Base → PhaseMean.Tensor :=
  RealModes.realMetricTensor
    (spaceCoordinates ∘ finiteAnsatz (A.vectorChartRead i F) U ℓ L z ∘ planeCoordinateIsometry.symm)-
    RealModes.realMetricTensor (spaceCoordinates ∘ A.vectorPlaneRead i F)-
    coordinatePolynomialValue P z (A.jetChartMap i F) 0-H
lemma periodicAtlasRemainder_smooth (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    {O : TopologicalSpace.Opens JetPolynomial.Base} (U : ℕ → Family O Space)
    {K : Set JetPolynomial.Base} (hK : IsClosed K) (hKO : K ⊆ O)
    (hzero : ∀ j x, x ∉ K → (U j).val x = 0)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ)
    {n : ℕ} {P : Fin 3 → Fin n → Expression} (hP : ∀ k r, (P k r).SmoothCoeffs univ)
    {H : SmallModes.Base → PhaseMean.Tensor} (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (A.periodicAtlasRemainder i F U ℓ L z P H) := by
  have ha := finiteAnsatz_smooth_global (A.vectorChartRead_smooth i hF) U hK hKO
    (fun j x _ hx => hzero j x hx) ℓ L z
  have hmetric (f : SmallModes.Base → RealModes.RVec 4) (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (RealModes.realMetricTensor f) :=
    contDiffOn_univ.mp (RealModes.contDiffOn_realMetricTensor isOpen_univ hf.contDiffOn)
  exact (((hmetric _ (spaceCoordinates.contDiff.comp (ha.comp planeCoordinateIsometry.symm.contDiff))).sub
    (hmetric _ (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hF)))).sub
    (coordinatePolynomialValue_smooth hP (A.jetChartMap_smooth i hF) z)).sub hH
theorem periodicAtlasAnsatz_error_bound (i : A.centers) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (F : M → Space), ContMDiff planeModel spaceModel ∞ F →
    ∀ (O : TopologicalSpace.Opens JetPolynomial.Base) (U : ℕ → Family O Space)
      (K : Set JetPolynomial.Base), IsClosed K → K ⊆ O →
      K ⊆ (A.chartWeightCompact i : Set JetPolynomial.Base) →
      (∀ j x, x ∉ K → (U j).val x = 0) →
    ∀ (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ) (n : ℕ)
      (P : Fin 3 → Fin n → Expression), (∀ k r, (P k r).SmoothCoeffs univ) →
    ∀ (γ : ∀ x : M, CovariantTwoTensor x),
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (γ x)) →
    ∀ (H : SmallModes.Base → PhaseMean.Tensor), ContDiff ℝ ∞ H →
    ∀ (s C E : ℝ), 0 < s → s ≤ 1 → 0 ≤ E →
      A.TensorWeightedBound s m C (A.atlasPolynomialMetric (A.primitiveAtlasPolynomial i P) z F-γ) →
      WeightedEstimates.WeightedBound univ s m E (A.periodicAtlasRemainder i F U ℓ L z P H) →
      A.TensorWeightedBound s m (C+D*E)
        (inducedTensor (A.periodicAtlasAnsatz i F U ℓ L z)-
          (γ+A.bundleRestore A.tensorTriv i (fun y => fiberFromThree (H (planeCoordinateIsometry y))))) := by
  obtain ⟨D,hD,hd⟩ := A.single_tensor_restore_bound i m
  refine ⟨D,hD,?_⟩
  intro F hF O U K hK hKO hKA hzero ℓ L z n P hP γ hγ H hH s C E hs hs1 hE hmean hrem
  have hR := A.periodicAtlasRemainder_smooth i hF U hK hKO hzero ℓ L z hP hH
  have hr := hd _ s E hs hs1 hE hR hrem
  have hRs := A.bundleRestore_smooth A.tensorTriv A.tensorTriv_domain i
    (fiberFromThree.contDiff.comp (hR.comp planeCoordinateIsometry.contDiff))
  have hm := (A.atlasPolynomialMetric_smooth (A.primitiveAtlasPolynomial_smooth i hP) hF z).sub_section hγ
  have hb := A.tensorWeightedBound_add hm hRs hs.le hmean hr
  rw [A.periodicAtlasAnsatz_defect i hF U hK hKO hKA hzero ℓ L z P γ H]
  exact hb
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation LocalPeriodicExpansion CovarianceCorrector WeightedEstimates
local instance primitiveLocalBoundFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance primitiveLocalBoundFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance primitiveLocalBoundDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance primitiveLocalBoundDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance primitiveLocalBoundSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance primitiveLocalBoundSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem periodicAtlasAnsatz_error_bound_on_outer (i : A.centers)
    {V : Set JetPolynomial.Base} (hV : IsOpen V)
    (houter : (chart (i : M)) '' tsupport (A.outer i) ⊆ V) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (F : M → Space), ContMDiff planeModel spaceModel ∞ F →
    ∀ (O : TopologicalSpace.Opens JetPolynomial.Base) (U : ℕ → Family O Space)
      (K : Set JetPolynomial.Base), IsClosed K → K ⊆ O →
      K ⊆ (A.chartWeightCompact i : Set JetPolynomial.Base) →
      (∀ j x, x ∉ K → (U j).val x = 0) →
    ∀ (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ) (n : ℕ)
      (P : Fin 3 → Fin n → Expression), (∀ k r, (P k r).SmoothCoeffs univ) →
    ∀ (γ : ∀ x : M, CovariantTwoTensor x),
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (γ x)) →
    ∀ (H : SmallModes.Base → PhaseMean.Tensor), ContDiff ℝ ∞ H →
    ∀ (s C E : ℝ), 0 < s → s ≤ 1 → 0 ≤ E →
      A.TensorWeightedBound s m C (A.atlasPolynomialMetric (A.primitiveAtlasPolynomial i P) z F-γ) →
      WeightedEstimates.WeightedBound (planeCoordinateIsometry.symm ⁻¹' V) s m E (A.periodicAtlasRemainder i F U ℓ L z P H) →
      A.TensorWeightedBound s m (C+D*E)
        (inducedTensor (A.periodicAtlasAnsatz i F U ℓ L z)-
          (γ+A.bundleRestore A.tensorTriv i (fun y => fiberFromThree (H (planeCoordinateIsometry y))))) := by
  obtain ⟨D,hD,hd⟩ := A.single_tensor_restore_bound_on_outer i hV houter m
  refine ⟨D,hD,?_⟩
  intro F hF O U K hK hKO hKA hzero ℓ L z n P hP γ hγ H hH s C E hs hs1 hE hmean hrem
  have hR := A.periodicAtlasRemainder_smooth i hF U hK hKO hzero ℓ L z hP hH
  have hr := hd _ s E hs hs1 hE hR hrem
  have hRs := A.bundleRestore_smooth A.tensorTriv A.tensorTriv_domain i
    (fiberFromThree.contDiff.comp (hR.comp planeCoordinateIsometry.contDiff))
  have hm := (A.atlasPolynomialMetric_smooth (A.primitiveAtlasPolynomial_smooth i hP) hF z).sub_section hγ
  have hb := A.tensorWeightedBound_add hm hRs hs.le hmean hr
  rw [A.periodicAtlasAnsatz_defect i hF U hK hKO hKA hzero ℓ L z P γ H]
  exact hb
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.LocalPeriodicExpansion
open JetPolynomial JetPolynomial.Perturbation SmallModes
lemma metric_coordinate_pair {f : JetPolynomial.Base → ClosedSurfaceR4.Space}
    (hf : ContDiff ℝ ∞ f) (p : JetPolynomial.Base) (b c : Bool) :
    RealModes.realMetric (spaceCoordinates ∘ f ∘ planeCoordinateIsometry.symm)
      (if b then dx else dy) (if c then dx else dy) (planeCoordinateIsometry p) =
      inner ℝ
        (fderiv ℝ f p (MetricPolynomial.metricDirection (coordinateVector 0) (coordinateVector 1) b))
        (fderiv ℝ f p (MetricPolynomial.metricDirection (coordinateVector 0) (coordinateVector 1) c)) := by
  have he := euclidean_metric_coordinate_value (f ∘ planeCoordinateIsometry.symm)
    ((hf.comp planeCoordinateIsometry.symm.contDiff).differentiable (by simp) (planeCoordinateIsometry p))
    (if b then dx else dy) (if c then dx else dy)
  rw [RealModes.evaluate_realMetricTensor] at he
  have hd (v : SmallModes.Base) :
      fderiv ℝ (f ∘ planeCoordinateIsometry.symm) (planeCoordinateIsometry p) v =
        fderiv ℝ f p (planeCoordinateIsometry.symm v) := by
    rw [fderiv_comp _ (hf.differentiable (by simp) _)
      planeCoordinateIsometry.symm.differentiableAt]
    simp only [ContinuousLinearMap.comp_apply,planeCoordinateIsometry.symm_apply_apply]
    change (fderiv ℝ f p)
      ((fderiv ℝ planeCoordinateIsometry.symm.toContinuousLinearEquiv.toContinuousLinearMap
        (planeCoordinateIsometry p)) v) = _
    rw [planeCoordinateIsometry.symm.toContinuousLinearEquiv.toContinuousLinearMap.fderiv]
    rfl
  have hdir (d : Bool) : planeCoordinateIsometry.symm (if d then dx else dy) =
      MetricPolynomial.metricDirection (coordinateVector 0) (coordinateVector 1) d := by
    cases d <;> ext i <;> fin_cases i <;> rfl
  simpa only [Function.comp_assoc,hd,hdir] using he
lemma metric_coordinate_tensor {f : JetPolynomial.Base → ClosedSurfaceR4.Space}
    (hf : ContDiff ℝ ∞ f) (p : JetPolynomial.Base) :
    RealModes.realMetricTensor (spaceCoordinates ∘ f ∘ planeCoordinateIsometry.symm)
      (planeCoordinateIsometry p) =
    ![inner ℝ (fderiv ℝ f p (coordinateVector 0)) (fderiv ℝ f p (coordinateVector 0)),
      inner ℝ (fderiv ℝ f p (coordinateVector 0)) (fderiv ℝ f p (coordinateVector 1)),
      inner ℝ (fderiv ℝ f p (coordinateVector 1)) (fderiv ℝ f p (coordinateVector 1))] := by
  ext k
  fin_cases k
  · exact metric_coordinate_pair hf p true true
  · exact metric_coordinate_pair hf p true false
  · exact metric_coordinate_pair hf p false false
end ClosedSurfaceR4.LocalPeriodicExpansion
end
end

section
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open RealModes JetPolynomial JetVelocityCoordinates LocalPeriodicExpansion CovarianceCorrector WeightedEstimates
variable {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
theorem uniform_primitive_remainder {a : JetPolynomial.Base → ℝ} (ha : ContDiff ℝ ∞ a)
    (hamp : l.HasSpatialAmplitude a) {S : TopologicalSpace.Opens JetPolynomial.Base}
    {K : Set LowJet} (hK : IsCompact K) (hKO : K ⊆ O)
    (n : ℕ) (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0) :
    ∃ loss : ℕ, ∀ (m : ℕ) (B : ℝ), 1 ≤ B → ∃ D : ℝ, 0 ≤ D ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (hG : ContDiff ℝ ∞ G)
        (hGK : MapsTo (lowJet G) S K) (s z : ℝ), 0 < z → z ≤ s → s ≤ 1 →
      WeightedBound S s (m+(2*(n+1)+1)) B (lowJet G) →
      let g := l.geometry G hG (fun _ hp => hKO (hGK hp))
      ∀ U : ℕ → Family S Euclidean,
        (∀ i, VectorExpression.Represents G (l.coefficientExpressions n i) (U i)) →
        U 0 = g.initial → (g.yyCoefficient U 1).fluct = 0 →
        (∀ r, 1 ≤ r → r ≤ n →
          (g.xxCoefficient (coordinateVector 0) U r).fluct = 0 ∧
          (g.xyCoefficient (coordinateVector 0) U r).fluct = 0 ∧
          (g.yyCoefficient U (r+1)).fluct = 0) →
      ∀ b c : Bool, WeightedBound S z m (D*z^(n+1)/s^loss)
        (fun p => inner ℝ
          (fderiv ℝ (finiteAnsatz (fun q => JetVelocityCoordinates.toEuclidean (G q))
            U ℓ (n+1) z) p
            (MetricPolynomial.metricDirection (coordinateVector 0) (coordinateVector 1) b))
          (fderiv ℝ (finiteAnsatz (fun q => JetVelocityCoordinates.toEuclidean (G q))
            U ℓ (n+1) z) p
            (MetricPolynomial.metricDirection (coordinateVector 0) (coordinateVector 1) c))-
          (l.meanOperator n b c z G p+(if b && c then a p^2 else 0))) := by
  classical
  choose d hd using fun bc : Bool × Bool => l.compact_primitive_error ha hamp hK hKO n bc.1 bc.2 ℓ hℓx hℓy
  let loss := Finset.univ.sup d
  refine ⟨loss,?_⟩
  intro m B hB
  choose C hC hc using fun bc : Bool × Bool => hd bc m B hB
  let D := ∑ bc : Bool × Bool, C bc
  have hD : 0 ≤ D := Finset.sum_nonneg (fun bc _ => hC bc)
  have hCD (bc : Bool × Bool) : C bc ≤ D :=
    Finset.single_le_sum (fun bc _ => hC bc) (Finset.mem_univ _)
  refine ⟨D,hD,?_⟩
  intro G hG hGK s z hz hzs hs1 hGb g U hU hinit hy hcoeff b c
  have hs : 0 < s := hz.trans_le hzs
  have hmean := l.meanOperator_smooth hG (fun _ hp => hKO (hGK hp)) n b c z
  have hzero : WeightedBound S s m 0
      (l.meanOperator n b c z G-l.meanOperator n b c z G) := by
    have he : l.meanOperator n b c z G-l.meanOperator n b c z G = (fun _ => (0 : ℝ)) := by
      funext p
      exact sub_self _
    rw [he]
    exact weightedBound_zero (S : Set JetPolynomial.Base) s m (F := ℝ)
  have hb := hc (b,c) G hG hGK s z hz hzs hs1 hGb U hU hinit hy hcoeff
    (l.meanOperator n b c z G) hmean 0 hzero
  simp only [add_zero] at hb
  apply hb.mono_const
  have hdl : d (b,c) ≤ loss := Finset.le_sup (Finset.mem_univ _)
  have hp : s^loss ≤ s^d (b,c) := pow_le_pow_of_le_one hs.le hs1 hdl
  calc
    C (b,c)*z^(n+1)/s^d (b,c) ≤ D*z^(n+1)/s^d (b,c) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hCD (b,c)) (pow_nonneg hz.le _)) (pow_nonneg hs.le _)
    _ ≤ D*z^(n+1)/s^loss := div_le_div_of_nonneg_left
      (mul_nonneg hD (pow_nonneg hz.le _)) (pow_pos hs _) hp
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open RealModes JetPolynomial JetVelocityCoordinates LocalPeriodicExpansion CovarianceCorrector WeightedEstimates
variable {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
theorem uniform_primitive_metric_remainder {a : JetPolynomial.Base → ℝ} (ha : ContDiff ℝ ∞ a)
    (hamp : l.HasSpatialAmplitude a) {S : TopologicalSpace.Opens JetPolynomial.Base}
    {K : Set LowJet} (hK : IsCompact K) (hKO : K ⊆ O)
    (n : ℕ) (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0) :
    ∃ loss : ℕ, ∀ (m : ℕ) (B : ℝ), 1 ≤ B → ∃ D : ℝ, 0 ≤ D ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (hG : ContDiff ℝ ∞ G)
        (hGK : MapsTo (lowJet G) S K) (s z : ℝ), 0 < z → z ≤ s → s ≤ 1 →
      WeightedBound S s (m+(2*(n+1)+1)) B (lowJet G) →
      let g := l.geometry G hG (fun _ hp => hKO (hGK hp))
      ∀ U : ℕ → Family S Euclidean,
        (∀ i, VectorExpression.Represents G (l.coefficientExpressions n i) (U i)) →
        (∀ i, ContDiff ℝ ∞ (fun y : JetPolynomial.Base × ℝ => (U i).val y.1 (y.2 : Period))) →
        U 0 = g.initial → (g.yyCoefficient U 1).fluct = 0 →
        (∀ r, 1 ≤ r → r ≤ n →
          (g.xxCoefficient (coordinateVector 0) U r).fluct = 0 ∧
          (g.xyCoefficient (coordinateVector 0) U r).fluct = 0 ∧
          (g.yyCoefficient U (r+1)).fluct = 0) →
      WeightedBound S z m (D*z^(n+1)/s^loss)
        (fun p => RealModes.realMetricTensor
          (spaceCoordinates ∘ finiteAnsatz (fun q => JetVelocityCoordinates.toEuclidean (G q)) U ℓ (n+1) z ∘
            planeCoordinateIsometry.symm) (planeCoordinateIsometry p)-
          l.meanTensorOperator n z G (planeCoordinateIsometry p)-![a p^2,0,0]) := by
  obtain ⟨loss,hb⟩ := l.uniform_primitive_remainder ha hamp hK hKO n ℓ hℓx hℓy
  refine ⟨loss,?_⟩
  intro m B hB
  obtain ⟨D,hD,hd⟩ := hb m B hB
  refine ⟨D,hD,?_⟩
  intro G hG hGK s z hz hzs hs1 hGb g U hrep hU hinit hy hcoeff
  have hs : 0 < s := hz.trans_le hzs
  have hGO : MapsTo (lowJet G) S O := fun _ hp => hKO (hGK hp)
  let f := finiteAnsatz (fun q => JetVelocityCoordinates.toEuclidean (G q)) U ℓ (n+1) z
  have hf : ContDiff ℝ ∞ f := by
    exact PeriodicExpansion.finiteAnsatz_smooth (JetVelocityCoordinates.toEuclidean.contDiff.comp hG)
      (globalCoefficients U hU) ℓ (n+1) z
  let E : Bool → Bool → JetPolynomial.Base → ℝ := fun b c p =>
    inner ℝ
      (fderiv ℝ f p (MetricPolynomial.metricDirection (coordinateVector 0) (coordinateVector 1) b))
      (fderiv ℝ f p (MetricPolynomial.metricDirection (coordinateVector 0) (coordinateVector 1) c))-
      (l.meanOperator n b c z G p+(if b && c then a p^2 else 0))
  have hEs (b c : Bool) : ContDiffOn ℝ ∞ (E b c) S := by
    have hdf := hf.fderiv_right (m := ∞) (by simp)
    apply ((hdf.clm_apply contDiff_const).inner ℝ (hdf.clm_apply contDiff_const)).contDiffOn.sub
    apply (l.meanOperator_smooth hG hGO n b c z).add
    split_ifs
    · exact (ha.pow 2).contDiffOn
    · exact contDiffOn_const
  have hEb (b c : Bool) : WeightedBound S z m (D*z^(n+1)/s^loss) (E b c) :=
    hd G hG hGK s z hz hzs hs1 hGb U hrep hinit hy hcoeff b c
  let bf : Fin 3 → Bool := ![true,true,false]
  let cf : Fin 3 → Bool := ![true,false,false]
  have hbvec := WeightedBound.pi S.isOpen.uniqueDiffOn hz
    (div_nonneg (mul_nonneg hD (pow_nonneg hz.le _)) (pow_nonneg hs.le _))
    (fun k : Fin 3 => hEs (bf k) (cf k)) (fun k => hEb (bf k) (cf k))
  have heq : (fun p => RealModes.realMetricTensor
      (spaceCoordinates ∘ f ∘ planeCoordinateIsometry.symm) (planeCoordinateIsometry p)-
      l.meanTensorOperator n z G (planeCoordinateIsometry p)-![a p^2,0,0]) =
        (fun p k => E (bf k) (cf k) p) := by
    funext p k
    rw [metric_coordinate_tensor hf p]
    fin_cases k <;>
      simp [E,bf,cf,meanTensorOperator,MetricPolynomial.metricDirection]
    ring
  rw [heq]
  exact hbvec
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open RealModes JetPolynomial JetVelocityCoordinates LocalPeriodicExpansion CovarianceCorrector WeightedEstimates
variable {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
theorem supported_primitive_expansion {a : JetPolynomial.Base → ℝ} (ha : ContDiff ℝ ∞ a)
    (hamp : l.HasSpatialAmplitude a) {S : TopologicalSpace.Opens JetPolynomial.Base}
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (n : ℕ) (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0) :
    ∃ loss : ℕ, ∀ (m : ℕ) (B : ℝ), 1 ≤ B → ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (_hG : ContDiff ℝ ∞ G)
        (_hGQ : MapsTo (lowJet G) S Q),
      ∀ K : Set JetPolynomial.Base, IsClosed K → K ⊆ S →
        (∀ p ∈ S, p ∉ K → ∀ t, l.velocity (lowJet G p,t) = normal (lowJet G p)) →
      ∃ U : ℕ → Family S Euclidean,
        (∀ i, ContDiff ℝ ∞ (fun y : JetPolynomial.Base × ℝ => (U i).val y.1 (y.2 : Period))) ∧
        (∀ i p, p ∉ K → (U i).val p = 0) ∧
        (∀ i, VectorExpression.Represents G (l.coefficientExpressions n i) (U i)) ∧
        U 0 = (l.geometry G _hG (fun _ hp => hQO (_hGQ hp))).initial ∧
        ∀ (s z : ℝ), 0 < z → z ≤ s → s ≤ 1 →
          WeightedBound S s (m+(2*(n+1)+1)) B (lowJet G) →
          WeightedBound S z m (C*z/s^loss)
            (fun p => finiteAnsatz (fun q => JetVelocityCoordinates.toEuclidean (G q))
              U ℓ (n+1) z p-JetVelocityCoordinates.toEuclidean (G p)) ∧
          WeightedBound S z m (D*z^(n+1)/s^loss)
            (fun p => RealModes.realMetricTensor
              (spaceCoordinates ∘ finiteAnsatz (fun q => JetVelocityCoordinates.toEuclidean (G q))
                U ℓ (n+1) z ∘ planeCoordinateIsometry.symm) (planeCoordinateIsometry p)-
              l.meanTensorOperator n z G (planeCoordinateIsometry p)-![a p^2,0,0]) := by
  obtain ⟨dc,hc⟩ := l.bounded_surface_correction (S := S) hQ hQO n ℓ
  obtain ⟨de,he⟩ := l.uniform_primitive_metric_remainder (S := S) ha hamp hQ hQO n ℓ hℓx hℓy
  refine ⟨max dc de,?_⟩
  intro m B hB
  obtain ⟨C,hC,hcb⟩ := hc m B hB
  obtain ⟨D,hD,heb⟩ := he m B hB
  refine ⟨C,D,hC,hD,?_⟩
  intro G hG hGQ K hK hKS hv
  obtain ⟨U,hinit,_,hU,hzero,hy,hcoeff,hrep,hbound⟩ := hcb G hG hGQ K hK hKS hv
  refine ⟨U,hU,hzero,hrep,hinit,?_⟩
  intro s z hz hzs hs1 hb
  have hs : 0 < s := hz.trans_le hzs
  have hden (d : ℕ) (hd : d ≤ max dc de) : s^(max dc de) ≤ s^d :=
    pow_le_pow_of_le_one hs.le hs1 hd
  constructor
  · exact (hbound s z hz hzs hs1 (hb.mono_order (by omega))).mono_const
      (div_le_div_of_nonneg_left (mul_nonneg hC hz.le)
        (pow_pos hs _) (hden dc (le_max_left _ _)))
  · exact (heb G hG hGQ s z hz hzs hs1 hb U hrep hU hinit hy hcoeff).mono_const
      (div_le_div_of_nonneg_left (mul_nonneg hD (pow_nonneg hz.le _))
        (pow_pos hs _) (hden de (le_max_right _ _)))
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation LocalPeriodicExpansion CovarianceCorrector WeightedEstimates
local instance primitiveExpansionFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance primitiveExpansionFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance primitiveExpansionDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance primitiveExpansionDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance primitiveExpansionSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance primitiveExpansionSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma euclidean_jetChartMap (i : A.centers) (G : M → Space) :
    (fun p => JetVelocityCoordinates.toEuclidean (A.jetChartMap i G p)) =
      A.vectorChartRead i G := by
  funext p
  exact spaceCoordinates.symm_apply_apply _
omit [CompactSpace M] in
lemma periodicAtlasRemainder_mean (i : A.centers) (G : M → Space)
    {S : TopologicalSpace.Opens JetPolynomial.Base} (U : ℕ → Family S Space)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ)
    {n : ℕ} (P : Fin 3 → Fin n → Expression) (H : SmallModes.Base → PhaseMean.Tensor)
    (p : SmallModes.Base) :
    A.periodicAtlasRemainder i G U ℓ L z P H p =
      RealModes.realMetricTensor
        (spaceCoordinates ∘ finiteAnsatz (A.vectorChartRead i G) U ℓ L z ∘ planeCoordinateIsometry.symm) p-
      coordinateMetricMap P z (A.jetChartMap i G) p-H p := by
  unfold periodicAtlasRemainder coordinateMetricMap
  rw [A.jetChartMap_plane]
  simp only [Pi.sub_apply,Pi.add_apply]
  abel
theorem supported_primitive_metric (i : A.centers)
    {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    {a : JetPolynomial.Base → ℝ} (ha : ContDiff ℝ ∞ a) (hamp : l.HasSpatialAmplitude a)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (houter : (chart (i : M)) '' tsupport (A.outer i) ⊆ S)
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (n : ℕ) (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0) :
    ∃ P : Fin 3 → Fin n → Expression, (∀ k r, (P k r).SmoothCoeffs univ) ∧
    ∃ loss : ℕ, ∀ (m : ℕ) (B : ℝ), 1 ≤ B → ∃ Dv D : ℝ, 0 ≤ Dv ∧ 0 ≤ D ∧
      ∀ (G : M → Space) (hG : ContMDiff planeModel spaceModel ∞ G)
        (hGQ : MapsTo (lowJet (A.jetChartMap i G)) S Q),
      ∀ K : Set JetPolynomial.Base, IsClosed K → K ⊆ S →
      K ⊆ (A.chartWeightCompact i : Set JetPolynomial.Base) →
      (∀ p ∈ S, p ∉ K → ∀ t,
        l.velocity (lowJet (A.jetChartMap i G) p,t) = SurfaceVelocityFamily.normal (lowJet (A.jetChartMap i G) p)) →
      ∃ U : ℕ → Family S Space,
        (∀ j p, p ∉ K → (U j).val p = 0) ∧
        (∀ j, ContDiff ℝ ∞ (fun y : JetPolynomial.Base × ℝ => (U j).val y.1 (y.2 : Period))) ∧
        (∀ j, VectorExpression.Represents (A.jetChartMap i G) (l.coefficientExpressions n j) (U j)) ∧
        U 0 = (l.geometry (A.jetChartMap i G) (A.jetChartMap_smooth i hG)
          (fun _ hp => hQO (hGQ hp))).initial ∧
        (∀ z, ContMDiff planeModel spaceModel ∞ (A.periodicAtlasAnsatz i G U ℓ (n+1) z)) ∧
      ∀ (s z : ℝ), 0 < z → z ≤ s → s ≤ 1 →
        WeightedEstimates.WeightedBound S s (m+(2*(n+1)+1)) B (lowJet (A.jetChartMap i G)) →
      A.WeightedBound z m (Dv*z/s^loss) (A.periodicAtlasAnsatz i G U ℓ (n+1) z-G) ∧
      ∀ (γ : ∀ x : M, CovariantTwoTensor x),
        ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
          (fun x => TotalSpace.mk' TensorFiber x (γ x)) →
      ∀ C : ℝ, A.TensorWeightedBound z m C
        (A.atlasPolynomialMetric (A.primitiveAtlasPolynomial i P) z G-γ) →
      A.TensorWeightedBound z m (C+D*z^(n+1)/s^loss)
        (inducedTensor (A.periodicAtlasAnsatz i G U ℓ (n+1) z)-
          (γ+A.bundleRestore A.tensorTriv i (fun y => fiberFromThree ![a y^2,0,0]))) := by
  obtain ⟨P,hP,_,_,hmean⟩ := l.meanTensorPolynomial_global_extension hQ hQO n
  obtain ⟨loss,hloss⟩ := l.supported_primitive_expansion (S := S) ha hamp hQ hQO n ℓ hℓx hℓy
  refine ⟨P,hP,loss,?_⟩
  intro m B hB
  obtain ⟨C₀,D₀,hC₀,hD₀,hconstruct⟩ := hloss m B hB
  obtain ⟨Dr,hDr,hr⟩ := A.periodicAtlasAnsatz_error_bound_on_outer i S.isOpen houter m
  obtain ⟨Dv,hDv,hvb⟩ := A.periodicAtlasAnsatz_increment_bound i m
  refine ⟨Dv*C₀,Dr*D₀,mul_nonneg hDv hC₀,mul_nonneg hDr hD₀,?_⟩
  intro G hG hGQ K hK hKS hKA hv
  have hGj := A.jetChartMap_smooth i hG
  obtain ⟨U,hU,hzero,hrep,hinit,hrem⟩ := hconstruct (A.jetChartMap i G) hGj hGQ K hK hKS hv
  refine ⟨U,hzero,hU,hrep,hinit,
    fun z => A.periodicAtlasAnsatz_smooth i hG U hK hKS hzero ℓ (n+1) z,?_⟩
  intro s z hz hzs hs1 hGb
  have hs : 0 < s := hz.trans_le hzs
  have hz1 : z ≤ 1 := hzs.trans hs1
  have hlocalIncrement : WeightedEstimates.WeightedBound S z m (C₀*z/s^loss)
      (finiteAnsatz (A.vectorChartRead i G) U ℓ (n+1) z-A.vectorChartRead i G) := by
    apply (hrem s z hz hzs hs1 hGb).1.congr
    intro p _
    simp only [JetVelocityCoordinates.toEuclidean,jetChartMap,Function.comp_apply,
      ContinuousLinearEquiv.symm_apply_apply,Pi.sub_apply]
  refine ⟨?_,?_⟩
  · have hv := hvb G hG S U K hK hKS hzero ℓ (n+1) z z (C₀*z/s^loss) hz hz1
      (div_nonneg (mul_nonneg hC₀ hz.le) (pow_nonneg hs.le _)) hlocalIncrement
    simpa only [mul_div_assoc,mul_assoc] using hv
  intro γ hγ C hsolved
  let H : SmallModes.Base → PhaseMean.Tensor := fun x => ![a (planeCoordinateIsometry.symm x)^2,0,0]
  have hH : ContDiff ℝ ∞ H := by
    apply contDiff_pi.mpr
    intro k
    fin_cases k
    · exact (ha.comp planeCoordinateIsometry.symm.contDiff).pow 2
    · exact contDiff_const
    · exact contDiff_const
  have hR := A.periodicAtlasRemainder_smooth i hG U hK hKS hzero ℓ (n+1) z hP hH
  have hlocal : WeightedEstimates.WeightedBound S z m (D₀*z^(n+1)/s^loss)
      (A.periodicAtlasRemainder i G U ℓ (n+1) z P H ∘ planeCoordinateIsometry) := by
    apply (hrem s z hz hzs hs1 hGb).2.congr
    intro p hp
    rw [Function.comp_apply,A.periodicAtlasRemainder_mean,
      hmean _ hGj z p (hGQ hp),← A.euclidean_jetChartMap i G]
    simp only [H,planeCoordinateIsometry.symm_apply_apply]
  have htransport := weightedBound_comp_isometry_on planeCoordinateIsometry.symm S.isOpen
    (hR.comp planeCoordinateIsometry.contDiff) hlocal
  have heq : (A.periodicAtlasRemainder i G U ℓ (n+1) z P H ∘ planeCoordinateIsometry) ∘
      planeCoordinateIsometry.symm = A.periodicAtlasRemainder i G U ℓ (n+1) z P H := by
    funext p
    simp
  change WeightedEstimates.WeightedBound (planeCoordinateIsometry.symm ⁻¹' (S : Set JetPolynomial.Base))
    z m (D₀*z^(n+1)/s^loss) ((A.periodicAtlasRemainder i G U ℓ (n+1) z P H ∘
      planeCoordinateIsometry) ∘ planeCoordinateIsometry.symm) at htransport
  rw [heq] at htransport
  have hb := hr G hG S U K hK hKS hKA hzero ℓ (n+1) z n P hP γ hγ H hH
    z C (D₀*z^(n+1)/s^loss) hz hz1
    (div_nonneg (mul_nonneg hD₀ (pow_nonneg hz.le _)) (pow_nonneg hs.le _)) hsolved htransport
  simpa only [H,planeCoordinateIsometry.symm_apply_apply,mul_div_assoc,mul_assoc] using hb
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.RealModes
open SmallModes WeightedEstimates
lemma isOpen_secondFormMargin (c : ℝ) : IsOpen
    {J : RealTwoJet | NormalFrame.gramDet (J 0) (J 1) ≠ 0 ∧ c < ‖secondTensorFromJet J‖} := by
  apply isOpen_iff_mem_nhds.mpr
  intro J hJ
  have hd : Continuous (fun K : RealTwoJet => NormalFrame.gramDet (K 0) (K 1)) := by
    unfold NormalFrame.gramDet dotProduct
    fun_prop
  exact (hd.continuousAt.eventually_ne hJ.1).and
    ((contDiffAt_secondTensorFromJet hJ.1).continuousAt.norm.preimage_mem_nhds
      (isOpen_Ioi.mem_nhds hJ.2))
theorem compact_secondForm_margin {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {K : Set Base} (hK : IsCompact K)
    (hI : ∀ p ∈ K, Function.Injective (fderiv ℝ F p))
    (hB : ∀ p ∈ K, realSecondTensor F p ≠ 0) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ G : RField 4,
      (∀ p ∈ K, ‖realTwoJet G p-realTwoJet F p‖ < ε) →
      ∀ p ∈ K, Function.Injective (fderiv ℝ G p) ∧ c < ‖realSecondTensor G p‖ := by
  let Q := realTwoJet F '' K
  have hQ : IsCompact Q := hK.image (contDiff_realTwoJet hF).continuous
  have hD : ∀ J ∈ Q, NormalFrame.gramDet (J 0) (J 1) ≠ 0 := by
    rintro J ⟨p,hp,rfl⟩
    exact gramDet_ne_zero_of_injective _ (hI p hp)
  have hN : ∀ J ∈ Q, 0 < ‖secondTensorFromJet J‖ := by
    rintro J ⟨p,hp,rfl⟩
    exact norm_pos_iff.mpr (hB p hp)
  by_cases hQne : Q.Nonempty
  · have hcont : ContinuousOn (fun J => ‖secondTensorFromJet J‖) Q :=
      fun J hJ => ((contDiffAt_secondTensorFromJet (hD J hJ)).continuousAt.norm).continuousWithinAt
    obtain ⟨J,hJ,hmin⟩ := hQ.exists_isMinOn hQne hcont
    let c := ‖secondTensorFromJet J‖/2
    have hc : 0 < c := half_pos (hN J hJ)
    have hsub : Q ⊆ {H : RealTwoJet |
        NormalFrame.gramDet (H 0) (H 1) ≠ 0 ∧ c < ‖secondTensorFromJet H‖} := by
      intro H hH
      exact ⟨hD H hH,(half_lt_self (hN J hJ)).trans_le (hmin hH)⟩
    obtain ⟨ε,hε,he⟩ := hQ.exists_thickening_subset_open (isOpen_secondFormMargin c) hsub
    refine ⟨ε,c,hε,hc,?_⟩
    intro G hGF p hp
    have hmem := he (Metric.mem_thickening_iff.mpr
      ⟨realTwoJet F p,mem_image_of_mem _ hp,by simpa only [dist_eq_norm] using hGF p hp⟩)
    exact ⟨injective_of_gramDet_ne_zero _ hmem.1,hmem.2⟩
  · refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
    intro G _ p hp
    exact False.elim (hQne ⟨realTwoJet F p,mem_image_of_mem _ hp⟩)
theorem compact_secondForm_C2_margin {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {K : Set Base} (hK : IsCompact K)
    (hI : ∀ p ∈ K, Function.Injective (fderiv ℝ F p))
    (hB : ∀ p ∈ K, realSecondTensor F p ≠ 0) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ G : RField 4, ContDiff ℝ ∞ G →
      ∀ b : ℝ, 0 ≤ b → b < ε → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 b (G-F) →
      ∀ p ∈ K, Function.Injective (fderiv ℝ G p) ∧ c < ‖realSecondTensor G p‖ := by
  obtain ⟨ε,c,hε,hc,he⟩ := compact_secondForm_margin hF hK hI hB
  refine ⟨ε,c,hε,hc,?_⟩
  intro G hG b hb hbε hclose
  apply he G
  intro p _
  have hh := norm_realTwoJet_le (hG.sub hF) hb hclose p
  change ‖realTwoJet (G-F) p‖ ≤ b at hh
  rw [realTwoJet_sub hG hF] at hh
  exact hh.trans_lt hbε
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes RealModes PhaseGeometry WeightedEstimates JetPolynomial.Perturbation
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma compact_read_secondForm_C2_margin {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (i : A.centers)
    (K : TopologicalSpace.Compacts SmallModes.Base)
    (hI : ∀ x ∈ (K : Set SmallModes.Base),
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) x))
    (hB : ∀ x ∈ (K : Set SmallModes.Base),
      realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x ≠ 0) :
    ∃ ρ c : ℝ, 0 < ρ ∧ 0 < c ∧ ∀ G : M → Space,
      ContMDiff planeModel spaceModel ∞ G → ∀ b : ℝ, 0 ≤ b → b < ρ →
      A.WeightedBound 1 2 b (G-F) → ∀ x ∈ (K : Set SmallModes.Base),
      c < ‖realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i G) x‖ := by
  obtain ⟨r,c,hr,hc,hmargin⟩ := compact_secondForm_C2_margin
    (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hF)) K.isCompact hI hB
  obtain ⟨D,hD,hd⟩ := A.vectorPlaneRead_bound (V := Space) i 2
  let L := ‖spaceCoordinates.toContinuousLinearMap‖*D
  have hL : 0 ≤ L := mul_nonneg (norm_nonneg _) hD
  have hLp : 0 < 1+L := by linarith
  refine ⟨r/(1+L),c,div_pos hr hLp,hc,?_⟩
  intro G hG b hb hbr hclose x hx
  have hread := hd (G-F) 1 b zero_lt_one le_rfl hb (hG.sub hF) hclose
  have hlocal := hread.linear uniqueDiffOn_univ zero_le_one
    (A.vectorPlaneRead_smooth i (hG.sub hF)).contDiffOn spaceCoordinates.toContinuousLinearMap
  change WeightedEstimates.WeightedBound univ 1 2 _
    (spaceCoordinates ∘ A.vectorPlaneRead i (G-F)) at hlocal
  have he : spaceCoordinates ∘ A.vectorPlaneRead i (G-F) =
      (spaceCoordinates ∘ A.vectorPlaneRead i G)-(spaceCoordinates ∘ A.vectorPlaneRead i F) := by
    rw [A.vectorPlaneRead_sub]
    funext y
    exact map_sub spaceCoordinates _ _
  rw [he] at hlocal
  have hsize : L*b < r := by
    have hh := (lt_div_iff₀ hLp).mp hbr
    nlinarith
  exact (hmargin (spaceCoordinates ∘ A.vectorPlaneRead i G)
    (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hG)) (L*b)
    (mul_nonneg hL hb) hsize (by simpa only [L,mul_assoc] using hlocal) x hx).2
end SmoothingAtlas
namespace MetricGoodPhaseData
theorem uniform_secondForm_C2_margin {g : SmoothMetric M} {F : M → Space}
    (data : MetricGoodPhaseData g F) (hF : ContMDiff planeModel spaceModel ∞ F) :
    ∃ ρ c : ℝ, 0 < ρ ∧ 0 < c ∧ ∀ G : M → Space,
      ContMDiff planeModel spaceModel ∞ G → ∀ b : ℝ, 0 ≤ b → b < ρ →
      data.A.WeightedBound 1 2 b (G-F) → ∀ i x,
      x ∈ (modeSupport (data.A.chartWeightCompact i) : Set SmallModes.Base) →
      c < ‖realSecondTensor (spaceCoordinates ∘ data.A.vectorPlaneRead i G) x‖ := by
  have hlocal (i : data.A.centers) := data.A.compact_read_secondForm_C2_margin hF i
    (modeSupport (data.A.chartWeightCompact i)) (data.immersion i) (fun x hx => by
      intro hz
      have hh := (data.pure_good i 0 x hx).2
      simp only [hz,secondQuadratic,Pi.zero_apply,smul_zero,add_zero,ne_eq,not_true_eq_false] at hh)
  choose ρ c hρ hc hmargin using hlocal
  obtain ⟨ρ₀,hρ₀,_,hρall⟩ := finite_positive_threshold ρ hρ
  obtain ⟨c₀,hc₀,_,hcall⟩ := finite_positive_threshold c hc
  refine ⟨ρ₀,c₀,hρ₀,hc₀,?_⟩
  intro G hG b hb hbρ hclose i x hx
  exact (hcall i).trans_lt (hmargin i G hG b hb (hbρ.trans_le (hρall i)) hclose x hx)
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes RealModes PhaseGeometry JetPolynomial JetPolynomial.Perturbation
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem primitive_atlas_normal_margin (data : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) (i : data.A.centers) {c : ℝ} (hc : 0 < c) :
    ∃ ρ c₀ : ℝ, 0 < ρ ∧ 0 < c₀ ∧
      ∀ (G V : M → Space), ContMDiff planeModel spaceModel ∞ G →
        ContMDiff planeModel spaceModel ∞ V →
      (∀ p, Function.Injective (mfderiv planeModel spaceModel V p)) →
      ∀ b : ℝ, 0 ≤ b → b < ρ → data.A.WeightedBound 1 2 b (G-F) →
      (∀ p ∈ tsupport (data.A.weight i),
        c < ‖realSecondTensor (spaceCoordinates ∘ data.A.vectorPlaneRead i V)
          (planeCoordinateIsometry (chart (i : M) p))‖) →
      (∀ p ∉ tsupport (data.A.weight i), V =ᶠ[𝓝 p] G) →
      ∀ j x, x ∈ (modeSupport (data.A.chartWeightCompact j) : Set SmallModes.Base) →
        c₀ < ‖realSecondTensor (spaceCoordinates ∘ data.A.vectorPlaneRead j V) x‖ := by
  classical
  obtain ⟨ρ,ce,hρ,hce,hextbound⟩ := data.uniform_secondForm_C2_margin hF
  let K (j : data.A.centers) := tsupport (data.A.weight j) ∩ tsupport (data.A.weight i)
  have hK (j : data.A.centers) : IsCompact (K j) :=
    ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact
  have hKs (j : data.A.centers) : K j ⊆ (coordinateChart (i : M)).source := by
    intro p hp
    simpa only [coordinateChart_source,chart_source] using data.A.weight_support i hp.2
  have hKt (j : data.A.centers) : K j ⊆ (coordinateChart (j : M)).source := by
    intro p hp
    simpa only [coordinateChart_source,chart_source] using data.A.weight_support j hp.1
  choose C hC hcompare using fun j => compact_overlap_secondTensor_bound (hK j)
    (j : M) (i : M) (hKs j) (hKt j)
  let C₀ := 1+∑ j, C j
  have hsum : 0 ≤ ∑ j, C j := Finset.sum_nonneg (fun j _ => (hC j).le)
  have hC₀ : 0 < C₀ := by
    change 0 < 1+∑ j, C j
    linarith
  have hCC (j : data.A.centers) : C j ≤ C₀ := by
    have hh := Finset.single_le_sum (fun k _ => (hC k).le) (Finset.mem_univ j)
    change C j ≤ 1+∑ j, C j
    linarith
  refine ⟨ρ,min ce (c/C₀),hρ,lt_min hce (div_pos hc hC₀),?_⟩
  intro G V hG hV hI b hb hbρ hclose hlocal hexterior j x hx
  obtain ⟨y,⟨p,hp,rfl⟩,rfl⟩ := hx
  have hpoint (k : data.A.centers) :
      coordinateChart (k : M) p = planeCoordinateIsometry (chart (k : M) p) := by
    rw [planeCoordinateIsometry_chart]
    rfl
  by_cases hpi : p ∈ tsupport (data.A.weight i)
  · have hxi : coordinateChart (j : M) p ∈ coordinateDomain (j : M) := by
      rw [← coordinateChart_target]
      exact (coordinateChart (j : M)).map_source (by
        simpa only [coordinateChart_source,chart_source] using data.A.weight_support j hp)
    have hcmp := hcompare j V hV p ⟨hp,hpi⟩
      (coordinateMap_injective_of_immersion hV hI (j : M) hxi)
    have hei := (realSecondTensor_eventuallyEq
      (data.A.vectorPlaneRead_eventually_coordinateMap V i (data.outer_locally_one i) hpi)).eq_of_nhds
    have hej := (realSecondTensor_eventuallyEq
      (data.A.vectorPlaneRead_eventually_coordinateMap V j (data.outer_locally_one j) hp)).eq_of_nhds
    rw [hpoint i,hpoint j,← hei,← hej] at hcmp
    have hnorm := (hlocal p hpi).trans_le (hcmp.trans
      (mul_le_mul_of_nonneg_right (hCC j) (norm_nonneg _)))
    exact (min_le_right _ _).trans_lt ((div_lt_iff₀ hC₀).mpr (by
      simpa only [mul_comm] using hnorm))
  · have he := data.A.planeRead_eventuallyEq_on_weight (hexterior p hpi) j hp
      (data.outer_locally_one j)
    rw [(realSecondTensor_eventuallyEq he).eq_of_nhds]
    exact (min_le_left _ _).trans_lt (hextbound G hG b hb hbρ hclose j _
      ⟨chart (j : M) p,⟨p,hp,rfl⟩,rfl⟩)
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
namespace ClosedSurfaceR4.PrimitiveRealization
lemma primitive_tail_power_bound {z b : ℝ} {N R loss : ℕ}
    (hz : 0 < z) (hz1 : z ≤ 1) (hb : 0 ≤ b) (hbl : b < 1/(1+(loss : ℝ))) :
    z^(N+R+1)/(z^b)^loss/z^R ≤ z^N := by
  have hl : 0 ≤ (loss : ℝ) := Nat.cast_nonneg _
  have hbl' : b*(1+(loss : ℝ)) < 1 := (lt_div_iff₀ (by positivity)).mp hbl
  have he : (N : ℝ) ≤ (N+R+1 : ℕ)-b*(loss : ℝ)-(R : ℝ) := by
    push_cast
    nlinarith
  have hid : z^(N+R+1)/(z^b)^loss/z^R =
      z^((N+R+1 : ℕ)-b*(loss : ℝ)-(R : ℝ)) := by
    rw [← Real.rpow_natCast z (N+R+1),← Real.rpow_mul_natCast hz.le,
      ← Real.rpow_natCast z R,← Real.rpow_sub hz,← Real.rpow_sub hz]
  rw [hid]
  simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_ge hz hz1 he
end ClosedSurfaceR4.PrimitiveRealization
end
end

section
noncomputable section
namespace ClosedSurfaceR4.PrimitiveRealization
lemma slow_power_dominates_fast {z b : ℝ} {loss : ℕ}
    (hz : 0 < z) (hz1 : z ≤ 1) (hb : 0 ≤ b) (hbl : b < 1/(1+(loss : ℝ))) :
    z ≤ (z^b)^loss := by
  have hbl' : b*(1+(loss : ℝ)) < 1 := (lt_div_iff₀ (by positivity)).mp hbl
  have hpow : b*(loss : ℝ) ≤ 1 := by nlinarith
  rw [← Real.rpow_mul_natCast hz.le]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hz hz1 hpow
lemma primitive_shifted_budget {z s P Q D : ℝ}
    (hz : 0 < z) (hz1 : z ≤ 1) (hzs : z ≤ s)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (_hD : 0 ≤ D) :
    P+(z/s)*Q+D/z^2 ≤ (P+Q+D)/z^2 := by
  have hs : 0 < s := hz.trans_le hzs
  have hratio : z/s ≤ 1 := (div_le_one hs).mpr hzs
  have hbase : P+(z/s)*Q ≤ P+Q := by
    exact add_le_add le_rfl (mul_le_of_le_one_left hQ hratio)
  have hbase0 : 0 ≤ P+(z/s)*Q := add_nonneg hP (mul_nonneg (div_nonneg hz.le hs.le) hQ)
  have hzsq : z^2 ≤ 1 := by nlinarith
  apply (le_div_iff₀ (sq_pos_of_pos hz)).mpr
  calc
    (P+(z/s)*Q+D/z^2)*z^2 = (P+(z/s)*Q)*z^2+D := by field_simp
    _ ≤ P+(z/s)*Q+D := add_le_add (mul_le_of_le_one_right hbase0 hzsq) le_rfl
    _ ≤ P+Q+D := add_le_add hbase le_rfl
lemma primitive_normal_threshold {b ε : ℝ} {loss : ℕ} (hb : 0 ≤ b)
    (hbl : b < 1/(1+(loss : ℝ))) (hε : 0 < ε) (D : ℝ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ z : ℝ, 0 < z → z < η →
      D*z/(z^b)^loss < ε := by
  have hbl' : b*(1+(loss : ℝ)) < 1 := (lt_div_iff₀ (by positivity)).mp hbl
  have he : 0 < 1-b*(loss : ℝ) := by nlinarith
  obtain ⟨η,hη,hη1,hh⟩ := ExactCorrection.positive_power_threshold D (1-b*(loss : ℝ)) ε he hε
  refine ⟨η,hη,hη1,?_⟩
  intro z hz hzη
  have hid : D*z/(z^b)^loss = D*z^(1-b*(loss : ℝ)) := by
    rw [← Real.rpow_mul_natCast hz.le,Real.rpow_sub hz,Real.rpow_one,mul_div_assoc]
  rw [hid]
  exact hh z hz hzη
end ClosedSurfaceR4.PrimitiveRealization
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial
variable {M V : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma weighted_of_shifted_two {F : M → V} {z s C : ℝ} {m : ℕ}
    (hz : 0 ≤ z) (hzs : z ≤ s) (hs1 : s ≤ 1)
    (hb : A.ShiftedBound 2 m s C F) : A.WeightedBound z m C F := by
  intro i j hj x _
  rw [iteratedFDerivWithin_univ]
  have hp : z^j ≤ s^(j-2) :=
    (pow_le_pow_left₀ hz hzs j).trans
      (pow_le_pow_of_le_one (hz.trans hzs) hs1 (Nat.sub_le j 2))
  exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans
    (hb i j (by omega) x)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation LocalPeriodicExpansion CovarianceCorrector WeightedEstimates
local instance primitiveRealizationFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance primitiveRealizationFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance primitiveRealizationDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance primitiveRealizationDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance primitiveRealizationSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance primitiveRealizationSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
open PrimitiveRealization
variable {g : SmoothMetric M} {F : M → Space}
theorem primitive_mean_realization (data : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : data.A.centers) {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    {a : JetPolynomial.Base → ℝ} (ha : ContDiff ℝ ∞ a) (hamp : l.HasSpatialAmplitude a)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (T : TopologicalSpace.Compacts JetPolynomial.Base) (hST : (S : Set JetPolynomial.Base) ⊆ T)
    (houter : (chart (i : M)) '' tsupport (data.A.outer i) ⊆ S)
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (hFQ : MapsTo (lowJet (data.A.jetChartMap i F)) S Q)
    (K : Set JetPolynomial.Base) (hK : IsClosed K) (hKS : K ⊆ S)
    (hKA : K ⊆ (data.A.chartWeightCompact i : Set JetPolynomial.Base))
    (hv : ∀ J ∈ O, lowJetPosition J ∉ K → ∀ t, l.velocity (J,t) = SurfaceVelocityFamily.normal J)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (R N : ℕ) :
    ∃ (b u η L C Cv c cB : ℝ) (P : ℕ → ℝ), 0 ≤ b ∧ b < 1/16 ∧ 0 < u ∧
      0 < η ∧ η ≤ 1 ∧ 0 ≤ L ∧ 0 ≤ C ∧ 0 ≤ Cv ∧ 0 < c ∧ 0 < cB ∧ (∀ m, 0 ≤ P m) ∧
      ∀ z : ℝ, 0 < z → z < η → ∃ G V : M → Space,
        ContMDiff planeModel spaceModel ∞ G ∧ ContMDiff planeModel spaceModel ∞ V ∧
        data.A.WeightedBound 1 3 (L*z^u) (G-F) ∧
        (∀ m, data.A.ShiftedBound 2 m (z^b) (P m) G) ∧
        data.A.WeightedBound z R Cv V ∧
        data.A.ShiftedBound 2 R z (Cv/z^2) V ∧
        data.A.TensorWeightedBound 1 R (C*z^N)
          (inducedTensor V-(g.inner+data.A.bundleRestore data.A.tensorTriv i
            (fun y => fiberFromThree ![a y^2,0,0]))) ∧
        (∀ p, Function.Injective (mfderiv planeModel spaceModel V p)) ∧
        (∀ p, ∃ v w : SmallModes.Base,
          RealModes.realSecondForm (coordinateMap V p) v w (coordinateCenter p) ≠ 0) ∧
        (∀ j x, x ∈ (modeSupport (data.A.chartWeightCompact j) : Set SmallModes.Base) →
          cB < ‖RealModes.realSecondTensor (spaceCoordinates ∘ data.A.vectorPlaneRead j V) x‖) ∧
        (∀ p ∈ S,
          let H := SurfaceVelocityFamily.Loop.primitiveNormalTriple (data.A.vectorChartRead i V) p
          NormalFrame.gramDet (H 0) (H 1) ≠ 0 ∧
            c < ‖RealModes.realNormalPart (H 0) (H 1) (H 2)‖) ∧
        ∀ p ∉ tsupport (data.A.weight i), V =ᶠ[𝓝 p] G := by
  obtain ⟨ρg,hρg,hgeometry⟩ := data.supported_primitive_geometry hF i
  obtain ⟨ρ,Q',hρ,hQ',hQ'O,hnear⟩ := data.A.lowJet_neighborhood_of_C2 i hF S.isOpen hQ O.isOpen hQO hFQ
  obtain ⟨Pol,hPol,lm,hconstruct⟩ := data.A.supported_primitive_metric i l ha hamp S houter
    hQ' hQ'O (N+(R+2)) ℓ hℓx hℓy
  obtain ⟨ln,ε,c,hε,hc,hnb⟩ := l.uniform_primitive_normal_geometry (S := S)
    hQ' hQ'O (N+(R+2)) ℓ hℓx hℓy
  obtain ⟨ρB,cB,hρB,hcB,hmargin⟩ := data.primitive_atlas_normal_margin hF i hc
  let loss := max lm ln
  have hcap : 0 < 1/(1+(loss : ℝ)) := by positivity
  obtain ⟨b,u,η,L,C,P,hb,hb16,hbl,hu,hη,hη1,hL,hC,hP,hmean⟩ :=
    data.polynomial_mean_approximation (data.A.primitiveAtlasPolynomial i Pol)
      (data.A.primitiveAtlasPolynomial_smooth i hPol) hF hmetric (R+2) (N+(R+2))
      (1/(1+(loss : ℝ))) hcap
  have hblm : b < 1/(1+(lm : ℝ)) := hbl.trans_le
    (one_div_le_one_div_of_le (by positivity)
      (by dsimp [loss]; exact_mod_cast Nat.add_le_add_left (Nat.le_max_left lm ln) 1))
  have hbln : b < 1/(1+(ln : ℝ)) := hbl.trans_le
    (one_div_le_one_div_of_le (by positivity)
      (by dsimp [loss]; exact_mod_cast Nat.add_le_add_left (Nat.le_max_right lm ln) 1))
  obtain ⟨η₀,hη₀,_,hsmall⟩ := ExactCorrection.positive_power_threshold L u ρ hu hρ
  obtain ⟨ηg,hηg,_,hgsmall⟩ := ExactCorrection.positive_power_threshold L u ρg hu hρg
  obtain ⟨ηB,hηB,_,hBsmall⟩ := ExactCorrection.positive_power_threshold L u ρB hu hρB
  obtain ⟨_,B,_,hB,hprofiles⟩ := data.A.atlas_jet_profiles
    (fun _ => (S : Set JetPolynomial.Base)) (fun _ => S.isOpen) (fun _ => T) (fun _ => hST) P hP
  obtain ⟨Dmap,D,hDmap,hD,hprimitive⟩ := hconstruct (R+2) (B i ((R+2)+(2*(N+(R+2)+1)+1))) (hB _ _)
  obtain ⟨Dn,_,hnormal⟩ := hnb (B i ((2*(N+(R+2))+2)+2)) (hB _ _)
  obtain ⟨ηn,hηn,_,hnsmall⟩ := primitive_normal_threshold hb hbln hε Dn
  refine ⟨b,u,min η (min η₀ (min ηn (min ηg ηB))),L,C+D,P 0+P R+Dmap,c,cB,P,hb,hb16,hu,
    lt_min hη (lt_min hη₀ (lt_min hηn (lt_min hηg hηB))),
    (min_le_left _ _).trans hη1,hL,add_nonneg hC hD,
    add_nonneg (add_nonneg (hP 0) (hP R)) hDmap,hc,hcB,hP,?_⟩
  intro z hz hzη
  have hzη' : z < η := hzη.trans_le (min_le_left _ _)
  have hz1 : z ≤ 1 := hzη'.le.trans hη1
  have hs : 0 < z^b := Real.rpow_pos_of_pos hz _
  have hs1 : z^b ≤ 1 := Real.rpow_le_one hz.le hz1 hb
  have hzs : z ≤ z^b := by
    have hb1 : b ≤ 1 := by linarith
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hz hz1 hb1
  obtain ⟨G,hG,hclose,hmap,hmean⟩ := hmean z hz hzη'
  have hGQ : MapsTo (lowJet (data.A.jetChartMap i G)) S Q' :=
    hnear G hG (fun j => ((hclose j).mono_order (by omega)).mono_const
      (hsmall z hz (hzη.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le)
  have hGv : ∀ p ∈ S, p ∉ K → ∀ t,
      l.velocity (lowJet (data.A.jetChartMap i G) p,t) =
        SurfaceVelocityFamily.normal (lowJet (data.A.jetChartMap i G) p) := by
    intro p hp hpK t
    exact hv _ (hQ'O (hGQ hp)) (by simpa only [lowJetPosition_lowJet] using hpK) t
  obtain ⟨U,hzero,hUs,hrep,hinit,hVs,herror⟩ := hprimitive G hG hGQ K hK hKS hKA hGv
  let V := data.A.periodicAtlasAnsatz i G U ℓ (N+(R+2)+1) z
  have hjet := (hprofiles G hG ⟨z^b,hs.le⟩ hs hs1 hmap).2 i ((R+2)+(2*(N+(R+2)+1)+1))
  have hsolved : data.A.TensorWeightedBound z (R+2) (C*z^(N+(R+2)))
      (data.A.atlasPolynomialMetric (data.A.primitiveAtlasPolynomial i Pol) z G-g.inner) :=
    fun j => (hmean j).shrink_scale hz.le hz1
  have herr := (herror (z^b) z hz hzs hs1 hjet).2 g.inner g.contMDiff (C*z^(N+(R+2))) hsolved
  have htot : 0 ≤ C*z^(N+(R+2))+D*z^(N+(R+2)+1)/(z^b)^lm := by positivity
  have hfinal := data.A.tensorWeightedBound_unscaled hz hz1 htot herr
  have hincrement := (herror (z^b) z hz hzs hs1 hjet).1
  have hsmallinc : Dmap*z/(z^b)^lm ≤ Dmap := by
    apply (div_le_iff₀ (pow_pos hs _)).mpr
    exact mul_le_mul_of_nonneg_left (slow_power_dominates_fast hz hz1 hb hblm) hDmap
  have hGweighted := data.A.weighted_of_shifted_two hz.le hzs hs1 (hmap R)
  have hincweighted : data.A.WeightedBound z R Dmap (V-G) :=
    fun j => ((hincrement j).mono_order (by omega)).mono_const hsmallinc
  have hVweighted := data.A.weightedBound_add hG ((hVs z).sub hG) hz.le hGweighted hincweighted
  have hvadd : G+(V-G) = V := by abel
  change data.A.WeightedBound z R (P R+Dmap) (G+(V-G)) at hVweighted
  rw [hvadd] at hVweighted
  have hVweighted' : data.A.WeightedBound z R (P 0+P R+Dmap) V :=
    fun j => (hVweighted j).mono_const (by linarith [hP 0])
  have hshift := data.A.weighted_to_shifted (q := 2) (m := R) hz hz1
    (show 0 ≤ Dmap*z/(z^b)^lm by positivity)
    (show data.A.WeightedBound z (2+R) (Dmap*z/(z^b)^lm) (V-G) from by
      simpa only [V,Nat.add_comm R 2] using hincrement)
  have hshift' : data.A.ShiftedBound 2 R z (Dmap/z^2) (V-G) := by
    intro j k hk x
    exact (hshift j k hk x).trans (div_le_div_of_nonneg_right hsmallinc (sq_nonneg z))
  have hvmap := data.A.shifted_map_recurrence hG ((hVs z).sub hG)
    (hmap 0) (hmap R) hshift' hs hz.le hzs (hP 0) (hP R)
  change data.A.ShiftedBound 2 R z (P 0+(z/(z^b))*P R+Dmap/z^2) (G+(V-G)) at hvmap
  rw [hvadd] at hvmap
  have hvmap' : data.A.ShiftedBound 2 R z ((P 0+P R+Dmap)/z^2) V := by
    intro j k hk x
    exact (hvmap j k hk x).trans (primitive_shifted_budget hz hz1 hzs (hP 0) (hP R) hDmap)
  have hnall : ∀ p ∈ S,
      let H := SurfaceVelocityFamily.Loop.primitiveNormalTriple (data.A.vectorChartRead i V) p
      NormalFrame.gramDet (H 0) (H 1) ≠ 0 ∧
        c < ‖RealModes.realNormalPart (H 0) (H 1) (H 2)‖ := by
    have hcoord : data.A.vectorChartRead i V =
        finiteAnsatz (fun q => JetVelocityCoordinates.toEuclidean (data.A.jetChartMap i G q))
          U ℓ (N+(R+2)+1) z := by
      rw [data.A.euclidean_jetChartMap]
      funext q
      apply spaceCoordinates.injective
      exact congrFun (data.A.periodicAtlasAnsatz_coordinate i G U hK hKA hzero ℓ
        (N+(R+2)+1) z) q
    rw [hcoord]
    exact hnormal (data.A.jetChartMap i G) (data.A.jetChartMap_smooth i hG) hGQ
      (z^b) z hz hzs hs1
      ((hprofiles G hG ⟨z^b,hs.le⟩ hs hs1 hmap).2 i ((2*(N+(R+2))+2)+2))
      (hnsmall z hz (hzη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))) U hUs hrep hinit
  have hext : ∀ p ∉ tsupport (data.A.weight i), V =ᶠ[𝓝 p] G := by
    intro p hp
    exact data.A.periodicAtlasAnsatz_eventuallyEq i G U hK hKA hzero ℓ (N+(R+2)+1) z hp
  have hglobal := hgeometry G V hG (hVs z) (L*z^u) (by positivity)
    (hgsmall z hz (hzη.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
    (fun j => (hclose j).mono_order (by omega)) (fun p hp => by
      have hpouter : p ∈ tsupport (data.A.outer i) := subset_tsupport _ (by
        change data.A.outer i p ≠ 0
        rw [data.A.outer_one i p hp]
        norm_num)
      have hh := hnall (chart (i : M) p) (houter ⟨p,hpouter,rfl⟩)
      exact ⟨hh.1,norm_pos_iff.mp (hc.trans hh.2)⟩) hext
  have hBglobal := hmargin G V hG (hVs z) hglobal.1 (L*z^u) (by positivity)
    (hBsmall z hz (hzη.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
    (fun j => (hclose j).mono_order (by omega)) (fun p hp => by
      have hpouter : p ∈ tsupport (data.A.outer i) := subset_tsupport _ (by
        change data.A.outer i p ≠ 0
        rw [data.A.outer_one i p hp]
        norm_num)
      have hh := hnall (chart (i : M) p) (houter ⟨p,hpouter,rfl⟩)
      exact data.A.secondTensor_margin_of_primitive_normal i (hVs z)
        (chart (i : M) p) hc hh.1 hh.2) hext
  refine ⟨G,V,hG,hVs z,hclose,hmap,hVweighted',hvmap',
    fun j => ((hfinal j).mono_order (by omega)).mono_const ?_,
    hglobal.1,hglobal.2,hBglobal,hnall,hext⟩
  · have hlead : C*z^(N+(R+2))/z^(R+2) = C*z^N := by
      rw [pow_add,← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero _ hz.ne')]
    rw [add_div,hlead]
    have htail := mul_le_mul_of_nonneg_left
      (primitive_tail_power_bound (N := N) (R := R+2) hz hz1 hb hblm) hD
    have heq : D*z^(N+(R+2)+1)/(z^b)^lm/z^(R+2) = D*(z^(N+(R+2)+1)/(z^b)^lm/z^(R+2)) := by ring
    rw [heq]
    calc
      C*z^N+D*(z^(N+(R+2)+1)/(z^b)^lm/z^(R+2)) ≤ C*z^N+D*z^N := add_le_add le_rfl htail
      _ = (C+D)*z^N := by ring
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open RealModes JetPolynomial JetVelocityCoordinates LocalPeriodicExpansion CovarianceCorrector
open WeightedEstimates NormalFrame
variable {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
theorem all_orders_primitive_normal_geometry {S : TopologicalSpace.Opens JetPolynomial.Base}
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hx : ℓ (coordinateVector 0) = 1) (hy : ℓ (coordinateVector 1) = 0) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ n : ℕ, ∃ loss : ℕ,
      ∀ B : ℝ, 1 ≤ B → ∃ D : ℝ, 0 ≤ D ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (hG : ContDiff ℝ ∞ G)
        (hGQ : MapsTo (lowJet G) S Q),
      ∀ (s z : ℝ), 0 < z → z ≤ s → s ≤ 1 →
      WeightedBound S s ((2*n+2)+2) B (lowJet G) → D*z/s^loss < ε →
      ∀ U : ℕ → Family S Euclidean,
        (∀ i, ContDiff ℝ ∞ (fun y : JetPolynomial.Base × ℝ => (U i).val y.1 (y.2 : Period))) →
        (∀ i, VectorExpression.Represents G (l.coefficientExpressions n i) (U i)) →
        U 0 = (l.geometry G hG (fun _ hp => hQO (hGQ hp))).initial →
      ∀ p ∈ S,
        let H := primitiveNormalTriple (finiteAnsatz (fun q => JetVelocityCoordinates.toEuclidean (G q))
          U ℓ (n+1) z) p
        gramDet (H 0) (H 1) ≠ 0 ∧ c < ‖realNormalPart (H 0) (H 1) (H 2)‖ := by
  obtain ⟨ε,c,hε,hc,hn⟩ := l.compact_normal_margin hQ hQO
  refine ⟨ε,c,hε,hc,?_⟩
  intro n
  obtain ⟨loss,hb⟩ := l.uniform_primitive_normal_triple (S := S) hQ hQO n ℓ hx hy
  refine ⟨loss,?_⟩
  intro B hB
  obtain ⟨D,hD,hd⟩ := hb B hB
  refine ⟨D,hD,?_⟩
  intro G hG hGQ s z hz hzs hs1 hbound hsmall U hU hrep hinit p hp
  exact hn _ (hGQ hp) (ℓ p/z) _
    ((hd G hG hGQ s z hz hzs hs1 hbound U hU hrep hinit p hp).trans_lt hsmall)
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation LocalPeriodicExpansion CovarianceCorrector WeightedEstimates
local instance uniformPrimitiveRealizationFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance uniformPrimitiveRealizationFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance uniformPrimitiveRealizationDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance uniformPrimitiveRealizationDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance uniformPrimitiveRealizationSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance uniformPrimitiveRealizationSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
open PrimitiveRealization
variable {g : SmoothMetric M} {F : M → Space}
theorem profiled_primitive_mean_realization (data : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : data.A.centers) {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    {a : JetPolynomial.Base → ℝ} (ha : ContDiff ℝ ∞ a) (hamp : l.HasSpatialAmplitude a)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (T : TopologicalSpace.Compacts JetPolynomial.Base) (hST : (S : Set JetPolynomial.Base) ⊆ T)
    (houter : (chart (i : M)) '' tsupport (data.A.outer i) ⊆ S)
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (hFQ : MapsTo (lowJet (data.A.jetChartMap i F)) S Q)
    (K : Set JetPolynomial.Base) (hK : IsClosed K) (hKS : K ⊆ S)
    (hKA : K ⊆ (data.A.chartWeightCompact i : Set JetPolynomial.Base))
    (hv : ∀ J ∈ O, lowJetPosition J ∉ K → ∀ t, l.velocity (J,t) = SurfaceVelocityFamily.normal J)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    :
    ∃ c cB V₀ : ℝ, 0 < c ∧ 0 < cB ∧ 0 ≤ V₀ ∧ ∀ R N : ℕ,
    ∃ lp : ℕ, ∃ (b u η L C Cv Dp : ℝ) (P : ℕ → ℝ), 0 ≤ b ∧ b < 1/16 ∧ 0 < u ∧
      0 < η ∧ η ≤ 1 ∧ 0 ≤ L ∧ 0 ≤ C ∧ 0 ≤ Cv ∧ 0 ≤ Dp ∧
      b < 1/(1+(lp : ℝ)) ∧ (∀ m, 0 ≤ P m) ∧
      ∀ z : ℝ, 0 < z → z < η → ∃ G V : M → Space,
        ContMDiff planeModel spaceModel ∞ G ∧ ContMDiff planeModel spaceModel ∞ V ∧
        data.A.WeightedBound 1 3 (L*z^u) (G-F) ∧
        (∀ m, data.A.ShiftedBound 2 m (z^b) (P m) G) ∧
        data.A.WeightedBound z R Cv V ∧
        data.A.WeightedBound 1 0 V₀ V ∧
        data.A.ShiftedBound 2 R z (Cv/z^2) V ∧
        data.A.TensorWeightedBound 1 R (C*z^N)
          (inducedTensor V-(g.inner+data.A.bundleRestore data.A.tensorTriv i
            (fun y => fiberFromThree ![a y^2,0,0]))) ∧
        (∀ p, Function.Injective (mfderiv planeModel spaceModel V p)) ∧
        (∀ p, ∃ v w : SmallModes.Base,
          RealModes.realSecondForm (coordinateMap V p) v w (coordinateCenter p) ≠ 0) ∧
        (∀ j x, x ∈ (modeSupport (data.A.chartWeightCompact j) : Set SmallModes.Base) →
          cB < ‖RealModes.realSecondTensor (spaceCoordinates ∘ data.A.vectorPlaneRead j V) x‖) ∧
        (∀ p ∈ S,
          let H := SurfaceVelocityFamily.Loop.primitiveNormalTriple (data.A.vectorChartRead i V) p
          NormalFrame.gramDet (H 0) (H 1) ≠ 0 ∧
            c < ‖RealModes.realNormalPart (H 0) (H 1) (H 2)‖) ∧
        (∀ p ∉ tsupport (data.A.weight i), V =ᶠ[𝓝 p] G) ∧
        ∃ hGs : ContMDiff planeModel spaceModel ∞ G,
        ∃ hGO : MapsTo (lowJet (data.A.jetChartMap i G)) S O,
          ∀ p ∈ S,
            let geom := l.geometry (data.A.jetChartMap i G) (data.A.jetChartMap_smooth i hGs) hGO
            let t : Period := ((ℓ p/z : ℝ) : Period)
            ‖SurfaceVelocityFamily.Loop.primitiveJetProfile (data.A.vectorChartRead i V) z p-
              ![geom.longitudinal.val p t,geom.Y p,geom.C p,
                (geom.longitudinal.slow (coordinateVector 1)).val p t,geom.V.angle.val p t]‖ ≤
              Dp*z/(z^b)^lp := by
  obtain ⟨ρg,hρg,hgeometry⟩ := data.supported_primitive_geometry hF i
  obtain ⟨ρ,Q',hρ,hQ',hQ'O,hnear⟩ := data.A.lowJet_neighborhood_of_C2 i hF S.isOpen hQ O.isOpen hQO hFQ
  obtain ⟨ε,c,hε,hc,hnallOrders⟩ := l.all_orders_primitive_normal_geometry (S := S)
    hQ' hQ'O ℓ hℓx hℓy
  obtain ⟨ρB,cB,hρB,hcB,hmargin⟩ := data.primitive_atlas_normal_margin hF i hc
  obtain ⟨V₀,hV₀,hF₀⟩ := data.A.exists_shifted_bound 2 0 hF
  refine ⟨c,cB,V₀+1,hc,hcB,by positivity,?_⟩
  intro R N
  obtain ⟨Pol,hPol,lm,hconstruct⟩ := data.A.supported_primitive_metric i l ha hamp S houter
    hQ' hQ'O (N+(R+2)) ℓ hℓx hℓy
  obtain ⟨ln,hnb⟩ := hnallOrders (N+(R+2))
  obtain ⟨lp,hpb⟩ := l.uniform_primitive_five_profiles (S := S) hQ' hQ'O
    (N+(R+2)) ℓ hℓx hℓy
  let loss := max (max lm ln) lp
  have hcap : 0 < 1/(1+(loss : ℝ)) := by positivity
  obtain ⟨b,u,η,L,C,P,hb,hb16,hbl,hu,hη,hη1,hL,hC,hP,hmean⟩ :=
    data.polynomial_mean_approximation (data.A.primitiveAtlasPolynomial i Pol)
      (data.A.primitiveAtlasPolynomial_smooth i hPol) hF hmetric (R+2) (N+(R+2))
      (1/(1+(loss : ℝ))) hcap
  have hblm : b < 1/(1+(lm : ℝ)) := hbl.trans_le
    (one_div_le_one_div_of_le (by positivity)
      (by dsimp [loss]; exact_mod_cast Nat.add_le_add_left ((Nat.le_max_left lm ln).trans (Nat.le_max_left _ _)) 1))
  have hbln : b < 1/(1+(ln : ℝ)) := hbl.trans_le
    (one_div_le_one_div_of_le (by positivity)
      (by dsimp [loss]; exact_mod_cast Nat.add_le_add_left ((Nat.le_max_right lm ln).trans (Nat.le_max_left _ _)) 1))
  have hblp : b < 1/(1+(lp : ℝ)) := hbl.trans_le
    (one_div_le_one_div_of_le (by positivity)
      (by dsimp [loss]; exact_mod_cast Nat.add_le_add_left (Nat.le_max_right (max lm ln) lp) 1))
  obtain ⟨η₀,hη₀,_,hsmall⟩ := ExactCorrection.positive_power_threshold L u ρ hu hρ
  obtain ⟨ηg,hηg,_,hgsmall⟩ := ExactCorrection.positive_power_threshold L u ρg hu hρg
  obtain ⟨ηB,hηB,_,hBsmall⟩ := ExactCorrection.positive_power_threshold L u ρB hu hρB
  obtain ⟨_,B,_,hB,hprofiles⟩ := data.A.atlas_jet_profiles
    (fun _ => (S : Set JetPolynomial.Base)) (fun _ => S.isOpen) (fun _ => T) (fun _ => hST) P hP
  obtain ⟨Dmap,D,hDmap,hD,hprimitive⟩ := hconstruct (R+2) (B i ((R+2)+(2*(N+(R+2)+1)+1))) (hB _ _)
  obtain ⟨Dn,_,hnormal⟩ := hnb (B i ((2*(N+(R+2))+2)+2)) (hB _ _)
  obtain ⟨Dp,hDp,hprofile⟩ := hpb (B i ((2*(N+(R+2))+2)+2)) (hB _ _)
  obtain ⟨ηn,hηn,_,hnsmall⟩ := primitive_normal_threshold hb hbln hε Dn
  obtain ⟨ηs,hηs,_,hslowzero⟩ := ExactCorrection.positive_power_threshold L u (1/2) hu (by norm_num)
  obtain ⟨ηv,hηv,_,hinczero⟩ := primitive_normal_threshold hb hblm (by norm_num : (0:ℝ) < 1/2) Dmap
  let ηold := min η (min η₀ (min ηn (min ηg ηB)))
  have hηold : 0 < ηold := lt_min hη (lt_min hη₀ (lt_min hηn (lt_min hηg hηB)))
  refine ⟨lp,b,u,min ηold (min ηs ηv),L,C+D,P 0+P R+Dmap,Dp,P,hb,hb16,hu,
    lt_min hηold (lt_min hηs hηv),
    (min_le_left _ _).trans ((min_le_left _ _).trans hη1),hL,add_nonneg hC hD,
    add_nonneg (add_nonneg (hP 0) (hP R)) hDmap,hDp,hblp,hP,?_⟩
  intro z hz hznew
  have hzη : z < ηold := hznew.trans_le (min_le_left _ _)
  have hzs0 : z < ηs := hznew.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hzv0 : z < ηv := hznew.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hzη' : z < η := hzη.trans_le (min_le_left _ _)
  have hz1 : z ≤ 1 := hzη'.le.trans hη1
  have hs : 0 < z^b := Real.rpow_pos_of_pos hz _
  have hs1 : z^b ≤ 1 := Real.rpow_le_one hz.le hz1 hb
  have hzs : z ≤ z^b := by
    have hb1 : b ≤ 1 := by linarith
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hz hz1 hb1
  obtain ⟨G,hG,hclose,hmap,hmean⟩ := hmean z hz hzη'
  have hGQ : MapsTo (lowJet (data.A.jetChartMap i G)) S Q' :=
    hnear G hG (fun j => ((hclose j).mono_order (by omega)).mono_const
      (hsmall z hz (hzη.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le)
  have hGv : ∀ p ∈ S, p ∉ K → ∀ t,
      l.velocity (lowJet (data.A.jetChartMap i G) p,t) =
        SurfaceVelocityFamily.normal (lowJet (data.A.jetChartMap i G) p) := by
    intro p hp hpK t
    exact hv _ (hQ'O (hGQ hp)) (by simpa only [lowJetPosition_lowJet] using hpK) t
  obtain ⟨U,hzero,hUs,hrep,hinit,hVs,herror⟩ := hprimitive G hG hGQ K hK hKS hKA hGv
  let V := data.A.periodicAtlasAnsatz i G U ℓ (N+(R+2)+1) z
  have hjet := (hprofiles G hG ⟨z^b,hs.le⟩ hs hs1 hmap).2 i ((R+2)+(2*(N+(R+2)+1)+1))
  have hsolved : data.A.TensorWeightedBound z (R+2) (C*z^(N+(R+2)))
      (data.A.atlasPolynomialMetric (data.A.primitiveAtlasPolynomial i Pol) z G-g.inner) :=
    fun j => (hmean j).shrink_scale hz.le hz1
  have herr := (herror (z^b) z hz hzs hs1 hjet).2 g.inner g.contMDiff (C*z^(N+(R+2))) hsolved
  have htot : 0 ≤ C*z^(N+(R+2))+D*z^(N+(R+2)+1)/(z^b)^lm := by positivity
  have hfinal := data.A.tensorWeightedBound_unscaled hz hz1 htot herr
  have hincrement := (herror (z^b) z hz hzs hs1 hjet).1
  have hsmallinc : Dmap*z/(z^b)^lm ≤ Dmap := by
    apply (div_le_iff₀ (pow_pos hs _)).mpr
    exact mul_le_mul_of_nonneg_left (slow_power_dominates_fast hz hz1 hb hblm) hDmap
  have hGweighted := data.A.weighted_of_shifted_two hz.le hzs hs1 (hmap R)
  have hincweighted : data.A.WeightedBound z R Dmap (V-G) :=
    fun j => ((hincrement j).mono_order (by omega)).mono_const hsmallinc
  have hVweighted := data.A.weightedBound_add hG ((hVs z).sub hG) hz.le hGweighted hincweighted
  have hvadd : G+(V-G) = V := by abel
  change data.A.WeightedBound z R (P R+Dmap) (G+(V-G)) at hVweighted
  rw [hvadd] at hVweighted
  have hVweighted' : data.A.WeightedBound z R (P 0+P R+Dmap) V :=
    fun j => (hVweighted j).mono_const (by linarith [hP 0])
  have hshift := data.A.weighted_to_shifted (q := 2) (m := R) hz hz1
    (show 0 ≤ Dmap*z/(z^b)^lm by positivity)
    (show data.A.WeightedBound z (2+R) (Dmap*z/(z^b)^lm) (V-G) from by
      simpa only [V,Nat.add_comm R 2] using hincrement)
  have hshift' : data.A.ShiftedBound 2 R z (Dmap/z^2) (V-G) := by
    intro j k hk x
    exact (hshift j k hk x).trans (div_le_div_of_nonneg_right hsmallinc (sq_nonneg z))
  have hvmap := data.A.shifted_map_recurrence hG ((hVs z).sub hG)
    (hmap 0) (hmap R) hshift' hs hz.le hzs (hP 0) (hP R)
  change data.A.ShiftedBound 2 R z (P 0+(z/(z^b))*P R+Dmap/z^2) (G+(V-G)) at hvmap
  rw [hvadd] at hvmap
  have hvmap' : data.A.ShiftedBound 2 R z ((P 0+P R+Dmap)/z^2) V := by
    intro j k hk x
    exact (hvmap j k hk x).trans (primitive_shifted_budget hz hz1 hzs (hP 0) (hP R) hDmap)
  have hcoord : data.A.vectorChartRead i V =
      finiteAnsatz (fun q => JetVelocityCoordinates.toEuclidean (data.A.jetChartMap i G q))
        U ℓ (N+(R+2)+1) z := by
    rw [data.A.euclidean_jetChartMap]
    funext q
    apply spaceCoordinates.injective
    exact congrFun (data.A.periodicAtlasAnsatz_coordinate i G U hK hKA hzero ℓ
      (N+(R+2)+1) z) q
  have hnall : ∀ p ∈ S,
      let H := SurfaceVelocityFamily.Loop.primitiveNormalTriple (data.A.vectorChartRead i V) p
      NormalFrame.gramDet (H 0) (H 1) ≠ 0 ∧
        c < ‖RealModes.realNormalPart (H 0) (H 1) (H 2)‖ := by
    rw [hcoord]
    exact hnormal (data.A.jetChartMap i G) (data.A.jetChartMap_smooth i hG) hGQ
      (z^b) z hz hzs hs1
      ((hprofiles G hG ⟨z^b,hs.le⟩ hs hs1 hmap).2 i ((2*(N+(R+2))+2)+2))
      (hnsmall z hz (hzη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))) U hUs hrep hinit
  have hext : ∀ p ∉ tsupport (data.A.weight i), V =ᶠ[𝓝 p] G := by
    intro p hp
    exact data.A.periodicAtlasAnsatz_eventuallyEq i G U hK hKA hzero ℓ (N+(R+2)+1) z hp
  have hglobal := hgeometry G V hG (hVs z) (L*z^u) (by positivity)
    (hgsmall z hz (hzη.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
    (fun j => (hclose j).mono_order (by omega)) (fun p hp => by
      have hpouter : p ∈ tsupport (data.A.outer i) := subset_tsupport _ (by
        change data.A.outer i p ≠ 0
        rw [data.A.outer_one i p hp]
        norm_num)
      have hh := hnall (chart (i : M) p) (houter ⟨p,hpouter,rfl⟩)
      exact ⟨hh.1,norm_pos_iff.mp (hc.trans hh.2)⟩) hext
  have hBglobal := hmargin G V hG (hVs z) hglobal.1 (L*z^u) (by positivity)
    (hBsmall z hz (hzη.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
    (fun j => (hclose j).mono_order (by omega)) (fun p hp => by
      have hpouter : p ∈ tsupport (data.A.outer i) := subset_tsupport _ (by
        change data.A.outer i p ≠ 0
        rw [data.A.outer_one i p hp]
        norm_num)
      have hh := hnall (chart (i : M) p) (houter ⟨p,hpouter,rfl⟩)
      exact data.A.secondTensor_margin_of_primitive_normal i (hVs z)
        (chart (i : M) p) hc hh.1 hh.2) hext
  have hFzero : data.A.WeightedBound 1 0 V₀ F := by
    intro j k hk x hx
    have hk0 : k = 0 := by omega
    subst k
    simpa only [one_pow,one_mul,iteratedFDerivWithin_univ] using hF₀ j 0 (by omega) x
  have hslow0 : data.A.WeightedBound 1 0 (1/2) (G-F) := fun j =>
    ((hclose j).mono_order (Nat.zero_le _)).mono_const (hslowzero z hz hzs0).le
  have hinc0 : data.A.WeightedBound 1 0 (1/2) (V-G) := by
    intro j k hk x hx
    have hk0 : k = 0 := by omega
    subst k
    have hh := hincrement j 0 (by omega) x hx
    simp only [pow_zero,one_mul] at hh ⊢
    exact hh.trans (hinczero z hz hzv0).le
  have hsum0 := data.A.weightedBound_add hF (hG.sub hF) zero_le_one hFzero hslow0
  have hsum1 := data.A.weightedBound_add (hF.add (hG.sub hF)) ((hVs z).sub hG)
    zero_le_one hsum0 hinc0
  have hVzero : data.A.WeightedBound 1 0 (V₀+1) V := by
    change data.A.WeightedBound 1 0 (V₀+1/2+1/2) (F+(G-F)+(V-G)) at hsum1
    have hsumid : F+(G-F)+(V-G) = V := by abel
    rw [hsumid] at hsum1
    convert hsum1 using 1; ring
  refine ⟨G,V,hG,hVs z,hclose,hmap,hVweighted',hVzero,hvmap',
    fun j => ((hfinal j).mono_order (by omega)).mono_const ?_,
    hglobal.1,hglobal.2,hBglobal,hnall,hext,?_⟩
  · have hlead : C*z^(N+(R+2))/z^(R+2) = C*z^N := by
      rw [pow_add,← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero _ hz.ne')]
    rw [add_div,hlead]
    have htail := mul_le_mul_of_nonneg_left
      (primitive_tail_power_bound (N := N) (R := R+2) hz hz1 hb hblm) hD
    have heq : D*z^(N+(R+2)+1)/(z^b)^lm/z^(R+2) = D*(z^(N+(R+2)+1)/(z^b)^lm/z^(R+2)) := by ring
    rw [heq]
    calc
      C*z^N+D*(z^(N+(R+2)+1)/(z^b)^lm/z^(R+2)) ≤ C*z^N+D*z^N := add_le_add le_rfl htail
      _ = (C+D)*z^N := by ring
  · refine ⟨hG,fun p hp => hQ'O (hGQ hp),?_⟩
    intro p hp
    rw [hcoord]
    exact hprofile (data.A.jetChartMap i G) (data.A.jetChartMap_smooth i hG) hGQ
      (z^b) z hz hzs hs1
      ((hprofiles G hG ⟨z^b,hs.le⟩ hs hs1 hmap).2 i ((2*(N+(R+2))+2)+2))
      U hUs hrep hinit p hp
theorem uniform_primitive_mean_realization (data : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : data.A.centers) {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    {a : JetPolynomial.Base → ℝ} (ha : ContDiff ℝ ∞ a) (hamp : l.HasSpatialAmplitude a)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (T : TopologicalSpace.Compacts JetPolynomial.Base) (hST : (S : Set JetPolynomial.Base) ⊆ T)
    (houter : (chart (i : M)) '' tsupport (data.A.outer i) ⊆ S)
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (hFQ : MapsTo (lowJet (data.A.jetChartMap i F)) S Q)
    (K : Set JetPolynomial.Base) (hK : IsClosed K) (hKS : K ⊆ S)
    (hKA : K ⊆ (data.A.chartWeightCompact i : Set JetPolynomial.Base))
    (hv : ∀ J ∈ O, lowJetPosition J ∉ K → ∀ t, l.velocity (J,t) = SurfaceVelocityFamily.normal J)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    :
    ∃ c cB V₀ : ℝ, 0 < c ∧ 0 < cB ∧ 0 ≤ V₀ ∧ ∀ R N : ℕ,
    ∃ (b u η L C Cv : ℝ) (P : ℕ → ℝ), 0 ≤ b ∧ b < 1/16 ∧ 0 < u ∧
      0 < η ∧ η ≤ 1 ∧ 0 ≤ L ∧ 0 ≤ C ∧ 0 ≤ Cv ∧ (∀ m, 0 ≤ P m) ∧
      ∀ z : ℝ, 0 < z → z < η → ∃ G V : M → Space,
        ContMDiff planeModel spaceModel ∞ G ∧ ContMDiff planeModel spaceModel ∞ V ∧
        data.A.WeightedBound 1 3 (L*z^u) (G-F) ∧
        (∀ m, data.A.ShiftedBound 2 m (z^b) (P m) G) ∧
        data.A.WeightedBound z R Cv V ∧
        data.A.WeightedBound 1 0 V₀ V ∧
        data.A.ShiftedBound 2 R z (Cv/z^2) V ∧
        data.A.TensorWeightedBound 1 R (C*z^N)
          (inducedTensor V-(g.inner+data.A.bundleRestore data.A.tensorTriv i
            (fun y => fiberFromThree ![a y^2,0,0]))) ∧
        (∀ p, Function.Injective (mfderiv planeModel spaceModel V p)) ∧
        (∀ p, ∃ v w : SmallModes.Base,
          RealModes.realSecondForm (coordinateMap V p) v w (coordinateCenter p) ≠ 0) ∧
        (∀ j x, x ∈ (modeSupport (data.A.chartWeightCompact j) : Set SmallModes.Base) →
          cB < ‖RealModes.realSecondTensor (spaceCoordinates ∘ data.A.vectorPlaneRead j V) x‖) ∧
        (∀ p ∈ S,
          let H := SurfaceVelocityFamily.Loop.primitiveNormalTriple (data.A.vectorChartRead i V) p
          NormalFrame.gramDet (H 0) (H 1) ≠ 0 ∧
            c < ‖RealModes.realNormalPart (H 0) (H 1) (H 2)‖) ∧
        ∀ p ∉ tsupport (data.A.weight i), V =ᶠ[𝓝 p] G := by
  obtain ⟨c,cB,V₀,hc,hcB,hV₀,hall⟩ := data.profiled_primitive_mean_realization
    hF hmetric i l ha hamp S T hST houter hQ hQO hFQ K hK hKS hKA hv ℓ hℓx hℓy
  refine ⟨c,cB,V₀,hc,hcB,hV₀,?_⟩
  intro R N
  obtain ⟨lp,b,u,η,L,C,Cv,Dp,P,hb,hb16,hu,hη,hη1,hL,hC,hCv,_,_,hP,hfamily⟩ := hall R N
  refine ⟨b,u,η,L,C,Cv,P,hb,hb16,hu,hη,hη1,hL,hC,hCv,hP,?_⟩
  intro z hz hzη
  obtain ⟨G,V,hG,hV,hclose,hmap,hvb,hv0,hshift,herr,himm,hB,hglobal,hlocal,hext,_⟩ := hfamily z hz hzη
  exact ⟨G,V,hG,hV,hclose,hmap,hvb,hv0,hshift,herr,himm,hB,hglobal,hlocal,hext⟩
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
theorem compact_composition_prefix {T : Base → Base} (hT : ContDiff ℝ ∞ T)
    {S : Set Base} (hS : IsOpen S) (hSc : IsCompact (closure S)) (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (f : Base → Space) (s C : ℝ),
      0 < s → 0 ≤ C → ContDiff ℝ ∞ f →
      (∀ j, j ≤ m+2 → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 j (C/s^(j-2)) f) →
      ∀ j, j ≤ m+2 → WeightedBound S 1 j (D*C/s^(j-2)) (f ∘ T) := by
  obtain ⟨B,hB,hTb⟩ := compact_local_weighted_bound hS isOpen_univ hSc
    subset_closure (subset_univ _) hT.contDiffOn (m+2)
  let D : ℝ := ((m+2).factorial : ℝ)*B^(m+2)
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos (m+2)) (one_le_pow₀ hB)
  refine ⟨D,hD,?_⟩
  intro f s C hs hC hf hb j hj
  have hcoord : ∀ k, 1 ≤ k → k ≤ j → ∀ x ∈ S,
      ‖iteratedFDerivWithin ℝ k T S x‖ ≤ B := by
    intro k _ hk x hx
    simpa only [one_pow,one_mul] using hTb 1 zero_le_one le_rfl k (hk.trans hj) x hx
  have hh := (hb j hj).comp_coordinates hS.uniqueDiffOn uniqueDiffOn_univ zero_lt_one le_rfl
    hB (div_nonneg hC (pow_nonneg hs.le _)) hT.contDiffOn hf.contDiffOn
    (fun _ _ => mem_univ _) hcoord
  have hc : (j.factorial : ℝ)*B^j ≤ D := mul_le_mul
    (by exact_mod_cast Nat.factorial_le hj)
    (pow_le_pow_right₀ hB hj) (by positivity) (by positivity)
  apply hh.mono_const
  calc
    (j.factorial : ℝ)*(C/s^(j-2))*B^j = ((j.factorial : ℝ)*B^j)*(C/s^(j-2)) := by ring
    _ ≤ D*(C/s^(j-2)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = D*C/s^(j-2) := by ring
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
theorem nonlinear_lowJet_neighborhood_of_C2 (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    {T : JetPolynomial.Base → JetPolynomial.Base} (hT : ContDiff ℝ ∞ T)
    {S : Set JetPolynomial.Base} (hS : IsOpen S) (hSc : IsCompact (closure S))
    {Q O : Set LowJet} (hQ : IsCompact Q) (hO : IsOpen O) (hQO : Q ⊆ O)
    (hFQ : MapsTo (lowJet (A.jetChartMap i F ∘ T)) S Q) :
    ∃ (ρ : ℝ) (Q' : Set LowJet), 0 < ρ ∧ IsCompact Q' ∧ Q' ⊆ O ∧
      ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G →
        A.WeightedBound 1 2 ρ (G-F) → MapsTo (lowJet (A.jetChartMap i G ∘ T)) S Q' := by
  obtain ⟨r,Q',hr,hQ',_,hQ'O,hnear⟩ := exists_lowJet_segment_margin hQ hO hQO
  obtain ⟨Dr,hDr,hd⟩ := A.jetPlaneRead_bound i 2
  obtain ⟨Dc,hDc,hc⟩ := compact_composition_prefix hT hS hSc 0
  let ρ := r/(1+Dc*Dr)
  have hDc0 : 0 ≤ Dc := zero_le_one.trans hDc
  have hρ : 0 < ρ := div_pos hr (by positivity)
  refine ⟨ρ,Q',hρ,hQ',hQ'O,?_⟩
  intro G hG hclose
  have hdiff := hd (G-F) (hG.sub hF) 1 ρ zero_lt_one le_rfl hρ.le hclose
  have hglobal := weightedBound_comp_isometry planeCoordinateIsometry
    ((A.jetChartMap_smooth i (hG.sub hF)).comp planeCoordinateIsometry.symm.contDiff) hdiff
  have heq : (A.jetChartMap i (G-F) ∘ planeCoordinateIsometry.symm) ∘
      planeCoordinateIsometry = A.jetChartMap i (G-F) := by funext x; simp
  change WeightedEstimates.WeightedBound univ 1 2 (Dr*ρ)
    ((A.jetChartMap i (G-F) ∘ planeCoordinateIsometry.symm) ∘ planeCoordinateIsometry) at hglobal
  rw [heq] at hglobal
  have hcomp := hc (A.jetChartMap i (G-F)) 1 (Dr*ρ) zero_lt_one (by positivity)
    (A.jetChartMap_smooth i (hG.sub hF)) (fun j hj => by
      simpa only [one_pow,div_one] using hglobal.mono_order (by omega : j ≤ 2)) 2 (by omega)
  have hsmall : Dc*(Dr*ρ)/1^2 ≤ r := by
    simp only [one_pow,div_one]
    calc
      Dc*(Dr*ρ) ≤ (1+Dc*Dr)*ρ := by nlinarith [hρ.le]
      _ = r := by dsimp [ρ]; field_simp
  have hh := hnear hS ((A.jetChartMap_smooth i hF).comp hT)
    ((A.jetChartMap_smooth i (hG.sub hF)).comp hT) hFQ zero_lt_one le_rfl
    (show 0 ≤ Dc*(Dr*ρ) by positivity) hsmall
    (by simpa only [one_pow,div_one,Pi.sub_def] using hcomp) 1 ⟨by norm_num,le_rfl⟩
  have hsum : (fun p => (A.jetChartMap i F ∘ T) p+
      (1 : ℝ) • (A.jetChartMap i (G-F) ∘ T) p) = A.jetChartMap i G ∘ T := by
    have had := A.jetChartMap_add i F (G-F)
    have hfg : F+(G-F) = G := by abel
    rw [hfg] at had
    funext p
    simpa only [one_smul,Pi.add_apply,Function.comp_apply] using congrFun had.symm (T p)
  change MapsTo (lowJet (fun p => (A.jetChartMap i F ∘ T) p+
    (1 : ℝ) • (A.jetChartMap i (G-F) ∘ T) p)) S Q' at hh
  rw [hsum] at hh
  exact hh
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
namespace FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation JetVelocityCoordinates SurfaceJetCoordinates SurfaceVelocityFamily.Loop
variable [CompactSpace M]
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem supported_patch_geometry (data : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) (i : data.A.centers) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ (G V : M → Space), ContMDiff planeModel spaceModel ∞ G →
        ContMDiff planeModel spaceModel ∞ V → ∀ b : ℝ, 0 ≤ b → b < ρ →
      data.A.WeightedBound 1 2 b (G-F) →
      (∀ p ∈ tsupport (data.A.weight i),
        Function.Injective (fderiv ℝ (spaceCoordinates ∘ data.A.vectorPlaneRead i V)
          (planeCoordinateIsometry (chart (i : M) p))) ∧
        realSecondTensor (spaceCoordinates ∘ data.A.vectorPlaneRead i V)
          (planeCoordinateIsometry (chart (i : M) p)) ≠ 0) →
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
    obtain ⟨ξ,Q,_,_,hgood,_⟩ := PhaseGeometry.positive_good_phase_data hN
      (H₀ := ![(1:ℝ),0,1]) (by simp) (by simp)
    exact ⟨i,hp,hD,ξ 0,hgood 0⟩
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
open Set Manifold
open scoped ContDiff Manifold NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem nonlinear_jet_profiles (i : A.centers) {T : JetPolynomial.Base → JetPolynomial.Base}
    (hT : ContDiff ℝ ∞ T) {S : Set JetPolynomial.Base} (hS : IsOpen S)
    (hSc : IsCompact (closure S)) (R : ℕ → ℝ) (hR : ∀ m, 0 ≤ R m) :
    ∃ (Q : Set LowJet) (B : ℕ → ℝ), IsCompact Q ∧ (∀ m, 1 ≤ B m) ∧
      ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G →
      ∀ s : ℝ≥0, 0 < (s : ℝ) → s ≤ 1 →
      (∀ m, A.ShiftedBound 2 m s (R m) G) →
      MapsTo (lowJet (A.jetChartMap i G ∘ T)) S Q ∧
      ∀ m, WeightedEstimates.WeightedBound S s m (B m) (lowJet (A.jetChartMap i G ∘ T)) := by
  choose E hE he using fun m => A.vectorPlaneRead_prefix_bounds (V := Space) i 2 m
  choose D hD hd using fun m => compact_composition_prefix hT hS hSc m
  let C := fun m => D m * (‖spaceCoordinates.toContinuousLinearMap‖ * E m * R m)
  have hC (m) : 0 ≤ C m := mul_nonneg (zero_le_one.trans (hD m))
    (mul_nonneg (mul_nonneg (norm_nonneg _) (hE m)) (hR m))
  have hpref (G : M → Space) (hG : ContMDiff planeModel spaceModel ∞ G)
      (s : ℝ≥0) (hs : 0 < (s : ℝ)) (hs1 : s ≤ 1)
      (hb : ∀ m, A.ShiftedBound 2 m s (R m) G) (m j) (hj : j ≤ m+2) :
      WeightedEstimates.WeightedBound S 1 j (C m/(s:ℝ)^(j-2)) (A.jetChartMap i G ∘ T) := by
    apply hd m (A.jetChartMap i G) s (‖spaceCoordinates.toContinuousLinearMap‖ * E m * R m)
      hs (mul_nonneg (mul_nonneg (norm_nonneg _) (hE m)) (hR m))
      (A.jetChartMap_smooth i hG) ?_ j hj
    intro k hk
    have hh := (he m G s (R m) hs hs1 (hR m) hG (hb m) k (by omega)).linear
      uniqueDiffOn_univ zero_le_one (A.vectorPlaneRead_smooth i hG).contDiffOn
      spaceCoordinates.toContinuousLinearMap
    have hc := weightedBound_comp_isometry planeCoordinateIsometry
      (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hG)) hh
    have heq : (spaceCoordinates ∘ A.vectorPlaneRead i G) ∘ planeCoordinateIsometry =
        A.jetChartMap i G := by
      funext x
      have hx := congrFun (A.jetChartMap_plane i G) (planeCoordinateIsometry x)
      simpa only [Function.comp_apply,LinearIsometryEquiv.symm_apply_apply] using hx.symm
    change WeightedEstimates.WeightedBound univ 1 k _
      ((spaceCoordinates ∘ A.vectorPlaneRead i G) ∘ planeCoordinateIsometry) at hc
    rw [heq] at hc
    simpa only [mul_div_assoc,mul_assoc] using hc
  let K : TopologicalSpace.Compacts JetPolynomial.Base := ⟨closure S,hSc⟩
  obtain ⟨Q,hQ,hmaps⟩ := bounded_lowJet_range hS K subset_closure (hC 0)
  choose J hJ hj using fun m => bounded_lowJet_prefix hS K subset_closure m
  refine ⟨Q,fun m => J m+C m,hQ,fun m => (hJ m).trans (le_add_of_nonneg_right (hC m)),?_⟩
  intro G hG s hs hs1 hb
  refine ⟨?_,fun m => hj m _ ((A.jetChartMap_smooth i hG).comp hT) s (C m) hs hs1 (hC m)
    (hpref G hG s hs hs1 hb m)⟩
  apply hmaps _ ((A.jetChartMap_smooth i hG).comp hT)
  simpa only [Nat.sub_self,pow_zero,div_one] using hpref G hG s hs hs1 hb 0 2 (by omega)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
public def cutoffTensorPolynomial {n : ℕ} (χ : Base → ℝ)
    (P : Fin 3 → Fin n → Expression) : Fin 3 → Fin n → Expression :=
  fun k r => (Expression.coeff (fun z => χ (lowPosition z.1))).mul (P k r)
lemma cutoffTensorPolynomial_smooth {n : ℕ} {χ : Base → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {P : Fin 3 → Fin n → Expression}
    (hP : ∀ k r, (P k r).SmoothCoeffs univ) (k : Fin 3) (r : Fin n) :
    (cutoffTensorPolynomial χ P k r).SmoothCoeffs univ :=
  Expression.smoothCoeffs_mul
    ((hχ.comp (lowPosition.contDiff.comp contDiff_fst)).contDiffOn) (hP k r)
lemma cutoffTensorPolynomial_eval {n : ℕ} (χ : Base → ℝ)
    (P : Fin 3 → Fin n → Expression) (G : Base → Space) (z t : ℝ) (x : Base) :
    coordinatePolynomialValue (cutoffTensorPolynomial χ P) z G t (planeCoordinateIsometry x) =
      χ x • coordinatePolynomialValue P z G t (planeCoordinateIsometry x) := by
  ext k
  simp only [coordinatePolynomialValue,cutoffTensorPolynomial,Expression.eval_mul,
    Expression.eval,lowPosition_lowJet,LinearIsometryEquiv.symm_apply_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.JetPolynomial
open RealModes
lemma coordinateMetric_eq_of_sub_notMem_tsupport {H W : Base → Space} {x : Base}
    (hx : x ∉ tsupport (W-H)) :
    realMetricTensor (W ∘ planeCoordinateIsometry.symm) (planeCoordinateIsometry x) =
      realMetricTensor (H ∘ planeCoordinateIsometry.symm) (planeCoordinateIsometry x) := by
  have he : W =ᶠ[𝓝 x] H := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    exact sub_eq_zero.mp hy
  have hh : W ∘ planeCoordinateIsometry.symm =ᶠ[𝓝 (planeCoordinateIsometry x)]
      H ∘ planeCoordinateIsometry.symm :=
    he.comp_tendsto (by simpa only [LinearIsometryEquiv.symm_apply_apply] using
      (planeCoordinateIsometry.symm.continuous.tendsto (planeCoordinateIsometry x)))
  ext k
  simp only [realMetricTensor_apply,realMetric,SmallModes.coordDeriv,hh.fderiv_eq]
namespace Perturbation
theorem localized_metric_defect {n : ℕ} (P : Fin 3 → Fin n → Expression)
    (e : OpenPartialHomeomorph Base Base) (he : ContDiff ℝ ∞ e)
    (hi : ContDiff ℝ ∞ e.symm) {χ : Base → ℝ}
    (hχ : tsupport χ ⊆ e.source)
    {G H V W : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (hV : ContDiff ℝ ∞ V)
    (hbase : ∀ x ∈ e.source, H x = G (e x))
    (hvalue : ∀ x ∈ e.source, W x = V (e x))
    (hone : ∀ x ∈ tsupport (W-H), χ x = 1)
    (B : Base → PhaseMean.Tensor) (z : ℝ) (x : Base) :
    realMetricTensor (W ∘ planeCoordinateIsometry.symm) (planeCoordinateIsometry x) -
        realMetricTensor (H ∘ planeCoordinateIsometry.symm) (planeCoordinateIsometry x) -
        coordinatePolynomialValue
          (cutoffTensorPolynomial χ (tensorPolynomialCoordinatePullback P e e.symm))
          z H 0 (planeCoordinateIsometry x) - localizedTensorPullback e χ B x =
      localizedTensorPullback e χ
        (fun y => realMetricTensor (V ∘ planeCoordinateIsometry.symm) (planeCoordinateIsometry y) -
          coordinateMetricMap P z G (planeCoordinateIsometry y) - B y) x := by
  rw [cutoffTensorPolynomial_eval]
  have hfix : χ x •
      (realMetricTensor (W ∘ planeCoordinateIsometry.symm) (planeCoordinateIsometry x) -
       realMetricTensor (H ∘ planeCoordinateIsometry.symm) (planeCoordinateIsometry x)) =
      realMetricTensor (W ∘ planeCoordinateIsometry.symm) (planeCoordinateIsometry x) -
       realMetricTensor (H ∘ planeCoordinateIsometry.symm) (planeCoordinateIsometry x) := by
    by_cases hx : x ∈ tsupport (W-H)
    · rw [hone x hx,one_smul]
    · rw [coordinateMetric_eq_of_sub_notMem_tsupport hx,sub_self,smul_zero]
  by_cases hzero : χ x = 0
  · rw [hzero,zero_smul] at hfix
    simp only [localizedTensorPullback,hzero,zero_smul,sub_zero]
    exact hfix.symm
  have hx : x ∈ e.source := hχ (subset_tsupport χ hzero)
  have hTS : ∀ y ∈ e.source, e ∘ e.symm =ᶠ[𝓝 (e y)] id := by
    intro y hy
    filter_upwards [e.open_target.mem_nhds (e.map_source hy)] with q hq
    exact e.right_inv hq
  have hr := coordinate_remainder_pullback P he hi e.open_source
    (fun _ hx => e.left_inv hx) hTS hG hH hV hbase hvalue B z hx
  have hp := congrArg (fun a : PhaseMean.Tensor => χ x • a) hr
  simp only [coordinateMetricMap,Pi.add_apply,smul_sub,smul_add] at hp
  dsimp only [localizedTensorPullback]
  rw [← hfix]
  simpa only [smul_sub,sub_add_eq_sub_sub,coordinateMetricMap,Pi.add_apply] using hp
end Perturbation
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation
theorem supported_phase_metric_defect {n : ℕ} (P : Fin 3 → Fin n → Expression)
    (e : OpenPartialHomeomorph Base Base) (he : ContDiff ℝ ∞ e)
    (hi : ContDiff ℝ ∞ e.symm) {χ : Base → ℝ}
    (hχ : tsupport χ ⊆ e.source) {K : Set Base} (hK : IsCompact K)
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    {H V : Base → JetPolynomial.Space} (hH : ContDiff ℝ ∞ H) (hV : ContDiff ℝ ∞ V)
    (hs : tsupport (V-H ∘ e.symm) ⊆ K)
    (B : Base → PhaseMean.Tensor) (z : ℝ) (x : Base) :
    let W := H + supportedChartPullback e χ (V-H ∘ e.symm)
    RealModes.realMetricTensor (W ∘ planeCoordinateIsometry.symm) (planeCoordinateIsometry x) -
        RealModes.realMetricTensor (H ∘ planeCoordinateIsometry.symm) (planeCoordinateIsometry x) -
        coordinatePolynomialValue
          (cutoffTensorPolynomial χ (tensorPolynomialCoordinatePullback P e e.symm))
          z H 0 (planeCoordinateIsometry x) - localizedTensorPullback e χ B x =
      localizedTensorPullback e χ
        (fun y => RealModes.realMetricTensor (V ∘ planeCoordinateIsometry.symm) (planeCoordinateIsometry y) -
          coordinateMetricMap P z (H ∘ e.symm) (planeCoordinateIsometry y) - B y) x := by
  let f := supportedChartPullback e χ (V-H ∘ e.symm)
  have hsf : tsupport f ⊆ e.symm '' K := supportedChartPullback_support e hi hK hχ hs
  have hsub : (H+f)-H = f := by funext y; simp
  apply localized_metric_defect P e he hi hχ (hH.comp hi) hH hV
  · intro y hy
    simp only [Function.comp_apply,e.left_inv hy]
  · intro y hy
    have hh := supportedChartPullback_eq e hs hone hy
    change H y + supportedChartPullback e χ (V-H ∘ e.symm) y = V (e y)
    rw [hh]
    simp only [Pi.sub_apply,Function.comp_apply,e.left_inv hy]
    abel
  · intro y hy
    rw [hsub] at hy
    exact hone y (hsf hy)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation LocalPeriodicExpansion CovarianceCorrector
local instance supportedLocalDefectFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance supportedLocalDefectFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance supportedLocalDefectDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance supportedLocalDefectDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance supportedLocalDefectSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance supportedLocalDefectSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma supported_local_metric_defect (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (f : JetPolynomial.Base → Space)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ (A.chartWeightCompact i : Set JetPolynomial.Base))
    {n : ℕ} (P : Fin 3 → Fin n → Expression) (z : ℝ)
    (γ : ∀ x : M, CovariantTwoTensor x) (H : SmallModes.Base → PhaseMean.Tensor) :
    inducedTensor (F + restore (i : M) (A.outer i) f) -
        (γ + A.bundleRestore A.tensorTriv i (fun y => fiberFromThree (H (planeCoordinateIsometry y)))) =
      (A.atlasPolynomialMetric (A.primitiveAtlasPolynomial i P) z F - γ) +
        A.bundleRestore A.tensorTriv i (fun y => fiberFromThree
          (RealModes.realMetricTensor
              (spaceCoordinates ∘ (A.vectorChartRead i F + f) ∘ planeCoordinateIsometry.symm)
                (planeCoordinateIsometry y) -
            coordinateMetricMap P z (A.jetChartMap i F) (planeCoordinateIsometry y) -
            H (planeCoordinateIsometry y))) := by
  have hsp : tsupport (f ∘ planeCoordinateIsometry.symm) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) := by
    intro x hx
    have hh := hs (tsupport_comp_preimage f planeCoordinateIsometry.symm
      planeCoordinateIsometry.symm.continuous hx)
    exact ⟨planeCoordinateIsometry.symm x,hh,planeCoordinateIsometry.apply_symm_apply x⟩
  have hm := A.restored_metric_increment i hF (f ∘ planeCoordinateIsometry.symm)
    (hf.comp planeCoordinateIsometry.symm.contDiff) hsp
  have he : (f ∘ planeCoordinateIsometry.symm) ∘ planeCoordinateIsometry = f := by
    funext x
    simp
  rw [he] at hm
  have hp := A.atlasPolynomialValue_primitive i P z F
  have hmetric : inducedTensor (F+restore (i : M) (A.outer i) f) = inducedTensor F +
      A.bundleRestore A.tensorTriv i (fun y => fiberFromThree
        (RealModes.realMetricTensor
            (spaceCoordinates ∘ (A.vectorChartRead i F + f) ∘ planeCoordinateIsometry.symm)
              (planeCoordinateIsometry y) -
          RealModes.realMetricTensor (spaceCoordinates ∘ A.vectorPlaneRead i F)
            (planeCoordinateIsometry y))) := by
    have heq : spaceCoordinates ∘ (A.vectorPlaneRead i F + f ∘ planeCoordinateIsometry.symm) =
        spaceCoordinates ∘ (A.vectorChartRead i F + f) ∘ planeCoordinateIsometry.symm := rfl
    rw [heq] at hm
    rw [← hm]
    abel
  rw [hmetric,atlasPolynomialMetric,hp]
  funext p
  simp only [coordinateMetricMap,Pi.add_apply,Pi.sub_apply,bundleRestore,map_sub,map_add,smul_sub,smul_add]
  have heq : A.jetChartMap i F ∘ planeCoordinateIsometry.symm =
      spaceCoordinates ∘ A.vectorPlaneRead i F := rfl
  rw [heq]
  abel
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation LocalPeriodicExpansion CovarianceCorrector
local instance nonlinearMetricFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance nonlinearMetricFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance nonlinearMetricDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance nonlinearMetricDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance nonlinearMetricSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance nonlinearMetricSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def phaseAtlasRemainder (i : A.centers) (F : M → Space)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    {O : TopologicalSpace.Opens JetPolynomial.Base} (U : ℕ → Family O Space)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ)
    {n : ℕ} (P : Fin 3 → Fin n → Expression) (B : JetPolynomial.Base → PhaseMean.Tensor) :
    JetPolynomial.Base → PhaseMean.Tensor := fun y =>
  RealModes.realMetricTensor
    (spaceCoordinates ∘ finiteAnsatz (A.vectorChartRead i F ∘ e.symm) U ℓ L z ∘ planeCoordinateIsometry.symm)
    (planeCoordinateIsometry y) -
  coordinateMetricMap P z (A.jetChartMap i F ∘ e.symm) (planeCoordinateIsometry y) - B y
lemma phaseAtlasAnsatz_defect (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ e.source)
    {O : TopologicalSpace.Opens JetPolynomial.Base} (U : ℕ → Family O Space)
    {K : Set JetPolynomial.Base} (hK : IsCompact K) (hKO : K ⊆ O)
    (hKA : e.symm '' K ⊆ (A.chartWeightCompact i : Set JetPolynomial.Base))
    (hzero : ∀ j x, x ∉ K → (U j).val x = 0)
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ)
    {n : ℕ} (P : Fin 3 → Fin n → Expression)
    (γ : ∀ x : M, CovariantTwoTensor x) (B : JetPolynomial.Base → PhaseMean.Tensor) :
    inducedTensor (A.phaseAtlasAnsatz i F e χ U ℓ L z) -
        (γ + A.bundleRestore A.tensorTriv i (fun y => fiberFromThree (localizedTensorPullback e χ B y))) =
      (A.atlasPolynomialMetric (A.primitiveAtlasPolynomial i
        (cutoffTensorPolynomial χ (tensorPolynomialCoordinatePullback P e e.symm))) z F - γ) +
      A.bundleRestore A.tensorTriv i (fun y => fiberFromThree
        (localizedTensorPullback e χ (A.phaseAtlasRemainder i F e U ℓ L z P B) y)) := by
  let f := A.phaseAtlasLocalIncrement i F e χ U ℓ L z
  have hf := A.phaseAtlasLocalIncrement_smooth i hF e he hi hχ U hK.isClosed hKO hzero ℓ L z
  have hs := (A.phaseAtlasLocalIncrement_support i F e hi hχs U hK hzero ℓ L z).trans hKA
  have hd := A.supported_local_metric_defect i hF f hf hs
    (cutoffTensorPolynomial χ (tensorPolynomialCoordinatePullback P e e.symm)) z γ
    (fun y => localizedTensorPullback e χ B (planeCoordinateIsometry.symm y))
  simp only [LinearIsometryEquiv.symm_apply_apply] at hd
  change inducedTensor (F+restore (i : M) (A.outer i) f) - _ = _
  rw [hd]
  congr 1
  congr 1
  funext y
  apply congrArg fiberFromThree
  let V := spaceCoordinates ∘ finiteAnsatz (A.vectorChartRead i F ∘ e.symm) U ℓ L z
  let H := A.jetChartMap i F
  have hH : ContDiff ℝ ∞ H := A.jetChartMap_smooth i hF
  have hV : ContDiff ℝ ∞ V := spaceCoordinates.contDiff.comp
    (finiteAnsatz_smooth_global ((A.vectorChartRead_smooth i hF).comp hi) U hK.isClosed hKO
      (fun j x _ hx => hzero j x hx) ℓ L z)
  have hsupport : tsupport (V-H ∘ e.symm) ⊆ K := by
    have hz := finiteAnsatz_tsupport_sub (A.vectorChartRead i F ∘ e.symm) U hK.isClosed hzero ℓ L z
    have hmaps : V-H ∘ e.symm = spaceCoordinates ∘
        (finiteAnsatz (A.vectorChartRead i F ∘ e.symm) U ℓ L z - A.vectorChartRead i F ∘ e.symm) := by
      funext x
      exact (map_sub spaceCoordinates _ _).symm
    rw [hmaps]
    exact (tsupport_comp_subset (map_zero spaceCoordinates) _).trans hz
  have hv := supported_phase_metric_defect P e he hi hχs hK hone hH hV hsupport B z y
  have hW : H + supportedChartPullback e χ (V-H ∘ e.symm) =
      spaceCoordinates ∘ (A.vectorChartRead i F + f) := by
    funext x
    simp only [Pi.add_apply,Pi.sub_apply,Function.comp_apply,supportedChartPullback,
      V,H,jetChartMap,f,phaseAtlasLocalIncrement,map_add,map_sub,map_smul]
  rw [hW] at hv
  dsimp only [V,H] at hv
  dsimp only [localizedTensorPullback,phaseAtlasRemainder] at hv ⊢
  simpa only [coordinateMetricMap,Pi.add_apply,sub_add_eq_sub_sub,
    Function.comp_assoc] using hv
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation LocalPeriodicExpansion CovarianceCorrector
local instance nonlinearErrorFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance nonlinearErrorFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance nonlinearErrorDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance nonlinearErrorDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance nonlinearErrorSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance nonlinearErrorSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma phaseAtlasRemainder_smooth (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (hi : ContDiff ℝ ∞ e.symm)
    {O : TopologicalSpace.Opens JetPolynomial.Base} (U : ℕ → Family O Space)
    {K : Set JetPolynomial.Base} (hK : IsClosed K) (hKO : K ⊆ O)
    (hzero : ∀ j x, x ∉ K → (U j).val x = 0)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ)
    {n : ℕ} {P : Fin 3 → Fin n → Expression} (hP : ∀ k r, (P k r).SmoothCoeffs univ)
    {B : JetPolynomial.Base → PhaseMean.Tensor} (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (A.phaseAtlasRemainder i F e U ℓ L z P B) := by
  have hbase := (A.jetChartMap_smooth i hF).comp hi
  have hV := spaceCoordinates.contDiff.comp
    (finiteAnsatz_smooth_global ((A.vectorChartRead_smooth i hF).comp hi) U hK hKO
      (fun j x _ hx => hzero j x hx) ℓ L z)
  have hm (f : JetPolynomial.Base → JetPolynomial.Space) (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (fun y => RealModes.realMetricTensor (f ∘ planeCoordinateIsometry.symm)
        (planeCoordinateIsometry y)) :=
    (contDiffOn_univ.mp (RealModes.contDiffOn_realMetricTensor isOpen_univ
      (hf.comp planeCoordinateIsometry.symm.contDiff).contDiffOn)).comp planeCoordinateIsometry.contDiff
  have hh := (((hm _ hV).sub (hm _ hbase)).sub
    ((coordinatePolynomialValue_smooth hP hbase z).comp planeCoordinateIsometry.contDiff)).sub hB
  convert hh using 1
  funext y
  simp only [phaseAtlasRemainder,coordinateMetricMap,Pi.add_apply,Function.comp_apply,Function.comp_assoc]
  rw [sub_add_eq_sub_sub]
theorem phaseAtlasAnsatz_error_bound (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    {W : Set JetPolynomial.Base} (hW : IsOpen W) (hTW : MapsTo e e.source W) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (F : M → Space), ContMDiff planeModel spaceModel ∞ F →
    ∀ (O : TopologicalSpace.Opens JetPolynomial.Base) (U : ℕ → Family O Space)
      (K : Set JetPolynomial.Base), IsCompact K → K ⊆ O →
      e.symm '' K ⊆ (A.chartWeightCompact i : Set JetPolynomial.Base) →
      (∀ j x, x ∉ K → (U j).val x = 0) →
      (∀ x ∈ e.symm '' K, χ x = 1) →
    ∀ (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ) (n : ℕ)
      (P : Fin 3 → Fin n → Expression), (∀ k r, (P k r).SmoothCoeffs univ) →
    ∀ (γ : ∀ x : M, CovariantTwoTensor x),
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (γ x)) →
    ∀ (B : JetPolynomial.Base → PhaseMean.Tensor), ContDiff ℝ ∞ B →
    ∀ (s C E : ℝ), 0 < s → s ≤ 1 → 0 ≤ E →
      A.TensorWeightedBound s m C (A.atlasPolynomialMetric (A.primitiveAtlasPolynomial i
        (cutoffTensorPolynomial χ (tensorPolynomialCoordinatePullback P e e.symm))) z F-γ) →
      WeightedEstimates.WeightedBound W s m E (A.phaseAtlasRemainder i F e U ℓ L z P B) →
      A.TensorWeightedBound s m (C+D*E)
        (inducedTensor (A.phaseAtlasAnsatz i F e χ U ℓ L z)-
          (γ+A.bundleRestore A.tensorTriv i (fun y => fiberFromThree (localizedTensorPullback e χ B y)))) := by
  obtain ⟨Dt,hDt,ht⟩ := localized_tensor_pullback_bound he hχ hχc e.open_source hW hχs hTW m
  obtain ⟨Dr,hDr,hr⟩ := A.single_tensor_restore_bound i m
  refine ⟨Dr*Dt,mul_nonneg hDr hDt,?_⟩
  intro F hF O U K hK hKO hKA hzero hone ℓ L z n P hP γ hγ B hB s C E hs hs1 hE hmean hrem
  have hR := A.phaseAtlasRemainder_smooth i hF e hi U hK.isClosed hKO hzero ℓ L z hP hB
  have hpull := localizedTensorPullback_smooth he hχ hR
  have hb := ht _ s E hs hs1 hE hR hrem
  have htensor := weightedBound_comp_isometry_on planeCoordinateIsometry.symm isOpen_univ hpull hb
  have hrb := hr (localizedTensorPullback e χ (A.phaseAtlasRemainder i F e U ℓ L z P B) ∘
      planeCoordinateIsometry.symm) s (Dt*E) hs hs1 (mul_nonneg hDt hE)
    (hpull.comp planeCoordinateIsometry.symm.contDiff) (by simpa only [preimage_univ] using htensor)
  simp only [Function.comp_apply,LinearIsometryEquiv.symm_apply_apply] at hrb
  have hRs := A.bundleRestore_smooth A.tensorTriv A.tensorTriv_domain i
    (fiberFromThree.contDiff.comp hpull)
  have hPm := cutoffTensorPolynomial_smooth hχ (tensorPolynomialCoordinatePullback_smooth hP he hi)
  have hms := (A.atlasPolynomialMetric_smooth (A.primitiveAtlasPolynomial_smooth i hPm) hF z).sub_section hγ
  have hadd := A.tensorWeightedBound_add hms hRs hs.le hmean hrb
  rw [A.phaseAtlasAnsatz_defect i hF e he hi hχ hχs U hK hKO hKA hzero hone ℓ L z P γ B]
  simpa only [Function.comp_def,LinearIsometryEquiv.symm_apply_apply,mul_assoc] using hadd
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial LocalPeriodicExpansion WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem phaseAtlasAnsatz_increment_bound (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (F : M → Space), ContMDiff planeModel spaceModel ∞ F →
    ∀ (S : TopologicalSpace.Opens JetPolynomial.Base) (U : ℕ → Family S Space)
      (K : Set JetPolynomial.Base), IsClosed K → K ⊆ S →
      (∀ j x, x ∉ K → (U j).val x = 0) →
    ∀ (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C →
      WeightedEstimates.WeightedBound S s m C
        (finiteAnsatz (A.vectorChartRead i F ∘ e.symm) U ℓ L z-A.vectorChartRead i F ∘ e.symm) →
      A.WeightedBound s m (D*C) (A.phaseAtlasAnsatz i F e χ U ℓ L z-F) := by
  obtain ⟨Dt,hDt,ht⟩ := supportedChartPullback_bound (V := Space) e he hχ hc m
  obtain ⟨Dr,hDr,hr⟩ := A.single_map_restore_bound i m
  refine ⟨Dr*Dt,mul_nonneg hDr hDt,?_⟩
  intro F hF S U K hK hKS hzero ℓ L z s C hs hs1 hC hb
  let f := finiteAnsatz (A.vectorChartRead i F ∘ e.symm) U ℓ L z-A.vectorChartRead i F ∘ e.symm
  have hbase := (A.vectorChartRead_smooth i hF).comp hi
  have hf : ContDiff ℝ ∞ f :=
    (finiteAnsatz_smooth_global hbase U hK hKS (fun j x _ hx => hzero j x hx) ℓ L z).sub hbase
  have hsp : tsupport f ⊆ S := (finiteAnsatz_tsupport_sub _ U hK hzero ℓ L z).trans hKS
  have hglobal := hb.extend_support S.isOpen hsp hC
  have hpull := ht f s C hs hs1 hC hf hglobal
  have hrest := hr (supportedChartPullback e χ f) (supportedChartPullback_smooth e he hχ hf)
    s (Dt*C) hs hs1 (mul_nonneg hDt hC) hpull
  have heq : A.phaseAtlasAnsatz i F e χ U ℓ L z-F =
      restore (i : M) (A.outer i) (supportedChartPullback e χ f) := by
    funext p
    exact add_sub_cancel_left _ _
  rw [heq]
  simpa only [mul_assoc] using hrest
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation LocalPeriodicExpansion CovarianceCorrector
local instance phaseExpansionFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance phaseExpansionFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance phaseExpansionDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance phaseExpansionDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance phaseExpansionSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance phaseExpansionSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem supported_phase_primitive_metric (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    {a : JetPolynomial.Base → ℝ} (ha : ContDiff ℝ ∞ a) (hamp : l.HasSpatialAmplitude a)
    (S : TopologicalSpace.Opens JetPolynomial.Base) (hTS : MapsTo e e.source S)
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (n : ℕ) (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0) :
    ∃ P : Fin 3 → Fin n → Expression, (∀ k r, (P k r).SmoothCoeffs univ) ∧
    ∃ loss : ℕ, ∀ (m : ℕ) (B : ℝ), 1 ≤ B → ∃ Dv D : ℝ, 0 ≤ Dv ∧ 0 ≤ D ∧
      ∀ (G : M → Space) (hG : ContMDiff planeModel spaceModel ∞ G)
        (hGQ : MapsTo (lowJet (A.jetChartMap i G ∘ e.symm)) S Q),
      ∀ K : Set JetPolynomial.Base, IsCompact K → K ⊆ S →
      e.symm '' K ⊆ (A.chartWeightCompact i : Set JetPolynomial.Base) →
      (∀ x ∈ e.symm '' K, χ x = 1) →
      (∀ p ∈ S, p ∉ K → ∀ t,
        l.velocity (lowJet (A.jetChartMap i G ∘ e.symm) p,t) =
          SurfaceVelocityFamily.normal (lowJet (A.jetChartMap i G ∘ e.symm) p)) →
      ∃ U : ℕ → Family S Space,
        (∀ j p, p ∉ K → (U j).val p = 0) ∧
        (∀ j, ContDiff ℝ ∞ (fun y : JetPolynomial.Base × ℝ => (U j).val y.1 (y.2 : Period))) ∧
        (∀ j, VectorExpression.Represents (A.jetChartMap i G ∘ e.symm) (l.coefficientExpressions n j) (U j)) ∧
        U 0 = (l.geometry (A.jetChartMap i G ∘ e.symm) ((A.jetChartMap_smooth i hG).comp hi)
          (fun _ hp => hQO (hGQ hp))).initial ∧
        (∀ z, ContMDiff planeModel spaceModel ∞ (A.phaseAtlasAnsatz i G e χ U ℓ (n+1) z)) ∧
      ∀ (s z : ℝ), 0 < z → z ≤ s → s ≤ 1 →
        WeightedEstimates.WeightedBound S s (m+(2*(n+1)+1)) B (lowJet (A.jetChartMap i G ∘ e.symm)) →
        A.WeightedBound z m (Dv*z/s^loss) (A.phaseAtlasAnsatz i G e χ U ℓ (n+1) z-G) ∧
        ∀ (γ : ∀ x : M, CovariantTwoTensor x),
          ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
            (fun x => TotalSpace.mk' TensorFiber x (γ x)) →
        ∀ C : ℝ, A.TensorWeightedBound z m C
          (A.atlasPolynomialMetric (A.primitiveAtlasPolynomial i
            (cutoffTensorPolynomial χ (tensorPolynomialCoordinatePullback P e e.symm))) z G-γ) →
        A.TensorWeightedBound z m (C+D*z^(n+1)/s^loss)
          (inducedTensor (A.phaseAtlasAnsatz i G e χ U ℓ (n+1) z)-
            (γ+A.bundleRestore A.tensorTriv i (fun y => fiberFromThree
              (localizedTensorPullback e χ (fun q => ![a q^2,0,0]) y)))) := by
  obtain ⟨P,hP,_,_,hmean⟩ := l.meanTensorPolynomial_global_extension hQ hQO n
  obtain ⟨loss,hloss⟩ := l.supported_primitive_expansion (S := S) ha hamp hQ hQO n ℓ hℓx hℓy
  refine ⟨P,hP,loss,?_⟩
  intro m B hB
  obtain ⟨C₀,D₀,hC₀,hD₀,hconstruct⟩ := hloss m B hB
  obtain ⟨Dr,hDr,hr⟩ := A.phaseAtlasAnsatz_error_bound i e he hi hχ hχc hχs S.isOpen hTS m
  obtain ⟨Dv,hDv,hvb⟩ := A.phaseAtlasAnsatz_increment_bound i e he hi hχ hχc m
  refine ⟨Dv*C₀,Dr*D₀,mul_nonneg hDv hC₀,mul_nonneg hDr hD₀,?_⟩
  intro G hG hGQ K hK hKS hKA hone hv
  have hGj := (A.jetChartMap_smooth i hG).comp hi
  obtain ⟨U,hU,hzero,hrep,hinit,hrem⟩ := hconstruct (A.jetChartMap i G ∘ e.symm) hGj hGQ
    K hK.isClosed hKS hv
  have heuc : (fun q => JetVelocityCoordinates.toEuclidean ((A.jetChartMap i G ∘ e.symm) q)) =
      A.vectorChartRead i G ∘ e.symm := by
    funext q
    exact spaceCoordinates.symm_apply_apply _
  rw [heuc] at hrem
  refine ⟨U,hzero,hU,hrep,hinit,
    fun z => A.phaseAtlasAnsatz_smooth i hG e he hi hχ U hK.isClosed hKS hzero ℓ (n+1) z,?_⟩
  intro s z hz hzs hs1 hGb
  have hs : 0 < s := hz.trans_le hzs
  have hz1 : z ≤ 1 := hzs.trans hs1
  have hlocalIncrement := (hrem s z hz hzs hs1 hGb).1
  refine ⟨?_,?_⟩
  · have hh := hvb G hG S U K hK.isClosed hKS hzero ℓ (n+1) z z (C₀*z/s^loss)
      hz hz1 (by positivity) hlocalIncrement
    simpa only [mul_div_assoc,mul_assoc] using hh
  intro γ hγ C hsolved
  let B₀ : JetPolynomial.Base → PhaseMean.Tensor := fun q => ![a q^2,0,0]
  have hB₀ : ContDiff ℝ ∞ B₀ := by
    apply contDiff_pi.mpr
    intro k
    fin_cases k
    · exact ha.pow 2
    · exact contDiff_const
    · exact contDiff_const
  have hlocal : WeightedEstimates.WeightedBound S z m (D₀*z^(n+1)/s^loss)
      (A.phaseAtlasRemainder i G e U ℓ (n+1) z P B₀) := by
    apply (hrem s z hz hzs hs1 hGb).2.congr
    intro p hp
    dsimp only [phaseAtlasRemainder,B₀]
    rw [hmean _ hGj z p (hGQ hp)]
  have hh := hr G hG S U K hK hKS hKA hzero hone ℓ (n+1) z n P hP γ hγ B₀ hB₀
    z C (D₀*z^(n+1)/s^loss) hz hz1 (by positivity) hsolved hlocal
  simpa only [B₀,mul_div_assoc,mul_assoc] using hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open JetPolynomial JetVelocityCoordinates
lemma primitiveJetProfile_germ {f g : Base → Euclidean} {p : Base}
    (h : f =ᶠ[𝓝 p] g) (z : ℝ) : primitiveJetProfile f z p = primitiveJetProfile g z p := by
  have hd (v : Base) : PeriodicExpansion.directionalMap f v =ᶠ[𝓝 p]
      PeriodicExpansion.directionalMap g v :=
    h.fderiv.mono (fun _ hh => congrArg (fun L : Base →L[ℝ] Euclidean => L v) hh)
  ext k a
  fin_cases k <;> simp only [primitiveJetProfile,
    PeriodicExpansion.directionalMap,h.fderiv_eq,(hd (coordinateVector 0)).fderiv_eq,
    (hd (coordinateVector 1)).fderiv_eq]
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial LocalPeriodicExpansion CovarianceCorrector SurfaceVelocityFamily.Loop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma phaseAtlasAnsatz_jetProfile (i : A.centers) (F : M → Space)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (hi : ContDiff ℝ ∞ e.symm) {χ : JetPolynomial.Base → ℝ} (hχ : tsupport χ ⊆ e.source)
    {O : TopologicalSpace.Opens JetPolynomial.Base} (U : ℕ → Family O Space)
    {K : Set JetPolynomial.Base} (hK : IsCompact K)
    (hKA : e.symm '' K ⊆ (A.chartWeightCompact i : Set JetPolynomial.Base))
    (hzero : ∀ j x, x ∉ K → (U j).val x = 0)
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ)
    {p : JetPolynomial.Base} (hp : p ∈ e.target) :
    primitiveJetProfile (A.vectorChartRead i (A.phaseAtlasAnsatz i F e χ U ℓ L z) ∘ e.symm) z p =
      primitiveJetProfile (finiteAnsatz (A.vectorChartRead i F ∘ e.symm) U ℓ L z) z p :=
  primitiveJetProfile_germ
    (A.phaseAtlasAnsatz_inverse_germ i F e hi hχ U hK hKA hzero hone ℓ L z hp) z
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation LocalPeriodicExpansion CovarianceCorrector WeightedEstimates
local instance profiledPhasePrimitiveRealizationFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance profiledPhasePrimitiveRealizationFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance profiledPhasePrimitiveRealizationDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance profiledPhasePrimitiveRealizationDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance profiledPhasePrimitiveRealizationSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance profiledPhasePrimitiveRealizationSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
open PrimitiveRealization
variable {g : SmoothMetric M} {F : M → Space}
theorem profiled_phase_primitive_realization (data : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : data.A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (data.A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    {a : JetPolynomial.Base → ℝ} (ha : ContDiff ℝ ∞ a) (hamp : l.HasSpatialAmplitude a)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (hFQ : MapsTo (lowJet (data.A.jetChartMap i F ∘ e.symm)) S Q)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (data.A.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (hv : ∀ J ∈ O, lowJetPosition J ∉ K → ∀ t, l.velocity (J,t) = SurfaceVelocityFamily.normal J)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    :
    ∃ c cB V₀ : ℝ, 0 < c ∧ 0 < cB ∧ 0 ≤ V₀ ∧ ∀ R N : ℕ,
    ∃ lp : ℕ, ∃ (b u η L C Cv Dp : ℝ) (P : ℕ → ℝ), 0 ≤ b ∧ b < 1/16 ∧ 0 < u ∧
      0 < η ∧ η ≤ 1 ∧ 0 ≤ L ∧ 0 ≤ C ∧ 0 ≤ Cv ∧ 0 ≤ Dp ∧
      b < 1/(1+(lp : ℝ)) ∧ (∀ m, 0 ≤ P m) ∧
      ∀ z : ℝ, 0 < z → z < η → ∃ G V : M → Space,
        ContMDiff planeModel spaceModel ∞ G ∧ ContMDiff planeModel spaceModel ∞ V ∧
        data.A.WeightedBound 1 3 (L*z^u) (G-F) ∧
        (∀ m, data.A.ShiftedBound 2 m (z^b) (P m) G) ∧
        data.A.WeightedBound z R Cv V ∧
        data.A.WeightedBound 1 0 V₀ V ∧
        data.A.ShiftedBound 2 R z (Cv/z^2) V ∧
        data.A.TensorWeightedBound 1 R (C*z^N)
          (inducedTensor V-(g.inner+data.A.bundleRestore data.A.tensorTriv i
            (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![a q^2,0,0]) y)))) ∧
        (∀ p, Function.Injective (mfderiv planeModel spaceModel V p)) ∧
        (∀ p, ∃ v w : SmallModes.Base,
          RealModes.realSecondForm (coordinateMap V p) v w (coordinateCenter p) ≠ 0) ∧
        (∀ j x, x ∈ (modeSupport (data.A.chartWeightCompact j) : Set SmallModes.Base) →
          cB < ‖RealModes.realSecondTensor (spaceCoordinates ∘ data.A.vectorPlaneRead j V) x‖) ∧
        (∀ p ∈ (S : Set JetPolynomial.Base) ∩ e.target,
          let H := SurfaceVelocityFamily.Loop.primitiveNormalTriple (data.A.vectorChartRead i V ∘ e.symm) p
          NormalFrame.gramDet (H 0) (H 1) ≠ 0 ∧
            c < ‖RealModes.realNormalPart (H 0) (H 1) (H 2)‖) ∧
        (∀ p ∉ tsupport (data.A.weight i), V =ᶠ[𝓝 p] G) ∧
        (∀ p ∉ data.A.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G) ∧
        ∃ hGs : ContMDiff planeModel spaceModel ∞ G,
        ∃ hGO : MapsTo (lowJet (data.A.jetChartMap i G ∘ e.symm)) S O,
          ∀ p ∈ (S : Set JetPolynomial.Base) ∩ e.target,
            let geom := l.geometry (data.A.jetChartMap i G ∘ e.symm)
              ((data.A.jetChartMap_smooth i hGs).comp hi) hGO
            let t : Period := ((ℓ p/z : ℝ) : Period)
            ‖SurfaceVelocityFamily.Loop.primitiveJetProfile
                (data.A.vectorChartRead i V ∘ e.symm) z p-
              ![geom.longitudinal.val p t,geom.Y p,geom.C p,
                (geom.longitudinal.slow (coordinateVector 1)).val p t,geom.V.angle.val p t]‖ ≤
              Dp*z/(z^b)^lp := by
  obtain ⟨ρ,Q',hρ,hQ',hQ'O,hnear⟩ := data.A.nonlinear_lowJet_neighborhood_of_C2 i hF hi
    S.isOpen hSc hQ O.isOpen hQO hFQ
  obtain ⟨ε,c,hε,hc,hnallOrders⟩ := l.all_orders_primitive_normal_geometry (S := S)
    hQ' hQ'O ℓ hℓx hℓy
  obtain ⟨Dt,hDt,htransport⟩ := data.A.phase_normal_margin i e he hi hcover
  have hcLocal : 0 < c/Dt := div_pos hc hDt
  obtain ⟨ρg,hρg,hgeometry⟩ := data.supported_patch_geometry hF i
  obtain ⟨ρB,cB,hρB,hcB,hmargin⟩ := data.primitive_atlas_normal_margin hF i hcLocal
  obtain ⟨V₀,hV₀,hF₀⟩ := data.A.exists_shifted_bound 2 0 hF
  refine ⟨c,cB,V₀+1,hc,hcB,by positivity,?_⟩
  intro R N
  obtain ⟨Pol,hPol,lm,hconstruct⟩ := data.A.supported_phase_primitive_metric i e he hi hχ hχc hχs
    l ha hamp S hTS hQ' hQ'O (N+(R+2)) ℓ hℓx hℓy
  obtain ⟨ln,hnb⟩ := hnallOrders (N+(R+2))
  obtain ⟨lp,hpb⟩ := l.uniform_primitive_five_profiles (S := S) hQ' hQ'O
    (N+(R+2)) ℓ hℓx hℓy
  let loss := max (max lm ln) lp
  have hcap : 0 < 1/(1+(loss : ℝ)) := by positivity
  have hPol' := cutoffTensorPolynomial_smooth hχ (tensorPolynomialCoordinatePullback_smooth hPol he hi)
  obtain ⟨b,u,η,L,C,P,hb,hb16,hbl,hu,hη,hη1,hL,hC,hP,hmean⟩ :=
    data.polynomial_mean_approximation (data.A.primitiveAtlasPolynomial i
      (cutoffTensorPolynomial χ (tensorPolynomialCoordinatePullback Pol e e.symm)))
      (data.A.primitiveAtlasPolynomial_smooth i hPol') hF hmetric (R+2) (N+(R+2))
      (1/(1+(loss : ℝ))) hcap
  have hblm : b < 1/(1+(lm : ℝ)) := hbl.trans_le
    (one_div_le_one_div_of_le (by positivity)
      (by dsimp [loss]; exact_mod_cast Nat.add_le_add_left ((Nat.le_max_left lm ln).trans (Nat.le_max_left _ _)) 1))
  have hbln : b < 1/(1+(ln : ℝ)) := hbl.trans_le
    (one_div_le_one_div_of_le (by positivity)
      (by dsimp [loss]; exact_mod_cast Nat.add_le_add_left ((Nat.le_max_right lm ln).trans (Nat.le_max_left _ _)) 1))
  have hblp : b < 1/(1+(lp : ℝ)) := hbl.trans_le
    (one_div_le_one_div_of_le (by positivity)
      (by dsimp [loss]; exact_mod_cast Nat.add_le_add_left (Nat.le_max_right (max lm ln) lp) 1))
  obtain ⟨η₀,hη₀,_,hsmall⟩ := ExactCorrection.positive_power_threshold L u ρ hu hρ
  obtain ⟨ηg,hηg,_,hgsmall⟩ := ExactCorrection.positive_power_threshold L u ρg hu hρg
  obtain ⟨ηB,hηB,_,hBsmall⟩ := ExactCorrection.positive_power_threshold L u ρB hu hρB
  obtain ⟨_,B,_,hB,hprofiles⟩ := data.A.nonlinear_jet_profiles i hi S.isOpen hSc P hP
  obtain ⟨Dmap,D,hDmap,hD,hprimitive⟩ := hconstruct (R+2) (B ((R+2)+(2*(N+(R+2)+1)+1))) (hB _)
  obtain ⟨Dn,_,hnormal⟩ := hnb (B ((2*(N+(R+2))+2)+2)) (hB _)
  obtain ⟨Dp,hDp,hprofile⟩ := hpb (B ((2*(N+(R+2))+2)+2)) (hB _)
  obtain ⟨ηn,hηn,_,hnsmall⟩ := primitive_normal_threshold hb hbln hε Dn
  obtain ⟨ηs,hηs,_,hslowzero⟩ := ExactCorrection.positive_power_threshold L u (1/2) hu (by norm_num)
  obtain ⟨ηv,hηv,_,hinczero⟩ := primitive_normal_threshold hb hblm (by norm_num : (0:ℝ) < 1/2) Dmap
  let ηold := min η (min η₀ (min ηn (min ηg ηB)))
  have hηold : 0 < ηold := lt_min hη (lt_min hη₀ (lt_min hηn (lt_min hηg hηB)))
  refine ⟨lp,b,u,min ηold (min ηs ηv),L,C+D,P 0+P R+Dmap,Dp,P,hb,hb16,hu,
    lt_min hηold (lt_min hηs hηv),
    (min_le_left _ _).trans ((min_le_left _ _).trans hη1),hL,add_nonneg hC hD,
    add_nonneg (add_nonneg (hP 0) (hP R)) hDmap,hDp,hblp,hP,?_⟩
  intro z hz hznew
  have hzη : z < ηold := hznew.trans_le (min_le_left _ _)
  have hzs0 : z < ηs := hznew.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hzv0 : z < ηv := hznew.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hzη' : z < η := hzη.trans_le (min_le_left _ _)
  have hz1 : z ≤ 1 := hzη'.le.trans hη1
  have hs : 0 < z^b := Real.rpow_pos_of_pos hz _
  have hs1 : z^b ≤ 1 := Real.rpow_le_one hz.le hz1 hb
  have hzs : z ≤ z^b := by
    have hb1 : b ≤ 1 := by linarith
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hz hz1 hb1
  obtain ⟨G,hG,hclose,hmap,hmean⟩ := hmean z hz hzη'
  have hGQ : MapsTo (lowJet (data.A.jetChartMap i G ∘ e.symm)) S Q' :=
    hnear G hG (fun j => ((hclose j).mono_order (by omega)).mono_const
      (hsmall z hz (hzη.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le)
  have hGv : ∀ p ∈ S, p ∉ K → ∀ t,
      l.velocity (lowJet (data.A.jetChartMap i G ∘ e.symm) p,t) =
        SurfaceVelocityFamily.normal (lowJet (data.A.jetChartMap i G ∘ e.symm) p) := by
    intro p hp hpK t
    exact hv _ (hQ'O (hGQ hp)) (by simpa only [lowJetPosition_lowJet] using hpK) t
  obtain ⟨U,hzero,hUs,hrep,hinit,hVs,herror⟩ := hprimitive G hG hGQ K hK hKS hKA hone hGv
  let V := data.A.phaseAtlasAnsatz i G e χ U ℓ (N+(R+2)+1) z
  have hjet := (hprofiles G hG ⟨z^b,hs.le⟩ hs hs1 hmap).2 ((R+2)+(2*(N+(R+2)+1)+1))
  have hsolved : data.A.TensorWeightedBound z (R+2) (C*z^(N+(R+2)))
      (data.A.atlasPolynomialMetric (data.A.primitiveAtlasPolynomial i
        (cutoffTensorPolynomial χ (tensorPolynomialCoordinatePullback Pol e e.symm))) z G-g.inner) :=
    fun j => (hmean j).shrink_scale hz.le hz1
  have herr := (herror (z^b) z hz hzs hs1 hjet).2 g.inner g.contMDiff (C*z^(N+(R+2))) hsolved
  have htot : 0 ≤ C*z^(N+(R+2))+D*z^(N+(R+2)+1)/(z^b)^lm := by positivity
  have hfinal := data.A.tensorWeightedBound_unscaled hz hz1 htot herr
  have hincrement := (herror (z^b) z hz hzs hs1 hjet).1
  have hsmallinc : Dmap*z/(z^b)^lm ≤ Dmap := by
    apply (div_le_iff₀ (pow_pos hs _)).mpr
    exact mul_le_mul_of_nonneg_left (slow_power_dominates_fast hz hz1 hb hblm) hDmap
  have hGweighted := data.A.weighted_of_shifted_two hz.le hzs hs1 (hmap R)
  have hincweighted : data.A.WeightedBound z R Dmap (V-G) :=
    fun j => ((hincrement j).mono_order (by omega)).mono_const hsmallinc
  have hVweighted := data.A.weightedBound_add hG ((hVs z).sub hG) hz.le hGweighted hincweighted
  have hvadd : G+(V-G) = V := by abel
  change data.A.WeightedBound z R (P R+Dmap) (G+(V-G)) at hVweighted
  rw [hvadd] at hVweighted
  have hVweighted' : data.A.WeightedBound z R (P 0+P R+Dmap) V :=
    fun j => (hVweighted j).mono_const (by linarith [hP 0])
  have hshift := data.A.weighted_to_shifted (q := 2) (m := R) hz hz1
    (show 0 ≤ Dmap*z/(z^b)^lm by positivity)
    (show data.A.WeightedBound z (2+R) (Dmap*z/(z^b)^lm) (V-G) from by
      simpa only [V,Nat.add_comm R 2] using hincrement)
  have hshift' : data.A.ShiftedBound 2 R z (Dmap/z^2) (V-G) := by
    intro j k hk x
    exact (hshift j k hk x).trans (div_le_div_of_nonneg_right hsmallinc (sq_nonneg z))
  have hvmap := data.A.shifted_map_recurrence hG ((hVs z).sub hG)
    (hmap 0) (hmap R) hshift' hs hz.le hzs (hP 0) (hP R)
  change data.A.ShiftedBound 2 R z (P 0+(z/(z^b))*P R+Dmap/z^2) (G+(V-G)) at hvmap
  rw [hvadd] at hvmap
  have hvmap' : data.A.ShiftedBound 2 R z ((P 0+P R+Dmap)/z^2) V := by
    intro j k hk x
    exact (hvmap j k hk x).trans (primitive_shifted_budget hz hz1 hzs (hP 0) (hP R) hDmap)
  have hnall : ∀ p ∈ (S : Set JetPolynomial.Base) ∩ e.target,
      let H := SurfaceVelocityFamily.Loop.primitiveNormalTriple (data.A.vectorChartRead i V ∘ e.symm) p
      NormalFrame.gramDet (H 0) (H 1) ≠ 0 ∧ c < ‖RealModes.realNormalPart (H 0) (H 1) (H 2)‖ := by
    intro p hp
    have heq := data.A.phaseAtlasAnsatz_normalTriple i G e hi hχs U hK hKA hzero hone ℓ
      (N+(R+2)+1) z hp.2
    change NormalFrame.gramDet _ _ ≠ 0 ∧ c < ‖_‖
    rw [show SurfaceVelocityFamily.Loop.primitiveNormalTriple (data.A.vectorChartRead i V ∘ e.symm) p =
      SurfaceVelocityFamily.Loop.primitiveNormalTriple
        (finiteAnsatz (data.A.vectorChartRead i G ∘ e.symm) U ℓ (N+(R+2)+1) z) p from heq]
    have hh := hnormal (data.A.jetChartMap i G ∘ e.symm) ((data.A.jetChartMap_smooth i hG).comp hi)
      hGQ (z^b) z hz hzs hs1
      ((hprofiles G hG ⟨z^b,hs.le⟩ hs hs1 hmap).2 ((2*(N+(R+2))+2)+2))
      (hnsmall z hz (hzη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      U hUs hrep hinit p hp.1
    have heuc : (fun q => JetVelocityCoordinates.toEuclidean ((data.A.jetChartMap i G ∘ e.symm) q)) =
      data.A.vectorChartRead i G ∘ e.symm := by
      funext q
      exact spaceCoordinates.symm_apply_apply _
    rw [heuc] at hh
    exact hh
  have hext : ∀ p ∉ tsupport (data.A.weight i), V =ᶠ[𝓝 p] G := by
    intro p hp
    exact data.A.phaseAtlasAnsatz_eventuallyEq i G e hi hχs U hK hKA hzero ℓ (N+(R+2)+1) z hp
  have hextK : ∀ p ∉ data.A.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G := by
    intro p hp
    exact data.A.phaseAtlasAnsatz_eventuallyEq_precise i G e hi hχs U hK hzero ℓ
      (N+(R+2)+1) z hp
  have hlocal : ∀ p ∈ tsupport (data.A.weight i),
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ data.A.vectorPlaneRead i V)
        (planeCoordinateIsometry (chart (i : M) p))) ∧
      c/Dt < ‖RealModes.realSecondTensor (spaceCoordinates ∘ data.A.vectorPlaneRead i V)
        (planeCoordinateIsometry (chart (i : M) p))‖ := by
    intro p hp
    have hx : chart (i : M) p ∈ (data.A.chartWeightCompact i : Set JetPolynomial.Base) := ⟨p,hp,rfl⟩
    exact htransport V (hVs z) _ hx c hc
      (hnall _ ⟨hTS (hcover hx),e.map_source (hcover hx)⟩)
  have hglobal := hgeometry G V hG (hVs z) (L*z^u) (by positivity)
    (hgsmall z hz (hzη.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
    (fun j => (hclose j).mono_order (by omega))
    (fun p hp => ⟨(hlocal p hp).1,norm_pos_iff.mp (hcLocal.trans (hlocal p hp).2)⟩) hext
  have hBglobal := hmargin G V hG (hVs z) hglobal.1 (L*z^u) (by positivity)
    (hBsmall z hz (hzη.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
    (fun j => (hclose j).mono_order (by omega)) (fun p hp => (hlocal p hp).2) hext
  have hFzero : data.A.WeightedBound 1 0 V₀ F := by
    intro j k hk x hx
    have hk0 : k = 0 := by omega
    subst k
    simpa only [one_pow,one_mul,iteratedFDerivWithin_univ] using hF₀ j 0 (by omega) x
  have hslow0 : data.A.WeightedBound 1 0 (1/2) (G-F) := fun j =>
    ((hclose j).mono_order (Nat.zero_le _)).mono_const (hslowzero z hz hzs0).le
  have hinc0 : data.A.WeightedBound 1 0 (1/2) (V-G) := by
    intro j k hk x hx
    have hk0 : k = 0 := by omega
    subst k
    have hh := hincrement j 0 (by omega) x hx
    simp only [pow_zero,one_mul] at hh ⊢
    exact hh.trans (hinczero z hz hzv0).le
  have hsum0 := data.A.weightedBound_add hF (hG.sub hF) zero_le_one hFzero hslow0
  have hsum1 := data.A.weightedBound_add (hF.add (hG.sub hF)) ((hVs z).sub hG)
    zero_le_one hsum0 hinc0
  have hVzero : data.A.WeightedBound 1 0 (V₀+1) V := by
    change data.A.WeightedBound 1 0 (V₀+1/2+1/2) (F+(G-F)+(V-G)) at hsum1
    have hsumid : F+(G-F)+(V-G) = V := by abel
    rw [hsumid] at hsum1
    convert hsum1 using 1; ring
  refine ⟨G,V,hG,hVs z,hclose,hmap,hVweighted',hVzero,hvmap',?_,hglobal.1,hglobal.2,hBglobal,hnall,hext,hextK,?_⟩
  · intro j
    apply ((hfinal j).mono_order (by omega)).mono_const
    have hlead : C*z^(N+(R+2))/z^(R+2) = C*z^N := by
      rw [pow_add,← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero _ hz.ne')]
    rw [add_div,hlead]
    have htail := mul_le_mul_of_nonneg_left
      (primitive_tail_power_bound (N := N) (R := R+2) hz hz1 hb hblm) hD
    have heq : D*z^(N+(R+2)+1)/(z^b)^lm/z^(R+2) = D*(z^(N+(R+2)+1)/(z^b)^lm/z^(R+2)) := by ring
    rw [heq]
    calc
      C*z^N+D*(z^(N+(R+2)+1)/(z^b)^lm/z^(R+2)) ≤ C*z^N+D*z^N := add_le_add le_rfl htail
      _ = (C+D)*z^N := by ring
  · refine ⟨hG,fun p hp => hQ'O (hGQ hp),?_⟩
    intro p hp
    change ‖SurfaceVelocityFamily.Loop.primitiveJetProfile
      (data.A.vectorChartRead i V ∘ e.symm) z p - _‖ ≤ _
    rw [show SurfaceVelocityFamily.Loop.primitiveJetProfile
        (data.A.vectorChartRead i V ∘ e.symm) z p =
        SurfaceVelocityFamily.Loop.primitiveJetProfile
          (finiteAnsatz (data.A.vectorChartRead i G ∘ e.symm) U ℓ (N+(R+2)+1) z) z p from
      data.A.phaseAtlasAnsatz_jetProfile i G e hi hχs U hK hKA hzero hone ℓ
        (N+(R+2)+1) z hp.2]
    have hh := hprofile (data.A.jetChartMap i G ∘ e.symm)
      ((data.A.jetChartMap_smooth i hG).comp hi) hGQ (z^b) z hz hzs hs1
      ((hprofiles G hG ⟨z^b,hs.le⟩ hs hs1 hmap).2 ((2*(N+(R+2))+2)+2))
      U hUs hrep hinit p hp.1
    have heuc : (fun q => JetVelocityCoordinates.toEuclidean ((data.A.jetChartMap i G ∘ e.symm) q)) =
        data.A.vectorChartRead i G ∘ e.symm := by
      funext q
      exact spaceCoordinates.symm_apply_apply _
    rw [heuc] at hh
    exact hh
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes PrimitiveRealization CovarianceCorrector
local instance profiledPhasePrimitiveFamilyFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance profiledPhasePrimitiveFamilyFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance profiledPhasePrimitiveFamilyDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance profiledPhasePrimitiveFamilyDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance profiledPhasePrimitiveFamilySectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance profiledPhasePrimitiveFamilySectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
public def PhasePrimitiveProfileNear (A : SmoothingAtlas M) (F : M → Space) (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (hi : ContDiff ℝ ∞ e.symm)
    {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    (S : TopologicalSpace.Opens JetPolynomial.Base) (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (K : Set JetPolynomial.Base) (ε z : ℝ) (V : M → Space) : Prop :=
  ∃ G : M → Space, ∃ hG : ContMDiff planeModel spaceModel ∞ G,
    ∃ hGO : MapsTo (lowJet (A.jetChartMap i G ∘ e.symm)) S O,
    A.WeightedBound 1 3 ε (G-F) ∧
    (∀ p ∈ (S : Set JetPolynomial.Base) ∩ e.target,
      let geom := l.geometry (A.jetChartMap i G ∘ e.symm) ((A.jetChartMap_smooth i hG).comp hi) hGO
      let t : Period := ((ℓ p/z : ℝ) : Period)
      ‖SurfaceVelocityFamily.Loop.primitiveJetProfile (A.vectorChartRead i V ∘ e.symm) z p-
        ![geom.longitudinal.val p t,geom.Y p,geom.C p,
          (geom.longitudinal.slow (coordinateVector 1)).val p t,geom.V.angle.val p t]‖ ≤ ε) ∧
    (∀ p ∉ tsupport (A.weight i), V =ᶠ[𝓝 p] G) ∧
    ∀ p ∉ A.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G
end SmoothingAtlas
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem profiled_phase_primitive_fast_family (data : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : data.A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (data.A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    {a : JetPolynomial.Base → ℝ} (ha : ContDiff ℝ ∞ a) (hamp : l.HasSpatialAmplitude a)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (hFQ : MapsTo (lowJet (data.A.jetChartMap i F ∘ e.symm)) S Q)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (data.A.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (hv : ∀ J ∈ O, lowJetPosition J ∉ K → ∀ t, l.velocity (J,t) = SurfaceVelocityFamily.normal J)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + data.A.bundleRestore data.A.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![a q^2,0,0]) y))) :
    ∃ V₀ R₁ c₁ c₂ : ℝ, 0 ≤ V₀ ∧ 0 < R₁ ∧ 0 < c₁ ∧ 0 < c₂ ∧ ∀ ε : ℝ, 0 < ε →
      data.A.GeometricFastFamilyWithProperty h R₁ c₁ c₂ V₀
        (data.A.PhasePrimitiveProfileNear F i e hi l S ℓ K ε) := by
  obtain ⟨ρ,R₁,c₁,hρ,hR₁,hc₁,hjet⟩ := data.A.metric_firstJet_margin h
  obtain ⟨c,c₂,V₀,hc,hc₂,hV₀,hfamilies⟩ := data.profiled_phase_primitive_realization
    hF hmetric i e he hi hχ hχc hχs hcover l ha hamp S hSc hTS
    hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy
  refine ⟨V₀,R₁,c₁,c₂,hV₀,hR₁,hc₁,hc₂,?_⟩
  intro ε hε N
  obtain ⟨lp,b,u,η,L,C,Cv,Dp,P,hb,_,hu,hη,hη1,hL,hC,hCv,_,hblp,hP,hfamily⟩ :=
    hfamilies 442 (N+1)
  obtain ⟨η₀,hη₀,_,hsmall⟩ := ExactCorrection.positive_power_threshold C (N+1) ρ
    (by positivity) hρ
  obtain ⟨ηs,hηs,_,hslow⟩ := ExactCorrection.positive_power_threshold L u ε hu hε
  obtain ⟨ηp,hηp,_,hprofile⟩ := primitive_normal_threshold hb hblp hε Dp
  refine ⟨min η (min η₀ (min ηs ηp)),C,Cv,
    lt_min hη (lt_min hη₀ (lt_min hηs hηp)),hC,hCv,?_⟩
  intro z hz hzη
  have hzbase := hzη.trans_le (min_le_left _ _)
  have hzother := hzη.trans_le (min_le_right _ _)
  have hzmetric := hzother.trans_le (min_le_left _ _)
  have hzprofiles := hzother.trans_le (min_le_right _ _)
  have hzslow := hzprofiles.trans_le (min_le_left _ _)
  have hzprofile := hzprofiles.trans_le (min_le_right _ _)
  obtain ⟨G,V,hG,hV,hclose,hmap,hweighted,hzeroV,hshift,herror,hI,hB,hBmargin,hN,hext,hextK,hGs,hGO,hprof⟩ :=
    hfamily z hz hzbase
  have herr : data.A.TensorWeightedBound 1 440 (C*z^(N+1)) (inducedTensor V-h.inner) := by
    rw [htarget]
    exact fun j => (herror j).mono_order (by omega)
  have hexp : (N : ℝ)+1 = ((N+1 : ℕ) : ℝ) := by norm_num
  have hjet' := hjet V hV (C*z^(N+1)) (by positivity)
    (by simpa only [hexp,Real.rpow_natCast] using hsmall z hz hzmetric)
    (fun j => (herr j).mono_order (by omega))
  refine ⟨V,hV,?_,hzeroV,hweighted,(fun j k hk x => hshift j k (by omega) x),herr,?_⟩
  · refine ⟨G,hGs,hGO,?_,?_,hext,hextK⟩
    · exact fun j => (hclose j).mono_const (hslow z hz hzslow).le
    · intro p hp
      exact (hprof p hp).trans (hprofile z hz hzprofile).le
  · intro j x hx
    exact ⟨(hjet' j x hx).1,(hjet' j x hx).2,(hBmargin j x hx).le⟩
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes
local instance exactProfiledPhasePrimitiveFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance exactProfiledPhasePrimitiveFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance exactProfiledPhasePrimitiveDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance exactProfiledPhasePrimitiveDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance exactProfiledPhasePrimitiveSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance exactProfiledPhasePrimitiveSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem exact_profiled_phase_primitive_metric [T2Space M] (data : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : data.A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (data.A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    {a : JetPolynomial.Base → ℝ} (ha : ContDiff ℝ ∞ a) (hamp : l.HasSpatialAmplitude a)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (hFQ : MapsTo (lowJet (data.A.jetChartMap i F ∘ e.symm)) S Q)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (data.A.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (hv : ∀ J ∈ O, lowJetPosition J ∉ K → ∀ t, l.velocity (J,t) = SurfaceVelocityFamily.normal J)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + data.A.bundleRestore data.A.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![a q^2,0,0]) y))) :
    ∀ ε : ℝ, 0 < ε → ∀ ζ : ℝ, 0 < ζ →
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ V G : M → Space,
      ContMDiff planeModel spaceModel ∞ V ∧
      data.A.PhasePrimitiveProfileNear F i e hi l S ℓ K ε z V ∧
      IsSmoothIsometricImmersion M h G ∧ Nonempty (MetricGoodPhaseData h G) ∧
      data.A.WeightedBound 1 2 (z^8) (G-V) := by
  obtain ⟨V₀,R,c,b,hV₀,hR,hc,hb,hfamily⟩ := data.profiled_phase_primitive_fast_family
    hF hmetric i e he hi hχ hχc hχs hcover l ha hamp S hSc hTS
    hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy h htarget
  intro ε hε ζ hζ
  exact data.A.exact_geometric_metric_with_property h data.outer_locally_one R c b V₀ hc hb hV₀
    (data.A.PhasePrimitiveProfileNear F i e hi l S ℓ K ε) (hfamily ε hε) ζ hζ
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes CovarianceCorrector
local instance actualPhasePrimitiveProfilesFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance actualPhasePrimitiveProfilesFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance actualPhasePrimitiveProfilesDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance actualPhasePrimitiveProfilesDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance actualPhasePrimitiveProfilesSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance actualPhasePrimitiveProfilesSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem exact_phase_primitive_five_profiles [T2Space M] (data : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : data.A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (data.A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    {a : JetPolynomial.Base → ℝ} (ha : ContDiff ℝ ∞ a) (hamp : l.HasSpatialAmplitude a)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (hFQ : MapsTo (lowJet (data.A.jetChartMap i F ∘ e.symm)) S Q)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (data.A.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (hv : ∀ J ∈ O, lowJetPosition J ∉ K → ∀ t, l.velocity (J,t) = SurfaceVelocityFamily.normal J)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + data.A.bundleRestore data.A.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![a q^2,0,0]) y))) :
    ∀ ε : ℝ, 0 < ε → ∀ ζ : ℝ, 0 < ζ →
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ W : M → Space,
      IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      ∃ G : M → Space, ∃ hG : ContMDiff planeModel spaceModel ∞ G,
      ∃ hGO : MapsTo (lowJet (data.A.jetChartMap i G ∘ e.symm)) S O,
      data.A.WeightedBound 1 3 ε (G-F) ∧
      (∀ p ∈ (S : Set JetPolynomial.Base) ∩ e.target,
        let geom := l.geometry (data.A.jetChartMap i G ∘ e.symm) ((data.A.jetChartMap_smooth i hG).comp hi) hGO
        let t : Period := ((ℓ p/z : ℝ) : Period)
        ‖SurfaceVelocityFamily.Loop.primitiveJetProfile (data.A.vectorChartRead i W ∘ e.symm) z p-
          ![geom.longitudinal.val p t,geom.Y p,geom.C p,
            (geom.longitudinal.slow (coordinateVector 1)).val p t,geom.V.angle.val p t]‖ ≤ ε) ∧
      ∃ V : M → Space, ContMDiff planeModel spaceModel ∞ V ∧
        data.A.WeightedBound 1 2 (z^8) (W-V) ∧
        (∀ p ∉ tsupport (data.A.weight i), V =ᶠ[𝓝 p] G) ∧
        ∀ p ∉ data.A.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G := by
  have hall := data.exact_profiled_phase_primitive_metric hF hmetric i e he hi hχ hχc hχs hcover
    l ha hamp S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy h htarget
  obtain ⟨D,hD,hprofile⟩ := data.A.phase_profile_correction_bound i hi S.isOpen hSc
  intro ε hε ζ hζ
  obtain ⟨η,hη,_,hsmall⟩ := ExactCorrection.positive_power_threshold D 8 (ε/2)
    (by norm_num) (half_pos hε)
  obtain ⟨z,hz,hzcap,hz1,V,W,hV,hnear,hW,hgeometry,hclose⟩ :=
    hall (ε/2) (half_pos hε) (min η ζ) (lt_min hη hζ)
  obtain ⟨G,hG,hGO,hslow,hprof,hext,hextK⟩ := hnear
  have hzη := hzcap.trans_le (min_le_left _ _)
  have hzζ := hzcap.trans_le (min_le_right _ _)
  have herror : D*z^8 < ε/2 := by
    simpa only [Real.rpow_ofNat] using hsmall z hz hzη
  have hcorrection := hprofile V W hV hW.1 (z^8) z (pow_nonneg hz.le _) hz.le hz1 hclose
  refine ⟨z,hz,hzζ,hz1,W,hW,hgeometry,G,hG,hGO,?_,?_,V,hV,hclose,hext,hextK⟩
  · exact fun j => (hslow j).mono_const (by linarith)
  · intro p hp
    dsimp only
    have htriangle := dist_triangle
      (SurfaceVelocityFamily.Loop.primitiveJetProfile (data.A.vectorChartRead i W ∘ e.symm) z p)
      (SurfaceVelocityFamily.Loop.primitiveJetProfile (data.A.vectorChartRead i V ∘ e.symm) z p)
      (![((l.geometry (data.A.jetChartMap i G ∘ e.symm) ((data.A.jetChartMap_smooth i hG).comp hi) hGO).longitudinal.val p
          ((ℓ p/z : ℝ) : Period)),
        (l.geometry (data.A.jetChartMap i G ∘ e.symm) ((data.A.jetChartMap_smooth i hG).comp hi) hGO).Y p,
        (l.geometry (data.A.jetChartMap i G ∘ e.symm) ((data.A.jetChartMap_smooth i hG).comp hi) hGO).C p,
        ((l.geometry (data.A.jetChartMap i G ∘ e.symm) ((data.A.jetChartMap_smooth i hG).comp hi) hGO).longitudinal.slow
          (coordinateVector 1)).val p ((ℓ p/z : ℝ) : Period),
        (l.geometry (data.A.jetChartMap i G ∘ e.symm) ((data.A.jetChartMap_smooth i hG).comp hi) hGO).V.angle.val p
          ((ℓ p/z : ℝ) : Period)])
    simp only [dist_eq_norm] at htriangle
    exact htriangle.trans ((add_le_add (hcorrection p hp.1) (hprof p hp)).trans (by linarith))
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes CovarianceCorrector
local instance exactPhaseOriginalProfilesFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance exactPhaseOriginalProfilesFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance exactPhaseOriginalProfilesDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance exactPhaseOriginalProfilesDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance exactPhaseOriginalProfilesSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance exactPhaseOriginalProfilesSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem exact_phase_primitive_original_profiles [T2Space M] (data : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : data.A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (data.A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    {a : JetPolynomial.Base → ℝ} (ha : ContDiff ℝ ∞ a) (hamp : l.HasSpatialAmplitude a)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (hFQ : MapsTo (lowJet (data.A.jetChartMap i F ∘ e.symm)) S Q)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (data.A.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (hv : ∀ J ∈ O, lowJetPosition J ∉ K → ∀ t, l.velocity (J,t) = SurfaceVelocityFamily.normal J)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + data.A.bundleRestore data.A.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![a q^2,0,0]) y)))
    {C : Set JetPolynomial.Base} (hC : IsCompact C)
    (hCS : C ⊆ (S : Set JetPolynomial.Base) ∩ e.target) :
    ∀ ε : ℝ, 0 < ε → ∀ ζ : ℝ, 0 < ζ →
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ W : M → Space,
      IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      (∀ p ∈ C,
        ‖SurfaceVelocityFamily.Loop.primitiveJetProfile (data.A.vectorChartRead i W ∘ e.symm) z p-
          l.geometricLeadingProfile (data.A.jetChartMap i F ∘ e.symm) ((data.A.jetChartMap_smooth i hF).comp hi)
            (fun _ hp => hQO (hFQ hp)) p ((ℓ p/z : ℝ) : Period)‖ < ε) ∧
      ∃ G : M → Space, ∃ _hG : ContMDiff planeModel spaceModel ∞ G,
        data.A.WeightedBound 1 3 ε (G-F) ∧
        ∃ V : M → Space, ContMDiff planeModel spaceModel ∞ V ∧
          data.A.WeightedBound 1 2 (z^8) (W-V) ∧
          (∀ p ∉ tsupport (data.A.weight i), V =ᶠ[𝓝 p] G) ∧
        ∀ p ∉ data.A.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G := by
  have hall := data.exact_phase_primitive_five_profiles hF hmetric i e he hi hχ hχc hχs hcover
    l ha hamp S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy h htarget
  intro ε hε ζ hζ
  obtain ⟨ρ,hρ,hstable⟩ := data.A.phase_geometricLeadingProfile_stability i hF hi l hSc
    (fun _ hp => hQO (hFQ hp)) hC (fun _ hp => (hCS hp).1) (ε/2) (half_pos hε)
  obtain ⟨z,hz,hzζ,hz1,W,hW,hgeometry,G,hG,hGO,hslow,hprofile,V,hV,hcorrection,hexterior⟩ :=
    hall (min (ε/2) ρ) (lt_min (half_pos hε) hρ) ζ hζ
  have hslowρ : data.A.WeightedBound 1 3 ρ (G-F) :=
    fun j => (hslow j).mono_const (min_le_right _ _)
  refine ⟨z,hz,hzζ,hz1,W,hW,hgeometry,?_,G,hG,?_,V,hV,hcorrection,hexterior⟩
  · intro p hp
    have hfirst :
        ‖SurfaceVelocityFamily.Loop.primitiveJetProfile (data.A.vectorChartRead i W ∘ e.symm) z p-
          l.geometricLeadingProfile (data.A.jetChartMap i G ∘ e.symm) ((data.A.jetChartMap_smooth i hG).comp hi)
            hGO p ((ℓ p/z : ℝ) : Period)‖ ≤ ε/2 :=
      (hprofile p (hCS hp)).trans (min_le_left _ _)
    have hsecond := hstable G hG hGO hslowρ p hp ((ℓ p/z : ℝ) : Period)
    have htriangle := dist_triangle
      (SurfaceVelocityFamily.Loop.primitiveJetProfile (data.A.vectorChartRead i W ∘ e.symm) z p)
      (l.geometricLeadingProfile (data.A.jetChartMap i G ∘ e.symm) ((data.A.jetChartMap_smooth i hG).comp hi)
        hGO p ((ℓ p/z : ℝ) : Period))
      (l.geometricLeadingProfile (data.A.jetChartMap i F ∘ e.symm) ((data.A.jetChartMap_smooth i hF).comp hi)
        (fun _ hp => hQO (hFQ hp)) p ((ℓ p/z : ℝ) : Period))
    simp only [dist_eq_norm] at htriangle
    linarith
  · exact fun j => (hslow j).mono_const ((min_le_left _ _).trans (by linarith))
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes CovarianceCorrector GeometryPreservation
local instance exactPhaseBoundaryProfilesFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance exactPhaseBoundaryProfilesFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance exactPhaseBoundaryProfilesDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance exactPhaseBoundaryProfilesDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance exactPhaseBoundaryProfilesSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance exactPhaseBoundaryProfilesSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem exact_phase_primitive_boundary_profiles [T2Space M] (data : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : data.A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (data.A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    {a : JetPolynomial.Base → ℝ} (ha : ContDiff ℝ ∞ a) (hamp : l.HasSpatialAmplitude a)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (hFQ : MapsTo (lowJet (data.A.jetChartMap i F ∘ e.symm)) S Q)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (data.A.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (hv : ∀ J ∈ O, lowJetPosition J ∉ K → ∀ t, l.velocity (J,t) = SurfaceVelocityFamily.normal J)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + data.A.bundleRestore data.A.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![a q^2,0,0]) y)))
    {C : Set JetPolynomial.Base} (hC : IsCompact C)
    (hCS : C ⊆ (S : Set JetPolynomial.Base) ∩ e.target) :
    ∀ ε : ℝ, 0 < ε → ∀ ζ : ℝ, 0 < ζ →
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ W : M → Space,
      IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      (∀ p ∈ C,
        ‖realBoundaryProfile (data.A.phaseRealChartMap i e.symm W) z (SurfaceJetCoordinates.baseEquiv p)-
          boundaryProfileMap (l.geometricLeadingProfile (data.A.jetChartMap i F ∘ e.symm)
            ((data.A.jetChartMap_smooth i hF).comp hi)
            (fun _ hp => hQO (hFQ hp)) p ((ℓ p/z : ℝ) : Period))‖ < ε) ∧
      ∃ G : M → Space, ∃ _hG : ContMDiff planeModel spaceModel ∞ G,
        data.A.WeightedBound 1 3 ε (G-F) ∧
        ∃ V : M → Space, ContMDiff planeModel spaceModel ∞ V ∧
          data.A.WeightedBound 1 2 (z^8) (W-V) ∧
          (∀ p ∉ tsupport (data.A.weight i), V =ᶠ[𝓝 p] G) ∧
        ∀ p ∉ data.A.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G := by
  have hall := data.exact_phase_primitive_original_profiles hF hmetric i e he hi hχ hχc hχs hcover
    l ha hamp S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy h htarget hC hCS
  intro ε hε ζ hζ
  let δ := ε/(‖boundaryProfileMap‖+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨z,hz,hzζ,hz1,W,hW,hgeometry,hprofiles,G,hG,hslow,V,hV,hcorrection,hext⟩ :=
    hall δ hδ ζ hζ
  refine ⟨z,hz,hzζ,hz1,W,hW,hgeometry,?_,G,hG,?_,V,hV,hcorrection,hext⟩
  · intro p hp
    exact data.A.phaseRealChartMap_profile_error i hi hW.1 z p _ hε (hprofiles p hp)
  · exact fun j => (hslow j).mono_const (div_le_self hε.le (by linarith [norm_nonneg boundaryProfileMap]))
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open RealModes SurfaceJetCoordinates GeometryPreservation SurfaceVelocityFamily VelocityFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma phaseRealChartMap_comp_base (i : A.centers) (T : JetPolynomial.Base → JetPolynomial.Base)
    (F : M → Space) : A.phaseRealChartMap i T F ∘ baseEquiv = A.jetChartMap i F ∘ T := by
  funext p
  simp only [Function.comp_apply,phaseRealChartMap,baseEquiv.symm_apply_apply]
private lemma geometric_profile_congr {O : TopologicalSpace.Opens JetPolynomial.LowJet}
    (l : Loop O) {S : TopologicalSpace.Opens JetPolynomial.Base}
    {G H : JetPolynomial.Base → JetPolynomial.Space} (he : G = H)
    (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (hGO : MapsTo (JetPolynomial.lowJet G) S O) (hHO : MapsTo (JetPolynomial.lowJet H) S O)
    (p : JetPolynomial.Base) (t : CovarianceCorrector.Period) :
    l.geometricLeadingProfile G hG hGO p t = l.geometricLeadingProfile H hH hHO p t := by
  subst H
  rfl
lemma phase_circular_geometric_profile (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    {T : JetPolynomial.Base → JetPolynomial.Base} (hT : ContDiff ℝ ∞ T)
    {a : SmallModes.Base → ℝ} (ha : ContDiff ℝ ∞ a)
    {Z : TopologicalSpace.Opens GeometricJet} {O : TopologicalSpace.Opens JetPolynomial.LowJet}
    (hOZ : (O : Set JetPolynomial.LowJet) ⊆ jetDomain Z) (l : Loop O)
    (hamp : l.HasSpatialAmplitude (a ∘ baseEquiv))
    {e₁ e₂ : GeometricJet → NormalFrame.Vec}
    (h₁ : ContDiffOn ℝ ∞ e₁ Z) (h₂ : ContDiffOn ℝ ∞ e₂ Z)
    {α : GeometricJet × ℝ → ℝ} (hα : ContDiffOn ℝ ∞ α (Z ×ˢ univ))
    (hvel : ∀ J ∈ O, ∀ t, l.velocity (J,t) =
      velocityRadius (normal J) (a (decode J).1) •
        VelocityFrame.direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))
    {S : TopologicalSpace.Opens JetPolynomial.Base}
    (hGO : MapsTo (JetPolynomial.lowJet (A.jetChartMap i F ∘ T)) S O)
    {p : JetPolynomial.Base} (hp : p ∈ S) (t : ℝ) :
    boundaryProfileMap (l.geometricLeadingProfile (A.jetChartMap i F ∘ T)
        ((A.jetChartMap_smooth i hF).comp hT) hGO p (t : CovarianceCorrector.Period)) =
      surfaceCircularProfile (A.phaseRealChartMap i T F) a e₁ e₂ α (baseEquiv p,t) := by
  have hcomp := A.phaseRealChartMap_comp_base i T F
  have hGO' : MapsTo (JetPolynomial.lowJet (A.phaseRealChartMap i T F ∘ baseEquiv)) S O := by
    simpa only [hcomp] using hGO
  have he := l.actual_circular_geometric_profile (A.phaseRealChartMap_smooth i hT hF)
    ha hOZ hamp h₁ h₂ hα hvel hGO' hp t
  have heq := geometric_profile_congr l hcomp
    ((A.phaseRealChartMap_smooth i hT hF).comp baseEquiv.contDiff)
    ((A.jetChartMap_smooth i hF).comp hT) hGO' hGO p (t : CovarianceCorrector.Period)
  exact (congrArg boundaryProfileMap heq).symm.trans he
lemma phase_circular_period_profile (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    {T : JetPolynomial.Base → JetPolynomial.Base} (hT : ContDiff ℝ ∞ T)
    {a : SmallModes.Base → ℝ} (ha : ContDiff ℝ ∞ a)
    {Z : TopologicalSpace.Opens GeometricJet} {O : TopologicalSpace.Opens JetPolynomial.LowJet}
    (hOZ : (O : Set JetPolynomial.LowJet) ⊆ jetDomain Z) (l : Loop O)
    (hamp : l.HasSpatialAmplitude (a ∘ baseEquiv))
    {e₁ e₂ : GeometricJet → NormalFrame.Vec}
    (h₁ : ContDiffOn ℝ ∞ e₁ Z) (h₂ : ContDiffOn ℝ ∞ e₂ Z)
    {α : GeometricJet × ℝ → ℝ} (hα : ContDiffOn ℝ ∞ α (Z ×ˢ univ))
    (hvel : ∀ J ∈ O, ∀ t, l.velocity (J,t) =
      velocityRadius (normal J) (a (decode J).1) •
        VelocityFrame.direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))
    {S : TopologicalSpace.Opens JetPolynomial.Base}
    (hGO : MapsTo (JetPolynomial.lowJet (A.jetChartMap i F ∘ T)) S O)
    {p : JetPolynomial.Base} (hp : p ∈ S) (t : CovarianceCorrector.Period) :
    ∃ s : ℝ, s ∈ Icc (0 : ℝ) 1 ∧
      boundaryProfileMap (l.geometricLeadingProfile (A.jetChartMap i F ∘ T)
        ((A.jetChartMap_smooth i hF).comp hT) hGO p t) =
      surfaceCircularProfile (A.phaseRealChartMap i T F) a e₁ e₂ α (baseEquiv p,s) := by
  have hcomp := A.phaseRealChartMap_comp_base i T F
  have hGO' : MapsTo (JetPolynomial.lowJet (A.phaseRealChartMap i T F ∘ baseEquiv)) S O := by
    simpa only [hcomp] using hGO
  obtain ⟨s,hs,he⟩ := l.actual_circular_period_profile (A.phaseRealChartMap_smooth i hT hF)
    ha hOZ hamp h₁ h₂ hα hvel hGO' hp t
  have heq := geometric_profile_congr l hcomp
    ((A.phaseRealChartMap_smooth i hT hF).comp baseEquiv.contDiff)
    ((A.jetChartMap_smooth i hF).comp hT) hGO' hGO p t
  exact ⟨s,hs,(congrArg boundaryProfileMap heq).symm.trans he⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes CovarianceCorrector GeometryPreservation
local instance exactCircularPrimitiveFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance exactCircularPrimitiveFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance exactCircularPrimitiveDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance exactCircularPrimitiveDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance exactCircularPrimitiveSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance exactCircularPrimitiveSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
open SurfaceJetCoordinates SurfaceVelocityFamily VelocityFrame
variable {g : SmoothMetric M} {F : M → Space}
theorem exact_circular_primitive_profiles [T2Space M] (data : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : data.A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (data.A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    {a : SmallModes.Base → ℝ} (ha : ContDiff ℝ ∞ a) (hamp : l.HasSpatialAmplitude (a ∘ baseEquiv))
    {Z : TopologicalSpace.Opens GeometricJet} (hOZ : (O : Set LowJet) ⊆ jetDomain Z)
    {e₁ e₂ : GeometricJet → NormalFrame.Vec}
    (h₁ : ContDiffOn ℝ ∞ e₁ Z) (h₂ : ContDiffOn ℝ ∞ e₂ Z)
    {α : GeometricJet × ℝ → ℝ} (hα : ContDiffOn ℝ ∞ α (Z ×ˢ univ))
    (hvel : ∀ J ∈ O, ∀ t, l.velocity (J,t) =
      velocityRadius (normal J) (a (decode J).1) •
        VelocityFrame.direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (hFQ : MapsTo (lowJet (data.A.jetChartMap i F ∘ e.symm)) S Q)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (data.A.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (hv : ∀ J ∈ O, lowJetPosition J ∉ K → ∀ t, l.velocity (J,t) = SurfaceVelocityFamily.normal J)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + data.A.bundleRestore data.A.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![(a (baseEquiv q))^2,0,0]) y)))
    {C : Set JetPolynomial.Base} (hC : IsCompact C)
    (hCS : C ⊆ (S : Set JetPolynomial.Base) ∩ e.target) :
    ∀ ε : ℝ, 0 < ε → ∀ ζ : ℝ, 0 < ζ →
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ W : M → Space,
      IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      (∀ p ∈ C, ∃ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧
        ‖realBoundaryProfile (data.A.phaseRealChartMap i e.symm W) z (baseEquiv p)-
          surfaceCircularProfile (data.A.phaseRealChartMap i e.symm F) a e₁ e₂ α (baseEquiv p,t)‖ < ε) ∧
      ∃ G : M → Space, ∃ _hG : ContMDiff planeModel spaceModel ∞ G,
        data.A.WeightedBound 1 3 ε (G-F) ∧
        ∃ V : M → Space, ContMDiff planeModel spaceModel ∞ V ∧
          data.A.WeightedBound 1 2 (z^8) (W-V) ∧
          (∀ p ∉ tsupport (data.A.weight i), V =ᶠ[𝓝 p] G) ∧
        ∀ p ∉ data.A.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G := by
  intro ε hε ζ hζ
  obtain ⟨z,hz,hzζ,hz1,W,hW,hgeometry,hprofiles,G,hG,hslow,V,hV,hcorrection,hext⟩ :=
    data.exact_phase_primitive_boundary_profiles hF hmetric i e he hi hχ hχc hχs hcover
      l (ha.comp baseEquiv.contDiff) hamp S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy
      h htarget hC hCS ε hε ζ hζ
  refine ⟨z,hz,hzζ,hz1,W,hW,hgeometry,?_,G,hG,hslow,V,hV,hcorrection,hext⟩
  intro p hp
  obtain ⟨t,ht,heq⟩ := data.A.phase_circular_period_profile i hF hi ha hOZ l hamp h₁ h₂ hα hvel
    (fun _ hp => hQO (hFQ hp)) (hCS hp).1 ((ℓ p/z : ℝ) : Period)
  refine ⟨t,ht,?_⟩
  rw [← heq]
  exact hprofiles p hp
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open JetPolynomial GeometryPreservation
variable {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
lemma geometricProfile_real_continuousOn {S : TopologicalSpace.Opens JetPolynomial.Base}
    {G : JetPolynomial.Base → JetPolynomial.Space} (hG : ContDiff ℝ ∞ G)
    (hGO : MapsTo (lowJet G) S O) :
    ContinuousOn (fun z : JetPolynomial.Base × ℝ => boundaryProfileMap
      (l.geometricLeadingProfile G hG hGO z.1 (z.2 : CovarianceCorrector.Period))) (S ×ˢ univ) := by
  have hd : ContDiff ℝ ∞ (lowDerivative G 1) := by
    convert ((lowJet_smooth hG).fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_const (c := coordinateVector 1)) using 1
    funext p
    exact (lowJet_derivative hG 1 p).symm
  let f : JetPolynomial.Base × ℝ → LeadingProfileInput :=
    fun z => ((lowJet G z.1,z.2),lowDerivative G 1 z.1)
  have hf : Continuous f :=
    (((lowJet_smooth hG).continuous.comp continuous_fst).prodMk continuous_snd).prodMk
      (hd.continuous.comp continuous_fst)
  have hmaps : MapsTo f (S ×ˢ univ) ((O ×ˢ univ) ×ˢ univ) :=
    fun z hz => ⟨⟨hGO hz.1,mem_univ _⟩,mem_univ _⟩
  have hh := boundaryProfileMap.continuous.comp_continuousOn
    (l.leadingProfileMap_smooth.continuousOn.comp hf.continuousOn hmaps)
  apply hh.congr
  intro z hz
  exact congrArg boundaryProfileMap (l.leadingProfileMap_geometry hG hGO hz.1 z.2).symm
theorem compact_regular_profile_family {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {J : X → BoundaryProfile}
    (hJ : ContinuousOn J K) (hreg : ∀ x ∈ K, J x ∈ regularBoundaryProfiles) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ H : BoundaryProfile, ‖H-J x‖ < δ →
      H ∈ regularBoundaryProfiles := by
  have hc : IsCompact (J '' K) := hK.image_of_continuousOn hJ
  have hr : J '' K ⊆ regularBoundaryProfiles := by
    rintro _ ⟨x,hx,rfl⟩
    exact hreg x hx
  obtain ⟨δ,hδ,hnear⟩ := compact_boundary_profile_stability hc hr 1 zero_lt_one
  exact ⟨δ,hδ,fun x hx H herr => (hnear _ (mem_image_of_mem J hx) H herr).1⟩
theorem compact_leading_regularity {S : TopologicalSpace.Opens JetPolynomial.Base}
    {G : JetPolynomial.Base → JetPolynomial.Space} (hG : ContDiff ℝ ∞ G)
    (hGO : MapsTo (lowJet G) S O) {C : Set JetPolynomial.Base}
    (hC : IsCompact C) (hCS : C ⊆ S)
    (hreg : ∀ p ∈ C, ∀ t ∈ Icc (0 : ℝ) 1,
      boundaryProfileMap (l.geometricLeadingProfile G hG hGO p (t : CovarianceCorrector.Period)) ∈
        regularBoundaryProfiles) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ C, ∀ t ∈ Icc (0 : ℝ) 1, ∀ H : BoundaryProfile,
      ‖H-boundaryProfileMap (l.geometricLeadingProfile G hG hGO p (t : CovarianceCorrector.Period))‖ < δ →
      H ∈ regularBoundaryProfiles := by
  let f : JetPolynomial.Base × ℝ → BoundaryProfile := fun z =>
    boundaryProfileMap (l.geometricLeadingProfile G hG hGO z.1 (z.2 : CovarianceCorrector.Period))
  have hf : ContinuousOn f (C ×ˢ Icc (0 : ℝ) 1) :=
    (l.geometricProfile_real_continuousOn hG hGO).mono (fun z hz => ⟨hCS hz.1,mem_univ _⟩)
  obtain ⟨δ,hδ,hnear⟩ := compact_regular_profile_family (hC.prod isCompact_Icc) hf
    (fun z hz => hreg z.1 hz.1 z.2 hz.2)
  exact ⟨δ,hδ,fun p hp t ht H herr => hnear (p,t) ⟨hp,ht⟩ H herr⟩
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes CovarianceCorrector GeometryPreservation
local instance exactCircularBoundaryFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance exactCircularBoundaryFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance exactCircularBoundaryDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance exactCircularBoundaryDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance exactCircularBoundarySectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance exactCircularBoundarySectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
open SurfaceJetCoordinates SurfaceVelocityFamily VelocityFrame
variable {g : SmoothMetric M} {F : M → Space}
theorem exact_circular_primitive_boundary [T2Space M] (data : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : data.A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (data.A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    {a : SmallModes.Base → ℝ} (ha : ContDiff ℝ ∞ a) (hamp : l.HasSpatialAmplitude (a ∘ baseEquiv))
    {Z : TopologicalSpace.Opens GeometricJet} (hOZ : (O : Set LowJet) ⊆ jetDomain Z)
    {e₁ e₂ : GeometricJet → NormalFrame.Vec}
    (h₁ : ContDiffOn ℝ ∞ e₁ Z) (h₂ : ContDiffOn ℝ ∞ e₂ Z)
    {α : GeometricJet × ℝ → ℝ} (hα : ContDiffOn ℝ ∞ α (Z ×ˢ univ))
    (hvel : ∀ J ∈ O, ∀ t, l.velocity (J,t) =
      velocityRadius (normal J) (a (decode J).1) •
        VelocityFrame.direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (hFQ : MapsTo (lowJet (data.A.jetChartMap i F ∘ e.symm)) S Q)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (data.A.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (hv : ∀ J ∈ O, lowJetPosition J ∉ K → ∀ t, l.velocity (J,t) = SurfaceVelocityFamily.normal J)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + data.A.bundleRestore data.A.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![(a (baseEquiv q))^2,0,0]) y)))
    {C : Set JetPolynomial.Base} (hC : IsCompact C)
    (hCS : C ⊆ (S : Set JetPolynomial.Base) ∩ e.target)
    {ι : Type*} {Curves : ι → Set SmallModes.Base} {b c k : ι → SmallModes.Base → ℝ}
    (hCurveC : ∀ j x, x ∈ Curves j → baseEquiv.symm x ∈ C)
    (hactive : ∀ j x, x ∈ Curves j → data.A.chartWeight i (e.symm (baseEquiv.symm x)) ≠ 0)
    (hcurv : ∀ j x, x ∈ Curves j → k j x ≤
      RealModes.coordinateGauss (fun y => data.A.phaseMetricRead i e.symm h y 0)
        (fun y => data.A.phaseMetricRead i e.symm h y 1)
        (fun y => data.A.phaseMetricRead i e.symm h y 2) x)
    (η : ℝ) (hη : 0 < η)
    (havoid : ∀ z : ℝ, 0 < z → z < η → ∀ j x, x ∈ Curves j →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ G : RField 4, ContDiff ℝ ∞ G → ∀ p : SmallModes.Base,
      ‖realBoundaryProfile G z p-surfaceCircularProfile (data.A.phaseRealChartMap i e.symm F)
        a e₁ e₂ α (x,t)‖ < η →
      k j x ≤ RealModes.coordinateGauss (RealModes.realMetric G SmallModes.dx SmallModes.dx)
        (RealModes.realMetric G SmallModes.dx SmallModes.dy) (RealModes.realMetric G SmallModes.dy SmallModes.dy) p →
      RealModes.realSecondForm G (b j x,c j x) (b j x,c j x) p ≠ 0 ∧
      VelocityFrame.normalize (RealModes.realSecondForm G (b j x,c j x) (b j x,c j x) p) ≠
        -profilePreferred (realBoundaryProfile G z p))
    {E : Set SmallModes.Base}
    (hEC : ∀ x ∈ E, baseEquiv.symm x ∈ C)
    (hactiveE : ∀ x ∈ E, data.A.chartWeight i (e.symm (baseEquiv.symm x)) ≠ 0)
    (hdetE : ∀ x ∈ E, data.A.phaseMetricRead i e.symm h x 0 * data.A.phaseMetricRead i e.symm h x 2 -
      (data.A.phaseMetricRead i e.symm h x 1)^2 ≠ 0)
    (B slopeBound : ℝ)
    (hcurvE : ∀ x ∈ E, -B ≤ RealModes.coordinateGauss
      (fun y => data.A.phaseMetricRead i e.symm h y 0)
      (fun y => data.A.phaseMetricRead i e.symm h y 1)
      (fun y => data.A.phaseMetricRead i e.symm h y 2) x)
    (hcross : ∀ z : ℝ, 0 < z → z < η → ∀ x ∈ E, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ G : RField 4, ContDiff ℝ ∞ G → ∀ p : SmallModes.Base,
      ‖realBoundaryProfile G z p-surfaceCircularProfile (data.A.phaseRealChartMap i e.symm F)
        a e₁ e₂ α (x,t)‖ < η → ∀ κ : ℝ,
      RealModes.coordinateGauss (RealModes.realMetric G SmallModes.dx SmallModes.dx)
        (RealModes.realMetric G SmallModes.dx SmallModes.dy) (RealModes.realMetric G SmallModes.dy SmallModes.dy) p =
        κ*NormalFrame.gramDet (SmallModes.coordDeriv SmallModes.dx G p) (SmallModes.coordDeriv SmallModes.dy G p) →
      -B ≤ RealModes.coordinateGauss (RealModes.realMetric G SmallModes.dx SmallModes.dx)
        (RealModes.realMetric G SmallModes.dx SmallModes.dy) (RealModes.realMetric G SmallModes.dy SmallModes.dy) p →
      ∀ r s : ℝ, |r| ≤ slopeBound → |s| ≤ slopeBound →
        0 < orderedCrossing G (1,r) (1,s) p κ ∧ 0 < orderedCrossing G (1,s) (1,r) p κ ∧
        ((0 < RealModes.realSecondForm G (1,r) (1,r) p ⬝ᵥ profilePreferred (realBoundaryProfile G z p) ∧
          0 < RealModes.realSecondForm G (1,s) (1,s) p ⬝ᵥ profilePreferred (realBoundaryProfile G z p)) ∨
         (0 < RealModes.realSecondForm G (1,r) (1,r) p ⬝ᵥ RealModes.realSecondForm G (1,s) (1,s) p ∧
          ∃ w : NormalFrame.Vec, profilePreferred (realBoundaryProfile G z p) ⬝ᵥ w = 0 ∧
            0 < RealModes.realSecondForm G (1,r) (1,r) p ⬝ᵥ w ∧
            0 < RealModes.realSecondForm G (1,s) (1,s) p ⬝ᵥ w)))
    (hregular : ∀ p ∈ C, ∀ t ∈ Icc (0 : ℝ) 1,
      surfaceCircularProfile (data.A.phaseRealChartMap i e.symm F) a e₁ e₂ α (baseEquiv p,t) ∈
        regularBoundaryProfiles) :
    ∀ ε : ℝ, 0 < ε → ∀ ζ : ℝ, 0 < ζ →
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ W : M → Space,
      IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      (∀ p ∈ C, realBoundaryProfile (data.A.phaseRealChartMap i e.symm W) z (baseEquiv p) ∈
        regularBoundaryProfiles) ∧
      (∀ j x, x ∈ Curves j →
        RealModes.realSecondForm (data.A.phaseRealChartMap i e.symm W) (b j x,c j x) (b j x,c j x) x ≠ 0 ∧
        VelocityFrame.normalize (RealModes.realSecondForm (data.A.phaseRealChartMap i e.symm W)
          (b j x,c j x) (b j x,c j x) x) ≠
          -profilePreferred (realBoundaryProfile (data.A.phaseRealChartMap i e.symm W) z x)) ∧
      (∀ x ∈ E, ∀ r s : ℝ, |r| ≤ slopeBound → |s| ≤ slopeBound →
        let H := data.A.phaseRealChartMap i e.symm W
        let κ := RealModes.coordinateGaussianCurvature
          (RealModes.realMetric H SmallModes.dx SmallModes.dx)
          (RealModes.realMetric H SmallModes.dx SmallModes.dy)
          (RealModes.realMetric H SmallModes.dy SmallModes.dy) x
        0 < orderedCrossing H (1,r) (1,s) x κ ∧ 0 < orderedCrossing H (1,s) (1,r) x κ ∧
        ((0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ profilePreferred (realBoundaryProfile H z x) ∧
          0 < RealModes.realSecondForm H (1,s) (1,s) x ⬝ᵥ profilePreferred (realBoundaryProfile H z x)) ∨
         (0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ RealModes.realSecondForm H (1,s) (1,s) x ∧
          ∃ w : NormalFrame.Vec, profilePreferred (realBoundaryProfile H z x) ⬝ᵥ w = 0 ∧
            0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ w ∧
            0 < RealModes.realSecondForm H (1,s) (1,s) x ⬝ᵥ w))) ∧
      ∃ G : M → Space, ∃ _hG : ContMDiff planeModel spaceModel ∞ G,
        data.A.WeightedBound 1 3 ε (G-F) ∧
        ∃ V : M → Space, ContMDiff planeModel spaceModel ∞ V ∧
          data.A.WeightedBound 1 2 (z^8) (W-V) ∧
          (∀ p ∉ tsupport (data.A.weight i), V =ᶠ[𝓝 p] G) ∧
        ∀ p ∉ data.A.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G := by
  intro ε hε ζ hζ
  let hGO : MapsTo (lowJet (data.A.jetChartMap i F ∘ e.symm)) S O := fun _ hp => hQO (hFQ hp)
  have hreg : ∀ p ∈ C, ∀ t ∈ Icc (0 : ℝ) 1,
      boundaryProfileMap (l.geometricLeadingProfile (data.A.jetChartMap i F ∘ e.symm)
        ((data.A.jetChartMap_smooth i hF).comp hi) hGO p (t : Period)) ∈ regularBoundaryProfiles := by
    intro p hp t ht
    rw [data.A.phase_circular_geometric_profile i hF hi ha hOZ l hamp h₁ h₂ hα hvel hGO (hCS hp).1 t]
    exact hregular p hp t ht
  obtain ⟨δreg,hδreg,hnearreg⟩ := l.compact_leading_regularity
    ((data.A.jetChartMap_smooth i hF).comp hi) hGO hC (fun p hp => (hCS hp).1) hreg
  let δ := min ε (min η δreg)
  have hδ : 0 < δ := lt_min hε (lt_min hη hδreg)
  have hδη : δ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hδr : δ ≤ δreg := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨z,hz,hzζ,hz1,W,hW,hgeometry,hprofiles,G,hG,hslow,V,hV,hcorrection,hext⟩ :=
    data.exact_circular_primitive_profiles hF hmetric i e he hi hχ hχc hχs hcover
      l ha hamp hOZ h₁ h₂ hα hvel S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy
      h htarget hC hCS δ hδ (min ζ η) (lt_min hζ hη)
  refine ⟨z,hz,hzζ.trans_le (min_le_left _ _),hz1,W,hW,hgeometry,?_,?_,?_,G,hG,?_,V,hV,hcorrection,hext⟩
  · intro p hp
    obtain ⟨t,ht,herror⟩ := hprofiles p hp
    have heq := data.A.phase_circular_geometric_profile i hF hi ha hOZ l hamp h₁ h₂ hα hvel hGO (hCS hp).1 t
    rw [← heq] at herror
    exact hnearreg p hp t ht _ (herror.trans_le hδr)
  · intro j x hx
    obtain ⟨t,ht,herror⟩ := hprofiles (baseEquiv.symm x) (hCurveC j x hx)
    rw [baseEquiv.apply_symm_apply] at herror
    apply havoid z hz (hzζ.trans_le (min_le_right _ _)) j x hx t ht
      (data.A.phaseRealChartMap i e.symm W) (data.A.phaseRealChartMap_smooth i hi hW.1) x
      (herror.trans_le hδη)
    rw [data.A.phaseGauss_isometry i hi hW (hactive j x hx)]
    exact hcurv j x hx
  · intro x hx r s hr hs
    obtain ⟨t,ht,herror⟩ := hprofiles (baseEquiv.symm x) (hEC x hx)
    rw [baseEquiv.apply_symm_apply] at herror
    let H := data.A.phaseRealChartMap i e.symm W
    have hDH : NormalFrame.gramDet (SmallModes.coordDeriv SmallModes.dx H x)
        (SmallModes.coordDeriv SmallModes.dy H x) ≠ 0 := by
      rw [data.A.phaseMetricRead_isometry_det i hi hW (hactiveE x hx)]
      exact hdetE x hx
    apply hcross z hz (hzζ.trans_le (min_le_right _ _)) x hx t ht H
      (data.A.phaseRealChartMap_smooth i hi hW.1) x (herror.trans_le hδη)
      _ (RealModes.coordinateGauss_eq_curvature_mul H x hDH) _ r s hr hs
    rw [data.A.phaseGauss_isometry i hi hW (hactiveE x hx)]
    exact hcurvE x hx
  · exact fun j => (hslow j).mono_const (min_le_left _ _)
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes CovarianceCorrector GeometryPreservation
local instance constructedCircularBoundaryFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance constructedCircularBoundaryFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance constructedCircularBoundaryDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance constructedCircularBoundaryDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance constructedCircularBoundarySectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance constructedCircularBoundarySectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
open SurfaceJetCoordinates SurfaceVelocityFamily VelocityFrame
variable {g : SmoothMetric M} {F : M → Space}
theorem constructed_circular_primitive_boundary [T2Space M] (data : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : data.A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (data.A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {a : SmallModes.Base → ℝ} (ha : ContDiff ℝ ∞ a)
    {n : SmallModes.Base → NormalFrame.Vec} {T U : Set SmallModes.Base}
    (hT : IsCompact T) (hU : IsOpen U) (hTU : T ⊆ U)
    (hn : ContDiffOn ℝ ∞ n U)
    (hI : ∀ p ∈ U, Function.Injective (fderiv ℝ (data.A.phaseRealChartMap i e.symm F) p))
    (hN : ∀ p ∈ U, SmallModes.coordDeriv SmallModes.dx (data.A.phaseRealChartMap i e.symm F) p ⬝ᵥ n p = 0 ∧
      SmallModes.coordDeriv SmallModes.dy (data.A.phaseRealChartMap i e.symm F) p ⬝ᵥ n p = 0 ∧ n p ⬝ᵥ n p = 1)
    (hHess : ∀ p ∈ U, 0 < PhaseGeometry.coordinateMetricHessian
      (RealModes.inducedCoordinateMetric (data.A.phaseRealChartMap i e.symm F)) Prod.fst p SmallModes.dy SmallModes.dy)
    (haT : ∀ p ∈ T, 0 ≤ a p)
    (hboundary : ∀ p ∈ T, a p = 0 →
      realSecondForm (data.A.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy p ≠ 0 ∧
      normalize (realSecondForm (data.A.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy p) ≠ -n p)
    {ι : Type*} [Finite ι] {Curves : ι → Set SmallModes.Base}
    (hCurves : ∀ j, IsCompact (Curves j)) (hCurvesT : ∀ j, Curves j ⊆ T)
    {P : Set SmallModes.Base} (hP : P.Finite)
    (hlocal : ∀ p ∈ (⋃ j, Curves j) \ P, ∃ N : Set SmallModes.Base, IsOpen N ∧ p ∈ N ∧
      ∃ f : SmallModes.Base → ℝ, ContDiffOn ℝ ∞ f N ∧
        (∀ x ∈ (⋃ j, Curves j) ∩ N, f x = 0) ∧ fderiv ℝ f p (0,1) ≠ 0)
    {E : Set SmallModes.Base} (hE : E.Finite) (hET : E ⊆ T) (haE : ∀ x ∈ E, 0 < a x)
    (slopeBound : ℝ) (hSlope : 0 ≤ slopeBound)
    {b c k : ι → SmallModes.Base → ℝ}
    (hb : ∀ j, ContDiff ℝ ∞ (b j)) (hc : ∀ j, ContDiff ℝ ∞ (c j))
    (hk : ∀ j, ContDiff ℝ ∞ (k j))
    (hbc : ∀ j, ∀ x ∈ Curves j, b j x ≠ 0 ∨ c j x ≠ 0)
    (B : ℝ) (hB : 0 ≤ B) (hkb : ∀ j, ∀ x ∈ Curves j, -B ≤ k j x)
    (hold : ∀ j, ∀ x ∈ Curves j, a x = 0 →
      0 < ((SmallModes.coordDeriv SmallModes.dy (SmallModes.coordDeriv SmallModes.dx
        (data.A.phaseRealChartMap i e.symm F)) x ⬝ᵥ
        normalize (realSecondForm (data.A.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy x))*b j x +
        Real.sqrt (realSecondForm (data.A.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy x ⬝ᵥ
          realSecondForm (data.A.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy x)*c j x)^2 + k j x*(b j x)^2)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    (hST : baseEquiv '' closure (S : Set JetPolynomial.Base) ⊆ T)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (data.A.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (haoff : ∀ p ∉ K, a (baseEquiv p) = 0)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + data.A.bundleRestore data.A.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![(a (baseEquiv q))^2,0,0]) y)))
    {C : Set JetPolynomial.Base} (hC : IsCompact C)
    (hCS : C ⊆ (S : Set JetPolynomial.Base) ∩ e.target)
    (hCurveC : ∀ j x, x ∈ Curves j → baseEquiv.symm x ∈ C)
    (hactive : ∀ j x, x ∈ Curves j → data.A.chartWeight i (e.symm (baseEquiv.symm x)) ≠ 0)
    (hcurv : ∀ j x, x ∈ Curves j → k j x ≤
      RealModes.coordinateGauss (fun y => data.A.phaseMetricRead i e.symm h y 0)
        (fun y => data.A.phaseMetricRead i e.symm h y 1)
        (fun y => data.A.phaseMetricRead i e.symm h y 2) x)
    (hEC : ∀ x ∈ E, baseEquiv.symm x ∈ C)
    (hactiveE : ∀ x ∈ E, data.A.chartWeight i (e.symm (baseEquiv.symm x)) ≠ 0)
    (hcurvE : ∀ x ∈ E, -B ≤ RealModes.coordinateGauss
      (fun y => data.A.phaseMetricRead i e.symm h y 0)
      (fun y => data.A.phaseMetricRead i e.symm h y 1)
      (fun y => data.A.phaseMetricRead i e.symm h y 2) x) :
    ∀ ε : ℝ, 0 < ε → ∀ ζ : ℝ, 0 < ζ →
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ W : M → Space,
      IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      (∀ p ∈ C, realBoundaryProfile (data.A.phaseRealChartMap i e.symm W) z (baseEquiv p) ∈
        regularBoundaryProfiles) ∧
      (∀ j x, x ∈ Curves j →
        RealModes.realSecondForm (data.A.phaseRealChartMap i e.symm W) (b j x,c j x) (b j x,c j x) x ≠ 0 ∧
        VelocityFrame.normalize (RealModes.realSecondForm (data.A.phaseRealChartMap i e.symm W)
          (b j x,c j x) (b j x,c j x) x) ≠
          -profilePreferred (realBoundaryProfile (data.A.phaseRealChartMap i e.symm W) z x)) ∧
      (∀ x ∈ E, ∀ r s : ℝ, |r| ≤ slopeBound → |s| ≤ slopeBound →
        let H := data.A.phaseRealChartMap i e.symm W
        let κ := RealModes.coordinateGaussianCurvature
          (RealModes.realMetric H SmallModes.dx SmallModes.dx)
          (RealModes.realMetric H SmallModes.dx SmallModes.dy)
          (RealModes.realMetric H SmallModes.dy SmallModes.dy) x
        0 < orderedCrossing H (1,r) (1,s) x κ ∧ 0 < orderedCrossing H (1,s) (1,r) x κ ∧
        ((0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ profilePreferred (realBoundaryProfile H z x) ∧
          0 < RealModes.realSecondForm H (1,s) (1,s) x ⬝ᵥ profilePreferred (realBoundaryProfile H z x)) ∨
         (0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ RealModes.realSecondForm H (1,s) (1,s) x ∧
          ∃ w : NormalFrame.Vec, profilePreferred (realBoundaryProfile H z x) ⬝ᵥ w = 0 ∧
            0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ w ∧
            0 < RealModes.realSecondForm H (1,s) (1,s) x ⬝ᵥ w))) ∧
      ∃ G : M → Space, ∃ _hG : ContMDiff planeModel spaceModel ∞ G,
        data.A.WeightedBound 1 3 ε (G-F) ∧
        ∃ V : M → Space, ContMDiff planeModel spaceModel ∞ V ∧
          data.A.WeightedBound 1 2 (z^8) (W-V) ∧
          (∀ p ∉ tsupport (data.A.weight i), V =ᶠ[𝓝 p] G) ∧
        ∀ p ∉ data.A.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G := by
  have hFr := data.A.phaseRealChartMap_smooth i hi hF
  obtain ⟨Z,hTZ,hZU,O,hOZ,l,hQc,hQO,hamp,hzero,e₁,e₂,α,h₁,h₂,hα,hper,hvel,hreg,η,hη,havoid,hcross⟩ :=
    actual_analytic_curve_crossing_loop hFr ha hT hU hTU hn hI hN hHess haT hboundary
      hCurves hCurvesT hP hlocal hE hET haE slopeBound hSlope hb hc hk hbc B hB hkb hold
  let Q := lowJet (data.A.jetChartMap i F ∘ e.symm) '' closure (S : Set JetPolynomial.Base)
  have heq : data.A.phaseRealChartMap i e.symm F ∘ baseEquiv = data.A.jetChartMap i F ∘ e.symm :=
    data.A.phaseRealChartMap_comp_base i e.symm F
  have hQT : Q ⊆ lowJet (data.A.phaseRealChartMap i e.symm F ∘ baseEquiv) '' (baseEquiv ⁻¹' T) := by
    rintro _ ⟨p,hp,rfl⟩
    rw [heq]
    exact mem_image_of_mem _ (hST (mem_image_of_mem _ hp))
  have hQ : IsCompact Q := hSc.image (lowJet_smooth ((data.A.jetChartMap_smooth i hF).comp hi)).continuous
  have hFQ : MapsTo (lowJet (data.A.jetChartMap i F ∘ e.symm)) S Q :=
    fun p hp => mem_image_of_mem _ (subset_closure hp)
  have hv : ∀ J ∈ O, lowJetPosition J ∉ K → ∀ t, l.velocity (J,t) = normal J := by
    intro J hJ hp
    exact hzero J hJ (haoff _ hp)
  have hdetE (x : SmallModes.Base) (hx : x ∈ E) :
      data.A.phaseMetricRead i e.symm h x 0 * data.A.phaseMetricRead i e.symm h x 2 -
        (data.A.phaseMetricRead i e.symm h x 1)^2 ≠ 0 := by
    have hh := (data.A.phaseMetricRead_positive i h e he hi (hCS (hEC x hx)).2 (hactiveE x hx)).2
    rw [baseEquiv.apply_symm_apply] at hh
    exact ne_of_gt hh
  exact data.exact_circular_primitive_boundary hF hmetric i e he hi hχ hχc hχs hcover
    l ha hamp hOZ h₁ h₂ hα (fun J hJ t => hvel J t) S hSc hTS hQ
    (hQT.trans hQO) hFQ K hK hKS hKA hone hv ℓ hℓx hℓy h htarget hC hCS
    hCurveC hactive hcurv η hη havoid hEC hactiveE hdetE B slopeBound hcurvE hcross
    (fun p hp t _ => hreg _ (hST (mem_image_of_mem _ (subset_closure (hCS hp).1))) t)
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open RealModes JetPolynomial JetPolynomial.Perturbation
local instance crossExactGeometricFastFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance crossExactGeometricFastFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance crossExactGeometricFastDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance crossExactGeometricFastDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance crossExactGeometricFastSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance crossExactGeometricFastSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem exact_geometric_metric_with_property_in_atlas [T2Space M] (B₀ : SmoothingAtlas M) (g : SmoothMetric M)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (R c b V₀ : ℝ) (hc : 0 < c) (hb : 0 < b) (hV₀ : 0 ≤ V₀)
    (property : ℝ → (M → Space) → Prop)
    (hfamily : A.GeometricFastFamilyWithProperty g R c b V₀ property)
    (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ F G : M → Space,
      ContMDiff planeModel spaceModel ∞ F ∧ property z F ∧
      IsSmoothIsometricImmersion M g G ∧ Nonempty (MetricGoodPhaseData g G) ∧
      B₀.WeightedBound 1 2 (z^8) (G-F) := by
  obtain ⟨B,hB,hall⟩ := A.exact_metric_with_property g houter R c b V₀ hc hb hV₀ property hfamily
  obtain ⟨η,hη,hη1,hnormal⟩ := uniform_fast_normal_margin R c B b hc (zero_le_one.trans hB) hb
  obtain ⟨D,hD,hball⟩ := A.readJetBall_radius
  obtain ⟨E,hE,hchange⟩ := A.weightedBound_change_atlas (V := Space) B₀ 2
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hK : 0 < D+E+1 := by positivity
  obtain ⟨z,hz,hzcap,hz1,F,G,hF,hproperty,hG,hclose,hread,hgeom⟩ :=
    hall (min η ζ) (lt_min hη hζ) (D+E+1) hK
  have hzη := hzcap.trans_le (min_le_left _ _)
  have hzζ := hzcap.trans_le (min_le_right _ _)
  have hcloseA : A.WeightedBound 1 2 (z^8/D) (G-F) := fun i =>
    (hclose i).mono_const (div_le_div_of_nonneg_left (pow_nonneg hz.le _) hDpos (by linarith))
  have hclose' : A.WeightedBound 1 2 ((z^2)^4/D) (G-F) := by
    convert hcloseA using 1; ring
  have hjet := hball (z^2) F G hF hG.1 hclose'
  have hsη : z^2 ≤ η := (show z^2 ≤ z from by
    simpa only [pow_one] using pow_le_pow_of_le_one hz.le hz1 (by norm_num : 1 ≤ 2)).trans hzη.le
  have hlocal := fun i x hx => hnormal (z^2) (pow_pos hz 2) hsη
    (spaceCoordinates ∘ A.vectorPlaneRead i F) (spaceCoordinates ∘ A.vectorPlaneRead i G)
    (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hF)) (hread i) x
    (hgeom i x hx).1 (hgeom i x hx).2.1 (hgeom i x hx).2.2
    (hjet.2 i x hx).1 (hjet.2 i x hx).2
  have hgeometry := A.geometry_of_chartwise_good hG.1 houter (by
    intro p
    obtain ⟨i,hi⟩ : ∃ i : A.centers, A.weight i p ≠ 0 := by
      by_contra! hz
      have hh := A.partition p
      simp only [hz,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] at hh
      norm_num at hh
    have hp : p ∈ tsupport (A.weight i) := subset_tsupport _ hi
    have hx : planeCoordinateIsometry (chart (i : M) p) ∈
        (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) :=
      ⟨chart (i : M) p,⟨p,hp,rfl⟩,rfl⟩
    obtain ⟨hI,hN⟩ := hlocal i _ hx
    have hNZ : realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i G)
        (planeCoordinateIsometry (chart (i : M) p)) ≠ 0 :=
      norm_pos_iff.mp ((half_pos hb).trans_le hN)
    obtain ⟨ξ,Q,_,_,hgood,_⟩ := PhaseGeometry.positive_good_phase_data hNZ
      (H₀ := ![(1:ℝ),0,1]) (by simp) (by simp)
    exact ⟨i,hp,hI,ξ 0,hgood 0⟩)
  refine ⟨z,hz,hzζ,hz1,F,G,hF,hproperty,hG,
    MetricGoodPhaseData.nonempty g hG.1 hgeometry.1 hgeometry.2,?_⟩
  have hbclose := hchange (G-F) 1 (z^8/(D+E+1)) zero_lt_one le_rfl
    (div_nonneg (pow_nonneg hz.le _) hK.le) (hG.1.sub hF) hclose
  intro i
  apply (hbclose i).mono_const
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hK).mpr
  nlinarith [pow_nonneg hz.le 8]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial WeightedEstimates
variable {M V : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A B : SmoothingAtlas M)
theorem shiftedBound_change_atlas (q m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (F : M → V) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContMDiff planeModel 𝓘(ℝ,V) ∞ F →
      A.ShiftedBound q m s C F → B.ShiftedBound q m s (D*C) F := by
  classical
  choose D hD hd using fun j : ℕ => A.weightedBound_change_atlas (V := V) B j
  refine ⟨∑ j ∈ Finset.range (q+m+1), D j,Finset.sum_nonneg (fun j _ => hD j),?_⟩
  intro F s C hs hs1 hC hF hb i j hj x
  have hpow : 0 < s^(j-q) := pow_pos hs _
  have hh := hd j F 1 (C/s^(j-q)) zero_lt_one le_rfl (div_nonneg hC hpow.le) hF
    (fun k => (hb k).pfx hs hs1 hC hj)
  have hi := hh i j le_rfl x (mem_univ x)
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ] at hi
  calc
    _ ≤ s^(j-q)*(D j*(C/s^(j-q))) := mul_le_mul_of_nonneg_left hi hpow.le
    _ = D j*C := by field_simp
    _ ≤ (∑ k ∈ Finset.range (q+m+1),D k)*C :=
      mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun k _ => hD k) (Finset.mem_range.mpr (by omega))) hC
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes RealModes PhaseGeometry JetPolynomial JetPolynomial.Perturbation
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma geometry_at_of_planeRead_good {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (houter : ∀ i x, x ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 x] (fun _ => 1))
    (i : A.centers) (p : M) (hp : p ∈ tsupport (A.weight i))
    (hI : Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F)
      (planeCoordinateIsometry (chart (i : M) p))))
    {ξ : SmallModes.Base} (hg : Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F)
      (planeCoordinateIsometry (chart (i : M) p))) ξ) :
    Function.Injective (mfderiv planeModel spaceModel F p) ∧
      ∃ v w : SmallModes.Base, realSecondForm (coordinateMap F p) v w (coordinateCenter p) ≠ 0 := by
  refine ⟨A.immersion_of_planeRead_injective i hF hp hI,?_⟩
  have he := A.vectorPlaneRead_eventually_coordinateMap F i (houter i) hp
  have hpoint : coordinateChart (i : M) p = planeCoordinateIsometry (chart (i : M) p) := by
    rw [planeCoordinateIsometry_chart]
    rfl
  apply nonzero_secondForm_of_chart_good hF (i : M) p
    (by simpa [coordinateChart_source,chart] using A.weight_support i hp)
  · rw [hpoint,← he.fderiv_eq]
    exact hI
  · rw [hpoint,← (realSecondTensor_eventuallyEq he).eq_of_nhds]
    exact hg
end SmoothingAtlas
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem independent_supported_patch_geometry (data : MetricGoodPhaseData g F)
    (B : SmoothingAtlas M)
    (houter : ∀ i x, x ∈ tsupport (B.weight i) → B.outer i =ᶠ[𝓝 x] (fun _ => 1))
    (hF : ContMDiff planeModel spaceModel ∞ F) (i : B.centers) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ (G V : M → Space), ContMDiff planeModel spaceModel ∞ G →
        ContMDiff planeModel spaceModel ∞ V → ∀ b : ℝ, 0 ≤ b → b < ρ →
      B.WeightedBound 1 2 b (G-F) →
      (∀ p ∈ tsupport (B.weight i),
        Function.Injective (fderiv ℝ (spaceCoordinates ∘ B.vectorPlaneRead i V)
          (planeCoordinateIsometry (chart (i : M) p))) ∧
        realSecondTensor (spaceCoordinates ∘ B.vectorPlaneRead i V)
          (planeCoordinateIsometry (chart (i : M) p)) ≠ 0) →
      (∀ p ∉ tsupport (B.weight i), V =ᶠ[𝓝 p] G) →
      (∀ p, Function.Injective (mfderiv planeModel spaceModel V p)) ∧
      (∀ p, ∃ v w : SmallModes.Base,
        realSecondForm (coordinateMap V p) v w (coordinateCenter p) ≠ 0) := by
  obtain ⟨ρ,hρ,hnear⟩ := data.uniform_C2_geometry hF
  obtain ⟨D,hD,hchange⟩ := B.weightedBound_change_atlas (V := Space) data.A 2
  have hDp : 0 < D+1 := by positivity
  refine ⟨ρ/(D+1),div_pos hρ hDp,?_⟩
  intro G V hG hV b hb hbr hclose hnormal hexterior
  have hDb : D*b < ρ := by
    have hh := (lt_div_iff₀ hDp).mp hbr
    nlinarith
  obtain ⟨hImm,hgood,_⟩ := hnear G hG (D*b) (mul_nonneg hD hb) hDb
    (hchange (G-F) 1 b zero_lt_one le_rfl hb (hG.sub hF) hclose)
  have hpoint (p : M) : Function.Injective (mfderiv planeModel spaceModel V p) ∧
      ∃ v w : SmallModes.Base, realSecondForm (coordinateMap V p) v w (coordinateCenter p) ≠ 0 := by
    by_cases hp : p ∈ tsupport (B.weight i)
    · obtain ⟨hI,hN⟩ := hnormal p hp
      obtain ⟨ξ,_,_,_,hg,_⟩ := PhaseGeometry.positive_good_phase_data hN
        (H₀ := ![(1:ℝ),0,1]) (by simp) (by simp)
      exact B.geometry_at_of_planeRead_good hV houter i p hp hI (hg 0)
    · obtain ⟨j,hj⟩ : ∃ j : data.A.centers, data.A.weight j p ≠ 0 := by
        by_contra! hz
        have hh := data.A.partition p
        simp only [hz,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] at hh
        norm_num at hh
      have hjp : p ∈ tsupport (data.A.weight j) := subset_tsupport _ hj
      have hx : planeCoordinateIsometry (chart (j : M) p) ∈
          (modeSupport (data.A.chartWeightCompact j) : Set SmallModes.Base) :=
        ⟨chart (j : M) p,⟨p,hjp,rfl⟩,rfl⟩
      have he := data.A.planeRead_eventuallyEq_on_weight (hexterior p hp) j hjp
        (data.outer_locally_one j)
      apply data.A.geometry_at_of_planeRead_good hV data.outer_locally_one j p hjp
      · rw [he.fderiv_eq]
        exact hImm j _ hx
      · rw [(realSecondTensor_eventuallyEq he).eq_of_nhds]
        exact hgood j 0 _ hx
  exact ⟨fun p => (hpoint p).1,fun p => (hpoint p).2⟩
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base planeCoordinateIsometry)
local instance readReconstructFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance readReconstructFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance readReconstructDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance readReconstructDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance readReconstructSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance readReconstructSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma tensorEncode_read_at (i : A.centers) (u : ∀ x : M, CovariantTwoTensor x) (x : Base) :
    fiberToThree (A.tensorEncode u x i) =
      (A.chartWeight i x)^2 • A.tensorChartRead i u x := by
  by_cases hx : x ∈ (chart (i : M)).target
  · have hp : (chart (i : M)).symm x ∈ (chart (i : M)).source := (chart (i : M)).map_target hx
    have hh := A.tensorEncode_read i u hp
    simpa only [(chart (i : M)).right_inv hx,chartWeight,indicator_of_mem hx] using hh
  · simp only [tensorEncode,bundleLocalize,localize,indicator_of_notMem hx,
      map_zero,chartWeight,zero_pow (by decide : 2 ≠ 0),zero_smul]
lemma tensorPlaneRestore_partition_read (u : ∀ x : M, CovariantTwoTensor x)
    (hu : ∀ p v w, u p v w = u p w v) :
    A.tensorPlaneRestore (fun i x => (A.planeWeight i x)^2 • A.tensorPlaneRead i u x) = u := by
  have heq (i : A.centers) (y : Base) :
      fiberFromThree ((A.chartWeight i y)^2 • A.tensorChartRead i u y) = A.tensorEncode u y i := by
    rw [← A.tensorEncode_read_at i u y]
    exact fiberFromThree_toThree _ (A.tensorEncode_symmetric hu y i)
  have hrestore : A.tensorPlaneRestore
      (fun i x => (A.planeWeight i x)^2 • A.tensorPlaneRead i u x) =
      A.tensorDecode (A.tensorEncode u) := by
    funext p
    apply Finset.sum_congr rfl
    intro i _
    have hf : (fun y => fiberFromThree ((A.planeWeight i (planeCoordinateIsometry y))^2 •
        A.tensorPlaneRead i u (planeCoordinateIsometry y))) = (fun y => A.tensorEncode u y i) := by
      funext y
      simpa only [planeWeight,tensorPlaneRead,Function.comp_apply,
        planeCoordinateIsometry.symm_apply_apply] using heq i y
    change A.bundleRestore A.tensorTriv i _ p = A.bundleRestore A.tensorTriv i _ p
    rw [hf]
  rw [hrestore,A.tensorDecode_encode]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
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
variable (A B : SmoothingAtlas M)
theorem cross_compact_polynomial_coordinate_read (i : A.centers) (j : B.centers) {n : ℕ}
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
                coordinatePolynomialValue P ε (B.jetChartMap j F) t
                  (JetPolynomial.planeCoordinateIsometry (transition (i : M) (j : M) x)) := by
  let e := transition (i : M) (j : M)
  have hei : ContDiffOn ℝ ∞ e.symm e.target := by
    have hs : e.symm = transition (j : M) (i : M) := by
      simp [e,transition,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
    rw [hs]
    exact transition_smooth (j : M) (i : M)
  obtain ⟨U₁,hU₁,hKU₁,hU₁e,T,S,hT,hS,hTe,hST,hTS⟩ :=
    JetPolynomial.compact_coordinate_representatives e (transition_smooth (i : M) (j : M)) hei hK hKe
  obtain ⟨U₂,hU₂,hKU₂,hU₂e,a,ha,hae,_,hrel⟩ := A.cross_compact_jetChartMap_transition B i j hK hKe
  let U := U₁ ∩ U₂
  refine ⟨U,hU₁.inter hU₂,fun x hx => ⟨hKU₁ hx,hKU₂ hx⟩,
    fun x hx => hU₁e hx.1,localizedPolynomialPullback P T S a,
    localizedPolynomialPullback_smooth hP hT hS ha,?_⟩
  intro F hF x hx hw ε t
  have hgerm : (fun y => a y • A.jetChartMap i F y) =ᶠ[𝓝 x]
      (B.jetChartMap j F ∘ T) := by
    filter_upwards [hrel F x hx.2 hw,hU₁.mem_nhds hx.1] with y hy hyU
    change a y • A.jetChartMap i F y = B.jetChartMap j F (T y)
    rw [hTe hyU]
    exact hy.symm
  have hv := localizedPolynomialPullback_eval P hT hS ha hU₁ hST hTS
    (B.jetChartMap_smooth j hF) (A.jetChartMap_smooth i hF) hx.1 hgerm ε t
  simpa only [hTe hx.1] using hv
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
local instance crossRestoredReadFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance crossRestoredReadFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance crossRestoredReadDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance crossRestoredReadDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance crossRestoredReadSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance crossRestoredReadSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A B : SmoothingAtlas M)
theorem cross_compact_restored_polynomial_read (i : A.centers) (j : B.centers) {n : ℕ}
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
                A.tensorChartRead i (B.bundleRestore B.tensorTriv j
                  (fun y => fiberFromThree (coordinatePolynomialValue P ε
                    (B.jetChartMap j F) t (JetPolynomial.planeCoordinateIsometry y)))) x := by
  obtain ⟨U₁,hU₁,hKU₁,hU₁e,Q,hQ,hvalue⟩ :=
    A.cross_compact_polynomial_coordinate_read B i j P hP hK hKe
  obtain ⟨U₂,hU₂,hKU₂,hU₂e,L,hL,hLe⟩ :=
    A.cross_compact_tensorRestoreTransition B i j hK hKe
  refine ⟨U₁ ∩ U₂,hU₁.inter hU₂,fun x hx => ⟨hKU₁ hx,hKU₂ hx⟩,
    fun x hx => hU₁e hx.1,mapTensorPolynomial L Q,
    mapTensorPolynomial_smooth hL hQ,?_⟩
  intro F hF x hx hw ε t
  have hq := hvalue F hF x hx.1 hw ε t
  have hr := A.cross_tensorChartRead_restoreThree B i j
    (fun y => coordinatePolynomialValue P ε (B.jetChartMap j F) t
      (JetPolynomial.planeCoordinateIsometry y)) (hU₁e hx.1)
    (A.outer_one i _ (subset_tsupport (A.weight i) hw))
  calc
    _ = L x (coordinatePolynomialValue Q ε (A.jetChartMap i F) t
        (JetPolynomial.planeCoordinateIsometry x)) :=
      mapTensorPolynomial_eval L Q ε (A.jetChartMap i F) t x
    _ = L x (coordinatePolynomialValue P ε (B.jetChartMap j F) t
        (JetPolynomial.planeCoordinateIsometry (transition (i : M) (j : M) x))) :=
      congrArg (L x) hq
    _ = A.cross_tensorRestoreTransition B i j x
        (coordinatePolynomialValue P ε (B.jetChartMap j F) t
          (JetPolynomial.planeCoordinateIsometry (transition (i : M) (j : M) x))) :=
      congrArg (fun C : PhaseMean.Tensor →L[ℝ] PhaseMean.Tensor => C
        (coordinatePolynomialValue P ε (B.jetChartMap j F) t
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
local instance crossRestoredPolyFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance crossRestoredPolyFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance crossRestoredPolyDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance crossRestoredPolyDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance crossRestoredPolySectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance crossRestoredPolySectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A B : SmoothingAtlas M)
theorem cross_restored_polynomial_representation (i : A.centers) (j : B.centers) {n : ℕ}
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k r, (P k r).SmoothCoeffs univ) :
    ∃ P' : Fin 3 → Fin n → Expression, (∀ k r, (P' k r).SmoothCoeffs univ) ∧
      ∀ (F : M → Space), ContMDiff planeModel spaceModel ∞ F →
        ∀ (x : Base), A.chartWeight i x ≠ 0 → ∀ ε t : ℝ,
          coordinatePolynomialValue P' ε (A.jetChartMap i F) t (JetPolynomial.planeCoordinateIsometry x) =
            A.tensorChartRead i (B.bundleRestore B.tensorTriv j
              (fun y => fiberFromThree (coordinatePolynomialValue P ε
                (B.jetChartMap j F) t (JetPolynomial.planeCoordinateIsometry y)))) x := by
  obtain ⟨U,hU,hKU,hUe,Q,hQ,hread⟩ := A.cross_compact_restored_polynomial_read B i j P hP
    (A.cross_pairSupport_compact B i j) (A.cross_pairSupport_transition B i j)
  obtain ⟨χ,hχ,_,_,hχU,hχone⟩ :=
    CollarVelocity.compact_cutoff (A.cross_pairSupport_compact B i j) hU hKU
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
  by_cases hz : B.outer j ((chart (i : M)).symm x) = 0
  · have hzero := A.cross_tensorChartRead_restore_zero B i j
      (fun y => fiberFromThree (coordinatePolynomialValue P ε (B.jetChartMap j F) t
        (JetPolynomial.planeCoordinateIsometry y))) hxt hz
    by_cases hxU : x ∈ U
    · rw [hread F hF x hxU hw ε t,hzero,smul_zero]
    · have hχx : χ x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hxU (hχU h))
      rw [hχx,zero_smul,hzero]
  · have hxK : x ∈ A.cross_pairSupport B i j := by
      refine ⟨(chart (i : M)).symm x,⟨subset_tsupport _ hw,subset_tsupport _ hz⟩,?_⟩
      exact (chart (i : M)).right_inv hxt
    rw [hχone x hxK,one_smul,hread F hF x (hKU hxK) hw ε t]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base Expression)
open JetPolynomial.Perturbation
local instance crossPolyRepFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance crossPolyRepFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance crossPolyRepDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance crossPolyRepDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance crossPolyRepSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance crossPolyRepSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A B : SmoothingAtlas M)
theorem cross_atlas_polynomial_representation {n : B.centers → ℕ}
    (P : ∀ j : B.centers, Fin 3 → Fin (n j) → Expression)
    (hP : ∀ j k r, (P j k r).SmoothCoeffs univ) (i : A.centers) :
    ∃ Q : Fin 3 → Fin (polynomialFamilyDegree n) → Expression,
      (∀ k r, (Q k r).SmoothCoeffs univ) ∧
      ∀ (F : M → Space), ContMDiff planeModel spaceModel ∞ F →
        ∀ (x : Base), A.chartWeight i x ≠ 0 → ∀ ε : ℝ,
          coordinatePolynomialValue Q ε (A.jetChartMap i F) 0 (JetPolynomial.planeCoordinateIsometry x) =
            A.tensorChartRead i (B.atlasPolynomialValue P ε F) x := by
  classical
  choose Q hQ hvalue using fun j : B.centers =>
    A.cross_restored_polynomial_representation B i j (P j) (hP j)
  refine ⟨sumTensorPolynomials Q,sumTensorPolynomials_smooth hQ,?_⟩
  intro F hF x hx ε
  have hrestore : B.atlasPolynomialValue P ε F =
      ∑ j : B.centers, B.bundleRestore B.tensorTriv j
        (fun y => fiberFromThree (coordinatePolynomialValue (P j) ε (B.jetChartMap j F) 0
          (JetPolynomial.planeCoordinateIsometry y))) := by
    funext p
    simp only [atlasPolynomialValue,tensorPlaneRestore,Finset.sum_apply]
  rw [sumTensorPolynomials_value,hrestore,A.tensorChartRead_sum]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact hvalue j F hF x hx ε 0
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base Expression planeCoordinateIsometry)
open JetPolynomial.Perturbation
local instance polyTransferFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polyTransferFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance polyTransferDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polyTransferDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polyTransferSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polyTransferSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A B : SmoothingAtlas M)
theorem cross_atlas_polynomial_transfer {n : B.centers → ℕ}
    (P : ∀ j : B.centers, Fin 3 → Fin (n j) → Expression)
    (hP : ∀ j k r, (P j k r).SmoothCoeffs univ) :
    ∃ Q : A.centers → Fin 3 → Fin (polynomialFamilyDegree n) → Expression,
      (∀ i k r, (Q i k r).SmoothCoeffs univ) ∧
      ∀ (F : M → Space), ContMDiff planeModel spaceModel ∞ F → ∀ ε : ℝ,
        A.atlasPolynomialMetric Q ε F = B.atlasPolynomialMetric P ε F := by
  classical
  choose R hR hrep using fun i : A.centers => A.cross_atlas_polynomial_representation B P hP i
  let L : A.centers → Base → PhaseMean.Tensor →L[ℝ] PhaseMean.Tensor :=
    fun i x => (A.chartWeight i x)^2 • ContinuousLinearMap.id ℝ PhaseMean.Tensor
  have hL (i : A.centers) : ContDiff ℝ ∞ (L i) := (A.chartWeight_smooth i).pow 2 |>.smul contDiff_const
  let Q := fun i => mapTensorPolynomial (L i) (R i)
  refine ⟨Q,fun i => mapTensorPolynomial_smooth (hL i) (hR i),?_⟩
  intro F hF ε
  have hvalue : A.atlasPolynomialValue Q ε F = B.atlasPolynomialValue P ε F := by
    have heq : (fun i => coordinatePolynomialValue (Q i) ε (A.jetChartMap i F) 0) =
        (fun i x => (A.planeWeight i x)^2 • A.tensorPlaneRead i (B.atlasPolynomialValue P ε F) x) := by
      funext i x
      let y := planeCoordinateIsometry.symm x
      have hxy : planeCoordinateIsometry y = x := planeCoordinateIsometry.apply_symm_apply x
      rw [← hxy,mapTensorPolynomial_eval]
      change (A.chartWeight i y)^2 • coordinatePolynomialValue (R i) ε (A.jetChartMap i F) 0
          (planeCoordinateIsometry y) =
        (A.planeWeight i (planeCoordinateIsometry y))^2 •
          A.tensorPlaneRead i (B.atlasPolynomialValue P ε F) (planeCoordinateIsometry y)
      simp only [planeWeight,tensorPlaneRead,Function.comp_apply,planeCoordinateIsometry.symm_apply_apply]
      by_cases hy : A.chartWeight i y = 0
      · simp only [hy,zero_pow (by decide : 2 ≠ 0),zero_smul]
      · rw [hrep i F hF y hy ε]
    change A.tensorPlaneRestore _ = B.atlasPolynomialValue P ε F
    rw [heq,A.tensorPlaneRestore_partition_read _ (B.atlasPolynomialValue_symmetric P ε F)]
  exact congrArg (fun T => inducedTensor F+T) hvalue
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PrimitiveRealization WeightedEstimates
local instance independentMeanFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance independentMeanFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance independentMeanDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance independentMeanDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance independentMeanSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance independentMeanSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem polynomial_mean_approximation_in_atlas (data : MetricGoodPhaseData g F)
    (B : SmoothingAtlas M) {n : B.centers → ℕ}
    (Pol : ∀ i : B.centers, Fin 3 → Fin (n i) → Expression)
    (hPol : ∀ i k l, (Pol i k l).SmoothCoeffs univ)
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (R N : ℕ) (σmax : ℝ) (hσmax : 0 < σmax) :
    ∃ (b u η L C : ℝ) (P : ℕ → ℝ), 0 ≤ b ∧ b < 1/16 ∧ b < σmax ∧ 0 < u ∧
      0 < η ∧ η ≤ 1 ∧ 0 ≤ L ∧ 0 ≤ C ∧ (∀ m, 0 ≤ P m) ∧
    ∀ z : ℝ, 0 < z → z < η → ∃ G : M → Space,
      ContMDiff planeModel spaceModel ∞ G ∧
      B.WeightedBound 1 3 (L*z^u) (G-F) ∧
      (∀ m, B.ShiftedBound 2 m (z^b) (P m) G) ∧
      B.TensorWeightedBound 1 R (C*z^N) (B.atlasPolynomialMetric Pol z G-g.inner) := by
  obtain ⟨Q,hQ,hrep⟩ := data.A.cross_atlas_polynomial_transfer B Pol hPol
  obtain ⟨b,u,η,L,C,P,hb,hb16,hbσ,hu,hη,hη1,hL,hC,hP,hfamily⟩ :=
    data.polynomial_mean_approximation Q hQ hF hmetric R N σmax hσmax
  obtain ⟨Dv,hDv,hv⟩ := data.A.weightedBound_change_atlas (V := Space) B 3
  obtain ⟨Dt,hDt,ht⟩ := data.A.tensorWeightedBound_change_atlas B R
  choose Ds hDs hs using fun m : ℕ => data.A.shiftedBound_change_atlas (V := Space) B 2 m
  refine ⟨b,u,η,Dv*L,Dt*C,(fun m => Ds m*P m),hb,hb16,hbσ,hu,hη,hη1,
    mul_nonneg hDv hL,mul_nonneg hDt hC,fun m => mul_nonneg (hDs m) (hP m),?_⟩
  intro z hz hzη
  obtain ⟨G,hG,hclose,hshift,herror⟩ := hfamily z hz hzη
  have hz1 := hzη.le.trans hη1
  have hbz : 0 < z^b := Real.rpow_pos_of_pos hz _
  have hbz1 : z^b ≤ 1 := Real.rpow_le_one hz.le hz1 hb
  have herr : data.A.TensorWeightedBound 1 R (C*z^N)
      (B.atlasPolynomialMetric Pol z G-g.inner) := by
    rw [← hrep G hG z]
    exact herror
  refine ⟨G,hG,?_,?_,?_⟩
  · have hh := hv (G-F) 1 (L*z^u) zero_lt_one le_rfl
      (mul_nonneg hL (Real.rpow_nonneg hz.le _)) (hG.sub hF) hclose
    simpa only [mul_assoc] using hh
  · intro m
    exact hs m G (z^b) (P m) hbz hbz1 (hP m) hG (hshift m)
  · have hh := ht _ 1 (C*z^N) zero_lt_one le_rfl
      (mul_nonneg hC (pow_nonneg hz.le _))
      ((B.atlasPolynomialMetric_smooth hPol hG z).sub_section g.contMDiff) herr
    simpa only [mul_assoc] using hh
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes RealModes PhaseGeometry JetPolynomial JetPolynomial.Perturbation
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem independent_primitive_atlas_normal_margin (data : MetricGoodPhaseData g F) (B : SmoothingAtlas M)
    (houter : ∀ i x, x ∈ tsupport (B.weight i) → B.outer i =ᶠ[𝓝 x] (fun _ => 1))
    (hF : ContMDiff planeModel spaceModel ∞ F) (i : B.centers) {c : ℝ} (hc : 0 < c) :
    ∃ ρ c₀ : ℝ, 0 < ρ ∧ 0 < c₀ ∧
      ∀ (G V : M → Space), ContMDiff planeModel spaceModel ∞ G →
        ContMDiff planeModel spaceModel ∞ V →
      (∀ p, Function.Injective (mfderiv planeModel spaceModel V p)) →
      ∀ b : ℝ, 0 ≤ b → b < ρ → B.WeightedBound 1 2 b (G-F) →
      (∀ p ∈ tsupport (B.weight i),
        c < ‖realSecondTensor (spaceCoordinates ∘ B.vectorPlaneRead i V)
          (planeCoordinateIsometry (chart (i : M) p))‖) →
      (∀ p ∉ tsupport (B.weight i), V =ᶠ[𝓝 p] G) →
      ∀ j x, x ∈ (modeSupport (data.A.chartWeightCompact j) : Set SmallModes.Base) →
        c₀ < ‖realSecondTensor (spaceCoordinates ∘ data.A.vectorPlaneRead j V) x‖ := by
  classical
  obtain ⟨ρ,ce,hρ,hce,hextbound⟩ := data.uniform_secondForm_C2_margin hF
  let K (j : data.A.centers) := tsupport (data.A.weight j) ∩ tsupport (B.weight i)
  have hK (j : data.A.centers) : IsCompact (K j) :=
    ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact
  have hKs (j : data.A.centers) : K j ⊆ (coordinateChart (i : M)).source := by
    intro p hp
    simpa only [coordinateChart_source,chart_source] using B.weight_support i hp.2
  have hKt (j : data.A.centers) : K j ⊆ (coordinateChart (j : M)).source := by
    intro p hp
    simpa only [coordinateChart_source,chart_source] using data.A.weight_support j hp.1
  choose C hC hcompare using fun j => compact_overlap_secondTensor_bound (hK j)
    (j : M) (i : M) (hKs j) (hKt j)
  let C₀ := 1+∑ j, C j
  have hsum : 0 ≤ ∑ j, C j := Finset.sum_nonneg (fun j _ => (hC j).le)
  have hC₀ : 0 < C₀ := by
    change 0 < 1+∑ j, C j
    linarith
  have hCC (j : data.A.centers) : C j ≤ C₀ := by
    have hh := Finset.single_le_sum (fun k _ => (hC k).le) (Finset.mem_univ j)
    change C j ≤ 1+∑ j, C j
    linarith
  obtain ⟨D,hD,hchange⟩ := B.weightedBound_change_atlas (V := Space) data.A 2
  have hDp : 0 < D+1 := by positivity
  refine ⟨ρ/(D+1),min ce (c/C₀),div_pos hρ hDp,lt_min hce (div_pos hc hC₀),?_⟩
  intro G V hG hV hI b hb hbρ hclose hlocal hexterior j x hx
  have hDb : D*b < ρ := by
    have hh := (lt_div_iff₀ hDp).mp hbρ
    nlinarith
  have hcloseA := hchange (G-F) 1 b zero_lt_one le_rfl hb (hG.sub hF) hclose
  obtain ⟨y,⟨p,hp,rfl⟩,rfl⟩ := hx
  have hpoint (k : M) :
      coordinateChart (k : M) p = planeCoordinateIsometry (chart (k : M) p) := by
    rw [planeCoordinateIsometry_chart]
    rfl
  by_cases hpi : p ∈ tsupport (B.weight i)
  · have hxi : coordinateChart (j : M) p ∈ coordinateDomain (j : M) := by
      rw [← coordinateChart_target]
      exact (coordinateChart (j : M)).map_source (by
        simpa only [coordinateChart_source,chart_source] using data.A.weight_support j hp)
    have hcmp := hcompare j V hV p ⟨hp,hpi⟩
      (coordinateMap_injective_of_immersion hV hI (j : M) hxi)
    have hei := (realSecondTensor_eventuallyEq
      (B.vectorPlaneRead_eventually_coordinateMap V i (houter i) hpi)).eq_of_nhds
    have hej := (realSecondTensor_eventuallyEq
      (data.A.vectorPlaneRead_eventually_coordinateMap V j (data.outer_locally_one j) hp)).eq_of_nhds
    rw [hpoint i,hpoint j,← hei,← hej] at hcmp
    have hnorm := (hlocal p hpi).trans_le (hcmp.trans
      (mul_le_mul_of_nonneg_right (hCC j) (norm_nonneg _)))
    exact (min_le_right _ _).trans_lt ((div_lt_iff₀ hC₀).mpr (by
      simpa only [mul_comm] using hnorm))
  · have he := data.A.planeRead_eventuallyEq_on_weight (hexterior p hpi) j hp
      (data.outer_locally_one j)
    rw [(realSecondTensor_eventuallyEq he).eq_of_nhds]
    exact (min_le_left _ _).trans_lt (hextbound G hG (D*b) (mul_nonneg hD hb) hDb hcloseA j _
      ⟨chart (j : M) p,⟨p,hp,rfl⟩,rfl⟩)
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation LocalPeriodicExpansion CovarianceCorrector WeightedEstimates
local instance independentProfiledPhaseFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance independentProfiledPhaseFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance independentProfiledPhaseDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance independentProfiledPhaseDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance independentProfiledPhaseSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance independentProfiledPhaseSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
open PrimitiveRealization
variable {g : SmoothMetric M} {F : M → Space}
theorem independent_profiled_phase_primitive_realization (data : MetricGoodPhaseData g F) (A₀ : SmoothingAtlas M)
    (houter : ∀ i x, x ∈ tsupport (A₀.weight i) → A₀.outer i =ᶠ[𝓝 x] (fun _ => 1))
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : A₀.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (A₀.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    {a : JetPolynomial.Base → ℝ} (ha : ContDiff ℝ ∞ a) (hamp : l.HasSpatialAmplitude a)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (hFQ : MapsTo (lowJet (A₀.jetChartMap i F ∘ e.symm)) S Q)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (A₀.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (hv : ∀ J ∈ O, lowJetPosition J ∉ K → ∀ t, l.velocity (J,t) = SurfaceVelocityFamily.normal J)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    :
    ∃ c cB V₀ : ℝ, 0 < c ∧ 0 < cB ∧ 0 ≤ V₀ ∧ ∀ R N : ℕ,
    ∃ lp : ℕ, ∃ (b u η L C Cv Dp : ℝ) (P : ℕ → ℝ), 0 ≤ b ∧ b < 1/16 ∧ 0 < u ∧
      0 < η ∧ η ≤ 1 ∧ 0 ≤ L ∧ 0 ≤ C ∧ 0 ≤ Cv ∧ 0 ≤ Dp ∧
      b < 1/(1+(lp : ℝ)) ∧ (∀ m, 0 ≤ P m) ∧
      ∀ z : ℝ, 0 < z → z < η → ∃ G V : M → Space,
        ContMDiff planeModel spaceModel ∞ G ∧ ContMDiff planeModel spaceModel ∞ V ∧
        A₀.WeightedBound 1 3 (L*z^u) (G-F) ∧
        (∀ m, A₀.ShiftedBound 2 m (z^b) (P m) G) ∧
        A₀.WeightedBound z R Cv V ∧
        A₀.WeightedBound 1 0 V₀ V ∧
        A₀.ShiftedBound 2 R z (Cv/z^2) V ∧
        A₀.TensorWeightedBound 1 R (C*z^N)
          (inducedTensor V-(g.inner+A₀.bundleRestore A₀.tensorTriv i
            (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![a q^2,0,0]) y)))) ∧
        (∀ p, Function.Injective (mfderiv planeModel spaceModel V p)) ∧
        (∀ p, ∃ v w : SmallModes.Base,
          RealModes.realSecondForm (coordinateMap V p) v w (coordinateCenter p) ≠ 0) ∧
        (∀ j x, x ∈ (modeSupport (data.A.chartWeightCompact j) : Set SmallModes.Base) →
          cB < ‖RealModes.realSecondTensor (spaceCoordinates ∘ data.A.vectorPlaneRead j V) x‖) ∧
        (∀ p ∈ (S : Set JetPolynomial.Base) ∩ e.target,
          let H := SurfaceVelocityFamily.Loop.primitiveNormalTriple (A₀.vectorChartRead i V ∘ e.symm) p
          NormalFrame.gramDet (H 0) (H 1) ≠ 0 ∧
            c < ‖RealModes.realNormalPart (H 0) (H 1) (H 2)‖) ∧
        (∀ p ∉ tsupport (A₀.weight i), V =ᶠ[𝓝 p] G) ∧
        (∀ p ∉ A₀.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G) ∧
        ∃ hGs : ContMDiff planeModel spaceModel ∞ G,
        ∃ hGO : MapsTo (lowJet (A₀.jetChartMap i G ∘ e.symm)) S O,
          ∀ p ∈ (S : Set JetPolynomial.Base) ∩ e.target,
            let geom := l.geometry (A₀.jetChartMap i G ∘ e.symm)
              ((A₀.jetChartMap_smooth i hGs).comp hi) hGO
            let t : Period := ((ℓ p/z : ℝ) : Period)
            ‖SurfaceVelocityFamily.Loop.primitiveJetProfile
                (A₀.vectorChartRead i V ∘ e.symm) z p-
              ![geom.longitudinal.val p t,geom.Y p,geom.C p,
                (geom.longitudinal.slow (coordinateVector 1)).val p t,geom.V.angle.val p t]‖ ≤
              Dp*z/(z^b)^lp := by
  obtain ⟨ρ,Q',hρ,hQ',hQ'O,hnear⟩ := A₀.nonlinear_lowJet_neighborhood_of_C2 i hF hi
    S.isOpen hSc hQ O.isOpen hQO hFQ
  obtain ⟨ε,c,hε,hc,hnallOrders⟩ := l.all_orders_primitive_normal_geometry (S := S)
    hQ' hQ'O ℓ hℓx hℓy
  obtain ⟨Dt,hDt,htransport⟩ := A₀.phase_normal_margin i e he hi hcover
  have hcLocal : 0 < c/Dt := div_pos hc hDt
  obtain ⟨ρg,hρg,hgeometry⟩ := data.independent_supported_patch_geometry A₀ houter hF i
  obtain ⟨ρB,cB,hρB,hcB,hmargin⟩ := data.independent_primitive_atlas_normal_margin A₀ houter hF i hcLocal
  obtain ⟨V₀,hV₀,hF₀⟩ := A₀.exists_shifted_bound 2 0 hF
  refine ⟨c,cB,V₀+1,hc,hcB,by positivity,?_⟩
  intro R N
  obtain ⟨Pol,hPol,lm,hconstruct⟩ := A₀.supported_phase_primitive_metric i e he hi hχ hχc hχs
    l ha hamp S hTS hQ' hQ'O (N+(R+2)) ℓ hℓx hℓy
  obtain ⟨ln,hnb⟩ := hnallOrders (N+(R+2))
  obtain ⟨lp,hpb⟩ := l.uniform_primitive_five_profiles (S := S) hQ' hQ'O
    (N+(R+2)) ℓ hℓx hℓy
  let loss := max (max lm ln) lp
  have hcap : 0 < 1/(1+(loss : ℝ)) := by positivity
  have hPol' := cutoffTensorPolynomial_smooth hχ (tensorPolynomialCoordinatePullback_smooth hPol he hi)
  obtain ⟨b,u,η,L,C,P,hb,hb16,hbl,hu,hη,hη1,hL,hC,hP,hmean⟩ :=
    data.polynomial_mean_approximation_in_atlas A₀ (A₀.primitiveAtlasPolynomial i
      (cutoffTensorPolynomial χ (tensorPolynomialCoordinatePullback Pol e e.symm)))
      (A₀.primitiveAtlasPolynomial_smooth i hPol') hF hmetric (R+2) (N+(R+2))
      (1/(1+(loss : ℝ))) hcap
  have hblm : b < 1/(1+(lm : ℝ)) := hbl.trans_le
    (one_div_le_one_div_of_le (by positivity)
      (by dsimp [loss]; exact_mod_cast Nat.add_le_add_left ((Nat.le_max_left lm ln).trans (Nat.le_max_left _ _)) 1))
  have hbln : b < 1/(1+(ln : ℝ)) := hbl.trans_le
    (one_div_le_one_div_of_le (by positivity)
      (by dsimp [loss]; exact_mod_cast Nat.add_le_add_left ((Nat.le_max_right lm ln).trans (Nat.le_max_left _ _)) 1))
  have hblp : b < 1/(1+(lp : ℝ)) := hbl.trans_le
    (one_div_le_one_div_of_le (by positivity)
      (by dsimp [loss]; exact_mod_cast Nat.add_le_add_left (Nat.le_max_right (max lm ln) lp) 1))
  obtain ⟨η₀,hη₀,_,hsmall⟩ := ExactCorrection.positive_power_threshold L u ρ hu hρ
  obtain ⟨ηg,hηg,_,hgsmall⟩ := ExactCorrection.positive_power_threshold L u ρg hu hρg
  obtain ⟨ηB,hηB,_,hBsmall⟩ := ExactCorrection.positive_power_threshold L u ρB hu hρB
  obtain ⟨_,B,_,hB,hprofiles⟩ := A₀.nonlinear_jet_profiles i hi S.isOpen hSc P hP
  obtain ⟨Dmap,D,hDmap,hD,hprimitive⟩ := hconstruct (R+2) (B ((R+2)+(2*(N+(R+2)+1)+1))) (hB _)
  obtain ⟨Dn,_,hnormal⟩ := hnb (B ((2*(N+(R+2))+2)+2)) (hB _)
  obtain ⟨Dp,hDp,hprofile⟩ := hpb (B ((2*(N+(R+2))+2)+2)) (hB _)
  obtain ⟨ηn,hηn,_,hnsmall⟩ := primitive_normal_threshold hb hbln hε Dn
  obtain ⟨ηs,hηs,_,hslowzero⟩ := ExactCorrection.positive_power_threshold L u (1/2) hu (by norm_num)
  obtain ⟨ηv,hηv,_,hinczero⟩ := primitive_normal_threshold hb hblm (by norm_num : (0:ℝ) < 1/2) Dmap
  let ηold := min η (min η₀ (min ηn (min ηg ηB)))
  have hηold : 0 < ηold := lt_min hη (lt_min hη₀ (lt_min hηn (lt_min hηg hηB)))
  refine ⟨lp,b,u,min ηold (min ηs ηv),L,C+D,P 0+P R+Dmap,Dp,P,hb,hb16,hu,
    lt_min hηold (lt_min hηs hηv),
    (min_le_left _ _).trans ((min_le_left _ _).trans hη1),hL,add_nonneg hC hD,
    add_nonneg (add_nonneg (hP 0) (hP R)) hDmap,hDp,hblp,hP,?_⟩
  intro z hz hznew
  have hzη : z < ηold := hznew.trans_le (min_le_left _ _)
  have hzs0 : z < ηs := hznew.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hzv0 : z < ηv := hznew.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hzη' : z < η := hzη.trans_le (min_le_left _ _)
  have hz1 : z ≤ 1 := hzη'.le.trans hη1
  have hs : 0 < z^b := Real.rpow_pos_of_pos hz _
  have hs1 : z^b ≤ 1 := Real.rpow_le_one hz.le hz1 hb
  have hzs : z ≤ z^b := by
    have hb1 : b ≤ 1 := by linarith
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hz hz1 hb1
  obtain ⟨G,hG,hclose,hmap,hmean⟩ := hmean z hz hzη'
  have hGQ : MapsTo (lowJet (A₀.jetChartMap i G ∘ e.symm)) S Q' :=
    hnear G hG (fun j => ((hclose j).mono_order (by omega)).mono_const
      (hsmall z hz (hzη.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le)
  have hGv : ∀ p ∈ S, p ∉ K → ∀ t,
      l.velocity (lowJet (A₀.jetChartMap i G ∘ e.symm) p,t) =
        SurfaceVelocityFamily.normal (lowJet (A₀.jetChartMap i G ∘ e.symm) p) := by
    intro p hp hpK t
    exact hv _ (hQ'O (hGQ hp)) (by simpa only [lowJetPosition_lowJet] using hpK) t
  obtain ⟨U,hzero,hUs,hrep,hinit,hVs,herror⟩ := hprimitive G hG hGQ K hK hKS hKA hone hGv
  let V := A₀.phaseAtlasAnsatz i G e χ U ℓ (N+(R+2)+1) z
  have hjet := (hprofiles G hG ⟨z^b,hs.le⟩ hs hs1 hmap).2 ((R+2)+(2*(N+(R+2)+1)+1))
  have hsolved : A₀.TensorWeightedBound z (R+2) (C*z^(N+(R+2)))
      (A₀.atlasPolynomialMetric (A₀.primitiveAtlasPolynomial i
        (cutoffTensorPolynomial χ (tensorPolynomialCoordinatePullback Pol e e.symm))) z G-g.inner) :=
    fun j => (hmean j).shrink_scale hz.le hz1
  have herr := (herror (z^b) z hz hzs hs1 hjet).2 g.inner g.contMDiff (C*z^(N+(R+2))) hsolved
  have htot : 0 ≤ C*z^(N+(R+2))+D*z^(N+(R+2)+1)/(z^b)^lm := by positivity
  have hfinal := A₀.tensorWeightedBound_unscaled hz hz1 htot herr
  have hincrement := (herror (z^b) z hz hzs hs1 hjet).1
  have hsmallinc : Dmap*z/(z^b)^lm ≤ Dmap := by
    apply (div_le_iff₀ (pow_pos hs _)).mpr
    exact mul_le_mul_of_nonneg_left (slow_power_dominates_fast hz hz1 hb hblm) hDmap
  have hGweighted := A₀.weighted_of_shifted_two hz.le hzs hs1 (hmap R)
  have hincweighted : A₀.WeightedBound z R Dmap (V-G) :=
    fun j => ((hincrement j).mono_order (by omega)).mono_const hsmallinc
  have hVweighted := A₀.weightedBound_add hG ((hVs z).sub hG) hz.le hGweighted hincweighted
  have hvadd : G+(V-G) = V := by abel
  change A₀.WeightedBound z R (P R+Dmap) (G+(V-G)) at hVweighted
  rw [hvadd] at hVweighted
  have hVweighted' : A₀.WeightedBound z R (P 0+P R+Dmap) V :=
    fun j => (hVweighted j).mono_const (by linarith [hP 0])
  have hshift := A₀.weighted_to_shifted (q := 2) (m := R) hz hz1
    (show 0 ≤ Dmap*z/(z^b)^lm by positivity)
    (show A₀.WeightedBound z (2+R) (Dmap*z/(z^b)^lm) (V-G) from by
      simpa only [V,Nat.add_comm R 2] using hincrement)
  have hshift' : A₀.ShiftedBound 2 R z (Dmap/z^2) (V-G) := by
    intro j k hk x
    exact (hshift j k hk x).trans (div_le_div_of_nonneg_right hsmallinc (sq_nonneg z))
  have hvmap := A₀.shifted_map_recurrence hG ((hVs z).sub hG)
    (hmap 0) (hmap R) hshift' hs hz.le hzs (hP 0) (hP R)
  change A₀.ShiftedBound 2 R z (P 0+(z/(z^b))*P R+Dmap/z^2) (G+(V-G)) at hvmap
  rw [hvadd] at hvmap
  have hvmap' : A₀.ShiftedBound 2 R z ((P 0+P R+Dmap)/z^2) V := by
    intro j k hk x
    exact (hvmap j k hk x).trans (primitive_shifted_budget hz hz1 hzs (hP 0) (hP R) hDmap)
  have hnall : ∀ p ∈ (S : Set JetPolynomial.Base) ∩ e.target,
      let H := SurfaceVelocityFamily.Loop.primitiveNormalTriple (A₀.vectorChartRead i V ∘ e.symm) p
      NormalFrame.gramDet (H 0) (H 1) ≠ 0 ∧ c < ‖RealModes.realNormalPart (H 0) (H 1) (H 2)‖ := by
    intro p hp
    have heq := A₀.phaseAtlasAnsatz_normalTriple i G e hi hχs U hK hKA hzero hone ℓ
      (N+(R+2)+1) z hp.2
    change NormalFrame.gramDet _ _ ≠ 0 ∧ c < ‖_‖
    rw [show SurfaceVelocityFamily.Loop.primitiveNormalTriple (A₀.vectorChartRead i V ∘ e.symm) p =
      SurfaceVelocityFamily.Loop.primitiveNormalTriple
        (finiteAnsatz (A₀.vectorChartRead i G ∘ e.symm) U ℓ (N+(R+2)+1) z) p from heq]
    have hh := hnormal (A₀.jetChartMap i G ∘ e.symm) ((A₀.jetChartMap_smooth i hG).comp hi)
      hGQ (z^b) z hz hzs hs1
      ((hprofiles G hG ⟨z^b,hs.le⟩ hs hs1 hmap).2 ((2*(N+(R+2))+2)+2))
      (hnsmall z hz (hzη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      U hUs hrep hinit p hp.1
    have heuc : (fun q => JetVelocityCoordinates.toEuclidean ((A₀.jetChartMap i G ∘ e.symm) q)) =
      A₀.vectorChartRead i G ∘ e.symm := by
      funext q
      exact spaceCoordinates.symm_apply_apply _
    rw [heuc] at hh
    exact hh
  have hext : ∀ p ∉ tsupport (A₀.weight i), V =ᶠ[𝓝 p] G := by
    intro p hp
    exact A₀.phaseAtlasAnsatz_eventuallyEq i G e hi hχs U hK hKA hzero ℓ (N+(R+2)+1) z hp
  have hextK : ∀ p ∉ A₀.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G := by
    intro p hp
    exact A₀.phaseAtlasAnsatz_eventuallyEq_precise i G e hi hχs U hK hzero ℓ
      (N+(R+2)+1) z hp
  have hlocal : ∀ p ∈ tsupport (A₀.weight i),
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A₀.vectorPlaneRead i V)
        (planeCoordinateIsometry (chart (i : M) p))) ∧
      c/Dt < ‖RealModes.realSecondTensor (spaceCoordinates ∘ A₀.vectorPlaneRead i V)
        (planeCoordinateIsometry (chart (i : M) p))‖ := by
    intro p hp
    have hx : chart (i : M) p ∈ (A₀.chartWeightCompact i : Set JetPolynomial.Base) := ⟨p,hp,rfl⟩
    exact htransport V (hVs z) _ hx c hc
      (hnall _ ⟨hTS (hcover hx),e.map_source (hcover hx)⟩)
  have hglobal := hgeometry G V hG (hVs z) (L*z^u) (by positivity)
    (hgsmall z hz (hzη.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
    (fun j => (hclose j).mono_order (by omega))
    (fun p hp => ⟨(hlocal p hp).1,norm_pos_iff.mp (hcLocal.trans (hlocal p hp).2)⟩) hext
  have hBglobal := hmargin G V hG (hVs z) hglobal.1 (L*z^u) (by positivity)
    (hBsmall z hz (hzη.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
    (fun j => (hclose j).mono_order (by omega)) (fun p hp => (hlocal p hp).2) hext
  have hFzero : A₀.WeightedBound 1 0 V₀ F := by
    intro j k hk x hx
    have hk0 : k = 0 := by omega
    subst k
    simpa only [one_pow,one_mul,iteratedFDerivWithin_univ] using hF₀ j 0 (by omega) x
  have hslow0 : A₀.WeightedBound 1 0 (1/2) (G-F) := fun j =>
    ((hclose j).mono_order (Nat.zero_le _)).mono_const (hslowzero z hz hzs0).le
  have hinc0 : A₀.WeightedBound 1 0 (1/2) (V-G) := by
    intro j k hk x hx
    have hk0 : k = 0 := by omega
    subst k
    have hh := hincrement j 0 (by omega) x hx
    simp only [pow_zero,one_mul] at hh ⊢
    exact hh.trans (hinczero z hz hzv0).le
  have hsum0 := A₀.weightedBound_add hF (hG.sub hF) zero_le_one hFzero hslow0
  have hsum1 := A₀.weightedBound_add (hF.add (hG.sub hF)) ((hVs z).sub hG)
    zero_le_one hsum0 hinc0
  have hVzero : A₀.WeightedBound 1 0 (V₀+1) V := by
    change A₀.WeightedBound 1 0 (V₀+1/2+1/2) (F+(G-F)+(V-G)) at hsum1
    have hsumid : F+(G-F)+(V-G) = V := by abel
    rw [hsumid] at hsum1
    convert hsum1 using 1; ring
  refine ⟨G,V,hG,hVs z,hclose,hmap,hVweighted',hVzero,hvmap',?_,hglobal.1,hglobal.2,hBglobal,hnall,hext,hextK,?_⟩
  · intro j
    apply ((hfinal j).mono_order (by omega)).mono_const
    have hlead : C*z^(N+(R+2))/z^(R+2) = C*z^N := by
      rw [pow_add,← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero _ hz.ne')]
    rw [add_div,hlead]
    have htail := mul_le_mul_of_nonneg_left
      (primitive_tail_power_bound (N := N) (R := R+2) hz hz1 hb hblm) hD
    have heq : D*z^(N+(R+2)+1)/(z^b)^lm/z^(R+2) = D*(z^(N+(R+2)+1)/(z^b)^lm/z^(R+2)) := by ring
    rw [heq]
    calc
      C*z^N+D*(z^(N+(R+2)+1)/(z^b)^lm/z^(R+2)) ≤ C*z^N+D*z^N := add_le_add le_rfl htail
      _ = (C+D)*z^N := by ring
  · refine ⟨hG,fun p hp => hQ'O (hGQ hp),?_⟩
    intro p hp
    change ‖SurfaceVelocityFamily.Loop.primitiveJetProfile
      (A₀.vectorChartRead i V ∘ e.symm) z p - _‖ ≤ _
    rw [show SurfaceVelocityFamily.Loop.primitiveJetProfile
        (A₀.vectorChartRead i V ∘ e.symm) z p =
        SurfaceVelocityFamily.Loop.primitiveJetProfile
          (finiteAnsatz (A₀.vectorChartRead i G ∘ e.symm) U ℓ (N+(R+2)+1) z) z p from
      A₀.phaseAtlasAnsatz_jetProfile i G e hi hχs U hK hKA hzero hone ℓ
        (N+(R+2)+1) z hp.2]
    have hh := hprofile (A₀.jetChartMap i G ∘ e.symm)
      ((A₀.jetChartMap_smooth i hG).comp hi) hGQ (z^b) z hz hzs hs1
      ((hprofiles G hG ⟨z^b,hs.le⟩ hs hs1 hmap).2 ((2*(N+(R+2))+2)+2))
      U hUs hrep hinit p hp.1
    have heuc : (fun q => JetVelocityCoordinates.toEuclidean ((A₀.jetChartMap i G ∘ e.symm) q)) =
        A₀.vectorChartRead i G ∘ e.symm := by
      funext q
      exact spaceCoordinates.symm_apply_apply _
    rw [heuc] at hh
    exact hh
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes PrimitiveRealization CovarianceCorrector
local instance independentProfiledFamilyFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance independentProfiledFamilyFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance independentProfiledFamilyDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance independentProfiledFamilyDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance independentProfiledFamilySectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance independentProfiledFamilySectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem independent_profiled_phase_primitive_fast_family (data : MetricGoodPhaseData g F) (A₀ : SmoothingAtlas M)
    (houter : ∀ i x, x ∈ tsupport (A₀.weight i) → A₀.outer i =ᶠ[𝓝 x] (fun _ => 1))
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : A₀.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (A₀.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    {a : JetPolynomial.Base → ℝ} (ha : ContDiff ℝ ∞ a) (hamp : l.HasSpatialAmplitude a)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (hFQ : MapsTo (lowJet (A₀.jetChartMap i F ∘ e.symm)) S Q)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (A₀.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (hv : ∀ J ∈ O, lowJetPosition J ∉ K → ∀ t, l.velocity (J,t) = SurfaceVelocityFamily.normal J)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + A₀.bundleRestore A₀.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![a q^2,0,0]) y))) :
    ∃ V₀ R₁ c₁ c₂ : ℝ, 0 ≤ V₀ ∧ 0 < R₁ ∧ 0 < c₁ ∧ 0 < c₂ ∧ ∀ ε : ℝ, 0 < ε →
      data.A.GeometricFastFamilyWithProperty h R₁ c₁ c₂ V₀
        (A₀.PhasePrimitiveProfileNear F i e hi l S ℓ K ε) := by
  obtain ⟨ρ,R₁,c₁,hρ,hR₁,hc₁,hjet⟩ := data.A.metric_firstJet_margin h
  obtain ⟨c,c₂,V₀,hc,hc₂,hV₀,hfamilies⟩ := data.independent_profiled_phase_primitive_realization
    A₀ houter hF hmetric i e he hi hχ hχc hχs hcover l ha hamp S hSc hTS
    hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy
  obtain ⟨D₀,hD₀,hd₀⟩ := A₀.weightedBound_change_atlas (V := Space) data.A 0
  obtain ⟨Dw,hDw,hdw⟩ := A₀.weightedBound_change_atlas (V := Space) data.A 442
  obtain ⟨Ds,hDs,hds⟩ := A₀.shiftedBound_change_atlas (V := Space) data.A 2 440
  obtain ⟨Dt,hDt,hdt⟩ := A₀.tensorWeightedBound_change_atlas data.A 440
  refine ⟨D₀*V₀,R₁,c₁,c₂,mul_nonneg hD₀ hV₀,hR₁,hc₁,hc₂,?_⟩
  intro ε hε N
  obtain ⟨lp,b,u,η,L,C,Cv,Dp,P,hb,_,hu,hη,hη1,hL,hC,hCv,_,hblp,hP,hfamily⟩ :=
    hfamilies 442 (N+1)
  obtain ⟨η₀,hη₀,_,hsmall⟩ := ExactCorrection.positive_power_threshold (Dt*C) (N+1) ρ
    (by positivity) hρ
  obtain ⟨ηs,hηs,_,hslow⟩ := ExactCorrection.positive_power_threshold L u ε hu hε
  obtain ⟨ηp,hηp,_,hprofile⟩ := primitive_normal_threshold hb hblp hε Dp
  refine ⟨min η (min η₀ (min ηs ηp)),Dt*C,(Dw+Ds)*Cv,
    lt_min hη (lt_min hη₀ (lt_min hηs hηp)),mul_nonneg hDt hC,mul_nonneg (add_nonneg hDw hDs) hCv,?_⟩
  intro z hz hzη
  have hzbase := hzη.trans_le (min_le_left _ _)
  have hzother := hzη.trans_le (min_le_right _ _)
  have hzmetric := hzother.trans_le (min_le_left _ _)
  have hzprofiles := hzother.trans_le (min_le_right _ _)
  have hzslow := hzprofiles.trans_le (min_le_left _ _)
  have hzprofile := hzprofiles.trans_le (min_le_right _ _)
  obtain ⟨G,V,hG,hV,hclose,hmap,hweighted,hzeroV,hshift,herror,hI,hB,hBmargin,hN,hext,hextK,hGs,hGO,hprof⟩ :=
    hfamily z hz hzbase
  have herr₀ : A₀.TensorWeightedBound 1 440 (C*z^(N+1)) (inducedTensor V-h.inner) := by
    rw [htarget]
    exact fun j => (herror j).mono_order (by omega)
  have hz1 := hzbase.le.trans hη1
  have herr : data.A.TensorWeightedBound 1 440 ((Dt*C)*z^(N+1)) (inducedTensor V-h.inner) := by
    have hh := hdt _ 1 (C*z^(N+1)) zero_lt_one le_rfl (by positivity)
      ((A₀.inducedTensor_smooth hV).sub_section h.contMDiff) herr₀
    simpa only [mul_assoc] using hh
  have hexp : (N : ℝ)+1 = ((N+1 : ℕ) : ℝ) := by norm_num
  have hjet' := hjet V hV ((Dt*C)*z^(N+1)) (by positivity)
    (by simpa only [hexp,Real.rpow_natCast] using hsmall z hz hzmetric)
    (fun j => (herr j).mono_order (by omega))
  have hzeroA := hd₀ V 1 V₀ zero_lt_one le_rfl hV₀ hV hzeroV
  have hwA : data.A.WeightedBound z 442 ((Dw+Ds)*Cv) V := by
    have hh := hdw V z Cv hz hz1 hCv hV hweighted
    exact fun j => (hh j).mono_const (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hDs) hCv)
  have hsA : data.A.ShiftedBound 2 440 z (((Dw+Ds)*Cv)/z^2) V := by
    have hh := hds V z (Cv/z^2) hz hz1 (by positivity) hV
      (fun j k hk x => hshift j k (by omega) x)
    intro j k hk x
    apply (hh j k hk x).trans
    have heq : Ds*(Cv/z^2) = (Ds*Cv)/z^2 := by ring
    rw [heq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hDw) hCv) (sq_nonneg z)
  refine ⟨V,hV,?_,hzeroA,hwA,hsA,herr,?_⟩
  · refine ⟨G,hGs,hGO,?_,?_,hext,hextK⟩
    · exact fun j => (hclose j).mono_const (hslow z hz hzslow).le
    · intro p hp
      exact (hprof p hp).trans (hprofile z hz hzprofile).le
  · intro j x hx
    exact ⟨(hjet' j x hx).1,(hjet' j x hx).2,(hBmargin j x hx).le⟩
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes
local instance independentExactProfiledPhasePrimitiveFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance independentExactProfiledPhasePrimitiveFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance independentExactProfiledPhasePrimitiveDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance independentExactProfiledPhasePrimitiveDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance independentExactProfiledPhasePrimitiveSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance independentExactProfiledPhasePrimitiveSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem independent_exact_profiled_phase_primitive_metric [T2Space M] (data : MetricGoodPhaseData g F) (A₀ : SmoothingAtlas M)
    (houter : ∀ i x, x ∈ tsupport (A₀.weight i) → A₀.outer i =ᶠ[𝓝 x] (fun _ => 1))
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : A₀.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (A₀.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    {a : JetPolynomial.Base → ℝ} (ha : ContDiff ℝ ∞ a) (hamp : l.HasSpatialAmplitude a)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (hFQ : MapsTo (lowJet (A₀.jetChartMap i F ∘ e.symm)) S Q)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (A₀.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (hv : ∀ J ∈ O, lowJetPosition J ∉ K → ∀ t, l.velocity (J,t) = SurfaceVelocityFamily.normal J)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + A₀.bundleRestore A₀.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![a q^2,0,0]) y))) :
    ∀ ε : ℝ, 0 < ε → ∀ ζ : ℝ, 0 < ζ →
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ V G : M → Space,
      ContMDiff planeModel spaceModel ∞ V ∧
      A₀.PhasePrimitiveProfileNear F i e hi l S ℓ K ε z V ∧
      IsSmoothIsometricImmersion M h G ∧ Nonempty (MetricGoodPhaseData h G) ∧
      A₀.WeightedBound 1 2 (z^8) (G-V) := by
  obtain ⟨V₀,R,c,b,hV₀,hR,hc,hb,hfamily⟩ := data.independent_profiled_phase_primitive_fast_family
    A₀ houter hF hmetric i e he hi hχ hχc hχs hcover l ha hamp S hSc hTS
    hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy h htarget
  intro ε hε ζ hζ
  exact data.A.exact_geometric_metric_with_property_in_atlas A₀ h data.outer_locally_one R c b V₀ hc hb hV₀
    (A₀.PhasePrimitiveProfileNear F i e hi l S ℓ K ε) (hfamily ε hε) ζ hζ
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes CovarianceCorrector
local instance independentActualPhasePrimitiveProfilesFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance independentActualPhasePrimitiveProfilesFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance independentActualPhasePrimitiveProfilesDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance independentActualPhasePrimitiveProfilesDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance independentActualPhasePrimitiveProfilesSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance independentActualPhasePrimitiveProfilesSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem independent_exact_phase_primitive_five_profiles [T2Space M] (data : MetricGoodPhaseData g F) (A₀ : SmoothingAtlas M)
    (houter : ∀ i x, x ∈ tsupport (A₀.weight i) → A₀.outer i =ᶠ[𝓝 x] (fun _ => 1))
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : A₀.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (A₀.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    {a : JetPolynomial.Base → ℝ} (ha : ContDiff ℝ ∞ a) (hamp : l.HasSpatialAmplitude a)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (hFQ : MapsTo (lowJet (A₀.jetChartMap i F ∘ e.symm)) S Q)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (A₀.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (hv : ∀ J ∈ O, lowJetPosition J ∉ K → ∀ t, l.velocity (J,t) = SurfaceVelocityFamily.normal J)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + A₀.bundleRestore A₀.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![a q^2,0,0]) y))) :
    ∀ ε : ℝ, 0 < ε → ∀ ζ : ℝ, 0 < ζ →
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ W : M → Space,
      IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      ∃ G : M → Space, ∃ hG : ContMDiff planeModel spaceModel ∞ G,
      ∃ hGO : MapsTo (lowJet (A₀.jetChartMap i G ∘ e.symm)) S O,
      A₀.WeightedBound 1 3 ε (G-F) ∧
      (∀ p ∈ (S : Set JetPolynomial.Base) ∩ e.target,
        let geom := l.geometry (A₀.jetChartMap i G ∘ e.symm) ((A₀.jetChartMap_smooth i hG).comp hi) hGO
        let t : Period := ((ℓ p/z : ℝ) : Period)
        ‖SurfaceVelocityFamily.Loop.primitiveJetProfile (A₀.vectorChartRead i W ∘ e.symm) z p-
          ![geom.longitudinal.val p t,geom.Y p,geom.C p,
            (geom.longitudinal.slow (coordinateVector 1)).val p t,geom.V.angle.val p t]‖ ≤ ε) ∧
      ∃ V : M → Space, ContMDiff planeModel spaceModel ∞ V ∧
        A₀.WeightedBound 1 2 (z^8) (W-V) ∧
        (∀ p ∉ tsupport (A₀.weight i), V =ᶠ[𝓝 p] G) ∧
        ∀ p ∉ A₀.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G := by
  have hall := data.independent_exact_profiled_phase_primitive_metric A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
    l ha hamp S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy h htarget
  obtain ⟨D,hD,hprofile⟩ := A₀.phase_profile_correction_bound i hi S.isOpen hSc
  intro ε hε ζ hζ
  obtain ⟨η,hη,_,hsmall⟩ := ExactCorrection.positive_power_threshold D 8 (ε/2)
    (by norm_num) (half_pos hε)
  obtain ⟨z,hz,hzcap,hz1,V,W,hV,hnear,hW,hgeometry,hclose⟩ :=
    hall (ε/2) (half_pos hε) (min η ζ) (lt_min hη hζ)
  obtain ⟨G,hG,hGO,hslow,hprof,hext,hextK⟩ := hnear
  have hzη := hzcap.trans_le (min_le_left _ _)
  have hzζ := hzcap.trans_le (min_le_right _ _)
  have herror : D*z^8 < ε/2 := by
    simpa only [Real.rpow_ofNat] using hsmall z hz hzη
  have hcorrection := hprofile V W hV hW.1 (z^8) z (pow_nonneg hz.le _) hz.le hz1 hclose
  refine ⟨z,hz,hzζ,hz1,W,hW,hgeometry,G,hG,hGO,?_,?_,V,hV,hclose,hext,hextK⟩
  · exact fun j => (hslow j).mono_const (by linarith)
  · intro p hp
    dsimp only
    have htriangle := dist_triangle
      (SurfaceVelocityFamily.Loop.primitiveJetProfile (A₀.vectorChartRead i W ∘ e.symm) z p)
      (SurfaceVelocityFamily.Loop.primitiveJetProfile (A₀.vectorChartRead i V ∘ e.symm) z p)
      (![((l.geometry (A₀.jetChartMap i G ∘ e.symm) ((A₀.jetChartMap_smooth i hG).comp hi) hGO).longitudinal.val p
          ((ℓ p/z : ℝ) : Period)),
        (l.geometry (A₀.jetChartMap i G ∘ e.symm) ((A₀.jetChartMap_smooth i hG).comp hi) hGO).Y p,
        (l.geometry (A₀.jetChartMap i G ∘ e.symm) ((A₀.jetChartMap_smooth i hG).comp hi) hGO).C p,
        ((l.geometry (A₀.jetChartMap i G ∘ e.symm) ((A₀.jetChartMap_smooth i hG).comp hi) hGO).longitudinal.slow
          (coordinateVector 1)).val p ((ℓ p/z : ℝ) : Period),
        (l.geometry (A₀.jetChartMap i G ∘ e.symm) ((A₀.jetChartMap_smooth i hG).comp hi) hGO).V.angle.val p
          ((ℓ p/z : ℝ) : Period)])
    simp only [dist_eq_norm] at htriangle
    exact htriangle.trans ((add_le_add (hcorrection p hp.1) (hprof p hp)).trans (by linarith))
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end
end OAI

namespace OAI.SM
open scoped Classical ContDiff Topology
open Bundle Manifold
public def m15 : Prop := ∀ {κ : ℝ}, 0 < κ → ∀ (j : ℕ), ∃ q : ℕ, OAI.ClosedSurfaceR4.PrimitiveRealization.amplitudeExponent j + κ * (q : ℝ) > 2 * OAI.ClosedSurfaceR4.PrimitiveRealization.amplitudeExponent (j + 1)
end OAI.SM

section
open Bundle Manifold
open scoped ContDiff
namespace OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.SM.m15
def H2 : Prop := OAI.SM.m1 → OAI.SM.m2 → OAI.SM.m3 → OAI.SM.m4 → OAI.SM.m5 → OAI.SM.m6 → OAI.SM.m7 → OAI.SM.m8 → OAI.SM.m9 → OAI.SM.m10 → OAI.SM.m11 → OAI.SM.m12 → OAI.SM.m13 → OAI.SM.m14 → OAI.SM.m15 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace OMA.S_mo_78026.Plane M] [IsManifold OMA.S_mo_78026.I₂ ∞ M] [CompactSpace M] (g : Bundle.ContMDiffRiemannianMetric OMA.S_mo_78026.I₂ ∞ OMA.S_mo_78026.Plane (fun p : M ↦ TangentSpace OMA.S_mo_78026.I₂ p)), ∃ F : M → OMA.S_mo_78026.Space, ContMDiff OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ ∞ F ∧ (∀ p, Function.Injective (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p)) ∧ ∀ p (v w : TangentSpace OMA.S_mo_78026.I₂ p), @inner ℝ OMA.S_mo_78026.Space _ (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p v) (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p w) = g.inner p v w
theorem main : H1 → H2 → OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 hk
end OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
