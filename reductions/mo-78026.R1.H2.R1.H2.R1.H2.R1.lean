import OMAReductions.R_mo_78026_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07) & sphere-eversion (9c53f91e); see mo-78026.R1. -/
namespace OAI
section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open MixedExpression
public def realDirectionJets (J : DirectionJets) : DirectionJets := fun w a p => (J w a p).re
lemma starDirectionJets_star (J : DirectionJets) :
    starDirectionJets (starDirectionJets J) = J := by
  funext w a p
  exact star_star _
lemma realDirectionJets_eq (J : DirectionJets) :
    realDirectionJets J = (1 / 2 : ℂ) • (J + starDirectionJets J) := by
  funext w a p
  apply Complex.ext <;> simp [realDirectionJets, starDirectionJets]
  ring
lemma quadraticComplex_real_jets (e : Expression) (G : Base → Space)
    (J : DirectionJets) (z : Base × ℝ) :
    quadraticComplex e G (realDirectionJets J) (realDirectionJets J) z =
      (((quadraticComplex e G J J z).re +
        (quadraticComplex e G J (starDirectionJets J) z).re) / 2 : ℝ) := by
  rw [realDirectionJets_eq, quadraticComplex_smul_left, quadraticComplex_smul_right,
    quadraticComplex_add_left, quadraticComplex_add_right, quadraticComplex_add_right,
    quadraticComplex_star]
  have hcross := quadraticComplex_star e G J (starDirectionJets J) z
  rw [starDirectionJets_star] at hcross
  rw [hcross]
  apply Complex.ext <;> simp
  ring
lemma evalComplex_real_jets (e : MixedExpression) (F : Fin 4 → Base → Space) (z : Base × ℝ) :
    e.evalComplex (F 0) (fun i w a p => (jet (F i) w a p : ℂ)) z = (e.eval F z : ℂ) := by
  induction e with
  | coeff c => rfl
  | atom i w a e ih => simp only [evalComplex, eval, ih, Complex.ofReal_mul]
  | add e f ihe ihf => simp only [evalComplex, eval, ihe, ihf, Complex.ofReal_add]
lemma jet_zero (w : List (Fin 2)) (a : Fin 4) (p : Base) :
    jet (0 : Base → Space) w a p = 0 := by
  exact congrFun (iteratedDirectional_zero (w.map coordinateVector)) p
lemma quadraticComplex_real_fields (e : Expression) (G H K : Base → Space) (z : Base × ℝ) :
    quadraticComplex e G (fun w a p => (jet H w a p : ℂ)) (fun w a p => (jet K w a p : ℂ)) z =
      ((e.variations 1).eval ![G, H, K, 0] z : ℂ) := by
  have he : pairJetData G (fun w a p => (jet H w a p : ℂ)) (fun w a p => (jet K w a p : ℂ)) =
      fun i w a p => (jet (![G, H, K, 0] i) w a p : ℂ) := by
    funext i w a p
    fin_cases i <;> simp [pairJetData, jet_zero]
  change (e.variations 1).evalComplex G _ z = _
  rw [he]
  exact evalComplex_real_jets (e.variations 1) ![G, H, K, 0] z
theorem half_second_variation_real (e : Expression) (G : Base → Space)
    {H : Base → Fin 4 → ℂ} (hH : ContDiff ℝ ∞ H) (z : Base × ℝ) :
    (1 / 2 : ℝ) * (e.variations 1).eval ![G, realField H, realField H, 0] z =
      ((quadraticComplex e G (complexJet H) (complexJet H) z).re +
        (quadraticComplex e G (complexJet H) (starDirectionJets (complexJet H)) z).re) / 4 := by
  have he : (fun w a p => (jet (realField H) w a p : ℂ)) = realDirectionJets (complexJet H) := by
    funext w a p
    exact congrArg Complex.ofReal (complexJet_re hH w a p).symm
  have hh := quadraticComplex_real_jets e G (complexJet H) z
  rw [← he, quadraticComplex_real_fields] at hh
  have hr := congrArg Complex.re hh
  simp only [Complex.ofReal_re] at hr
  linarith
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates MixedExpression ModulatedJets
public def pairPhases (φ ψ : Base → ℝ) : Fin 3 → Base → ℝ := ![φ, ψ, 0]
public def pairDirections (H K : Base → Fin 4 → ℂ) : DirectionFields := ![H, K, 0]
public def starField (H : Base → Fin 4 → ℂ) : Base → Fin 4 → ℂ := fun p a => star (H p a)
lemma starField_smooth {H : Base → Fin 4 → ℂ} (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (starField H) := by
  apply contDiff_pi.mpr
  intro a
  exact Complex.conjCLE.contDiff.comp (contDiff_pi.mp hH a)
lemma complexJet_starField {H : Base → Fin 4 → ℂ} (hH : ContDiff ℝ ∞ H) :
    complexJet (starField H) = starDirectionJets (complexJet H) := by
  funext w a p
  exact congrFun (directional_clm Complex.conjCLE.toContinuousLinearMap
    (contDiff_pi.mp hH a) (w.map coordinateVector)) p
lemma phase_star (τ : ℝ) (φ : Base → ℝ) (p : Base) :
    star (phase τ φ p) = phase τ (fun q => -φ q) p := by
  simp only [phase, Complex.star_def, ← Complex.exp_conj, map_mul, map_div₀,
    Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  congr 1
  ring
lemma starField_phase (τ : ℝ) (φ : Base → ℝ) (H : Base → Fin 4 → ℂ) :
    starField (fun p => phase τ φ p • H p) =
      fun p => phase τ (fun q => -φ q) p • starField H p := by
  funext p a
  simp only [starField, Pi.smul_apply, smul_eq_mul, star_mul', phase_star]
lemma pair_oscillatoryData (G : Base → Space) (φ ψ : Base → ℝ)
    (H K : Base → Fin 4 → ℂ) (τ : ℝ) :
    oscillatoryData G (pairPhases φ ψ) (pairDirections H K) τ =
      pairJetData G (complexJet (fun p => phase τ φ p • H p))
        (complexJet (fun p => phase τ ψ p • K p)) := by
  funext i w a p
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change iteratedDirectional (w.map coordinateVector)
      (fun p => phase τ (fun _ => 0) p * (0 : ℂ)) p = 0
    simp only [mul_zero, iteratedDirectional_zero]
lemma quadraticComplex_phase_factor (e : Expression) (G : Base → Space) (φ ψ : Base → ℝ)
    (H K : Base → Fin 4 → ℂ) (τ : ℝ) (z : Base × ℝ) :
    quadraticComplex e G (complexJet (fun p => phase τ φ p • H p))
        (complexJet (fun p => phase τ ψ p • K p)) z =
      (phase τ φ z.1 * phase τ ψ z.1) *
        conjugatedVariation e G (pairPhases φ ψ) (pairDirections H K) τ 1 z := by
  have he : phaseProduct (pairPhases φ ψ) τ 1 z.1 = phase τ φ z.1 * phase τ ψ z.1 := by
    simp [phaseProduct, pairPhases]
  rw [quadraticComplex, ← pair_oscillatoryData, conjugatedVariation, ← he, ← mul_assoc,
    mul_inv_cancel₀ (phaseProduct_ne_zero _ _ _ _), one_mul]
theorem half_second_variation_oscillation (e : Expression) (G : Base → Space)
    {φ : Base → ℝ} {H : Base → Fin 4 → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hH : ContDiff ℝ ∞ H) (τ : ℝ) (z : Base × ℝ) :
    (1 / 2 : ℝ) * (e.variations 1).eval
      ![G, realField (fun p => phase τ φ p • H p), realField (fun p => phase τ φ p • H p), 0] z =
      ((phase τ φ z.1 ^ 2) *
        conjugatedVariation e G (pairPhases φ φ) (pairDirections H H) τ 1 z).re / 4 +
      (conjugatedVariation e G (pairPhases φ (fun p => -φ p))
        (pairDirections H (starField H)) τ 1 z).re / 4 := by
  have hosc : ContDiff ℝ ∞ (fun p => phase τ φ p • H p) := (phase_smooth hφ τ).smul hH
  rw [half_second_variation_real e G hosc]
  have he : starDirectionJets (complexJet (fun p => phase τ φ p • H p)) =
      complexJet (fun p => phase τ (fun q => -φ q) p • starField H p) := by
    rw [← complexJet_starField hosc, starField_phase]
  rw [he, quadraticComplex_phase_factor, quadraticComplex_phase_factor, phase_neg_inv,
    mul_inv_cancel₀ (show phase τ φ z.1 ≠ 0 from Complex.exp_ne_zero _), one_mul, ← pow_two, add_div]
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates MixedExpression ModulatedJets
lemma pairPhases_smooth {φ ψ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    ∀ j, ContDiff ℝ ∞ (pairPhases φ ψ j) := by
  intro j
  fin_cases j
  · exact hφ
  · exact hψ
  · exact contDiff_const
lemma pairDirections_smooth {H K : Base → Fin 4 → ℂ}
    (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K) :
    ∀ j, ContDiff ℝ ∞ (pairDirections H K j) := by
  intro j
  fin_cases j
  · exact hH
  · exact hK
  · exact contDiff_const
lemma weighted_starField {U : Set Base} (hU : UniqueDiffOn ℝ U) {s C : ℝ} {m : ℕ}
    {H : Base → Fin 4 → ℂ} (hs : 0 < s) (hC : 0 ≤ C) (hH : ContDiff ℝ ∞ H)
    (hb : WeightedBound U s m C H) : WeightedBound U s m C (starField H) := by
  apply WeightedBound.pi hU hs hC
  · intro a
    exact (Complex.conjCLE.contDiff.comp (contDiff_pi.mp hH a)).contDiffOn
  · intro a
    have hh := (hb.component hU hs.le hC hH.contDiffOn a).linear hU hs.le
      (contDiff_pi.mp hH a).contDiffOn Complex.conjCLE.toContinuousLinearMap
    apply hh.mono_const
    apply mul_le_of_le_one_left hC
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simp
namespace Perturbation
public def quadraticMeanCoefficient {n : ℕ} (P : Fin n → Expression) (ε : ℝ) (G : Base → Space)
    (φ : Base → ℝ) (H : Base → Fin 4 → ℂ) (τ t : ℝ) (p : Base) : ℝ :=
  (conjugated P ε G (pairPhases φ (fun p => -φ p)) (pairDirections H (starField H)) τ 1 (p, t)).re / 4
lemma quadraticMeanCoefficient_smooth {n : ℕ} {P : Fin n → Expression}
    {U : Set Base} {O : Set LowJet} (hO : IsOpen O) (hP : ∀ l, (P l).SmoothCoeffs O)
    {G : Base → Space} {φ : Base → ℝ} {H : Base → Fin 4 → ℂ}
    (hG : ContDiff ℝ ∞ G) (hφ : ContDiff ℝ ∞ φ) (hH : ContDiff ℝ ∞ H)
    (hQ : Set.MapsTo (lowJet G) U O) (ε τ t : ℝ) :
    ContDiffOn ℝ ∞ (quadraticMeanCoefficient P ε G φ H τ t) U := by
  have hs := fun l => conjugatedVariation_smooth (hP l) hG (pairPhases_smooth hφ hφ.neg)
    (pairDirections_smooth hH (starField_smooth hH)) hO hQ τ 1 t
  exact (Complex.reCLM.contDiff.comp_contDiffOn
    (ContDiffOn.sum fun l _ => (hs l).const_smul (ε ^ (l.val + 1)))).div_const 4
theorem quadraticMeanCoefficient_bound {n : ℕ} {U : Set Base} {O Q : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (P : Fin n → Expression) (hP : ∀ l, (P l).SmoothCoeffs O)
    (m : ℕ) (B F : ℝ) (hB : 1 ≤ B) (hF : 0 ≤ F) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G : Base → Space) (φ : Base → ℝ)
      (H : Base → Fin 4 → ℂ) (s τ ε C : ℝ),
      0 < τ → 0 < s → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 → 0 < C →
      ContDiff ℝ ∞ G → ContDiff ℝ ∞ φ → ContDiff ℝ ∞ H →
      Set.MapsTo (lowJet G) U Q → WeightedBound U s (m + order P) B (lowJet G) →
      WeightedBound U s (m + order P) C H →
      (∀ v, WeightedBound U s (m + order P) F (fun p => fderiv ℝ φ p (coordinateVector v))) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        WeightedBound U s m (D * ε * C ^ 2 / τ ^ loss P) (quadraticMeanCoefficient P ε G φ H τ t) := by
  obtain ⟨D, hD, hd⟩ := compact_conjugated_bound hU hO hQ hQO P hP m B F hB hF
  refine ⟨D / 4, div_nonneg hD (by norm_num), ?_⟩
  intro G φ H s τ ε C hτ hs hτs hs1 hε hε1 hC hG hφ hH hGQ hGb hHb hφb t ht
  have hpb : ∀ j v, WeightedBound U s (m + order P) F
      (fun p => fderiv ℝ (pairPhases φ (fun p => -φ p) j) p (coordinateVector v)) := by
    intro j v
    fin_cases j
    · exact hφb v
    · have hh := (hφb v).neg hU.uniqueDiffOn
        ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).contDiffOn
      change WeightedBound U s (m + order P) F
        (fun p => fderiv ℝ (fun q => -φ q) p (coordinateVector v))
      simpa only [fderiv_fun_neg, neg_apply] using hh
    · change WeightedBound U s (m + order P) F (fun p => fderiv ℝ (fun _ : Base => (0 : ℝ)) p (coordinateVector v))
      simpa only [fderiv_fun_const, Pi.zero_apply, zero_apply] using
        (weightedBound_zero U s (m + order P)).mono_const hF
  have hhb : ∀ j, WeightedBound U s (m + order P) (![C, C, 1] j) (pairDirections H (starField H) j) := by
    intro j
    fin_cases j
    · exact hHb
    · exact weighted_starField hU.uniqueDiffOn hs hC.le hH hHb
    · exact (weightedBound_zero U s (m + order P)).mono_const zero_le_one
  have hh := hd G (pairPhases φ (fun p => -φ p)) (pairDirections H (starField H)) s τ ε ![C, C, 1]
    hτ hs hτs hs1 hε hε1 (fun j => by fin_cases j; exact hC; exact hC; norm_num)
    hG (pairPhases_smooth hφ hφ.neg) (pairDirections_smooth hH (starField_smooth hH))
    hGQ hGb hhb hpb t ht 1
  have hsm : ContDiffOn ℝ ∞ (fun p => conjugated P ε G
      (pairPhases φ (fun p => -φ p)) (pairDirections H (starField H)) τ 1 (p, t)) U :=
    ContDiffOn.sum fun l _ =>
      (conjugatedVariation_smooth (hP l) hG (pairPhases_smooth hφ hφ.neg)
        (pairDirections_smooth hH (starField_smooth hH)) hO (fun _ hp => hQO (hGQ hp)) τ 1 t).const_smul _
  have hr := hh.linear hU.uniqueDiffOn hs.le hsm Complex.reCLM
  have hn : 0 ≤ D * ε * (C * C * 1) / τ ^ loss P := by positivity
  have hr' := hr.mono_const (mul_le_of_le_one_left hn (by simp : ‖Complex.reCLM‖ ≤ 1))
  have hf := hr'.const_smul hU.uniqueDiffOn (Complex.reCLM.contDiff.comp_contDiffOn hsm) (1 / 4 : ℝ)
  convert hf using 1
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, show (1 : Fin 3) ≤ 1 by decide,
      show ¬ (2 : Fin 3) ≤ 1 by decide, ↓reduceIte, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    ring
  · funext p
    simp only [quadraticMeanCoefficient, Function.comp_def, Complex.reCLM_apply, smul_eq_mul]
    ring
end Perturbation
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates MixedExpression ModulatedJets
public def quadraticComplexBilinear (e : Expression) (G : Base → Space) (z : Base × ℝ) :
    DirectionJets →ₗ[ℂ] DirectionJets →ₗ[ℂ] ℂ where
  toFun J := {
    toFun := fun K => quadraticComplex e G J K z
    map_add' := fun K L => quadraticComplex_add_right e G J K L z
    map_smul' := fun c K => quadraticComplex_smul_right e G J K c z }
  map_add' J K := by
    ext L
    exact quadraticComplex_add_left e G J K L z
  map_smul' c J := by
    ext K
    exact quadraticComplex_smul_left e G J K c z
lemma quadraticComplex_sum {ι κ : Type*} (a : Finset ι) (b : Finset κ)
    (e : Expression) (G : Base → Space) (J : ι → DirectionJets) (K : κ → DirectionJets)
    (z : Base × ℝ) :
    quadraticComplex e G (∑ i ∈ a, J i) (∑ j ∈ b, K j) z =
      ∑ i ∈ a, ∑ j ∈ b, quadraticComplex e G (J i) (K j) z := by
  change quadraticComplexBilinear e G z (∑ i ∈ a, J i) (∑ j ∈ b, K j) = _
  rw [map_sum]
  simp only [LinearMap.sum_apply, map_sum]
  rw [Finset.sum_comm]
  rfl
lemma complexJet_add {H K : Base → Fin 4 → ℂ}
    (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K) :
    complexJet (fun p => H p + K p) = complexJet H + complexJet K := by
  funext w a p
  exact congrFun (directional_add (contDiff_pi.mp hH a) (contDiff_pi.mp hK a)
    (w.map coordinateVector)) p
lemma complexJet_zero : complexJet (0 : Base → Fin 4 → ℂ) = 0 := by
  funext w a p
  exact congrFun (iteratedDirectional_zero (w.map coordinateVector)) p
lemma complexJet_sum {ι : Type*} (a : Finset ι) (H : ι → Base → Fin 4 → ℂ)
    (hH : ∀ i ∈ a, ContDiff ℝ ∞ (H i)) :
    complexJet (fun p => ∑ i ∈ a, H i p) = ∑ i ∈ a, complexJet (H i) := by
  classical
  induction a using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact complexJet_zero
  | @insert i a hi ih =>
    have hsm : ContDiff ℝ ∞ (fun p => ∑ j ∈ a, H j p) :=
      ContDiff.sum (fun j hj => hH j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    rw [complexJet_add (hH i (Finset.mem_insert_self _ _)) hsm,
      ih (fun j hj => hH j (Finset.mem_insert_of_mem hj))]
lemma starDirectionJets_sum {ι : Type*} (a : Finset ι) (J : ι → DirectionJets) :
    starDirectionJets (∑ i ∈ a, J i) = ∑ i ∈ a, starDirectionJets (J i) := by
  funext w b p
  simp [starDirectionJets, Finset.sum_apply, star_sum]
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial
open MixedExpression ModulatedJets
lemma starDirectionJets_add (J K : DirectionJets) :
    starDirectionJets (J + K) = starDirectionJets J + starDirectionJets K := by
  funext w a p
  exact star_add _ _
lemma quadraticComplex_opposite_phases (e : Expression) (G : Base → Space)
    {φ : Base → ℝ} {H K : Base → Fin 4 → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hK : ContDiff ℝ ∞ K) (τ : ℝ) (z : Base × ℝ) :
    quadraticComplex e G (complexJet (fun p => phase τ φ p • H p))
      (starDirectionJets (complexJet (fun p => phase τ φ p • K p))) z =
      conjugatedVariation e G (pairPhases φ (fun p => -φ p)) (pairDirections H (starField K)) τ 1 z := by
  have hsm : ContDiff ℝ ∞ (fun p => phase τ φ p • K p) := (phase_smooth hφ τ).smul hK
  rw [← complexJet_starField hsm, starField_phase, quadraticComplex_phase_factor,
    phase_neg_inv, mul_inv_cancel₀ (show phase τ φ z.1 ≠ 0 from Complex.exp_ne_zero _), one_mul]
namespace Perturbation
public def quadraticMeanPair {n : ℕ} (P : Fin n → Expression) (ε : ℝ) (G : Base → Space)
    (φ : Base → ℝ) (H K : Base → Fin 4 → ℂ) (τ t : ℝ) (p : Base) : ℝ :=
  ∑ l, ε ^ (l.val + 1) *
    (quadraticComplex (P l) G (complexJet (fun p => phase τ φ p • H p))
      (starDirectionJets (complexJet (fun p => phase τ φ p • K p))) (p, t)).re / 4
lemma quadraticMeanPair_add_left {n : ℕ} (P : Fin n → Expression) (ε : ℝ) (G : Base → Space)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {H K : Base → Fin 4 → ℂ} (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K)
    (L : Base → Fin 4 → ℂ) (τ t : ℝ) (p : Base) :
    quadraticMeanPair P ε G φ (fun x => H x + K x) L τ t p =
      quadraticMeanPair P ε G φ H L τ t p + quadraticMeanPair P ε G φ K L τ t p := by
  have he : (fun x => phase τ φ x • (H x + K x)) =
      fun x => phase τ φ x • H x + phase τ φ x • K x := by funext x; exact smul_add _ _ _
  simp only [quadraticMeanPair, he, complexJet_add (H := fun p => phase τ φ p • H p) (K := fun p => phase τ φ p • K p)
    ((phase_smooth hφ τ).smul hH)
    ((phase_smooth hφ τ).smul hK), quadraticComplex_add_left, Complex.add_re, mul_add, add_div,
    Finset.sum_add_distrib]
lemma quadraticMeanPair_add_right {n : ℕ} (P : Fin n → Expression) (ε : ℝ) (G : Base → Space)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {H K : Base → Fin 4 → ℂ} (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K)
    (L : Base → Fin 4 → ℂ) (τ t : ℝ) (p : Base) :
    quadraticMeanPair P ε G φ L (fun x => H x + K x) τ t p =
      quadraticMeanPair P ε G φ L H τ t p + quadraticMeanPair P ε G φ L K τ t p := by
  have he : (fun x => phase τ φ x • (H x + K x)) =
      fun x => phase τ φ x • H x + phase τ φ x • K x := by funext x; exact smul_add _ _ _
  simp only [quadraticMeanPair, he, complexJet_add (H := fun p => phase τ φ p • H p) (K := fun p => phase τ φ p • K p)
    ((phase_smooth hφ τ).smul hH)
    ((phase_smooth hφ τ).smul hK), starDirectionJets_add, quadraticComplex_add_right,
    Complex.add_re, mul_add, add_div, Finset.sum_add_distrib]
lemma quadraticMeanPair_self {n : ℕ} (P : Fin n → Expression) (ε : ℝ) (G : Base → Space)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) {H : Base → Fin 4 → ℂ}
    (hH : ContDiff ℝ ∞ H) (τ t : ℝ) (p : Base) :
    quadraticMeanPair P ε G φ H H τ t p = quadraticMeanCoefficient P ε G φ H τ t p := by
  simp only [quadraticMeanPair, quadraticComplex_opposite_phases _ G hφ hH,
    quadraticMeanCoefficient, conjugated, Complex.re_sum, Complex.real_smul,
    Finset.sum_div, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
end Perturbation
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
lemma quadraticMeanPair_sub_left {n : ℕ} (P : Fin n → Expression) (ε : ℝ) (G : Base → Space)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {H K : Base → Fin 4 → ℂ} (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K)
    (L : Base → Fin 4 → ℂ) (τ t : ℝ) (p : Base) :
    quadraticMeanPair P ε G φ (fun x => H x - K x) L τ t p =
      quadraticMeanPair P ε G φ H L τ t p - quadraticMeanPair P ε G φ K L τ t p := by
  have hh := quadraticMeanPair_add_left P ε G hφ (hH.sub hK) hK L τ t p
  have he : (fun x => (H x - K x) + K x) = H := by funext x; exact sub_add_cancel _ _
  rw [he] at hh
  exact eq_sub_of_add_eq hh.symm
lemma quadraticMeanPair_sub_right {n : ℕ} (P : Fin n → Expression) (ε : ℝ) (G : Base → Space)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {H K : Base → Fin 4 → ℂ} (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K)
    (L : Base → Fin 4 → ℂ) (τ t : ℝ) (p : Base) :
    quadraticMeanPair P ε G φ L (fun x => H x - K x) τ t p =
      quadraticMeanPair P ε G φ L H τ t p - quadraticMeanPair P ε G φ L K τ t p := by
  have hh := quadraticMeanPair_add_right P ε G hφ (hH.sub hK) hK L τ t p
  have he : (fun x => (H x - K x) + K x) = H := by funext x; exact sub_add_cancel _ _
  rw [he] at hh
  exact eq_sub_of_add_eq hh.symm
lemma quadraticMeanCoefficient_difference {n : ℕ} (P : Fin n → Expression) (ε : ℝ) (G : Base → Space)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {H K : Base → Fin 4 → ℂ} (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K)
    (τ t : ℝ) (p : Base) :
    quadraticMeanCoefficient P ε G φ H τ t p - quadraticMeanCoefficient P ε G φ K τ t p =
      quadraticMeanPair P ε G φ (fun x => H x - K x) H τ t p +
        quadraticMeanPair P ε G φ K (fun x => H x - K x) τ t p := by
  rw [quadraticMeanPair_sub_left P ε G hφ hH hK,
    quadraticMeanPair_sub_right P ε G hφ hH hK,
    quadraticMeanPair_self P ε G hφ hH, quadraticMeanPair_self P ε G hφ hK]
  ring
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates MixedExpression ModulatedJets
lemma quadraticMeanPair_eq {n : ℕ} (P : Fin n → Expression) (ε : ℝ) (G : Base → Space)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (H : Base → Fin 4 → ℂ)
    {K : Base → Fin 4 → ℂ} (hK : ContDiff ℝ ∞ K) (τ t : ℝ) (p : Base) :
    quadraticMeanPair P ε G φ H K τ t p =
      (conjugated P ε G (pairPhases φ (fun p => -φ p)) (pairDirections H (starField K)) τ 1 (p, t)).re / 4 := by
  simp only [quadraticMeanPair, quadraticComplex_opposite_phases _ G hφ hK,
    conjugated, Complex.re_sum, Complex.real_smul, Finset.sum_div,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
theorem quadraticMeanPair_bound {n : ℕ} {U : Set Base} {O Q : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (P : Fin n → Expression) (hP : ∀ l, (P l).SmoothCoeffs O)
    (m : ℕ) (B F : ℝ) (hB : 1 ≤ B) (hF : 0 ≤ F) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (G : Base → Space) (φ : Base → ℝ)
      (H K : Base → Fin 4 → ℂ) (s τ ε C D : ℝ),
      0 < τ → 0 < s → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 → 0 < C → 0 < D →
      ContDiff ℝ ∞ G → ContDiff ℝ ∞ φ → ContDiff ℝ ∞ H → ContDiff ℝ ∞ K →
      Set.MapsTo (lowJet G) U Q → WeightedBound U s (m + order P) B (lowJet G) →
      WeightedBound U s (m + order P) C H → WeightedBound U s (m + order P) D K →
      (∀ v, WeightedBound U s (m + order P) F (fun p => fderiv ℝ φ p (coordinateVector v))) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        WeightedBound U s m (E * ε * C * D / τ ^ loss P) (quadraticMeanPair P ε G φ H K τ t) := by
  obtain ⟨E, hE, he⟩ := compact_conjugated_bound hU hO hQ hQO P hP m B F hB hF
  refine ⟨E / 4, div_nonneg hE (by norm_num), ?_⟩
  intro G φ H K s τ ε C D hτ hs hτs hs1 hε hε1 hC hD hG hφ hH hK hGQ hGb hHb hKb hφb t ht
  have hpb : ∀ j v, WeightedBound U s (m + order P) F
      (fun p => fderiv ℝ (pairPhases φ (fun p => -φ p) j) p (coordinateVector v)) := by
    intro j v
    fin_cases j
    · exact hφb v
    · have hh := (hφb v).neg hU.uniqueDiffOn
        ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).contDiffOn
      change WeightedBound U s (m + order P) F
        (fun p => fderiv ℝ (fun q => -φ q) p (coordinateVector v))
      simpa only [fderiv_fun_neg, neg_apply] using hh
    · change WeightedBound U s (m + order P) F (fun p => fderiv ℝ (fun _ : Base => (0 : ℝ)) p (coordinateVector v))
      simpa only [fderiv_fun_const, Pi.zero_apply, zero_apply] using
        (weightedBound_zero U s (m + order P)).mono_const hF
  have hhb : ∀ j, WeightedBound U s (m + order P) (![C, D, 1] j) (pairDirections H (starField K) j) := by
    intro j
    fin_cases j
    · exact hHb
    · exact weighted_starField hU.uniqueDiffOn hs hD.le hK hKb
    · exact (weightedBound_zero U s (m + order P)).mono_const zero_le_one
  have hh := he G (pairPhases φ (fun p => -φ p)) (pairDirections H (starField K)) s τ ε ![C, D, 1]
    hτ hs hτs hs1 hε hε1 (fun j => by fin_cases j; exact hC; exact hD; norm_num)
    hG (pairPhases_smooth hφ hφ.neg) (pairDirections_smooth hH (starField_smooth hK))
    hGQ hGb hhb hpb t ht 1
  have hsm : ContDiffOn ℝ ∞ (fun p => conjugated P ε G
      (pairPhases φ (fun p => -φ p)) (pairDirections H (starField K)) τ 1 (p, t)) U :=
    ContDiffOn.sum fun l _ =>
      (conjugatedVariation_smooth (hP l) hG (pairPhases_smooth hφ hφ.neg)
        (pairDirections_smooth hH (starField_smooth hK)) hO (fun _ hp => hQO (hGQ hp)) τ 1 t).const_smul _
  have hr := hh.linear hU.uniqueDiffOn hs.le hsm Complex.reCLM
  have hn : 0 ≤ E * ε * (C * D * 1) / τ ^ loss P := by positivity
  have hr' := hr.mono_const (mul_le_of_le_one_left hn (by simp : ‖Complex.reCLM‖ ≤ 1))
  have hf := hr'.const_smul hU.uniqueDiffOn (Complex.reCLM.contDiff.comp_contDiffOn hsm) (1 / 4 : ℝ)
  have hfun : (fun p => (1 / 4 : ℝ) • Complex.reCLM
      (conjugated P ε G (pairPhases φ (fun p => -φ p)) (pairDirections H (starField K)) τ 1 (p, t))) =
      quadraticMeanPair P ε G φ H K τ t := by
    funext p
    rw [quadraticMeanPair_eq P ε G hφ H hK]
    simp only [Complex.reCLM_apply, smul_eq_mul]
    ring
  change WeightedBound U s m _ _ at hf
  rw [Function.comp_def, hfun] at hf
  convert hf using 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, show (1 : Fin 3) ≤ 1 by decide,
    show ¬ (2 : Fin 3) ≤ 1 by decide, ↓reduceIte, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  ring
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates
lemma quadraticMeanPair_zero_left {n : ℕ} (P : Fin n → Expression) (ε : ℝ) (G : Base → Space)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (K : Base → Fin 4 → ℂ) (τ t : ℝ) (p : Base) :
    quadraticMeanPair P ε G φ 0 K τ t p = 0 := by
  have hh := quadraticMeanPair_add_left P ε G hφ
    (H := 0) (K := 0) contDiff_const contDiff_const K τ t p
  have he : (fun x => (0 : Base → Fin 4 → ℂ) x + (0 : Base → Fin 4 → ℂ) x) = 0 := by
    funext x
    exact zero_add _
  rw [he] at hh
  linarith
lemma quadraticMeanPair_zero_right {n : ℕ} (P : Fin n → Expression) (ε : ℝ) (G : Base → Space)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (H : Base → Fin 4 → ℂ) (τ t : ℝ) (p : Base) :
    quadraticMeanPair P ε G φ H 0 τ t p = 0 := by
  have hh := quadraticMeanPair_add_right P ε G hφ
    (H := 0) (K := 0) contDiff_const contDiff_const H τ t p
  have he : (fun x => (0 : Base → Fin 4 → ℂ) x + (0 : Base → Fin 4 → ℂ) x) = 0 := by
    funext x
    exact zero_add _
  rw [he] at hh
  linarith
theorem supported_quadraticMeanPair_bound {n : ℕ} {U : Set Base} {O Q : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (P : Fin n → Expression) (hP : ∀ l, (P l).SmoothCoeffs O)
    (m : ℕ) (B F : ℝ) (hB : 1 ≤ B) (hF : 0 ≤ F) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (G : Base → Space) (φ : Base → ℝ)
      (_hG : ContDiff ℝ ∞ G) (_hφ : ContDiff ℝ ∞ φ) (K : Compacts Base)
      (H J : SupportedField (F := Fin 4 → ℂ) K) (s : ℝ≥0) (τ ε : ℝ),
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 →
      Set.MapsTo (lowJet G) U Q → WeightedBound U s (m + order P) B (lowJet G) →
      (∀ v, WeightedBound U s (m + order P) F (fun p => fderiv ℝ φ p (coordinateVector v))) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        WeightedBound U s m (E * ε * supportedWeightedSeminorm K s (m + order P) H *
          supportedWeightedSeminorm K s (m + order P) J / τ ^ loss P)
          (quadraticMeanPair P ε G φ H J τ t) := by
  obtain ⟨E, hE, he⟩ := quadraticMeanPair_bound hU hO hQ hQO P hP m B F hB hF
  refine ⟨E, hE, ?_⟩
  intro G φ hG hφ K H J s τ ε hτ hs hτs hs1 hε hε1 hGQ hGb hφb t ht
  let C := supportedWeightedSeminorm K s (m + order P) H
  let D := supportedWeightedSeminorm K s (m + order P) J
  have hC : 0 ≤ C := apply_nonneg _ _
  have hD : 0 ≤ D := apply_nonneg _ _
  change WeightedBound U s m (E * ε * C * D / τ ^ loss P) _
  by_cases hC0 : C = 0
  · have hH0 : H = 0 := supportedField_eq_zero_of_seminorm_eq_zero s (m + order P) hC0
    have hfun : (H : Base → Fin 4 → ℂ) = 0 := congrArg
      (fun Z : SupportedField (F := Fin 4 → ℂ) K => (Z : Base → Fin 4 → ℂ)) hH0
    have hz : quadraticMeanPair P ε G φ H J τ t = 0 := by
      funext x
      rw [hfun]
      exact quadraticMeanPair_zero_left P ε G hφ J τ t x
    rw [hC0, mul_zero, zero_mul, zero_div, hz]
    exact weightedBound_zero U s m
  by_cases hD0 : D = 0
  · have hJ0 : J = 0 := supportedField_eq_zero_of_seminorm_eq_zero s (m + order P) hD0
    have hfun : (J : Base → Fin 4 → ℂ) = 0 := congrArg
      (fun Z : SupportedField (F := Fin 4 → ℂ) K => (Z : Base → Fin 4 → ℂ)) hJ0
    have hz : quadraticMeanPair P ε G φ H J τ t = 0 := by
      funext x
      rw [hfun]
      exact quadraticMeanPair_zero_right P ε G hφ H τ t x
    rw [hD0, mul_zero, zero_div, hz]
    exact weightedBound_zero U s m
  exact he G φ H J s τ ε C D hτ hs hτs hs1 hε hε1
    (lt_of_le_of_ne hC (Ne.symm hC0)) (lt_of_le_of_ne hD (Ne.symm hD0))
    hG hφ H.contDiff J.contDiff hGQ hGb
    ((weightedBound_of_supportedSeminorm s (m + order P) H).restrict_open hU)
    ((weightedBound_of_supportedSeminorm s (m + order P) J).restrict_open hU) hφb t ht
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates
lemma quadraticMeanPair_smooth {n : ℕ} {P : Fin n → Expression}
    {U : Set Base} {O : Set LowJet} (hO : IsOpen O) (hP : ∀ l, (P l).SmoothCoeffs O)
    {G : Base → Space} {φ : Base → ℝ} {H J : Base → Fin 4 → ℂ}
    (hG : ContDiff ℝ ∞ G) (hφ : ContDiff ℝ ∞ φ)
    (hH : ContDiff ℝ ∞ H) (hJ : ContDiff ℝ ∞ J)
    (hQ : Set.MapsTo (lowJet G) U O) (ε τ t : ℝ) :
    ContDiffOn ℝ ∞ (quadraticMeanPair P ε G φ H J τ t) U := by
  have hs := fun l => conjugatedVariation_smooth (hP l) hG (pairPhases_smooth hφ hφ.neg)
    (pairDirections_smooth hH (starField_smooth hJ)) hO hQ τ 1 t
  have hh : ContDiffOn ℝ ∞ (fun p =>
      (conjugated P ε G (pairPhases φ (fun p => -φ p))
        (pairDirections H (starField J)) τ 1 (p, t)).re / 4) U :=
    (Complex.reCLM.contDiff.comp_contDiffOn
    (ContDiffOn.sum fun l _ => (hs l).const_smul (ε ^ (l.val + 1)))).div_const 4
  have he : quadraticMeanPair P ε G φ H J τ t =
      fun p => (conjugated P ε G (pairPhases φ (fun p => -φ p))
        (pairDirections H (starField J)) τ 1 (p, t)).re / 4 := by
    funext p
    exact quadraticMeanPair_eq P ε G hφ H hJ τ t p
  rw [he]
  exact hh
theorem supported_quadraticMean_difference {n : ℕ} {U : Set Base} {O Q : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (P : Fin n → Expression) (hP : ∀ l, (P l).SmoothCoeffs O)
    (m : ℕ) (B F : ℝ) (hB : 1 ≤ B) (hF : 0 ≤ F) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (G : Base → Space) (φ : Base → ℝ)
      (_hG : ContDiff ℝ ∞ G) (_hφ : ContDiff ℝ ∞ φ) (K : Compacts Base)
      (H J : SupportedField (F := Fin 4 → ℂ) K) (s : ℝ≥0) (τ ε A D : ℝ),
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 → 0 ≤ A → 0 ≤ D →
      Set.MapsTo (lowJet G) U Q → WeightedBound U s (m + order P) B (lowJet G) →
      (∀ v, WeightedBound U s (m + order P) F (fun p => fderiv ℝ φ p (coordinateVector v))) →
      supportedWeightedSeminorm K s (m + order P) H ≤ A →
      supportedWeightedSeminorm K s (m + order P) J ≤ A →
      supportedWeightedSeminorm K s (m + order P) (H - J) ≤ D →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        WeightedBound U s m (2 * E * ε * A * D / τ ^ loss P)
          (fun p => quadraticMeanCoefficient P ε G φ H τ t p -
            quadraticMeanCoefficient P ε G φ J τ t p) := by
  obtain ⟨E, hE, he⟩ := supported_quadraticMeanPair_bound hU hO hQ hQO P hP m B F hB hF
  refine ⟨E, hE, ?_⟩
  intro G φ hG hφ K H J s τ ε A D hτ hs hτs hs1 hε hε1 hA hD hGQ hGb hφb hH hJ hHJ t ht
  have h1 := he G φ hG hφ K (H - J) H s τ ε hτ hs hτs hs1 hε hε1 hGQ hGb hφb t ht
  have h2 := he G φ hG hφ K J (H - J) s τ ε hτ hs hτs hs1 hε hε1 hGQ hGb hφb t ht
  have h1' := h1.mono_const (show E * ε * supportedWeightedSeminorm K s _ (H - J) *
      supportedWeightedSeminorm K s _ H / τ ^ loss P ≤ E * ε * D * A / τ ^ loss P by gcongr)
  have h2' := h2.mono_const (show E * ε * supportedWeightedSeminorm K s _ J *
      supportedWeightedSeminorm K s _ (H - J) / τ ^ loss P ≤ E * ε * A * D / τ ^ loss P by gcongr)
  have hHQ : Set.MapsTo (lowJet G) U O := fun _ hx => hQO (hGQ hx)
  have hadd := h1'.add hU.uniqueDiffOn hs.le
    (quadraticMeanPair_smooth hO hP hG hφ (H - J).contDiff H.contDiff hHQ ε τ t)
    (quadraticMeanPair_smooth hO hP hG hφ J.contDiff (H - J).contDiff hHQ ε τ t) h2'
  have hfinal := hadd.congr (fun x _ =>
    quadraticMeanCoefficient_difference P ε G hφ (H := H) (K := J) H.contDiff J.contDiff τ t x)
  convert hfinal using 1
  ring
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates MixedExpression ModulatedJets
lemma MixedExpression.evalComplex_congr (e : MixedExpression) (G : Base → Space)
    (J K : JetData) (z : Base × ℝ)
    (h : ∀ i w a, J i w a z.1 = K i w a z.1) :
    e.evalComplex G J z = e.evalComplex G K z := by
  induction e with
  | coeff c => rfl
  | atom i w a e ih => simp only [evalComplex, h, ih]
  | add e f ihe ihf => simp only [evalComplex, ihe, ihf]
lemma quadraticComplex_zero_at (e : Expression) (G : Base → Space)
    (J K : DirectionJets) (z : Base × ℝ) (hJ : ∀ w a, J w a z.1 = 0) :
    quadraticComplex e G J K z = 0 := by
  have he : quadraticComplex e G J K z = quadraticComplex e G 0 K z := by
    apply MixedExpression.evalComplex_congr
    intro i w a
    fin_cases i
    · rfl
    · exact hJ w a
    · rfl
    · rfl
  rw [he]
  change quadraticComplexBilinear e G z 0 K = 0
  rw [map_zero, LinearMap.zero_apply]
lemma complexJet_zero_of_notMem {H : Base → Fin 4 → ℂ} {p : Base}
    (hp : p ∉ tsupport H) (w : List (Fin 2)) (a : Fin 4) : complexJet H w a p = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  exact fun hx => hp (((tsupport_iteratedDirectional (w.map coordinateVector) (fun p => H p a)).trans
    (tsupport_comp_subset (g := fun v : Fin 4 → ℂ => v a) rfl H)) hx)
namespace Perturbation
lemma quadraticMeanPair_zero_of_notMem {n : ℕ} (P : Fin n → Expression) (ε : ℝ)
    (G : Base → Space) (φ : Base → ℝ) (H J : Base → Fin 4 → ℂ)
    (τ t : ℝ) {p : Base} (hp : p ∉ tsupport H) :
    quadraticMeanPair P ε G φ H J τ t p = 0 := by
  have hp' : p ∉ tsupport (fun x => phase τ φ x • H x) :=
    fun hx => hp (tsupport_smul_subset_right (phase τ φ) H hx)
  apply Finset.sum_eq_zero
  intro l _
  rw [quadraticComplex_zero_at (P l) G _ _ (p, t)
    (fun w a => complexJet_zero_of_notMem hp' w a)]
  simp only [Complex.zero_re, mul_zero, zero_div]
lemma quadraticMeanPair_tsupport {n : ℕ} (P : Fin n → Expression) (ε : ℝ)
    (G : Base → Space) (φ : Base → ℝ) (H J : Base → Fin 4 → ℂ) (τ t : ℝ) :
    tsupport (quadraticMeanPair P ε G φ H J τ t) ⊆ tsupport H := by
  apply closure_minimal _ (isClosed_tsupport H)
  intro p hp
  by_contra hn
  exact hp (quadraticMeanPair_zero_of_notMem P ε G φ H J τ t hn)
lemma quadraticMeanCoefficient_tsupport {n : ℕ} (P : Fin n → Expression) (ε : ℝ)
    (G : Base → Space) {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {H : Base → Fin 4 → ℂ} (hH : ContDiff ℝ ∞ H) (τ t : ℝ) :
    tsupport (quadraticMeanCoefficient P ε G φ H τ t) ⊆ tsupport H := by
  have he : quadraticMeanCoefficient P ε G φ H τ t = quadraticMeanPair P ε G φ H H τ t := by
    funext p
    exact (quadraticMeanPair_self P ε G hφ hH τ t p).symm
  rw [he]
  exact quadraticMeanPair_tsupport P ε G φ H H τ t
public def polynomialMeanField {n : ℕ} {P : Fin n → Expression}
    {U : Set Base} {O : Set LowJet} (hU : IsOpen U) (hO : IsOpen O)
    (hP : ∀ l, (P l).SmoothCoeffs O) {G : Base → Space} {φ : Base → ℝ}
    (hG : ContDiff ℝ ∞ G) (hφ : ContDiff ℝ ∞ φ)
    (hQ : Set.MapsTo (lowJet G) U O) (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    (H : SupportedField (F := Fin 4 → ℂ) K) (ε τ t : ℝ) : SupportedField (F := ℝ) K :=
  let hs := (quadraticMeanCoefficient_tsupport P ε G hφ H.contDiff τ t).trans H.tsupport_subset
  ContDiffMapSupportedIn.of_support_subset
    (contDiff_of_tsupport_subset hU (hs.trans hKU)
      (quadraticMeanCoefficient_smooth hO hP hG hφ H.contDiff hQ ε τ t))
    (subset_closure.trans hs)
end Perturbation
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial
open MixedExpression ModulatedJets
lemma half_second_variation_sum {ι : Type*} [Fintype ι]
    (e : Expression) (G : Base → Space) (H : ι → Base → Fin 4 → ℂ)
    (hH : ∀ i, ContDiff ℝ ∞ (H i)) (z : Base × ℝ) :
    (1 / 2 : ℝ) * (e.variations 1).eval
      ![G, realField (fun p => ∑ i, H i p), realField (fun p => ∑ i, H i p), 0] z =
      (∑ i, ∑ j, (quadraticComplex e G (complexJet (H i)) (complexJet (H j)) z).re / 4) +
      ∑ i, ∑ j, (quadraticComplex e G (complexJet (H i))
        (starDirectionJets (complexJet (H j))) z).re / 4 := by
  have hsum : ContDiff ℝ ∞ (fun p => ∑ i, H i p) := ContDiff.sum (fun i _ => hH i)
  rw [half_second_variation_real e G hsum, complexJet_sum Finset.univ H (fun i _ => hH i),
    starDirectionJets_sum, quadraticComplex_sum, quadraticComplex_sum]
  simp only [Complex.re_sum, Finset.sum_div, add_div]
public def oscillatorySum {ι : Type*} [Fintype ι] (τ : ℝ) (φ : ι → Base → ℝ)
    (H : ι → Base → Fin 4 → ℂ) : Base → Fin 4 → ℂ :=
  fun p => ∑ i, phase τ (φ i) p • H i p
theorem half_second_variation_phases {ι : Type*} [Fintype ι]
    (e : Expression) (G : Base → Space) (φ : ι → Base → ℝ) (H : ι → Base → Fin 4 → ℂ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hH : ∀ i, ContDiff ℝ ∞ (H i)) (τ : ℝ) (z : Base × ℝ) :
    (1 / 2 : ℝ) * (e.variations 1).eval
      ![G, realField (oscillatorySum τ φ H), realField (oscillatorySum τ φ H), 0] z =
      (∑ i, ∑ j, ((phase τ (φ i) z.1 * phase τ (φ j) z.1) *
        conjugatedVariation e G (pairPhases (φ i) (φ j)) (pairDirections (H i) (H j)) τ 1 z).re / 4) +
      ∑ i, ∑ j, ((phase τ (φ i) z.1 * phase τ (fun p => -φ j p) z.1) *
        conjugatedVariation e G (pairPhases (φ i) (fun p => -φ j p))
          (pairDirections (H i) (starField (H j))) τ 1 z).re / 4 := by
  have hsm (i : ι) : ContDiff ℝ ∞ (fun p => phase τ (φ i) p • H i p) :=
    (phase_smooth (hφ i) τ).smul (hH i)
  rw [show oscillatorySum τ φ H = fun p => ∑ i, phase τ (φ i) p • H i p from rfl,
    half_second_variation_sum e G _ hsm]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [quadraticComplex_phase_factor]
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← complexJet_starField (hsm j), starField_phase, quadraticComplex_phase_factor]
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial
open MixedExpression ModulatedJets
namespace Perturbation
public def quadraticPhaseCoefficient {n : ℕ} (P : Fin n → Expression) (ε : ℝ)
    (G : Base → Space) (φ ψ : Base → ℝ) (H K : Base → Fin 4 → ℂ)
    (τ t : ℝ) (p : Base) : ℂ :=
  conjugated P ε G (pairPhases φ ψ) (pairDirections H K) τ 1 (p, t) / 4
lemma phase_mul (τ : ℝ) (φ ψ : Base → ℝ) (p : Base) :
    phase τ φ p * phase τ ψ p = phase τ (fun x => φ x + ψ x) p := by
  simp only [phase, Complex.ofReal_add, mul_add, Complex.exp_add]
public def quadraticOscillation {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Fin n → Expression) (ε : ℝ) (G : Base → Space)
    (φ : ι → Base → ℝ) (H : ι → Base → Fin 4 → ℂ) (τ t : ℝ) (p : Base) : ℝ :=
  (∑ i, ∑ j, (phase τ (fun x => φ i x + φ j x) p *
    quadraticPhaseCoefficient P ε G (φ i) (φ j) (H i) (H j) τ t p).re) +
  ∑ i, ∑ j ∈ Finset.univ.erase i,
    (phase τ (fun x => φ i x - φ j x) p *
      quadraticPhaseCoefficient P ε G (φ i) (fun x => -φ j x)
        (H i) (starField (H j)) τ t p).re
lemma quadraticMeanCoefficient_eq_phaseCoefficient {n : ℕ}
    (P : Fin n → Expression) (ε : ℝ) (G : Base → Space)
    (φ : Base → ℝ) (H : Base → Fin 4 → ℂ) (τ t : ℝ) (p : Base) :
    quadraticMeanCoefficient P ε G φ H τ t p =
      (quadraticPhaseCoefficient P ε G φ (fun x => -φ x) H (starField H) τ t p).re := by
  simp only [quadraticMeanCoefficient, quadraticPhaseCoefficient, Complex.div_ofNat_re]
lemma quadraticPhaseCoefficient_oscillation {n : ℕ}
    (P : Fin n → Expression) (ε : ℝ) (G : Base → Space)
    (φ ψ : Base → ℝ) (H K : Base → Fin 4 → ℂ) (τ : ℝ) (z : Base × ℝ) :
    (phase τ (fun x => φ x + ψ x) z.1 *
      quadraticPhaseCoefficient P ε G φ ψ H K τ z.2 z.1).re =
    ∑ l, ε ^ (l.val + 1) *
      ((phase τ φ z.1 * phase τ ψ z.1) *
        conjugatedVariation (P l) G (pairPhases φ ψ) (pairDirections H K) τ 1 z).re / 4 := by
  rw [← phase_mul]
  simp only [quadraticPhaseCoefficient, conjugated, div_eq_mul_inv, Finset.mul_sum,
    Finset.sum_mul, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro l hl
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.inv_re, Complex.inv_im,
    Complex.normSq_ofNat]
  norm_num
  ring
lemma weighted_half_second_variation_phases {n : ℕ} {ι : Type*} [Fintype ι]
    (P : Fin n → Expression) (ε : ℝ) (G : Base → Space)
    (φ : ι → Base → ℝ) (H : ι → Base → Fin 4 → ℂ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hH : ∀ i, ContDiff ℝ ∞ (H i))
    (τ : ℝ) (z : Base × ℝ) :
    (∑ l : Fin n, ε ^ (l.val + 1) * ((1 / 2 : ℝ) * ((P l).variations 1).eval
      ![G, realField (oscillatorySum τ φ H), realField (oscillatorySum τ φ H), 0] z)) =
    (∑ i, ∑ j, (phase τ (fun x => φ i x + φ j x) z.1 *
      quadraticPhaseCoefficient P ε G (φ i) (φ j) (H i) (H j) τ z.2 z.1).re) +
    ∑ i, ∑ j, (phase τ (fun x => φ i x - φ j x) z.1 *
      quadraticPhaseCoefficient P ε G (φ i) (fun x => -φ j x)
        (H i) (starField (H j)) τ z.2 z.1).re := by
  classical
  simp only [half_second_variation_phases _ G φ H hφ hH τ z,
    mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1 <;> rw [Finset.sum_comm] <;> apply Finset.sum_congr rfl <;> intro i hi <;>
    rw [Finset.sum_comm] <;> apply Finset.sum_congr rfl <;> intro j hj
  · simpa only [mul_div_assoc] using (quadraticPhaseCoefficient_oscillation P ε G (φ i) (φ j) (H i) (H j) τ z).symm
  · simpa only [mul_div_assoc, sub_eq_add_neg] using (quadraticPhaseCoefficient_oscillation P ε G (φ i) (fun x => -φ j x)
      (H i) (starField (H j)) τ z).symm
theorem quadratic_zero_phase_expansion {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Fin n → Expression) (ε : ℝ) (G : Base → Space)
    (φ : ι → Base → ℝ) (H : ι → Base → Fin 4 → ℂ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hH : ∀ i, ContDiff ℝ ∞ (H i))
    (τ t : ℝ) (p : Base) :
    (∑ l : Fin n, ε ^ (l.val + 1) * ((1 / 2 : ℝ) * ((P l).variations 1).eval
      ![G, realField (oscillatorySum τ φ H), realField (oscillatorySum τ φ H), 0] (p,t))) =
    (∑ i, quadraticMeanCoefficient P ε G (φ i) (H i) τ t p) +
      quadraticOscillation P ε G φ H τ t p := by
  rw [weighted_half_second_variation_phases P ε G φ H hφ hH τ (p,t)]
  have hrow (i : ι) :
      (∑ j, (phase τ (fun x => φ i x - φ j x) p *
        quadraticPhaseCoefficient P ε G (φ i) (fun x => -φ j x)
          (H i) (starField (H j)) τ t p).re) =
      quadraticMeanCoefficient P ε G (φ i) (H i) τ t p +
      ∑ j ∈ Finset.univ.erase i, (phase τ (fun x => φ i x - φ j x) p *
        quadraticPhaseCoefficient P ε G (φ i) (fun x => -φ j x)
          (H i) (starField (H j)) τ t p).re := by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
    have hz : phase τ (fun _ : Base => (0 : ℝ)) p = 1 := by simp [phase]
    simp only [sub_self, hz, one_mul, quadraticMeanCoefficient_eq_phaseCoefficient]
    ring
  simp only [hrow, Finset.sum_add_distrib, quadraticOscillation]
  ring
end Perturbation
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial
open MixedExpression ModulatedJets WeightedEstimates
lemma quadraticComplex_zero_right_at (e : Expression) (G : Base → Space)
    (J K : DirectionJets) (z : Base × ℝ) (hK : ∀ w a, K w a z.1 = 0) :
    quadraticComplex e G J K z = 0 := by
  have he : quadraticComplex e G J K z = quadraticComplex e G J 0 z := by
    apply MixedExpression.evalComplex_congr
    intro i w a
    fin_cases i
    · rfl
    · rfl
    · exact hK w a
    · rfl
  rw [he]
  change quadraticComplexBilinear e G z J 0 = 0
  exact map_zero _
namespace Perturbation
lemma quadraticPhaseCoefficient_smooth {n : ℕ} {P : Fin n → Expression}
    {U : Set Base} {O : Set LowJet} (hO : IsOpen O) (hP : ∀ l, (P l).SmoothCoeffs O)
    {G : Base → Space} {φ ψ : Base → ℝ} {H K : Base → Fin 4 → ℂ}
    (hG : ContDiff ℝ ∞ G) (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K)
    (hQ : Set.MapsTo (lowJet G) U O) (ε τ t : ℝ) :
    ContDiffOn ℝ ∞ (quadraticPhaseCoefficient P ε G φ ψ H K τ t) U := by
  exact (ContDiffOn.sum fun l _ =>
    (conjugatedVariation_smooth (hP l) hG (pairPhases_smooth hφ hψ)
      (pairDirections_smooth hH hK) hO hQ τ 1 t).const_smul _).div_const 4
lemma quadraticPhaseCoefficient_zero_of_notMem {n : ℕ} (P : Fin n → Expression) (ε : ℝ)
    (G : Base → Space) (φ ψ : Base → ℝ) (H K : Base → Fin 4 → ℂ)
    (τ t : ℝ) {p : Base} (hp : p ∉ tsupport H ∩ tsupport K) :
    quadraticPhaseCoefficient P ε G φ ψ H K τ t p = 0 := by
  have hz (l : Fin n) : conjugatedVariation (P l) G (pairPhases φ ψ)
      (pairDirections H K) τ 1 (p,t) = 0 := by
    have hn : phase τ φ p * phase τ ψ p ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    have he : quadraticComplex (P l) G (complexJet (fun x => phase τ φ x • H x))
        (complexJet (fun x => phase τ ψ x • K x)) (p,t) = 0 := by
      by_cases hH : p ∈ tsupport H
      · have hK : p ∉ tsupport K := fun hk => hp ⟨hH, hk⟩
        have hk : p ∉ tsupport (fun x => phase τ ψ x • K x) :=
          fun hx => hK (tsupport_smul_subset_right (phase τ ψ) K hx)
        exact quadraticComplex_zero_right_at (P l) G _ _ _
          (fun w a => complexJet_zero_of_notMem hk w a)
      · have hh : p ∉ tsupport (fun x => phase τ φ x • H x) :=
          fun hx => hH (tsupport_smul_subset_right (phase τ φ) H hx)
        exact quadraticComplex_zero_at (P l) G _ _ _
          (fun w a => complexJet_zero_of_notMem hh w a)
    rw [quadraticComplex_phase_factor] at he
    exact (mul_eq_zero.mp he).resolve_left hn
  simp only [quadraticPhaseCoefficient, conjugated, hz, smul_zero, Finset.sum_const_zero,
    zero_div]
lemma quadraticPhaseCoefficient_tsupport {n : ℕ} (P : Fin n → Expression) (ε : ℝ)
    (G : Base → Space) (φ ψ : Base → ℝ) (H K : Base → Fin 4 → ℂ) (τ t : ℝ) :
    tsupport (quadraticPhaseCoefficient P ε G φ ψ H K τ t) ⊆ tsupport H ∩ tsupport K := by
  apply closure_minimal _ ((isClosed_tsupport H).inter (isClosed_tsupport K))
  intro p hp
  by_contra hn
  exact hp (quadraticPhaseCoefficient_zero_of_notMem P ε G φ ψ H K τ t hn)
public def polynomialPhaseField {n : ℕ} {P : Fin n → Expression}
    {U : Set Base} {O : Set LowJet} (hU : IsOpen U) (hO : IsOpen O)
    (hP : ∀ l, (P l).SmoothCoeffs O) {G : Base → Space} {φ ψ : Base → ℝ}
    (hG : ContDiff ℝ ∞ G) (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hQ : Set.MapsTo (lowJet G) U O) (C : Compacts Base) (hCU : (C : Set Base) ⊆ U)
    (H K : Base → Fin 4 → ℂ) (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K)
    (hC : tsupport H ∩ tsupport K ⊆ C) (ε τ t : ℝ) : SupportedField (F := ℂ) C :=
  let hs := (quadraticPhaseCoefficient_tsupport P ε G φ ψ H K τ t).trans hC
  ContDiffMapSupportedIn.of_support_subset
    (contDiff_of_tsupport_subset hU (hs.trans hCU)
      (quadraticPhaseCoefficient_smooth hO hP hG hφ hψ hH hK hQ ε τ t))
    (subset_closure.trans hs)
end Perturbation
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open ModulatedJets
public def quadraticFamilyPhase {ι : Type*} (φ : ι → Base → ℝ) :
    RealModes.QuadraticLabel ι → Base → ℝ
  | .inl i => fun p => 2 * φ i p
  | .inr ⟨i, j, b⟩ => if b then (fun p => φ i p - φ j p) else (fun p => φ i p + φ j p)
public def quadraticFamilyCoefficient {n : ℕ} {ι : Type*}
    (P : Fin n → Expression) (ε : ℝ) (G : Base → Space)
    (φ : ι → Base → ℝ) (H : ι → Base → Fin 4 → ℂ) (τ t : ℝ) :
    RealModes.QuadraticLabel ι → Base → ℂ
  | .inl i => quadraticPhaseCoefficient P ε G (φ i) (φ i) (H i) (H i) τ t
  | .inr ⟨i, j, b⟩ => if b then
      quadraticPhaseCoefficient P ε G (φ i) (fun p => -φ j p) (H i) (starField (H j)) τ t
    else quadraticPhaseCoefficient P ε G (φ i) (φ j) (H i) (H j) τ t
public def quadraticFamilySupport {ι : Type*} (S : ι → Set Base) :
    RealModes.QuadraticLabel ι → Set Base
  | .inl i => S i
  | .inr ⟨i, j, _⟩ => S i ∩ S j
lemma starField_tsupport (H : Base → Fin 4 → ℂ) : tsupport (starField H) ⊆ tsupport H := by
  apply closure_minimal _ (isClosed_tsupport H)
  intro p hp
  by_contra hn
  apply hp
  funext a
  simp only [starField, image_eq_zero_of_notMem_tsupport hn, Pi.zero_apply, star_zero]
lemma quadraticFamilyCoefficient_tsupport {n : ℕ} {ι : Type*}
    (P : Fin n → Expression) (ε : ℝ) (G : Base → Space)
    (φ : ι → Base → ℝ) (H : ι → Base → Fin 4 → ℂ) (τ t : ℝ)
    {S : ι → Set Base} (hH : ∀ i, tsupport (H i) ⊆ S i) :
    ∀ l, tsupport (quadraticFamilyCoefficient P ε G φ H τ t l) ⊆ quadraticFamilySupport S l := by
  intro l
  rcases l with i | ⟨i,j,b⟩
  · exact (quadraticPhaseCoefficient_tsupport P ε G (φ i) (φ i) (H i) (H i) τ t).trans
      (fun _ hp => hH i hp.1)
  · cases b
    · exact (quadraticPhaseCoefficient_tsupport P ε G (φ i) (φ j) (H i) (H j) τ t).trans
        (Set.inter_subset_inter (hH i) (hH j))
    · exact (quadraticPhaseCoefficient_tsupport P ε G (φ i) (fun p => -φ j p)
        (H i) (starField (H j)) τ t).trans
        (Set.inter_subset_inter (hH i) ((starField_tsupport (H j)).trans (hH j)))
theorem quadraticOscillation_eq_family {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Fin n → Expression) (ε : ℝ) (G : Base → Space)
    (φ : ι → Base → ℝ) (H : ι → Base → Fin 4 → ℂ) (τ t : ℝ) (p : Base) :
    quadraticOscillation P ε G φ H τ t p =
      ∑ l : RealModes.QuadraticLabel ι,
        (phase τ (quadraticFamilyPhase φ l) p * quadraticFamilyCoefficient P ε G φ H τ t l p).re := by
  have hsplit (i : ι) :
      (∑ j, (phase τ (fun x => φ i x + φ j x) p *
        quadraticPhaseCoefficient P ε G (φ i) (φ j) (H i) (H j) τ t p).re) =
      (phase τ (fun x => 2 * φ i x) p *
        quadraticPhaseCoefficient P ε G (φ i) (φ i) (H i) (H i) τ t p).re +
      ∑ j ∈ Finset.univ.erase i, (phase τ (fun x => φ i x + φ j x) p *
        quadraticPhaseCoefficient P ε G (φ i) (φ j) (H i) (H j) τ t p).re := by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
    have hh : (fun x => φ i x + φ i x) = (fun x => 2 * φ i x) := by funext x; ring
    rw [hh, add_comm]
  rw [quadraticOscillation, Fintype.sum_sum_type]
  simp only [hsplit, Finset.sum_add_distrib]
  change _ = _ + ∑ l : Σ i : ι, {j : ι // j ≠ i} × Bool, _
  rw [Fintype.sum_sigma]
  have hcross :
      (∑ i, ∑ j ∈ Finset.univ.erase i, (phase τ (fun x => φ i x + φ j x) p *
        quadraticPhaseCoefficient P ε G (φ i) (φ j) (H i) (H j) τ t p).re) +
      (∑ i, ∑ j ∈ Finset.univ.erase i, (phase τ (fun x => φ i x - φ j x) p *
        quadraticPhaseCoefficient P ε G (φ i) (fun x => -φ j x) (H i) (starField (H j)) τ t p).re) =
      ∑ i, ∑ l : {j : ι // j ≠ i} × Bool,
        (phase τ (quadraticFamilyPhase φ (.inr ⟨i,l⟩)) p *
          quadraticFamilyCoefficient P ε G φ H τ t (.inr ⟨i,l⟩) p).re := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    trans ∑ j : {j : ι // j ≠ i},
      ((phase τ (fun x => φ i x + φ j x) p *
        quadraticPhaseCoefficient P ε G (φ i) (φ j) (H i) (H j) τ t p).re +
       (phase τ (fun x => φ i x - φ j x) p *
        quadraticPhaseCoefficient P ε G (φ i) (fun x => -φ j x)
          (H i) (starField (H j)) τ t p).re)
    · exact Finset.sum_subtype (Finset.univ.erase i) (fun j => by simp) _
    apply Finset.sum_congr rfl
    intro j hj
    rw [Fintype.sum_bool]
    simp only [quadraticFamilyPhase, quadraticFamilyCoefficient, Bool.false_eq_true, ↓reduceIte]
    ring
  change (_ + _) + _ = _ + _
  rw [add_assoc, hcross]
  rfl
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open MixedExpression ModulatedJets
public abbrev coordinatePhase (φ : Base → ℝ) : SmallModes.Base → ℝ := φ ∘ planeCoordinateIsometry.symm
public abbrev coordinateAmplitude (H : Base → Fin 4 → ℂ) : SmallModes.Field 4 := H ∘ planeCoordinateIsometry.symm
lemma coordinate_phase_value (τ : ℝ) (φ : Base → ℝ) (x : Base) :
    QuadraticMean.phase (φ x / τ) = phase τ φ x := by
  simp only [QuadraticMean.phase, phase, Complex.ofReal_div]
  congr 1
  ring
lemma real_oscillatorySum_coordinates {ι : Type*} [Fintype ι]
    (τ : ℝ) (φ : ι → Base → ℝ) (H : ι → Base → Fin 4 → ℂ) :
    realField (oscillatorySum τ φ H) =
      QuadraticMean.sumDisplacement τ (fun i => coordinatePhase (φ i))
        (fun i => coordinateAmplitude (H i)) ∘ planeCoordinateIsometry := by
  funext x a
  simp only [realField, oscillatorySum, Finset.sum_apply, Complex.re_sum,
    QuadraticMean.sumDisplacement, Function.comp_apply, QuadraticMean.displacement,
    QuadraticMean.realMode, QuadraticMean.realPart, coordinatePhase, coordinateAmplitude,
    planeCoordinateIsometry.symm_apply_apply, Pi.smul_apply, smul_eq_mul, coordinate_phase_value]
lemma coordinate_quadratic_phase {ι : Type*} (φ : ι → Base → ℝ)
    (l : RealModes.QuadraticLabel ι) (x : SmallModes.Base) :
    quadraticFamilyPhase φ l (planeCoordinateIsometry.symm x) =
      RealModes.quadraticPhase (fun i => coordinatePhase (φ i)) l x := by
  rcases l with i | ⟨i,j,b⟩
  · rfl
  · cases b <;> rfl
public def coordinateQuadraticPolynomial {n : ℕ} (P : Fin 3 → Fin n → Expression) (ε : ℝ)
    (G : Base → Space) (X : RealModes.RField 4) (t : ℝ) : SmallModes.Base → Fin 3 → ℝ :=
  fun p k => ∑ l, ε ^ (l.val + 1) * ((1 / 2 : ℝ) * ((P k l).variations 1).eval
    ![G, X ∘ planeCoordinateIsometry, X ∘ planeCoordinateIsometry, 0] (planeCoordinateIsometry.symm p,t))
public def coordinateQuadraticMean {n : ℕ} {ι : Type*} [Fintype ι]
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) (G : Base → Space)
    (φ : ι → Base → ℝ) (H : ι → Base → Fin 4 → ℂ) (τ t : ℝ) :
    SmallModes.Base → Fin 3 → ℝ :=
  fun p k => ∑ i, quadraticMeanCoefficient (P k) ε G (φ i) (H i) τ t (planeCoordinateIsometry.symm p)
public def coordinateQuadraticCoefficient {n : ℕ} {ι : Type*}
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) (G : Base → Space)
    (φ : ι → Base → ℝ) (H : ι → Base → Fin 4 → ℂ) (τ t : ℝ)
    (l : RealModes.QuadraticLabel ι) : SmallModes.Tensor :=
  fun p k => quadraticFamilyCoefficient (P k) ε G φ H τ t l (planeCoordinateIsometry.symm p)
theorem coordinate_quadratic_polynomial_expansion {n : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) (G : Base → Space)
    (φ : ι → Base → ℝ) (H : ι → Base → Fin 4 → ℂ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hH : ∀ i, ContDiff ℝ ∞ (H i)) (τ t : ℝ) :
    let X := QuadraticMean.sumDisplacement τ (fun i => coordinatePhase (φ i))
      (fun i => coordinateAmplitude (H i))
    coordinateQuadraticPolynomial P ε G X t =
      coordinateQuadraticMean P ε G φ H τ t +
        fun p => ∑ l : RealModes.QuadraticLabel ι,
          QuadraticMean.displacement τ
            (RealModes.quadraticPhase (fun i => coordinatePhase (φ i)) l)
            (coordinateQuadraticCoefficient P ε G φ H τ t l) p := by
  dsimp only
  funext p k
  unfold coordinateQuadraticPolynomial
  rw [← real_oscillatorySum_coordinates τ φ H]
  rw [quadratic_zero_phase_expansion (P k) ε G φ H hφ hH τ t (planeCoordinateIsometry.symm p),
    quadraticOscillation_eq_family]
  simp only [Pi.add_apply, Finset.sum_apply, coordinateQuadraticMean]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  simp only [QuadraticMean.displacement, QuadraticMean.realMode, QuadraticMean.realPart,
    Pi.smul_apply, smul_eq_mul, coordinateQuadraticCoefficient]
  rw [← coordinate_quadratic_phase φ l p]
  exact congrArg Complex.re (congrArg (fun z : ℂ => z *
    quadraticFamilyCoefficient (P k) ε G φ H τ t l (planeCoordinateIsometry.symm p))
      (coordinate_phase_value τ (quadraticFamilyPhase φ l) (planeCoordinateIsometry.symm p))).symm
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates ModulatedJets
variable {n : ℕ} {U : Set Base} {O : Set LowJet} {G : Base → Space}
public def phaseCoordinatePolynomialOperator (hO : IsOpen O) (hU : IsOpen U)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k l, (P k l).SmoothCoeffs O)
    (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) U O)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ ε : ℝ) :
    SupportedField (F := Fin 4 → ℂ) (modeSupport K) →ₗ[ℝ]
      SupportedField (F := PhaseMean.ComplexTensor) (modeSupport K) :=
  transportSupportedLM planeCoordinateIsometry K
    (tensorConjugatedLM hO hU P hP hG hQ K hKU hφ τ ε 0)
theorem phaseCoordinatePolynomialOperator_bounds {Q : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k l, (P k l).SmoothCoeffs O)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    (B F : ℕ → ℝ) (hB : ∀ m, 1 ≤ B m) (hF : ∀ m, 0 ≤ F m) :
    ∃ D : ℕ → ℝ, (∀ m, 0 ≤ D m) ∧ ∀ (G : Base → Space) (φ : Base → ℝ)
      (hG : ContDiff ℝ ∞ G) (hφ : ContDiff ℝ ∞ φ)
      (hGQ : Set.MapsTo (lowJet G) U Q) (s : ℝ≥0) (τ ε : ℝ),
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 →
      (∀ m, WeightedBound U s (m + tensorOrder P) (B m) (lowJet G)) →
      (∀ m v, WeightedBound U s (m + tensorOrder P) (F m)
        (fun p => fderiv ℝ φ p (coordinateVector v))) →
      ∀ m Z, supportedWeightedSeminorm (modeSupport K) s m
        (phaseCoordinatePolynomialOperator hO hU P hP hG (fun _ hp => hQO (hGQ hp))
          K hKU hφ τ ε Z) ≤
        ε / τ ^ tensorLoss P * D m * supportedWeightedSeminorm (modeSupport K) s (m + tensorOrder P) Z := by
  have hex (m : ℕ) := tensorConjugatedLM_bound hU hO hQ hQO P hP K hKU m (B m) (F m) (hB m) (hF m)
  choose D hD hd using hex
  refine ⟨D,hD,?_⟩
  intro G φ hG hφ hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb hφb m Z
  have hl := hd m G φ hG hφ hGQ s τ ε hτ hs hτs hs1 hε hε1
    (hGb m) (hφb m) 0 (by simp)
  have ht := transportSupportedLM_bound planeCoordinateIsometry K
    (tensorConjugatedLM hO hU P hP hG (fun _ hp => hQO (hGQ hp)) K hKU hφ τ ε 0)
    hs m (m + tensorOrder P) (D m * ε / τ ^ tensorLoss P) hl Z
  change supportedWeightedSeminorm _ s m (transportSupportedLM planeCoordinateIsometry K _ Z) ≤ _
  convert ht using 1
  ring
lemma phaseCoordinatePolynomialOperator_realization
    (hO : IsOpen O) (hU : IsOpen U) (P : Fin 3 → Fin n → Expression)
    (hP : ∀ k l, (P k l).SmoothCoeffs O) (hG : ContDiff ℝ ∞ G)
    (hQ : Set.MapsTo (lowJet G) U O) (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ ε : ℝ)
    (Z : SupportedField (F := Fin 4 → ℂ) (modeSupport K)) :
    coordinateRealLinearized P ε G (QuadraticMean.displacement τ (coordinatePhase φ) Z) 0 =
      QuadraticMean.displacement τ (coordinatePhase φ)
        (phaseCoordinatePolynomialOperator hO hU P hP hG hQ K hKU hφ τ ε Z) := by
  let H := (supportedCoordinateEquiv planeCoordinateIsometry K).symm Z
  have hf : QuadraticMean.displacement τ (coordinatePhase φ) Z ∘ planeCoordinateIsometry =
      realField (fun x => phase τ φ x • H x) := by
    funext x a
    change (QuadraticMean.phase (φ (planeCoordinateIsometry.symm (planeCoordinateIsometry x)) / τ) *
      Z (planeCoordinateIsometry x) a).re = (phase τ φ x * H x a).re
    rw [planeCoordinateIsometry.symm_apply_apply, coordinate_phase_value]
    rfl
  funext p k
  change linearized (P k) ε G
      (QuadraticMean.displacement τ (coordinatePhase φ) Z ∘ planeCoordinateIsometry) 0
      (planeCoordinateIsometry.symm p) =
    (QuadraticMean.phase (φ (planeCoordinateIsometry.symm p) / τ) *
      conjugatedLM hO hU (P k) (hP k) hG hQ K hKU hφ τ ε 0 H (planeCoordinateIsometry.symm p)).re
  rw [coordinate_phase_value, hf, conjugatedLM_realization hO hU (P k) (hP k) hG hQ K hKU hφ τ ε 0 H]
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean
variable {n : ℕ} {U : Set Base} {O : Set LowJet} {G : Base → Space}
lemma chart_displacement_pull (e : OpenPartialHomeomorph SmallModes.Base SmallModes.Base)
    (he : ContDiffOn ℝ ∞ e e.source) (K : Compacts SmallModes.Base)
    (hK : (K : Set SmallModes.Base) ⊆ e.source) (φ : SmallModes.Base → ℝ)
    (hphase : ∀ x ∈ e.source, (e x).1 = φ x) (τ : ℝ)
    (Z : SupportedField (F := Fin 4 → ℂ) (chartSupport e K hK))
    {y : SmallModes.Base} (hy : y ∈ e.target) :
    QuadraticMean.displacement τ φ (chartPull e he K hK Z) (e.symm y) =
      RealModes.realOsc τ Z y := by
  rw [RealModes.realOsc_eq_displacement]
  have hp := hphase (e.symm y) (e.map_target hy)
  rw [e.right_inv hy] at hp
  have hz : chartPull e he K hK Z (e.symm y) = Z y := by
    rw [chartPull_apply, Set.indicator_of_mem (e.map_target hy)]
    simp only [Function.comp_apply, e.right_inv hy]
  simp only [QuadraticMean.displacement, ← hp, hz]
public def phaseChartPolynomialOperator (hO : IsOpen O) (hU : IsOpen U)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k l, (P k l).SmoothCoeffs O)
    (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) U O)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ ε : ℝ)
    (e : OpenPartialHomeomorph SmallModes.Base SmallModes.Base)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hKe : (modeSupport K : Set SmallModes.Base) ⊆ e.source) :
    SupportedField (F := Fin 4 → ℂ) (chartSupport e (modeSupport K) hKe) →ₗ[ℝ]
      SupportedField (F := ComplexTensor) (chartSupport e (modeSupport K) hKe) :=
  chartTensorTransportLM e (modeSupport K) hKe he hi
    (phaseCoordinatePolynomialOperator hO hU P hP hG hQ K hKU hφ τ ε)
lemma phaseChartPolynomialOperator_realization
    (hO : IsOpen O) (hU : IsOpen U) (P : Fin 3 → Fin n → Expression)
    (hP : ∀ k l, (P k l).SmoothCoeffs O) (hG : ContDiff ℝ ∞ G)
    (hQ : Set.MapsTo (lowJet G) U O) (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ ε : ℝ)
    (e : OpenPartialHomeomorph SmallModes.Base SmallModes.Base)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hKe : (modeSupport K : Set SmallModes.Base) ⊆ e.source)
    (hphase : ∀ x ∈ e.source, (e x).1 = coordinatePhase φ x)
    (Z : SupportedField (F := Fin 4 → ℂ) (chartSupport e (modeSupport K) hKe))
    {y : SmallModes.Base} (hy : y ∈ e.target) :
    let X := QuadraticMean.displacement τ (coordinatePhase φ) (chartPull e he (modeSupport K) hKe Z)
    pullbackField e.symm y (coordinateRealLinearized P ε G X 0 (e.symm y)) =
      RealModes.realOsc τ (phaseChartPolynomialOperator hO hU P hP hG hQ K hKU hφ τ ε e he hi hKe Z) y := by
  dsimp only
  rw [phaseCoordinatePolynomialOperator_realization hO hU P hP hG hQ K hKU hφ τ ε]
  have hp := hphase (e.symm y) (e.map_target hy)
  rw [e.right_inv hy] at hp
  rw [RealModes.realOsc_eq_displacement]
  change pullbackField e.symm y (QuadraticMean.realMode (coordinatePhase φ (e.symm y) / τ)
      ((phaseCoordinatePolynomialOperator hO hU P hP hG hQ K hKU hφ τ ε)
        (chartPull e he (modeSupport K) hKe Z) (e.symm y))) =
    QuadraticMean.realMode (y.1 / τ)
      (tensorChartPush e hi (modeSupport K) hKe
        ((phaseCoordinatePolynomialOperator hO hU P hP hG hQ K hKU hφ τ ε)
          (chartPull e he (modeSupport K) hKe Z)) y)
  rw [tensorChartPush_apply, Set.indicator_of_mem hy, ← hp]
  exact (realMode_complexPullback (fderiv ℝ e.symm y) _ _).symm
lemma chart_metric_linearized (e : OpenPartialHomeomorph SmallModes.Base SmallModes.Base)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (K : Compacts SmallModes.Base) (hK : (K : Set SmallModes.Base) ⊆ e.source)
    {F : RealModes.RField 4} (hF : ContDiff ℝ ∞ F) {φ : SmallModes.Base → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hphase : ∀ x ∈ e.source, (e x).1 = φ x) (τ : ℝ)
    (Z : SupportedField (F := Fin 4 → ℂ) (chartSupport e K hK))
    {y : SmallModes.Base} (hy : y ∈ e.target) :
    let X := QuadraticMean.displacement τ φ (chartPull e he K hK Z)
    pullbackField e.symm y (RealModes.realLinearizedTensor F X (e.symm y)) =
      RealModes.realLinearizedTensor (F ∘ e.symm) (RealModes.realOsc τ Z) y := by
  let X := QuadraticMean.displacement τ φ (chartPull e he K hK Z)
  have hX : ContDiff ℝ ∞ X := contDiffOn_univ.mp
    (RealModes.contDiffOn_displacement hφ.contDiffOn (chartPull e he K hK Z).contDiff.contDiffOn τ)
  have hid : X ∘ e.symm =ᶠ[nhds y] RealModes.realOsc τ Z := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact chart_displacement_pull e he K hK φ hphase τ Z hz
  have hc := RealModes.realLinearizedTensor_comp (hF.differentiable (by simp) _)
    (hX.differentiable (by simp) _) ((hi.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp))
  exact hc.symm.trans (RealModes.realLinearizedTensor_congr_right hid)
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.RealModes
lemma realOsc_add_value {n : ℕ} (τ : ℝ) (Z W : SmallModes.Field n) (p : SmallModes.Base) :
    realOsc τ (Z + W) p = realOsc τ Z p + realOsc τ W p := by
  ext k
  simp [realOsc, SmallModes.oscillate, QuadraticMean.realPart, mul_add]
lemma realLinearized_conjugated_value {n : ℕ} {F : RField n} {Z : SmallModes.Field n}
    {p : SmallModes.Base} (hF : DifferentiableAt ℝ F p) (hZ : DifferentiableAt ℝ Z p) (τ : ℝ) :
    realLinearizedTensor F (realOsc τ Z) p =
      realOsc τ (SmallModes.conjugatedD τ (fun q => complexify (F q)) Z) p := by
  have hr := realLinearized_residual hF hZ τ (0 : SmallModes.Tensor)
  have hz : realOsc τ (0 : SmallModes.Tensor) p = 0 := by
    ext k
    simp [realOsc, SmallModes.oscillate, QuadraticMean.realPart]
  rw [hz, sub_zero] at hr
  have he : SmallModes.residual τ (fun q => complexify (F q)) 0 Z =
      SmallModes.conjugatedD τ (fun q => complexify (F q)) Z := by
    funext q
    simp only [SmallModes.residual, Pi.zero_apply, sub_zero]
  rwa [he] at hr
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean
variable {n : ℕ} {U : Set Base} {O : Set LowJet} {G : Base → Space}
theorem phaseChartFullLinearization
    (hO : IsOpen O) (hU : IsOpen U) (P : Fin 3 → Fin n → Expression)
    (hP : ∀ k l, (P k l).SmoothCoeffs O) (hG : ContDiff ℝ ∞ G)
    (hQ : Set.MapsTo (lowJet G) U O) (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ ε : ℝ)
    (e : OpenPartialHomeomorph SmallModes.Base SmallModes.Base)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hKe : (modeSupport K : Set SmallModes.Base) ⊆ e.source)
    (hphase : ∀ x ∈ e.source, (e x).1 = coordinatePhase φ x)
    (Z : SupportedField (F := Fin 4 → ℂ) (chartSupport e (modeSupport K) hKe))
    {y : SmallModes.Base} (hy : y ∈ e.target) :
    let X := QuadraticMean.displacement τ (coordinatePhase φ) (chartPull e he (modeSupport K) hKe Z)
    let F := (G ∘ planeCoordinateIsometry.symm) ∘ e.symm
    let R := phaseChartPolynomialOperator hO hU P hP hG hQ K hKU hφ τ ε e he hi hKe
    pullbackField e.symm y (coordinateFullLinearized P ε G X (e.symm y)) =
      RealModes.realOsc τ (SmallModes.conjugatedD τ (fun p => RealModes.complexify (F p)) Z + (R Z : SmallModes.Tensor)) y := by
  dsimp only
  change pullbackField e.symm y
    (RealModes.realLinearizedTensor (G ∘ planeCoordinateIsometry.symm) _ (e.symm y) +
      coordinateRealLinearized P ε G _ 0 (e.symm y)) = _
  rw [map_add, chart_metric_linearized e he hi (modeSupport K) hKe
    (hG.comp planeCoordinateIsometry.symm.contDiff)
    (hφ.comp planeCoordinateIsometry.symm.contDiff) hphase τ Z hy,
    phaseChartPolynomialOperator_realization hO hU P hP hG hQ K hKU hφ τ ε e he hi hKe hphase Z hy]
  have hF : DifferentiableAt ℝ ((G ∘ planeCoordinateIsometry.symm) ∘ e.symm) y :=
    ((hG.comp planeCoordinateIsometry.symm.contDiff).differentiable (by simp) _).comp y
      ((hi.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp))
  rw [RealModes.realLinearized_conjugated_value hF (Z.contDiff.differentiable (by simp) y) τ,
    RealModes.realOsc_add_value]
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates PhaseMean
variable (e : OpenPartialHomeomorph SmallModes.Base SmallModes.Base)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (K : Compacts SmallModes.Base) (hK : (K : Set SmallModes.Base) ⊆ e.source)
    (φ : SmallModes.Base → ℝ) (hphase : ∀ x ∈ e.source, (e x).1 = φ x)
include hphase in
lemma chart_displacement_eq_indicator (τ : ℝ)
    (Z : SupportedField (F := Fin 4 → ℂ) (chartSupport e K hK)) :
    QuadraticMean.displacement τ φ (chartPull e he K hK Z) =
      e.source.indicator (RealModes.realOsc τ Z ∘ e) := by
  funext x
  by_cases hx : x ∈ e.source
  · rw [Set.indicator_of_mem hx]
    change QuadraticMean.displacement τ φ (chartPull e he K hK Z) x = RealModes.realOsc τ Z (e x)
    have hh := chart_displacement_pull e he K hK φ hphase τ Z (e.map_source hx)
    simpa only [e.left_inv hx] using hh
  · rw [Set.indicator_of_notMem hx]
    apply RealModes.displacement_zero_value
    rw [chartPull_apply, Set.indicator_of_notMem hx]
lemma chart_displacement_smooth_support (hφ : ContDiff ℝ ∞ φ) (τ : ℝ)
    (Z : SupportedField (F := Fin 4 → ℂ) (chartSupport e K hK)) :
    ContDiff ℝ ∞ (QuadraticMean.displacement τ φ (chartPull e he K hK Z)) ∧
      tsupport (QuadraticMean.displacement τ φ (chartPull e he K hK Z)) ⊆ K := by
  refine ⟨contDiffOn_univ.mp (RealModes.contDiffOn_displacement hφ.contDiffOn
    (chartPull e he K hK Z).contDiff.contDiffOn τ), ?_⟩
  apply closure_minimal _ K.isCompact.isClosed
  intro x hx
  by_contra hn
  exact hx (RealModes.displacement_zero_value τ φ ((chartPull e he K hK Z).zero_on_compl hn))
include hphase in
lemma chart_displacement_bound {s : ℝ≥0} {τ C J : ℝ} {m : ℕ}
    (_hs : 0 < (s : ℝ)) (hτ : 0 < τ) (hτs : τ ≤ s) (hτ1 : τ ≤ 1)
    (hC : 0 ≤ C) (hJ : 1 ≤ J)
    (hcoords : ∀ j, 1 ≤ j → j ≤ m → ∀ x ∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J)
    (Z : SupportedField (F := Fin 4 → ℂ) (chartSupport e K hK))
    (hZ : supportedWeightedSeminorm (chartSupport e K hK) s m Z ≤ C) :
    ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ m ((m.factorial : ℝ) * (2 ^ m * C) * J ^ m)
      (QuadraticMean.displacement τ φ (chartPull e he K hK Z)) := by
  have hr := RealModes.weighted_realOsc isOpen_univ hτ hτs hC Z.contDiff.contDiffOn
    ((weightedBound_of_supportedSeminorm s m Z).mono_const hZ)
  have hrs : ContDiffOn ℝ ∞ (RealModes.realOsc τ Z) e.target :=
    RealModes.contDiffOn_realOsc Z.contDiff.contDiffOn τ
  have hc := (hr.restrict_open e.open_target).comp_coordinates e.open_source.uniqueDiffOn
    e.open_target.uniqueDiffOn hτ hτ1 hJ (by positivity) he hrs (fun _ hx => e.map_source hx) hcoords
  have hz : ∀ x ∈ e.source, x ∉ (K : Set SmallModes.Base) → RealModes.realOsc τ Z (e x) = 0 := by
    intro x hx hn
    rw [RealModes.realOsc_eq_displacement]
    exact RealModes.displacement_zero_value τ Prod.fst (chartPull_zero e K hK Z x hx hn)
  rw [chart_displacement_eq_indicator e he K hK φ hphase]
  exact hc.indicator_of_support e.open_source K.isCompact.isClosed hK (by positivity) hz
include hphase in
lemma chart_forcing_realization (τ : ℝ) (f : SupportedField (F := ComplexTensor) K)
    {y : SmallModes.Base} (hy : y ∈ e.target) :
    pullbackField e.symm y (QuadraticMean.displacement τ φ f (e.symm y)) =
      RealModes.realOsc τ (tensorChartPush e hi K hK f) y := by
  have hp := hphase (e.symm y) (e.map_target hy)
  rw [e.right_inv hy] at hp
  rw [RealModes.realOsc_eq_displacement]
  change pullbackField e.symm y (QuadraticMean.realMode (φ (e.symm y) / τ) (f (e.symm y))) =
    QuadraticMean.realMode (y.1 / τ) (tensorChartPush e hi K hK f y)
  rw [tensorChartPush_apply, Set.indicator_of_mem hy, ← hp]
  exact (realMode_complexPullback (fderiv ℝ e.symm y) _ _).symm
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseMean ClosedSurfaceR4.RootMean
open ClosedSurfaceR4.WeightedEstimates ClosedSurfaceR4.FiniteMean Set
theorem finite_free_mean_adjustment_uniform {ι : Type*} (a : Finset ι)
    {U V S : ι → Set Base} {s r₀ r₁ ρ R : ℝ} {reference H : Base → PhaseMean.Tensor}
    {F : ι → RField 4} {ψ : ι → Base → ℝ} {Q : ι → Base → PhaseMean.Tensor →L[ℝ] ℝ}
    {χ e : ι → Base → Base}
    (h : ∀ i ∈ a, LocalBounds (U i) (V i) s r₁ ρ R reference (F i) (ψ i) (Q i) (χ i) (e i))
    (d : ∀ i ∈ a, Budgets (U i) (V i) s (F i) (ψ i) (Q i) (χ i) (e i))
    (hs : 0 < s) (hs1 : s ≤ 1) (hρ : 0 < ρ) (hgap : r₀ < r₁)
    (hS : ∀ i ∈ a, IsClosed (S i)) (hSU : ∀ i ∈ a, S i ⊆ U i)
    (hsp : ∀ i ∈ a, ∀ p ∈ U i, χ i p ∈ tsupport (ψ i) → p ∈ S i)
    (hdecomp : ∀ A : Base → PhaseMean.Tensor, InTrialBall univ reference r₁ A →
      ∀ p, (∑ i ∈ a, (U i).indicator
        (chartLeadingTensor (phaseAmplitude (ψ i) (coefficient (Q i) (e i) A)) (χ i)) p) = A p)
    (q n : ℕ) {C : ℕ → ℝ}
    (hC : ∀ m, 1 ≤ C m) (hH : ContDiff ℝ ∞ H)
    (hH0 : ∀ p, ‖H p - reference p‖ ≤ r₀)
    (hbH : ∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (C m) H) :
    ∃ B K : ℕ → ℝ → ℝ, ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧
      ∀ η, 0 < η → η ≤ η₀ → ∀ j ≤ n, ∃ A : Base → PhaseMean.Tensor,
        ContDiff ℝ ∞ A ∧ InTrialBall univ reference r₁ A ∧
        (∀ δ : ℝ, ∀ i ∈ a, ContDiff ℝ ∞ (phaseFreeFamily U δ (η * s) F ψ Q χ e q A i) ∧
          tsupport (phaseFreeFamily U δ (η * s) F ψ Q χ e q A i) ⊆ S i) ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (sizeBound (q + 2) C B j m) A) ∧
        (∀ δ : ℝ, ∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m
          (δ ^ 2 * (differenceBound (q + 2) C B K j m * η ^ (j + 1)))
          (fun p => (∑ i ∈ a, phaseZeroTensor (η * s) (fun p => (χ i p).1)
            (phaseFreeFamily U δ (η * s) F ψ Q χ e q A i) p) - δ ^ 2 • H p)) := by
  obtain ⟨B, K, η₀, hη₀, hη₁, ht⟩ := finite_free_mean_adjustment a h d hs hs1 hρ hgap
    hS hSU hsp hdecomp (δ := 1) (by norm_num) q n hC hH hH0 hbH
  refine ⟨B, K, η₀, hη₀, hη₁, ?_⟩
  intro η hη hηsmall j hj
  obtain ⟨A, hA, hball, hsm, hsize, hres⟩ := ht η hη hηsmall j hj
  refine ⟨A, hA, hball, ?_, hsize, ?_⟩
  · intro δ
    exact phaseFreeFamily_smooth a h hρ hA hball hS hSU hsp δ (η * s) q
  · intro δ m
    have hb := hres m
    simp only [one_pow, inv_one, one_smul] at hb
    have hmean : ContDiff ℝ ∞ (fun p => ∑ i ∈ a,
        phaseZeroTensor (η * s) (fun p => (χ i p).1)
          (phaseFreeFamily U 1 (η * s) F ψ Q χ e q A i) p) := by
      rw [finite_free_mean a h hρ hA hball hS hSU hsp (hdecomp A hball)
        (δ := 1) (by norm_num) (mul_ne_zero hη.ne' hs.ne') q]
      simp only [one_pow, one_smul]
      obtain ⟨B0, K0, hm⟩ := assembledMean_bounds a h d hs hs1 hρ hS hSU hsp (δ := 1) (by norm_num) q
      exact hA.add (contDiffOn_univ.mp
        (hm.smooth η hη (hηsmall.trans hη₁) A hA.contDiffOn hball))
    have hh := hb.const_smul isOpen_univ.uniqueDiffOn (hmean.sub hH).contDiffOn (δ ^ 2)
    rw [abs_of_nonneg (sq_nonneg δ)] at hh
    apply hh.congr
    intro p _
    dsimp only
    rw [congrFun (phaseFreeZero_scale a h hρ hA hball hS hSU hsp δ (η * s) q) p]
    exact (smul_sub _ _ _).symm
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseMean ClosedSurfaceR4.WeightedEstimates
open ClosedSurfaceR4.FiniteMean Set
open ClosedSurfaceR4.RootMean
lemma weighted_coordDeriv_of_jets {U : Set Base} (hU : IsOpen U)
    {f : Base → Base} (hf : ContDiffOn ℝ ∞ f U) {τ D : ℝ} {m : ℕ}
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hD : 0 ≤ D)
    (hb : ∀ j, 1 ≤ j → j ≤ m + 1 → ∀ p ∈ U,
      ‖iteratedFDerivWithin ℝ j f U p‖ ≤ D) (v : Base) (hv : ‖v‖ ≤ 1) :
    WeightedBound U τ m D (coordDeriv v f) := by
  have hd : WeightedBound U τ m D (fderivWithin ℝ f U) := by
    intro j hj p hp
    rw [norm_iteratedFDerivWithin_fderivWithin hU.uniqueDiffOn hp]
    exact (mul_le_mul_of_nonneg_left (hb (j+1) (by omega) (by omega) p hp)
      (pow_nonneg hτ j)).trans (mul_le_of_le_one_left hD (pow_le_one₀ hτ hτ1))
  have hh := hd.clm_apply_const hU.uniqueDiffOn hτ
    (hf.fderivWithin hU.uniqueDiffOn le_rfl) v
  apply (hh.mono_const (mul_le_of_le_one_left hD hv)).congr
  intro p hp
  simp only [coordDeriv, fderivWithin_of_isOpen hU hp]
public def meanFreeBudget {F : RField 4} {φ ψ : Base → ℝ} {S : Set Base}
    (c : SupportedFreeChart F φ ψ S) {s r ρ R : ℝ} {reference A : Base → PhaseMean.Tensor}
    {Q : Base → PhaseMean.Tensor →L[ℝ] ℝ}
    (h : LocalBounds c.U c.V s r ρ R reference (F ∘ c.e) ψ Q c.χ c.e)
    (d : Budgets c.U c.V s (F ∘ c.e) ψ Q c.χ c.e)
    {τ C : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hA : ContDiffOn ℝ ∞ A c.U) (hball : InTrialBall c.U reference r A)
    (q m : ℕ) (hbA : WeightedBound c.V s (m + q + 1) C
      (phaseAmplitude ψ (coefficient Q c.e A))) :
    FreeBudget c (coefficient Q c.e A) τ s q m where
  K := d.mode (m + q + 1)
  C := C
  N := d.normal (m + q + 1)
  J := d.chi m
  D := d.chi (m + 1)
  nonnegK := zero_le_one.trans (d.mode_pos _)
  nonnegC := hC
  nonnegN := zero_le_one.trans (d.normal_pos _)
  oneLEJ := d.chi_pos _
  nonnegD := zero_le_one.trans (d.chi_pos _)
  smoothAmplitude := h.amplitude_smooth hρ hA hball
  coefficients := d.mode_bound _
  amplitude := hbA
  normal := d.normal_bound _
  coordinate := d.chi_bound _
  coordinateDerivative := weighted_coordDeriv_of_jets c.openU c.smoothχ hτ.le hτ1
    (zero_le_one.trans (d.chi_pos _)) (d.chi_bound _)
theorem LocalBounds.uniform_freeBudget {F : RField 4} {φ ψ : Base → ℝ} {S : Set Base}
    (c : SupportedFreeChart F φ ψ S) {s r ρ R : ℝ} {reference : Base → PhaseMean.Tensor}
    {Q : Base → PhaseMean.Tensor →L[ℝ] ℝ}
    (h : LocalBounds c.U c.V s r ρ R reference (F ∘ c.e) ψ Q c.χ c.e)
    (d : Budgets c.U c.V s (F ∘ c.e) ψ Q c.χ c.e)
    (hs : 0 < s) (hs1 : s ≤ 1) (hρ : 0 < ρ) (q m : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ A0 : ℝ, 1 ≤ A0 ∧ ∀ τ : ℝ, 0 < τ → τ ≤ s → ∀ A : Base → PhaseMean.Tensor,
      ContDiffOn ℝ ∞ A c.U → InTrialBall c.U reference r A →
      WeightedBound c.U s (m + q + 1) C A →
      ∃ b : FreeBudget c (coefficient Q c.e A) τ s q m,
        b.K = d.mode (m + q + 1) ∧ b.C = A0 ∧ b.N = d.normal (m + q + 1) ∧
        b.J = d.chi m ∧ b.D = d.chi (m + 1) := by
  obtain ⟨A0, hA0, hh⟩ := h.amplitude_bounds d hs hs1 hρ (m + q + 1) C
  refine ⟨A0, hA0, ?_⟩
  intro τ hτ hτs A hA hball hbA
  have hz : WeightedBound c.U s (m + q + 1) 0 (A - A) := by
    apply (weightedBound_zero c.U s (m + q + 1)).congr
    intro p hp
    simp
  have hb := (hh A A 0 hC le_rfl hA hA hball hball hbA hbA hz).1
  exact ⟨meanFreeBudget c h d hτ (hτs.trans hs1) hρ (zero_le_one.trans hA0)
    hA hball q m hb, rfl, rfl, rfl, rfl, rfl⟩
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates
variable {n : ℕ} {U : Set Base} {O Q : Set LowJet}
theorem phaseChartPolynomialOperator_bounds
    (hU : IsOpen U) (hO : IsOpen O) (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k l, (P k l).SmoothCoeffs O)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    (e : OpenPartialHomeomorph SmallModes.Base SmallModes.Base)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hKe : (modeSupport K : Set SmallModes.Base) ⊆ e.source)
    (B F J I : ℕ → ℝ) (hB : ∀ m, 1 ≤ B m) (hF : ∀ m, 0 ≤ F m)
    (hJ : ∀ m, 1 ≤ J m) (hI : ∀ m, 1 ≤ I m)
    (hebound : ∀ m j, 1 ≤ j → j ≤ m → ∀ x ∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m)
    (hibound : ∀ m j, 1 ≤ j → j ≤ m + 1 → ∀ x ∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target x‖ ≤ I m) :
    ∃ D : ℕ → ℝ, (∀ m, 0 ≤ D m) ∧ ∀ (G : Base → Space) (φ : Base → ℝ)
      (hG : ContDiff ℝ ∞ G) (hφ : ContDiff ℝ ∞ φ)
      (hGQ : Set.MapsTo (lowJet G) U Q) (s : ℝ≥0) (τ ε : ℝ),
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 →
      (∀ m, WeightedBound U s (m + tensorOrder P) (B m) (lowJet G)) →
      (∀ m v, WeightedBound U s (m + tensorOrder P) (F m)
        (fun p => fderiv ℝ φ p (coordinateVector v))) →
      ∀ m Z, supportedWeightedSeminorm (chartSupport e (modeSupport K) hKe) s m
        (phaseChartPolynomialOperator hO hU P hP hG (fun _ hp => hQO (hGQ hp))
          K hKU hφ τ ε e he hi hKe Z) ≤
        ε / τ ^ tensorLoss P * D m *
          supportedWeightedSeminorm (chartSupport e (modeSupport K) hKe) s (m + tensorOrder P) Z := by
  obtain ⟨D,hD,hd⟩ := phaseCoordinatePolynomialOperator_bounds hU hO hQ hQO P hP K hKU B F hB hF
  let E := fun m => tensorChartBudget m (I m) (I m) * D m *
    (((m + tensorOrder P).factorial : ℝ) * J (m + tensorOrder P) ^ (m + tensorOrder P))
  have hI0 (m : ℕ) : 0 ≤ I m := zero_le_one.trans (hI m)
  have hJ0 (m : ℕ) : 0 ≤ J m := zero_le_one.trans (hJ m)
  refine ⟨E,fun m => mul_nonneg (mul_nonneg (tensorChartBudget_nonneg m (hI0 m) (hI0 m)) (hD m))
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hJ0 _) _)),?_⟩
  intro G φ hG hφ hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb hφb m Z
  have hDm := hD m
  have hR := hd G φ hG hφ hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb hφb m
  have hfield := RealModes.weighted_coordDeriv_of_jets e.open_target hi s.coe_nonneg hs1
    (hI0 m) (hibound m)
  have hb := chartTensorTransportLM_bound e (modeSupport K) hKe he hi
    (phaseCoordinatePolynomialOperator hO hU P hP hG (fun _ hp => hQO (hGQ hp)) K hKU hφ τ ε)
    hs hs1 (hJ (m + tensorOrder P)) (hI m) (hI0 m) (by positivity)
    (hebound (m + tensorOrder P))
    (fun j hj hjm => hibound m j hj (hjm.trans (Nat.le_succ m))) hfield hR Z
  change supportedWeightedSeminorm _ s m (chartTensorTransportLM e (modeSupport K) hKe he hi _ Z) ≤ _
  convert hb using 1
  dsimp only [E]
  ring
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.SmallModes
open JetPolynomial WeightedEstimates
public def forcedModeBudget (n L : ℕ) (B D : ℕ → ℝ) (q m : ℕ) : ℝ :=
  initialConstant n m (B m) +
    ∑ i ∈ Finset.range q, initialConstant n m (B m) *
      FiniteParametrix.boundProfile (L + 1)
        (fun r => max (errorConstant r (B r)) (D r * initialConstant n (r + L) (B (r + L))))
        (fun r => max (errorConstant r (B r)) (D r * initialConstant n (r + L) (B (r + L))))
        i (m + (L + 1))
lemma forcedModeBudget_nonneg (n L : ℕ) (B D : ℕ → ℝ)
    (hB : ∀ m, 0 ≤ B m) (q m : ℕ) : 0 ≤ forcedModeBudget n L B D q m := by
  apply add_nonneg (initialConstant_nonneg _ _ (hB m))
  apply Finset.sum_nonneg
  intro i hi
  apply mul_nonneg (initialConstant_nonneg _ _ (hB m))
  exact FiniteParametrix.boundProfile_nonneg
    (fun r => (errorConstant_nonneg _ (hB r)).trans (le_max_left _ _))
    (fun r => (errorConstant_nonneg _ (hB r)).trans (le_max_left _ _)) _ _
theorem perturbedMode_size (τ : ℝ) {n : ℕ} {G : Field n} {U : Set Base}
    (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {s : ℝ≥0} {ε : ℝ} {p L : ℕ}
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hsmall : τ / s + ε / τ ^ p ≤ 1)
    (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hD : ∀ m, 0 ≤ D m)
    (hc : ∀ m, ReconstructionCoefficientBound G U s (m + 1) (B m))
    (R : SupportedField (F := Ambient n) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (hR : ∀ m Z, supportedWeightedSeminorm K s m (R Z) ≤
      ε / τ ^ p * D m * supportedWeightedSeminorm K s (m + L) Z)
    (f : SupportedField (F := Fin 3 → ℂ) K) (q m : ℕ) :
    supportedWeightedSeminorm K s m (perturbedMode τ hG h K hKU R f q) ≤
      forcedModeBudget n L B D q m *
        supportedWeightedSeminorm K s (m + (q + 1) * (L + 1)) f := by
  let A := (conjugatedDLM τ hG K).restrictScalars ℝ + R
  let S := (forcedModeLM τ hG h K hKU 0).restrictScalars ℝ
  let κ := fun r => max (errorConstant r (B r)) (D r * initialConstant n (r + L) (B (r + L)))
  let N := fun r => κ r * supportedWeightedSeminorm K s (r + (L + 1)) f
  have hη : 0 ≤ τ / s + ε / τ ^ p :=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hκ : ∀ r, 0 ≤ κ r := fun r => (errorConstant_nonneg _ (hB r)).trans (le_max_left _ _)
  have hd := perturbed_geometric_defect_bound τ hG h K hKU hτ hs hτs hs1 hε B D hB hD hc R hR
  have hS : ∀ r g, supportedWeightedSeminorm K s r (S g) ≤
      initialConstant n r (B r) * supportedWeightedSeminorm K s (r + (L + 1)) g := by
    intro r g
    exact (forcedModeLM_zero_bound τ hG h K hKU hτ hs hτs hs1 (hB r) r (hc r) g).trans
      (mul_le_mul_of_nonneg_left (supportedWeightedSeminorm_mono s (by omega) g)
        (initialConstant_nonneg _ _ (hB r)))
  have hdev := FiniteParametrix.improve_sub_initial_small A S f (S f)
    (fun r => supportedWeightedSeminorm K s r) (fun r => supportedWeightedSeminorm K s r)
    (L + 1) κ N (fun r => initialConstant n r (B r)) hη hsmall hκ
    (fun r => mul_nonneg (hκ r) (apply_nonneg _ _))
    (fun r => initialConstant_nonneg _ _ (hB r)) hd hS (by
      intro r
      simpa only [A, S, N, κ, FiniteParametrix.defect, LinearMap.sub_apply,
        LinearMap.comp_apply, LinearMap.id_apply, mul_assoc] using hd r f) q m
  have hsum := finite_deviation_budget K s (L + 1) q m
    (fun r => initialConstant n r (B r)) κ κ
    (fun r => initialConstant_nonneg _ _ (hB r)) hκ hκ f
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range q, initialConstant n m (B m) *
      FiniteParametrix.boundProfile (L + 1) κ N i (m + (L + 1)) := by
    exact Finset.sum_nonneg fun i _ => mul_nonneg (initialConstant_nonneg _ _ (hB m))
      (FiniteParametrix.boundProfile_nonneg hκ (fun r => mul_nonneg (hκ r) (apply_nonneg _ _)) _ _)
  have hdev' : supportedWeightedSeminorm K s m
      (perturbedMode τ hG h K hKU R f q - S f) ≤
      (∑ i ∈ Finset.range q, initialConstant n m (B m) *
        FiniteParametrix.boundProfile (L + 1) κ κ i (m + (L + 1))) *
        supportedWeightedSeminorm K s (m + (q + 1) * (L + 1)) f := by
    exact hdev.trans ((mul_le_of_le_one_left hsum0 hsmall).trans hsum)
  have hinit : supportedWeightedSeminorm K s m (S f) ≤
      initialConstant n m (B m) * supportedWeightedSeminorm K s
        (m + (q + 1) * (L + 1)) f := (hS m f).trans (mul_le_mul_of_nonneg_left
    (supportedWeightedSeminorm_mono s (by
      have hm := Nat.mul_le_mul_right (L + 1) (show 1 ≤ q + 1 by omega)
      omega) f) (initialConstant_nonneg _ _ (hB m)))
  calc
    _ = supportedWeightedSeminorm K s m
        ((perturbedMode τ hG h K hKU R f q - S f) + S f) := by rw [sub_add_cancel]
    _ ≤ supportedWeightedSeminorm K s m (perturbedMode τ hG h K hKU R f q - S f) +
        supportedWeightedSeminorm K s m (S f) := map_add_le_add _ _ _
    _ ≤ _ := add_le_add hdev' hinit
    _ = _ := by dsimp only [forcedModeBudget, κ]; ring
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates PhaseMean
variable {n : ℕ} {U : Set Base} {O : Set LowJet} {G : Base → Space}
theorem charted_forced_mode
    (hO : IsOpen O) (hU : IsOpen U) (P : Fin 3 → Fin n → Expression)
    (hP : ∀ k l, (P k l).SmoothCoeffs O) (hG : ContDiff ℝ ∞ G)
    (hQ : Set.MapsTo (lowJet G) U O) (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ ε : ℝ)
    (e : OpenPartialHomeomorph SmallModes.Base SmallModes.Base)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hKe : (modeSupport K : Set SmallModes.Base) ⊆ e.source)
    (hphase : ∀ x ∈ e.source, (e x).1 = coordinatePhase φ x)
    (hFc : ContDiff ℝ ∞ ((G ∘ planeCoordinateIsometry.symm) ∘ e.symm))
    (hM : SmallModes.ModeDomain (fun p => RealModes.complexify
      (G (planeCoordinateIsometry.symm (e.symm p)))) e.target)
    {s : ℝ≥0} (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hε : 0 ≤ ε) (hsmall : τ / s + ε / τ ^ tensorLoss P ≤ 1)
    (C D J : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m) (hD : ∀ m, 0 ≤ D m) (hJ : ∀ m, 1 ≤ J m)
    (hcoords : ∀ m j, 1 ≤ j → j ≤ m → ∀ x ∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m)
    (hc : ∀ m, SmallModes.ReconstructionCoefficientBound
      (fun p => RealModes.complexify (G (planeCoordinateIsometry.symm (e.symm p))))
      e.target s (m + 1) (C m))
    (hR : ∀ m Z, supportedWeightedSeminorm (chartSupport e (modeSupport K) hKe) s m
      (phaseChartPolynomialOperator hO hU P hP hG hQ K hKU hφ τ ε e he hi hKe Z) ≤
      ε / τ ^ tensorLoss P * D m *
        supportedWeightedSeminorm (chartSupport e (modeSupport K) hKe) s (m + tensorOrder P) Z)
    (f : SupportedField (F := ComplexTensor) (modeSupport K)) (q : ℕ) :
    let Kc := chartSupport e (modeSupport K) hKe
    let fc := tensorChartPush e hi (modeSupport K) hKe f
    let κ := fun m => max (SmallModes.errorConstant m (C m))
      (D m * SmallModes.initialConstant 4 (m + tensorOrder P) (C (m + tensorOrder P)))
    ∃ X : RealModes.RField 4, ContDiff ℝ ∞ X ∧ tsupport X ⊆ (modeSupport K : Set SmallModes.Base) ∧
      ContDiffOn ℝ ∞ (fun y => pullbackField e.symm y
        (coordinateFullLinearized P ε G X (e.symm y) +
          QuadraticMean.displacement τ (coordinatePhase φ) f (e.symm y))) e.target ∧
      (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ m
        ((m.factorial : ℝ) * (2 ^ m * (SmallModes.forcedModeBudget 4 (tensorOrder P) C D q m *
          supportedWeightedSeminorm Kc s (m + (q + 1) * (tensorOrder P + 1)) fc)) * J m ^ m) X) ∧
      (∀ m, WeightedBound e.target τ m
        (2 ^ m * ((τ / s + ε / τ ^ tensorLoss P) ^ (q + 1) *
          FiniteParametrix.boundProfile (tensorOrder P + 1) κ
            (fun r => κ r * supportedWeightedSeminorm Kc s (r + (tensorOrder P + 1)) fc) q m))
        (fun y => pullbackField e.symm y
          (coordinateFullLinearized P ε G X (e.symm y) +
            QuadraticMean.displacement τ (coordinatePhase φ) f (e.symm y)))) := by
  let Kc := chartSupport e (modeSupport K) hKe
  let fc := tensorChartPush e hi (modeSupport K) hKe f
  let Fc := (G ∘ planeCoordinateIsometry.symm) ∘ e.symm
  let Gc := fun p => RealModes.complexify (Fc p)
  have hGc : ContDiff ℝ ∞ Gc := (RealModes.complexifyCLM 4).contDiff.comp hFc
  let R := phaseChartPolynomialOperator hO hU P hP hG hQ K hKU hφ τ ε e he hi hKe
  let Z := SmallModes.perturbedMode τ hGc hM Kc (chartSupport_subset e (modeSupport K) hKe) R (-fc) q
  let A := (SmallModes.conjugatedDLM τ hGc Kc).restrictScalars ℝ + R
  let W := A Z + fc
  let X := QuadraticMean.displacement τ (coordinatePhase φ) (chartPull e he (modeSupport K) hKe Z)
  have hx := chart_displacement_smooth_support e he (modeSupport K) hKe (coordinatePhase φ)
    (hφ.comp planeCoordinateIsometry.symm.contDiff) τ Z
  have hid (y : SmallModes.Base) (hy : y ∈ e.target) :
      pullbackField e.symm y (coordinateFullLinearized P ε G X (e.symm y) +
        QuadraticMean.displacement τ (coordinatePhase φ) f (e.symm y)) = RealModes.realOsc τ W y := by
    rw [map_add, phaseChartFullLinearization hO hU P hP hG hQ K hKU hφ τ ε e he hi hKe hphase Z hy,
      chart_forcing_realization e hi (modeSupport K) hKe (coordinatePhase φ) hphase τ f hy]
    change RealModes.realOsc τ _ y + RealModes.realOsc τ fc y = RealModes.realOsc τ W y
    rw [← RealModes.realOsc_add_value]
    rfl
  dsimp only
  refine ⟨X,hx.1,hx.2,?_,?_,?_⟩
  · exact (RealModes.contDiffOn_realOsc W.contDiff.contDiffOn τ).congr hid
  · intro m
    have hb := SmallModes.perturbedMode_size τ hGc hM Kc (chartSupport_subset e (modeSupport K) hKe)
      hτ hs hτs hs1 hε hsmall C D hC hD hc R hR (-fc) q m
    simp only [map_neg_eq_map] at hb
    exact chart_displacement_bound e he (modeSupport K) hKe (coordinatePhase φ) hphase
      hs hτ hτs (hτs.trans (show (s : ℝ) ≤ 1 from hs1))
      (mul_nonneg (SmallModes.forcedModeBudget_nonneg 4 (tensorOrder P) C D hC q m) (apply_nonneg _ _))
      (hJ m) (hcoords m) Z hb
  · intro m
    let κ := fun r => max (SmallModes.errorConstant r (C r))
      (D r * SmallModes.initialConstant 4 (r + tensorOrder P) (C (r + tensorOrder P)))
    let E := (τ / s + ε / τ ^ tensorLoss P) ^ (q + 1) *
      FiniteParametrix.boundProfile (tensorOrder P + 1) κ
        (fun r => κ r * supportedWeightedSeminorm Kc s (r + (tensorOrder P + 1)) fc) q m
    have hr := SmallModes.perturbedMode_residual_bound τ hGc hM Kc (chartSupport_subset e (modeSupport K) hKe)
      hτ hs hτs hs1 hε C D hC hD hc R hR (-fc) q m
    have hb : supportedWeightedSeminorm Kc s m W ≤ E := by
      dsimp only at hr
      simp only [map_neg_eq_map, sub_neg_eq_add, mul_assoc] at hr
      rw [FiniteParametrix.boundProfile_const_mul] at hr
      simpa only [W,Z,A,E,κ,pow_succ,mul_assoc] using hr
    have hE : 0 ≤ E := (apply_nonneg _ _).trans hb
    have hw := RealModes.weighted_realOsc isOpen_univ hτ hτs hE W.contDiff.contDiffOn
      ((weightedBound_of_supportedSeminorm s m W).mono_const hb)
    apply (hw.restrict_open e.open_target).congr
    intro y hy
    exact hid y hy
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
lemma coordinateFullLinearized_zero_of_notMem {n : ℕ}
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) (G : Base → Space)
    {X : RealModes.RField 4} {p : SmallModes.Base} (hp : p ∉ tsupport X) :
    coordinateFullLinearized P ε G X p = 0 := by
  have hx : X =ᶠ[nhds p] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hp
  have hc : (X ∘ planeCoordinateIsometry) =ᶠ[nhds (planeCoordinateIsometry.symm p)] (fun _ => 0) := by
    apply hx.comp_tendsto
    simpa only [planeCoordinateIsometry.apply_symm_apply] using
      (planeCoordinateIsometry.continuous.continuousAt (x := planeCoordinateIsometry.symm p)).tendsto
  have hn : planeCoordinateIsometry.symm p ∉ tsupport (X ∘ planeCoordinateIsometry) :=
    notMem_tsupport_iff_eventuallyEq.mpr hc
  have hm : RealModes.realLinearizedTensor (G ∘ planeCoordinateIsometry.symm) X p = 0 := by
    rw [RealModes.realLinearizedTensor_congr_right hx, RealModes.realLinearizedTensor_zero_right]
  funext k
  simp only [coordinateFullLinearized, Pi.add_apply, hm, Pi.zero_apply, zero_add,
    coordinateRealLinearized, linearized]
  apply Finset.sum_eq_zero
  intro l _
  rw [(P k l).variation_zero_of_notMem G hn 0, mul_zero]
lemma coordinateFullLinearized_tsupport {n : ℕ}
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) (G : Base → Space) (X : RealModes.RField 4) :
    tsupport (coordinateFullLinearized P ε G X) ⊆ tsupport X := by
  apply closure_minimal _ (isClosed_tsupport X)
  intro p hp
  by_contra hn
  exact hp (coordinateFullLinearized_zero_of_notMem P ε G hn)
lemma fullLinearized_residual_tsupport {n : ℕ}
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) (G : Base → Space)
    {X : RealModes.RField 4} {f : SmallModes.Tensor} {S : Set SmallModes.Base}
    (hS : IsClosed S) (hX : tsupport X ⊆ S) (hf : tsupport f ⊆ S)
    (τ : ℝ) (φ : SmallModes.Base → ℝ) :
    tsupport (fun p => coordinateFullLinearized P ε G X p + QuadraticMean.displacement τ φ f p) ⊆ S := by
  apply closure_minimal _ hS
  intro p hp
  by_contra hn
  apply hp
  change coordinateFullLinearized P ε G X p + QuadraticMean.displacement τ φ f p = 0
  rw [coordinateFullLinearized_zero_of_notMem P ε G (fun hx => hn (hX hx)),
    RealModes.displacement_zero_value τ φ (image_eq_zero_of_notMem_tsupport (fun hx => hn (hf hx))),
    add_zero]
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates PhaseMean
variable {n : ℕ} {U : Set Base} {O : Set LowJet} {G : Base → Space}
theorem global_charted_forced_mode
    (hO : IsOpen O) (hU : IsOpen U) (P : Fin 3 → Fin n → Expression)
    (hP : ∀ k l, (P k l).SmoothCoeffs O) (hG : ContDiff ℝ ∞ G)
    (hQ : Set.MapsTo (lowJet G) U O) (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ ε : ℝ)
    (e : OpenPartialHomeomorph SmallModes.Base SmallModes.Base)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hKe : (modeSupport K : Set SmallModes.Base) ⊆ e.source)
    (hphase : ∀ x ∈ e.source, (e x).1 = coordinatePhase φ x)
    (hFc : ContDiff ℝ ∞ ((G ∘ planeCoordinateIsometry.symm) ∘ e.symm))
    (hM : SmallModes.ModeDomain (fun p => RealModes.complexify
      (G (planeCoordinateIsometry.symm (e.symm p)))) e.target)
    {s : ℝ≥0} (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hε : 0 ≤ ε) (hsmall : τ / s + ε / τ ^ tensorLoss P ≤ 1)
    (C D J : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m) (hD : ∀ m, 0 ≤ D m) (hJ : ∀ m, 1 ≤ J m)
    (hcoords : ∀ m j, 1 ≤ j → j ≤ m → ∀ x ∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m)
    (hc : ∀ m, SmallModes.ReconstructionCoefficientBound
      (fun p => RealModes.complexify (G (planeCoordinateIsometry.symm (e.symm p))))
      e.target s (m + 1) (C m))
    (hR : ∀ m Z, supportedWeightedSeminorm (chartSupport e (modeSupport K) hKe) s m
      (phaseChartPolynomialOperator hO hU P hP hG hQ K hKU hφ τ ε e he hi hKe Z) ≤
      ε / τ ^ tensorLoss P * D m *
        supportedWeightedSeminorm (chartSupport e (modeSupport K) hKe) s (m + tensorOrder P) Z)
    (f : SupportedField (F := ComplexTensor) (modeSupport K)) (q : ℕ) :
    let Kc := chartSupport e (modeSupport K) hKe
    let fc := tensorChartPush e hi (modeSupport K) hKe f
    let κ := fun m => max (SmallModes.errorConstant m (C m))
      (D m * SmallModes.initialConstant 4 (m + tensorOrder P) (C (m + tensorOrder P)))
    ∃ X : RealModes.RField 4, ContDiff ℝ ∞ X ∧ tsupport X ⊆ (modeSupport K : Set SmallModes.Base) ∧
      (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ m
        ((m.factorial : ℝ) * (2 ^ m * (SmallModes.forcedModeBudget 4 (tensorOrder P) C D q m *
          supportedWeightedSeminorm Kc s (m + (q + 1) * (tensorOrder P + 1)) fc)) * J m ^ m) X) ∧
      (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ m
        (tensorChartBudget m (J m) (J (m + 1)) *
          (2 ^ m * ((τ / s + ε / τ ^ tensorLoss P) ^ (q + 1) *
            FiniteParametrix.boundProfile (tensorOrder P + 1) κ
              (fun r => κ r * supportedWeightedSeminorm Kc s (r + (tensorOrder P + 1)) fc) q m)))
        (fun x => coordinateFullLinearized P ε G X x + QuadraticMean.displacement τ (coordinatePhase φ) f x)) := by
  obtain ⟨X,hX,hsp,hsm,hsize,hres⟩ := charted_forced_mode hO hU P hP hG hQ K hKU hφ τ ε e he hi hKe
    hphase hFc hM hτ hs hτs hs1 hε hsmall C D J hC hD hJ hcoords hc hR f q
  dsimp only
  refine ⟨X,hX,hsp,hsize,?_⟩
  intro m
  let Kc := chartSupport e (modeSupport K) hKe
  let fc := tensorChartPush e hi (modeSupport K) hKe f
  let κ := fun r => max (SmallModes.errorConstant r (C r))
    (D r * SmallModes.initialConstant 4 (r + tensorOrder P) (C (r + tensorOrder P)))
  have hκ (r : ℕ) : 0 ≤ κ r := (SmallModes.errorConstant_nonneg r (hC r)).trans (le_max_left _ _)
  have hη : 0 ≤ τ / s + ε / τ ^ tensorLoss P :=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have herror : 0 ≤ 2 ^ m * ((τ / s + ε / τ ^ tensorLoss P) ^ (q + 1) *
      FiniteParametrix.boundProfile (tensorOrder P + 1) κ
        (fun r => κ r * supportedWeightedSeminorm Kc s (r + (tensorOrder P + 1)) fc) q m) :=
    mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hη _)
      (FiniteParametrix.boundProfile_nonneg hκ (fun r => mul_nonneg (hκ r) (apply_nonneg _ _)) q m))
  have hsupp := (fullLinearized_residual_tsupport P ε G (modeSupport K).isCompact.isClosed hsp
    f.tsupport_subset τ (coordinatePhase φ)).trans hKe
  have hτ1 : τ ≤ 1 := hτs.trans (show (s : ℝ) ≤ 1 from hs1)
  have hfield := RealModes.weighted_coordDeriv_of_jets e.open_source he hτ.le hτ1
    (zero_le_one.trans (hJ (m + 1))) (hcoords (m + 1))
  exact weighted_residual_from_chart e he hi hsupp hτ hτ1 herror (hJ m)
    (zero_le_one.trans (hJ (m + 1))) (hcoords m) hfield hsm (hres m)
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates PhaseMean
public structure PolynomialSolveData {n : ℕ} (P : Fin 3 → Fin n → Expression)
    (ε : ℝ) (G : Base → Space) (hG : ContDiff ℝ ∞ G)
    (φ : Base → ℝ) (K : Compacts Base) (τ : ℝ) (s : ℝ≥0) where
  U : Set Base
  O : Set LowJet
  openU : IsOpen U
  openO : IsOpen O
  smoothP : ∀ k l, (P k l).SmoothCoeffs O
  mapsG : Set.MapsTo (lowJet G) U O
  supportU : (K : Set Base) ⊆ U
  smoothPhase : ContDiff ℝ ∞ φ
  e : OpenPartialHomeomorph SmallModes.Base SmallModes.Base
  smoothForward : ContDiffOn ℝ ∞ e e.source
  smoothInverse : ContDiffOn ℝ ∞ e.symm e.target
  supportChart : (modeSupport K : Set SmallModes.Base) ⊆ e.source
  phase : ∀ x ∈ e.source, (e x).1 = coordinatePhase φ x
  smoothMap : ContDiff ℝ ∞ ((G ∘ planeCoordinateIsometry.symm) ∘ e.symm)
  domain : SmallModes.ModeDomain (fun p => RealModes.complexify
    (G (planeCoordinateIsometry.symm (e.symm p)))) e.target
  C : ℕ → ℝ
  D : ℕ → ℝ
  J : ℕ → ℝ
  nonnegC : ∀ m, 0 ≤ C m
  nonnegD : ∀ m, 0 ≤ D m
  oneLEJ : ∀ m, 1 ≤ J m
  coordinates : ∀ m j, 1 ≤ j → j ≤ m → ∀ x ∈ e.source,
    ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m
  coefficients : ∀ m, SmallModes.ReconstructionCoefficientBound
    (fun p => RealModes.complexify (G (planeCoordinateIsometry.symm (e.symm p))))
    e.target s (m + 1) (C m)
  polynomial : ∀ m Z, supportedWeightedSeminorm (chartSupport e (modeSupport K) supportChart) s m
    (phaseChartPolynomialOperator openO openU P smoothP hG mapsG K supportU smoothPhase
      τ ε e smoothForward smoothInverse supportChart Z) ≤
    ε / τ ^ tensorLoss P * D m * supportedWeightedSeminorm
      (chartSupport e (modeSupport K) supportChart) s (m + tensorOrder P) Z
namespace PolynomialSolveData
variable {n : ℕ} {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {s : ℝ≥0}
    (c : PolynomialSolveData P ε G hG φ K τ s)
public def norm (f : SupportedField (F := ComplexTensor) (modeSupport K)) (m : ℕ) : ℝ :=
  supportedWeightedSeminorm (chartSupport c.e (modeSupport K) c.supportChart) s m
    (tensorChartPush c.e c.smoothInverse (modeSupport K) c.supportChart f)
public def κ (m : ℕ) : ℝ := max (SmallModes.errorConstant m (c.C m))
  (c.D m * SmallModes.initialConstant 4 (m + tensorOrder P) (c.C (m + tensorOrder P)))
public def size (f : SupportedField (F := ComplexTensor) (modeSupport K)) (q m : ℕ) : ℝ :=
  (m.factorial : ℝ) * (2 ^ m * (SmallModes.forcedModeBudget 4 (tensorOrder P) c.C c.D q m *
    c.norm f (m + (q + 1) * (tensorOrder P + 1)))) * c.J m ^ m
public def residual (f : SupportedField (F := ComplexTensor) (modeSupport K)) (q m : ℕ) : ℝ :=
  tensorChartBudget m (c.J m) (c.J (m + 1)) *
    (2 ^ m * ((τ / s + ε / τ ^ tensorLoss P) ^ (q + 1) *
      FiniteParametrix.boundProfile (tensorOrder P + 1) c.κ
        (fun r => c.κ r * c.norm f (r + (tensorOrder P + 1))) q m))
theorem exists_solution (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hε : 0 ≤ ε) (hsmall : τ / s + ε / τ ^ tensorLoss P ≤ 1)
    (f : SupportedField (F := ComplexTensor) (modeSupport K)) (q : ℕ) :
    ∃ X : RealModes.RField 4, ContDiff ℝ ∞ X ∧ tsupport X ⊆ (modeSupport K : Set SmallModes.Base) ∧
      (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ m (c.size f q m) X) ∧
      (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ m (c.residual f q m)
        (fun x => coordinateFullLinearized P ε G X x + QuadraticMean.displacement τ (coordinatePhase φ) f x)) := by
  exact global_charted_forced_mode c.openO c.openU P c.smoothP hG c.mapsG K c.supportU
    c.smoothPhase τ ε c.e c.smoothForward c.smoothInverse c.supportChart c.phase c.smoothMap c.domain
    hτ hs hτs hs1 hε hsmall c.C c.D c.J c.nonnegC c.nonnegD c.oneLEJ c.coordinates c.coefficients c.polynomial f q
end PolynomialSolveData
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.RealModes
open SmallModes
lemma RealModeDomain.of_complex {F : RField 4} {U : Set Base}
    (hF : ContDiff ℝ ∞ F) (h : ModeDomain (fun p => complexify (F p)) U) :
    RealModeDomain F U := by
  refine ⟨h.isOpen, ?_, ?_⟩
  · intro p hp hz
    have hd := h.determinant p hp
    rw [coordDeriv_complexify (hF.differentiable (by simp) p),
      coordDeriv_complexify (hF.differentiable (by simp) p), complexify_gram, hz,
      Complex.ofReal_zero] at hd
    exact hd rfl
  · intro p hp hz
    have hg := h.good p hp
    rw [← complexify_realSecond hF, hz] at hg
    simp only [complexify, map_zero, dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hg
    exact hg rfl
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
open WeightedEstimates RealModes
variable {n : ℕ} {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {s : ℝ≥0}
    (c : PolynomialSolveData P ε G hG φ K τ s)
public abbrev chartCompact : Compacts SmallModes.Base := chartSupport c.e (modeSupport K) c.supportChart
public abbrev realMap : RealModes.RField 4 := (G ∘ planeCoordinateIsometry.symm) ∘ c.e.symm
theorem realDomain : RealModeDomain c.realMap c.e.target := RealModeDomain.of_complex c.smoothMap c.domain
public def operator : SupportedField (F := SmallModes.Ambient 4) c.chartCompact →ₗ[ℝ]
    SupportedField (F := PhaseMean.ComplexTensor) c.chartCompact :=
  phaseChartPolynomialOperator c.openO c.openU P c.smoothP hG c.mapsG K c.supportU c.smoothPhase
    τ ε c.e c.smoothForward c.smoothInverse c.supportChart
public def freeSeed (δ : ℝ) (q : ℕ) (b : SupportedField (F := ℝ) c.chartCompact) :
    SupportedField (F := SmallModes.Ambient 4) c.chartCompact :=
  correctedNormalSeed δ τ c.smoothMap c.realDomain c.chartCompact
    (chartSupport_subset c.e (modeSupport K) c.supportChart) c.operator q b
public def originalFreeSeed (δ : ℝ) (q : ℕ) (b : SupportedField (F := ℝ) c.chartCompact) :
    SupportedField (F := Fin 4 → ℂ) K :=
  (supportedCoordinateEquiv planeCoordinateIsometry K).symm
    ((chartEquiv c.e c.smoothForward c.smoothInverse (modeSupport K) c.supportChart).symm
      (c.freeSeed δ q b))
lemma originalFreeSeed_sub (δ : ℝ) (q : ℕ)
    (b d : SupportedField (F := ℝ) c.chartCompact) :
    c.originalFreeSeed δ q (b - d) = c.originalFreeSeed δ q b - c.originalFreeSeed δ q d := by
  simp only [originalFreeSeed, freeSeed, correctedNormalSeed_sub, map_sub]
theorem originalFreeSeed_bound {δ : ℝ} (hδ : 0 ≤ δ)
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hsmall : τ / s + ε / τ ^ tensorLoss P ≤ 1) (q m : ℕ) {A N : ℝ}
    (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hn : WeightedBound c.e.target s (m + (q + 1) * (tensorOrder P + 1)) N (freeNormal c.realMap))
    (b : SupportedField (F := ℝ) c.chartCompact)
    (hb : supportedWeightedSeminorm c.chartCompact s (m + (q + 1) * (tensorOrder P + 1)) b ≤ A) :
    supportedWeightedSeminorm K s m (c.originalFreeSeed δ q b) ≤
      ((m.factorial : ℝ) * c.J m ^ m * correctedSeedBudget (tensorOrder P) c.C c.D q m N) * A * (δ * τ) := by
  have hz := correctedNormalSeed_bound δ τ c.smoothMap c.realDomain c.chartCompact
    (chartSupport_subset c.e (modeSupport K) c.supportChart) hδ hτ hs hτs hs1 hε hsmall
    c.C c.D c.nonnegC c.nonnegD c.coefficients c.operator c.polynomial q m A N hA hN hn b hb
  unfold originalFreeSeed
  rw [inverse_supportedCoordinateEquiv_norm _ _ hs]
  have hp := chartPull_bound c.e c.smoothForward (modeSupport K) c.supportChart hs hs1
    (c.oneLEJ m) (c.coordinates m) (c.freeSeed δ q b)
  apply hp.trans
  calc
    _ ≤ (m.factorial : ℝ) *
        (correctedSeedBudget (tensorOrder P) c.C c.D q m N * A * (δ * τ)) * c.J m ^ m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _))
        (pow_nonneg (zero_le_one.trans (c.oneLEJ m)) _)
    _ = _ := by ring
end ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.RealModes
open SmallModes
open QuadraticMean (derivativeAmplitude)
lemma phaseZeroTensor_congr {n : ℕ} {φ ψ : Base → ℝ} {Z W : Field n} {p : Base}
    (hφ : φ =ᶠ[nhds p] ψ) (hZ : Z =ᶠ[nhds p] W) (τ : ℝ) :
    phaseZeroTensor τ φ Z p = phaseZeroTensor τ ψ W p := by
  unfold phaseZeroTensor derivativeAmplitude
  rw [Filter.EventuallyEq.fderiv_eq hφ, Filter.EventuallyEq.fderiv_eq hZ, hZ.eq_of_nhds]
lemma phaseZeroTensor_chart {n : ℕ}
    (e : OpenPartialHomeomorph Base Base) (he : ContDiffOn ℝ ∞ e e.source)
    (K : Compacts Base) (hK : (K : Set Base) ⊆ e.source)
    {φ : Base → ℝ} (hφ : ∀ x ∈ e.source, (e x).1 = φ x) (τ : ℝ)
    (Z : JetPolynomial.SupportedField (F := Ambient n) (JetPolynomial.chartSupport e K hK))
    {p : Base} (hp : p ∈ e.source) :
    phaseZeroTensor τ φ (JetPolynomial.chartPull e he K hK Z) p =
      PhaseMean.pullbackField e p (phaseZeroTensor τ Prod.fst Z (e p)) := by
  have hphase : φ =ᶠ[nhds p] (fun x => (e x).1) := by
    filter_upwards [e.open_source.mem_nhds hp] with x hx using (hφ x hx).symm
  have hseed : (JetPolynomial.chartPull e he K hK Z : Field n) =ᶠ[nhds p] Z ∘ e := by
    filter_upwards [e.open_source.mem_nhds hp] with x hx
    exact Set.indicator_of_mem hx _
  rw [phaseZeroTensor_congr hphase hseed τ]
  exact phaseZeroTensor_coordinate (Z.contDiff.differentiable (by simp) _)
    ((he.contDiffAt (e.open_source.mem_nhds hp)).differentiableAt (by simp)) τ
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
open PhaseMean RealModes
open SmallModes (gradientAmplitude)
variable {n : ℕ} {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {s : ℝ≥0}
    (c : PolynomialSolveData P ε G hG φ K τ s)
public def metricMeanInChart (δ : ℝ) (q : ℕ) (b : SupportedField (F := ℝ) c.chartCompact) :
    SmallModes.Base → Tensor := fun y k =>
  normalizedPerturbedMean δ τ c.smoothMap c.realDomain c.chartCompact
    (chartSupport_subset c.e (modeSupport K) c.supportChart) c.operator q b
    (firstDirection k) (secondDirection k) y
public def leadingInChart (b : SupportedField (F := ℝ) c.chartCompact) : SmallModes.Base → Tensor :=
  fun y k => b y ^ 2 * (firstDirection k).1 * (secondDirection k).1
lemma freeSeed_zeroPhase {δ : ℝ} (hδ : δ ≠ 0) (hτ : τ ≠ 0) (q : ℕ)
    (b : SupportedField (F := ℝ) c.chartCompact) {y : SmallModes.Base} (hy : y ∈ c.e.target) :
    phaseZeroTensor τ Prod.fst (c.freeSeed δ q b) y =
      δ ^ 2 • (c.leadingInChart b y + c.metricMeanInChart δ q b y) := by
  funext k
  simp only [phaseZeroTensor, ← SmallModes.gradientAmplitude_eq, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  exact perturbed_seed_mean_identity δ τ hδ hτ c.smoothMap c.realDomain c.chartCompact
    (chartSupport_subset c.e (modeSupport K) c.supportChart) c.operator q b
    (firstDirection k) (secondDirection k) y hy
lemma originalFreeSeed_zeroPhase {δ : ℝ} (hδ : δ ≠ 0) (hτ : τ ≠ 0) (q : ℕ)
    (b : SupportedField (F := ℝ) c.chartCompact) {x : SmallModes.Base} (hx : x ∈ c.e.source) :
    phaseZeroTensor τ (coordinatePhase φ) (coordinateAmplitude (c.originalFreeSeed δ q b)) x =
      δ ^ 2 • (pullbackField c.e x (c.leadingInChart b (c.e x)) +
        pullbackField c.e x (c.metricMeanInChart δ q b (c.e x))) := by
  have he : coordinateAmplitude (c.originalFreeSeed δ q b) =
      (chartPull c.e c.smoothForward (modeSupport K) c.supportChart (c.freeSeed δ q b) : SmallModes.Field 4) := by
    funext y
    change (chartPull c.e c.smoothForward (modeSupport K) c.supportChart (c.freeSeed δ q b))
      (planeCoordinateIsometry (planeCoordinateIsometry.symm y)) = _
    rw [planeCoordinateIsometry.apply_symm_apply]
  rw [he, phaseZeroTensor_chart c.e c.smoothForward (modeSupport K) c.supportChart c.phase τ _ hx,
    c.freeSeed_zeroPhase hδ hτ q b (c.e.map_source hx), map_smul, map_add]
end ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates
public def normalizedPolynomialMean {n : ℕ} (P : Fin n → Expression) (δ ε : ℝ)
    (G : Base → Space) (φ : Base → ℝ) (H : Base → Fin 4 → ℂ) (τ t : ℝ) : Base → ℝ :=
  fun p => δ⁻¹ ^ 2 * quadraticMeanCoefficient P ε G φ H τ t p
lemma normalized_product_scale {δ τ s ε E A D : ℝ} {r p : ℕ}
    (hδ : 0 < δ) (hτ : 0 < τ) (hs : 0 < s) (hτ1 : τ ≤ 1)
    (hε : 0 ≤ ε) (hE : 0 ≤ E) (hA : 0 ≤ A) (hD : 0 ≤ D) (hp : r ≤ p) :
    δ⁻¹ ^ 2 * (E * ε * (A * (δ * τ)) * (D * (δ * τ)) / τ ^ r) ≤
      (τ / s + ε / τ ^ p) * E * A * D := by
  have hfrac : ε / τ ^ r ≤ ε / τ ^ p :=
    div_le_div_of_nonneg_left hε (pow_pos hτ p) (pow_le_pow_of_le_one hτ.le hτ1 hp)
  have hsmall : ε * τ ^ 2 / τ ^ r ≤ τ / s + ε / τ ^ p := by
    calc
      _ = (ε / τ ^ r) * τ ^ 2 := by ring
      _ ≤ ε / τ ^ r := mul_le_of_le_one_right (div_nonneg hε (pow_nonneg hτ.le _))
        (pow_le_one₀ hτ.le hτ1)
      _ ≤ ε / τ ^ p := hfrac
      _ ≤ _ := le_add_of_nonneg_left (div_nonneg hτ.le hs.le)
  calc
    _ = (ε * τ ^ 2 / τ ^ r) * (E * A * D) := by
      field_simp [hδ.ne']
    _ ≤ (τ / s + ε / τ ^ p) * (E * A * D) :=
      mul_le_mul_of_nonneg_right hsmall (mul_nonneg (mul_nonneg hE hA) hD)
    _ = _ := by ring
theorem normalizedPolynomialMean_bounds {n : ℕ} {U : Set Base} {O Q : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (P : Fin n → Expression) (hP : ∀ l, (P l).SmoothCoeffs O)
    (m : ℕ) (B F : ℝ) (hB : 1 ≤ B) (hF : 0 ≤ F) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (G : Base → Space) (φ : Base → ℝ)
      (_hG : ContDiff ℝ ∞ G) (_hφ : ContDiff ℝ ∞ φ) (K : Compacts Base)
      (H J : SupportedField (F := Fin 4 → ℂ) K) (s : ℝ≥0) (δ τ ε A D : ℝ) (p : ℕ),
      0 < δ → 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      0 ≤ ε → ε ≤ 1 → 0 ≤ A → 0 ≤ D → loss P ≤ p →
      Set.MapsTo (lowJet G) U Q → WeightedBound U s (m + order P) B (lowJet G) →
      (∀ v, WeightedBound U s (m + order P) F (fun p => fderiv ℝ φ p (coordinateVector v))) →
      supportedWeightedSeminorm K s (m + order P) H ≤ A * (δ * τ) →
      supportedWeightedSeminorm K s (m + order P) J ≤ A * (δ * τ) →
      supportedWeightedSeminorm K s (m + order P) (H - J) ≤ D * (δ * τ) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        WeightedBound U s m ((τ / s + ε / τ ^ p) * E * A ^ 2)
          (normalizedPolynomialMean P δ ε G φ H τ t) ∧
        WeightedBound U s m ((τ / s + ε / τ ^ p) * (2 * E) * A * D)
          (fun x => normalizedPolynomialMean P δ ε G φ H τ t x -
            normalizedPolynomialMean P δ ε G φ J τ t x) := by
  obtain ⟨Ev, hEv, hv⟩ := supported_quadraticMeanPair_bound hU hO hQ hQO P hP m B F hB hF
  obtain ⟨Ed, hEd, hd⟩ := supported_quadraticMean_difference hU hO hQ hQO P hP m B F hB hF
  let E := max Ev Ed
  have hE : 0 ≤ E := hEv.trans (le_max_left _ _)
  refine ⟨E, hE, ?_⟩
  intro G φ hG hφ K H J s δ τ ε A D p hδ hτ hs hτs hs1 hε hε1 hA hD hp hGQ hGb hφb hH hJ hHJ t ht
  have hτ1 : τ ≤ 1 := hτs.trans hs1
  have hη : 0 ≤ τ / s + ε / τ ^ p :=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hsH := quadraticMeanCoefficient_smooth hO hP hG hφ H.contDiff
    (fun _ hx => hQO (hGQ hx)) ε τ t
  have hsJ := quadraticMeanCoefficient_smooth hO hP hG hφ J.contDiff
    (fun _ hx => hQO (hGQ hx)) ε τ t
  constructor
  · have hh := hv G φ hG hφ K H H s τ ε hτ hs hτs hs1 hε hε1 hGQ hGb hφb t ht
    have hb := hh.mono_const (show Ev * ε * supportedWeightedSeminorm K s _ H *
        supportedWeightedSeminorm K s _ H / τ ^ loss P ≤
        Ev * ε * (A * (δ * τ)) * (A * (δ * τ)) / τ ^ loss P by gcongr)
    have heq : quadraticMeanPair P ε G φ H H τ t = quadraticMeanCoefficient P ε G φ H τ t := by
      funext x
      exact quadraticMeanPair_self P ε G hφ H.contDiff τ t x
    rw [heq] at hb
    have hscaled := hb.const_smul hU.uniqueDiffOn hsH (δ⁻¹ ^ 2)
    change WeightedBound U s m _ (normalizedPolynomialMean P δ ε G φ H τ t) at hscaled
    rw [abs_of_nonneg (sq_nonneg δ⁻¹)] at hscaled
    apply hscaled.mono_const
    calc
      _ ≤ (τ / s + ε / τ ^ p) * Ev * A * A :=
        normalized_product_scale hδ hτ hs hτ1 hε hEv hA hA hp
      _ ≤ (τ / s + ε / τ ^ p) * E * A * A := by gcongr; exact le_max_left _ _
      _ = _ := by ring
  · have hh := hd G φ hG hφ K H J s τ ε (A * (δ * τ)) (D * (δ * τ))
      hτ hs hτs hs1 hε hε1 (by positivity) (by positivity) hGQ hGb hφb hH hJ hHJ t ht
    have hscaled := hh.const_smul hU.uniqueDiffOn (hsH.sub hsJ) (δ⁻¹ ^ 2)
    have heq : (fun x => δ⁻¹ ^ 2 • (quadraticMeanCoefficient P ε G φ H τ t x -
        quadraticMeanCoefficient P ε G φ J τ t x)) =
        fun x => normalizedPolynomialMean P δ ε G φ H τ t x -
          normalizedPolynomialMean P δ ε G φ J τ t x := by
      funext x
      simp only [normalizedPolynomialMean, smul_eq_mul, mul_sub]
    rw [heq, abs_of_nonneg (sq_nonneg δ⁻¹)] at hscaled
    apply hscaled.mono_const
    calc
      _ ≤ (τ / s + ε / τ ^ p) * (2 * Ed) * A * D :=
        normalized_product_scale hδ hτ hs hτ1 hε (by positivity) hA hD hp
      _ ≤ _ := by gcongr; exact le_max_right _ _
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates RealModes
variable {n : ℕ} {U : Set Base} {O Q : Set LowJet}
variable {F : RField 4} {V : Set SmallModes.Base}
theorem correctedPolynomialMean_bounds
    (hU : IsOpen U) (hO : IsOpen O) (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (P : Fin n → Expression) (hP : ∀ l, (P l).SmoothCoeffs O)
    (m : ℕ) (B₀ F₀ : ℝ) (hB₀ : 1 ≤ B₀) (hF₀ : 0 ≤ F₀)
    (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F V)
    (K : Compacts Base) (hKV : (modeSupport K : Set SmallModes.Base) ⊆ V) {L : ℕ}
    (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hD : ∀ m, 0 ≤ D m)
    (q : ℕ) (A N : ℝ) (hA : 0 ≤ A) (hN : 0 ≤ N) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (G : Base → Space) (φ : Base → ℝ)
      (_hG : ContDiff ℝ ∞ G) (_hφ : ContDiff ℝ ∞ φ)
      (s : ℝ≥0) (δ τ ε : ℝ) (p : ℕ),
      0 < δ → 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 →
      loss P ≤ p → τ / s + ε / τ ^ p ≤ 1 →
      Set.MapsTo (lowJet G) U Q → WeightedBound U s (m + order P) B₀ (lowJet G) →
      (∀ v, WeightedBound U s (m + order P) F₀ (fun x => fderiv ℝ φ x (coordinateVector v))) →
      (∀ m, SmallModes.ReconstructionCoefficientBound (fun x => complexify (F x)) V s (m + 1) (B m)) →
      ∀ (R : SupportedField (F := SmallModes.Ambient 4) (modeSupport K) →ₗ[ℝ]
        SupportedField (F := Fin 3 → ℂ) (modeSupport K)),
      (∀ m Z, supportedWeightedSeminorm (modeSupport K) s m (R Z) ≤
        ε / τ ^ p * D m * supportedWeightedSeminorm (modeSupport K) s (m + L) Z) →
      WeightedBound V s (m + order P + (q + 1) * (L + 1)) N (freeNormal F) →
      ∀ (b c : SupportedField (F := ℝ) (modeSupport K)) (d : ℝ), 0 ≤ d →
      supportedWeightedSeminorm (modeSupport K) s (m + order P + (q + 1) * (L + 1)) b ≤ A →
      supportedWeightedSeminorm (modeSupport K) s (m + order P + (q + 1) * (L + 1)) c ≤ A →
      supportedWeightedSeminorm (modeSupport K) s (m + order P + (q + 1) * (L + 1)) (b - c) ≤ A * d →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let Zb := coordinateCorrectedSeed δ τ hF h K hKV R q b
      let Zc := coordinateCorrectedSeed δ τ hF h K hKV R q c
      WeightedBound U s m ((τ / s + ε / τ ^ p) * E)
        (normalizedPolynomialMean P δ ε G φ Zb τ t) ∧
      WeightedBound U s m ((τ / s + ε / τ ^ p) * (2 * E) * d)
        (fun x => normalizedPolynomialMean P δ ε G φ Zb τ t x -
          normalizedPolynomialMean P δ ε G φ Zc τ t x) := by
  obtain ⟨E₀, hE₀, he⟩ := normalizedPolynomialMean_bounds hU hO hQ hQO P hP m B₀ F₀ hB₀ hF₀
  let S := correctedSeedBudget L B D q (m + order P) N
  have hS : 0 ≤ S := correctedSeedBudget_nonneg L B D hB q (m + order P) hN
  refine ⟨E₀ * (S * A) ^ 2, mul_nonneg hE₀ (sq_nonneg _), ?_⟩
  intro G φ hG hφ s δ τ ε p hδ hτ hs hτs hs1 hε hε1 hp hsmall hGQ hGb hφb hc R hR hbN b c d hd hb hcb hbc t ht
  let Zb := coordinateCorrectedSeed δ τ hF h K hKV R q b
  let Zc := coordinateCorrectedSeed δ τ hF h K hKV R q c
  have hzb : supportedWeightedSeminorm K s (m + order P) Zb ≤ S * A * (δ * τ) :=
    coordinateCorrectedSeed_bound δ τ hF h K hKV hδ.le hτ hs hτs hs1 hε hsmall
      B D hB hD hc R hR q (m + order P) A N hA hN hbN b hb
  have hzc : supportedWeightedSeminorm K s (m + order P) Zc ≤ S * A * (δ * τ) :=
    coordinateCorrectedSeed_bound δ τ hF h K hKV hδ.le hτ hs hτs hs1 hε hsmall
      B D hB hD hc R hR q (m + order P) A N hA hN hbN c hcb
  have hzd : supportedWeightedSeminorm K s (m + order P) (Zb - Zc) ≤ S * (A * d) * (δ * τ) := by
    have hh := coordinateCorrectedSeed_bound δ τ hF h K hKV hδ.le hτ hs hτs hs1 hε hsmall
      B D hB hD hc R hR q (m + order P) (A * d) N (mul_nonneg hA hd) hN hbN (b - c) hbc
    rw [coordinateCorrectedSeed_sub] at hh
    exact hh
  have hh := he G φ hG hφ K Zb Zc s δ τ ε (S * A) (S * (A * d)) p
    hδ hτ hs hτs hs1 hε hε1 (mul_nonneg hS hA) (mul_nonneg hS (mul_nonneg hA hd))
    hp hGQ hGb hφb hzb hzc hzd t ht
  dsimp only
  constructor
  · convert hh.1 using 1
    ring
  · convert hh.2 using 1
    ring
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates
lemma normalizedPolynomialMean_tsupport {n : ℕ} (P : Fin n → Expression) (δ ε : ℝ)
    (G : Base → Space) {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {H : Base → Fin 4 → ℂ} (hH : ContDiff ℝ ∞ H) (τ t : ℝ) :
    tsupport (normalizedPolynomialMean P δ ε G φ H τ t) ⊆ tsupport H :=
  tsupport_mul_subset_right.trans (quadraticMeanCoefficient_tsupport P ε G hφ hH τ t)
lemma normalizedPolynomialMean_smooth {n : ℕ} {P : Fin n → Expression}
    {U : Set Base} {O : Set LowJet} (hU : IsOpen U) (hO : IsOpen O)
    (hP : ∀ l, (P l).SmoothCoeffs O) {G : Base → Space} {φ : Base → ℝ}
    (hG : ContDiff ℝ ∞ G) (hφ : ContDiff ℝ ∞ φ)
    (hQ : Set.MapsTo (lowJet G) U O) (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    (H : SupportedField (F := Fin 4 → ℂ) K) (δ ε τ t : ℝ) :
    ContDiff ℝ ∞ (normalizedPolynomialMean P δ ε G φ H τ t) := by
  exact ((polynomialMeanField hU hO hP hG hφ hQ K hKU H ε τ t).contDiff).const_smul (δ⁻¹ ^ 2)
lemma normalizedPolynomialMean_extend {n : ℕ} {P : Fin n → Expression}
    {U : Set Base} (hU : IsOpen U) {G : Base → Space} {φ : Base → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    (H : SupportedField (F := Fin 4 → ℂ) K) (δ ε τ t : ℝ)
    {s C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hb : WeightedBound U s m C (normalizedPolynomialMean P δ ε G φ H τ t)) :
    ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m C (normalizedPolynomialMean P δ ε G φ H τ t) :=
  hb.extend_support hU
    (((normalizedPolynomialMean_tsupport P δ ε G hφ H.contDiff τ t).trans H.tsupport_subset).trans hKU) hC
lemma normalizedPolynomialMean_difference_extend {n : ℕ} {P : Fin n → Expression}
    {U : Set Base} (hU : IsOpen U) {G : Base → Space} {φ : Base → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    (H J : SupportedField (F := Fin 4 → ℂ) K) (δ ε τ t : ℝ)
    {s C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hb : WeightedBound U s m C (fun x => normalizedPolynomialMean P δ ε G φ H τ t x -
      normalizedPolynomialMean P δ ε G φ J τ t x)) :
    ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m C (fun x => normalizedPolynomialMean P δ ε G φ H τ t x -
      normalizedPolynomialMean P δ ε G φ J τ t x) := by
  apply hb.extend_support hU _ hC
  apply (tsupport_sub _ _).trans
  apply Set.union_subset
  · exact ((normalizedPolynomialMean_tsupport P δ ε G hφ H.contDiff τ t).trans H.tsupport_subset).trans hKU
  · exact ((normalizedPolynomialMean_tsupport P δ ε G hφ J.contDiff τ t).trans J.tsupport_subset).trans hKU
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.SmallModes
open JetPolynomial WeightedEstimates
variable {n : ℕ} {G : Field n} {U : Set Base}
public def freeMeanBudget (n L : ℕ) (B D : ℕ → ℝ) (q m : ℕ) : ℝ :=
  let A := freeModeBudget n L B D q (m + 1)
  (n : ℝ) * 2 ^ m * ((1 + 2 * A) * (2 + 2 * A) + (1 + 2 * A))
lemma freeMeanBudget_nonneg (n L : ℕ) (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (q m : ℕ) :
    0 ≤ freeMeanBudget n L B D q m := by
  have hA := freeModeBudget_nonneg n L B D hB q (m + 1)
  unfold freeMeanBudget
  positivity
theorem freeMeanBudget_bound (τ : ℝ) (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {s : ℝ≥0} {ε : ℝ} {p L : ℕ}
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hsmall : τ / s + ε / τ ^ p ≤ 1)
    (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hD : ∀ m, 0 ≤ D m)
    (hc : ∀ m, ReconstructionCoefficientBound G U s (m + 1) (B m))
    (R : SupportedField (F := Ambient n) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (hR : ∀ m Z, supportedWeightedSeminorm K s m (R Z) ≤
      ε / τ ^ p * D m * supportedWeightedSeminorm K s (m + L) Z) (q m : ℕ) :
    let N := m + 1 + (q + 1) * (L + 1)
    let η := τ / s + ε / τ ^ p
    let T := perturbedFreeLM τ hG h K hKU R q
    ∀ (V W : SupportedField (F := Ambient n) K),
      FreeCoefficient G U V → FreeCoefficient G U W →
      ∀ v w : Base, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m
        (freeMeanBudget n L B D q m * supportedWeightedSeminorm K s N V * supportedWeightedSeminorm K s N W * η / τ ^ 2)
        (seedMeanError τ T V W v w) := by
  dsimp only
  let A := freeModeBudget n L B D q (m + 1)
  have hA : 0 ≤ A := freeModeBudget_nonneg n L B D hB q (m + 1)
  let η := τ / s + ε / τ ^ p
  let N := m + 1 + (q + 1) * (L + 1)
  let T := perturbedFreeLM τ hG h K hKU R q
  have hη : 0 ≤ η := add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hratio : τ / s ≤ η := le_add_of_nonneg_right (div_nonneg hε (pow_nonneg hτ.le _))
  have hw (V : SupportedField (F := Ambient n) K) (hV : FreeCoefficient G U V) :
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s (m + 1) ((1 + A) * supportedWeightedSeminorm K s N V) (T V) ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m (η * (A * supportedWeightedSeminorm K s N V)) (fun x => T V x - V x) ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m (supportedWeightedSeminorm K s N V) V := by
    have he := freeModeBudget_bound hG h K hKU hτ hs hτs hs1 hε hsmall B D hB hD hc R hR q (m + 1) V hV
    have hz := freeModeBudget_size hG h K hKU hτ hs hτs hs1 hε hsmall B D hB hD hc R hR q (m + 1) V hV
    refine ⟨(weightedBound_of_supportedSeminorm s (m + 1) (T V)).mono_const hz, ?_, ?_⟩
    · have he' := ((weightedBound_of_supportedSeminorm s (m + 1) (T V - V)).mono_const he).mono_order
        (show m ≤ m + 1 by omega)
      exact (he'.congr (fun _ _ => rfl) : ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m _ (fun x => T V x - V x)).mono_const (by dsimp [η]; linarith)
    · exact (weightedBound_of_supportedSeminorm s N V).mono_order (by dsimp [N]; omega)
  intro V W hV hW v w hv hw'
  obtain ⟨hZ, hE, hVb⟩ := hw V hV
  obtain ⟨hZ', hE', hWb⟩ := hw W hW
  have hVN : 0 ≤ supportedWeightedSeminorm K s N V := apply_nonneg _ _
  have hWN : 0 ≤ supportedWeightedSeminorm K s N W := apply_nonneg _ _
  have hm := weighted_mean_small_error isOpen_univ hτ hs hη hsmall hratio
    (mul_nonneg (by linarith : 0 ≤ 1 + A) hVN) (mul_nonneg hA hVN) hVN
    (mul_nonneg (by linarith : 0 ≤ 1 + A) hWN) (mul_nonneg hA hWN) hWN
    (T V).contDiff.contDiffOn V.contDiff.contDiffOn (T W).contDiff.contDiffOn W.contDiff.contDiffOn
    hZ hE hVb hZ' hE' hWb v w hv hw'
  change ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m _ (seedMeanError τ T V W v w) at hm
  convert hm using 1
  dsimp [freeMeanBudget, A]
  ring
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.SmallModes
open JetPolynomial WeightedEstimates
variable {n : ℕ} {G : Field n} {U : Set Base}
theorem freeMeanBudget_difference (τ : ℝ) (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {s : ℝ≥0} {ε : ℝ} {p L : ℕ}
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hsmall : τ / s + ε / τ ^ p ≤ 1)
    (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hD : ∀ m, 0 ≤ D m)
    (hc : ∀ m, ReconstructionCoefficientBound G U s (m + 1) (B m))
    (R : SupportedField (F := Ambient n) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (hR : ∀ m Z, supportedWeightedSeminorm K s m (R Z) ≤
      ε / τ ^ p * D m * supportedWeightedSeminorm K s (m + L) Z) (q m : ℕ) :
    let N := m + 1 + (q + 1) * (L + 1)
    let η := τ / s + ε / τ ^ p
    let T := perturbedFreeLM τ hG h K hKU R q
    ∀ (V W : SupportedField (F := Ambient n) K),
      FreeCoefficient G U V → FreeCoefficient G U W →
      ∀ a d : ℝ, 0 ≤ a → 0 ≤ d →
      supportedWeightedSeminorm K s N V ≤ a → supportedWeightedSeminorm K s N W ≤ a →
      supportedWeightedSeminorm K s N (V - W) ≤ d →
      ∀ v w : Base, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m (2 * freeMeanBudget n L B D q m * a * d * η / τ ^ 2)
        (fun x => seedMeanError τ T V V v w x - seedMeanError τ T W W v w x) := by
  dsimp only
  let C := freeMeanBudget n L B D q m
  have hC : 0 ≤ C := freeMeanBudget_nonneg n L B D hB q m
  have hcmean := freeMeanBudget_bound τ hG h K hKU hτ hs hτs hs1 hε hsmall B D hB hD hc R hR q m
  intro V W hV hW a d ha hd hVa hWa hDiff v w hv hw
  have hsub : FreeCoefficient G U (V - W : SupportedField (F := Ambient n) K) := hV.sub hW
  have h1 := hcmean (V - W) V hsub hV v w hv hw
  have h2 := hcmean W (V - W) hW hsub v w hv hw
  have hη : 0 ≤ τ / s + ε / τ ^ p :=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have h1' := h1.mono_const (show C * supportedWeightedSeminorm K s _ (V - W) *
      supportedWeightedSeminorm K s _ V * (τ / s + ε / τ ^ p) / τ ^ 2 ≤
      C * d * a * (τ / s + ε / τ ^ p) / τ ^ 2 by
    gcongr)
  have h2' := h2.mono_const (show C * supportedWeightedSeminorm K s _ W *
      supportedWeightedSeminorm K s _ (V - W) * (τ / s + ε / τ ^ p) / τ ^ 2 ≤
      C * a * d * (τ / s + ε / τ ^ p) / τ ^ 2 by
    gcongr)
  have hadd := h1'.add isOpen_univ.uniqueDiffOn hs.le
    (seedMeanError_smooth τ _ (V - W) V v w).contDiffOn
    (seedMeanError_smooth τ _ W (V - W) v w).contDiffOn h2'
  have he := hadd.congr (fun x _ => seedMeanError_difference τ _ V W v w x)
  convert he using 1
  ring
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.RealModes
open SmallModes WeightedEstimates
open JetPolynomial (SupportedField supportedWeightedSeminorm)
variable {F : RField 4} {U : Set Base}
public def normalizedMeanBudget (L : ℕ) (B D : ℕ → ℝ) (q m : ℕ) (N : ℝ) : ℝ :=
  freeMeanBudget 4 L B D q m *
    (Real.sqrt 2 * 2 ^ (m + 1 + (q + 1) * (L + 1)) * N) ^ 2
lemma normalizedMeanBudget_nonneg (L : ℕ) (B D : ℕ → ℝ)
    (hB : ∀ m, 0 ≤ B m) (q m : ℕ) (N : ℝ) :
    0 ≤ normalizedMeanBudget L B D q m N :=
  mul_nonneg (freeMeanBudget_nonneg 4 L B D hB q m) (sq_nonneg _)
theorem normalizedMeanBudget_bound (δ τ : ℝ) (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {s : ℝ≥0} {ε : ℝ} {p L : ℕ}
    (hδ : 0 < δ) (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hsmall : τ / s + ε / τ ^ p ≤ 1)
    (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hD : ∀ m, 0 ≤ D m)
    (hc : ∀ m, ReconstructionCoefficientBound (fun p => complexify (F p)) U s (m + 1) (B m))
    (R : SupportedField (F := Ambient 4) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (hR : ∀ m Z, supportedWeightedSeminorm K s m (R Z) ≤
      ε / τ ^ p * D m * supportedWeightedSeminorm K s (m + L) Z)
    (q m : ℕ) (A N : ℝ) (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hbN : WeightedBound U s (m + 1 + (q + 1) * (L + 1)) N (freeNormal F)) :
    ∀ b : SupportedField (F := ℝ) K,
      supportedWeightedSeminorm K s (m + 1 + (q + 1) * (L + 1)) b ≤ A →
      ∀ v w : Base, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m ((τ / s + ε / τ ^ p) * (normalizedMeanBudget L B D q m N * A ^ 2))
        (normalizedPerturbedMean δ τ hF h K hKU R q b v w) := by
  let C := freeMeanBudget 4 L B D q m
  have hC : 0 ≤ C := freeMeanBudget_nonneg 4 L B D hB q m
  have hm := freeMeanBudget_bound τ (contDiff_complexify hF) (h.complexDomain hF)
    K hKU hτ hs hτs hs1 hε hsmall B D hB hD hc R hR q m
  let r := m + 1 + (q + 1) * (L + 1)
  let S := Real.sqrt 2 * 2 ^ r * A * N
  have hS : 0 ≤ S := by dsimp [S]; positivity
  intro b hb v w hv hw
  let V := supportedFreeSeed δ τ hF h K hKU b
  have hV := supportedFreeSeed_isFree δ τ hF h K hKU b
  have hn := supportedFreeSeed_bound hF h K hKU b hδ.le hτ.le hs hA hN r hb hbN
  have hh := hm V V hV hV v w hv hw
  have hη : 0 ≤ τ / s + ε / τ ^ p :=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hh' := hh.mono_const (show C * supportedWeightedSeminorm K s r V *
      supportedWeightedSeminorm K s r V * (τ / s + ε / τ ^ p) / τ ^ 2 ≤
      C * (S * (δ * τ)) * (S * (δ * τ)) * (τ / s + ε / τ ^ p) / τ ^ 2 by
    gcongr)
  have hsm := seedMeanError_smooth τ
    (perturbedFreeLM τ (contDiff_complexify hF) (h.complexDomain hF) K hKU R q) V V v w
  have hscaled := hh'.const_smul isOpen_univ.uniqueDiffOn hsm.contDiffOn (δ⁻¹ ^ 2)
  change ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m _ (normalizedPerturbedMean δ τ hF h K hKU R q b v w) at hscaled
  convert hscaled using 1
  rw [abs_of_nonneg (sq_nonneg δ⁻¹)]
  dsimp [normalizedMeanBudget, C, S, r]
  field_simp [hδ.ne', hτ.ne']
theorem normalizedMeanBudget_difference (δ τ : ℝ) (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {s : ℝ≥0} {ε : ℝ} {p L : ℕ}
    (hδ : 0 < δ) (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hsmall : τ / s + ε / τ ^ p ≤ 1)
    (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hD : ∀ m, 0 ≤ D m)
    (hc : ∀ m, ReconstructionCoefficientBound (fun p => complexify (F p)) U s (m + 1) (B m))
    (R : SupportedField (F := Ambient 4) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (hR : ∀ m Z, supportedWeightedSeminorm K s m (R Z) ≤
      ε / τ ^ p * D m * supportedWeightedSeminorm K s (m + L) Z)
    (q m : ℕ) (A N : ℝ) (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hbN : WeightedBound U s (m + 1 + (q + 1) * (L + 1)) N (freeNormal F)) :
    ∀ (b c : SupportedField (F := ℝ) K) (d : ℝ), 0 ≤ d →
      supportedWeightedSeminorm K s (m + 1 + (q + 1) * (L + 1)) b ≤ A →
      supportedWeightedSeminorm K s (m + 1 + (q + 1) * (L + 1)) c ≤ A →
      supportedWeightedSeminorm K s (m + 1 + (q + 1) * (L + 1)) (b - c) ≤ d →
      ∀ v w : Base, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m (2 * normalizedMeanBudget L B D q m N * A * (τ / s + ε / τ ^ p) * d)
        (fun x => normalizedPerturbedMean δ τ hF h K hKU R q b v w x -
          normalizedPerturbedMean δ τ hF h K hKU R q c v w x) := by
  let C := 2 * freeMeanBudget 4 L B D q m
  have hm := freeMeanBudget_difference τ (contDiff_complexify hF) (h.complexDomain hF)
    K hKU hτ hs hτs hs1 hε hsmall B D hB hD hc R hR q m
  let r := m + 1 + (q + 1) * (L + 1)
  let S := Real.sqrt 2 * 2 ^ r * N
  have hS : 0 ≤ S := by dsimp [S]; positivity
  intro b c d hd hb hc' hbc v w hv hw
  let V := supportedFreeSeed δ τ hF h K hKU b
  let W := supportedFreeSeed δ τ hF h K hKU c
  have hV := supportedFreeSeed_isFree δ τ hF h K hKU b
  have hW := supportedFreeSeed_isFree δ τ hF h K hKU c
  have hvn := supportedFreeSeed_bound hF h K hKU b hδ.le hτ.le hs hA hN r hb hbN
  have hwn := supportedFreeSeed_bound hF h K hKU c hδ.le hτ.le hs hA hN r hc' hbN
  have hdn := supportedFreeSeed_bound hF h K hKU (b - c) hδ.le hτ.le hs hd hN r hbc hbN
  rw [supportedFreeSeed_sub] at hdn
  have hva : supportedWeightedSeminorm K s r V ≤ S * A * (δ * τ) := by
    convert hvn using 1
    dsimp [S]
    ring
  have hwa : supportedWeightedSeminorm K s r W ≤ S * A * (δ * τ) := by
    convert hwn using 1
    dsimp [S]
    ring
  have hda : supportedWeightedSeminorm K s r (V - W) ≤ S * d * (δ * τ) := by
    convert hdn using 1
    dsimp [S]
    ring
  have hh := hm V W hV hW (S * A * (δ * τ)) (S * d * (δ * τ))
    (by positivity) (by positivity) hva hwa hda v w hv hw
  let T := perturbedFreeLM τ (contDiff_complexify hF) (h.complexDomain hF) K hKU R q
  have hsm := (seedMeanError_smooth τ T V V v w).sub (seedMeanError_smooth τ T W W v w)
  have hh' := hh.const_smul isOpen_univ.uniqueDiffOn hsm.contDiffOn (δ⁻¹ ^ 2)
  have hcongr := hh'.congr (fun x _ => show
      normalizedPerturbedMean δ τ hF h K hKU R q b v w x -
        normalizedPerturbedMean δ τ hF h K hKU R q c v w x =
      δ⁻¹ ^ 2 • (seedMeanError τ T V V v w x - seedMeanError τ T W W v w x) by
    change δ⁻¹ ^ 2 * _ - δ⁻¹ ^ 2 * _ = δ⁻¹ ^ 2 * (_ - _)
    ring)
  convert hcongr using 1
  rw [abs_of_nonneg (sq_nonneg δ⁻¹)]
  dsimp [normalizedMeanBudget, C, S, r]
  field_simp [hδ.ne', hτ.ne']
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates RealModes
variable {n : ℕ} {U : Set Base} {O Q : Set LowJet}
variable {F : RField 4} {V : Set SmallModes.Base}
public def combinedSeedMean (P : Fin n → Expression) (δ τ ε : ℝ) (G : Base → Space)
    (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F V)
    (K : Compacts Base) (hKV : (modeSupport K : Set SmallModes.Base) ⊆ V)
    (R : SupportedField (F := SmallModes.Ambient 4) (modeSupport K) →ₗ[ℝ]
      SupportedField (F := Fin 3 → ℂ) (modeSupport K))
    (q : ℕ) (b : SupportedField (F := ℝ) (modeSupport K)) (v w : SmallModes.Base) (x : Base) : ℝ :=
  normalizedPerturbedMean δ τ hF h (modeSupport K) hKV R q b v w (planeCoordinateIsometry x) +
    normalizedPolynomialMean P δ ε G firstPhase (coordinateCorrectedSeed δ τ hF h K hKV R q b) τ 0 x
lemma normalizedPerturbedMean_smooth (δ τ : ℝ) (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F V)
    (K : Compacts Base) (hKV : (modeSupport K : Set SmallModes.Base) ⊆ V)
    (R : SupportedField (F := SmallModes.Ambient 4) (modeSupport K) →ₗ[ℝ]
      SupportedField (F := Fin 3 → ℂ) (modeSupport K))
    (q : ℕ) (b : SupportedField (F := ℝ) (modeSupport K)) (v w : SmallModes.Base) :
    ContDiff ℝ ∞ (normalizedPerturbedMean δ τ hF h (modeSupport K) hKV R q b v w) :=
  (SmallModes.seedMeanError_smooth τ
    (SmallModes.perturbedFreeLM τ (contDiff_complexify hF) (h.complexDomain hF) (modeSupport K) hKV R q)
    (supportedFreeSeed δ τ hF h (modeSupport K) hKV b)
    (supportedFreeSeed δ τ hF h (modeSupport K) hKV b) v w).const_smul (δ⁻¹ ^ 2)
theorem combinedSeedMean_bounds
    (hU : IsOpen U) (hO : IsOpen O) (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (P : Fin n → Expression) (hP : ∀ l, (P l).SmoothCoeffs O)
    (m : ℕ) (B₀ : ℝ) (hB₀ : 1 ≤ B₀)
    (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F V)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) (hKV : (modeSupport K : Set SmallModes.Base) ⊆ V) {L : ℕ}
    (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hD : ∀ m, 0 ≤ D m)
    (q : ℕ) (A N : ℝ) (hA : 0 ≤ A) (hN : 0 ≤ N) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (G : Base → Space) (_hG : ContDiff ℝ ∞ G)
      (s : ℝ≥0) (δ τ ε : ℝ) (p : ℕ),
      0 < δ → 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 →
      loss P ≤ p → τ / s + ε / τ ^ p ≤ 1 →
      Set.MapsTo (lowJet G) U Q → WeightedBound U s (m + order P) B₀ (lowJet G) →
      (∀ m, SmallModes.ReconstructionCoefficientBound (fun x => complexify (F x)) V s (m + 1) (B m)) →
      ∀ (R : SupportedField (F := SmallModes.Ambient 4) (modeSupport K) →ₗ[ℝ]
        SupportedField (F := Fin 3 → ℂ) (modeSupport K)),
      (∀ m Z, supportedWeightedSeminorm (modeSupport K) s m (R Z) ≤
        ε / τ ^ p * D m * supportedWeightedSeminorm (modeSupport K) s (m + L) Z) →
      WeightedBound V s (m + order P + 1 + (q + 1) * (L + 1)) N (freeNormal F) →
      ∀ (b c : SupportedField (F := ℝ) (modeSupport K)) (d : ℝ), 0 ≤ d →
      supportedWeightedSeminorm (modeSupport K) s (m + order P + 1 + (q + 1) * (L + 1)) b ≤ A →
      supportedWeightedSeminorm (modeSupport K) s (m + order P + 1 + (q + 1) * (L + 1)) c ≤ A →
      supportedWeightedSeminorm (modeSupport K) s (m + order P + 1 + (q + 1) * (L + 1)) (b - c) ≤ A * d →
      ∀ v w : SmallModes.Base, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m ((τ / s + ε / τ ^ p) * E)
        (combinedSeedMean P δ τ ε G hF h K hKV R q b v w) ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m ((τ / s + ε / τ ^ p) * (2 * E) * d)
        (fun x => combinedSeedMean P δ τ ε G hF h K hKV R q b v w x -
          combinedSeedMean P δ τ ε G hF h K hKV R q c v w x) := by
  obtain ⟨Ep, hEp, hpoly⟩ := correctedPolynomialMean_bounds hU hO hQ hQO P hP m B₀ 1 hB₀ zero_le_one
    hF h K hKV B D hB hD q A N hA hN
  let M := normalizedMeanBudget L B D q m N
  have hM : 0 ≤ M := normalizedMeanBudget_nonneg L B D hB q m N
  refine ⟨M * A ^ 2 + Ep, add_nonneg (mul_nonneg hM (sq_nonneg A)) hEp, ?_⟩
  intro G hG s δ τ ε p hδ hτ hs hτs hs1 hε hε1 hp hsmall hGQ hGb hc R hR hbN b c d hd hb hcb hbc v w hv hw
  have hmOrder : m + 1 + (q + 1) * (L + 1) ≤ m + order P + 1 + (q + 1) * (L + 1) := by omega
  have hpOrder : m + order P + (q + 1) * (L + 1) ≤ m + order P + 1 + (q + 1) * (L + 1) := by omega
  have hbm := (supportedWeightedSeminorm_mono s hmOrder b).trans hb
  have hcm := (supportedWeightedSeminorm_mono s hmOrder c).trans hcb
  have hdm := (supportedWeightedSeminorm_mono s hmOrder (b - c)).trans hbc
  have hnm := hbN.mono_order hmOrder
  have hmv := normalizedMeanBudget_bound δ τ hF h (modeSupport K) hKV hδ hτ hs hτs hs1 hε hsmall
    B D hB hD hc R hR q m A N hA hN hnm b hbm v w hv hw
  have hmd := normalizedMeanBudget_difference δ τ hF h (modeSupport K) hKV hδ hτ hs hτs hs1 hε hsmall
    B D hB hD hc R hR q m A N hA hN hnm b c (A * d) (mul_nonneg hA hd) hbm hcm hdm v w hv hw
  have hsmb := normalizedPerturbedMean_smooth δ τ hF h K hKV R q b v w
  have hsmc := normalizedPerturbedMean_smooth δ τ hF h K hKV R q c v w
  have hmvc := weightedBound_comp_isometry planeCoordinateIsometry hsmb hmv
  have hmdc := weightedBound_comp_isometry planeCoordinateIsometry (hsmb.sub hsmc) hmd
  have hh := hpoly G firstPhase hG firstPhase_smooth s δ τ ε p hδ hτ hs hτs hs1 hε hε1 hp hsmall
    hGQ hGb (firstPhase_derivative_bound U s (m + order P)) hc R hR (hbN.mono_order hpOrder)
    b c d hd ((supportedWeightedSeminorm_mono s hpOrder b).trans hb)
    ((supportedWeightedSeminorm_mono s hpOrder c).trans hcb)
    ((supportedWeightedSeminorm_mono s hpOrder (b - c)).trans hbc) 0 (by simp)
  let Zb := coordinateCorrectedSeed δ τ hF h K hKV R q b
  let Zc := coordinateCorrectedSeed δ τ hF h K hKV R q c
  have hη : 0 ≤ τ / s + ε / τ ^ p :=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hpv := normalizedPolynomialMean_extend hU firstPhase_smooth K hKU Zb δ ε τ 0
    (mul_nonneg hη hEp) hh.1
  have hpd := normalizedPolynomialMean_difference_extend hU firstPhase_smooth K hKU Zb Zc δ ε τ 0
    (by positivity) hh.2
  have hpmb := normalizedPolynomialMean_smooth hU hO hP hG firstPhase_smooth
    (fun _ hx => hQO (hGQ hx)) K hKU Zb δ ε τ 0
  have hpmc := normalizedPolynomialMean_smooth hU hO hP hG firstPhase_smooth
    (fun _ hx => hQO (hGQ hx)) K hKU Zc δ ε τ 0
  constructor
  · have hh := hmvc.add isOpen_univ.uniqueDiffOn hs.le
      (hsmb.comp planeCoordinateIsometry.contDiff).contDiffOn hpmb.contDiffOn hpv
    change ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m _ (combinedSeedMean P δ τ ε G hF h K hKV R q b v w) at hh
    convert hh using 1
    dsimp only [M]
    ring
  · have hh := hmdc.add isOpen_univ.uniqueDiffOn hs.le
      ((hsmb.sub hsmc).comp planeCoordinateIsometry.contDiff).contDiffOn (hpmb.sub hpmc).contDiffOn hpd
    have he := hh.congr (fun x _ => show
        combinedSeedMean P δ τ ε G hF h K hKV R q b v w x -
          combinedSeedMean P δ τ ε G hF h K hKV R q c v w x = _ by
      dsimp only [combinedSeedMean, Function.comp_apply, Pi.sub_apply]
      ring)
    convert he using 1
    dsimp only [M]
    ring
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.SmallModes
open JetPolynomial
lemma seedMeanError_zero_outside {n : ℕ} (τ : ℝ) (K : Compacts Base)
    (T : SupportedField (F := Ambient n) K →ₗ[ℝ] SupportedField (F := Ambient n) K)
    (V W : SupportedField (F := Ambient n) K) (v w p : Base) (hp : p ∉ (K : Set Base)) :
    seedMeanError τ T V W v w p = 0 := by
  have hV : p ∉ tsupport V := fun hx => hp (V.tsupport_subset hx)
  have hTV : p ∉ tsupport (T V) := fun hx => hp ((T V).tsupport_subset hx)
  have hd : gradientAmplitude τ (T V) v p = 0 := by
    simp only [gradientAmplitude, coordDeriv, fderiv_of_notMem_tsupport ℝ hTV,
      zero_apply, image_eq_zero_of_notMem_tsupport hTV, smul_zero, add_zero]
  have hl : leadingDerivative τ V v p = 0 := by
    simp only [leadingDerivative, image_eq_zero_of_notMem_tsupport hV, smul_zero]
  simp only [seedMeanError, hd, hl, QuadraticMean.zeroPair, zero_dotProduct, Complex.zero_re,
    zero_div, sub_self]
end ClosedSurfaceR4.SmallModes
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates RealModes
variable {n : ℕ} {F : RField 4} {V : Set SmallModes.Base}
lemma combinedSeedMean_tsupport (P : Fin n → Expression) (δ τ ε : ℝ) (G : Base → Space)
    (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F V)
    (K : Compacts Base) (hKV : (modeSupport K : Set SmallModes.Base) ⊆ V)
    (R : SupportedField (F := SmallModes.Ambient 4) (modeSupport K) →ₗ[ℝ]
      SupportedField (F := Fin 3 → ℂ) (modeSupport K))
    (q : ℕ) (b : SupportedField (F := ℝ) (modeSupport K)) (v w : SmallModes.Base) :
    tsupport (combinedSeedMean P δ τ ε G hF h K hKV R q b v w) ⊆ K := by
  apply closure_minimal _ K.isCompact.isClosed
  intro x hx
  by_contra hn
  have he : planeCoordinateIsometry x ∉ (modeSupport K : Set SmallModes.Base) := by
    rintro ⟨y, hy, hey⟩
    exact hn (planeCoordinateIsometry.injective hey ▸ hy)
  have hm : normalizedPerturbedMean δ τ hF h (modeSupport K) hKV R q b v w
      (planeCoordinateIsometry x) = 0 := by
    dsimp only [normalizedPerturbedMean]
    rw [SmallModes.seedMeanError_zero_outside τ (modeSupport K) _ _ _ v w _ he, mul_zero]
  let Z := coordinateCorrectedSeed δ τ hF h K hKV R q b
  have hZ : x ∉ tsupport Z := fun hz => hn (Z.tsupport_subset hz)
  have hp : normalizedPolynomialMean P δ ε G firstPhase Z τ 0 x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hz => hZ
      (normalizedPolynomialMean_tsupport P δ ε G firstPhase_smooth Z.contDiff τ 0 hz))
  exact hx (by change _ + _ = 0; rw [hm, hp, zero_add])
lemma combinedSeedMean_smooth {P : Fin n → Expression} {U : Set Base} {O : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hP : ∀ l, (P l).SmoothCoeffs O)
    (δ τ ε : ℝ) {G : Base → Space} (hG : ContDiff ℝ ∞ G)
    (hGQ : Set.MapsTo (lowJet G) U O)
    (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F V)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    (hKV : (modeSupport K : Set SmallModes.Base) ⊆ V)
    (R : SupportedField (F := SmallModes.Ambient 4) (modeSupport K) →ₗ[ℝ]
      SupportedField (F := Fin 3 → ℂ) (modeSupport K))
    (q : ℕ) (b : SupportedField (F := ℝ) (modeSupport K)) (v w : SmallModes.Base) :
    ContDiff ℝ ∞ (combinedSeedMean P δ τ ε G hF h K hKV R q b v w) :=
  ((normalizedPerturbedMean_smooth δ τ hF h K hKV R q b v w).comp planeCoordinateIsometry.contDiff).add
    (normalizedPolynomialMean_smooth hU hO hP hG firstPhase_smooth hGQ K hKU
      (coordinateCorrectedSeed δ τ hF h K hKV R q b) δ ε τ 0)
lemma combined_seed_mean_identity (P : Fin n → Expression) (δ τ ε : ℝ)
    (hδ : δ ≠ 0) (hτ : τ ≠ 0) (G : Base → Space)
    (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F V)
    (K : Compacts Base) (hKV : (modeSupport K : Set SmallModes.Base) ⊆ V)
    (R : SupportedField (F := SmallModes.Ambient 4) (modeSupport K) →ₗ[ℝ]
      SupportedField (F := Fin 3 → ℂ) (modeSupport K))
    (q : ℕ) (b : SupportedField (F := ℝ) (modeSupport K)) (v w : SmallModes.Base)
    (x : Base) (hx : planeCoordinateIsometry x ∈ V) :
    let Z := correctedNormalSeed δ τ hF h (modeSupport K) hKV R q b
    let H := coordinateCorrectedSeed δ τ hF h K hKV R q b
    QuadraticMean.zeroPair (SmallModes.gradientAmplitude τ Z v (planeCoordinateIsometry x))
        (SmallModes.gradientAmplitude τ Z w (planeCoordinateIsometry x)) +
      quadraticMeanCoefficient P ε G firstPhase H τ 0 x =
        δ ^ 2 * (b (planeCoordinateIsometry x) ^ 2 * v.1 * w.1 +
          combinedSeedMean P δ τ ε G hF h K hKV R q b v w x) := by
  dsimp only
  rw [show correctedNormalSeed δ τ hF h (modeSupport K) hKV R q b =
      SmallModes.perturbedFreeLM τ (contDiff_complexify hF) (h.complexDomain hF) (modeSupport K) hKV R q
        (supportedFreeSeed δ τ hF h (modeSupport K) hKV b) from rfl,
    perturbed_seed_mean_identity δ τ hδ hτ hF h (modeSupport K) hKV R q b v w _ hx]
  dsimp only [combinedSeedMean, normalizedPolynomialMean]
  field_simp [hδ]
  ring
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.RealModes
open SmallModes JetPolynomial
lemma normalizedPerturbedMean_smooth_general {F : RField 4} {U : Set SmallModes.Base}
    (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F U) (K : Compacts SmallModes.Base)
    (hKU : (K : Set SmallModes.Base) ⊆ U)
    (R : SupportedField (F := Ambient 4) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (δ τ : ℝ) (q : ℕ) (b : SupportedField (F := ℝ) K) (v w : SmallModes.Base) :
    ContDiff ℝ ∞ (normalizedPerturbedMean δ τ hF h K hKU R q b v w) :=
  (seedMeanError_smooth τ (perturbedFreeLM τ (contDiff_complexify hF) (h.complexDomain hF) K hKU R q)
    (supportedFreeSeed δ τ hF h K hKU b) (supportedFreeSeed δ τ hF h K hKU b) v w).const_smul (δ⁻¹ ^ 2)
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
open PhaseMean RealModes WeightedEstimates
variable {n : ℕ} {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {s : ℝ≥0}
    (c : PolynomialSolveData P ε G hG φ K τ s)
public def metricMeanFieldInChart (δ : ℝ) (q : ℕ) (b : SupportedField (F := ℝ) c.chartCompact) :
    SupportedField (F := Tensor) c.chartCompact :=
  ⟨c.metricMeanInChart δ q b,
    contDiff_pi.mpr (fun k => normalizedPerturbedMean_smooth_general c.smoothMap c.realDomain
      c.chartCompact (chartSupport_subset c.e (modeSupport K) c.supportChart) c.operator δ τ q b
      (firstDirection k) (secondDirection k)),
    fun y hy => by
      ext k
      change δ⁻¹ ^ 2 * SmallModes.seedMeanError τ _ _ _ (firstDirection k) (secondDirection k) y = 0
      rw [SmallModes.seedMeanError_zero_outside τ c.chartCompact _ _ _ _ _ _ hy, mul_zero]⟩
public def metricMeanField (δ : ℝ) (q : ℕ) (b : SupportedField (F := ℝ) c.chartCompact) :
    SupportedField (F := Tensor) (modeSupport K) :=
  realTensorChartPull c.e c.smoothForward (modeSupport K) c.supportChart (c.metricMeanFieldInChart δ q b)
lemma metricMeanField_apply (δ : ℝ) (q : ℕ) (b : SupportedField (F := ℝ) c.chartCompact)
    (x : SmallModes.Base) :
    c.metricMeanField δ q b x = c.e.source.indicator
      (fun x => pullbackField c.e x (c.metricMeanInChart δ q b (c.e x))) x := rfl
theorem metricMeanField_bound {δ : ℝ} (hδ : 0 < δ)
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hsmall : τ / s + ε / τ ^ tensorLoss P ≤ 1) (q m : ℕ) {A N : ℝ}
    (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hn : WeightedBound c.e.target s (m + 1 + (q + 1) * (tensorOrder P + 1)) N (freeNormal c.realMap))
    (b : SupportedField (F := ℝ) c.chartCompact)
    (hb : supportedWeightedSeminorm c.chartCompact s (m + 1 + (q + 1) * (tensorOrder P + 1)) b ≤ A) :
    ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m
      (tensorChartBudget m (c.J m) (c.J (m + 1)) *
        ((τ / s + ε / τ ^ tensorLoss P) * (normalizedMeanBudget (tensorOrder P) c.C c.D q m N * A ^ 2)))
      (c.metricMeanField δ q b) := by
  let C := (τ / s + ε / τ ^ tensorLoss P) * (normalizedMeanBudget (tensorOrder P) c.C c.D q m N * A ^ 2)
  have hC : 0 ≤ C := mul_nonneg
    (add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _)))
    (mul_nonneg (normalizedMeanBudget_nonneg (tensorOrder P) c.C c.D c.nonnegC q m N) (sq_nonneg A))
  have hv := normalizedMeanBudget_bound δ τ c.smoothMap c.realDomain c.chartCompact
    (chartSupport_subset c.e (modeSupport K) c.supportChart) hδ hτ hs hτs hs1 hε hsmall
    c.C c.D c.nonnegC c.nonnegD c.coefficients c.operator c.polynomial q m A N hA hN hn b hb
  have hfield : ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m C (c.metricMeanFieldInChart δ q b) :=
    WeightedBound.pi isOpen_univ.uniqueDiffOn hs hC
      (contDiffOn_pi.mp (c.metricMeanFieldInChart δ q b).contDiff.contDiffOn)
      (fun k => hv (firstDirection k) (secondDirection k) (firstDirection_norm k) (secondDirection_norm k))
  have hf := supportedSeminorm_le_of_weightedBound hs hC (c.metricMeanFieldInChart δ q b) hfield
  have hD := zero_le_one.trans (c.oneLEJ (m + 1))
  have hcoords := RealModes.weighted_coordDeriv_of_jets c.e.open_source c.smoothForward s.coe_nonneg hs1
    hD (c.coordinates (m + 1))
  have ht := realTensorChartPull_bound c.e c.smoothForward (modeSupport K) c.supportChart
    hs hs1 (c.oneLEJ m) hD (c.coordinates m) hcoords (c.metricMeanFieldInChart δ q b)
  have hT := tensorChartBudget_nonneg m (zero_le_one.trans (c.oneLEJ m)) hD
  have hbound : supportedWeightedSeminorm (modeSupport K) s m (c.metricMeanField δ q b) ≤
      tensorChartBudget m (c.J m) (c.J (m + 1)) * C :=
    ht.trans (mul_le_mul_of_nonneg_left hf hT)
  exact (weightedBound_of_supportedSeminorm s m (c.metricMeanField δ q b)).mono_const hbound
end ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
open PhaseMean RealModes WeightedEstimates
variable {n : ℕ} {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {s : ℝ≥0}
    (c : PolynomialSolveData P ε G hG φ K τ s)
theorem metricMeanField_difference_bound {δ : ℝ} (hδ : 0 < δ)
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hsmall : τ / s + ε / τ ^ tensorLoss P ≤ 1) (q m : ℕ) {A N d : ℝ}
    (hA : 0 ≤ A) (hN : 0 ≤ N) (hd : 0 ≤ d)
    (hn : WeightedBound c.e.target s (m + 1 + (q + 1) * (tensorOrder P + 1)) N (freeNormal c.realMap))
    (b b' : SupportedField (F := ℝ) c.chartCompact)
    (hb : supportedWeightedSeminorm c.chartCompact s (m + 1 + (q + 1) * (tensorOrder P + 1)) b ≤ A)
    (hb' : supportedWeightedSeminorm c.chartCompact s (m + 1 + (q + 1) * (tensorOrder P + 1)) b' ≤ A)
    (hbb' : supportedWeightedSeminorm c.chartCompact s (m + 1 + (q + 1) * (tensorOrder P + 1)) (b - b') ≤ d) :
    ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m
      (tensorChartBudget m (c.J m) (c.J (m + 1)) *
        (2 * normalizedMeanBudget (tensorOrder P) c.C c.D q m N * A *
          (τ / s + ε / τ ^ tensorLoss P) * d))
      (fun x => c.metricMeanField δ q b x - c.metricMeanField δ q b' x) := by
  let C := 2 * normalizedMeanBudget (tensorOrder P) c.C c.D q m N * A *
    (τ / s + ε / τ ^ tensorLoss P) * d
  have hM := normalizedMeanBudget_nonneg (tensorOrder P) c.C c.D c.nonnegC q m N
  have hη : 0 ≤ τ / s + ε / τ ^ tensorLoss P :=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hv := normalizedMeanBudget_difference δ τ c.smoothMap c.realDomain c.chartCompact
    (chartSupport_subset c.e (modeSupport K) c.supportChart) hδ hτ hs hτs hs1 hε hsmall
    c.C c.D c.nonnegC c.nonnegD c.coefficients c.operator c.polynomial q m A N hA hN hn b b' d hd hb hb' hbb'
  let f := c.metricMeanFieldInChart δ q b - c.metricMeanFieldInChart δ q b'
  have hfield : ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m C f :=
    WeightedBound.pi isOpen_univ.uniqueDiffOn hs hC (contDiffOn_pi.mp f.contDiff.contDiffOn)
      (fun k => hv (firstDirection k) (secondDirection k) (firstDirection_norm k) (secondDirection_norm k))
  have hf := supportedSeminorm_le_of_weightedBound hs hC f hfield
  have hD := zero_le_one.trans (c.oneLEJ (m + 1))
  have hcoords := RealModes.weighted_coordDeriv_of_jets c.e.open_source c.smoothForward s.coe_nonneg hs1
    hD (c.coordinates (m + 1))
  have ht := realTensorChartPull_bound c.e c.smoothForward (modeSupport K) c.supportChart
    hs hs1 (c.oneLEJ m) hD (c.coordinates m) hcoords f
  have hT := tensorChartBudget_nonneg m (zero_le_one.trans (c.oneLEJ m)) hD
  have hbound : supportedWeightedSeminorm (modeSupport K) s m
      (realTensorChartPull c.e c.smoothForward (modeSupport K) c.supportChart f) ≤
      tensorChartBudget m (c.J m) (c.J (m + 1)) * C :=
    ht.trans (mul_le_mul_of_nonneg_left hf hT)
  have hout := (weightedBound_of_supportedSeminorm s m
    (realTensorChartPull c.e c.smoothForward (modeSupport K) c.supportChart f)).mono_const hbound
  dsimp only [f] at hout
  rw [realTensorChartPull_sub] at hout
  exact hout
end ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
open WeightedEstimates RealModes
variable {n : ℕ} {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {s : ℝ≥0}
    (c : PolynomialSolveData P ε G hG φ K τ s)
theorem polynomial_mean_bounds {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ c.O)
    (k : Fin 3) (q m : ℕ) (B F A N : ℝ) (hB : 1 ≤ B) (hF : 0 ≤ F)
    (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hsmall : τ / s + ε / τ ^ tensorLoss P ≤ 1)
    (hGQ : Set.MapsTo (lowJet G) c.U Q)
    (hGb : WeightedBound c.U s (m + order (P k)) B (lowJet G))
    (hφb : ∀ v, WeightedBound c.U s (m + order (P k)) F
      (fun x => fderiv ℝ φ x (coordinateVector v)))
    (hn : WeightedBound c.e.target s
      (m + order (P k) + (q + 1) * (tensorOrder P + 1)) N (freeNormal c.realMap)) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ δ : ℝ, 0 < δ →
      ∀ (b d : SupportedField (F := ℝ) c.chartCompact) (z : ℝ), 0 ≤ z →
      supportedWeightedSeminorm c.chartCompact s
        (m + order (P k) + (q + 1) * (tensorOrder P + 1)) b ≤ A →
      supportedWeightedSeminorm c.chartCompact s
        (m + order (P k) + (q + 1) * (tensorOrder P + 1)) d ≤ A →
      supportedWeightedSeminorm c.chartCompact s
        (m + order (P k) + (q + 1) * (tensorOrder P + 1)) (b - d) ≤ A * z →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m ((τ / s + ε / τ ^ tensorLoss P) * E)
        (normalizedPolynomialMean (P k) δ ε G φ (c.originalFreeSeed δ q b) τ 0) ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m ((τ / s + ε / τ ^ tensorLoss P) * (2 * E) * z)
        (fun x => normalizedPolynomialMean (P k) δ ε G φ (c.originalFreeSeed δ q b) τ 0 x -
          normalizedPolynomialMean (P k) δ ε G φ (c.originalFreeSeed δ q d) τ 0 x) := by
  obtain ⟨E₀,hE₀,he⟩ := normalizedPolynomialMean_bounds c.openU c.openO hQ hQO
    (P k) (c.smoothP k) m B F hB hF
  let r := m + order (P k)
  let S := (r.factorial : ℝ) * c.J r ^ r * correctedSeedBudget (tensorOrder P) c.C c.D q r N
  have hS : 0 ≤ S := mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (zero_le_one.trans (c.oneLEJ r)) _))
    (correctedSeedBudget_nonneg (tensorOrder P) c.C c.D c.nonnegC q r hN)
  refine ⟨E₀ * (S * A) ^ 2, mul_nonneg hE₀ (sq_nonneg _), ?_⟩
  intro δ hδ b d z hz hb hd hbd
  have hzb := c.originalFreeSeed_bound hδ.le hτ hs hτs hs1 hε hsmall q r hA hN hn b hb
  have hzd := c.originalFreeSeed_bound hδ.le hτ hs hτs hs1 hε hsmall q r hA hN hn d hd
  have hdiff := c.originalFreeSeed_bound hδ.le hτ hs hτs hs1 hε hsmall q r
    (mul_nonneg hA hz) hN hn (b - d) hbd
  rw [c.originalFreeSeed_sub] at hdiff
  have hp : loss (P k) ≤ tensorLoss P :=
    Finset.le_sup (f := fun i => loss (P i)) (Finset.mem_univ k)
  have hh := he G φ hG c.smoothPhase K (c.originalFreeSeed δ q b) (c.originalFreeSeed δ q d)
    s δ τ ε (S * A) (S * (A * z)) (tensorLoss P) hδ hτ hs hτs hs1 hε hε1
    (mul_nonneg hS hA) (mul_nonneg hS (mul_nonneg hA hz)) hp hGQ hGb hφb hzb hzd hdiff 0 (by simp)
  have hη : 0 ≤ τ / s + ε / τ ^ tensorLoss P :=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  constructor
  · convert normalizedPolynomialMean_extend c.openU c.smoothPhase K c.supportU
      (c.originalFreeSeed δ q b) δ ε τ 0 (by positivity) hh.1 using 1
    ring
  · have hdif := normalizedPolynomialMean_difference_extend c.openU c.smoothPhase K c.supportU
      (c.originalFreeSeed δ q b) (c.originalFreeSeed δ q d) δ ε τ 0 (by positivity) hh.2
    convert hdif using 1
    ring
end ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates
lemma quadraticFamilyPhase_smooth {ι : Type*} {φ : ι → Base → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (l : RealModes.QuadraticLabel ι) :
    ContDiff ℝ ∞ (quadraticFamilyPhase φ l) := by
  rcases l with i | ⟨i,j,b⟩
  · exact (contDiff_const (c := (2 : ℝ))).mul (hφ i)
  · cases b
    · exact (hφ i).add (hφ j)
    · exact (hφ i).sub (hφ j)
lemma quadraticFamilyCoefficient_smooth {n : ℕ} {ι : Type*}
    {P : Fin n → Expression} {U : Set Base} {O : Set LowJet}
    (hO : IsOpen O) (hP : ∀ j, (P j).SmoothCoeffs O) {G : Base → Space}
    {φ : ι → Base → ℝ} {H : ι → Base → Fin 4 → ℂ}
    (hG : ContDiff ℝ ∞ G) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hH : ∀ i, ContDiff ℝ ∞ (H i)) (hQ : Set.MapsTo (lowJet G) U O)
    (ε τ t : ℝ) (l : RealModes.QuadraticLabel ι) :
    ContDiffOn ℝ ∞ (quadraticFamilyCoefficient P ε G φ H τ t l) U := by
  rcases l with i | ⟨i,j,b⟩
  · exact quadraticPhaseCoefficient_smooth hO hP hG (hφ i) (hφ i) (hH i) (hH i) hQ ε τ t
  · cases b
    · exact quadraticPhaseCoefficient_smooth hO hP hG (hφ i) (hφ j) (hH i) (hH j) hQ ε τ t
    · exact quadraticPhaseCoefficient_smooth hO hP hG (hφ i) (hφ j).neg
        (hH i) (starField_smooth (hH j)) hQ ε τ t
public def quadraticFamilyTensor {n : ℕ} {ι : Type*}
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) (G : Base → Space)
    (φ : ι → Base → ℝ) (H : ι → Base → Fin 4 → ℂ) (τ t : ℝ)
    (l : RealModes.QuadraticLabel ι) : Base → Fin 3 → ℂ :=
  fun x k => quadraticFamilyCoefficient (P k) ε G φ H τ t l x
lemma quadraticFamilyTensor_tsupport {n : ℕ} {ι : Type*}
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) (G : Base → Space)
    (φ : ι → Base → ℝ) (H : ι → Base → Fin 4 → ℂ) (τ t : ℝ)
    {S : ι → Set Base} (hS : ∀ i, IsClosed (S i)) (hH : ∀ i, tsupport (H i) ⊆ S i)
    (l : RealModes.QuadraticLabel ι) :
    tsupport (quadraticFamilyTensor P ε G φ H τ t l) ⊆ quadraticFamilySupport S l := by
  have hclosed : IsClosed (quadraticFamilySupport S l) := by
    rcases l with i | ⟨i,j,b⟩
    · exact hS i
    · exact (hS i).inter (hS j)
  apply closure_minimal _ hclosed
  intro x hx
  by_contra hn
  apply hx
  funext k
  change quadraticFamilyCoefficient (P k) ε G φ H τ t l x = 0
  exact image_eq_zero_of_notMem_tsupport (fun hp => hn
    (quadraticFamilyCoefficient_tsupport (P k) ε G φ H τ t hH l hp))
public def polynomialQuadraticTarget {n : ℕ} {ι : Type*}
    {P : Fin 3 → Fin n → Expression} {U : Set Base} {O : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hP : ∀ k j, (P k j).SmoothCoeffs O)
    {G : Base → Space} {φ : ι → Base → ℝ} {H : ι → Base → Fin 4 → ℂ}
    (hG : ContDiff ℝ ∞ G) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hH : ∀ i, ContDiff ℝ ∞ (H i)) (hQ : Set.MapsTo (lowJet G) U O)
    {S : ι → Set Base} (hS : ∀ i, IsClosed (S i)) (hHS : ∀ i, tsupport (H i) ⊆ S i)
    (l : RealModes.QuadraticLabel ι) (C : Compacts Base) (hCU : (C : Set Base) ⊆ U)
    (hSC : quadraticFamilySupport S l ⊆ C) (ε τ t : ℝ) :
    SupportedField (F := Fin 3 → ℂ) C :=
  let ht := (quadraticFamilyTensor_tsupport P ε G φ H τ t hS hHS l).trans hSC
  ContDiffMapSupportedIn.of_support_subset
    (contDiff_of_tsupport_subset hU (ht.trans hCU)
      (contDiffOn_pi.mpr fun k => quadraticFamilyCoefficient_smooth hO (hP k) hG hφ hH hQ ε τ t l))
    (subset_closure.trans ht)
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
public def combinedQuadraticMean {n : ℕ} {ι : Type*} [Fintype ι]
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) (G : Base → Space)
    (φ : ι → Base → ℝ) (H : ι → Base → Fin 4 → ℂ) (τ t : ℝ) :
    SmallModes.Base → PhaseMean.Tensor :=
  RealModes.zeroPhaseSum τ (fun i => coordinatePhase (φ i))
    (fun i => coordinateAmplitude (H i)) + coordinateQuadraticMean P ε G φ H τ t
public def combinedQuadraticCoefficient {n : ℕ} {ι : Type*}
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) (G : Base → Space)
    (φ : ι → Base → ℝ) (H : ι → Base → Fin 4 → ℂ) (τ t : ℝ)
    (l : RealModes.QuadraticLabel ι) : SmallModes.Tensor :=
  RealModes.quadraticAmplitude τ (fun i => coordinatePhase (φ i))
    (fun i => coordinateAmplitude (H i)) l + coordinateQuadraticCoefficient P ε G φ H τ t l
lemma displacement_add (τ : ℝ) (φ : SmallModes.Base → ℝ) (A B : SmallModes.Tensor) :
    QuadraticMean.displacement τ φ (A + B) =
      QuadraticMean.displacement τ φ A + QuadraticMean.displacement τ φ B := by
  funext p i
  simp only [QuadraticMean.displacement, QuadraticMean.realMode, QuadraticMean.realPart,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Complex.add_re]
theorem combined_quadratic_expansion {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) (G : Base → Space)
    (φ : ι → Base → ℝ) (H : ι → Base → Fin 4 → ℂ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hH : ∀ i, ContDiff ℝ ∞ (H i)) (τ t : ℝ) :
    let X := QuadraticMean.sumDisplacement τ (fun i => coordinatePhase (φ i))
      (fun i => coordinateAmplitude (H i))
    RealModes.realMetricTensor X + coordinateQuadraticPolynomial P ε G X t =
      combinedQuadraticMean P ε G φ H τ t +
        fun p => ∑ l : RealModes.QuadraticLabel ι,
          QuadraticMean.displacement τ
            (RealModes.quadraticPhase (fun i => coordinatePhase (φ i)) l)
            (combinedQuadraticCoefficient P ε G φ H τ t l) p := by
  dsimp only
  have hp := coordinate_quadratic_polynomial_expansion P ε G φ H hφ hH τ t
  dsimp only at hp
  rw [hp]
  funext p
  have hm := RealModes.realMetric_sumDisplacement
    (fun i => ((hφ i).comp planeCoordinateIsometry.symm.contDiff).differentiable (by simp) p)
    (fun i => ((hH i).comp planeCoordinateIsometry.symm.contDiff).differentiable (by simp) p) τ
  change RealModes.realMetricTensor _ p + _ = _
  rw [hm, RealModes.nonzeroPhaseSum_eq_quadraticFamily]
  simp only [combinedQuadraticMean, combinedQuadraticCoefficient, displacement_add,
    Pi.add_apply, Finset.sum_add_distrib]
  abel
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean
public def quadraticCompacts {ι : Type*} (K : ι → Compacts Base) :
    RealModes.QuadraticLabel ι → Compacts Base
  | .inl i => K i
  | .inr ⟨i,j,_⟩ => K i ⊓ K j
lemma quadraticCompacts_coe {ι : Type*} (K : ι → Compacts Base)
    (l : RealModes.QuadraticLabel ι) :
    (quadraticCompacts K l : Set Base) = quadraticFamilySupport (fun i => (K i : Set Base)) l := by
  rcases l with i | ⟨i,j,b⟩ <;> rfl
lemma modeSupport_quadraticCompacts {ι : Type*} (K : ι → Compacts Base)
    (l : RealModes.QuadraticLabel ι) :
    (modeSupport (quadraticCompacts K l) : Set SmallModes.Base) =
      RealModes.quadraticSupport (fun i => (modeSupport (K i) : Set SmallModes.Base)) l := by
  rcases l with i | ⟨i,j,b⟩
  · rfl
  · exact Set.image_inter planeCoordinateIsometry.injective
lemma coordinateAmplitude_tsupport {K : Compacts Base}
    (H : SupportedField (F := Fin 4 → ℂ) K) :
    tsupport (coordinateAmplitude H) ⊆ (modeSupport K : Set SmallModes.Base) :=
  (pushSupported planeCoordinateIsometry K H).tsupport_subset
public def metricQuadraticTarget {ι : Type*} {K : ι → Compacts Base}
    (φ : ι → Base → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (H : ∀ i, SupportedField (F := Fin 4 → ℂ) (K i)) (τ : ℝ)
    (l : RealModes.QuadraticLabel ι) :
    SupportedField (F := ComplexTensor) (modeSupport (quadraticCompacts K l)) := by
  have ht := RealModes.quadraticAmplitude_tsupport τ (fun i => coordinatePhase (φ i))
    (fun i => coordinateAmplitude (H i)) (fun i => coordinateAmplitude_tsupport (H i)) l
  rw [← modeSupport_quadraticCompacts] at ht
  exact ContDiffMapSupportedIn.of_support_subset
    (RealModes.quadraticAmplitude_smooth
      (fun i => (hφ i).comp planeCoordinateIsometry.symm.contDiff)
      (fun i => (H i).contDiff.comp planeCoordinateIsometry.symm.contDiff) τ l)
    (subset_closure.trans ht)
lemma metricQuadraticTarget_apply {ι : Type*} {K : ι → Compacts Base}
    (φ : ι → Base → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (H : ∀ i, SupportedField (F := Fin 4 → ℂ) (K i)) (τ : ℝ)
    (l : RealModes.QuadraticLabel ι) (x : SmallModes.Base) :
    metricQuadraticTarget φ hφ H τ l x =
      RealModes.quadraticAmplitude τ (fun i => coordinatePhase (φ i))
        (fun i => coordinateAmplitude (H i)) l x := rfl
public def combinedQuadraticTarget {n : ℕ} {ι : Type*} {K : ι → Compacts Base}
    {U : Set Base} {O : Set LowJet} (hU : IsOpen U) (hO : IsOpen O)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k j, (P k j).SmoothCoeffs O)
    {G : Base → Space} (hG : ContDiff ℝ ∞ G) (φ : ι → Base → ℝ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (H : ∀ i, SupportedField (F := Fin 4 → ℂ) (K i))
    (hQ : Set.MapsTo (lowJet G) U O) (l : RealModes.QuadraticLabel ι)
    (hKU : (quadraticCompacts K l : Set Base) ⊆ U) (ε τ t : ℝ) :
    SupportedField (F := ComplexTensor) (modeSupport (quadraticCompacts K l)) :=
  metricQuadraticTarget φ hφ H τ l + pushSupported planeCoordinateIsometry (quadraticCompacts K l)
    (polynomialQuadraticTarget hU hO hP hG hφ (fun i => (H i).contDiff) hQ
      (fun i => (K i).isCompact.isClosed) (fun i => (H i).tsupport_subset)
      l (quadraticCompacts K l) hKU (quadraticCompacts_coe K l).symm.subset ε τ t)
lemma combinedQuadraticTarget_apply {n : ℕ} {ι : Type*} {K : ι → Compacts Base}
    {U : Set Base} {O : Set LowJet} (hU : IsOpen U) (hO : IsOpen O)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k j, (P k j).SmoothCoeffs O)
    {G : Base → Space} (hG : ContDiff ℝ ∞ G) (φ : ι → Base → ℝ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (H : ∀ i, SupportedField (F := Fin 4 → ℂ) (K i))
    (hQ : Set.MapsTo (lowJet G) U O) (l : RealModes.QuadraticLabel ι)
    (hKU : (quadraticCompacts K l : Set Base) ⊆ U) (ε τ t : ℝ) (x : SmallModes.Base) :
    combinedQuadraticTarget hU hO P hP hG φ hφ H hQ l hKU ε τ t x =
      combinedQuadraticCoefficient P ε G φ (fun i => H i) τ t l x := rfl
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
open PhaseMean RealModes WeightedEstimates
variable {n : ℕ} {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {s : ℝ≥0}
    (c : PolynomialSolveData P ε G hG φ K τ s)
public def polynomialMeanField (δ : ℝ) (q : ℕ) (b : SupportedField (F := ℝ) c.chartCompact) :
    SupportedField (F := Tensor) K :=
  ⟨(fun x k => normalizedPolynomialMean (P k) δ ε G φ (c.originalFreeSeed δ q b) τ 0 x),
    contDiff_pi.mpr (fun k => normalizedPolynomialMean_smooth c.openU c.openO (c.smoothP k)
      hG c.smoothPhase c.mapsG K c.supportU (c.originalFreeSeed δ q b) δ ε τ 0),
    fun x hx => by
      ext k
      exact image_eq_zero_of_notMem_tsupport (fun hz => hx
        ((c.originalFreeSeed δ q b).tsupport_subset
          (normalizedPolynomialMean_tsupport (P k) δ ε G c.smoothPhase
            (c.originalFreeSeed δ q b).contDiff τ 0 hz)))⟩
public def combinedMeanField (δ : ℝ) (q : ℕ) (b : SupportedField (F := ℝ) c.chartCompact) :
    SupportedField (F := Tensor) (modeSupport K) :=
  c.metricMeanField δ q b + pushSupported planeCoordinateIsometry K (c.polynomialMeanField δ q b)
public def leadingFieldInChart (b : SupportedField (F := ℝ) c.chartCompact) :
    SupportedField (F := Tensor) c.chartCompact :=
  ⟨c.leadingInChart b,
    contDiff_pi.mpr (fun k => ((b.contDiff.pow 2).mul contDiff_const).mul contDiff_const),
    fun x hx => by
      ext k
      change b x ^ 2 * _ * _ = 0
      have hb : b x = (0 : ℝ) := b.zero_on_compl hx
      simp only [hb, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]⟩
public def leadingField (b : SupportedField (F := ℝ) c.chartCompact) :
    SupportedField (F := Tensor) (modeSupport K) :=
  realTensorChartPull c.e c.smoothForward (modeSupport K) c.supportChart (c.leadingFieldInChart b)
lemma metric_zero_phase_identity {δ : ℝ} (hδ : δ ≠ 0) (hτ : τ ≠ 0) (q : ℕ)
    (b : SupportedField (F := ℝ) c.chartCompact) (x : SmallModes.Base) :
    phaseZeroTensor τ (coordinatePhase φ) (coordinateAmplitude (c.originalFreeSeed δ q b)) x =
      δ ^ 2 • (c.leadingField b x + c.metricMeanField δ q b x) := by
  by_cases hx : x ∈ c.e.source
  · rw [c.originalFreeSeed_zeroPhase hδ hτ q b hx]
    simp only [leadingField, realTensorChartPull_apply, metricMeanField_apply, Set.indicator_of_mem hx]
    rfl
  · have hn : x ∉ tsupport (coordinateAmplitude (c.originalFreeSeed δ q b)) :=
      fun hs => hx (c.supportChart (coordinateAmplitude_tsupport (c.originalFreeSeed δ q b) hs))
    have hz := RealModes.phaseZeroTensor_congr (φ := coordinatePhase φ) (ψ := coordinatePhase φ)
      Filter.EventuallyEq.rfl (notMem_tsupport_iff_eventuallyEq.mp hn) τ
    rw [hz]
    change phaseZeroTensor τ (coordinatePhase φ) (fun _ => (0 : SmallModes.Ambient 4)) x = _
    rw [RealModes.phaseZeroTensor_zero]
    simp only [leadingField, realTensorChartPull_apply, metricMeanField_apply,
      Set.indicator_of_notMem hx, zero_add, smul_zero]
theorem combined_zero_phase_identity {δ : ℝ} (hδ : δ ≠ 0) (hτ : τ ≠ 0) (q : ℕ)
    (b : SupportedField (F := ℝ) c.chartCompact) (x : SmallModes.Base) :
    phaseZeroTensor τ (coordinatePhase φ) (coordinateAmplitude (c.originalFreeSeed δ q b)) x +
      (fun k => quadraticMeanCoefficient (P k) ε G φ (c.originalFreeSeed δ q b) τ 0
        (planeCoordinateIsometry.symm x)) =
      δ ^ 2 • (c.leadingField b x + c.combinedMeanField δ q b x) := by
  rw [c.metric_zero_phase_identity hδ hτ q b x]
  funext k
  change δ ^ 2 * (_ + _) + _ = δ ^ 2 * (_ + (_ +
    normalizedPolynomialMean (P k) δ ε G φ (c.originalFreeSeed δ q b) τ 0 (planeCoordinateIsometry.symm x)))
  unfold normalizedPolynomialMean
  field_simp [hδ]
  ring
end ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
open PhaseMean RealModes WeightedEstimates
variable {n : ℕ} {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {s : ℝ≥0}
    (c : PolynomialSolveData P ε G hG φ K τ s)
theorem combined_mean_bounds {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ c.O)
    (q m : ℕ) (B F A N : ℝ) (hB : 1 ≤ B) (hF : 0 ≤ F) (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hsmall : τ / s + ε / τ ^ tensorLoss P ≤ 1)
    (hGQ : Set.MapsTo (lowJet G) c.U Q)
    (hGb : WeightedBound c.U s (m + tensorOrder P) B (lowJet G))
    (hφb : ∀ v, WeightedBound c.U s (m + tensorOrder P) F
      (fun x => fderiv ℝ φ x (coordinateVector v)))
    (hn : WeightedBound c.e.target s
      (m + tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1)) N (freeNormal c.realMap)) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ δ : ℝ, 0 < δ →
      ∀ (b d : SupportedField (F := ℝ) c.chartCompact) (z : ℝ), 0 ≤ z →
      supportedWeightedSeminorm c.chartCompact s
        (m + tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1)) b ≤ A →
      supportedWeightedSeminorm c.chartCompact s
        (m + tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1)) d ≤ A →
      supportedWeightedSeminorm c.chartCompact s
        (m + tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1)) (b - d) ≤ A * z →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m ((τ / s + ε / τ ^ tensorLoss P) * E) (c.combinedMeanField δ q b) ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m ((τ / s + ε / τ ^ tensorLoss P) * (2 * E) * z)
        (fun x => c.combinedMeanField δ q b x - c.combinedMeanField δ q d x) := by
  have ho (k : Fin 3) : order (P k) ≤ tensorOrder P :=
    Finset.le_sup (f := fun i => order (P i)) (Finset.mem_univ k)
  have hi (k : Fin 3) : m + order (P k) + (q + 1) * (tensorOrder P + 1) ≤
      m + tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1) := by have := ho k; omega
  have hm : m + 1 + (q + 1) * (tensorOrder P + 1) ≤
      m + tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1) := by omega
  have hex (k : Fin 3) := c.polynomial_mean_bounds hQ hQO k q m B F A N hB hF hA hN
    hτ hs hτs hs1 hε hε1 hsmall hGQ (hGb.mono_order (Nat.add_le_add_left (ho k) m))
    (fun v => (hφb v).mono_order (Nat.add_le_add_left (ho k) m)) (hn.mono_order (hi k))
  choose E hE he using hex
  let T := tensorChartBudget m (c.J m) (c.J (m + 1))
  let M := normalizedMeanBudget (tensorOrder P) c.C c.D q m N
  have hT : 0 ≤ T := tensorChartBudget_nonneg m (zero_le_one.trans (c.oneLEJ m))
    (zero_le_one.trans (c.oneLEJ (m + 1)))
  have hM : 0 ≤ M := normalizedMeanBudget_nonneg (tensorOrder P) c.C c.D c.nonnegC q m N
  have hsum : 0 ≤ ∑ k, E k := Finset.sum_nonneg (fun k _ => hE k)
  refine ⟨T * M * A ^ 2 + ∑ k, E k, by positivity, ?_⟩
  intro δ hδ b d z hz hb hd hbd
  let η := τ / s + ε / τ ^ tensorLoss P
  have hη : 0 ≤ η := add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hp (k : Fin 3) := he k δ hδ b d z hz
    ((supportedWeightedSeminorm_mono s (hi k) b).trans hb)
    ((supportedWeightedSeminorm_mono s (hi k) d).trans hd)
    ((supportedWeightedSeminorm_mono s (hi k) (b - d)).trans hbd)
  have hle (k : Fin 3) : E k ≤ ∑ j, E j :=
    Finset.single_le_sum (fun j _ => hE j) (Finset.mem_univ k)
  have hpv : ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m (η * ∑ k, E k) (c.polynomialMeanField δ q b) :=
    WeightedBound.pi isOpen_univ.uniqueDiffOn hs (mul_nonneg hη hsum)
      (contDiffOn_pi.mp (c.polynomialMeanField δ q b).contDiff.contDiffOn)
      (fun k => (hp k).1.mono_const (mul_le_mul_of_nonneg_left (hle k) hη))
  have hpd : ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m (η * (2 * ∑ k, E k) * z)
      ((c.polynomialMeanField δ q b) - (c.polynomialMeanField δ q d)) := by
    apply WeightedBound.pi isOpen_univ.uniqueDiffOn hs (by positivity)
      (contDiffOn_pi.mp ((c.polynomialMeanField δ q b).contDiff.sub
        (c.polynomialMeanField δ q d).contDiff).contDiffOn)
    intro k
    exact (hp k).2.mono_const (by gcongr; exact hle k)
  have hpvc := weightedBound_comp_isometry planeCoordinateIsometry.symm
    (c.polynomialMeanField δ q b).contDiff hpv
  have hpdc := weightedBound_comp_isometry planeCoordinateIsometry.symm
    ((c.polynomialMeanField δ q b).contDiff.sub (c.polynomialMeanField δ q d).contDiff) hpd
  have hmv := c.metricMeanField_bound hδ hτ hs hτs hs1 hε hsmall q m hA hN (hn.mono_order hm)
    b ((supportedWeightedSeminorm_mono s hm b).trans hb)
  have hmd := c.metricMeanField_difference_bound hδ hτ hs hτs hs1 hε hsmall q m hA hN
    (mul_nonneg hA hz) (hn.mono_order hm) b d
    ((supportedWeightedSeminorm_mono s hm b).trans hb)
    ((supportedWeightedSeminorm_mono s hm d).trans hd)
    ((supportedWeightedSeminorm_mono s hm (b - d)).trans hbd)
  constructor
  · have hh := hmv.add isOpen_univ.uniqueDiffOn s.coe_nonneg
      (c.metricMeanField δ q b).contDiff.contDiffOn
      ((c.polynomialMeanField δ q b).contDiff.comp planeCoordinateIsometry.symm.contDiff).contDiffOn hpvc
    convert hh using 1 <;> first | rfl | (dsimp only [T, M, η]; ring)
  · have hh := hmd.add isOpen_univ.uniqueDiffOn s.coe_nonneg
      ((c.metricMeanField δ q b).contDiff.sub (c.metricMeanField δ q d).contDiff).contDiffOn
      (((c.polynomialMeanField δ q b).contDiff.sub (c.polynomialMeanField δ q d).contDiff).comp
        planeCoordinateIsometry.symm.contDiff).contDiffOn hpdc
    apply (hh.congr (fun x _ => show
      c.combinedMeanField δ q b x - c.combinedMeanField δ q d x = _ by
        change (c.metricMeanField δ q b x + c.polynomialMeanField δ q b (planeCoordinateIsometry.symm x)) -
          (c.metricMeanField δ q d x + c.polynomialMeanField δ q d (planeCoordinateIsometry.symm x)) =
          (c.metricMeanField δ q b x - c.metricMeanField δ q d x) +
          (c.polynomialMeanField δ q b (planeCoordinateIsometry.symm x) -
            c.polynomialMeanField δ q d (planeCoordinateIsometry.symm x))
        abel)).mono_const
    apply le_of_eq
    dsimp only [T, M, η]
    ring
end ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.RealModes
open SmallModes WeightedEstimates RootMean
open JetPolynomial (SupportedField supportedWeightedSeminorm weightedBound_of_supportedSeminorm
  supportedSeminorm_le_of_weightedBound)
lemma phaseAmplitude_tsupport (ψ u : Base → ℝ) :
    tsupport (phaseAmplitude ψ u) ⊆ tsupport ψ := by
  apply closure_mono
  intro p hp
  by_contra hn
  have hψ : ψ p = 0 := by simpa only [Function.mem_support, not_not] using hn
  exact hp (by simp only [phaseAmplitude, hψ, zero_mul])
public def supportedRootAmplitude {U : Set Base} (hU : IsOpen U) (K : Compacts Base)
    (hKU : (K : Set Base) ⊆ U) (ψ : SupportedField (F := ℝ) K)
    (u : Base → ℝ) (hu : ContDiffOn ℝ ∞ u U) (hpos : ∀ p ∈ U, 0 < u p) :
    SupportedField (F := ℝ) K :=
  let hs := (phaseAmplitude_tsupport ψ u).trans ψ.tsupport_subset
  ContDiffMapSupportedIn.of_support_subset
    (contDiff_of_tsupport_subset hU (hs.trans hKU)
      (contDiffOn_phaseAmplitude ψ.contDiff.contDiffOn hu hpos))
    (subset_closure.trans hs)
theorem supportedRootAmplitude_bounds {U : Set Base} (hU : IsOpen U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {r R C P : ℝ}
    (hr : 0 < r) (hC : 1 ≤ C) (hP : 0 ≤ P) (m : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (s : ℝ≥0) (ψ : SupportedField (F := ℝ) K)
      (u v : Base → ℝ) (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U)
      (hru : Set.MapsTo u U (Set.Icc r R)) (hrv : Set.MapsTo v U (Set.Icc r R)) (D : ℝ),
      0 < (s : ℝ) → 0 ≤ D → supportedWeightedSeminorm K s m ψ ≤ P →
      WeightedBound U s m C u → WeightedBound U s m C v →
      WeightedBound U s m D (fun p => u p - v p) →
      let bu := supportedRootAmplitude hU K hKU ψ u hu (fun _ hp => hr.trans_le (hru hp).1)
      let bv := supportedRootAmplitude hU K hKU ψ v hv (fun _ hp => hr.trans_le (hrv hp).1)
      supportedWeightedSeminorm K s m bu ≤ A ∧ supportedWeightedSeminorm K s m bv ≤ A ∧
        supportedWeightedSeminorm K s m (bu - bv) ≤ A * D := by
  obtain ⟨A, hA, ha⟩ := compact_amplitude_bounds (R := R) hU.uniqueDiffOn hr hC hP m
  refine ⟨A, hA, ?_⟩
  intro s ψ u v hu hv hru hrv D hs hD hψ hbu hbv hd
  have hψ' := ((weightedBound_of_supportedSeminorm s m ψ).mono_const hψ).restrict_open hU
  obtain ⟨haU, haV, haD⟩ := ha s D ψ u v hs hD ψ.contDiff.contDiffOn hu hv hru hrv hψ' hbu hbv hd
  let bu := supportedRootAmplitude hU K hKU ψ u hu (fun _ hp => hr.trans_le (hru hp).1)
  let bv := supportedRootAmplitude hU K hKU ψ v hv (fun _ hp => hr.trans_le (hrv hp).1)
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  refine ⟨?_, ?_, ?_⟩
  · exact supportedSeminorm_le_of_weightedBound hs hA0 bu
      (haU.extend_support hU (bu.tsupport_subset.trans hKU) hA0)
  · exact supportedSeminorm_le_of_weightedBound hs hA0 bv
      (haV.extend_support hU (bv.tsupport_subset.trans hKU) hA0)
  · have hd' : WeightedBound U s m (A * D) (bu - bv) := haD
    exact supportedSeminorm_le_of_weightedBound hs (mul_nonneg hA0 hD) (bu - bv)
      (hd'.extend_support hU ((bu - bv).tsupport_subset.trans hKU) (mul_nonneg hA0 hD))
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates RealModes
variable {n : ℕ} {U : Set Base} {O Q : Set LowJet}
variable {F : RField 4} {V : Set SmallModes.Base}
theorem combinedRootMean_bounds
    (hU : IsOpen U) (hO : IsOpen O) (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (P : Fin n → Expression) (hP : ∀ l, (P l).SmoothCoeffs O)
    (m : ℕ) (B₀ : ℝ) (hB₀ : 1 ≤ B₀)
    (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F V)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) (hKV : (modeSupport K : Set SmallModes.Base) ⊆ V) {L : ℕ}
    (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hD : ∀ m, 0 ≤ D m)
    (q : ℕ) {r R₀ C P₀ N : ℝ} (hr : 0 < r) (hC : 1 ≤ C) (hP₀ : 0 ≤ P₀) (hN : 0 ≤ N) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (G : Base → Space) (_hG : ContDiff ℝ ∞ G)
      (s : ℝ≥0) (δ τ ε : ℝ) (p : ℕ),
      0 < δ → 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 →
      loss P ≤ p → τ / s + ε / τ ^ p ≤ 1 →
      Set.MapsTo (lowJet G) U Q → WeightedBound U s (m + order P) B₀ (lowJet G) →
      (∀ m, SmallModes.ReconstructionCoefficientBound (fun x => complexify (F x)) V s (m + 1) (B m)) →
      ∀ (R : SupportedField (F := SmallModes.Ambient 4) (modeSupport K) →ₗ[ℝ]
        SupportedField (F := Fin 3 → ℂ) (modeSupport K)),
      (∀ m Z, supportedWeightedSeminorm (modeSupport K) s m (R Z) ≤
        ε / τ ^ p * D m * supportedWeightedSeminorm (modeSupport K) s (m + L) Z) →
      WeightedBound V s (m + order P + 1 + (q + 1) * (L + 1)) N (freeNormal F) →
      ∀ (ψ : SupportedField (F := ℝ) (modeSupport K))
        (u v : SmallModes.Base → ℝ) (hu : ContDiffOn ℝ ∞ u V) (hv : ContDiffOn ℝ ∞ v V)
        (hru : Set.MapsTo u V (Set.Icc r R₀)) (hrv : Set.MapsTo v V (Set.Icc r R₀))
        (d : ℝ), 0 ≤ d →
      supportedWeightedSeminorm (modeSupport K) s (m + order P + 1 + (q + 1) * (L + 1)) ψ ≤ P₀ →
      WeightedBound V s (m + order P + 1 + (q + 1) * (L + 1)) C u →
      WeightedBound V s (m + order P + 1 + (q + 1) * (L + 1)) C v →
      WeightedBound V s (m + order P + 1 + (q + 1) * (L + 1)) d (fun x => u x - v x) →
      let b := supportedRootAmplitude h.isOpen (modeSupport K) hKV ψ u hu (fun _ hx => hr.trans_le (hru hx).1)
      let c := supportedRootAmplitude h.isOpen (modeSupport K) hKV ψ v hv (fun _ hx => hr.trans_le (hrv hx).1)
      ∀ v w : SmallModes.Base, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m ((τ / s + ε / τ ^ p) * E)
        (combinedSeedMean P δ τ ε G hF h K hKV R q b v w) ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m ((τ / s + ε / τ ^ p) * (2 * E) * d)
        (fun x => combinedSeedMean P δ τ ε G hF h K hKV R q b v w x -
          combinedSeedMean P δ τ ε G hF h K hKV R q c v w x) := by
  obtain ⟨A, hA, ha⟩ := supportedRootAmplitude_bounds h.isOpen (modeSupport K) hKV
    (R := R₀) hr hC hP₀ (m + order P + 1 + (q + 1) * (L + 1))
  obtain ⟨E, hE, he⟩ := combinedSeedMean_bounds hU hO hQ hQO P hP m B₀ hB₀
    hF h K hKU hKV B D hB hD q A N (zero_le_one.trans hA) hN
  refine ⟨E, hE, ?_⟩
  intro G hG s δ τ ε p hδ hτ hs hτs hs1 hε hε1 hp hsmall hGQ hGb hc R hR hbN
    ψ u v hu hv hru hrv d hd hψ hbu hbv hdu
  obtain ⟨hbu', hbv', hdu'⟩ := ha s ψ u v hu hv hru hrv d hs hd hψ hbu hbv hdu
  dsimp only
  exact he G hG s δ τ ε p hδ hτ hs hτs hs1 hε hε1 hp hsmall hGQ hGb hc R hR hbN
    _ _ d hd hbu' hbv' hdu'
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates RealModes
open PhaseMean (firstDirection secondDirection firstDirection_norm secondDirection_norm)
variable {n : ℕ} {U : Set Base} {O Q : Set LowJet}
variable {F : RField 4} {V : Set SmallModes.Base}
public def combinedMeanTensor (P : Fin 3 → Fin n → Expression) (δ τ ε : ℝ) (G : Base → Space)
    (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F V)
    (K : Compacts Base) (hKV : (modeSupport K : Set SmallModes.Base) ⊆ V)
    (R : SupportedField (F := SmallModes.Ambient 4) (modeSupport K) →ₗ[ℝ]
      SupportedField (F := Fin 3 → ℂ) (modeSupport K))
    (q : ℕ) (b : SupportedField (F := ℝ) (modeSupport K)) (x : Base) : Fin 3 → ℝ :=
  fun i => combinedSeedMean (P i) δ τ ε G hF h K hKV R q b (firstDirection i) (secondDirection i) x
theorem combinedRootTensor_bounds
    (hU : IsOpen U) (hO : IsOpen O) (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ i l, (P i l).SmoothCoeffs O)
    (m : ℕ) (B₀ : ℝ) (hB₀ : 1 ≤ B₀)
    (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F V)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) (hKV : (modeSupport K : Set SmallModes.Base) ⊆ V) {L : ℕ}
    (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hD : ∀ m, 0 ≤ D m)
    (q : ℕ) {r R₀ C P₀ N : ℝ} (hr : 0 < r) (hC : 1 ≤ C) (hP₀ : 0 ≤ P₀) (hN : 0 ≤ N) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (G : Base → Space) (_hG : ContDiff ℝ ∞ G)
      (s : ℝ≥0) (δ τ ε : ℝ) (p : ℕ),
      0 < δ → 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 →
      tensorLoss P ≤ p → τ / s + ε / τ ^ p ≤ 1 →
      Set.MapsTo (lowJet G) U Q → WeightedBound U s (m + tensorOrder P) B₀ (lowJet G) →
      (∀ m, SmallModes.ReconstructionCoefficientBound (fun x => complexify (F x)) V s (m + 1) (B m)) →
      ∀ (R : SupportedField (F := SmallModes.Ambient 4) (modeSupport K) →ₗ[ℝ]
        SupportedField (F := Fin 3 → ℂ) (modeSupport K)),
      (∀ m Z, supportedWeightedSeminorm (modeSupport K) s m (R Z) ≤
        ε / τ ^ p * D m * supportedWeightedSeminorm (modeSupport K) s (m + L) Z) →
      WeightedBound V s (m + tensorOrder P + 1 + (q + 1) * (L + 1)) N (freeNormal F) →
      ∀ (ψ : SupportedField (F := ℝ) (modeSupport K))
        (u v : SmallModes.Base → ℝ) (hu : ContDiffOn ℝ ∞ u V) (hv : ContDiffOn ℝ ∞ v V)
        (hru : Set.MapsTo u V (Set.Icc r R₀)) (hrv : Set.MapsTo v V (Set.Icc r R₀))
        (d : ℝ), 0 ≤ d →
      supportedWeightedSeminorm (modeSupport K) s (m + tensorOrder P + 1 + (q + 1) * (L + 1)) ψ ≤ P₀ →
      WeightedBound V s (m + tensorOrder P + 1 + (q + 1) * (L + 1)) C u →
      WeightedBound V s (m + tensorOrder P + 1 + (q + 1) * (L + 1)) C v →
      WeightedBound V s (m + tensorOrder P + 1 + (q + 1) * (L + 1)) d (fun x => u x - v x) →
      let b := supportedRootAmplitude h.isOpen (modeSupport K) hKV ψ u hu (fun _ hx => hr.trans_le (hru hx).1)
      let c := supportedRootAmplitude h.isOpen (modeSupport K) hKV ψ v hv (fun _ hx => hr.trans_le (hrv hx).1)
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m ((τ / s + ε / τ ^ p) * E)
        (combinedMeanTensor P δ τ ε G hF h K hKV R q b) ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m ((τ / s + ε / τ ^ p) * (2 * E) * d)
        (fun x => combinedMeanTensor P δ τ ε G hF h K hKV R q b x -
          combinedMeanTensor P δ τ ε G hF h K hKV R q c x) := by
  classical
  have hex (i : Fin 3) := combinedRootMean_bounds (L := L) hU hO hQ hQO (P i) (hP i) m B₀ hB₀
    hF h K hKU hKV B D hB hD q (R₀ := R₀) hr hC hP₀ hN
  choose E hE he using hex
  refine ⟨∑ i, E i, Finset.sum_nonneg (fun i _ => hE i), ?_⟩
  intro G hG s δ τ ε p hδ hτ hs hτs hs1 hε hε1 hp hsmall hGQ hGb hc R hR hbN
    ψ u v hu hv hru hrv d hd hψ hbu hbv hdu
  let b := supportedRootAmplitude h.isOpen (modeSupport K) hKV ψ u hu (fun _ hx => hr.trans_le (hru hx).1)
  let c := supportedRootAmplitude h.isOpen (modeSupport K) hKV ψ v hv (fun _ hx => hr.trans_le (hrv hx).1)
  have ho (i : Fin 3) : order (P i) ≤ tensorOrder P :=
    Finset.le_sup (f := fun j => order (P j)) (Finset.mem_univ i)
  have hl (i : Fin 3) : loss (P i) ≤ tensorLoss P :=
    Finset.le_sup (f := fun j => loss (P j)) (Finset.mem_univ i)
  have hi (i : Fin 3) : m + order (P i) + 1 + (q + 1) * (L + 1) ≤
      m + tensorOrder P + 1 + (q + 1) * (L + 1) := by have := ho i; omega
  have hb (i : Fin 3) := he i G hG s δ τ ε p hδ hτ hs hτs hs1 hε hε1 ((hl i).trans hp)
    hsmall hGQ (hGb.mono_order (Nat.add_le_add_left (ho i) m)) hc R hR
    (hbN.mono_order (hi i)) ψ u v hu hv hru hrv d hd
    ((supportedWeightedSeminorm_mono s (hi i) ψ).trans hψ)
    (hbu.mono_order (hi i)) (hbv.mono_order (hi i)) (hdu.mono_order (hi i))
    (firstDirection i) (secondDirection i) (firstDirection_norm i) (secondDirection_norm i)
  have hEsum : 0 ≤ ∑ i, E i := Finset.sum_nonneg (fun i _ => hE i)
  have hsum (i : Fin 3) : E i ≤ ∑ j, E j :=
    Finset.single_le_sum (fun j _ => hE j) (Finset.mem_univ i)
  have hη : 0 ≤ τ / s + ε / τ ^ p :=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hsm (a : SupportedField (F := ℝ) (modeSupport K)) (i : Fin 3) :
      ContDiff ℝ ∞ (combinedSeedMean (P i) δ τ ε G hF h K hKV R q a (firstDirection i) (secondDirection i)) :=
    combinedSeedMean_smooth hU hO (hP i) δ τ ε hG (fun _ hx => hQO (hGQ hx))
      hF h K hKU hKV R q a (firstDirection i) (secondDirection i)
  dsimp only
  constructor
  · apply WeightedBound.pi isOpen_univ.uniqueDiffOn hs (by positivity)
    · intro i
      exact (hsm b i).contDiffOn
    · intro i
      exact (hb i).1.mono_const (mul_le_mul_of_nonneg_left (hsum i) hη)
  · apply WeightedBound.pi isOpen_univ.uniqueDiffOn hs (by positivity)
    · intro i
      exact ((hsm b i).sub (hsm c i)).contDiffOn
    · intro i
      apply (hb i).2.mono_const
      gcongr
      exact hsum i
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.PhaseMean
open SmallModes RealModes RootMean WeightedEstimates FiniteMean
open JetPolynomial (SupportedField supportedWeightedSeminorm supportedSeminorm_le_of_weightedBound)
variable {U V : Set Base} {s r ρ R₀ : ℝ} {reference : Base → Tensor}
  {F : RField 4} {K : Compacts JetPolynomial.Base}
  {ψ : SupportedField (F := ℝ) (JetPolynomial.Perturbation.modeSupport K)}
  {Q : Base → Tensor →L[ℝ] ℝ} {χ e : Base → Base}
public def supportedTrialAmplitude (h : LocalBounds U V s r ρ R₀ reference F ψ Q χ e)
    (hρ : 0 < ρ) (hKV : (JetPolynomial.Perturbation.modeSupport K : Set Base) ⊆ V)
    (A : Base → Tensor) : SupportedField (F := ℝ) (JetPolynomial.Perturbation.modeSupport K) :=
  by
  classical
  exact if ha : ContDiffOn ℝ ∞ A U ∧ InTrialBall U reference r A then
    supportedRootAmplitude h.domain.isOpen _ hKV ψ (coefficient Q e A)
      (contDiffOn_coefficient h.smoothQ h.smoothInv h.invInto ha.1)
      (fun _ hp => hρ.trans_le (coefficient_trial_range h.invInto h.margin ha.2 hp).1)
  else 0
lemma supportedTrialAmplitude_apply (h : LocalBounds U V s r ρ R₀ reference F ψ Q χ e)
    (hρ : 0 < ρ) (hKV : (JetPolynomial.Perturbation.modeSupport K : Set Base) ⊆ V)
    {A : Base → Tensor} (hA : ContDiffOn ℝ ∞ A U) (hball : InTrialBall U reference r A) (x : Base) :
    supportedTrialAmplitude h hρ hKV A x = phaseAmplitude ψ (coefficient Q e A) x := by
  classical
  simp only [supportedTrialAmplitude, dif_pos (show ContDiffOn ℝ ∞ A U ∧
    InTrialBall U reference r A from ⟨hA, hball⟩)]
  rfl
lemma supportedTrialAmplitude_function (h : LocalBounds U V s r ρ R₀ reference F ψ Q χ e)
    (hρ : 0 < ρ) (hKV : (JetPolynomial.Perturbation.modeSupport K : Set Base) ⊆ V)
    {A : Base → Tensor} (hA : ContDiffOn ℝ ∞ A U) (hball : InTrialBall U reference r A) :
    (supportedTrialAmplitude h hρ hKV A : Base → ℝ) = phaseAmplitude ψ (coefficient Q e A) := by
  funext x
  exact supportedTrialAmplitude_apply h hρ hKV hA hball x
theorem supportedTrialAmplitude_bounds (h : LocalBounds U V s r ρ R₀ reference F ψ Q χ e)
    (d : Budgets U V s F ψ Q χ e) (hs : 0 < s) (hs1 : s ≤ 1) (hρ : 0 < ρ)
    (hKV : (JetPolynomial.Perturbation.modeSupport K : Set Base) ⊆ V) (n : ℕ) (C : ℝ) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ (A B : Base → Tensor) (D : ℝ), 0 ≤ C → 0 ≤ D →
      ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ B U →
      InTrialBall U reference r A → InTrialBall U reference r B →
      WeightedBound U s n C A → WeightedBound U s n C B → WeightedBound U s n D (A - B) →
      supportedWeightedSeminorm (JetPolynomial.Perturbation.modeSupport K) ⟨s, hs.le⟩ n
        (supportedTrialAmplitude h hρ hKV A) ≤ A₀ ∧
      supportedWeightedSeminorm (JetPolynomial.Perturbation.modeSupport K) ⟨s, hs.le⟩ n
        (supportedTrialAmplitude h hρ hKV B) ≤ A₀ ∧
      supportedWeightedSeminorm (JetPolynomial.Perturbation.modeSupport K) ⟨s, hs.le⟩ n
        (supportedTrialAmplitude h hρ hKV A - supportedTrialAmplitude h hρ hKV B) ≤
          A₀ * inputFactor d n * D := by
  obtain ⟨A₀, hA₀, ha⟩ := h.amplitude_bounds d hs hs1 hρ n C
  refine ⟨A₀, hA₀, ?_⟩
  intro A B D hC hD hA hB hballA hballB hbA hbB hbD
  obtain ⟨hu, hv, hd⟩ := ha A B D hC hD hA hB hballA hballB hbA hbB hbD
  let a := supportedTrialAmplitude h hρ hKV A
  let b := supportedTrialAmplitude h hρ hKV B
  have heA := supportedTrialAmplitude_function h hρ hKV hA hballA
  have heB := supportedTrialAmplitude_function h hρ hKV hB hballB
  have hA0 : 0 ≤ A₀ := zero_le_one.trans hA₀
  have hD0 : 0 ≤ A₀ * inputFactor d n * D := mul_nonneg (mul_nonneg hA0 (inputFactor_nonneg d n)) hD
  have hau : WeightedBound V s n A₀ a := by simpa only [a, heA] using hu
  have hav : WeightedBound V s n A₀ b := by simpa only [b, heB] using hv
  have had : WeightedBound V s n (A₀ * inputFactor d n * D) (a - b) := by
    change WeightedBound V s n (A₀ * inputFactor d n * D) (fun p => a p - b p)
    simpa only [a, b, heA, heB] using hd
  exact ⟨supportedSeminorm_le_of_weightedBound (s := ⟨s, hs.le⟩) hs hA0 a
      (hau.extend_support h.domain.isOpen (a.tsupport_subset.trans hKV) hA0),
    supportedSeminorm_le_of_weightedBound (s := ⟨s, hs.le⟩) hs hA0 b
      (hav.extend_support h.domain.isOpen (b.tsupport_subset.trans hKV) hA0),
    supportedSeminorm_le_of_weightedBound (s := ⟨s, hs.le⟩) hs hD0 (a - b)
      (had.extend_support h.domain.isOpen ((a - b).tsupport_subset.trans hKV) hD0)⟩
end ClosedSurfaceR4.PhaseMean
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
open PhaseMean RealModes RootMean WeightedEstimates FiniteMean
variable {n : ℕ} {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {s : ℝ≥0}
    (c : PolynomialSolveData P ε G hG φ K τ s)
    {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
    (ψ : SupportedField (F := ℝ) c.chartCompact)
    (Q : SmallModes.Base → Tensor →L[ℝ] ℝ)
    (h : LocalBounds c.e.source c.e.target s r ρ R reference c.realMap ψ Q c.e c.e.symm)
public def trialAmplitude (hρ : 0 < ρ) (A : SmallModes.Base → Tensor) :
    SupportedField (F := ℝ) c.chartCompact := by
  classical
  exact if ha : ContDiffOn ℝ ∞ A c.e.source ∧ InTrialBall c.e.source reference r A then
    supportedRootAmplitude h.domain.isOpen c.chartCompact
      (chartSupport_subset c.e (modeSupport K) c.supportChart) ψ (coefficient Q c.e.symm A)
      (contDiffOn_coefficient h.smoothQ h.smoothInv h.invInto ha.1)
      (fun _ hp => hρ.trans_le (coefficient_trial_range h.invInto h.margin ha.2 hp).1)
    else 0
lemma trialAmplitude_apply (hρ : 0 < ρ) {A : SmallModes.Base → Tensor}
    (hA : ContDiffOn ℝ ∞ A c.e.source) (hball : InTrialBall c.e.source reference r A)
    (y : SmallModes.Base) :
    c.trialAmplitude ψ Q h hρ A y = phaseAmplitude ψ (coefficient Q c.e.symm A) y := by
  classical
  simp only [trialAmplitude, dif_pos (show ContDiffOn ℝ ∞ A c.e.source ∧
    InTrialBall c.e.source reference r A from ⟨hA,hball⟩)]
  rfl
theorem trialAmplitude_bounds
    (d : Budgets c.e.source c.e.target s c.realMap ψ Q c.e c.e.symm)
    (hs : 0 < (s : ℝ)) (hs1 : s ≤ 1) (hρ : 0 < ρ) (m : ℕ) (C : ℝ) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ (A B : SmallModes.Base → Tensor) (D : ℝ), 0 ≤ C → 0 ≤ D →
      ContDiffOn ℝ ∞ A c.e.source → ContDiffOn ℝ ∞ B c.e.source →
      InTrialBall c.e.source reference r A → InTrialBall c.e.source reference r B →
      WeightedBound c.e.source s m C A → WeightedBound c.e.source s m C B →
      WeightedBound c.e.source s m D (A - B) →
      supportedWeightedSeminorm c.chartCompact s m (c.trialAmplitude ψ Q h hρ A) ≤ A₀ ∧
      supportedWeightedSeminorm c.chartCompact s m (c.trialAmplitude ψ Q h hρ B) ≤ A₀ ∧
      supportedWeightedSeminorm c.chartCompact s m
        (c.trialAmplitude ψ Q h hρ A - c.trialAmplitude ψ Q h hρ B) ≤ A₀ * inputFactor d m * D := by
  obtain ⟨A₀,hA₀,ha⟩ := h.amplitude_bounds d hs hs1 hρ m C
  refine ⟨A₀,hA₀,?_⟩
  intro A B D hC hD hA hB hballA hballB hbA hbB hbD
  obtain ⟨hu,hv,hd⟩ := ha A B D hC hD hA hB hballA hballB hbA hbB hbD
  let a := c.trialAmplitude ψ Q h hρ A
  let b := c.trialAmplitude ψ Q h hρ B
  have heA : (a : SmallModes.Base → ℝ) = phaseAmplitude ψ (coefficient Q c.e.symm A) :=
    funext (c.trialAmplitude_apply ψ Q h hρ hA hballA)
  have heB : (b : SmallModes.Base → ℝ) = phaseAmplitude ψ (coefficient Q c.e.symm B) :=
    funext (c.trialAmplitude_apply ψ Q h hρ hB hballB)
  have hA0 : 0 ≤ A₀ := zero_le_one.trans hA₀
  have hD0 : 0 ≤ A₀ * inputFactor d m * D := mul_nonneg (mul_nonneg hA0 (inputFactor_nonneg d m)) hD
  have hau : WeightedBound c.e.target s m A₀ a := by simpa only [heA] using hu
  have hav : WeightedBound c.e.target s m A₀ b := by simpa only [heB] using hv
  have had : WeightedBound c.e.target s m (A₀ * inputFactor d m * D) (a - b) := by
    change WeightedBound c.e.target s m _ (fun x => a x - b x)
    simpa only [heA, heB] using hd
  have hsp := chartSupport_subset c.e (modeSupport K) c.supportChart
  exact ⟨supportedSeminorm_le_of_weightedBound hs hA0 a
      (hau.extend_support c.e.open_target (a.tsupport_subset.trans hsp) hA0),
    supportedSeminorm_le_of_weightedBound hs hA0 b
      (hav.extend_support c.e.open_target (b.tsupport_subset.trans hsp) hA0),
    supportedSeminorm_le_of_weightedBound hs hD0 (a - b)
      (had.extend_support c.e.open_target ((a - b).tsupport_subset.trans hsp) hD0)⟩
end ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
open PhaseMean RealModes WeightedEstimates FiniteMean
variable {n : ℕ} {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {s : ℝ≥0}
    (c : PolynomialSolveData P ε G hG φ K τ s)
    {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
    (ψ : SupportedField (F := ℝ) c.chartCompact)
    (Q : SmallModes.Base → Tensor →L[ℝ] ℝ)
    (h : LocalBounds c.e.source c.e.target s r ρ R reference c.realMap ψ Q c.e c.e.symm)
public def trialMean (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (A : SmallModes.Base → Tensor) :
    SmallModes.Base → Tensor := c.combinedMeanField δ q (c.trialAmplitude ψ Q h hρ A)
theorem trialMean_estimates
    (d : Budgets c.e.source c.e.target s c.realMap ψ Q c.e c.e.symm)
    (hρ : 0 < ρ) {Q₀ : Set LowJet} (hQ : IsCompact Q₀) (hQO : Q₀ ⊆ c.O)
    (q m : ℕ) (C B F : ℝ) (hB : 1 ≤ B) (hF : 0 ≤ F)
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hsmall : τ / s + ε / τ ^ tensorLoss P ≤ 1)
    (hGQ : Set.MapsTo (lowJet G) c.U Q₀)
    (hGb : WeightedBound c.U s (m + tensorOrder P) B (lowJet G))
    (hφb : ∀ v, WeightedBound c.U s (m + tensorOrder P) F
      (fun x => fderiv ℝ φ x (coordinateVector v))) :
    let L := tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1)
    ∃ β κ : ℝ, 1 ≤ β ∧ 1 ≤ κ ∧ ∀ δ : ℝ, 0 < δ →
      ∀ (A B : SmallModes.Base → Tensor) (D : ℝ), 0 ≤ C → 0 ≤ D →
      ContDiffOn ℝ ∞ A c.e.source → ContDiffOn ℝ ∞ B c.e.source →
      InTrialBall c.e.source reference r A → InTrialBall c.e.source reference r B →
      WeightedBound c.e.source s (m + L) C A → WeightedBound c.e.source s (m + L) C B →
      WeightedBound c.e.source s (m + L) D (A - B) →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m ((τ / s + ε / τ ^ tensorLoss P) * β)
        (c.trialMean ψ Q h hρ δ q A) ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m (κ * (τ / s + ε / τ ^ tensorLoss P) * D)
        (c.trialMean ψ Q h hρ δ q A - c.trialMean ψ Q h hρ δ q B) := by
  let j := m + tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1)
  obtain ⟨A₀,hA₀,ha⟩ := c.trialAmplitude_bounds ψ Q h d hs hs1 hρ j C
  have hA0 : 0 ≤ A₀ := zero_le_one.trans hA₀
  have hN : 0 ≤ d.normal j := zero_le_one.trans (d.normal_pos j)
  obtain ⟨E,hE,he⟩ := c.combined_mean_bounds hQ hQO q m B F A₀ (d.normal j) hB hF hA0 hN
    hτ hs hτs hs1 hε hε1 hsmall hGQ hGb hφb (d.normal_bound j)
  refine ⟨max 1 E, max 1 (2 * E * inputFactor d j), le_max_left _ _, le_max_left _ _, ?_⟩
  intro δ hδ A B D hC hD hA hB hballA hballB hbA hbB hbD
  have hj : m + (tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1)) = j := by dsimp [j]; omega
  rw [hj] at hbA hbB hbD
  obtain ⟨hu,hv,hd⟩ := ha A B D hC hD hA hB hballA hballB hbA hbB hbD
  have hz : 0 ≤ inputFactor d j * D := mul_nonneg (inputFactor_nonneg d j) hD
  have hdiff : supportedWeightedSeminorm c.chartCompact s j
      (c.trialAmplitude ψ Q h hρ A - c.trialAmplitude ψ Q h hρ B) ≤ A₀ * (inputFactor d j * D) := by
    simpa only [mul_assoc] using hd
  have hh := he δ hδ _ _ (inputFactor d j * D) hz hu hv hdiff
  have hη : 0 ≤ τ / s + ε / τ ^ tensorLoss P :=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  constructor
  · exact hh.1.mono_const (mul_le_mul_of_nonneg_left (le_max_right _ _) hη)
  · apply hh.2.mono_const
    calc
      _ = (2 * E * inputFactor d j) * (τ / s + ε / τ ^ tensorLoss P) * D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hη) hD
end ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.FiniteMean
open ClosedSurfaceR4.WeightedEstimates
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem finite_substitution_uniform_inputs {r0 r1 : ℝ} (hgap : r0 < r1) {L : ℕ}
    {B K : ℕ → ℝ → ℝ}
    {C : ℕ → ℝ} (hC : ∀ m, 1 ≤ C m) (n : ℕ) :
    ∃ η0 : ℝ, 0 < η0 ∧ η0 ≤ 1 ∧
      ∀ (U : Set E), UniqueDiffOn ℝ U → ∀ s : ℝ, 0 ≤ s → ∀ reference H : E → F,
      ContDiffOn ℝ ∞ H U → (∀ p ∈ U, ‖H p - reference p‖ ≤ r0) →
      (∀ m, WeightedBound U s m (C m) H) →
      ∀ (T : ℝ → (E → F) → E → F), MeanBounds U s reference r1 L T B K →
      ∀ η, 0 < η → η ≤ η0 →
      ∀ j ≤ n, ContDiffOn ℝ ∞ (trial H T η j) U ∧
        InTrialBall U reference r1 (trial H T η j) ∧
        (∀ m, WeightedBound U s m (sizeBound L C B j m) (trial H T η j)) ∧
        (∀ m, WeightedBound U s m (differenceBound L C B K j m * η ^ (j + 1))
          (trial H T η j + T η (trial H T η j) - H)) := by
  obtain ⟨D, hD, hbD⟩ := finite_upper (fun j => B 0 (sizeBound L C B j L)) n
  let η0 := min 1 ((r1 - r0) / (2 * D))
  have hη0 : 0 < η0 := lt_min (by norm_num) (div_pos (sub_pos.mpr hgap) (by linarith))
  refine ⟨η0, hη0, min_le_left _ _, ?_⟩
  intro U hU s hs reference H hH hH0 hbH T hT η hη hsmall
  have hη1 : η ≤ 1 := hsmall.trans (min_le_left _ _)
  have hηD : r0 + η * D < r1 := by
    have hh : η ≤ (r1 - r0) / (2 * D) := hsmall.trans (min_le_right _ _)
    have hh' := (le_div_iff₀ (by linarith : 0 < 2 * D)).mp hh
    nlinarith
  have hstates : ∀ j ≤ n + 1,
      ContDiffOn ℝ ∞ (trial H T η j) U ∧ InTrialBall U reference r1 (trial H T η j) ∧
      ∀ m, WeightedBound U s m (sizeBound L C B j m) (trial H T η j) := by
    intro j
    induction j with
    | zero =>
      intro hj
      exact ⟨hH, fun p hp => (hH0 p hp).trans_lt hgap, hbH⟩
    | succ j ih =>
      intro hj
      obtain ⟨hjS, hjBall, hjB⟩ := ih (by omega)
      have hTS := hT.smooth η hη hη1 _ hjS hjBall
      have hVal (m : ℕ) := hT.value η hη hη1 m (sizeBound L C B j (m + L))
        (trial H T η j) (sizeBound_ge_one hC hT.B_pos _ _) hjS hjBall (hjB (m + L))
      refine ⟨hH.sub hTS, ?_, ?_⟩
      · intro p hp
        calc
          ‖trial H T η (j + 1) p - reference p‖ =
              ‖(H p - reference p) - T η (trial H T η j) p‖ := by
            congr 1
            dsimp [trial]
            abel
          _ ≤ ‖H p - reference p‖ + ‖T η (trial H T η j) p‖ := norm_sub_le _ _
          _ ≤ r0 + η * D := by
            apply add_le_add (hH0 p hp)
            exact ((hVal 0).norm_le hp).trans (mul_le_mul_of_nonneg_left (by simpa using hbD j (by omega)) hη.le)
          _ < r1 := hηD
      · intro m
        have hh := (hbH m).sub hU hs hH hTS (hVal m)
        apply hh.mono_const
        dsimp only [sizeBound]
        have hp : 0 ≤ B m (sizeBound L C B j (m + L)) :=
          le_trans zero_le_one (hT.B_pos m _ (sizeBound_ge_one hC hT.B_pos j (m + L)))
        nlinarith
  have hdiff : ∀ j ≤ n, ∀ m,
      WeightedBound U s m (differenceBound L C B K j m * η ^ (j + 1))
        (trial H T η (j + 1) - trial H T η j) := by
    intro j
    induction j with
    | zero =>
      intro hj m
      have hBall : InTrialBall U reference r1 H := fun p hp => (hH0 p hp).trans_lt hgap
      have hTS := hT.smooth η hη hη1 H hH hBall
      have hh := (hT.value η hη hη1 m (C (m + L)) H (hC _) hH hBall (hbH _)).neg hU hTS
      have he : trial H T η (0 + 1) - trial H T η 0 = -(T η H) := by
        funext p; simp only [trial, Pi.sub_apply, Pi.neg_apply]; abel
      rw [he]
      have hh' : WeightedBound U s m (η * B m (C (m + L))) (-(T η H)) :=
        hh.congr (by intro p hp; rfl)
      convert hh' using 1
      try rfl
      dsimp only [differenceBound]
      simp only [Nat.zero_add, pow_one]
      ring
    | succ j ih =>
      intro hj m
      obtain ⟨hf, hfBall, hbf⟩ := hstates (j + 1) (by omega)
      obtain ⟨hg, hgBall, hbg⟩ := hstates j (by omega)
      let C' := max (sizeBound L C B (j + 1) (m + L)) (sizeBound L C B j (m + L))
      have hC' : 1 ≤ C' := (sizeBound_ge_one hC hT.B_pos _ _).trans (le_max_left _ _)
      have hD' : 0 ≤ differenceBound L C B K j (m + L) * η ^ (j + 1) :=
        mul_nonneg (differenceBound_nonneg hC hT.B_pos hT.K_pos _ _) (pow_nonneg hη.le _)
      have hh := hT.difference η hη hη1 m C' _ _ _ hC' hD' hf hg hfBall hgBall
        ((hbf (m + L)).mono_const (le_max_left _ _))
        ((hbg (m + L)).mono_const (le_max_right _ _)) (ih (by omega) (m + L))
      have hTF := hT.smooth η hη hη1 _ hf hfBall
      have hTG := hT.smooth η hη hη1 _ hg hgBall
      have hn := hh.neg hU (hTF.sub hTG)
      rw [show j + 1 + 1 = j + 2 by omega, trial_difference]
      have hn' : WeightedBound U s m
          (K m C' * η * (differenceBound L C B K j (m + L) * η ^ (j + 1)))
          (-(T η (trial H T η (j + 1)) - T η (trial H T η j))) :=
        hn.congr (fun _ _ => rfl)
      convert hn' using 1
      dsimp only [differenceBound, C']
      rw [pow_succ]
      ring
  intro j hj
  obtain ⟨hjS, hjBall, hjB⟩ := hstates j (by omega)
  refine ⟨hjS, hjBall, hjB, ?_⟩
  intro m
  rw [trial_residual]
  have hnext := (hstates (j + 1) (by omega)).1
  exact (hdiff j hj m).neg hU (hnext.sub hjS)
theorem finite_substitution_uniform {U : Set E} (hU : UniqueDiffOn ℝ U) {s : ℝ} (hs : 0 ≤ s)
    {reference H : E → F} {r0 r1 : ℝ} (hgap : r0 < r1) {L : ℕ}
    {B K : ℕ → ℝ → ℝ}
    {C : ℕ → ℝ} (hC : ∀ m, 1 ≤ C m) (hH : ContDiffOn ℝ ∞ H U)
    (hH0 : ∀ p ∈ U, ‖H p - reference p‖ ≤ r0)
    (hbH : ∀ m, WeightedBound U s m (C m) H) (n : ℕ) :
    ∃ η0 : ℝ, 0 < η0 ∧ η0 ≤ 1 ∧
      ∀ (T : ℝ → (E → F) → E → F), MeanBounds U s reference r1 L T B K →
      ∀ η, 0 < η → η ≤ η0 →
      ∀ j ≤ n, ContDiffOn ℝ ∞ (trial H T η j) U ∧
        InTrialBall U reference r1 (trial H T η j) ∧
        (∀ m, WeightedBound U s m (sizeBound L C B j m) (trial H T η j)) ∧
        (∀ m, WeightedBound U s m (differenceBound L C B K j m * η ^ (j + 1))
          (trial H T η j + T η (trial H T η j) - H)) := by
  obtain ⟨η0,hη0,hη1,ht⟩ := finite_substitution_uniform_inputs (E := E) (F := F)
    (B := B) (K := K) hgap hC n
  exact ⟨η0,hη0,hη1,ht U hU s hs reference H hH hH0 hbH⟩
end ClosedSurfaceR4.FiniteMean
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteMean
open WeightedEstimates
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def rescaledMean (η : ℝ) (A : (E → F) → E → F) (θ : ℝ) (f : E → F) : E → F :=
  (θ / η) • A f
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma rescaledMean_self {η : ℝ} (hη : η ≠ 0) (A : (E → F) → E → F) :
    rescaledMean η A η = A := by
  funext f
  simp only [rescaledMean, div_self hη, one_smul]
lemma rescaledMean_bounds {U : Set E} (hU : UniqueDiffOn ℝ U) {s : ℝ}
    {reference : E → F} {r η : ℝ} {L : ℕ} (hη : 0 < η)
    (A : (E → F) → E → F) (B K : ℕ → ℝ → ℝ)
    (hB : ∀ m C, 1 ≤ C → 1 ≤ B m C) (hK : ∀ m C, 1 ≤ C → 1 ≤ K m C)
    (hsm : ∀ f, ContDiffOn ℝ ∞ f U → InTrialBall U reference r f → ContDiffOn ℝ ∞ (A f) U)
    (hv : ∀ m C f, 1 ≤ C → ContDiffOn ℝ ∞ f U → InTrialBall U reference r f →
      WeightedBound U s (m + L) C f → WeightedBound U s m (η * B m C) (A f))
    (hd : ∀ m C D f g, 1 ≤ C → 0 ≤ D →
      ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U →
      InTrialBall U reference r f → InTrialBall U reference r g →
      WeightedBound U s (m + L) C f → WeightedBound U s (m + L) C g →
      WeightedBound U s (m + L) D (f - g) →
      WeightedBound U s m (K m C * η * D) (A f - A g)) :
    MeanBounds U s reference r L (rescaledMean η A) B K := by
  refine ⟨hB, hK, ?_, ?_, ?_⟩
  · intro θ _ _ f hf hb
    exact (hsm f hf hb).const_smul (θ / η)
  · intro θ hθ _ m C f hC hf hb hbf
    have hh := (hv m C f hC hf hb hbf).const_smul hU (hsm f hf hb) (θ / η)
    change WeightedBound U s m _ (rescaledMean η A θ f) at hh
    convert hh using 1
    rw [abs_of_pos (div_pos hθ hη)]
    field_simp
  · intro θ hθ _ m C D f g hC hD hf hg hb hc hbf hbg hbd
    have hh := (hd m C D f g hC hD hf hg hb hc hbf hbg hbd).const_smul hU
      ((hsm f hf hb).sub (hsm g hg hc)) (θ / η)
    have he : (θ / η) • (A f - A g) = rescaledMean η A θ f - rescaledMean η A θ g :=
      smul_sub _ _ _
    change WeightedBound U s m _ ((θ / η) • (A f - A g)) at hh
    rw [he] at hh
    convert hh using 1
    rw [abs_of_pos (div_pos hθ hη)]
    field_simp
public def fixedTrial (H : E → F) (A : (E → F) → E → F) (j : ℕ) : E → F :=
  trial H (fun _ => A) 1 j
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma trial_rescaledMean {η : ℝ} (hη : η ≠ 0)
    (H : E → F) (A : (E → F) → E → F) (j : ℕ) :
    trial H (rescaledMean η A) η j = fixedTrial H A j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change H - rescaledMean η A η (trial H (rescaledMean η A) η j) =
      H - A (fixedTrial H A j)
    rw [rescaledMean_self hη, ih]
theorem fixed_mean_substitution {U : Set E} (hU : UniqueDiffOn ℝ U) {s : ℝ} (hs : 0 ≤ s)
    {reference H : E → F} {r0 r1 : ℝ} (hgap : r0 < r1) {L : ℕ}
    {B K : ℕ → ℝ → ℝ} (hB : ∀ m C, 1 ≤ C → 1 ≤ B m C)
    (hK : ∀ m C, 1 ≤ C → 1 ≤ K m C)
    {C : ℕ → ℝ} (hC : ∀ m, 1 ≤ C m) (hH : ContDiffOn ℝ ∞ H U)
    (hH0 : ∀ p ∈ U, ‖H p - reference p‖ ≤ r0)
    (hbH : ∀ m, WeightedBound U s m (C m) H) (n : ℕ) :
    ∃ η0 : ℝ, 0 < η0 ∧ η0 ≤ 1 ∧ ∀ η, 0 < η → η ≤ η0 →
      ∀ A : (E → F) → E → F,
      (∀ f, ContDiffOn ℝ ∞ f U → InTrialBall U reference r1 f → ContDiffOn ℝ ∞ (A f) U) →
      (∀ m C f, 1 ≤ C → ContDiffOn ℝ ∞ f U → InTrialBall U reference r1 f →
        WeightedBound U s (m + L) C f → WeightedBound U s m (η * B m C) (A f)) →
      (∀ m C D f g, 1 ≤ C → 0 ≤ D →
        ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U →
        InTrialBall U reference r1 f → InTrialBall U reference r1 g →
        WeightedBound U s (m + L) C f → WeightedBound U s (m + L) C g →
        WeightedBound U s (m + L) D (f - g) →
        WeightedBound U s m (K m C * η * D) (A f - A g)) →
      ∀ j ≤ n, ContDiffOn ℝ ∞ (fixedTrial H A j) U ∧
        InTrialBall U reference r1 (fixedTrial H A j) ∧
        (∀ m, WeightedBound U s m (sizeBound L C B j m) (fixedTrial H A j)) ∧
        (∀ m, WeightedBound U s m (differenceBound L C B K j m * η ^ (j + 1))
          (fixedTrial H A j + A (fixedTrial H A j) - H)) := by
  obtain ⟨η0, h0, h1, hh⟩ := finite_substitution_uniform hU hs hgap hC hH hH0 hbH n
  refine ⟨η0, h0, h1, ?_⟩
  intro η hη hsmall A hsm hv hd j hj
  have hm := rescaledMean_bounds hU hη A B K hB hK hsm hv hd
  have hout := hh (rescaledMean η A) hm η hη hsmall j hj
  simpa only [trial_rescaledMean hη.ne', rescaledMean_self hη.ne'] using hout
end ClosedSurfaceR4.FiniteMean
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
open PhaseMean RealModes WeightedEstimates FiniteMean
variable {n : ℕ} {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {s : ℝ≥0}
    (c : PolynomialSolveData P ε G hG φ K τ s)
    {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
    (ψ : SupportedField (F := ℝ) c.chartCompact)
    (Q : SmallModes.Base → Tensor →L[ℝ] ℝ)
    (h : LocalBounds c.e.source c.e.target s r ρ R reference c.realMap ψ Q c.e c.e.symm)
theorem trialMean_majorants
    (d : Budgets c.e.source c.e.target s c.realMap ψ Q c.e c.e.symm)
    (hρ : 0 < ρ) {Q₀ : Set LowJet} (hQ : IsCompact Q₀) (hQO : Q₀ ⊆ c.O)
    (q : ℕ) (B F : ℕ → ℝ) (hB : ∀ m, 1 ≤ B m) (hF : ∀ m, 0 ≤ F m)
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hsmall : τ / s + ε / τ ^ tensorLoss P ≤ 1)
    (hGQ : Set.MapsTo (lowJet G) c.U Q₀)
    (hGb : ∀ m, WeightedBound c.U s (m + tensorOrder P) (B m) (lowJet G))
    (hφb : ∀ m v, WeightedBound c.U s (m + tensorOrder P) (F m)
      (fun x => fderiv ℝ φ x (coordinateVector v))) :
    let L := tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1)
    ∃ β κ : ℕ → ℝ → ℝ, ∀ δ : ℝ, 0 < δ →
      MeanBounds Set.univ s reference r L
        (rescaledMean (τ / s + ε / τ ^ tensorLoss P) (c.trialMean ψ Q h hρ δ q)) β κ := by
  have hex (m : ℕ) (C : ℝ) := c.trialMean_estimates ψ Q h d hρ hQ hQO q m C (B m) (F m)
    (hB m) (hF m) hτ hs hτs hs1 hε hε1 hsmall hGQ (hGb m) (hφb m)
  choose β κ hβ hκ he using hex
  refine ⟨β,κ,?_⟩
  intro δ hδ
  have hη : 0 < τ / s + ε / τ ^ tensorLoss P :=
    add_pos_of_pos_of_nonneg (div_pos hτ hs) (div_nonneg hε (pow_nonneg hτ.le _))
  apply rescaledMean_bounds isOpen_univ.uniqueDiffOn hη _ β κ
    (fun m C _ => hβ m C) (fun m C _ => hκ m C)
  · intro A _ _
    exact (c.combinedMeanField δ q (c.trialAmplitude ψ Q h hρ A)).contDiff.contDiffOn
  · intro m C A hC hA hball hb
    have hz : WeightedBound c.e.source s
        (m + (tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1))) 0 (A - A) := by
      apply (weightedBound_zero c.e.source s _ (F := Tensor)).congr
      intro x _
      exact sub_self (A x)
    exact (he m C δ hδ A A 0 (zero_le_one.trans hC) le_rfl
      (hA.mono (Set.subset_univ _)) (hA.mono (Set.subset_univ _))
      (fun x _ => hball x (Set.mem_univ x)) (fun x _ => hball x (Set.mem_univ x))
      (hb.restrict_open c.e.open_source) (hb.restrict_open c.e.open_source) hz).1
  · intro m C D A B hC hD hA hB hballA hballB hbA hbB hbD
    exact (he m C δ hδ A B D (zero_le_one.trans hC) hD
      (hA.mono (Set.subset_univ _)) (hB.mono (Set.subset_univ _))
      (fun x _ => hballA x (Set.mem_univ x)) (fun x _ => hballB x (Set.mem_univ x))
      (hbA.restrict_open c.e.open_source) (hbB.restrict_open c.e.open_source)
      (hbD.restrict_open c.e.open_source)).2
end ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes WeightedEstimates FiniteMean
public structure ChartedMeanData {n : ℕ} {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {s : ℝ≥0} (c : PolynomialSolveData P ε G hG φ K τ s)
    (r ρ R : ℝ) (reference : SmallModes.Base → Tensor) where
  cutoff : SupportedField (F := ℝ) c.chartCompact
  form : SmallModes.Base → Tensor →L[ℝ] ℝ
  localBounds : LocalBounds c.e.source c.e.target s r ρ R reference c.realMap cutoff form c.e c.e.symm
  budgets : Budgets c.e.source c.e.target s c.realMap cutoff form c.e c.e.symm
  compactJets : Set LowJet
  compact : IsCompact compactJets
  subsetDomain : compactJets ⊆ c.O
  mapsJets : Set.MapsTo (lowJet G) c.U compactJets
  B : ℕ → ℝ
  F : ℕ → ℝ
  oneLEB : ∀ m, 1 ≤ B m
  nonnegF : ∀ m, 0 ≤ F m
  jetsBound : ∀ m, WeightedBound c.U s (m + tensorOrder P) (B m) (lowJet G)
  phaseBound : ∀ m v, WeightedBound c.U s (m + tensorOrder P) (F m)
    (fun x => fderiv ℝ φ x (coordinateVector v))
namespace ChartedMeanData
variable {n : ℕ} {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {s : ℝ≥0} {c : PolynomialSolveData P ε G hG φ K τ s}
    {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
    (d : ChartedMeanData c r ρ R reference)
public def amplitude (hρ : 0 < ρ) (A : SmallModes.Base → Tensor) : SupportedField (F := ℝ) c.chartCompact :=
  c.trialAmplitude d.cutoff d.form d.localBounds hρ A
public def mean (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (A : SmallModes.Base → Tensor) : SmallModes.Base → Tensor :=
  c.combinedMeanField δ q (d.amplitude hρ A)
public def leading (hρ : 0 < ρ) (A : SmallModes.Base → Tensor) : SmallModes.Base → Tensor :=
  c.leadingField (d.amplitude hρ A)
public def freeAmplitude (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (A : SmallModes.Base → Tensor) :
    SupportedField (F := Fin 4 → ℂ) K := c.originalFreeSeed δ q (d.amplitude hρ A)
theorem majorants (hρ : 0 < ρ) (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hsmall : τ / s + ε / τ ^ tensorLoss P ≤ 1) (q : ℕ) :
    ∃ β κ : ℕ → ℝ → ℝ, ∀ δ : ℝ, 0 < δ →
      MeanBounds Set.univ s reference r
        (tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1))
        (rescaledMean (τ / s + ε / τ ^ tensorLoss P) (d.mean hρ δ q)) β κ :=
  c.trialMean_majorants d.cutoff d.form d.localBounds d.budgets hρ d.compact d.subsetDomain
    q d.B d.F d.oneLEB d.nonnegF hτ hs hτs hs1 hε hε1 hsmall d.mapsJets d.jetsBound d.phaseBound
lemma zero_phase_identity (hρ : 0 < ρ) {δ : ℝ} (hδ : δ ≠ 0) (hτ : τ ≠ 0) (q : ℕ)
    (A : SmallModes.Base → Tensor) (x : SmallModes.Base) :
    phaseZeroTensor τ (coordinatePhase φ) (coordinateAmplitude (d.freeAmplitude hρ δ q A)) x +
      (fun k => quadraticMeanCoefficient (P k) ε G φ (d.freeAmplitude hρ δ q A) τ 0
        (planeCoordinateIsometry.symm x)) =
      δ ^ 2 • (d.leading hρ A x + d.mean hρ δ q A x) :=
  c.combined_zero_phase_identity hδ hτ q (d.amplitude hρ A) x
end ChartedMeanData
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace Set
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Manifold Bundle PhaseMean WeightedEstimates
open JetPolynomial JetPolynomial.Perturbation
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def chartWeightCompact (i : A.centers) : Compacts JetPolynomial.Base :=
  ⟨(chart (i : M)) '' tsupport (A.weight i),
    (isClosed_tsupport (A.weight i)).isCompact.image_of_continuousOn
      ((chart (i : M)).continuousOn.mono (A.weight_support i))⟩
public def supportedChartWeight (i : A.centers) : SupportedField (F := ℝ) (A.chartWeightCompact i) :=
  ⟨A.chartWeight i,A.chartWeight_smooth i,by
    intro x hx
    by_cases hxt : x ∈ (chart (i : M)).target
    · change (chart (i : M)).target.indicator
        (fun y => A.weight i ((chart (i : M)).symm y)) x = 0
      rw [indicator_of_mem hxt]
      by_contra hn
      exact hx ⟨(chart (i : M)).symm x,subset_tsupport (A.weight i) hn,(chart (i : M)).right_inv hxt⟩
    · exact indicator_of_notMem hxt _⟩
public def supportedPlaneWeight (i : A.centers) :
    SupportedField (F := ℝ) (modeSupport (A.chartWeightCompact i)) :=
  pushSupported planeCoordinateIsometry (A.chartWeightCompact i) (A.supportedChartWeight i)
@[simp] lemma supportedPlaneWeight_apply (i : A.centers) (x : SmallModes.Base) :
    A.supportedPlaneWeight i x = A.planeWeight i x := rfl
public def phaseWeightCutoff (i : A.centers)
    (e : OpenPartialHomeomorph SmallModes.Base SmallModes.Base)
    (he : ContDiffOn ℝ ∞ e.symm e.target)
    (hK : (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) ⊆ e.source)
    (w : ℝ) : SupportedField (F := ℝ) (ClosedSurfaceR4.JetPolynomial.chartSupport e (modeSupport (A.chartWeightCompact i)) hK) :=
  w⁻¹ • chartPush e he (modeSupport (A.chartWeightCompact i)) hK (A.supportedPlaneWeight i)
lemma phaseWeightCutoff_apply (i : A.centers)
    (e : OpenPartialHomeomorph SmallModes.Base SmallModes.Base)
    (he : ContDiffOn ℝ ∞ e.symm e.target)
    (hK : (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) ⊆ e.source)
    (w : ℝ) {x : SmallModes.Base} (hx : x ∈ e.source) :
    A.phaseWeightCutoff i e he hK w (e x) = A.planeWeight i x / w := by
  change w⁻¹ * chartPush e he (modeSupport (A.chartWeightCompact i)) hK
    (A.supportedPlaneWeight i) (e x) = _
  rw [chartPush_eval_source e he _ hK _ hx, A.supportedPlaneWeight_apply]
  exact (div_eq_inv_mul _ _).symm
lemma planeWeight_support_chart (i : A.centers)
    (e : OpenPartialHomeomorph SmallModes.Base SmallModes.Base)
    (hK : (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) ⊆ e.source) :
    tsupport (A.planeWeight i) ⊆ e.source := by
  have hh := (A.supportedPlaneWeight i).tsupport_subset
  have hsub : tsupport (A.planeWeight i) ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) := hh
  exact hsub.trans hK
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Manifold
open JetPolynomial JetPolynomial.Perturbation
variable {M V : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma mem_weight_support_of_plane (i : A.centers) {p : M} (hp : p ∈ (chart (i : M)).source)
    (h : planeCoordinateIsometry (chart (i : M) p) ∈
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) : p ∈ tsupport (A.weight i) := by
  obtain ⟨y,hy,he⟩ := h
  have hyEq : y = chart (i : M) p := planeCoordinateIsometry.injective he
  subst y
  obtain ⟨q,hq,hqp⟩ := hy
  have hqEq : q = p := (chart (i : M)).injOn (A.weight_support i hq) hp hqp
  rwa [hqEq] at hq
lemma restore_plane_on_source (i : A.centers) (f : SmallModes.Base → V)
    (hf : tsupport f ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base))
    {p : M} (hp : p ∈ (chart (i : M)).source) :
    restore (i : M) (A.outer i) (f ∘ planeCoordinateIsometry) p =
      f (planeCoordinateIsometry (chart (i : M) p)) := by
  rw [restore,indicator_of_mem hp]
  change A.outer i p • f (planeCoordinateIsometry (chart (i : M) p)) = _
  by_cases hz : f (planeCoordinateIsometry (chart (i : M) p)) = 0
  · rw [hz,smul_zero]
  · rw [A.outer_one i p (A.mem_weight_support_of_plane i hp (hf (subset_tsupport f hz))),one_smul]
lemma restore_plane_in_coordinates (i : A.centers) (f : SmallModes.Base → V)
    (hf : tsupport f ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base))
    {x : JetPolynomial.Base} (hx : x ∈ (chart (i : M)).target) :
    restore (i : M) (A.outer i) (f ∘ planeCoordinateIsometry) ((chart (i : M)).symm x) =
      f (planeCoordinateIsometry x) := by
  rw [A.restore_plane_on_source i f hf ((chart (i : M)).map_target hx),(chart (i : M)).right_inv hx]
lemma restore_plane_coordinate_derivative (i : A.centers) (f : SmallModes.Base → V)
    (hf : tsupport f ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base))
    {x : JetPolynomial.Base} (hx : x ∈ (chart (i : M)).target) :
    fderiv ℝ (fun y => restore (i : M) (A.outer i) (f ∘ planeCoordinateIsometry)
      ((chart (i : M)).symm y)) x = fderiv ℝ (f ∘ planeCoordinateIsometry) x := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(chart (i : M)).open_target.mem_nhds hx] with y hy
  exact A.restore_plane_in_coordinates i f hf hy
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation
variable {M V : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma restore_plane_tsupport (i : A.centers) (f : SmallModes.Base → V)
    (hf : tsupport f ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    tsupport (restore (i : M) (A.outer i) (f ∘ planeCoordinateIsometry)) ⊆
      tsupport (A.weight i) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  by_cases hs : p ∈ (chart (i : M)).source
  · apply A.mem_weight_support_of_plane i hs
    apply hf
    apply subset_tsupport f
    intro hz
    apply hp
    rw [A.restore_plane_on_source i f hf hs,hz]
  · exfalso
    apply hp
    simp only [restore,indicator_of_notMem hs]
lemma restore_plane_mfderiv (i : A.centers) (f : SmallModes.Base → V)
    (hf : tsupport f ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base))
    {p : M} (hp : p ∈ (chart (i : M)).source)
    (hd : DifferentiableAt ℝ f (planeCoordinateIsometry (chart (i : M) p))) :
    mfderiv planeModel 𝓘(ℝ,V)
      (restore (i : M) (A.outer i) (f ∘ planeCoordinateIsometry)) p =
    (fderiv ℝ f (planeCoordinateIsometry (chart (i : M) p))).comp
      (planeCoordinateIsometry.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (mfderiv planeModel 𝓘(ℝ,JetPolynomial.Base) (chart (i : M)) p)) := by
  have he : restore (i : M) (A.outer i) (f ∘ planeCoordinateIsometry) =ᶠ[𝓝 p]
      (f ∘ planeCoordinateIsometry) ∘ chart (i : M) := by
    filter_upwards [(chart (i : M)).open_source.mem_nhds hp] with x hx
    exact A.restore_plane_on_source i f hf hx
  have hc := ((chart_smooth (i : M)) p hp).contMDiffAt
    ((chart (i : M)).open_source.mem_nhds hp)
  have hfc : DifferentiableAt ℝ (f ∘ planeCoordinateIsometry) (chart (i : M) p) :=
    hd.comp _ planeCoordinateIsometry.differentiableAt
  rw [he.mfderiv_eq]
  change mfderiv planeModel 𝓘(ℝ,V) ((f ∘ planeCoordinateIsometry) ∘ chart (i : M)) p = _
  rw [mfderiv_comp p hfc.mdifferentiableAt (hc.mdifferentiableAt (by simp))]
  rw [mfderiv_eq_fderiv]
  change (fderiv ℝ (f ∘ planeCoordinateIsometry) (chart (i : M) p)).comp
    (mfderiv planeModel 𝓘(ℝ,JetPolynomial.Base) (chart (i : M)) p) = _
  have heq : fderiv ℝ (f ∘ planeCoordinateIsometry) (chart (i : M) p) =
      (fderiv ℝ f (planeCoordinateIsometry (chart (i : M) p))).comp
        planeCoordinateIsometry.toContinuousLinearEquiv.toContinuousLinearMap := by
    exact (hd.hasFDerivAt.comp _ planeCoordinateIsometry.toContinuousLinearEquiv.hasFDerivAt).fderiv
  rw [heq]
  exact ContinuousLinearMap.comp_assoc _ _ _
lemma restore_plane_coordinate_jet (i : A.centers) (f : SmallModes.Base → V)
    (hf : tsupport f ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base))
    {x : JetPolynomial.Base} (hx : x ∈ (chart (i : M)).target) (m : ℕ) :
    iteratedFDeriv ℝ m (fun y =>
      restore (i : M) (A.outer i) (f ∘ planeCoordinateIsometry) ((chart (i : M)).symm y)) x =
      iteratedFDeriv ℝ m (f ∘ planeCoordinateIsometry) x := by
  have he : (fun y => restore (i : M) (A.outer i) (f ∘ planeCoordinateIsometry)
      ((chart (i : M)).symm y)) =ᶠ[𝓝 x] f ∘ planeCoordinateIsometry := by
    filter_upwards [(chart (i : M)).open_target.mem_nhds hx] with y hy
    exact A.restore_plane_in_coordinates i f hf hy
  exact (he.iteratedFDeriv ℝ m).self_of_nhds
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry Set Filter Bundle Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
lemma coordinateInverse_mfderiv_right (p : M) {q : M}
    (hq : q ∈ (coordinateChart p).source) :
    (mfderiv 𝓘(ℝ,SmallModes.Base) planeModel (coordinateInverse p) (coordinateChart p q)).comp
      (mfderiv planeModel 𝓘(ℝ,SmallModes.Base) (coordinateChart p) q) =
    ContinuousLinearMap.id ℝ (TangentSpace planeModel q) := by
  have hx : coordinateChart p q ∈ coordinateDomain p := by
    rw [← coordinateChart_target]
    exact (coordinateChart p).map_source hq
  have hi := ((coordinateInverse_smoothOn p) _ hx).contMDiffAt
    ((coordinateDomain_open p).mem_nhds hx)
  have hc := ((coordinateChart_smoothOn p) q hq).contMDiffAt
    ((coordinateChart p).open_source.mem_nhds hq)
  have he : coordinateInverse p ∘ coordinateChart p =ᶠ[𝓝 q] id := by
    filter_upwards [(coordinateChart p).open_source.mem_nhds hq] with a ha
    change coordinateInverse p (coordinateChart p a) = a
    rw [← coordinateChart_symm_apply]
    exact (coordinateChart p).left_inv ha
  rw [← mfderiv_comp q (hi.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp)),
    he.mfderiv_eq,mfderiv_id]
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
lemma coordinateMetric_pullback_chart (g : SmoothMetric M) (p : M) {q : M}
    (hq : q ∈ (coordinateChart p).source) (v w : TangentSpace planeModel q) :
    PhaseMean.evaluate (coordinateMetric g p (coordinateChart p q))
      (mfderiv planeModel 𝓘(ℝ,SmallModes.Base) (coordinateChart p) q v)
      (mfderiv planeModel 𝓘(ℝ,SmallModes.Base) (coordinateChart p) q w) = g.inner q v w := by
  let D : TangentSpace planeModel q →L[ℝ] SmallModes.Base :=
    mfderiv planeModel 𝓘(ℝ,SmallModes.Base) (coordinateChart p) q
  change PhaseMean.evaluate (coordinateMetric g p (coordinateChart p q)) (D v) (D w) =
    g.inner q v w
  rw [coordinateMetric_evaluate]
  have hinv : coordinateInverse p (coordinateChart p q) = q := by
    rw [← coordinateChart_symm_apply]
    exact (coordinateChart p).left_inv hq
  let I : SmallModes.Base →L[ℝ] TangentSpace planeModel q :=
    mfderiv 𝓘(ℝ,SmallModes.Base) planeModel (coordinateInverse p) (coordinateChart p q)
  have hcomp : I.comp D = ContinuousLinearMap.id ℝ (TangentSpace planeModel q) :=
    coordinateInverse_mfderiv_right p hq
  have hv : I (D v) = v := congrArg (fun L => L v) hcomp
  have hw : I (D w) = w := congrArg (fun L => L w) hcomp
  change g.inner (coordinateInverse p (coordinateChart p q)) (I (D v)) (I (D w)) =
    g.inner q v w
  calc
    _ = g.inner (coordinateInverse p (coordinateChart p q)) v w :=
      congrArg₂ (fun a b : TangentSpace planeModel q =>
        g.inner (coordinateInverse p (coordinateChart p q)) a b) hv hw
    _ = g.inner q v w := congrArg (fun r => g.inner r v w) hinv
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
lemma mfderiv_atlasPhase (p : M) (ξ : SmallModes.Base) {q : M}
    (hq : q ∈ (coordinateChart p).source) :
    mfderiv planeModel 𝓘(ℝ) (atlasPhase p ξ) q =
      (phaseLinear ξ).comp (mfderiv planeModel 𝓘(ℝ,SmallModes.Base) (coordinateChart p) q) := by
  have hc := ((coordinateChart_smoothOn p) q hq).contMDiffAt
    ((coordinateChart p).open_source.mem_nhds hq)
  rw [atlasPhase,mfderiv_comp q
    (((phaseLinear ξ).contDiff (n := (∞ : ℕ∞ω))).contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (hc.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,
    (phaseLinear ξ).hasFDerivAt.fderiv]
  rfl
lemma covectorSquare_evaluate (ξ v w : SmallModes.Base) :
    PhaseMean.evaluate (covectorSquare ξ) v w = phaseLinear ξ v * phaseLinear ξ w := by
  simp [PhaseMean.evaluate,covectorSquare,phaseLinear_apply]
  ring
end ClosedSurfaceR4
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle PhaseMean PhaseGeometry
open JetPolynomial (Base)
local instance rootPhaseFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance rootPhaseFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance rootPhaseDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance rootPhaseDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance rootPhaseSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance rootPhaseSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def rootPhaseAmplitude (i : A.centers) (Q : Tensor →L[ℝ] ℝ) (w : ℝ)
    (u : ∀ x : M, CovariantTwoTensor x) : M → ℝ :=
  fun p => A.weight i p * (Real.sqrt (Q (A.tensorChartRead i u (chart (i : M) p))) / w)
lemma rootPhaseAmplitude_support (i : A.centers) (Q : Tensor →L[ℝ] ℝ) (w : ℝ)
    (u : ∀ x : M, CovariantTwoTensor x) :
    tsupport (A.rootPhaseAmplitude i Q w u) ⊆ tsupport (A.weight i) := tsupport_mul_subset_left
variable [CompactSpace M]
lemma rootPhaseAmplitude_smooth (i : A.centers) (Q : Tensor →L[ℝ] ℝ) (w : ℝ)
    {u : ∀ x : M, CovariantTwoTensor x}
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (u x)))
    (hpos : ∀ p ∈ tsupport (A.weight i), 0 < Q (A.tensorChartRead i u (chart (i : M) p))) :
    ContMDiff planeModel 𝓘(ℝ) ∞ (A.rootPhaseAmplitude i Q w u) := by
  apply contMDiff_of_tsupport
  intro p hp
  have hpw := A.rootPhaseAmplitude_support i Q w u hp
  have hc := ((chart_smooth (i : M)) p (A.weight_support i hpw)).contMDiffAt
    ((chart (i : M)).open_source.mem_nhds (A.weight_support i hpw))
  have hr := (A.tensorChartRead_smooth i hu).contMDiff.contMDiffAt.comp p hc
  have hQ := Q.contDiff.contMDiff.contMDiffAt.comp p hr
  have hroot := (Real.contDiffAt_sqrt (ne_of_gt (hpos p hpw))).contMDiffAt.comp p hQ
  exact (A.weight_smooth i p).mul (hroot.div_const w)
omit [CompactSpace M] in
lemma rootPhaseAmplitude_square (P : A.centers → PhaseBasis) (w : A.centers → Fin 3 → ℝ)
    (u : ∀ x : M, CovariantTwoTensor x) (i : A.centers) (j : Fin 3)
    (hw : w i j ≠ 0)
    (hpos : ∀ p ∈ tsupport (A.weight i), 0 ≤ (P i).Q j (A.tensorChartRead i u (chart (i : M) p)))
    {p : M} (hp : p ∈ (chart (i : M)).source) :
    (A.rootPhaseAmplitude i ((P i).Q j) (w i j) u p)^2 * (w i j)^2 =
      A.phaseCoefficient P u i j (chart (i : M) p) := by
  unfold phaseCoefficient
  rw [A.tensorEncode_read i u hp, map_smul]
  by_cases hz : A.weight i p = 0
  · simp [rootPhaseAmplitude, hz]
  · dsimp only [rootPhaseAmplitude]
    rw [mul_pow, div_pow, Real.sq_sqrt (hpos p (subset_tsupport _ hz))]
    simp only [smul_eq_mul]
    field_simp [hw]
omit [CompactSpace M] in
lemma restored_rootPhase (P : A.centers → PhaseBasis) (w : A.centers → Fin 3 → ℝ)
    (u : ∀ x : M, CovariantTwoTensor x) (i : A.centers) (j : Fin 3)
    (hw : w i j ≠ 0)
    (hpos : ∀ p ∈ tsupport (A.weight i), 0 ≤ (P i).Q j (A.tensorChartRead i u (chart (i : M) p)))
    (p : M) :
    ((A.rootPhaseAmplitude i ((P i).Q j) (w i j) u p)^2 * (w i j)^2) •
      A.bundleRestore A.tensorTriv i (fun _ => fiberFromThree (covectorSquare ((P i).ξ j))) p =
      A.bundleRestore A.tensorTriv i (A.phaseTensor P u i j) p := by
  by_cases hp : p ∈ (chart (i : M)).source
  · rw [A.rootPhaseAmplitude_square P w u i j hw hpos hp]
    simp only [bundleRestore, phaseTensor, map_smul, smul_smul]
    rw [mul_comm]
  · have ho : A.outer i p = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hp (A.outer_support i h))
    simp only [bundleRestore, ho, zero_smul, smul_zero]
omit [CompactSpace M] in
theorem global_rootPhase_decomposition (P : A.centers → PhaseBasis) (w : A.centers → Fin 3 → ℝ)
    (u : ∀ x : M, CovariantTwoTensor x) (hu : ∀ p v v', u p v v' = u p v' v)
    (hw : ∀ i j, w i j ≠ 0)
    (hpos : ∀ i j p, p ∈ tsupport (A.weight i) →
      0 ≤ (P i).Q j (A.tensorChartRead i u (chart (i : M) p))) (p : M) :
    (∑ i : A.centers, ∑ j : Fin 3,
      ((A.rootPhaseAmplitude i ((P i).Q j) (w i j) u p)^2 * (w i j)^2) •
        A.bundleRestore A.tensorTriv i (fun _ => fiberFromThree (covectorSquare ((P i).ξ j))) p) =
      u p := by
  simp_rw [A.restored_rootPhase P w u _ _ (hw _ _) (hpos _ _)]
  exact A.global_phase_tensor_decomposition P hu p
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle PhaseMean PhaseGeometry
local instance phaseDifferentialFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance phaseDifferentialFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance phaseDifferentialDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance phaseDifferentialDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance phaseDifferentialSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance phaseDifferentialSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma tensorComponent_apply (i : A.centers) (u : ∀ p : M, CovariantTwoTensor p)
    {p : M} (hp : p ∈ (chart (i : M)).source) (v w : Plane) :
    A.bundleComponent A.tensorTriv i u p v w =
      u p ((trivializationAt Plane (TangentSpace planeModel) (i : M)).symm p v)
        ((trivializationAt Plane (TangentSpace planeModel) (i : M)).symm p w) := by
  have ht : p ∈ (trivializationAt Plane (TangentSpace planeModel) (i : M)).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, chart_source] using hp
  unfold bundleComponent
  rw [(A.tensorTriv i).continuousLinearMapAt_apply_of_mem ℝ (A.tensorTriv_domain i hp)]
  unfold tensorTriv
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ ht ht (mem_univ p)]
  simp
lemma tensorComponent_tangentCoordinates (i : A.centers) (u : ∀ p : M, CovariantTwoTensor p)
    {p : M} (hp : p ∈ (chart (i : M)).source) (v w : TangentSpace planeModel p) :
    A.bundleComponent A.tensorTriv i u p
      ((trivializationAt Plane (TangentSpace planeModel) (i : M)).continuousLinearMapAt ℝ p v)
      ((trivializationAt Plane (TangentSpace planeModel) (i : M)).continuousLinearMapAt ℝ p w) =
      u p v w := by
  have ht : p ∈ (trivializationAt Plane (TangentSpace planeModel) (i : M)).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, chart_source] using hp
  rw [A.tensorComponent_apply i u hp]
  rw [← Trivialization.symmL_apply (R := ℝ) _ ht, ← Trivialization.symmL_apply (R := ℝ) _ ht,
    Trivialization.symmL_continuousLinearMapAt _ ht, Trivialization.symmL_continuousLinearMapAt _ ht]
lemma tensorRestore_apply (i : A.centers) (f : JetPolynomial.Base → TensorFiber)
    {p : M} (hp : p ∈ (chart (i : M)).source) (v w : TangentSpace planeModel p) :
    A.bundleRestore A.tensorTriv i f p v w = A.outer i p *
      f (chart (i : M) p)
        ((trivializationAt Plane (TangentSpace planeModel) (i : M)).continuousLinearMapAt ℝ p v)
        ((trivializationAt Plane (TangentSpace planeModel) (i : M)).continuousLinearMapAt ℝ p w) := by
  rw [← A.tensorComponent_tangentCoordinates i (A.bundleRestore A.tensorTriv i f) hp]
  have hc : A.bundleComponent A.tensorTriv i (A.bundleRestore A.tensorTriv i f) p =
      A.outer i p • f (chart (i : M) p) := by
    change (A.tensorTriv i).continuousLinearMapAt ℝ p
      (A.outer i p • (A.tensorTriv i).symmL ℝ p (f (chart (i : M) p))) = _
    rw [map_smul, (A.tensorTriv i).continuousLinearMapAt_symmL (A.tensorTriv_domain i hp)]
  rw [hc]
  rfl
lemma coordinateChart_tangentCoordinates (i : A.centers) {p : M}
    (hp : p ∈ (chart (i : M)).source) :
    mfderiv planeModel 𝓘(ℝ, SmallModes.Base) (coordinateChart (i : M)) p =
      planeCoordinates.toContinuousLinearMap.comp
        ((trivializationAt Plane (TangentSpace planeModel) (i : M)).continuousLinearMapAt ℝ p) := by
  have hp' : p ∈ (chartAt Plane (i : M)).source := by simpa only [chart_source] using hp
  have hcs : ContMDiffOn planeModel planeModel ∞ (chartAt Plane (i : M))
      (chartAt Plane (i : M)).source := contMDiffOn_chart
  have hc := (hcs p hp').contMDiffAt ((chartAt Plane (i : M)).open_source.mem_nhds hp')
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hp']
  change mfderiv planeModel 𝓘(ℝ, SmallModes.Base) (planeCoordinates ∘ chartAt Plane (i : M)) p =
    planeCoordinates.toContinuousLinearMap.comp (mfderiv planeModel planeModel (chartAt Plane (i : M)) p)
  rw [mfderiv_comp p
    (((planeCoordinates.contDiff (n := (∞ : ℕ∞ω))).contMDiff.mdifferentiable (by simp)).mdifferentiableAt)
    (hc.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, planeCoordinates.fderiv]
  rfl
lemma tensorRestore_covectorSquare (i : A.centers) (ξ : SmallModes.Base)
    {p : M} (hp : p ∈ (chart (i : M)).source) (v w : TangentSpace planeModel p) :
    A.bundleRestore A.tensorTriv i (fun _ => fiberFromThree (covectorSquare ξ)) p v w =
      A.outer i p * (show ℝ from mfderiv planeModel 𝓘(ℝ) (atlasPhase (i : M) ξ) p v) *
        (show ℝ from mfderiv planeModel 𝓘(ℝ) (atlasPhase (i : M) ξ) p w) := by
  have hp' : p ∈ (coordinateChart (i : M)).source := by
    simpa only [coordinateChart_source, chart_source] using hp
  rw [A.tensorRestore_apply i _ hp, fiberFromThree_apply, covectorSquare_evaluate,
    mfderiv_atlasPhase _ _ hp', A.coordinateChart_tangentCoordinates i hp]
  exact (mul_assoc _ _ _).symm
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4
section
variable {M V : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
public abbrev surfaceDifferential (F : M → V) (p : M) : TangentSpace planeModel p →L[ℝ] V :=
  mfderiv planeModel 𝓘(ℝ,V) F p
end
variable {M V : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
public def inducedForm (F : M → V) (p : M) (v w : TangentSpace planeModel p) : ℝ :=
  inner ℝ (surfaceDifferential F p v) (surfaceDifferential F p w)
public def linearMetricForm (F U : M → V) (p : M) (v w : TangentSpace planeModel p) : ℝ :=
  inner ℝ (surfaceDifferential F p v) (surfaceDifferential U p w) +
  inner ℝ (surfaceDifferential U p v) (surfaceDifferential F p w)
lemma surfaceDifferential_add {F U : M → V} {p : M}
    (hF : MDifferentiableAt planeModel 𝓘(ℝ,V) F p)
    (hU : MDifferentiableAt planeModel 𝓘(ℝ,V) U p) :
    surfaceDifferential (F+U) p = surfaceDifferential F p + surfaceDifferential U p :=
  mfderiv_add hF hU
lemma inducedForm_add {F U : M → V} {p : M}
    (hF : MDifferentiableAt planeModel 𝓘(ℝ,V) F p)
    (hU : MDifferentiableAt planeModel 𝓘(ℝ,V) U p) (v w : TangentSpace planeModel p) :
    inducedForm (F+U) p v w - inducedForm F p v w =
      linearMetricForm F U p v w + inducedForm U p v w := by
  unfold inducedForm linearMetricForm
  rw [surfaceDifferential_add hF hU]
  simp only [add_apply,inner_add_left,inner_add_right]
  ring
lemma mfderiv_finite_sum {ι : Type*} (s : Finset ι) (f : ι → M → V) {p : M}
    (hf : ∀ i ∈ s, MDifferentiableAt planeModel 𝓘(ℝ,V) (f i) p) :
    surfaceDifferential (∑ i ∈ s, f i) p =
      ∑ i ∈ s, surfaceDifferential (f i) p := by
  have hsum : ∀ (t : Finset ι), (∀ i ∈ t, MDifferentiableAt planeModel 𝓘(ℝ,V) (f i) p) →
      surfaceDifferential (∑ i ∈ t, f i) p = ∑ i ∈ t, surfaceDifferential (f i) p := fun t => by
    induction t using Finset.cons_induction with
    | empty =>
      intro _
      simp only [Finset.sum_empty, surfaceDifferential]
      have : mfderiv planeModel 𝓘(ℝ,V) (0 : M → V) p = 0 := mfderiv_const
      rw [this]; ext v; rfl
    | cons a t ha ih =>
      intro ht
      rw [Finset.sum_cons, Finset.sum_cons]
      have ha' := ht a (Finset.mem_cons_self a t)
      have ht' : ∀ i ∈ t, MDifferentiableAt planeModel 𝓘(ℝ,V) (f i) p :=
        fun i hi => ht i (Finset.mem_cons_of_mem hi)
      have hst : MDifferentiableAt planeModel 𝓘(ℝ,V) (∑ i ∈ t, f i) p := by
        clear ih ha' ha ht
        induction t using Finset.cons_induction with
        | empty =>
          rw [Finset.sum_empty]
          exact mdifferentiableAt_const (I := planeModel) (I' := 𝓘(ℝ,V)) (c := (0 : V))
        | cons b u hb ihu =>
          rw [Finset.sum_cons]
          exact (ht' b (Finset.mem_cons_self b u)).add (ihu (fun i hi => ht' i (Finset.mem_cons_of_mem hi)))
      have hadd : surfaceDifferential (f a + ∑ i ∈ t, f i) p =
          surfaceDifferential (f a) p + surfaceDifferential (∑ i ∈ t, f i) p := by
        unfold surfaceDifferential
        rw [(ha'.hasMFDerivAt.add hst.hasMFDerivAt).mfderiv]
      exact hadd.trans (congrArg _ (ih ht'))
  exact hsum s hf
lemma inducedForm_finite_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → M → V) {p : M}
    (hf : ∀ i, MDifferentiableAt planeModel 𝓘(ℝ,V) (f i) p)
    (v w : TangentSpace planeModel p) :
    inducedForm (∑ i, f i) p v w = (∑ i, inducedForm (f i) p v w) +
      ∑ i, ∑ j ∈ Finset.univ.erase i,
        inner ℝ (surfaceDifferential (f i) p v)
          (surfaceDifferential (f j) p w) := by
  unfold inducedForm
  rw [mfderiv_finite_sum Finset.univ f (fun i _ => hf i)]
  simp only [sum_apply]
  rw [sum_inner]
  simp_rw [inner_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact (add_comm _ _).trans (Finset.sum_erase_add _ _ (Finset.mem_univ i)) |>.symm
lemma linearMetricForm_finite_sum {ι : Type*} [Fintype ι]
    (F : M → V) (f : ι → M → V) {p : M}
    (hf : ∀ i, MDifferentiableAt planeModel 𝓘(ℝ,V) (f i) p)
    (v w : TangentSpace planeModel p) :
    linearMetricForm F (∑ i, f i) p v w = ∑ i, linearMetricForm F (f i) p v w := by
  unfold linearMetricForm
  rw [mfderiv_finite_sum Finset.univ f (fun i _ => hf i)]
  simp only [sum_apply,inner_sum,sum_inner,Finset.sum_add_distrib]
lemma inducedForm_free_forced {F U V' : M → V} {p : M}
    (hF : MDifferentiableAt planeModel 𝓘(ℝ,V) F p)
    (hU : MDifferentiableAt planeModel 𝓘(ℝ,V) U p)
    (hV : MDifferentiableAt planeModel 𝓘(ℝ,V) V' p)
    (v w : TangentSpace planeModel p) (T : ℝ) :
    inducedForm (F+(U+V')) p v w - inducedForm F p v w - T =
      linearMetricForm F U p v w + linearMetricForm F V' p v w +
      (inducedForm U p v w - T) + linearMetricForm U V' p v w +
      inducedForm V' p v w := by
  unfold inducedForm linearMetricForm
  rw [surfaceDifferential_add hF (hU.add hV), surfaceDifferential_add hU hV]
  simp only [add_apply,inner_add_left,inner_add_right]
  ring
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold BigOperators
namespace ClosedSurfaceR4
open FiniteOrderSmoothing JetPolynomial
lemma surfaceDifferential_zero_off_support
    {M V : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (F : M → V) {p : M}
    (hp : p ∉ tsupport F) : surfaceDifferential F p = 0 := by
  have he : F =ᶠ[𝓝 p] (fun _ => (0 : V)) := notMem_tsupport_iff_eventuallyEq.mp hp
  unfold surfaceDifferential
  rw [he.mfderiv_eq, mfderiv_const]
  ext v; rfl
lemma euclidean_metric_coordinate_value (f : SmallModes.Base → Space)
    {y : SmallModes.Base} (hf : DifferentiableAt ℝ f y) (v w : SmallModes.Base) :
    PhaseMean.evaluate (RealModes.realMetricTensor (spaceCoordinates ∘ f) y) v w =
      inner ℝ (fderiv ℝ f y v) (fderiv ℝ f y w) := by
  rw [RealModes.evaluate_realMetricTensor]
  simp only [RealModes.realMetric, SmallModes.coordDeriv]
  rw [(spaceCoordinates.hasFDerivAt.comp y hf.hasFDerivAt).fderiv]
  exact spaceCoordinates_dot _ _
namespace FiniteOrderSmoothing.SmoothingAtlas
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
variable (A : SmoothingAtlas M)
lemma restore_plane_metric_on_source (i : A.centers) (f : SmallModes.Base → Space)
    (hf : tsupport f ⊆ (Perturbation.modeSupport (A.chartWeightCompact i) : Set SmallModes.Base))
    {p : M} (hp : p ∈ (chart (i : M)).source)
    (hd : DifferentiableAt ℝ f (planeCoordinateIsometry (chart (i : M) p)))
    (v w : TangentSpace planeModel p) :
    inducedForm (restore (i : M) (A.outer i) (f ∘ planeCoordinateIsometry)) p v w =
      PhaseMean.evaluate
        (RealModes.realMetricTensor (spaceCoordinates ∘ f)
          (planeCoordinateIsometry (chart (i : M) p)))
        (planeCoordinateIsometry (surfaceDifferential (chart (i : M)) p v))
        (planeCoordinateIsometry (surfaceDifferential (chart (i : M)) p w)) := by
  rw [euclidean_metric_coordinate_value f hd]
  unfold inducedForm
  have he := A.restore_plane_mfderiv i f hf hp hd
  change surfaceDifferential (restore (i : M) (A.outer i) (f ∘ planeCoordinateIsometry)) p = _ at he
  rw [he]
  rfl
lemma restore_plane_metric_off_support (i : A.centers) (f : SmallModes.Base → Space)
    (hf : tsupport f ⊆ (Perturbation.modeSupport (A.chartWeightCompact i) : Set SmallModes.Base))
    {p : M} (hp : p ∉ tsupport (A.weight i)) (v w : TangentSpace planeModel p) :
    inducedForm (restore (i : M) (A.outer i) (f ∘ planeCoordinateIsometry)) p v w = 0 := by
  have hzero := surfaceDifferential_zero_off_support
    (restore (i : M) (A.outer i) (f ∘ planeCoordinateIsometry))
    (fun h => hp (A.restore_plane_tsupport i f hf h))
  simp only [inducedForm,hzero,zero_apply,inner_zero_right]
end FiniteOrderSmoothing.SmoothingAtlas
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance metricTensorFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance metricTensorFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
local instance metricTangentNormed (p : M) : NormedAddCommGroup (TangentSpace planeModel p) :=
  inferInstanceAs (NormedAddCommGroup Plane)
local instance metricTangentSpace (p : M) : NormedSpace ℝ (TangentSpace planeModel p) :=
  inferInstanceAs (NormedSpace ℝ Plane)
local instance metricTensorDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance metricTensorDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance metricTensorSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance metricTensorSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
public def metricPairTensor (F U : M → Space) (p : M) : CovariantTwoTensor p :=
  (innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ).bilinearComp
    (E' := TangentSpace planeModel p) (F' := TangentSpace planeModel p)
    (σ₁' := RingHom.id ℝ) (σ₂' := RingHom.id ℝ)
    (σ₁₃' := RingHom.id ℝ) (σ₂₃' := RingHom.id ℝ)
    (surfaceDifferential F p) (surfaceDifferential U p)
public def inducedTensor (F : M → Space) (p : M) : CovariantTwoTensor p := metricPairTensor F F p
public def linearMetricTensor (F U : M → Space) (p : M) : CovariantTwoTensor p :=
  metricPairTensor F U p + metricPairTensor U F p
lemma metricPairTensor_apply (F U : M → Space) (p : M) (v w : TangentSpace planeModel p) :
    metricPairTensor F U p v w = inner ℝ (surfaceDifferential F p v) (surfaceDifferential U p w) := rfl
lemma inducedTensor_apply (F : M → Space) (p : M) (v w : TangentSpace planeModel p) :
    inducedTensor F p v w = inducedForm F p v w := rfl
lemma linearMetricTensor_apply (F U : M → Space) (p : M) (v w : TangentSpace planeModel p) :
    linearMetricTensor F U p v w = linearMetricForm F U p v w := rfl
lemma inducedTensor_symmetric (F : M → Space) (p : M) (v w : TangentSpace planeModel p) :
    inducedTensor F p v w = inducedTensor F p w v := by
  change inner ℝ (surfaceDifferential F p v) (surfaceDifferential F p w) =
    inner ℝ (surfaceDifferential F p w) (surfaceDifferential F p v)
  exact real_inner_comm _ _
lemma inducedTensor_add {F U : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hU : ContMDiff planeModel spaceModel ∞ U) :
    inducedTensor (F+U) = inducedTensor F + linearMetricTensor F U + inducedTensor U := by
  funext p
  ext v w
  have h := inducedForm_add ((hF p).mdifferentiableAt (by simp))
    ((hU p).mdifferentiableAt (by simp)) v w
  change inducedForm (F+U) p v w = inducedForm F p v w +
    linearMetricForm F U p v w + inducedForm U p v w
  linarith
lemma inducedTensor_finite_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → M → Space) (hf : ∀ i, ContMDiff planeModel spaceModel ∞ (f i)) :
    inducedTensor (∑ i, f i) = (fun p => ∑ i, inducedTensor (f i) p) +
      (fun p => ∑ i, ∑ j ∈ Finset.univ.erase i, metricPairTensor (f i) (f j) p) := by
  funext p
  ext v w
  simpa only [Pi.add_apply,add_apply,sum_apply,inducedTensor_apply,metricPairTensor_apply] using
    inducedForm_finite_sum f (fun i => ((hf i) p).mdifferentiableAt (by simp)) v w
lemma metricPairTensor_zero_off_left (F U : M → Space) {p : M} (hp : p ∉ tsupport F) :
    metricPairTensor F U p = 0 := by
  unfold metricPairTensor
  rw [surfaceDifferential_zero_off_support F hp]
  exact ContinuousLinearMap.bilinearComp_zero_left
lemma metricPairTensor_zero_off_right (F U : M → Space) {p : M} (hp : p ∉ tsupport U) :
    metricPairTensor F U p = 0 := by
  unfold metricPairTensor
  rw [surfaceDifferential_zero_off_support U hp]
  exact ContinuousLinearMap.bilinearComp_zero_right
lemma metricPairTensor_zero_off_intersection (F U : M → Space) {p : M}
    (hp : p ∉ tsupport F ∩ tsupport U) : metricPairTensor F U p = 0 := by
  by_cases hF : p ∈ tsupport F
  · exact metricPairTensor_zero_off_right F U (fun hU => hp ⟨hF,hU⟩)
  · exact metricPairTensor_zero_off_left F U hF
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation
local instance restoredMetricFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance restoredMetricFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance restoredMetricDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance restoredMetricDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance restoredMetricSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance restoredMetricSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma plane_chart_differential (i : A.centers) {p : M} (hp : p ∈ (chart (i : M)).source) :
    planeCoordinateIsometry.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (surfaceDifferential (chart (i : M)) p) =
      planeCoordinates.toContinuousLinearMap.comp
        ((trivializationAt Plane (TangentSpace planeModel) (i : M)).continuousLinearMapAt ℝ p) := by
  have hc := ((chart_smooth (i : M)) p hp).contMDiffAt
    ((chart (i : M)).open_source.mem_nhds hp)
  have he : (planeCoordinateIsometry : JetPolynomial.Base → SmallModes.Base) ∘ chart (i : M) =
      coordinateChart (i : M) := by
    funext x
    rfl
  have hd := mfderiv_comp p
    ((planeCoordinateIsometry.contDiff (n := (∞ : ℕ∞ω))).contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (hc.mdifferentiableAt (by simp))
  rw [he, mfderiv_eq_fderiv] at hd
  change surfaceDifferential (coordinateChart (i : M)) p =
    (fderiv ℝ planeCoordinateIsometry (chart (i : M) p)).comp
      (surfaceDifferential (chart (i : M)) p) at hd
  have hi : fderiv ℝ (planeCoordinateIsometry : JetPolynomial.Base → SmallModes.Base)
      (chart (i : M) p) = planeCoordinateIsometry.toContinuousLinearEquiv.toContinuousLinearMap :=
    planeCoordinateIsometry.toContinuousLinearEquiv.hasFDerivAt.fderiv
  rw [hi] at hd
  exact hd.symm.trans (A.coordinateChart_tangentCoordinates i hp)
lemma restored_metric_tensor (i : A.centers) (f : SmallModes.Base → Space)
    (hf : ContDiff ℝ ∞ f)
    (hsp : tsupport f ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    inducedTensor (restore (i : M) (A.outer i) (f ∘ planeCoordinateIsometry)) =
      A.bundleRestore A.tensorTriv i (fun y =>
        fiberFromThree (RealModes.realMetricTensor (spaceCoordinates ∘ f) (planeCoordinateIsometry y))) := by
  funext p
  ext v w
  by_cases hp : p ∈ (chart (i : M)).source
  · rw [inducedTensor_apply, A.restore_plane_metric_on_source i f hsp hp
      (hf.differentiable (by simp) _), A.tensorRestore_apply i _ hp,
      fiberFromThree_apply]
    have hd := A.plane_chart_differential i hp
    have hv := congrArg (fun L => L v) hd
    have hw := congrArg (fun L => L w) hd
    change planeCoordinateIsometry (surfaceDifferential (chart (i : M)) p v) = _ at hv
    change planeCoordinateIsometry (surfaceDifferential (chart (i : M)) p w) = _ at hw
    simp only [ContinuousLinearMap.comp_apply] at hv hw
    rw [hv,hw]
    by_cases hs : p ∈ tsupport (A.weight i)
    · rw [A.outer_one i p hs,one_mul]
      rfl
    · have hn : planeCoordinateIsometry (chart (i : M) p) ∉ tsupport f := by
        intro hh
        exact hs (A.mem_weight_support_of_plane i hp (hsp hh))
      simp only [euclidean_metric_coordinate_value f (hf.differentiable (by simp) _),
        fderiv_of_notMem_tsupport ℝ hn,zero_apply,inner_zero_right,mul_zero]
  · have hs : p ∉ tsupport (A.weight i) := fun h => hp (A.weight_support i h)
    rw [inducedTensor_apply, A.restore_plane_metric_off_support i f hsp hs]
    have ho : A.outer i p = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hp (A.outer_support i h))
    simp only [bundleRestore,ho,zero_smul,zero_apply]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation
local instance atlasMetricFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance atlasMetricFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance atlasMetricDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance atlasMetricDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance atlasMetricSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance atlasMetricSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def atlasMetricCross (f : A.centers → SmallModes.Base → Space) : ∀ p : M, CovariantTwoTensor p := by
  classical
  exact fun p => ∑ i : A.centers, ∑ j ∈ Finset.univ.erase i,
    metricPairTensor (restore (i : M) (A.outer i) (f i ∘ planeCoordinateIsometry))
      (restore (j : M) (A.outer j) (f j ∘ planeCoordinateIsometry)) p
theorem vectorPlaneRestore_metric (f : A.centers → SmallModes.Base → Space)
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hsp : ∀ i, tsupport (f i) ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    inducedTensor (A.vectorPlaneRestore f) =
      A.tensorPlaneRestore (fun i => RealModes.realMetricTensor (spaceCoordinates ∘ f i)) +
        A.atlasMetricCross f := by
  classical
  unfold vectorPlaneRestore
  rw [inducedTensor_finite_sum (fun i : A.centers =>
    restore (i : M) (A.outer i) (f i ∘ planeCoordinateIsometry)) (fun i => restore_smooth (i : M)
    (A.outer_smooth i) (A.outer_support i) ((hf i).comp planeCoordinateIsometry.contDiff))]
  apply congrArg₂ (·+·) _ rfl
  funext p
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (A.restored_metric_tensor i (f i) (hf i) (hsp i)) p
omit [CompactSpace M] in
lemma euclidean_vectorPlaneRestore (f : A.centers → SmallModes.Base → RealModes.RVec 4) :
    spaceCoordinates.symm ∘ A.vectorPlaneRestore f =
      A.vectorPlaneRestore (fun i => spaceCoordinates.symm ∘ f i) := by
  funext p
  simp only [vectorPlaneRestore,Function.comp_apply,Finset.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : p ∈ (chart (i : M)).source
  · simp only [restore,indicator_of_mem hp,Function.comp_apply,map_smul]
  · simp only [restore,indicator_of_notMem hp,map_zero]
theorem euclidean_vectorPlaneRestore_metric
    (f : A.centers → SmallModes.Base → RealModes.RVec 4)
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hsp : ∀ i, tsupport (f i) ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    inducedTensor (spaceCoordinates.symm ∘ A.vectorPlaneRestore f) =
      A.tensorPlaneRestore (fun i => RealModes.realMetricTensor (f i)) +
        A.atlasMetricCross (fun i => spaceCoordinates.symm ∘ f i) := by
  rw [A.euclidean_vectorPlaneRestore]
  have hh := A.vectorPlaneRestore_metric (fun i => spaceCoordinates.symm ∘ f i)
    (fun i => spaceCoordinates.symm.contDiff.comp (hf i))
    (fun i => (tsupport_comp_subset (g := spaceCoordinates.symm) (map_zero _) (f i)).trans (hsp i))
  have he (i : A.centers) : spaceCoordinates ∘ (spaceCoordinates.symm ∘ f i) = f i := by
    funext x
    simp only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply]
  simpa only [he] using hh
lemma atlasMetricCross_pair_zero (f : A.centers → SmallModes.Base → Space)
    (hsp : ∀ i, tsupport (f i) ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base))
    (i j : A.centers) {p : M} (hp : p ∉ tsupport (A.weight i) ∩ tsupport (A.weight j)) :
    metricPairTensor (restore (i : M) (A.outer i) (f i ∘ planeCoordinateIsometry))
      (restore (j : M) (A.outer j) (f j ∘ planeCoordinateIsometry)) p = 0 := by
  apply metricPairTensor_zero_off_intersection
  intro h
  exact hp ⟨A.restore_plane_tsupport i (f i) (hsp i) h.1,
    A.restore_plane_tsupport j (f j) (hsp j) h.2⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma iteratedFDeriv_eq_on_tsupport {χ : E → ℝ} (hχ : Continuous χ)
    {U : Set E} (hU : IsOpen U) (hK : tsupport χ ⊆ U)
    {f g : E → F} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (he : EqOn f g (tsupport χ)) (m : ℕ) :
    EqOn (iteratedFDeriv ℝ m f) (iteratedFDeriv ℝ m g) (tsupport χ) := by
  have hfc : ContinuousOn (iteratedFDeriv ℝ m f) U := by
    apply (hf.continuousOn_iteratedFDerivWithin (WithTop.coe_le_coe.mpr le_top) hU.uniqueDiffOn).congr
    intro x hx
    exact (iteratedFDerivWithin_of_isOpen m hU hx).symm
  have hgc : ContinuousOn (iteratedFDeriv ℝ m g) U := by
    apply (hg.continuousOn_iteratedFDerivWithin (WithTop.coe_le_coe.mpr le_top) hU.uniqueDiffOn).congr
    intro x hx
    exact (iteratedFDerivWithin_of_isOpen m hU hx).symm
  have ho : EqOn (iteratedFDeriv ℝ m f) (iteratedFDeriv ℝ m g) (Function.support χ) := by
    intro x hx
    have hh : f =ᶠ[𝓝 x] g := by
      filter_upwards [hχ.isOpen_support.mem_nhds hx] with y hy
      exact he (subset_tsupport χ hy)
    exact (hh.iteratedFDeriv ℝ m).self_of_nhds
  exact ho.of_subset_closure (hfc.mono hK) (hgc.mono hK) subset_closure Subset.rfl
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial
variable {M V : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma chartWeight_tsupport (i : A.centers) :
    tsupport (A.chartWeight i) = (A.chartWeightCompact i : Set JetPolynomial.Base) := by
  apply Subset.antisymm (A.supportedChartWeight i).tsupport_subset
  rintro x ⟨p,hp,rfl⟩
  have hc : ContinuousAt (chart (i : M)) p :=
    ((chart (i : M)).continuousOn p (A.weight_support i hp)).continuousAt
      ((chart (i : M)).open_source.mem_nhds (A.weight_support i hp))
  have hh := mem_closure_image hc hp
  apply closure_mono _ hh
  rintro y ⟨q,hq,rfl⟩
  change A.weight i q ≠ 0 at hq
  have hs := A.weight_support i (subset_tsupport (A.weight i) hq)
  change A.chartWeight i (chart (i : M) q) ≠ 0
  simpa only [chartWeight,indicator_of_mem ((chart (i : M)).map_source hs),
    (chart (i : M)).left_inv hs] using hq
public def vectorChartRead (i : A.centers) (F : M → V) : JetPolynomial.Base → V :=
  localize (i : M) (A.outer i) F
public def vectorPlaneRead (i : A.centers) (F : M → V) : SmallModes.Base → V :=
  A.vectorChartRead i F ∘ planeCoordinateIsometry.symm
lemma vectorChartRead_smooth (i : A.centers) {F : M → V}
    (hF : ContMDiff planeModel 𝓘(ℝ,V) ∞ F) : ContDiff ℝ ∞ (A.vectorChartRead i F) :=
  localize_smooth (i : M) (A.outer_smooth i) (A.outer_support i) hF
lemma vectorPlaneRead_smooth (i : A.centers) {F : M → V}
    (hF : ContMDiff planeModel 𝓘(ℝ,V) ∞ F) : ContDiff ℝ ∞ (A.vectorPlaneRead i F) :=
  (A.vectorChartRead_smooth i hF).comp planeCoordinateIsometry.symm.contDiff
lemma vectorChartRead_on_support (i : A.centers) (F : M → V)
    {x : JetPolynomial.Base} (hx : x ∈ (A.chartWeightCompact i : Set JetPolynomial.Base)) :
    A.vectorChartRead i F x = F ((chart (i : M)).symm x) := by
  obtain ⟨p,hp,rfl⟩ := hx
  rw [vectorChartRead,localize_chart _ _ _ (A.weight_support i hp), A.outer_one i p hp,
    (chart (i : M)).left_inv (A.weight_support i hp),one_pow,one_smul]
lemma vectorChartRead_jets (i : A.centers) {F : M → V}
    (hF : ContMDiff planeModel 𝓘(ℝ,V) ∞ F) (m : ℕ)
    {x : JetPolynomial.Base} (hx : x ∈ (A.chartWeightCompact i : Set JetPolynomial.Base)) :
    iteratedFDeriv ℝ m (A.vectorChartRead i F) x =
      iteratedFDeriv ℝ m (F ∘ (chart (i : M)).symm) x := by
  have hk : tsupport (A.chartWeight i) ⊆ (chart (i : M)).target := by
    rw [A.chartWeight_tsupport]
    rintro y ⟨p,hp,rfl⟩
    exact (chart (i : M)).map_source (A.weight_support i hp)
  have hg : ContDiffOn ℝ ∞ (F ∘ (chart (i : M)).symm) (chart (i : M)).target :=
    (hF.comp_contMDiffOn (chart_symm_smooth (i : M))).contDiffOn
  apply iteratedFDeriv_eq_on_tsupport (A.chartWeight_smooth i).continuous
    (chart (i : M)).open_target hk (A.vectorChartRead_smooth i hF).contDiffOn hg
    (fun y hy => A.vectorChartRead_on_support i F (A.chartWeight_tsupport i ▸ hy)) m
  rwa [A.chartWeight_tsupport]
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
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma localize_outer_restore (i j : A.centers) (f : JetPolynomial.Base → V) :
    localize (i : M) (A.outer i) (restore (j : M) (A.outer j) f) =
      fun x => localize (i : M) (A.outer i) (A.outer j) x •
        f (transition (i : M) (j : M) x) := by
  funext x
  by_cases hi : x ∈ (chart (i : M)).target
  · by_cases hj : (chart (i : M)).symm x ∈ (chart (j : M)).source
    · simp only [localize,restore,indicator_of_mem hi,indicator_of_mem hj]
      rw [smul_smul]
      rfl
    · have hz : A.outer j ((chart (i : M)).symm x) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hj (A.outer_support j h))
      simp only [localize,restore,indicator_of_mem hi,indicator_of_notMem hj,hz,smul_zero,zero_smul]
  · simp only [localize,indicator_of_notMem hi,zero_smul]
lemma localize_outer_restore_bound (i j : A.centers) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : JetPolynomial.Base → V) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContDiff ℝ ∞ f →
      WeightedEstimates.WeightedBound univ s m C f →
      WeightedEstimates.WeightedBound univ s m (D*C)
        (localize (i : M) (A.outer i) (restore (j : M) (A.outer j) f)) := by
  let K := (chart (i : M)) '' (tsupport (A.outer i) ∩ tsupport (A.outer j))
  have hK : IsCompact K :=
    ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact.image_of_continuousOn
      ((chart (i : M)).continuousOn.mono (fun _ h => A.outer_support i h.1))
  have hKO : K ⊆ (transition (i : M) (j : M)).source := by
    rintro x ⟨p,hp,rfl⟩
    refine ⟨(chart (i : M)).map_source (A.outer_support i hp.1),?_⟩
    change (chart (i : M)).symm (chart (i : M) p) ∈ (chart (j : M)).source
    rw [(chart (i : M)).left_inv (A.outer_support i hp.1)]
    exact A.outer_support j hp.2
  obtain ⟨D,hD,hd⟩ := compact_localized_composition_bound (V := V)
    (transition (i : M) (j : M)).open_source hK hKO
    (localize_smooth (i : M) (A.outer_smooth i) (A.outer_support i) (A.outer_smooth j))
    (localize_tsupport_inter (i : M) (A.outer_support i) (A.outer j))
    (transition_smooth (i : M) (j : M)) m
  refine ⟨D,hD,?_⟩
  intro f s C hs hs1 hC hf hb
  rw [A.localize_outer_restore]
  exact hd f s C hs hs1 hC hf hb
theorem vectorChartRead_bound (i : A.centers) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (F : M → V) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContMDiff planeModel 𝓘(ℝ,V) ∞ F →
      A.WeightedBound s m C F →
      WeightedEstimates.WeightedBound univ s m (D*C) (A.vectorChartRead i F) := by
  classical
  choose D hD hd using fun j : A.centers => A.localize_outer_restore_bound (V := V) i j m
  refine ⟨∑ j : A.centers, D j,Finset.sum_nonneg (fun j _ => hD j),?_⟩
  intro F s C hs hs1 hC hF hb
  have he : A.vectorChartRead i F = fun x => ∑ j : A.centers,
      localize (i : M) (A.outer i)
        (restore (j : M) (A.outer j) (localize (j : M) (A.weight j) F)) x := by
    unfold vectorChartRead
    conv_lhs => rw [← A.sum_restore_localize F]
    exact localize_sum Finset.univ _ _ _
  rw [he,Finset.sum_mul]
  apply WeightedEstimates.WeightedBound.finset_sum uniqueDiffOn_univ hs.le
  · intro j _
    exact (localize_smooth (i : M) (A.outer_smooth i) (A.outer_support i)
      (restore_smooth (j : M) (A.outer_smooth j) (A.outer_support j)
        (localize_smooth (j : M) (A.weight_smooth j) (A.weight_support j) hF))).contDiffOn
  · intro j _
    exact hd j _ s C hs hs1 hC
      (localize_smooth (j : M) (A.weight_smooth j) (A.weight_support j) hF) (hb j)
theorem vectorPlaneRead_bound (i : A.centers) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (F : M → V) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContMDiff planeModel 𝓘(ℝ,V) ∞ F →
      A.WeightedBound s m C F →
      WeightedEstimates.WeightedBound univ s m (D*C) (A.vectorPlaneRead i F) := by
  obtain ⟨D,hD,hd⟩ := A.vectorChartRead_bound (V := V) i m
  refine ⟨D,hD,?_⟩
  intro F s C hs hs1 hC hF hb
  exact weightedBound_comp_isometry planeCoordinateIsometry.symm
    (A.vectorChartRead_smooth i hF) (hd F s C hs hs1 hC hF hb)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial
variable {M V : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma vectorChartRead_fderiv (i : A.centers) {F : M → V}
    (hF : ContMDiff planeModel 𝓘(ℝ,V) ∞ F)
    {x : JetPolynomial.Base} (hx : x ∈ (A.chartWeightCompact i : Set JetPolynomial.Base)) :
    fderiv ℝ (A.vectorChartRead i F) x = fderiv ℝ (F ∘ (chart (i : M)).symm) x := by
  ext v
  have hh := congrArg (fun T => T (fun _ : Fin 1 => v)) (A.vectorChartRead_jets i hF 1 hx)
  simpa only [iteratedFDeriv_one_apply] using hh
lemma vectorChartRead_differential (i : A.centers) {F : M → V}
    (hF : ContMDiff planeModel 𝓘(ℝ,V) ∞ F) {p : M} (hp : p ∈ tsupport (A.weight i)) :
    surfaceDifferential F p = (fderiv ℝ (A.vectorChartRead i F) (chart (i : M) p)).comp
      (surfaceDifferential (chart (i : M)) p) := by
  have hs := A.weight_support i hp
  have hx := (chart (i : M)).map_source hs
  have hc := ((chart_smooth (i : M)) p hs).contMDiffAt
    ((chart (i : M)).open_source.mem_nhds hs)
  have hi : DifferentiableAt ℝ (F ∘ (chart (i : M)).symm) (chart (i : M) p) :=
    (((hF.comp_contMDiffOn (chart_symm_smooth (i : M))).contDiffOn).contDiffAt
      ((chart (i : M)).open_target.mem_nhds hx)).differentiableAt (by simp)
  rw [A.vectorChartRead_fderiv i hF ⟨p,hp,rfl⟩]
  have he : F =ᶠ[𝓝 p] (F ∘ (chart (i : M)).symm) ∘ chart (i : M) := by
    filter_upwards [(chart (i : M)).open_source.mem_nhds hs] with q hq
    simp only [Function.comp_apply,(chart (i : M)).left_inv hq]
  unfold surfaceDifferential
  rw [he.mfderiv_eq]
  change surfaceDifferential ((F ∘ (chart (i : M)).symm) ∘ chart (i : M)) p = _
  have hm := mfderiv_comp p hi.mdifferentiableAt (hc.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hm
  exact hm
lemma vectorPlaneRead_chain (i : A.centers) {F : M → V}
    (hF : ContMDiff planeModel 𝓘(ℝ,V) ∞ F) (x : JetPolynomial.Base) :
    (fderiv ℝ (A.vectorPlaneRead i F) (planeCoordinateIsometry x)).comp
      planeCoordinateIsometry.toContinuousLinearEquiv.toContinuousLinearMap =
        fderiv ℝ (A.vectorChartRead i F) x := by
  have hh := (((A.vectorChartRead_smooth i hF).differentiable (by simp)
    (planeCoordinateIsometry.symm (planeCoordinateIsometry x))).hasFDerivAt.comp (planeCoordinateIsometry x)
      planeCoordinateIsometry.symm.toContinuousLinearEquiv.hasFDerivAt).fderiv
  simp only [LinearIsometryEquiv.symm_apply_apply] at hh
  change fderiv ℝ (A.vectorPlaneRead i F) (planeCoordinateIsometry x) = _ at hh
  rw [hh]
  ext v
  simp only [ContinuousLinearMap.comp_apply,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.symm_apply_apply]
lemma vectorPlaneRead_differential (i : A.centers) {F : M → V}
    (hF : ContMDiff planeModel 𝓘(ℝ,V) ∞ F) {p : M} (hp : p ∈ tsupport (A.weight i)) :
    surfaceDifferential F p =
      (fderiv ℝ (A.vectorPlaneRead i F) (planeCoordinateIsometry (chart (i : M) p))).comp
        (planeCoordinateIsometry.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (surfaceDifferential (chart (i : M)) p)) := by
  rw [← ContinuousLinearMap.comp_assoc,A.vectorPlaneRead_chain i hF]
  exact A.vectorChartRead_differential i hF hp
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4
lemma euclidean_linearized_coordinate_value (F U : SmallModes.Base → Space)
    {y : SmallModes.Base} (hF : DifferentiableAt ℝ F y) (hU : DifferentiableAt ℝ U y)
    (v w : SmallModes.Base) :
    PhaseMean.evaluate (RealModes.realLinearizedTensor (spaceCoordinates ∘ F) (spaceCoordinates ∘ U) y) v w =
      inner ℝ (fderiv ℝ F y v) (fderiv ℝ U y w) +
        inner ℝ (fderiv ℝ U y v) (fderiv ℝ F y w) := by
  rw [RealModes.evaluate_realLinearizedTensor]
  simp only [RealModes.realLinearized,SmallModes.coordDeriv]
  rw [(spaceCoordinates.hasFDerivAt.comp y hF.hasFDerivAt).fderiv,
    (spaceCoordinates.hasFDerivAt.comp y hU.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  change spaceCoordinates (fderiv ℝ F y v) ⬝ᵥ spaceCoordinates (fderiv ℝ U y w) +
    spaceCoordinates (fderiv ℝ F y w) ⬝ᵥ spaceCoordinates (fderiv ℝ U y v) = _
  rw [spaceCoordinates_dot,spaceCoordinates_dot]
  congr 1
  exact real_inner_comm _ _
namespace FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation
local instance restoredLinearFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance restoredLinearFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance restoredLinearDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance restoredLinearDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance restoredLinearSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance restoredLinearSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem restored_linearized_metric (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (f : SmallModes.Base → Space)
    (hf : ContDiff ℝ ∞ f)
    (hsp : tsupport f ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    linearMetricTensor F (restore (i : M) (A.outer i) (f ∘ planeCoordinateIsometry)) =
      A.bundleRestore A.tensorTriv i (fun y => fiberFromThree
        (RealModes.realLinearizedTensor (spaceCoordinates ∘ A.vectorPlaneRead i F)
          (spaceCoordinates ∘ f) (planeCoordinateIsometry y))) := by
  funext p
  ext v w
  by_cases hp : p ∈ (chart (i : M)).source
  · rw [linearMetricTensor_apply,A.tensorRestore_apply i _ hp,fiberFromThree_apply]
    have hd := A.plane_chart_differential i hp
    have hv := congrArg (fun L => L v) hd
    have hw := congrArg (fun L => L w) hd
    change planeCoordinateIsometry (surfaceDifferential (chart (i : M)) p v) = _ at hv
    change planeCoordinateIsometry (surfaceDifferential (chart (i : M)) p w) = _ at hw
    simp only [ContinuousLinearMap.comp_apply] at hv hw
    change planeCoordinateIsometry.toContinuousLinearEquiv.toContinuousLinearMap
      (surfaceDifferential (chart (i : M)) p v) = _ at hv
    change planeCoordinateIsometry.toContinuousLinearEquiv.toContinuousLinearMap
      (surfaceDifferential (chart (i : M)) p w) = _ at hw
    rw [euclidean_linearized_coordinate_value _ _
      ((A.vectorPlaneRead_smooth i hF).differentiable (by simp) _) (hf.differentiable (by simp) _)]
    have hu := A.restore_plane_mfderiv i f hsp hp (hf.differentiable (by simp) _)
    change surfaceDifferential (restore (i : M) (A.outer i) (f ∘ planeCoordinateIsometry)) p =
      (fderiv ℝ f (planeCoordinateIsometry (chart (i : M) p))).comp
        (planeCoordinateIsometry.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (surfaceDifferential (chart (i : M)) p)) at hu
    unfold linearMetricForm
    rw [hu]
    by_cases hs : p ∈ tsupport (A.weight i)
    · rw [A.vectorPlaneRead_differential i hF hs,A.outer_one i p hs,one_mul]
      simp only [ContinuousLinearMap.comp_apply,hv,hw]
      rfl
    · have hn : planeCoordinateIsometry (chart (i : M) p) ∉ tsupport f := by
        intro hh
        exact hs (A.mem_weight_support_of_plane i hp (hsp hh))
      rw [fderiv_of_notMem_tsupport ℝ hn]
      simp only [ContinuousLinearMap.zero_comp,zero_apply,inner_zero_left,inner_zero_right,add_zero,mul_zero]
  · have hs : p ∉ tsupport (A.weight i) := fun h => hp (A.weight_support i h)
    have hu := surfaceDifferential_zero_off_support
      (restore (i : M) (A.outer i) (f ∘ planeCoordinateIsometry))
      (fun h => hs (A.restore_plane_tsupport i f hsp h))
    have ho : A.outer i p = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hp (A.outer_support i h))
    simp only [linearMetricTensor_apply,linearMetricForm,hu,zero_apply,inner_zero_left,
      inner_zero_right,add_zero,bundleRestore,ho,zero_smul]
end SmoothingAtlas
end FiniteOrderSmoothing
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance atlasLinearFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance atlasLinearFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance atlasLinearDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance atlasLinearDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance atlasLinearSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance atlasLinearSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
omit [IsManifold planeModel ∞ M] [CompactSpace M] in
lemma linearMetricTensor_finite_sum {ι : Type*} [Fintype ι]
    (F : M → Space) (f : ι → M → Space) (hf : ∀ i, ContMDiff planeModel spaceModel ∞ (f i)) :
    linearMetricTensor F (∑ i, f i) = fun p => ∑ i, linearMetricTensor F (f i) p := by
  funext p
  ext v w
  simpa only [sum_apply,linearMetricTensor_apply] using
    linearMetricForm_finite_sum F f (fun i => ((hf i) p).mdifferentiableAt (by simp)) v w
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem vectorPlaneRestore_linearized {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (f : A.centers → SmallModes.Base → Space) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hsp : ∀ i, tsupport (f i) ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    linearMetricTensor F (A.vectorPlaneRestore f) =
      A.tensorPlaneRestore (fun i => RealModes.realLinearizedTensor
        (spaceCoordinates ∘ A.vectorPlaneRead i F) (spaceCoordinates ∘ f i)) := by
  unfold vectorPlaneRestore
  rw [linearMetricTensor_finite_sum F
    (fun i : A.centers => restore (i : M) (A.outer i) (f i ∘ planeCoordinateIsometry))
    (fun i => restore_smooth (i : M) (A.outer_smooth i) (A.outer_support i)
      ((hf i).comp planeCoordinateIsometry.contDiff))]
  funext p
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (A.restored_linearized_metric i hF (f i) (hf i) (hsp i)) p
theorem euclidean_vectorPlaneRestore_linearized {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (f : A.centers → SmallModes.Base → RealModes.RVec 4) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hsp : ∀ i, tsupport (f i) ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    linearMetricTensor F (spaceCoordinates.symm ∘ A.vectorPlaneRestore f) =
      A.tensorPlaneRestore (fun i => RealModes.realLinearizedTensor
        (spaceCoordinates ∘ A.vectorPlaneRead i F) (f i)) := by
  rw [A.euclidean_vectorPlaneRestore]
  have hh := A.vectorPlaneRestore_linearized hF (fun i => spaceCoordinates.symm ∘ f i)
    (fun i => spaceCoordinates.symm.contDiff.comp (hf i))
    (fun i => (tsupport_comp_subset (g := spaceCoordinates.symm) (map_zero _) (f i)).trans (hsp i))
  have he (i : A.centers) : spaceCoordinates ∘ (spaceCoordinates.symm ∘ f i) = f i := by
    funext x
    simp only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply]
  simpa only [he] using hh
theorem global_linearized_residual_bound (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (F : M → Space), ContMDiff planeModel spaceModel ∞ F →
      ∀ (f : A.centers → SmallModes.Base → RealModes.RVec 4),
      (∀ i, ContDiff ℝ ∞ (f i)) →
      (∀ i, tsupport (f i) ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) →
      ∀ (T : A.centers → SmallModes.Base → Tensor), (∀ i, ContDiff ℝ ∞ (T i)) →
      ∀ s C : ℝ, 0 < s → s ≤ 1 → 0 ≤ C →
      (∀ i, WeightedEstimates.WeightedBound univ s m C
        (RealModes.realLinearizedTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) (f i) + T i)) →
      A.TensorWeightedBound s m (D*C)
        (linearMetricTensor F (spaceCoordinates.symm ∘ A.vectorPlaneRestore f) + A.tensorPlaneRestore T) := by
  obtain ⟨D,hD,hd⟩ := A.tensorPlaneRestore_bound m
  refine ⟨D,hD,?_⟩
  intro F hF f hf hsp T hT s C hs hs1 hC hb
  rw [A.euclidean_vectorPlaneRestore_linearized hF f hf hsp,← A.tensorPlaneRestore_add]
  apply hd _ s C hs hs1 hC _ hb
  intro i
  apply ContDiff.add _ (hT i)
  exact contDiffOn_univ.mp (RealModes.contDiffOn_realLinearizedTensor isOpen_univ
    (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hF)).contDiffOn (hf i).contDiffOn)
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
local instance metricReadFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance metricReadFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance metricReadDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance metricReadDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance metricReadSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance metricReadSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem metric_from_chart_reads {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) :
    A.tensorPlaneRestore (fun i y => (A.planeWeight i y)^2 •
      RealModes.realMetricTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) y) = inducedTensor F := by
  funext p
  have he (i : A.centers) :
      A.bundleRestore A.tensorTriv i (fun y =>
        fiberFromThree ((A.planeWeight i (planeCoordinateIsometry y))^2 •
          RealModes.realMetricTensor (spaceCoordinates ∘ A.vectorPlaneRead i F)
            (planeCoordinateIsometry y))) p = (A.weight i p)^2 • inducedTensor F p := by
    ext v w
    by_cases hp : p ∈ (chart (i : M)).source
    · rw [A.tensorRestore_apply i _ hp]
      have hwgt : A.planeWeight i (planeCoordinateIsometry (chart (i : M) p)) = A.weight i p := by
        simp only [planeWeight,Function.comp_apply,LinearIsometryEquiv.symm_apply_apply,
          chartWeight,indicator_of_mem ((chart (i : M)).map_source hp),
          (chart (i : M)).left_inv hp]
      rw [hwgt,map_smul]
      change A.outer i p * ((A.weight i p)^2 * _) = (A.weight i p)^2 * _
      by_cases hw : A.weight i p = 0
      · simp only [hw,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero]
      · have hsp := subset_tsupport (A.weight i) hw
        rw [A.outer_one i p hsp,one_mul]
        congr 1
        change fiberFromThree
          (RealModes.realMetricTensor (spaceCoordinates ∘ A.vectorPlaneRead i F)
            (planeCoordinateIsometry (chart (i : M) p)))
          ((trivializationAt Plane (TangentSpace planeModel) (i : M)).continuousLinearMapAt ℝ p v)
          ((trivializationAt Plane (TangentSpace planeModel) (i : M)).continuousLinearMapAt ℝ p w) =
          inducedForm F p v w
        rw [fiberFromThree_apply]
        have hd := A.vectorPlaneRead_differential i hF hsp
        rw [A.plane_chart_differential i hp] at hd
        have hv := congrArg (fun L => L v) hd
        have hw' := congrArg (fun L => L w) hd
        simp only [ContinuousLinearMap.comp_apply] at hv hw'
        rw [euclidean_metric_coordinate_value (A.vectorPlaneRead i F)
          ((A.vectorPlaneRead_smooth i hF).differentiable (by simp) _)]
        exact congrArg₂ (inner ℝ) hv.symm hw'.symm
    · have ho : A.outer i p = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hp (A.outer_support i h))
      have hw : A.weight i p = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hp (A.weight_support i h))
      simp only [bundleRestore,ho,hw,zero_pow (by decide : 2 ≠ 0),zero_smul,zero_apply]
  change (∑ i : A.centers, A.bundleRestore A.tensorTriv i _ p) = _
  simp_rw [he]
  rw [← Finset.sum_smul,A.partition,one_smul]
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
local instance linearReadFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance linearReadFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance linearReadDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance linearReadDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance linearReadSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance linearReadSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma vectorPlaneRead_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : A.centers) (F G : M → V) :
    A.vectorPlaneRead i (F+G) = A.vectorPlaneRead i F + A.vectorPlaneRead i G := by
  funext x
  by_cases hx : planeCoordinateIsometry.symm x ∈ (chart (i : M)).target <;>
    simp [vectorPlaneRead,vectorChartRead,localize,hx,smul_add]
theorem linearMetric_from_chart_reads {F G : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hG : ContMDiff planeModel spaceModel ∞ G) :
    A.tensorPlaneRestore (fun i y => (A.planeWeight i y)^2 •
      RealModes.realLinearizedTensor (spaceCoordinates ∘ A.vectorPlaneRead i F)
        (spaceCoordinates ∘ A.vectorPlaneRead i G) y) = linearMetricTensor F G := by
  have he := A.metric_from_chart_reads (hF.add hG)
  rw [inducedTensor_add hF hG] at he
  have hlocal : (fun i y => (A.planeWeight i y)^2 •
      RealModes.realMetricTensor (spaceCoordinates ∘ A.vectorPlaneRead i (F+G)) y) =
      (fun i y => (A.planeWeight i y)^2 •
        RealModes.realMetricTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) y) +
      (fun i y => (A.planeWeight i y)^2 •
        RealModes.realLinearizedTensor (spaceCoordinates ∘ A.vectorPlaneRead i F)
          (spaceCoordinates ∘ A.vectorPlaneRead i G) y) +
      (fun i y => (A.planeWeight i y)^2 •
        RealModes.realMetricTensor (spaceCoordinates ∘ A.vectorPlaneRead i G) y) := by
    funext i y
    rw [A.vectorPlaneRead_add]
    have hc : spaceCoordinates ∘ (A.vectorPlaneRead i F + A.vectorPlaneRead i G) =
        fun x => (spaceCoordinates ∘ A.vectorPlaneRead i F) x +
          (spaceCoordinates ∘ A.vectorPlaneRead i G) x := by
      funext x
      exact map_add spaceCoordinates _ _
    rw [hc,RealModes.realMetricTensor_add
      ((spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hF)).differentiable (by simp) y)
      ((spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hG)).differentiable (by simp) y)]
    simp only [smul_add,Pi.add_apply]
  rw [hlocal,A.tensorPlaneRestore_add,A.tensorPlaneRestore_add,
    A.metric_from_chart_reads hF,A.metric_from_chart_reads hG] at he
  exact add_left_cancel (add_right_cancel he)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
local instance cubicFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance cubicFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance cubicDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance cubicDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance cubicSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance cubicSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma planeWeight_square_bound (i : A.centers) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
      WeightedEstimates.WeightedBound univ s m C (fun x => (A.planeWeight i x)^2) := by
  let C := supportedWeightedSeminorm (modeSupport (A.chartWeightCompact i)) 1 m
    (A.supportedPlaneWeight i)
  have hC : 0 ≤ C := apply_nonneg _ _
  refine ⟨2^m*C*C,by positivity,?_⟩
  intro s hs hs1
  have hb : WeightedEstimates.WeightedBound univ s m C (A.planeWeight i) :=
    (weightedBound_of_supportedSeminorm 1 m (A.supportedPlaneWeight i)).shrink_scale hs.le hs1
  have hh := hb.mul_real uniqueDiffOn_univ hs.le hC hC
    (A.planeWeight_smooth i).contDiffOn (A.planeWeight_smooth i).contDiffOn hb
  simpa only [pow_two] using hh
theorem global_cubic_remainder_bound (m : ℕ) (A₀ B₀ : ℝ) (hA : 0 ≤ A₀) (hB : 0 ≤ B₀) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (τ δ : ℝ), 0 < τ → τ ≤ 1 → 0 ≤ δ → δ ≤ τ →
      ∀ (U V : M → Space), ContMDiff planeModel spaceModel ∞ U →
      ContMDiff planeModel spaceModel ∞ V →
      A.WeightedBound τ (m+1) (A₀*(δ*τ)) U →
      A.WeightedBound τ (m+1) (B₀*δ^2) V →
      A.TensorWeightedBound τ m (D*(δ^3/τ)) (linearMetricTensor U V + inducedTensor V) := by
  classical
  choose E hE he using fun i : A.centers => A.vectorPlaneRead_bound (V := Space) i (m+1)
  choose Q hQ hq using fun i : A.centers => A.planeWeight_square_bound i m
  obtain ⟨D,hD,hd⟩ := A.tensorPlaneRestore_bound m
  let L : ℝ := ‖spaceCoordinates.toContinuousLinearMap‖
  let C := fun i : A.centers => L*E i
  let B := fun i : A.centers => 4*2^m*(2*(C i*A₀)*(C i*B₀)+(C i*B₀)^2)
  let K := fun i : A.centers => 2^m*Q i*B i
  have hC (i) : 0 ≤ C i := mul_nonneg (norm_nonneg _) (hE i)
  have hB' (i) : 0 ≤ B i := by
    have hc := hC i
    dsimp [B]
    positivity
  have hK (i) : 0 ≤ K i := by
    have hb := hB' i
    have hqi := hQ i
    dsimp [K]
    positivity
  have hsum : 0 ≤ ∑ i, K i := Finset.sum_nonneg (fun i _ => hK i)
  refine ⟨D*∑ i, K i,mul_nonneg hD (Finset.sum_nonneg (fun i _ => hK i)),?_⟩
  intro τ δ hτ hτ1 hδ hδτ U V hU hV hbU hbV
  have hreadU (i) := spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hU)
  have hreadV (i) := spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hV)
  have hbu (i) : WeightedEstimates.WeightedBound univ τ (m+1) ((C i*A₀)*δ*τ)
      (spaceCoordinates ∘ A.vectorPlaneRead i U) := by
    have hh := (he i U τ (A₀*(δ*τ)) hτ hτ1 (by positivity) hU hbU).linear
      uniqueDiffOn_univ hτ.le (A.vectorPlaneRead_smooth i hU).contDiffOn
      spaceCoordinates.toContinuousLinearMap
    convert hh using 1 <;> dsimp [C,L]
    all_goals ring
  have hbv (i) : WeightedEstimates.WeightedBound univ τ (m+1) ((C i*B₀)*δ^2)
      (spaceCoordinates ∘ A.vectorPlaneRead i V) := by
    have hh := (he i V τ (B₀*δ^2) hτ hτ1 (by positivity) hV hbV).linear
      uniqueDiffOn_univ hτ.le (A.vectorPlaneRead_smooth i hV).contDiffOn
      spaceCoordinates.toContinuousLinearMap
    convert hh using 1 <;> dsimp [C,L]
    all_goals ring
  let T := fun i x => RealModes.realLinearizedTensor
      (spaceCoordinates ∘ A.vectorPlaneRead i U) (spaceCoordinates ∘ A.vectorPlaneRead i V) x +
      RealModes.realMetricTensor (spaceCoordinates ∘ A.vectorPlaneRead i V) x
  have hT (i) : ContDiff ℝ ∞ (T i) := contDiffOn_univ.mp
    ((RealModes.contDiffOn_realLinearizedTensor isOpen_univ (hreadU i).contDiffOn
      (hreadV i).contDiffOn).add (RealModes.contDiffOn_realMetricTensor isOpen_univ (hreadV i).contDiffOn))
  have hbT (i) : WeightedEstimates.WeightedBound univ τ m (B i*(δ^3/τ)) (T i) := by
    exact RealModes.weighted_cubic_remainder isOpen_univ hτ hδ hδτ
      (mul_nonneg (hC i) hA) (mul_nonneg (hC i) hB)
      (hreadU i).contDiffOn (hreadV i).contDiffOn (hbu i) (hbv i)
  have hprod (i) : WeightedEstimates.WeightedBound univ τ m
      ((∑ j, K j)*(δ^3/τ)) (fun x => (A.planeWeight i x)^2 • T i x) := by
    have hh := (hq i τ hτ hτ1).smul_real uniqueDiffOn_univ hτ.le (hQ i)
      (mul_nonneg (hB' i) (by positivity))
      ((A.planeWeight_smooth i).pow 2).contDiffOn (hT i).contDiffOn (hbT i)
    apply hh.mono_const
    calc
      2^m*Q i*(B i*(δ^3/τ)) = K i*(δ^3/τ) := by dsimp [K]; ring
      _ ≤ (∑ j, K j)*(δ^3/τ) := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ i)) (by positivity)
  have hout := hd (fun i x => (A.planeWeight i x)^2 • T i x) τ
    ((∑ i, K i)*(δ^3/τ)) hτ hτ1 (by positivity)
    (fun i => ((A.planeWeight_smooth i).pow 2).smul (hT i)) hprod
  have heq : A.tensorPlaneRestore (fun i x => (A.planeWeight i x)^2 • T i x) =
      linearMetricTensor U V + inducedTensor V := by
    have ht : (fun i x => (A.planeWeight i x)^2 • T i x) =
        (fun i x => (A.planeWeight i x)^2 • RealModes.realLinearizedTensor
          (spaceCoordinates ∘ A.vectorPlaneRead i U) (spaceCoordinates ∘ A.vectorPlaneRead i V) x) +
        (fun i x => (A.planeWeight i x)^2 •
          RealModes.realMetricTensor (spaceCoordinates ∘ A.vectorPlaneRead i V) x) := by
      funext i x
      exact smul_add _ _ _
    rw [ht,A.tensorPlaneRestore_add,A.linearMetric_from_chart_reads hU hV,A.metric_from_chart_reads hV]
  rw [heq] at hout
  convert hout using 1
  ring
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
local instance metricBoundFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance metricBoundFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance metricBoundDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance metricBoundDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance metricBoundSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance metricBoundSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
include A
lemma inducedTensor_smooth {F : M → Space} (hF : ContMDiff planeModel spaceModel ∞ F) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (inducedTensor F p)) := by
  rw [← A.metric_from_chart_reads hF]
  apply A.tensorPlaneRestore_smooth
  intro i
  apply ((A.planeWeight_smooth i).pow 2).smul
  exact contDiffOn_univ.mp (RealModes.contDiffOn_realMetricTensor isOpen_univ
    (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hF)).contDiffOn)
lemma linearMetricTensor_smooth {F G : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hG : ContMDiff planeModel spaceModel ∞ G) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (linearMetricTensor F G p)) := by
  rw [← A.linearMetric_from_chart_reads hF hG]
  apply A.tensorPlaneRestore_smooth
  intro i
  apply ((A.planeWeight_smooth i).pow 2).smul
  exact contDiffOn_univ.mp (RealModes.contDiffOn_realLinearizedTensor isOpen_univ
    (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hF)).contDiffOn
    (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hG)).contDiffOn)
lemma tensorWeightedBound_add {T S : ∀ p : M, CovariantTwoTensor p}
    (hT : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (T p)))
    (hS : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (S p)))
    {s C D : ℝ} {m : ℕ} (hs : 0 ≤ s)
    (hbT : A.TensorWeightedBound s m C T) (hbS : A.TensorWeightedBound s m D S) :
    A.TensorWeightedBound s m (C+D) (T+S) := by
  intro i
  change WeightedEstimates.WeightedBound univ s m (C+D) (A.bundleLocalize A.tensorTriv i (T+S))
  rw [A.bundleLocalize_add]
  exact (hbT i).add uniqueDiffOn_univ hs
    (A.bundleLocalize_smooth A.tensorTriv A.tensorTriv_domain i hT).contDiffOn
    (A.bundleLocalize_smooth A.tensorTriv A.tensorTriv_domain i hS).contDiffOn (hbS i)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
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
lemma phaseDerivative_add {f g : SmallModes.Base → ℝ} {x : SmallModes.Base}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    phaseDerivative (f+g) x = phaseDerivative f x + phaseDerivative g x := by
  unfold phaseDerivative
  rw [fderiv_add hf hg]
  rfl
lemma phaseDerivative_sub {f g : SmallModes.Base → ℝ} {x : SmallModes.Base}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    phaseDerivative (f-g) x = phaseDerivative f x - phaseDerivative g x := by
  unfold phaseDerivative
  rw [fderiv_sub hf hg]
  rfl
lemma phaseDerivative_const_smul {f : SmallModes.Base → ℝ} {x : SmallModes.Base}
    (hf : DifferentiableAt ℝ f x) (c : ℝ) :
    phaseDerivative (c • f) x = c • phaseDerivative f x := by
  unfold phaseDerivative
  rw [fderiv_const_smul hf]
  rfl
lemma atlasPhase_in_chart_differentiable (q p : M) (ξ : SmallModes.Base)
    {a : M} (hap : a ∈ (coordinateChart p).source) (haq : a ∈ (coordinateChart q).source) :
    DifferentiableAt ℝ (atlasPhase q ξ ∘ (coordinateChart p).symm) (coordinateChart p a) := by
  have hx := coordinateTransition_mem_chart q p hap haq
  have ht := ((coordinateTransition_smoothOn q p) _ hx).contDiffAt
    ((coordinateTransition q p).open_source.mem_nhds hx)
  exact (phaseLinear ξ).differentiableAt.comp _ (ht.differentiableAt (by simp))
theorem atlasPhaseCovector_add (q r p : M) (ξ υ : SmallModes.Base) (c d : ℝ)
    {a : M} (hap : a ∈ (coordinateChart p).source)
    (haq : a ∈ (coordinateChart q).source) (har : a ∈ (coordinateChart r).source) :
    phaseDerivative (((c • atlasPhase q ξ) + (d • atlasPhase r υ)) ∘ (coordinateChart p).symm)
      (coordinateChart p a) =
      c • atlasPhaseCovector q p ξ a + d • atlasPhaseCovector r p υ a := by
  have hq := atlasPhase_in_chart_differentiable q p ξ hap haq
  have hr := atlasPhase_in_chart_differentiable r p υ hap har
  change phaseDerivative ((c • (atlasPhase q ξ ∘ (coordinateChart p).symm)) +
    (d • (atlasPhase r υ ∘ (coordinateChart p).symm))) (coordinateChart p a) = _
  rw [phaseDerivative_add (hq.const_smul c) (hr.const_smul d),
    phaseDerivative_const_smul hq c,phaseDerivative_const_smul hr d]
  rfl
theorem atlasPhaseCovector_sub (q r p : M) (ξ υ : SmallModes.Base) (c d : ℝ)
    {a : M} (hap : a ∈ (coordinateChart p).source)
    (haq : a ∈ (coordinateChart q).source) (har : a ∈ (coordinateChart r).source) :
    phaseDerivative (((c • atlasPhase q ξ) - (d • atlasPhase r υ)) ∘ (coordinateChart p).symm)
      (coordinateChart p a) =
      c • atlasPhaseCovector q p ξ a - d • atlasPhaseCovector r p υ a := by
  have hq := atlasPhase_in_chart_differentiable q p ξ hap haq
  have hr := atlasPhase_in_chart_differentiable r p υ hap har
  change phaseDerivative ((c • (atlasPhase q ξ ∘ (coordinateChart p).symm)) -
    (d • (atlasPhase r υ ∘ (coordinateChart p).symm))) (coordinateChart p a) = _
  rw [phaseDerivative_sub (hq.const_smul c) (hr.const_smul d),
    phaseDerivative_const_smul hq c,phaseDerivative_const_smul hr d]
  rfl
end ClosedSurfaceR4
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open MixedExpression
lemma jet_affine_joint_smooth {G H : Base → Space}
    (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) (w : List (Fin 2)) (a : Fin 4) :
    ContDiff ℝ ∞ (fun z : Base × ℝ => jet (fun p => G p + z.2 • H p) w a z.1) := by
  have he : (fun z : Base × ℝ => jet (fun p => G p + z.2 • H p) w a z.1) =
      fun z => jet G w a z.1 + z.2 * jet H w a z.1 := by
    funext z
    rw [jet_add hG (hH.const_smul z.2), jet_smul hH]
  rw [he]
  exact ((jet_smooth hG w a).comp contDiff_fst).add
    (contDiff_snd.mul ((jet_smooth hH w a).comp contDiff_fst))
lemma lowJet_affine_joint_smooth {G H : Base → Space}
    (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (fun z : Base × ℝ => lowJet (fun p => G p + z.2 • H p) z.1) := by
  have he : (fun z : Base × ℝ => lowJet (fun p => G p + z.2 • H p) z.1) =
      fun z => lowJet G z.1 + z.2 • variationLowJet H z.1 := by
    funext z
    exact lowJet_affine hG hH z.2 z.1
  rw [he]
  exact ((lowJet_smooth hG).comp contDiff_fst).add
    (contDiff_snd.smul ((variationLowJet_smooth hH).comp contDiff_fst))
namespace MixedExpression
lemma jet_varyBase_joint_smooth {G : Fin 4 → Base → Space} {H : Base → Space}
    (hG : ∀ i, ContDiff ℝ ∞ (G i)) (hH : ContDiff ℝ ∞ H)
    (i : Fin 4) (w : List (Fin 2)) (a : Fin 4) :
    ContDiff ℝ ∞ (fun z : Base × ℝ => jet (varyBase G H z.2 i) w a z.1) := by
  by_cases hi : i = 0
  · subst i
    simpa only [varyBase_base] using jet_affine_joint_smooth (hG 0) hH w a
  · simpa only [varyBase_other G H _ hi, Function.comp_def] using (jet_smooth (hG i) w a).comp contDiff_fst
theorem eval_varyBase_joint_smooth {G : Fin 4 → Base → Space} {H : Base → Space}
    (hG : ∀ i, ContDiff ℝ ∞ (G i)) (hH : ContDiff ℝ ∞ H)
    {e : MixedExpression} (he : e.SmoothCoeffs Set.univ) (θ : ℝ) :
    ContDiff ℝ ∞ (fun z : Base × ℝ => e.eval (varyBase G H z.2) (z.1, θ)) := by
  induction e with
  | coeff c =>
    have hc : ContDiff ℝ ∞ c := contDiffOn_univ.mp (by simpa only [SmoothCoeffs, Set.univ_prod_univ] using he)
    have hh := hc.comp ((lowJet_affine_joint_smooth (hG 0) hH).prodMk (contDiff_const (c := θ)))
    simpa only [eval, varyBase_base, Function.comp_def] using hh
  | atom i w a e ih =>
    exact (jet_varyBase_joint_smooth hG hH i w a).mul (ih he)
  | add e f ihe ihf => exact (ihe he.1).add (ihf he.2)
end MixedExpression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.MixedExpression
lemma varyBase_smooth {G : Fin 4 → Base → Space} {H : Base → Space}
    (hG : ∀ i, ContDiff ℝ ∞ (G i)) (hH : ContDiff ℝ ∞ H) (t : ℝ) :
    ∀ i, ContDiff ℝ ∞ (varyBase G H t i) := by
  intro i
  by_cases hi : i = 0
  · subst i
    rw [varyBase_base]
    exact (hG 0).add (hH.const_smul t)
  · rw [varyBase_other G H t hi]
    exact hG i
lemma varyBase_add (G : Fin 4 → Base → Space) (H : Base → Space) (t s : ℝ) :
    varyBase (varyBase G H t) H s = varyBase G H (t + s) := by
  funext i p
  by_cases hi : i = 0
  · simp only [varyBase, hi, ↓reduceIte, add_smul]
    abel
  · simp only [varyBase, hi, ↓reduceIte]
theorem differentiate_hasDerivAt_at {O : Set LowJet} (hO : IsOpen O)
    {G : Fin 4 → Base → Space} (hG : ∀ i, ContDiff ℝ ∞ (G i))
    {e : MixedExpression} (he : e.SmoothCoeffs O) (j : Fin 3) (t : ℝ) (z : Base × ℝ)
    (hQ : lowJet (varyBase G (G j.succ) t 0) z.1 ∈ O) :
    HasDerivAt (fun s : ℝ => e.eval (varyBase G (G j.succ) s) z)
      ((e.differentiate j).eval (varyBase G (G j.succ) t) z) t := by
  have hd := differentiate_hasDerivAt hO (varyBase_smooth hG (hG j.succ) t) he j z hQ
  rw [varyBase_other G (G j.succ) t (Fin.succ_ne_zero j)] at hd
  have hd' : HasDerivAt
      (fun s : ℝ => e.eval (varyBase (varyBase G (G j.succ) t) (G j.succ) s) z)
      ((e.differentiate j).eval (varyBase G (G j.succ) t) z) (t - t) := by
    simpa only [sub_self] using hd
  have hs := hd'.comp_sub_const t t
  have heq : (fun s => e.eval (varyBase (varyBase G (G j.succ) t) (G j.succ) (s - t)) z) =
      (fun s => e.eval (varyBase G (G j.succ) s) z) := by
    funext s
    rw [varyBase_add]
    congr 2
    ring
  rw [← heq]
  exact hs
end ClosedSurfaceR4.JetPolynomial.MixedExpression
end
end

section
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ClosedSurfaceR4
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
lemma quadraticTaylor_value {f : ℝ → E} (hf : ContDiff ℝ ∞ f) :
    taylorWithinEval f 2 (uIcc (0 : ℝ) 1) 0 1 =
      f 0 + deriv f 0 + (1 / 2 : ℝ) • iteratedDeriv 2 f 0 := by
  have hi (k : ℕ) : iteratedDerivWithin k f (uIcc (0 : ℝ) 1) 0 = iteratedDeriv k f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (by norm_num))
      ((hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) (by simp)
  rw [show 2 = 1 + 1 from rfl, taylorWithinEval_succ, taylorWithinEval_succ,
    taylor_within_zero_eval, hi 1, hi 2]
  norm_num
lemma cubicTaylor_remainder {f : ℝ → E} (hf : ContDiff ℝ ∞ f) :
    f 1 - f 0 - deriv f 0 - (1 / 2 : ℝ) • iteratedDeriv 2 f 0 =
      ∫ t in (0 : ℝ)..1, ((1 - t) ^ 2 / 2) • iteratedDeriv 3 f t := by
  have ht := taylor_integral_remainder (f := f) (n := 2) (x₀ := 0) (x := 1)
    (hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  rw [quadraticTaylor_value hf] at ht
  have hi : (∫ t in (0 : ℝ)..1, ((1 - t) ^ 2 / (Nat.factorial 2 : ℝ)) •
      iteratedDerivWithin 3 f (uIcc (0 : ℝ) 1) t) =
      ∫ t in (0 : ℝ)..1, ((1 - t) ^ 2 / 2) • iteratedDeriv 3 f t := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (by norm_num))
      ((hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) ht]
    norm_num
  rw [hi] at ht
  convert ht using 1
  abel
lemma cubicTaylor_bound {f : ℝ → E} (hf : ContDiff ℝ ∞ f) {M : ℝ} (hM : 0 ≤ M)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv 3 f t‖ ≤ M) :
    ‖f 1 - f 0 - deriv f 0 - (1 / 2 : ℝ) • iteratedDeriv 2 f 0‖ ≤ M / 2 := by
  rw [cubicTaylor_remainder hf]
  have hbound : ‖∫ t in (0 : ℝ)..1, ((1 - t) ^ 2 / 2) • iteratedDeriv 3 f t‖ ≤
      (M / 2) * |1 - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simpa using uIoc_subset_uIcc ht
    have hweight : (1 - t) ^ 2 / 2 ≤ (1 / 2 : ℝ) := by nlinarith [ht'.1, ht'.2]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1 - t) ^ 2 / 2)]
    calc
      _ ≤ ((1 - t) ^ 2 / 2) * M := mul_le_mul_of_nonneg_left (hderiv t ht') (by positivity)
      _ ≤ (1 / 2 : ℝ) * M := mul_le_mul_of_nonneg_right hweight hM
      _ = M / 2 := by ring
  simpa using hbound
end ClosedSurfaceR4
end
end

section
noncomputable section
open MeasureTheory
open scoped ContDiff
universe u
namespace ClosedSurfaceR4.SmoothParameterIntegral
variable {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
public def partialIterated (n : ℕ) (F : P × ℝ → E) (z : P × ℝ) : P [×n]→L[ℝ] E :=
  iteratedFDeriv ℝ n (fun p => F (p, z.2)) z.1
omit [FiniteDimensional ℝ P] [CompleteSpace E] in
lemma partialIterated_succ {F : P × ℝ → E} (n : ℕ)
    (h : ContDiff ℝ ∞ (partialIterated n F)) :
    partialIterated (n + 1) F = fun z =>
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => P) E).symm
        (partialDerivative (partialIterated n F) z) := by
  funext z
  change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => P) E).symm
    (fderiv ℝ (fun p => partialIterated n F (p, z.2)) z.1) = _
  rw [(partial_hasFDerivAt h z.1 z.2).fderiv]
omit [FiniteDimensional ℝ P] [CompleteSpace E] in
lemma contDiff_partialIterated {F : P × ℝ → E} (hF : ContDiff ℝ ∞ F) (n : ℕ) :
    ContDiff ℝ ∞ (partialIterated n F) := by
  induction n with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ P E).symm.contDiff.comp hF
  | succ n ih =>
    rw [partialIterated_succ n ih]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => P) E).symm.contDiff.comp
      (contDiff_partialDerivative ih)
theorem iteratedFDeriv_integral {F : P × ℝ → E} (hF : ContDiff ℝ ∞ F)
    (a b : ℝ) (n : ℕ) (p : P) :
    iteratedFDeriv ℝ n (fun q => ∫ t in a..b, F (q, t)) p =
      ∫ t in a..b, partialIterated n F (p, t) := by
  induction n generalizing p with
  | zero =>
    let L : E →L[ℝ] (P [×0]→L[ℝ] E) :=
      (continuousMultilinearCurryFin0 ℝ P E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    change L (∫ t in a..b, F (p, t)) = ∫ t in a..b, L (F (p, t))
    exact (L.intervalIntegral_comp_comm
      ((hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)).symm
  | succ n ih =>
    let L : (P →L[ℝ] P [×n]→L[ℝ] E) →L[ℝ] (P [×(n + 1)]→L[ℝ] E) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => P) E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hFn := contDiff_partialIterated hF n
    have he : iteratedFDeriv ℝ n (fun q => ∫ t in a..b, F (q, t)) =
        fun q => ∫ t in a..b, partialIterated n F (q, t) := funext ih
    change L (fderiv ℝ (iteratedFDeriv ℝ n (fun q => ∫ t in a..b, F (q, t))) p) = _
    rw [he, (hasFDerivAt_integral hFn a b p).fderiv]
    have hInt : IntervalIntegrable (fun t => partialDerivative (partialIterated n F) (p, t))
        volume a b := ((contDiff_partialDerivative hFn).continuous.comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable a b
    rw [← L.intervalIntegral_comp_comm hInt]
    apply intervalIntegral.integral_congr
    intro t _
    exact (congrFun (partialIterated_succ n hFn) (p, t)).symm
end ClosedSurfaceR4.SmoothParameterIntegral
namespace ClosedSurfaceR4.WeightedEstimates
open SmoothParameterIntegral
variable {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem weighted_parameter_integral {F : P × ℝ → E} (hF : ContDiff ℝ ∞ F)
    {U : Set P} (hU : IsOpen U) {s C : ℝ} (hs : 0 < s) (m : ℕ) (a b : ℝ)
    (hb : ∀ j ≤ m, ∀ p ∈ U, ∀ t ∈ Set.uIcc a b,
      s ^ j * ‖partialIterated j F (p, t)‖ ≤ C) :
    WeightedBound U s m (C * |b - a|) (fun p => ∫ t in a..b, F (p, t)) := by
  have hI := contDiff_integral hF a b
  intro j hj p hp
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
    ((hI.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) hp,
    iteratedFDeriv_integral hF]
  have hn : ‖∫ t in a..b, partialIterated j F (p, t)‖ ≤ C / s ^ j * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    exact (le_div_iff₀ (pow_pos hs j)).mpr (by
      simpa only [mul_comm] using hb j hj p hp t (Set.uIoc_subset_uIcc ht))
  calc
    s ^ j * ‖∫ t in a..b, partialIterated j F (p, t)‖ ≤
        s ^ j * (C / s ^ j * |b - a|) :=
      mul_le_mul_of_nonneg_left hn (pow_nonneg hs.le j)
    _ = C * |b - a| := by field_simp [hs.ne']
end ClosedSurfaceR4.WeightedEstimates
end
end

section
noncomputable section
open Set MeasureTheory
open scoped ContDiff
universe u
namespace ClosedSurfaceR4.ParameterTaylor
open SmoothPeriodicCalculus SmoothParameterIntegral WeightedEstimates
variable {A E : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
public def parameterJet : ℕ → (A × ℝ → E) → A × ℝ → E
  | 0, F => F
  | j + 1, F => angleDerivative (parameterJet j F)
lemma parameterJet_smooth {F : A × ℝ → E} (hF : ContDiff ℝ ∞ F) (j : ℕ) :
    ContDiff ℝ ∞ (parameterJet j F) := by
  induction j with
  | zero => exact hF
  | succ j ih => exact contDiff_angleDerivative ih
lemma parameterJet_apply {F : A × ℝ → E} (hF : ContDiff ℝ ∞ F) (j : ℕ) (p : A) (t : ℝ) :
    parameterJet j F (p, t) = iteratedDeriv j (fun r => F (p, r)) t := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    change angleDerivative (parameterJet j F) (p, t) = _
    rw [← (angle_hasDerivAt (parameterJet_smooth hF j) p t).deriv]
    have he : (fun r => parameterJet j F (p, r)) = iteratedDeriv j (fun r => F (p, r)) := funext ih
    rw [he, ← iteratedDeriv_succ]
public def cubicRemainder (F : A × ℝ → E) (p : A) : E :=
  F (p, 1) - F (p, 0) - parameterJet 1 F (p, 0) - (1 / 2 : ℝ) • parameterJet 2 F (p, 0)
lemma cubicRemainder_smooth {F : A × ℝ → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (cubicRemainder F) :=
  (((hF.comp (contDiff_id.prodMk contDiff_const)).sub
    (hF.comp (contDiff_id.prodMk contDiff_const))).sub
    ((parameterJet_smooth hF 1).comp (contDiff_id.prodMk contDiff_const))).sub
    (((parameterJet_smooth hF 2).comp (contDiff_id.prodMk contDiff_const)).const_smul (1 / 2 : ℝ))
variable [CompleteSpace E]
lemma cubicRemainder_eq_integral {F : A × ℝ → E} (hF : ContDiff ℝ ∞ F) (p : A) :
    cubicRemainder F p = ∫ t in (0 : ℝ)..1, ((1 - t) ^ 2 / 2) • parameterJet 3 F (p, t) := by
  have hslice : ContDiff ℝ ∞ (fun t => F (p, t)) := hF.comp (contDiff_const.prodMk contDiff_id)
  simp only [cubicRemainder, parameterJet_apply hF, iteratedDeriv_one]
  exact cubicTaylor_remainder hslice
variable [FiniteDimensional ℝ A]
theorem weighted_cubicRemainder {F : A × ℝ → E} (hF : ContDiff ℝ ∞ F)
    {U : Set A} (hU : IsOpen U) {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M) (m : ℕ)
    (hb : ∀ j ≤ m, ∀ p ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      s ^ j * ‖partialIterated j (parameterJet 3 F) (p, t)‖ ≤ M) :
    WeightedBound U s m (M / 2) (cubicRemainder F) := by
  let R : A × ℝ → E := fun z => ((1 - z.2) ^ 2 / 2) • parameterJet 3 F z
  have hJ := parameterJet_smooth hF 3
  have hR : ContDiff ℝ ∞ R :=
    (((contDiff_const.sub contDiff_snd).pow 2).div_const 2).smul hJ
  have hi := weighted_parameter_integral (C := M / 2) hR hU hs m 0 1
  have hbound : WeightedBound U s m ((M / 2) * |1 - 0|) (fun p => ∫ t in (0 : ℝ)..1, R (p, t)) := by
    apply hi
    intro j hj p hp t ht
    have htp : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
    have hpart : partialIterated j R (p, t) =
        ((1 - t) ^ 2 / 2) • partialIterated j (parameterJet 3 F) (p, t) := by
      change iteratedFDeriv ℝ j (fun q => ((1 - t) ^ 2 / 2) • parameterJet 3 F (q, t)) p = _
      exact iteratedFDeriv_const_smul_apply'
        (((hJ.comp (contDiff_id.prodMk contDiff_const)).of_le
          (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
    rw [hpart, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1 - t) ^ 2 / 2)]
    have hw : (1 - t) ^ 2 / 2 ≤ (1 / 2 : ℝ) := by nlinarith [htp.1, htp.2]
    calc
      _ = ((1 - t) ^ 2 / 2) * (s ^ j * ‖partialIterated j (parameterJet 3 F) (p, t)‖) := by ring
      _ ≤ ((1 - t) ^ 2 / 2) * M := mul_le_mul_of_nonneg_left (hb j hj p hp t htp) (by positivity)
      _ ≤ (1 / 2 : ℝ) * M := mul_le_mul_of_nonneg_right hw hM
      _ = M / 2 := by ring
  have he : (fun p => ∫ t in (0 : ℝ)..1, R (p, t)) = cubicRemainder F := by
    funext p
    exact (cubicRemainder_eq_integral hF p).symm
  simpa only [he, sub_zero, abs_one, mul_one] using hbound
end ClosedSurfaceR4.ParameterTaylor
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open MixedExpression ParameterTaylor SmoothPeriodicCalculus
public def diagonalFamily (G H : Base → Space) : Fin 4 → Base → Space :=
  Fin.cases G (fun _ => H)
lemma diagonalFamily_smooth {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) :
    ∀ i, ContDiff ℝ ∞ (diagonalFamily G H i) := by
  intro i
  refine Fin.cases hG (fun _ => hH) i
lemma diagonalFamily_succ (G H : Base → Space) (j : Fin 3) : diagonalFamily G H j.succ = H := rfl
lemma diagonal_angleDerivative {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    {e : MixedExpression} (he : e.SmoothCoeffs Set.univ) (j : Fin 3) (θ : ℝ) (z : Base × ℝ) :
    angleDerivative (fun x : Base × ℝ => e.eval (varyBase (diagonalFamily G H) H x.2) (x.1, θ)) z =
      (e.differentiate j).eval (varyBase (diagonalFamily G H) H z.2) (z.1, θ) := by
  have hs := eval_varyBase_joint_smooth (diagonalFamily_smooth hG hH) hH he θ
  have hd := differentiate_hasDerivAt_at isOpen_univ (diagonalFamily_smooth hG hH) he j z.2
    (z.1, θ) (Set.mem_univ _)
  simp only [diagonalFamily_succ] at hd
  exact (angle_hasDerivAt hs z.1 z.2).unique hd
namespace Expression
public def affinePolynomial (e : Expression) (G H : Base → Space) (θ : ℝ) : Base × ℝ → ℝ :=
  fun z => (ofExpression e).eval (varyBase (diagonalFamily G H) H z.2) (z.1, θ)
lemma affinePolynomial_smooth {e : Expression} (he : e.SmoothCoeffs Set.univ)
    {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) (θ : ℝ) :
    ContDiff ℝ ∞ (e.affinePolynomial G H θ) :=
  eval_varyBase_joint_smooth (diagonalFamily_smooth hG hH) hH (smoothCoeffs_ofExpression he) θ
lemma affinePolynomial_first {e : Expression} (he : e.SmoothCoeffs Set.univ)
    {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) (θ : ℝ) :
    parameterJet 1 (e.affinePolynomial G H θ) =
      fun z => (e.variations 0).eval (varyBase (diagonalFamily G H) H z.2) (z.1, θ) := by
  funext z
  exact diagonal_angleDerivative hG hH (smoothCoeffs_ofExpression he) 0 θ z
lemma affinePolynomial_second {e : Expression} (he : e.SmoothCoeffs Set.univ)
    {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) (θ : ℝ) :
    parameterJet 2 (e.affinePolynomial G H θ) =
      fun z => (e.variations 1).eval (varyBase (diagonalFamily G H) H z.2) (z.1, θ) := by
  change angleDerivative (parameterJet 1 (e.affinePolynomial G H θ)) = _
  rw [affinePolynomial_first he hG hH]
  funext z
  exact diagonal_angleDerivative hG hH (e.variations_smoothCoeffs isOpen_univ he 0) 1 θ z
lemma affinePolynomial_third {e : Expression} (he : e.SmoothCoeffs Set.univ)
    {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) (θ : ℝ) :
    parameterJet 3 (e.affinePolynomial G H θ) =
      fun z => (e.variations 2).eval (varyBase (diagonalFamily G H) H z.2) (z.1, θ) := by
  change angleDerivative (parameterJet 2 (e.affinePolynomial G H θ)) = _
  rw [affinePolynomial_second he hG hH]
  funext z
  exact diagonal_angleDerivative hG hH (e.variations_smoothCoeffs isOpen_univ he 1) 2 θ z
end Expression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.Expression
open MixedExpression ParameterTaylor SmoothParameterIntegral WeightedEstimates
lemma affinePolynomial_apply (e : Expression) (G H : Base → Space) (θ : ℝ) (z : Base × ℝ) :
    e.affinePolynomial G H θ z = e.eval (fun p => G p + z.2 • H p) (z.1, θ) := by
  rw [affinePolynomial, ofExpression_eval, varyBase_base]
  rfl
public def taylorRemainder (e : Expression) (G H : Base → Space) (θ : ℝ) (p : Base) : ℝ :=
  e.eval (fun q => G q + H q) (p, θ) - e.eval G (p, θ) - e.variation G H (p, θ) -
    (1 / 2 : ℝ) * (e.variations 1).eval (diagonalFamily G H) (p, θ)
lemma cubicRemainder_affine {e : Expression} (he : e.SmoothCoeffs Set.univ)
    {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) (θ : ℝ) :
    cubicRemainder (e.affinePolynomial G H θ) = e.taylorRemainder G H θ := by
  funext p
  unfold cubicRemainder taylorRemainder
  rw [affinePolynomial_first he hG hH, affinePolynomial_second he hG hH]
  simp only [affinePolynomial_apply, one_smul, zero_smul, add_zero, varyBase_zero]
  rw [e.first_variation_eval isOpen_univ he (diagonalFamily_smooth hG hH) (p, θ) (Set.mem_univ _)]
  rfl
theorem taylorRemainder_eq_integral {e : Expression} (he : e.SmoothCoeffs Set.univ)
    {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) (θ : ℝ) (p : Base) :
    e.taylorRemainder G H θ p =
      ∫ t in (0 : ℝ)..1, ((1 - t) ^ 2 / 2) *
        (e.variations 2).eval (varyBase (diagonalFamily G H) H t) (p, θ) := by
  rw [← cubicRemainder_affine he hG hH θ]
  rw [cubicRemainder_eq_integral (affinePolynomial_smooth he hG hH θ), affinePolynomial_third he hG hH]
  rfl
theorem weighted_taylorRemainder {e : Expression} (he : e.SmoothCoeffs Set.univ)
    {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) (θ : ℝ)
    {U : Set Base} (hU : IsOpen U) {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M) (m : ℕ)
    (hb : ∀ j ≤ m, ∀ p ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      s ^ j * ‖partialIterated j
        (fun z : Base × ℝ => (e.variations 2).eval (varyBase (diagonalFamily G H) H z.2) (z.1, θ))
        (p, t)‖ ≤ M) :
    WeightedBound U s m (M / 2) (e.taylorRemainder G H θ) := by
  rw [← cubicRemainder_affine he hG hH θ]
  apply weighted_cubicRemainder (affinePolynomial_smooth he hG hH θ) hU hs hM m
  simpa only [affinePolynomial_third he hG hH] using hb
end ClosedSurfaceR4.JetPolynomial.Expression
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open MixedExpression
lemma second_diagonal_eq_pair (e : Expression) {G H : Base → Space}
    (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) (z : Base × ℝ) :
    (e.variations 1).eval (diagonalFamily G H) z =
      (e.variations 1).eval ![G,H,H,0] z := by
  have hd : DegreeIn 2 (e.variations 1) 0 := by simpa using e.variations_degree 1 2
  have hh := hd.eval_scaleSlot (diagonalFamily_smooth hG hH) 0 z
  have hf : scaleSlot (diagonalFamily G H) 2 0 = ![G,H,H,0] := by
    funext i p
    fin_cases i
    · rfl
    · rfl
    · rfl
    · simp [scaleSlot]
  rw [hf, pow_zero, one_mul] at hh
  exact hh.symm
lemma real_second_variation_add_left (e : Expression) (G : Base → Space)
    {H K : Base → Space} (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K)
    (J : Base → Space) (z : Base × ℝ) :
    (e.variations 1).eval ![G,(fun x => H x + K x),J,0] z =
      (e.variations 1).eval ![G,H,J,0] z + (e.variations 1).eval ![G,K,J,0] z := by
  have hj : (fun w a p => (jet (fun x => H x + K x) w a p : ℂ)) =
      (fun w a p => (jet H w a p : ℂ)) + (fun w a p => (jet K w a p : ℂ)) := by
    funext w a p
    simp only [jet_add hH hK, Complex.ofReal_add, Pi.add_apply]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, ← quadraticComplex_real_fields, ← quadraticComplex_real_fields,
    ← quadraticComplex_real_fields, hj, quadraticComplex_add_left]
lemma real_second_variation_add_right (e : Expression) (G : Base → Space)
    (J : Base → Space) {H K : Base → Space} (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K)
    (z : Base × ℝ) :
    (e.variations 1).eval ![G,J,(fun x => H x + K x),0] z =
      (e.variations 1).eval ![G,J,H,0] z + (e.variations 1).eval ![G,J,K,0] z := by
  have hj : (fun w a p => (jet (fun x => H x + K x) w a p : ℂ)) =
      (fun w a p => (jet H w a p : ℂ)) + (fun w a p => (jet K w a p : ℂ)) := by
    funext w a p
    simp only [jet_add hH hK, Complex.ofReal_add, Pi.add_apply]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, ← quadraticComplex_real_fields, ← quadraticComplex_real_fields,
    ← quadraticComplex_real_fields, hj, quadraticComplex_add_right]
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
public def coordinatePolynomialValue {n : ℕ} (P : Fin 3 → Fin n → Expression) (ε : ℝ)
    (G : Base → Space) (t : ℝ) : SmallModes.Base → PhaseMean.Tensor :=
  fun p k => ∑ l, ε ^ (l.val + 1) * (P k l).eval G (planeCoordinateIsometry.symm p,t)
public def coordinateMetricMap {n : ℕ} (P : Fin 3 → Fin n → Expression) (ε : ℝ)
    (G : Base → Space) : SmallModes.Base → PhaseMean.Tensor :=
  RealModes.realMetricTensor (G ∘ planeCoordinateIsometry.symm) + coordinatePolynomialValue P ε G 0
public def coordinateFullQuadratic {n : ℕ} (P : Fin 3 → Fin n → Expression) (ε : ℝ)
    (G : Base → Space) (X : RealModes.RField 4) : SmallModes.Base → PhaseMean.Tensor :=
  RealModes.realMetricTensor X + coordinateQuadraticPolynomial P ε G X 0
public def coordinateTaylorRemainder {n : ℕ} (P : Fin 3 → Fin n → Expression) (ε : ℝ)
    (G : Base → Space) (X : RealModes.RField 4) : SmallModes.Base → PhaseMean.Tensor :=
  fun p k => ∑ l, ε ^ (l.val + 1) *
    (P k l).taylorRemainder G (X ∘ planeCoordinateIsometry) 0 (planeCoordinateIsometry.symm p)
theorem coordinate_metric_taylor_identity {n : ℕ} (P : Fin 3 → Fin n → Expression)
    (ε : ℝ) {G : Base → Space} {X : RealModes.RField 4}
    (hG : ContDiff ℝ ∞ G) (hX : ContDiff ℝ ∞ X) :
    coordinateMetricMap P ε (fun x => G x + X (planeCoordinateIsometry x)) -
      coordinateMetricMap P ε G =
      coordinateFullLinearized P ε G X + coordinateFullQuadratic P ε G X +
        coordinateTaylorRemainder P ε G X := by
  have hf : (fun x => G x + X (planeCoordinateIsometry x)) ∘ planeCoordinateIsometry.symm =
      fun p => (G ∘ planeCoordinateIsometry.symm) p + X p := by
    funext p
    simp only [Function.comp_apply, planeCoordinateIsometry.apply_symm_apply]
  funext p k
  simp only [coordinateMetricMap, Pi.sub_apply, Pi.add_apply, hf]
  rw [RealModes.realMetricTensor_add
    ((hG.comp planeCoordinateIsometry.symm.contDiff).differentiable (by simp) p)
    (hX.differentiable (by simp) p)]
  simp only [coordinateFullLinearized, coordinateRealLinearized, coordinateFullQuadratic,
    coordinateQuadraticPolynomial, coordinatePolynomialValue, coordinateTaylorRemainder,
    linearized, Pi.add_apply, Expression.taylorRemainder]
  simp only [second_diagonal_eq_pair _ hG (hX.comp planeCoordinateIsometry.contDiff),
    mul_sub, Finset.sum_sub_distrib, Function.comp_apply]
  ring
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
public def coordinateQuadraticInteraction {n : ℕ} (P : Fin 3 → Fin n → Expression) (ε : ℝ)
    (G : Base → Space) (X Y : RealModes.RField 4) : SmallModes.Base → PhaseMean.Tensor :=
  fun p k => RealModes.realLinearizedTensor X Y p k + RealModes.realMetricTensor Y p k +
    (∑ l, ε ^ (l.val + 1) * (1 / 2 : ℝ) *
      (((P k l).variations 1).eval ![G, X ∘ planeCoordinateIsometry, Y ∘ planeCoordinateIsometry, 0]
        (planeCoordinateIsometry.symm p,0) +
       ((P k l).variations 1).eval ![G, Y ∘ planeCoordinateIsometry, X ∘ planeCoordinateIsometry, 0]
        (planeCoordinateIsometry.symm p,0))) +
    coordinateQuadraticPolynomial P ε G Y 0 p k
lemma coordinateFullLinearized_add {n : ℕ} (P : Fin 3 → Fin n → Expression) (ε : ℝ)
    (G : Base → Space) {X Y : RealModes.RField 4}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    coordinateFullLinearized P ε G (X + Y) =
      coordinateFullLinearized P ε G X + coordinateFullLinearized P ε G Y := by
  have ha : X + Y = (fun x => X x + Y x) := rfl
  have hc : (X + Y) ∘ planeCoordinateIsometry =
      (fun x => (X ∘ planeCoordinateIsometry) x + (Y ∘ planeCoordinateIsometry) x) := rfl
  funext p k
  simp only [coordinateFullLinearized, Pi.add_apply, coordinateRealLinearized,
    RealModes.realLinearizedTensor_apply]
  rw [hc, linearized_add _ ε G (hX.comp planeCoordinateIsometry.contDiff)
    (hY.comp planeCoordinateIsometry.contDiff), ha,
    RealModes.realLinearized_add_right (hX.differentiable (by simp) p) (hY.differentiable (by simp) p)]
  ring
lemma coordinateFullQuadratic_add {n : ℕ} (P : Fin 3 → Fin n → Expression) (ε : ℝ)
    (G : Base → Space) {X Y : RealModes.RField 4}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    coordinateFullQuadratic P ε G (X + Y) =
      coordinateFullQuadratic P ε G X + coordinateQuadraticInteraction P ε G X Y := by
  have hx := hX.comp planeCoordinateIsometry.contDiff
  have hy := hY.comp planeCoordinateIsometry.contDiff
  have ha : X + Y = (fun x => X x + Y x) := rfl
  have hc : (X + Y) ∘ planeCoordinateIsometry =
      (fun x => (X ∘ planeCoordinateIsometry) x + (Y ∘ planeCoordinateIsometry) x) := rfl
  funext p k
  simp only [coordinateFullQuadratic, Pi.add_apply, coordinateQuadraticInteraction]
  rw [ha, RealModes.realMetricTensor_add (hX.differentiable (by simp) p) (hY.differentiable (by simp) p)]
  simp only [Pi.add_apply, coordinateQuadraticPolynomial]
  rw [← ha, hc]
  simp_rw [real_second_variation_add_left _ G hx hy,
    real_second_variation_add_right _ G _ hx hy]
  simp only [mul_add, Finset.sum_add_distrib]
  ring_nf
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
lemma coordinateFullLinearized_zero {n : ℕ}
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) (G : Base → Space) :
    coordinateFullLinearized P ε G 0 = 0 := by
  funext p
  exact coordinateFullLinearized_zero_of_notMem P ε G (by simp)
lemma coordinateFullLinearized_sum {n : ℕ} {ι : Type*}
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) (G : Base → Space)
    (a : Finset ι) (X : ι → RealModes.RField 4) (hX : ∀ i, ContDiff ℝ ∞ (X i)) :
    coordinateFullLinearized P ε G (fun p => ∑ i ∈ a, X i p) =
      fun p => ∑ i ∈ a, coordinateFullLinearized P ε G (X i) p := by
  classical
  induction a using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change coordinateFullLinearized P ε G 0 = 0
    exact coordinateFullLinearized_zero P ε G
  | @insert i a hi ih =>
    have hs : ContDiff ℝ ∞ (fun p => ∑ j ∈ a, X j p) := ContDiff.sum fun j _ => hX j
    simp only [Finset.sum_insert hi]
    change coordinateFullLinearized P ε G (X i + fun p => ∑ j ∈ a, X j p) = _
    rw [coordinateFullLinearized_add P ε G (hX i) hs, ih]
    rfl
lemma coordinateFullLinearized_smooth {n : ℕ} {O : Set LowJet} {U : Set Base}
    (hO : IsOpen O) (hU : IsOpen U) (P : Fin 3 → Fin n → Expression)
    (hP : ∀ k l, (P k l).SmoothCoeffs O) {G : Base → Space}
    (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) U O)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    {X : RealModes.RField 4} (hX : ContDiff ℝ ∞ X)
    (hXs : tsupport X ⊆ (modeSupport K : Set SmallModes.Base)) (ε : ℝ) :
    ContDiff ℝ ∞ (coordinateFullLinearized P ε G X) := by
  let Xs : SupportedField (F := Fin 4 → ℝ) (modeSupport K) :=
    ContDiffMapSupportedIn.of_support_subset hX (subset_closure.trans hXs)
  let Xp := pullSupported planeCoordinateIsometry K Xs
  have hp : ContDiff ℝ ∞ (coordinateRealLinearized P ε G X 0) := by
    apply contDiff_pi.mpr
    intro k
    have hs : ContDiff ℝ ∞ (fun x => ∑ l, ε ^ (l.val + 1) * (P k l).variation G Xp (x, 0)) :=
      ContDiff.sum (s := Finset.univ) (fun l _ =>
      contDiff_const.mul ((P k l).variation_smooth_global hO hU K.isCompact.isClosed hKU
        (hP k l) hG Xp.contDiff hQ Xp.tsupport_subset 0))
    exact hs.comp planeCoordinateIsometry.symm.contDiff
  exact (contDiffOn_univ.mp (RealModes.contDiffOn_realLinearizedTensor isOpen_univ
    (hG.comp planeCoordinateIsometry.symm.contDiff).contDiffOn hX.contDiffOn)).add hp
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates PhaseMean
theorem finite_polynomial_cancellation {n : ℕ} {ι : Type*} [Fintype ι]
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) {G : Base → Space}
    (hG : ContDiff ℝ ∞ G) (φ : ι → Base → ℝ) (K : ι → Compacts Base)
    {τ : ℝ} {s : ℝ≥0} (c : ∀ i, PolynomialSolveData P ε G hG (φ i) (K i) τ s)
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hε : 0 ≤ ε) (hsmall : τ / s + ε / τ ^ tensorLoss P ≤ 1)
    (f : ∀ i, SupportedField (F := ComplexTensor) (modeSupport (K i))) (q : ℕ) :
    ∃ X : RealModes.RField 4, ContDiff ℝ ∞ X ∧
      tsupport X ⊆ ⋃ i, (modeSupport (K i) : Set SmallModes.Base) ∧
      (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ m (∑ i, (c i).size (f i) q m) X) ∧
      (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ m (∑ i, (c i).residual (f i) q m)
        (fun x => coordinateFullLinearized P ε G X x +
          ∑ i, QuadraticMean.displacement τ (coordinatePhase (φ i)) (f i) x)) := by
  classical
  choose X hsm hsp hb hr using fun i => (c i).exists_solution hτ hs hτs hs1 hε hsmall (f i) q
  refine ⟨(fun p => ∑ i, X i p), ContDiff.sum (fun i _ => hsm i), ?_, ?_, ?_⟩
  · apply closure_minimal _ (isClosed_iUnion_of_finite fun i => (modeSupport (K i)).isCompact.isClosed)
    intro p hp
    by_contra hn
    apply hp
    apply Finset.sum_eq_zero
    intro i _
    exact image_eq_zero_of_notMem_tsupport (fun hx => hn (Set.mem_iUnion.mpr ⟨i, hsp i hx⟩))
  · intro m
    exact WeightedBound.finset_sum isOpen_univ.uniqueDiffOn hτ.le Finset.univ _ _
      (fun i _ => (hsm i).contDiffOn) (fun i _ => hb i m)
  · intro m
    have he : (fun x => coordinateFullLinearized P ε G (fun p => ∑ i, X i p) x +
        ∑ i, QuadraticMean.displacement τ (coordinatePhase (φ i)) (f i) x) =
        (fun x => ∑ i, (coordinateFullLinearized P ε G (X i) x +
          QuadraticMean.displacement τ (coordinatePhase (φ i)) (f i) x)) := by
      rw [coordinateFullLinearized_sum P ε G Finset.univ X hsm]
      funext x
      exact Finset.sum_add_distrib.symm
    rw [he]
    apply WeightedBound.finset_sum isOpen_univ.uniqueDiffOn hτ.le Finset.univ _ _
      (fun i _ => ?_) (fun i _ => hr i m)
    exact ((coordinateFullLinearized_smooth (c i).openO (c i).openU P (c i).smoothP hG
      (c i).mapsG (K i) (c i).supportU (hsm i) (hsp i) ε).add
      (contDiffOn_univ.mp (RealModes.contDiffOn_displacement
        (((c i).smoothPhase.comp planeCoordinateIsometry.symm.contDiff).contDiffOn)
        (f i).contDiff.contDiffOn τ))).contDiffOn
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open scoped NNReal ContDiff
namespace ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
variable {n : ℕ} {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : TopologicalSpace.Compacts Base} {s : ℝ≥0}
    (c : PolynomialSolveData P ε G hG φ K τ s)
public def inputOrder (q m : ℕ) : ℕ := m + (q + 1) * (tensorOrder P + 1)
public def sizeFactor (q m : ℕ) : ℝ :=
  (m.factorial : ℝ) * 2 ^ m * SmallModes.forcedModeBudget 4 (tensorOrder P) c.C c.D q m * c.J m ^ m
public def residualFactor (q m : ℕ) : ℝ :=
  tensorChartBudget m (c.J m) (c.J (m + 1)) * 2 ^ m *
    FiniteParametrix.boundProfile (tensorOrder P + 1) c.κ c.κ q m
lemma sizeFactor_nonneg (q m : ℕ) : 0 ≤ c.sizeFactor q m := by
  have hj : 0 ≤ c.J m := zero_le_one.trans (c.oneLEJ m)
  exact mul_nonneg (mul_nonneg (by positivity)
    (SmallModes.forcedModeBudget_nonneg 4 (tensorOrder P) c.C c.D c.nonnegC q m)) (pow_nonneg hj _)
lemma κ_nonneg (m : ℕ) : 0 ≤ c.κ m :=
  (SmallModes.errorConstant_nonneg m (c.nonnegC m)).trans (le_max_left _ _)
lemma residualFactor_nonneg (q m : ℕ) : 0 ≤ c.residualFactor q m := by
  exact mul_nonneg (mul_nonneg (tensorChartBudget_nonneg m
    (zero_le_one.trans (c.oneLEJ m)) (zero_le_one.trans (c.oneLEJ (m + 1)))) (by positivity))
    (FiniteParametrix.boundProfile_nonneg c.κ_nonneg c.κ_nonneg q m)
lemma size_eq_factor (f : SupportedField (F := PhaseMean.ComplexTensor) (modeSupport K)) (q m : ℕ) :
    c.size f q m = c.sizeFactor q m * c.norm f (inputOrder (P := P) q m) := by
  unfold size sizeFactor inputOrder
  ring
lemma residual_eq_factor (f : SupportedField (F := PhaseMean.ComplexTensor) (modeSupport K)) (q m : ℕ) :
    c.residual f q m = (τ / s + ε / τ ^ tensorLoss P) ^ (q + 1) *
      c.residualFactor q m * c.norm f (inputOrder (P := P) q m) := by
  unfold residual residualFactor inputOrder
  rw [FiniteParametrix.boundProfile_terminal]
  ring
lemma size_le_scaled {a A : ℝ} (_ha : 0 ≤ a)
    (f : SupportedField (F := PhaseMean.ComplexTensor) (modeSupport K)) (q m : ℕ)
    (hb : c.norm f (inputOrder (P := P) q m) ≤ a * A) :
    c.size f q m ≤ a * (c.sizeFactor q m * A) := by
  rw [c.size_eq_factor]
  calc
    _ ≤ c.sizeFactor q m * (a * A) := mul_le_mul_of_nonneg_left hb (c.sizeFactor_nonneg q m)
    _ = _ := by ring
lemma residual_le_scaled {a A : ℝ} (hη : 0 ≤ τ / s + ε / τ ^ tensorLoss P)
    (f : SupportedField (F := PhaseMean.ComplexTensor) (modeSupport K)) (q m : ℕ)
    (hb : c.norm f (inputOrder (P := P) q m) ≤ a * A) :
    c.residual f q m ≤ a * (τ / s + ε / τ ^ tensorLoss P) ^ (q + 1) * (c.residualFactor q m * A) := by
  rw [c.residual_eq_factor]
  calc
    _ ≤ (τ / s + ε / τ ^ tensorLoss P) ^ (q + 1) * c.residualFactor q m * (a * A) :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg (pow_nonneg hη _) (c.residualFactor_nonneg q m))
    _ = _ := by ring
end ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
end
end

section
noncomputable section
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean
lemma coordinateFullLinearized_unperturbed {n : ℕ} (P : Fin 3 → Fin n → Expression)
    (G : Base → Space) (X : RealModes.RField 4) :
    coordinateFullLinearized P 0 G X =
      RealModes.realLinearizedTensor (G ∘ planeCoordinateIsometry.symm) X := by
  funext x k
  simp [coordinateFullLinearized,coordinateRealLinearized,linearized]
namespace PolynomialSolveData
variable {n : ℕ} {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : TopologicalSpace.Compacts Base} {s : ℝ≥0}
    (c : PolynomialSolveData P ε G hG φ K τ s)
lemma size_nonneg (f : SupportedField (F := ComplexTensor) (modeSupport K)) (q m : ℕ) :
    0 ≤ c.size f q m := by
  rw [c.size_eq_factor]
  exact mul_nonneg (c.sizeFactor_nonneg q m) (apply_nonneg _ _)
lemma residual_nonneg (hη : 0 ≤ τ/s + ε/τ^tensorLoss P)
    (f : SupportedField (F := ComplexTensor) (modeSupport K)) (q m : ℕ) :
    0 ≤ c.residual f q m := by
  rw [c.residual_eq_factor]
  exact mul_nonneg (mul_nonneg (pow_nonneg hη _) (c.residualFactor_nonneg q m)) (apply_nonneg _ _)
end PolynomialSolveData
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance atlasSolveFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance atlasSolveFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance atlasSolveDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance atlasSolveDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance atlasSolveSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance atlasSolveSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def jetChartMap (i : A.centers) (F : M → Space) : JetPolynomial.Base → JetPolynomial.Space :=
  spaceCoordinates ∘ A.vectorChartRead i F
lemma jetChartMap_smooth (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) : ContDiff ℝ ∞ (A.jetChartMap i F) :=
  spaceCoordinates.contDiff.comp (A.vectorChartRead_smooth i hF)
omit [CompactSpace M] in
lemma jetChartMap_plane (i : A.centers) (F : M → Space) :
    A.jetChartMap i F ∘ planeCoordinateIsometry.symm = spaceCoordinates ∘ A.vectorPlaneRead i F := rfl
theorem atlas_finite_cancellation
    {n : A.centers → ℕ} {ι : A.centers → Type*} [∀ i, Fintype (ι i)]
    (P : (i : A.centers) → Fin 3 → Fin (n i) → JetPolynomial.Expression) :
    ∃ Dv Dt : ℕ → ℝ, (∀ m, 0 ≤ Dv m) ∧ (∀ m, 0 ≤ Dt m) ∧
      ∀ (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
        (φ : (i : A.centers) → ι i → JetPolynomial.Base → ℝ)
        (K : (i : A.centers) → ι i → TopologicalSpace.Compacts JetPolynomial.Base)
        {τ : ℝ} {s : ℝ≥0}
        (c : ∀ i j, PolynomialSolveData (P i) 0 (A.jetChartMap i F)
          (A.jetChartMap_smooth i hF) (φ i j) (K i j) τ s),
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      (∀ i j, (modeSupport (K i j) : Set SmallModes.Base) ⊆
        (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) →
      ∀ target : ∀ i j, SupportedField (F := ComplexTensor) (modeSupport (K i j)), ∀ q : ℕ,
      ∃ W : M → RealModes.RVec 4, ContMDiff planeModel 𝓘(ℝ,RealModes.RVec 4) ∞ W ∧
        (∀ m, A.WeightedBound τ m
          (Dv m * ∑ i : A.centers, ∑ j, (c i j).size (target i j) q m) W) ∧
        (∀ m, A.TensorWeightedBound τ m
          (Dt m * ∑ i : A.centers, ∑ j, (c i j).residual (target i j) q m)
          (linearMetricTensor F (spaceCoordinates.symm ∘ W) +
            A.tensorPlaneRestore (fun i x => ∑ j,
              QuadraticMean.displacement τ (coordinatePhase (φ i j)) (target i j) x))) := by
  classical
  choose Dv hDv hv using fun m => A.vectorPlaneRestore_bound (V := RealModes.RVec 4) m
  choose Dt hDt ht using fun m => A.global_linearized_residual_bound m
  refine ⟨Dv,Dt,hDv,hDt,?_⟩
  intro F hF φ K τ s c hτ hs hτs hs1 hK target q
  have hsmall (i : A.centers) : τ/s + (0:ℝ)/τ^tensorLoss (P i) ≤ 1 := by
    simpa only [zero_div,add_zero] using (div_le_one₀ hs).mpr hτs
  choose X hX hsupport hsize hres using fun i : A.centers =>
    finite_polynomial_cancellation (P i) 0 (A.jetChartMap_smooth i hF) (φ i) (K i) (c i)
      hτ hs hτs hs1 (le_refl 0) (hsmall i) (target i) q
  have hsp (i : A.centers) : tsupport (X i) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hsupport i hx)
    exact hK i j hj
  let T : A.centers → SmallModes.Base → Tensor := fun i x => ∑ j,
    QuadraticMean.displacement τ (coordinatePhase (φ i j)) (target i j) x
  have hT (i : A.centers) : ContDiff ℝ ∞ (T i) := by
    apply ContDiff.sum
    intro j _
    exact contDiffOn_univ.mp (RealModes.contDiffOn_displacement
      ((c i j).smoothPhase.comp planeCoordinateIsometry.symm.contDiff).contDiffOn
      (target i j).contDiff.contDiffOn τ)
  have hsz (i : A.centers) (m : ℕ) : 0 ≤ ∑ j, (c i j).size (target i j) q m :=
    Finset.sum_nonneg (fun j _ => (c i j).size_nonneg (target i j) q m)
  have hrr (i : A.centers) (m : ℕ) : 0 ≤ ∑ j, (c i j).residual (target i j) q m :=
    Finset.sum_nonneg (fun j _ => (c i j).residual_nonneg
      (by simpa only [zero_div,add_zero] using (div_nonneg hτ.le hs.le)) (target i j) q m)
  refine ⟨A.vectorPlaneRestore X,A.vectorPlaneRestore_smooth X hX,?_,?_⟩
  · intro m
    apply hv m X τ (∑ i : A.centers, ∑ j, (c i j).size (target i j) q m)
      hτ (hτs.trans hs1) (Finset.sum_nonneg (fun i _ => hsz i m)) hX
    intro i
    exact (hsize i m).mono_const (Finset.single_le_sum (fun k _ => hsz k m) (Finset.mem_univ i))
  · intro m
    apply ht m F hF X hX hsp T hT τ (∑ i : A.centers, ∑ j, (c i j).residual (target i j) q m)
      hτ (hτs.trans hs1) (Finset.sum_nonneg (fun i _ => hrr i m))
    intro i
    have hr := hres i m
    simp_rw [coordinateFullLinearized_unperturbed, A.jetChartMap_plane] at hr
    exact hr.mono_const (Finset.single_le_sum (fun k _ => hrr k m) (Finset.mem_univ i))
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes
theorem extend_local_chart_inverse (e : OpenPartialHomeomorph Base Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    {p : Base} (hp : p ∈ e.source) :
    ∃ d : OpenPartialHomeomorph Base Base, p ∈ d.source ∧
      (d : Base → Base) = e ∧ d.source ⊆ e.source ∧ d.target ⊆ e.target ∧
      ContDiff ℝ ∞ d ∧ ContDiff ℝ ∞ d.symm := by
  obtain ⟨B,hB,_,_,hEq⟩ := smooth_extension_near e.open_target hi.contMDiffOn (e.map_source hp)
  have hN : {y : Base | B y = e.symm y} ∩ e.target ∈ 𝓝 (e p) :=
    inter_mem hEq (e.open_target.mem_nhds (e.map_source hp))
  obtain ⟨V,hV,hVo,hVp⟩ := mem_nhds_iff.mp hN
  have hvEq {y : Base} (hy : y ∈ V) : B y = e.symm y := (hV hy).1
  let d : OpenPartialHomeomorph Base Base := {
    toFun := e
    invFun := B
    source := e.source ∩ e ⁻¹' V
    target := e.target ∩ V
    map_source' := fun x hx => ⟨e.map_source hx.1,hx.2⟩
    map_target' := by
      intro y hy
      rw [hvEq hy.2]
      refine ⟨e.map_target hy.1,?_⟩
      change e (e.symm y) ∈ V
      simpa only [e.right_inv hy.1] using hy.2
    left_inv' := by
      intro x hx
      rw [hvEq hx.2]
      exact e.left_inv hx.1
    right_inv' := by
      intro y hy
      rw [hvEq hy.2]
      exact e.right_inv hy.1
    open_source := e.open_source.inter (hVo.preimage he.continuous)
    open_target := e.open_target.inter hVo
    continuousOn_toFun := he.continuous.continuousOn
    continuousOn_invFun := hB.contDiff.continuous.continuousOn
  }
  exact ⟨d,⟨hp,hVp⟩,rfl,fun _ h => h.1,fun _ h => h.1,he,hB.contDiff⟩
theorem exists_extended_phase_chart {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {p : Base} (hp : phaseDerivative φ p ≠ 0) :
    ∃ e : OpenPartialHomeomorph Base Base, p ∈ e.source ∧
      (∀ x, (e x).1 = φ x) ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm := by
  obtain ⟨e,hep,hphase,he,hi⟩ := exists_smooth_phase_chart hφ hp
  obtain ⟨d,hdp,hde,_,_,hd,hdi⟩ := extend_local_chart_inverse e he hi hep
  exact ⟨d,hdp,fun x => by rw [hde]; exact hphase x,hd,hdi⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes
lemma phaseDerivative_comp_smooth {φ : Base → ℝ} {f : Base → Base}
    (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f) (p : Base) :
    phaseDerivative (φ ∘ f) p = pullCovector (fderiv ℝ f p) (phaseDerivative φ (f p)) := by
  unfold phaseDerivative
  rw [fderiv_comp p (hφ.differentiable (by simp) _) (hf.differentiable (by simp) _)]
  change ((fderiv ℝ φ (f p)) ((fderiv ℝ f p) dx),
    (fderiv ℝ φ (f p)) ((fderiv ℝ f p) dy)) = _
  conv_lhs => rw [← phaseLinear_phaseDerivative φ (f p)]
  rfl
lemma inverse_chart_derivative (e : OpenPartialHomeomorph Base Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm) {y : Base} (hy : y ∈ e.target) :
    (fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y) = ContinuousLinearMap.id ℝ Base := by
  have hh : e ∘ e.symm =ᶠ[𝓝 y] id := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact e.right_inv hz
  rw [← fderiv_comp y (he.differentiable (by simp) _) (hi.differentiable (by simp) _),
    hh.fderiv_eq,fderiv_id]
lemma inverse_chart_derivative_injective (e : OpenPartialHomeomorph Base Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm) {y : Base} (hy : y ∈ e.target) :
    Function.Injective (fderiv ℝ e.symm y) := by
  have hh := inverse_chart_derivative e he hi hy
  intro u v huv
  have h := congrArg (fderiv ℝ e (e.symm y)) huv
  change ((fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y)) u =
    ((fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y)) v at h
  simpa only [hh,ContinuousLinearMap.id_apply] using h
lemma inverse_chart_phase_covector {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (e : OpenPartialHomeomorph Base Base) (hi : ContDiff ℝ ∞ e.symm)
    (hphase : ∀ x, (e x).1 = φ x) {y : Base} (hy : y ∈ e.target) :
    pullCovector (fderiv ℝ e.symm y) (phaseDerivative φ (e.symm y)) = dx := by
  have hh : φ ∘ e.symm =ᶠ[𝓝 y] Prod.fst := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    change φ (e.symm z) = z.1
    rw [← hphase,e.right_inv hz]
  rw [← phaseDerivative_comp_smooth hφ hi]
  unfold phaseDerivative
  rw [hh.fderiv_eq,fderiv_fst]
  rfl
theorem realModeDomain_smooth_phase_chart {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (e : OpenPartialHomeomorph Base Base) (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    (hphase : ∀ x, (e x).1 = φ x)
    (hImm : ∀ x ∈ e.source, Function.Injective (fderiv ℝ F x))
    (hgood : ∀ x ∈ e.source, Good (realSecondTensor F x) (phaseDerivative φ x)) :
    RealModeDomain (F ∘ e.symm) e.target := by
  refine ⟨e.open_target,?_,?_⟩
  · intro y hy
    apply gramDet_ne_zero_of_injective
    rw [fderiv_comp y (hF.differentiable (by simp) _) (hi.differentiable (by simp) _)]
    exact (hImm _ (e.map_target hy)).comp (inverse_chart_derivative_injective e he hi hy)
  · intro y hy
    have hD := gramDet_ne_zero_of_injective (fderiv ℝ F (e.symm y)) (hImm _ (e.map_target hy))
    have hdet : coordDet (fderiv ℝ e.symm y) ≠ 0 :=
      coordDet_fderiv_ne_zero_of_local_inverse e.open_target e.open_source
        hi.contDiffOn he.contDiffOn (fun _ hz => e.map_target hz) (fun z hz => e.right_inv hz) hy
    have hq := phase_length_comp_smooth hF hi (phaseDerivative φ (e.symm y)) y hD hdet
    rw [inverse_chart_phase_covector hφ e hi hphase hy] at hq
    have hn : secondQuadratic (realSecondTensor (F ∘ e.symm) y) dy ≠ 0 := by
      simp only [dx,neg_zero] at hq
      change secondQuadratic (realSecondTensor (F ∘ e.symm) y) (0,1) ≠ 0
      rw [hq]
      exact smul_ne_zero (pow_ne_zero 2 hdet) (hgood _ (e.map_target hy)).2
    change realSecondForm (F ∘ e.symm) dy dy y ≠ 0
    rw [realSecondForm_quadratic (hF.comp hi)]
    exact hn
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes
lemma continuous_phaseDerivative {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (phaseDerivative φ) := by
  exact ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.prodMk
    ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
theorem exists_good_phase_neighborhood {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) {p : Base}
    (hImm : Function.Injective (fderiv ℝ F p))
    (hgood : Good (realSecondTensor F p) (phaseDerivative φ p)) :
    ∃ (d : OpenPartialHomeomorph Base Base) (KE KV Ω : Set Base),
      p ∈ d.source ∧ (∀ x, (d x).1 = φ x) ∧
      ContDiff ℝ ∞ d ∧ ContDiff ℝ ∞ d.symm ∧
      IsCompact KE ∧ IsCompact KV ∧ d.source ⊆ KE ∧ d.target ⊆ KV ∧ KV ⊆ Ω ∧
      RealModeDomain (F ∘ d.symm) Ω := by
  have hD := gramDet_ne_zero_of_injective (fderiv ℝ F p) hImm
  have hde : ∀ᶠ x in 𝓝 p,
      NormalFrame.gramDet (coordDeriv dx F x) (coordDeriv dy F x) ≠ 0 :=
    (continuous_gramDet_field hF).continuousAt.eventually_ne hD
  have hge := good_eventually (contDiffAt_realSecondTensor hF p hD).continuousAt
    (continuous_phaseDerivative hφ).continuousAt hgood
  obtain ⟨U,hUs,hU,hpU⟩ := mem_nhds_iff.mp (hde.and hge)
  obtain ⟨e₀,hep,hphase,he₀,hi₀⟩ := exists_extended_phase_chart hφ hgood.1
  let e := e₀.restrOpen U hU
  have hep' : p ∈ e.source := ⟨hep,hpU⟩
  have he : ContDiff ℝ ∞ e := he₀
  have hi : ContDiff ℝ ∞ e.symm := hi₀
  have hdom : RealModeDomain (F ∘ e.symm) e.target :=
    realModeDomain_smooth_phase_chart hF hφ e he hi hphase
      (fun x hx => injective_of_gramDet_ne_zero _ (hUs hx.2).1)
      (fun x hx => (hUs hx.2).2)
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp e.open_source p hep'
  let V := Metric.ball p (r/2)
  let KE := Metric.closedBall p (r/2)
  have hKE : IsCompact KE := isCompact_closedBall p (r/2)
  have hKEe : KE ⊆ e.source :=
    (Metric.closedBall_subset_ball (by linarith : r/2 < r)).trans hball
  let d := e.restrOpen V Metric.isOpen_ball
  let KV := e '' KE
  have hKV : IsCompact KV := hKE.image he.continuous
  refine ⟨d,KE,KV,e.target,?_,hphase,he,hi,hKE,hKV,?_,?_,?_,hdom⟩
  · exact ⟨hep',Metric.mem_ball_self (by linarith)⟩
  · intro x hx
    exact Metric.ball_subset_closedBall hx.2
  · intro y hy
    refine ⟨d.symm y,?_,?_⟩
    · exact Metric.ball_subset_closedBall (d.map_target hy).2
    · exact d.right_inv hy
  · rintro y ⟨x,hx,rfl⟩
    exact e.map_source (hKEe hx)
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.RealModes
open SmallModes PhaseGeometry
public def secondTensorFromJet (J : RealTwoJet) : Fin 3 → RVec 4 :=
  ![realNormalPart (J 0) (J 1) (J 2), realNormalPart (J 0) (J 1) (J 3),
    realNormalPart (J 0) (J 1) (J 4)]
@[simp] lemma secondTensorFromJet_realTwoJet (F : RField 4) (p : Base) :
    secondTensorFromJet (realTwoJet F p) = realSecondTensor F p := rfl
lemma contDiffAt_secondTensorFromJet {J : RealTwoJet}
    (hJ : NormalFrame.gramDet (J 0) (J 1) ≠ 0) :
    ContDiffAt ℝ ∞ secondTensorFromJet J := by
  have hslot (i : Fin 5) : ContDiffAt ℝ ∞ (fun K : RealTwoJet => K i) J :=
    (ContinuousLinearMap.proj i : RealTwoJet →L[ℝ] RVec 4).contDiff.contDiffAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact contDiffAt_realNormalPart (hslot 0) (hslot 1) (hslot 2) hJ
  · exact contDiffAt_realNormalPart (hslot 0) (hslot 1) (hslot 3) hJ
  · exact contDiffAt_realNormalPart (hslot 0) (hslot 1) (hslot 4) hJ
public def goodJetPhase : Set (RealTwoJet × Base) :=
  {z | NormalFrame.gramDet (z.1 0) (z.1 1) ≠ 0 ∧ Good (secondTensorFromJet z.1) z.2}
lemma isOpen_goodJetPhase : IsOpen goodJetPhase := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hd : Continuous (fun w : RealTwoJet × Base =>
      NormalFrame.gramDet (w.1 0) (w.1 1)) := by
    unfold NormalFrame.gramDet dotProduct
    fun_prop
  have hb : ContinuousAt (fun w : RealTwoJet × Base => secondTensorFromJet w.1) z :=
    (contDiffAt_secondTensorFromJet hz.1).continuousAt.comp continuous_fst.continuousAt
  exact (hd.continuousAt.eventually_ne hz.1).and
    (good_eventually hb continuous_snd.continuousAt hz.2)
theorem compact_good_phase_stability {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (K : TopologicalSpace.Compacts Base)
    (hImm : ∀ p ∈ (K : Set Base), Function.Injective (fderiv ℝ F p))
    (hgood : ∀ p ∈ (K : Set Base), Good (realSecondTensor F p) (phaseDerivative φ p)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ G : RField 4,
      (∀ p ∈ (K : Set Base), ‖realTwoJet G p - realTwoJet F p‖ < ε) →
      ∀ p ∈ (K : Set Base), Function.Injective (fderiv ℝ G p) ∧
        Good (realSecondTensor G p) (phaseDerivative φ p) := by
  let J : Base → RealTwoJet × Base := fun p => (realTwoJet F p,phaseDerivative φ p)
  have hJ : Continuous J := (contDiff_realTwoJet hF).continuous.prodMk (continuous_phaseDerivative hφ)
  have hc : IsCompact (J '' (K : Set Base)) := K.isCompact.image hJ
  have hj : J '' (K : Set Base) ⊆ goodJetPhase := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨gramDet_ne_zero_of_injective _ (hImm p hp),hgood p hp⟩
  obtain ⟨ε,hε,he⟩ := hc.exists_thickening_subset_open isOpen_goodJetPhase hj
  refine ⟨ε,hε,?_⟩
  intro G hGF p hp
  have hdist : dist (realTwoJet G p,phaseDerivative φ p) (J p) < ε := by
    dsimp only [J]
    rw [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg)]
    simpa only [dist_eq_norm] using hGF p hp
  have hmem : (realTwoJet G p,phaseDerivative φ p) ∈ goodJetPhase :=
    he (Metric.mem_thickening_iff.mpr ⟨J p,mem_image_of_mem J hp,hdist⟩)
  exact ⟨injective_of_gramDet_ne_zero _ hmem.1,hmem.2⟩
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.RealModes
open SmallModes PhaseGeometry WeightedEstimates
lemma coordDeriv_sub_smooth {F G : RField 4} (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) (v : Base) :
    coordDeriv v (F-G) = coordDeriv v F - coordDeriv v G := by
  funext p
  simp only [coordDeriv, fderiv_sub (hF.differentiable (by simp) p)
    (hG.differentiable (by simp) p), sub_apply, Pi.sub_apply]
lemma realTwoJet_sub {F G : RField 4} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    realTwoJet (F-G) = realTwoJet F - realTwoJet G := by
  have hx := coordDeriv_sub_smooth hF hG dx
  have hy := coordDeriv_sub_smooth hF hG dy
  have hxx := coordDeriv_sub_smooth (contDiff_real_coordDeriv hF dx)
    (contDiff_real_coordDeriv hG dx) dx
  have hxy := coordDeriv_sub_smooth (contDiff_real_coordDeriv hF dy)
    (contDiff_real_coordDeriv hG dy) dx
  have hyy := coordDeriv_sub_smooth (contDiff_real_coordDeriv hF dy)
    (contDiff_real_coordDeriv hG dy) dy
  funext p i
  fin_cases i <;> simp [realTwoJet,hx,hy,hxx,hxy,hyy]
lemma norm_realTwoJet_le {F : RField 4} (hF : ContDiff ℝ ∞ F) {C : ℝ} (hC : 0 ≤ C)
    (hb : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 C F) (p : Base) : ‖realTwoJet F p‖ ≤ C := by
  have h1 (v : Base) (hv : ‖v‖ = 1) : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 1 C (coordDeriv v F) := by
    change ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 1 C (fun x => fderiv ℝ F x v)
    simpa only [hv,div_one,one_mul] using hb.directional isOpen_univ zero_lt_one hF.contDiffOn v
  have h2 (v w : Base) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
      ‖coordDeriv v (coordDeriv w F) p‖ ≤ C := by
    have hd := (h1 w hw).directional isOpen_univ zero_lt_one
      (contDiff_real_coordDeriv hF w).contDiffOn v
    simpa only [coordDeriv,hv,div_one,one_mul] using hd.norm_le (mem_univ p)
  have hx : ‖dx‖ = 1 := by simp [dx]
  have hy : ‖dy‖ = 1 := by simp [dy]
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro i
  fin_cases i
  · exact (h1 dx hx).norm_le (mem_univ p)
  · exact (h1 dy hy).norm_le (mem_univ p)
  · exact h2 dx dx hx hx
  · exact h2 dx dy hx hy
  · exact h2 dy dy hy hy
theorem compact_good_phase_C2_stability {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (K : TopologicalSpace.Compacts Base)
    (hImm : ∀ p ∈ (K : Set Base), Function.Injective (fderiv ℝ F p))
    (hgood : ∀ p ∈ (K : Set Base), Good (realSecondTensor F p) (phaseDerivative φ p)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (G : RField 4), ContDiff ℝ ∞ G →
      ∀ C : ℝ, 0 ≤ C → C < ε → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 C (G-F) →
      ∀ p ∈ (K : Set Base), Function.Injective (fderiv ℝ G p) ∧
        Good (realSecondTensor G p) (phaseDerivative φ p) := by
  obtain ⟨ε,hε,he⟩ := compact_good_phase_stability hF hφ K hImm hgood
  refine ⟨ε,hε,?_⟩
  intro G hG C hC hCε hb
  apply he G
  intro p _
  have hp := norm_realTwoJet_le (hG.sub hF) hC hb p
  change ‖realTwoJet (G-F) p‖ ≤ C at hp
  rw [realTwoJet_sub hG hF] at hp
  exact hp.trans_lt hCε
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Filter TopologicalSpace
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes
public structure GoodPhaseChart (F : RField 4) (φ : Base → ℝ) where
  chart : OpenPartialHomeomorph Base Base
  phase : ∀ x, (chart x).1 = φ x
  smooth : ContDiff ℝ ∞ chart
  smoothInverse : ContDiff ℝ ∞ chart.symm
  sourceCompact : Compacts Base
  targetCompact : Compacts Base
  domain : Set Base
  sourceBound : chart.source ⊆ sourceCompact
  targetBound : chart.target ⊆ targetCompact
  targetInside : (targetCompact : Set Base) ⊆ domain
  good : RealModeDomain (F ∘ chart.symm) domain
theorem exists_goodPhaseChart {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) {p : Base}
    (hImm : Function.Injective (fderiv ℝ F p))
    (hgood : Good (realSecondTensor F p) (phaseDerivative φ p)) :
    ∃ c : GoodPhaseChart F φ, p ∈ c.chart.source := by
  obtain ⟨d,KE,KV,Ω,hp,hphase,he,hi,hKE,hKV,hsource,htarget,hinside,hdom⟩ :=
    exists_good_phase_neighborhood hF hφ hImm hgood
  exact ⟨⟨d,hphase,he,hi,⟨KE,hKE⟩,⟨KV,hKV⟩,Ω,hsource,htarget,hinside,hdom⟩,hp⟩
theorem finite_good_phase_cover {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (K : Compacts Base)
    (hImm : ∀ p ∈ (K : Set Base), Function.Injective (fderiv ℝ F p))
    (hgood : ∀ p ∈ (K : Set Base), Good (realSecondTensor F p) (phaseDerivative φ p)) :
    ∃ (t : Finset K) (c : t → GoodPhaseChart F φ),
      (K : Set Base) ⊆ ⋃ i : t, (c i).chart.source := by
  classical
  choose c hc using fun p : K => exists_goodPhaseChart hF hφ (hImm p p.property) (hgood p p.property)
  have hcover : (K : Set Base) ⊆ ⋃ p : K, (c p).chart.source := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hc ⟨p,hp⟩⟩
  obtain ⟨t,ht⟩ := K.isCompact.elim_finite_subcover (fun p : K => (c p).chart.source)
    (fun p => (c p).chart.open_source) hcover
  refine ⟨t,fun i => c i.val,?_⟩
  intro p hp
  obtain ⟨i,hit,hi⟩ := mem_iUnion₂.mp (ht hp)
  exact mem_iUnion.mpr ⟨⟨i,hit⟩,hi⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.WeightedEstimates
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem compact_local_weighted_bound {V Ω K : Set E}
    (hV : IsOpen V) (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hVK : V ⊆ K) (hKΩ : K ⊆ Ω) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f Ω) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → WeightedBound V s m C f := by
  obtain ⟨C,hC,hb⟩ := compact_coefficient_bound hΩ.uniqueDiffOn hK hKΩ hf m
  refine ⟨C,hC,?_⟩
  intro s hs hs1 j hj x hx
  rw [iteratedFDerivWithin_of_isOpen j hV hx]
  have hh := hb j hj x (hVK hx)
  rw [iteratedFDerivWithin_of_isOpen j hΩ (hKΩ (hVK hx))] at hh
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs hs1)).trans hh
end ClosedSurfaceR4.WeightedEstimates
end
end
end OAI

namespace OAI.SM
open scoped Classical ContDiff Topology
open Bundle Manifold
public def m4 : Prop := ∀ {F : OAI.ClosedSurfaceR4.RealModes.RField 4}, ContDiff ℝ ∞ F → ∀ {φ : OAI.ClosedSurfaceR4.SmallModes.Base → ℝ}, ContDiff ℝ ∞ φ → ∀ (K : TopologicalSpace.Compacts OAI.ClosedSurfaceR4.SmallModes.Base), (∀ p ∈ ↑K, Function.Injective ⇑(fderiv ℝ F p)) → (∀ p ∈ ↑K, OAI.ClosedSurfaceR4.PhaseGeometry.Good (OAI.ClosedSurfaceR4.RealModes.realSecondTensor F p) (OAI.ClosedSurfaceR4.phaseDerivative φ p)) → ∃ (t : Finset K) (c : t → OAI.ClosedSurfaceR4.PhaseGeometry.GoodPhaseChart F φ), (K : Set OAI.ClosedSurfaceR4.SmallModes.Base) ⊆ ⋃ i : t, (c i).chart.source
end OAI.SM

section
open Bundle Manifold
open scoped ContDiff
namespace OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.SM.m4
def H2 : Prop := OAI.SM.m1 → OAI.SM.m2 → OAI.SM.m3 → OAI.SM.m4 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace OMA.S_mo_78026.Plane M] [IsManifold OMA.S_mo_78026.I₂ ∞ M] [CompactSpace M] (g : Bundle.ContMDiffRiemannianMetric OMA.S_mo_78026.I₂ ∞ OMA.S_mo_78026.Plane (fun p : M ↦ TangentSpace OMA.S_mo_78026.I₂ p)), ∃ F : M → OMA.S_mo_78026.Space, ContMDiff OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ ∞ F ∧ (∀ p, Function.Injective (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p)) ∧ ∀ p (v w : TangentSpace OMA.S_mo_78026.I₂ p), @inner ℝ OMA.S_mo_78026.Space _ (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p v) (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p w) = g.inner p v w
theorem main : H1 → H2 → OMA.R_mo_78026_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 => h a0 a1 a2 hk
end OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1
end
