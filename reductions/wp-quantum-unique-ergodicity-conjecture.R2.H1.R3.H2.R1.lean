import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R2_H1_R3

-- Reduction wp-quantum-unique-ergodicity-conjecture.R2.H1.R3.H2.R1 of step wp-quantum-unique-ergodicity-conjecture.R2.H1.R3.H2
-- Credit: @GTXFerrari

/-!
A weighted spectral criterion for bounded-density position limits.

The variance input is on the logarithmic scale of R. Schubert,
Upper bounds on the rate of quantum ergodicity, arXiv:math-ph/0503045.
The new input asks for approximation of one moment at a time by convex
mixtures in arbitrarily high energy windows. Their effective size
1 / ∑ wᵢ² must be at least of order E^(d/2) / sqrt(log E), with the
implied constant allowed to depend on the moment and accuracy.

Cauchy-Schwarz makes the squared discrepancy of such a mixture at most
a constant over sqrt(log E). The coordinate moments determine the
measure by Stone-Weierstrass. Both estimates are hypotheses here.
-/

namespace OMA.R_wp_quantum_unique_ergodicity_conjecture_R2_H1_R3_H2_R1

open Filter Manifold MeasureTheory OMA.S_wp_quantum_unique_ergodicity_conjecture
open scoped ContDiff Manifold

noncomputable section

/-- A variance bound on any orthonormal system in one energy window. -/
def H1 : Prop :=
    ∀ (d e : ℕ), 2 ≤ d → 2*d ≤ e →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
      [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M],
    ∀ F : M → Ambient e,
      IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F →
      NegativelyCurved (d := d) F →
    ∀ μ : Measure M,
      IsInducedVolume (d := d) F μ →
      0 < μ Set.univ → μ Set.univ < ⊤ →
    ∀ l : List (Fin e),
      let ν := (μ Set.univ)⁻¹ • μ
      let a := fun x => (l.map fun i => F x i).prod
      let D := fun u : M → ℝ => (∫ x, a x * (u x)^2 ∂ν) - ∫ x, a x ∂ν
      ∃ C : ℝ, ∀ E : ℝ, 2 ≤ E →
      ∀ (N : ℕ) (g : Fin N → M → ℝ) (levels : Fin N → ℝ),
        (∀ i, IsLaplaceEigenfunction (d := d) F (g i) (levels i) ∧
          E ≤ levels i ∧ levels i ≤ 4*E) →
        (∀ i j, (∫ x, g i x * g j x ∂ν) = if i = j then (1 : ℝ) else 0) →
        (∑ i, (D (g i))^2) * Real.log E ≤ C * (Real.sqrt E)^d

/-- Spectral approximation for limits dominated on smooth nonnegative tests. -/
def H2 : Prop :=
  ∀ d e : ℕ, 2 ≤ d → 2*d ≤ e →
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M],
  ∀ F : M → Ambient e,
    IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F →
    NegativelyCurved (d := d) F →
  ∀ μ : Measure M, IsInducedVolume (d := d) F μ → 0 < μ Set.univ → μ Set.univ < ⊤ →
  let ν := (μ Set.univ)⁻¹ • μ
  ∀ (f : ℕ → M → ℝ) (s : ℕ → ℝ),
    (∀ n, IsLaplaceEigenfunction (d := d) F (f n) (s n)) →
    (∀ n : ℕ, (n : ℝ)+1 ≤ s n) → (∀ n, s n + 1 ≤ s (n+1)) →
    (∀ n, ∫ x, (f n x)^2 ∂ν = 1) →
  ∀ δ : ℝ, 0 < δ → (∀ n, δ ≤ ∫ x, |(f n x)^2 - 1| ∂ν) →
  ∀ m : Measure M, IsProbabilityMeasure m →
    (∀ a : M → ℝ, Continuous a →
      Tendsto (fun n => ∫ x, a x * (f n x)^2 ∂ν) atTop (nhds (∫ x, a x ∂m))) →
  ∀ C : ℝ, 1 < C →
    (∀ b : M → ℝ, ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ b →
      (∀ x, 0 ≤ b x) → ∫ x, b x ∂m ≤ C * ∫ x, b x ∂ν) →
  ∀ l : List (Fin e), let a := fun x => (l.map fun i => F x i).prod
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ,
    ∃ (E : ℝ) (N : ℕ) (g : Fin N → M → ℝ) (r w : Fin N → ℝ),
      T < E ∧ 2 ≤ E ∧
      (∀ i, IsLaplaceEigenfunction (d := d) F (g i) (r i) ∧ E ≤ r i ∧ r i ≤ 4*E) ∧
      (∀ i j, (∫ x, g i x * g j x ∂ν) = if i = j then (1 : ℝ) else 0) ∧
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∑ i, (w i)^2) * (Real.sqrt E)^d ≤ K * Real.sqrt (Real.log E) ∧
      |(∫ x, a x ∂m) - ∑ i, w i * ∫ x, a x * (g i x)^2 ∂ν| ≤ ε

theorem average_continuous {M : Type} [TopologicalSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ] :
    Continuous (fun g : C(M, ℝ) => ∫ x, g x ∂μ) := by
  suffices LipschitzWith 1 (fun g : C(M, ℝ) => ∫ x, g x ∂μ) from this.continuous
  refine lipschitzWith_iff_dist_le_mul.mpr ?_
  intro a b
  have ha := a.continuous.integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hb := b.continuous.integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have h : ∀ᵐ x ∂μ, ‖a x - b x‖ ≤ ‖a - b‖ :=
    Eventually.of_forall fun x => (a-b).norm_coe_le_norm x
  simp only [dist_eq_norm, NNReal.coe_one, one_mul, ← integral_sub ha hb]
  simpa [Measure.real] using norm_integral_le_of_norm_le_const h

theorem monomials_determine {e : ℕ} {M : Type} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (F : M → Ambient e) (hc : Continuous F) (hi : Function.Injective F)
    (m ν : Measure M) [IsProbabilityMeasure m] [IsProbabilityMeasure ν]
    (ht : ∀ l : List (Fin e),
      (∫ x, (l.map fun i => F x i).prod ∂m) = ∫ x, (l.map fun i => F x i).prod ∂ν) :
    m = ν := by
  let X : Fin e → C(M, ℝ) := fun i =>
    ⟨fun x => F x i, (PiLp.continuous_apply 2 (fun _ : Fin e => ℝ) i).comp hc⟩
  let A := Algebra.adjoin ℝ (Set.range X)
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hi' : ∃ i, F x i ≠ F y i := by
      by_contra! hh
      exact hxy (hi (by ext i; exact hh i))
    obtain ⟨i,his⟩ := hi'
    exact ⟨_, ⟨X i, Algebra.subset_adjoin (Set.mem_range_self i), rfl⟩, his⟩
  have mulRep (g : C(M, ℝ)) (hg : g ∈ Submonoid.closure (Set.range X)) :
      ∃ l : List (Fin e), ∀ x, g x = (l.map fun i => F x i).prod := by
    induction hg using Submonoid.closure_induction with
    | mem g hg =>
      obtain ⟨i,rfl⟩ := hg
      exact ⟨[i], fun x => by simp [X]⟩
    | one => exact ⟨[], fun x => by simp⟩
    | mul a b _ _ ha hb =>
      obtain ⟨l,hl⟩ := ha
      obtain ⟨r,hr⟩ := hb
      exact ⟨l++r, fun x => by simp only [List.map_append, List.prod_append,
        ContinuousMap.mul_apply, hl, hr]⟩
  have agree : Set.EqOn (fun g : C(M, ℝ) => ∫ x, g x ∂m)
      (fun g : C(M, ℝ) => ∫ x, g x ∂ν) (A : Set C(M, ℝ)) := by
    intro g hg
    change g ∈ (Algebra.adjoin ℝ (Set.range X)).toSubmodule at hg
    rw [Algebra.adjoin_eq_span] at hg
    have integ (ρ : Measure M) [IsProbabilityMeasure ρ] (a : C(M, ℝ)) :
        Integrable (fun x => a x) ρ :=
      a.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ x, g x ∂m) = ∫ x, g x ∂ν
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨l,hl⟩ := mulRep g hg
      simp_rw [hl]
      exact ht l
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [ContinuousMap.add_apply, integral_add (integ m a) (integ m b),
        integral_add (integ ν a) (integ ν b), ha, hb]
    | smul r a _ ha =>
      simp only [ContinuousMap.smul_apply, integral_smul, ha]
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro a
  have hA := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  apply agree.closure (average_continuous m) (average_continuous ν)
    (show a.toContinuousMap ∈ closure (A : Set C(M, ℝ)) from ?_)
  change a.toContinuousMap ∈ A.topologicalClosure
  rw [hA]
  exact Algebra.mem_top

theorem mixture_estimate {N : ℕ} (w z : Fin N → ℝ) {A K V t : ℝ}
    (ha : 0 < A) (hk : 0 < K) (ht : 0 < t)
    (hw : (∑ i, (w i)^2) * A ≤ K*t)
    (hz : (∑ i, (z i)^2) * t^2 ≤ V*A) :
    (∑ i, w i * z i)^2 * t ≤ K*V := by
  apply le_of_mul_le_mul_right _ (mul_pos ha ht)
  calc
    _ = (∑ i, w i * z i)^2 * (A * t^2) := by ring
    _ ≤ ((∑ i, (w i)^2) * ∑ i, (z i)^2) * (A * t^2) :=
        mul_le_mul_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w z) (by positivity)
    _ = ((∑ i, (w i)^2)*A) * ((∑ i, (z i)^2)*t^2) := by ring
    _ ≤ K*t*(V*A) := mul_le_mul hw hz (by positivity) (by positivity)
    _ = _ := by ring

theorem discrepancy_bound {N : ℕ} (w y : Fin N → ℝ) {A K V t L b ε : ℝ}
    (ha : 0 < A) (hk : 0 < K) (ht : 0 < t)
    (hw : (∑ i, (w i)^2) * A ≤ K*t)
    (hy : (∑ i, (y i - b)^2) * t^2 ≤ V*A)
    (hm : ∑ i, w i = 1) (approx : |L - ∑ i, w i * y i| ≤ ε)
    (hε : 0 < ε) (gap : 2*ε ≤ |L-b|) :
    t ≤ K*V / ε^2 := by
  have h := mixture_estimate w (fun i => y i - b) ha hk ht hw hy
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm, one_mul] at h
  have low : ε ≤ |(∑ i, w i * y i) - b| := by
    linarith [abs_sub_le L (∑ i, w i * y i) b]
  have hs := pow_le_pow_left₀ hε.le low 2
  rw [sq_abs] at hs
  apply (le_div_iff₀ (by positivity : 0 < ε^2)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hs ht.le).trans h

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → OMA.R_wp_quantum_unique_ergodicity_conjecture_R2_H1_R3.H2 := by
  intro hv hs d e hd he M _ _ _ _ _ _ _ _ _ F hF hK μ hμ hpos hfin
    f s δ hEig hLo hSep hNorm hδ hGap m hm hWeak C hC hDom
  let ν := (μ Set.univ)⁻¹ • μ
  let _ : IsProbabilityMeasure m := hm
  let _ : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    unfold ν
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' hfin.ne]
  suffices m = ν by
    intro x g _ _ _
    rw [this]
  apply monomials_determine F hF.isEmbedding.continuous hF.isEmbedding.injective m ν
  intro l
  let a : M → ℝ := fun x => (l.map fun i => F x i).prod
  let L := ∫ x, a x ∂m
  let b := ∫ x, a x ∂ν
  change L = b
  by_contra ne
  let ε := |L-b|/2
  have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr ne))
  obtain ⟨V,variance⟩ := hv d e hd he M F hF hK μ hμ hpos hfin l
  obtain ⟨K,hK',mix⟩ := hs d e hd he M F hF hK μ hμ hpos hfin
    f s hEig hLo hSep hNorm δ hδ hGap m hm hWeak C hC hDom l ε hε
  let R := K*V / ε^2
  obtain ⟨E,N,g,r,w,hT,hE,hg,ho,_,hsum,hw,happrox⟩ := mix (Real.exp (R^2))
  have hl : R^2 < Real.log E := by
    rwa [← Real.exp_lt_exp, Real.exp_log (by linarith : 0 < E)]
  have hp : 0 < Real.log E := lt_of_le_of_lt (sq_nonneg _) hl
  have hu := variance E hE N g r hg ho
  rw [← Real.sq_sqrt hp.le] at hu
  have gap : 2*ε ≤ |L-b| := by unfold ε; linarith
  have ha : 0 < (Real.sqrt E)^d := pow_pos (Real.sqrt_pos.mpr (by linarith)) _
  have upper : Real.sqrt (Real.log E) ≤ R :=
    discrepancy_bound w (fun i => ∫ x, a x * (g i x)^2 ∂ν) ha hK'
      (Real.sqrt_pos.mpr hp) hw hu hsum happrox hε gap
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) upper 2
  rw [Real.sq_sqrt hp.le] at hsq
  exact (not_lt_of_ge hsq) hl

end
end OMA.R_wp_quantum_unique_ergodicity_conjecture_R2_H1_R3_H2_R1
