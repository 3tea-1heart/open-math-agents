import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H2_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @Alex-Bouchet

/-!
# From state-dependent sampling to a common Euclidean block

The parent step by @ilakkmanoharan asks for a half-contraction at every
multiple of one time, simultaneously for all states in the orthogonal sector.
Here each state need only pass one of countably many sampling schedules.
For example, polynomial decay with any state-dependent positive exponent
suffices by using schedules s k n = (n+1)^(k+1). The constants need not be
uniform either. The test must hold on the entire closed sector.

The second step is independent of the field theory. For fixed schedule and
integer bound the good vectors form a closed set. Baire should give a ball
in one such set. Taking differences in the ball bounds the restricted
operator norms along that row by a constant times 1/sqrt(n+1). A nonzero
idempotent preserving the sector has restricted norm at least one.

We prove the transfer using @William7743's YMTime results about invariant
subspaces and spectral projections. No choice of schedules or decay
estimate for a Yang–Mills theory is asserted here.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

/-- Only one row of the time array needs to work for a given vector. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    ∃ s : ℕ → ℕ → ℝ, (∀ k n, 0 < s k n) ∧ ∀ v : T.H.carrier,
      (∀ (l : T.labels.carrier) (f : TestFunction),
        inner ℂ (T.theory.fields.field l f T.theory.fields.vacuum).1 v = 0) →
      inner ℂ T.theory.fields.vacuum.1 v = 0 →
      ∃ (k : ℕ) (M : ℝ), ∀ n : ℕ,
        ((n : ℝ) + 1) * (∫ p, Real.exp (-(s k n) * |time p|)
          ∂(T.theory.energyMomentum.diagonal v)) ≤ M

/-- A countable family of rows of idempotents on a closed sector.
Neither self-adjointness nor monotonicity of the rows is required. -/
def H2 : Prop :=
  ∀ (H : YangMills.HilbertSpace) (V : Submodule ℂ H.carrier) (P : ℕ → ℕ → H.Operator),
    IsClosed (V : Set H.carrier) →
    (∀ k n v, v ∈ V → P k n v ∈ V) →
    (∀ k n v, P k n (P k n v) = P k n v) →
    (∀ v ∈ V, ∃ (k : ℕ) (M : ℝ), ∀ n : ℕ,
      ((n : ℝ) + 1) * ‖P k n v‖ ^ 2 ≤ M) →
    ∃ k n, ∀ v ∈ V, P k n v = 0

variable {H : YangMills.HilbertSpace} {L : FieldLabels}

lemma weight_integrable (μ : Measure Spacetime) [IsFiniteMeasure μ]
    (s : ℝ) (hs : 0 ≤ s) :
    Integrable (fun p => Real.exp (-s * |time p|)) μ := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
  · unfold time
    fun_prop
  · filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (abs_nonneg _))

lemma slab_measurable (s : ℝ) : MeasurableSet {p : Spacetime | s * |time p| < 1} := by
  have ht : Continuous time := (EuclideanSpace.proj timeAxis).continuous
  exact measurableSet_lt (measurable_const.mul ht.abs.measurable) measurable_const

/-- A low-energy projection has squared norm bounded by one Laplace sample. -/
lemma slab_bound (W : WightmanTheory H L) (v : H.carrier) (s : ℝ) (hs : 0 < s) :
    ‖W.energyMomentum.projection {p | s * |time p| < 1} v‖ ^ 2 * Real.exp (-1) ≤
      ∫ p, Real.exp (-s * |time p|) ∂(W.energyMomentum.diagonal v) := by
  let A : Set Spacetime := {p | s * |time p| < 1}
  let μ := W.energyMomentum.diagonal v
  have hm : MeasurableSet A := slab_measurable s
  have he : ‖W.energyMomentum.projection A v‖ ^ 2 = μ.real A := by
    apply Complex.ofReal_injective
    unfold μ
    have hadj := (W.energyMomentum.projection A).adjoint_inner_left
      (W.energyMomentum.projection A v) v
    rw [W.energyMomentum.selfAdjoint hm] at hadj
    rw [← ContinuousLinearMap.comp_apply, W.energyMomentum.intersection hm hm, inter_self,
      inner_self_eq_norm_sq_to_K] at hadj
    rw [W.energyMomentum.diagonalIdentity hm, Complex.ofReal_pow]
    exact hadj
  have hi := weight_integrable μ s hs.le
  change ‖W.energyMomentum.projection A v‖ ^ 2 * Real.exp (-1) ≤ _
  rw [he, ← smul_eq_mul, ← setIntegral_const]
  calc
    _ ≤ ∫ p in A, Real.exp (-s * |time p|) ∂μ := by
      apply integral_mono_ae (integrable_const _) hi.integrableOn
      filter_upwards [ae_restrict_mem hm] with p hp
      apply Real.exp_le_exp.mpr
      rw [neg_mul]
      exact neg_le_neg (le_of_lt hp)
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ fun _ => (Real.exp_pos _).le)

/-- Once one slab vanishes, the same time works for every sample index. -/
lemma blocks_of_slab (W : WightmanTheory H L) (v : H.carrier) (s : ℝ) (hs : 0 < s)
    (hz : W.energyMomentum.projection {p | s * |time p| < 1} v = 0) (n : ℕ) :
    (∫ p, Real.exp (-((n+1 : ℕ) : ℝ) * s * |time p|) ∂(W.energyMomentum.diagonal v)) ≤
      (1/2 : ℝ) * (∫ p, Real.exp (-(n : ℝ) * s * |time p|) ∂(W.energyMomentum.diagonal v)) := by
  let μ := W.energyMomentum.diagonal v
  have ha : ∀ᵐ p ∂μ, 1 ≤ s * |time p| := by
    rw [ae_iff]
    simp only [not_le]
    apply YMTime.diagonal_null W v (slab_measurable s)
    rw [hz, inner_zero_right]
  have hi (m : ℕ) : Integrable (fun p => Real.exp (-(m : ℝ) * s * |time p|)) μ := by
    simpa only [neg_mul] using weight_integrable μ ((m : ℝ) * s) (by positivity)
  rw [← integral_const_mul]
  refine integral_mono_ae (hi (n+1)) ((hi n).const_mul _) ?_
  filter_upwards [ha] with p hp
  have hw : Real.exp (-s * |time p|) ≤ 1 / 2 := by
    refine le_trans (Real.exp_le_exp.mpr ?_) Real.exp_neg_one_lt_half.le
    rw [neg_mul]
    exact neg_le_neg hp
  rw [show -((n+1 : ℕ) : ℝ) * s * |time p| =
      -s * |time p| + -(n : ℝ) * s * |time p| by push_cast; ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hsample hcat g C order T hn hg hc ho hp hf hs
  obtain ⟨s, hpos, hrow⟩ := hsample g C order T hn hg hc ho hp hf hs
  let W := T.theory
  let Ω := W.fields.vacuum.1
  let U := Submodule.span ℂ (Set.range fun z : T.labels.carrier × TestFunction =>
    (W.fields.field z.1 z.2 W.fields.vacuum).1)
  let D := Submodule.span ℂ ({Ω} : Set T.H.carrier)
  let V := Uᗮ ⊓ Dᗮ
  have hw : W.Axioms := hp.reconstruction.wightman
  have hclosed : IsClosed (V : Set T.H.carrier) :=
    U.isClosed_orthogonal.inter D.isClosed_orthogonal
  have hu : ∀ x v, v ∈ Uᗮ → W.translations.operator x v ∈ Uᗮ := by
    rw [← Submodule.orthogonal_closure U]
    exact YMTime.perp_invariant W _ (YMTime.sector_invariant W hw.w2)
  have hd : ∀ x v, v ∈ Dᗮ → W.translations.operator x v ∈ Dᗮ := by
    apply YMTime.perp_invariant
    intro x v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hvac : W.translations.operator x Ω = Ω := by
      rw [← W.translationCompatibility]
      exact hw.w2.vacuumInvariant _
    rw [map_smul, hvac]
    exact D.smul_mem c (Submodule.mem_span_singleton_self Ω)
  have hinv : ∀ x v, v ∈ V → W.translations.operator x v ∈ V :=
    fun x v hv => ⟨hu x v hv.1, hd x v hv.2⟩
  let A (k n : ℕ) := {p : Spacetime | s k n * |time p| < 1}
  let P (k n : ℕ) := W.energyMomentum.projection (A k n)
  have hmap : ∀ k n v, v ∈ V → P k n v ∈ V :=
    fun k n => YMTime.projection_mem W hw.w0 V hclosed hinv (A k n) (slab_measurable _)
  have hid : ∀ k n v, P k n (P k n v) = P k n v := by
    intro k n v
    have hm : MeasurableSet (A k n) := slab_measurable _
    unfold P
    rw [← ContinuousLinearMap.comp_apply, W.energyMomentum.intersection hm hm, inter_self]
  have hb : ∀ v ∈ V, ∃ (k : ℕ) (M : ℝ), ∀ n : ℕ,
      ((n : ℝ) + 1) * ‖P k n v‖ ^ 2 ≤ M := by
    intro v hv
    have hvf : ∀ (l : T.labels.carrier) (f : TestFunction),
        inner ℂ (W.fields.field l f W.fields.vacuum).1 v = 0 := by
      intro l f
      apply (U.mem_orthogonal v).mp hv.1
      exact Submodule.subset_span ⟨(l, f), rfl⟩
    have hv0 : inner ℂ Ω v = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv.2
    obtain ⟨k, M, hM⟩ := hrow v hvf hv0
    refine ⟨k, M / Real.exp (-1), fun n => ?_⟩
    rw [le_div_iff₀ (Real.exp_pos _), mul_assoc]
    exact (mul_le_mul_of_nonneg_left (slab_bound W v (s k n) (hpos k n))
      (show 0 ≤ (n : ℝ) + 1 by positivity)).trans (hM n)
  obtain ⟨k, n, hz⟩ := hcat T.H V P hclosed hmap hid hb
  refine ⟨s k n, hpos k n, ?_⟩
  intro v hvf hv0
  have hle : U ≤ (Submodule.span ℂ ({v} : Set T.H.carrier))ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨l, f⟩, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hvf l f)
  have hv : v ∈ V := by
    refine ⟨(U.mem_orthogonal v).mpr ?_, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv0⟩
    intro u hu'
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hu')
  exact blocks_of_slab W v (s k n) (hpos k n) (hz v hv)

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H2_R1_H1_R1
