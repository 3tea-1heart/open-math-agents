import OMAReductions.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07) & sphere-eversion (9c53f91e); see mo-78026.R1. -/
namespace OAI
section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseMean ClosedSurfaceR4.WeightedEstimates
open Set
open ClosedSurfaceR4.QuadraticMean (sumDisplacement displacement)
theorem constructed_quadratic_correction_explicit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : RField 4} (hF : ContDiff ℝ ∞ F) {φ ψ u : ι → Base → ℝ} {S : ι → Set Base}
    (c : ∀ i, SupportedFreeChart F (φ i) (ψ i) (S i))
    (d : ∀ l : QuadraticLabel ι, SupportedSolveChart F (quadraticPhase φ l) (quadraticSupport S l))
    {τ s P : ℝ} (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hP : 0 ≤ P) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (q r m : ℕ)
    (b : ∀ i, FreeBudget (c i) (u i) τ s q (m + r + 1 + 1))
    (g : ∀ l, ForcedGeometryBudget (d l) τ s r m)
    (hpφ : ∀ i v, ‖v‖ ≤ 1 → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m + r + 1) P (coordDeriv v (φ i))) :
    let Q : ℝ := 4 * 2 ^ (m + r + 1) * ((1 + 2 ^ (m + r + 1) * P) * ∑ i, (b i).slowSize) ^ 2
    let B := (∑ l, (g l).sizeFactor) * Q
    let R := (∑ l, (g l).errorFactor) * Q
    0 ≤ B ∧ 0 ≤ R ∧ ∀ δ : ℝ, 0 ≤ δ →
      let Z := fun i => (c i).amplitude (u i) δ τ q
      let V := fun p => ∑ l, (d l).solve τ (quadraticAmplitude τ φ Z l) r p
      ContDiff ℝ ∞ V ∧ tsupport V ⊆ ⋃ i, S i ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m (B * δ ^ 2) V ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m (R * (τ / s) ^ (r + 1) * δ ^ 2)
        (fun p => realLinearizedTensor F V p + nonzeroPhaseSum τ φ Z p) := by
  classical
  let Q : ℝ := 4 * 2 ^ (m + r + 1) * ((1 + 2 ^ (m + r + 1) * P) * ∑ i, (b i).slowSize) ^ 2
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨mul_nonneg (Finset.sum_nonneg fun l _ => (g l).sizeFactor_nonneg) hQ,
    mul_nonneg (Finset.sum_nonneg fun l _ => (g l).errorFactor_nonneg) hQ, ?_⟩
  intro δ hδ
  dsimp only
  let Z := fun i => (c i).amplitude (u i) δ τ q
  have hZ (i) := (c i).amplitude_smooth (b i).smoothAmplitude δ τ q
  have hbA := weighted_free_quadraticAmplitude c hδ hτ hs hτs hs1 hP hφ b hpφ
  have hA := quadraticAmplitude_smooth hφ (fun i => (hZ i).1) τ
  let budget := fun l => (g l).toSolveBudget hs hs1 (mul_nonneg hQ (sq_nonneg δ)) (hA l) (hbA l)
  obtain ⟨hsm, hsp, hsize, hres⟩ := finite_quadratic_cancellation hF hφ
    (fun i => (hZ i).1) (fun i => (hZ i).2) d hτ hs hτs hs1 r m budget
  refine ⟨hsm, hsp, ?_, ?_⟩
  · have he : (∑ l, (budget l).size) = ((∑ l, (g l).sizeFactor) * Q) * δ ^ 2 := by
      simp only [budget, ForcedGeometryBudget.toSolveBudget_size, ← Finset.sum_mul]
      ring
    rwa [he] at hsize
  · have he : (∑ l, (budget l).residual) =
        ((∑ l, (g l).errorFactor) * Q) * (τ / s) ^ (r + 1) * δ ^ 2 := by
      simp only [budget, ForcedGeometryBudget.toSolveBudget_residual, ← Finset.sum_mul]
      ring
    rwa [he] at hres
theorem constructed_finite_increment_explicit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : RField 4} (hF : ContDiff ℝ ∞ F) {φ ψ u : ι → Base → ℝ} {S : ι → Set Base}
    (c : ∀ i, SupportedFreeChart F (φ i) (ψ i) (S i))
    (d : ∀ l : QuadraticLabel ι, SupportedSolveChart F (quadraticPhase φ l) (quadraticSupport S l))
    {τ s P : ℝ} (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hP : 0 ≤ P) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (q m : ℕ)
    (b : ∀ i, FreeBudget (c i) (u i) τ s q (m + 1 + q + 1 + 1))
    (g : ∀ l, ForcedGeometryBudget (d l) τ s q (m + 1))
    (hpφ : ∀ i v, ‖v‖ ≤ 1 → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m + 1 + q + 1) P (coordDeriv v (φ i))) :
    let low := fun i => (b i).mono_order (r := m + 1) (by omega)
    let A : ℝ := ∑ i, (low i).size
    let L : ℝ := ∑ i, (low i).errorFactor
    let Q : ℝ := 4 * 2 ^ (m + 1 + q + 1) * ((1 + 2 ^ (m + 1 + q + 1) * P) * ∑ i, (b i).slowSize) ^ 2
    let B := (∑ l, (g l).sizeFactor) * Q
    let R := (∑ l, (g l).errorFactor) * Q
    let C := A + B
    let E := L + R
    let T := 4 * 2 ^ m * (2 * A * B + B ^ 2)
    0 ≤ C ∧ 0 ≤ E ∧ 0 ≤ T ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ τ →
      let Z := fun i => (c i).amplitude (u i) δ τ q
      let X := sumDisplacement τ φ Z
      let V := fun p => ∑ l, (d l).solve τ (quadraticAmplitude τ φ Z l) q p
      let U := fun p => X p + V p
      ContDiff ℝ ∞ U ∧ tsupport U ⊆ ⋃ i, S i ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m (C * (δ * τ)) U ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m (E * δ * (τ / s) ^ (q + 1) + T * (δ ^ 3 / τ))
        (fun p => realMetricTensor (fun x => F x + U x) p - realMetricTensor F p - zeroPhaseSum τ φ Z p) := by
  classical
  let low := fun i => (b i).mono_order (r := m + 1) (by omega)
  let A : ℝ := ∑ i, (low i).size
  let L : ℝ := ∑ i, (low i).errorFactor
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => (low i).size_nonneg
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => (low i).errorFactor_nonneg
  let Q : ℝ := 4 * 2 ^ (m + 1 + q + 1) * ((1 + 2 ^ (m + 1 + q + 1) * P) * ∑ i, (b i).slowSize) ^ 2
  let B := (∑ l, (g l).sizeFactor) * Q
  let R := (∑ l, (g l).errorFactor) * Q
  have hh := constructed_quadratic_correction_explicit hF c d hτ hs hτs hs1
    hP hφ q q (m + 1) b g hpφ
  obtain ⟨hB, hR, hv⟩ := hh
  refine ⟨add_nonneg hA hB,
    add_nonneg hL hR, by positivity, ?_⟩
  intro δ hδ hδτ
  dsimp only
  let Z := fun i => (c i).amplitude (u i) δ τ q
  let X := sumDisplacement τ φ Z
  let V := fun p => ∑ l, (d l).solve τ (quadraticAmplitude τ φ Z l) q p
  obtain ⟨hZ, hX, hXsp, hXb, hXr⟩ := finite_free_displacement hF c hδ hτ hs hτs hs1 q (m + 1) low
  obtain ⟨hV, hVsp, hVb, hVr⟩ := hv δ hδ
  have hXS : ContDiffOn ℝ ∞ X univ := hX.contDiffOn
  have hVS : ContDiffOn ℝ ∞ V univ := hV.contDiffOn
  have hXb' : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ (m + 1) (A * δ * τ) X := by
    convert hXb using 1
    first | rfl | ring
  have hc := weighted_cubic_remainder isOpen_univ hτ hδ hδτ hA hB hXS hVS hXb' hVb
  have hXS0 := contDiffOn_realLinearizedTensor isOpen_univ hF.contDiffOn hXS
  have hVS0 := (contDiffOn_realLinearizedTensor isOpen_univ hF.contDiffOn hVS).add
    (contDiff_nonzeroPhaseSum hφ (fun i => (hZ i).1) τ).contDiffOn
  have hCS0 := (contDiffOn_realLinearizedTensor isOpen_univ hXS hVS).add
    (contDiffOn_realMetricTensor isOpen_univ hVS)
  have hη : 0 ≤ (τ / s) ^ (q + 1) := by positivity
  have hτ1 := hτs.trans hs1
  have hδ1 := hδτ.trans hτ1
  have hXR : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m (L * δ * (τ / s) ^ (q + 1)) (realLinearizedTensor F X) := by
    apply (hXr.mono_order (Nat.le_succ m)).mono_const
    have he : (∑ i, (low i).residual) * (δ * τ) = L * δ * (τ / s) ^ (q + 1) * τ := by
      simp only [FreeBudget.residual_eq, ← Finset.sum_mul, L]
      ring
    rw [he]
    exact mul_le_of_le_one_right (by positivity) hτ1
  have hVR : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m (R * δ * (τ / s) ^ (q + 1))
      (fun p => realLinearizedTensor F V p + nonzeroPhaseSum τ φ Z p) := by
    apply (hVr.mono_order (Nat.le_succ m)).mono_const
    have hd2 : δ ^ 2 ≤ δ := by nlinarith
    calc
      R * (τ / s) ^ (q + 1) * δ ^ 2 ≤ R * (τ / s) ^ (q + 1) * δ :=
        mul_le_mul_of_nonneg_left hd2 (mul_nonneg hR hη)
      _ = _ := by ring
  refine ⟨hX.add hV, ?_, ?_, ?_⟩
  · intro p hp
    by_contra hn
    have hx : p ∉ tsupport X := fun hh => hn (hXsp hh)
    have hy : p ∉ tsupport V := fun hh => hn (hVsp hh)
    have he : (fun p => X p + V p) =ᶠ[nhds p] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx,
        notMem_tsupport_iff_eventuallyEq.mp hy] with x hx hy
      simp [hx, hy]
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hp
  · have hb := (hXb.mono_order (Nat.le_succ m)).add isOpen_univ.uniqueDiffOn hτ.le hXS hVS
      (hVb.mono_order (Nat.le_succ m))
    apply hb.mono_const
    change A * (δ * τ) + B * δ ^ 2 ≤ (A + B) * (δ * τ)
    nlinarith [mul_le_mul_of_nonneg_left hδτ (mul_nonneg hB hδ)]
  · have hb := ((hXR.add isOpen_univ.uniqueDiffOn hτ.le hXS0 hVS0 hVR).add
      isOpen_univ.uniqueDiffOn hτ.le (hXS0.add hVS0) hCS0 hc)
    have he : L * δ * (τ / s) ^ (q + 1) + R * δ * (τ / s) ^ (q + 1) +
        (4 : ℝ) * 2 ^ m * (2 * A * B + B ^ 2) * (δ ^ 3 / τ) =
        (L + R) * δ * (τ / s) ^ (q + 1) +
        4 * 2 ^ m * (2 * A * B + B ^ 2) * (δ ^ 3 / τ) := by ring
    norm_num only [Nat.cast_ofNat] at hb
    rw [he] at hb
    apply hb.congr
    intro p hp
    have hh := finite_phase_metric_identity (hF.differentiable (by simp) p)
      (hV.differentiable (by simp) p) (fun i => (hφ i).differentiable (by simp) p)
      (fun i => (hZ i).1.differentiable (by simp) p) τ (zeroPhaseSum τ φ Z)
    simpa only [Z, X, V, sub_self, add_zero] using hh
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseMean ClosedSurfaceR4.WeightedEstimates
open Set
open ClosedSurfaceR4.QuadraticMean (sumDisplacement displacement)
public def FreeBudget.shrink {F : RField 4} {φ ψ : Base → ℝ} {S : Set Base}
    {c : SupportedFreeChart F φ ψ S} {u : Base → ℝ} {τ t s : ℝ} {q m : ℕ}
    (b : FreeBudget c u τ s q m) (ht : 0 ≤ t) (htτ : t ≤ τ) :
    FreeBudget c u t s q m :=
  { b with coordinateDerivative := fun v hv => (b.coordinateDerivative v hv).shrink_scale ht htτ }
public def ForcedGeometryBudget.shrink {n : ℕ} {F : RField n} {φ : Base → ℝ} {S : Set Base}
    {c : SupportedSolveChart F φ S} {τ t s : ℝ} {q m : ℕ}
    (b : ForcedGeometryBudget c τ s q m) (ht : 0 ≤ t) (htτ : t ≤ τ) :
    ForcedGeometryBudget c t s q m :=
  { b with coordinateDerivative := fun v hv => (b.coordinateDerivative v hv).shrink_scale ht htτ }
lemma FreeBudget.factors_eq {F : RField 4} {φ ψ : Base → ℝ} {S : Set Base}
    {c : SupportedFreeChart F φ ψ S} {u u' : Base → ℝ} {τ τ' s s' : ℝ} {q m : ℕ}
    (b : FreeBudget c u τ s q m) (b' : FreeBudget c u' τ' s' q m)
    (hK : b.K = b'.K) (hC : b.C = b'.C) (hN : b.N = b'.N)
    (hJ : b.J = b'.J) (hD : b.D = b'.D) {r : ℕ} (hr : r ≤ m) :
    b.slowSize = b'.slowSize ∧ (b.mono_order hr).size = (b'.mono_order hr).size ∧
      (b.mono_order hr).errorFactor = (b'.mono_order hr).errorFactor := by
  simp only [FreeBudget.slowSize, FreeBudget.mono_order, FreeBudget.size,
    FreeBudget.errorFactor, FreeBudget.seedConstant, hK, hC, hN, hJ, hD, and_self]
theorem constructed_finite_increment_uniform {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {F : RField 4} (hF : ContDiff ℝ ∞ F) {φ ψ : ι → Base → ℝ}
    {u : α → ι → Base → ℝ} {S : ι → Set Base}
    (c : ∀ i, SupportedFreeChart F (φ i) (ψ i) (S i))
    (d : ∀ l : QuadraticLabel ι, SupportedSolveChart F (quadraticPhase φ l) (quadraticSupport S l))
    {s P : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hP : 0 ≤ P)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (q m : ℕ) (a₀ : α)
    (b : ∀ a i, FreeBudget (c i) (u a i) s s q (m + 1 + q + 1 + 1))
    (g : ∀ l, ForcedGeometryBudget (d l) s s q (m + 1))
    (hnum : ∀ a i, (b a i).K = (b a₀ i).K ∧ (b a i).C = (b a₀ i).C ∧
      (b a i).N = (b a₀ i).N ∧ (b a i).J = (b a₀ i).J ∧ (b a i).D = (b a₀ i).D)
    (hpφ : ∀ i v, ‖v‖ ≤ 1 → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m + 1 + q + 1) P (coordDeriv v (φ i))) :
    ∃ C E T : ℝ, 0 ≤ C ∧ 0 ≤ E ∧ 0 ≤ T ∧
      ∀ a : α, ∀ τ : ℝ, 0 < τ → τ ≤ s → ∀ δ : ℝ, 0 ≤ δ → δ ≤ τ →
      let Z := fun i => (c i).amplitude (u a i) δ τ q
      let X := sumDisplacement τ φ Z
      let V := fun p => ∑ l, (d l).solve τ (quadraticAmplitude τ φ Z l) q p
      let U := fun p => X p + V p
      ContDiff ℝ ∞ U ∧ tsupport U ⊆ ⋃ i, S i ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m (C * (δ * τ)) U ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m (E * δ * (τ / s) ^ (q + 1) + T * (δ ^ 3 / τ))
        (fun p => realMetricTensor (fun x => F x + U x) p - realMetricTensor F p - zeroPhaseSum τ φ Z p) := by
  classical
  let low := fun i => (b a₀ i).mono_order (r := m + 1) (by omega)
  let A : ℝ := ∑ i, (low i).size
  let L : ℝ := ∑ i, (low i).errorFactor
  let Q : ℝ := 4 * 2 ^ (m + 1 + q + 1) * ((1 + 2 ^ (m + 1 + q + 1) * P) * ∑ i, (b a₀ i).slowSize) ^ 2
  let B := (∑ l, (g l).sizeFactor) * Q
  let R := (∑ l, (g l).errorFactor) * Q
  have hbase := constructed_finite_increment_explicit hF c d hs hs le_rfl hs1 hP hφ q m (b a₀) g hpφ
  refine ⟨A + B, L + R, 4 * 2 ^ m * (2 * A * B + B ^ 2),
    hbase.1, hbase.2.1, hbase.2.2.1, ?_⟩
  intro a τ hτ hτs
  let bt := fun i => (b a i).shrink hτ.le hτs
  let gt := fun l => (g l).shrink hτ.le hτs
  have he (i) := (bt i).factors_eq (b a₀ i) (hnum a i).1 (hnum a i).2.1
    (hnum a i).2.2.1 (hnum a i).2.2.2.1 (hnum a i).2.2.2.2 (r := m + 1) (by omega)
  have hh := constructed_finite_increment_explicit hF c d hτ hs hτs hs1 hP hφ q m bt gt hpφ
  dsimp only at hh
  simp only [he, ForcedGeometryBudget.sizeFactor,
    ForcedGeometryBudget.errorFactor, ForcedGeometryBudget.forcingFactor] at hh
  exact hh.2.2.2
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseMean ClosedSurfaceR4.WeightedEstimates
open ClosedSurfaceR4.QuadraticMean (derivativeAmplitude zeroPair)
open ClosedSurfaceR4.RootMean
open Set Filter
lemma phaseZeroTensor_congr_left {n : ℕ} (τ : ℝ) (Z : Field n)
    {φ ψ : Base → ℝ} {p : Base} (he : φ =ᶠ[nhds p] ψ) :
    phaseZeroTensor τ φ Z p = phaseZeroTensor τ ψ Z p := by
  ext i
  simp only [phaseZeroTensor, derivativeAmplitude, he.fderiv_eq]
lemma phaseZeroTensor_supported_phase {n : ℕ} {U S : Set Base} (hU : IsOpen U)
    (hSU : S ⊆ U) {φ ψ : Base → ℝ} (he : EqOn φ ψ U)
    {Z : Field n} (hZ : tsupport Z ⊆ S) (τ : ℝ) :
    phaseZeroTensor τ φ Z = phaseZeroTensor τ ψ Z := by
  funext p
  by_cases hp : p ∈ U
  · exact phaseZeroTensor_congr_left τ Z
      (Filter.Eventually.mono (hU.mem_nhds hp) fun z hz => he hz)
  · have hn : p ∉ tsupport Z := fun hz => hp (hSU (hZ hz))
    have hz := notMem_tsupport_iff_eventuallyEq.mp hn
    rw [phaseZeroTensor_congr_right τ φ hz, phaseZeroTensor_congr_right τ ψ hz]
    change phaseZeroTensor τ φ (fun _ => 0) p = phaseZeroTensor τ ψ (fun _ => 0) p
    rw [phaseZeroTensor_zero, phaseZeroTensor_zero]
lemma SupportedFreeChart.mean_phase {F : RField 4} {φ ψ u : Base → ℝ} {S : Set Base}
    (c : SupportedFreeChart F φ ψ S) (hu : ContDiffOn ℝ ∞ (phaseAmplitude ψ u) c.V)
    (δ τ : ℝ) (q : ℕ) :
    phaseZeroTensor τ φ (c.amplitude u δ τ q) =
      phaseZeroTensor τ (fun p => (c.χ p).1) (c.amplitude u δ τ q) := by
  exact phaseZeroTensor_supported_phase c.openU c.supportU
    (fun p hp => (c.phase p hp).symm) (c.amplitude_smooth hu δ τ q).2 τ
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseMean ClosedSurfaceR4.RootMean
open ClosedSurfaceR4.WeightedEstimates ClosedSurfaceR4.FiniteMean Set
open ClosedSurfaceR4.QuadraticMean (sumDisplacement)
theorem trial_family_free_budgets {ι α : Type*} {F : RField 4}
    {φ ψ : ι → Base → ℝ} {S : ι → Set Base}
    (c : ∀ i, SupportedFreeChart F (φ i) (ψ i) (S i))
    {s r ρ R : ℝ} {reference : Base → PhaseMean.Tensor}
    {Q : ι → Base → PhaseMean.Tensor →L[ℝ] ℝ}
    (h : ∀ i, LocalBounds (c i).U (c i).V s r ρ R reference
      (F ∘ (c i).e) (ψ i) (Q i) (c i).χ (c i).e)
    (d : ∀ i, Budgets (c i).U (c i).V s (F ∘ (c i).e) (ψ i) (Q i) (c i).χ (c i).e)
    (hs : 0 < s) (hs1 : s ≤ 1) (hρ : 0 < ρ) (q m : ℕ)
    (A : α → Base → PhaseMean.Tensor) (hA : ∀ a, ContDiff ℝ ∞ (A a))
    (hball : ∀ a, InTrialBall univ reference r (A a)) {C : ℝ} (hC : 0 ≤ C)
    (hbA : ∀ a, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m + q + 1) C (A a)) (a₀ : α) :
    ∃ b : ∀ a i, FreeBudget (c i) (coefficient (Q i) (c i).e (A a)) s s q m,
      ∀ a i, (b a i).K = (b a₀ i).K ∧ (b a i).C = (b a₀ i).C ∧
        (b a i).N = (b a₀ i).N ∧ (b a i).J = (b a₀ i).J ∧ (b a i).D = (b a₀ i).D := by
  classical
  choose D hD get using fun i =>
    ClosedSurfaceR4.RealModes.LocalBounds.uniform_freeBudget (c i) (h i) (d i) hs hs1 hρ q m hC
  have hb (a : α) (i : ι) := get i s hs le_rfl (A a) (hA a).contDiffOn
    (fun p _ => hball a p (mem_univ p)) ((hbA a).restrict_open (c i).openU)
  choose b hK hC' hN hJ hD' using hb
  refine ⟨b, ?_⟩
  intro a i
  exact ⟨(hK a i).trans (hK a₀ i).symm, (hC' a i).trans (hC' a₀ i).symm,
    (hN a i).trans (hN a₀ i).symm, (hJ a i).trans (hJ a₀ i).symm,
    (hD' a i).trans (hD' a₀ i).symm⟩
theorem finite_small_realization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : RField 4} (hF : ContDiff ℝ ∞ F) {φ ψ : ι → Base → ℝ}
    {S : ι → Set Base} (c : ∀ i, SupportedFreeChart F (φ i) (ψ i) (S i))
    (v : ∀ l : QuadraticLabel ι, SupportedSolveChart F (quadraticPhase φ l) (quadraticSupport S l))
    {s r₀ r₁ ρ R : ℝ} {reference H : Base → PhaseMean.Tensor}
    {Q : ι → Base → PhaseMean.Tensor →L[ℝ] ℝ}
    (h : ∀ i, LocalBounds (c i).U (c i).V s r₁ ρ R reference
      (F ∘ (c i).e) (ψ i) (Q i) (c i).χ (c i).e)
    (d : ∀ i, Budgets (c i).U (c i).V s (F ∘ (c i).e) (ψ i) (Q i) (c i).χ (c i).e)
    (hs : 0 < s) (hs1 : s ≤ 1) (hρ : 0 < ρ) (hgap : r₀ < r₁)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (q : ℕ)
    (g : ∀ m l, ForcedGeometryBudget (v l) s s q (m + 1))
    {P : ℕ → ℝ} (hP : ∀ m, 0 ≤ P m)
    (hbφ : ∀ m i w, ‖w‖ ≤ 1 → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m + 1 + q + 1)
      (P m) (coordDeriv w (φ i)))
    (hdecomp : ∀ A : Base → PhaseMean.Tensor, InTrialBall univ reference r₁ A →
      ∀ p, (∑ i, (c i).U.indicator
        (chartLeadingTensor (phaseAmplitude (ψ i) (coefficient (Q i) (c i).e A)) (c i).χ) p) = A p)
    {C₀ : ℕ → ℝ} (hC₀ : ∀ m, 1 ≤ C₀ m) (hH : ContDiff ℝ ∞ H)
    (hH0 : ∀ p, ‖H p - reference p‖ ≤ r₀)
    (hbH : ∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (C₀ m) H) :
    ∃ η₀ : ℝ, ∃ C E T : ℕ → ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧
      (∀ m, 0 ≤ C m ∧ 0 ≤ E m ∧ 0 ≤ T m) ∧
      ∀ η, 0 < η → η ≤ η₀ → ∀ δ, 0 ≤ δ → δ ≤ η * s →
      ∃ U : RField 4, ContDiff ℝ ∞ U ∧ tsupport U ⊆ ⋃ i, S i ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ (η * s) m (C m * (δ * (η * s))) U) ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ (η * s) m
          (E m * δ * η ^ (q + 1) + T m * (δ ^ 3 / (η * s)))
          (fun p => realMetricTensor (fun x => F x + U x) p - realMetricTensor F p - δ ^ 2 • H p)) := by
  classical
  obtain ⟨B, K, η₀, hη₀, hη₁, ht⟩ := finite_free_mean_adjustment_uniform Finset.univ
    (fun i _ => h i) (fun i _ => d i) hs hs1 hρ hgap
    (fun i _ => (c i).closedS) (fun i _ => (c i).supportU) (fun i _ => (c i).cutoff)
    (fun A hb p => hdecomp A hb p) q q hC₀ hH hH0 hbH
  let α := {η : ℝ // 0 < η ∧ η ≤ η₀}
  let a₀ : α := ⟨η₀, hη₀, le_rfl⟩
  have ha (a : α) := ht a.val a.property.1 a.property.2 q le_rfl
  choose A hA hball hsm hsize hres using ha
  have hb (m : ℕ) := trial_family_free_budgets c h d hs hs1 hρ q
    (m + 1 + q + 1 + 1) A hA hball
    (abs_nonneg (sizeBound (q + 2) C₀ B q ((m + 1 + q + 1 + 1) + q + 1)))
    (fun a => (hsize a _).mono_const (le_abs_self _)) a₀
  choose b hnum using hb
  have hi (m : ℕ) := constructed_finite_increment_uniform hF c v hs hs1 (hP m) hφ q m a₀
    (b m) (g m) (hnum m) (hbφ m)
  choose C E T hC hE hT hi using hi
  let D : ℕ → ℝ := fun m => |differenceBound (q + 2) C₀ B K q m|
  refine ⟨η₀, C, (fun m => E m + D m), T, hη₀, hη₁,
    (fun m => ⟨hC m, add_nonneg (hE m) (abs_nonneg _), hT m⟩), ?_⟩
  intro η hη hηsmall δ hδ hδτ
  let a : α := ⟨η, hη, hηsmall⟩
  have hτ : 0 < η * s := mul_pos hη hs
  have hτs : η * s ≤ s := mul_le_of_le_one_left hs.le (hηsmall.trans hη₁)
  let Z := fun i => (c i).amplitude (coefficient (Q i) (c i).e (A a)) δ (η * s) q
  let X := sumDisplacement (η * s) φ Z
  let V := fun p => ∑ l, (v l).solve (η * s) (quadraticAmplitude (η * s) φ Z l) q p
  let U := fun p => X p + V p
  have hinc (m) := hi m a (η * s) hτ hτs δ hδ hδτ
  refine ⟨U, (hinc 0).1, (hinc 0).2.1, (fun m => (hinc m).2.2.1), ?_⟩
  intro m
  have hZ (i) : ContDiff ℝ ∞ (Z i) :=
    (c i).amplitude_smooth ((h i).amplitude_smooth hρ (hA a).contDiffOn
      (fun p _ => hball a p (mem_univ p))) δ (η * s) q |>.1
  have hzero := contDiff_zeroPhaseSum hφ hZ (η * s)
  have heq : zeroPhaseSum (η * s) φ Z = fun p => ∑ i,
      phaseZeroTensor (η * s) (fun p => ((c i).χ p).1)
        (phaseFreeFamily (fun i => (c i).U) δ (η * s) (fun i => F ∘ (c i).e) ψ Q
          (fun i => (c i).χ) (fun i => (c i).e) q (A a) i) p := by
    funext p
    apply Finset.sum_congr rfl
    intro i hi'
    exact congrFun ((c i).mean_phase ((h i).amplitude_smooth hρ (hA a).contDiffOn
      (fun p _ => hball a p (mem_univ p))) δ (η * s) q) p
  have hr := (hres a δ m).shrink_scale hτ.le hτs
  change ClosedSurfaceR4.WeightedEstimates.WeightedBound univ (η * s) m
    (δ ^ 2 * (differenceBound (q + 2) C₀ B K q m * η ^ (q + 1)))
    (fun p => (∑ i, phaseZeroTensor (η * s) (fun p => ((c i).χ p).1)
      (phaseFreeFamily (fun i => (c i).U) δ (η * s) (fun i => F ∘ (c i).e) ψ Q
        (fun i => (c i).χ) (fun i => (c i).e) q (A a) i) p) - δ ^ 2 • H p) at hr
  simp only [← congrFun heq] at hr
  have hb1 := (hinc m).2.2.2
  rw [mul_div_cancel_right₀ η hs.ne'] at hb1
  have hleft := ((contDiffOn_realMetricTensor isOpen_univ (hF.add (hinc m).1).contDiffOn).sub
    (contDiffOn_realMetricTensor isOpen_univ hF.contDiffOn)).sub hzero.contDiffOn
  have hadd := WeightedBound.add isOpen_univ.uniqueDiffOn hτ.le hleft
    (hzero.sub ((contDiff_const (c := δ ^ 2)).smul hH)).contDiffOn hb1 hr
  have hδ1 : δ ≤ 1 := hδτ.trans (hτs.trans hs1)
  have hdd : δ ^ 2 ≤ δ := by nlinarith
  have hbmean : δ ^ 2 * (differenceBound (q + 2) C₀ B K q m * η ^ (q + 1)) ≤
      D m * δ * η ^ (q + 1) := by
    calc
      _ ≤ δ ^ 2 * (D m * η ^ (q + 1)) := by gcongr; exact le_abs_self _
      _ ≤ δ * (D m * η ^ (q + 1)) := mul_le_mul_of_nonneg_right hdd
        (mul_nonneg (abs_nonneg _) (pow_nonneg hη.le _))
      _ = _ := by ring
  have hc : E m * δ * η ^ (q + 1) + T m * (δ ^ 3 / (η * s)) +
      δ ^ 2 * (differenceBound (q + 2) C₀ B K q m * η ^ (q + 1)) ≤
      (E m + D m) * δ * η ^ (q + 1) + T m * (δ ^ 3 / (η * s)) := by nlinarith [hbmean]
  apply (hadd.mono_const hc).congr
  intro p hp
  simp only
  abel
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry Set Bundle Manifold Filter
theorem space_inner_eq_sum (v w : Space) :
    inner ℝ v w = ∑ i : Fin 4, v i * w i := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
theorem IsSmoothIsometricImmersion.mfderiv_injective {g : SmoothMetric M}
    {F : M → Space} (h : IsSmoothIsometricImmersion M g F) (p : M) :
    Function.Injective (mfderiv planeModel spaceModel F p) := by
  intro v w hvw
  apply sub_eq_zero.mp
  by_contra hne
  have hv : mfderiv planeModel spaceModel F p (v - w) = 0 := by
    rw [map_sub, hvw, sub_self]
  have hinner := h.2 p (v - w) (v - w)
  rw [hv, inner_zero_left] at hinner
  exact (ne_of_gt (g.pos p (v - w) hne)) hinner.symm
theorem PhaseGeometry.positive_tensor_has_basis {H : PhaseMean.Tensor}
    (h₀ : 0 < H 0) (hdet : 0 < H 0 * H 2 - (H 1)^2) :
    ∃ P : PhaseBasis, ∀ j, 0 < P.Q j H := by
  obtain ⟨β,r,hr,h₁,h₂⟩ := positive_center_parameters h₀ hdet
  let t₀ := β + r * (-(5/2) : ℝ)
  let t₁ := β + r * (0 : ℝ)
  let t₂ := β + r * (5/2 : ℝ)
  have h01 : t₀ < t₁ := by dsimp [t₀,t₁]; linarith
  have h12 : t₁ < t₂ := by dsimp [t₁,t₂]; linarith
  have hp := shifted_basis_positive h₀ hr h₁ h₂
    (show (-(5/2) : ℝ) ∈ Ioo (-3 : ℝ) (-2) by norm_num)
    (show (0 : ℝ) ∈ Ioo (-(1/4) : ℝ) (1/4) by norm_num)
    (show (5/2 : ℝ) ∈ Ioo (2 : ℝ) 3 by norm_num)
  let ξ : Fin 3 → Base := ![(1,t₀),(1,t₁),(1,t₂)]
  let Q : Fin 3 → PhaseMean.Tensor →L[ℝ] ℝ :=
    ![basisCoefficient t₀ t₁ t₂, basisCoefficient t₁ t₀ t₂, basisCoefficient t₂ t₀ t₁]
  have hd : ∀ A, ∑ j, Q j A • covectorSquare (ξ j) = A := by
    intro A
    simpa only [Fin.sum_univ_three,ξ,Q,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,
      Fin.succ_zero_eq_one] using
      three_slope_decomposition h01.ne (h01.trans h12).ne h12.ne A
  have hn : ∀ j, ξ j ≠ 0 := by
    intro j
    fin_cases j <;> simp [ξ]
  refine ⟨⟨ξ,Q,hd,hn⟩,?_⟩
  intro j
  fin_cases j
  · exact hp.1
  · exact hp.2.1
  · exact hp.2.2
theorem exists_positive_metric_phase_neighborhood (g : SmoothMetric M) (p : M) :
    ∃ (P : PhaseBasis) (U : Set M), IsOpen U ∧ p ∈ U ∧
      U ⊆ (coordinateChart p).source ∧
      ∀ q ∈ U, ∀ j, 0 < P.Q j (coordinateMetric g p (coordinateChart p q)) := by
  obtain ⟨P,hP⟩ := PhaseGeometry.positive_tensor_has_basis
    (coordinateMetric_positive_center g p).1 (coordinateMetric_positive_center g p).2
  let V : Set PhaseMean.Tensor := ⋂ j : Fin 3, {A | 0 < P.Q j A}
  have hV : IsOpen V := isOpen_iInter_of_finite (fun j => isOpen_lt continuous_const (P.Q j).continuous)
  have hpV : coordinateMetric g p (coordinateCenter p) ∈ V := mem_iInter.mpr hP
  have hn := (coordinateMetric_continuousAt_center g p).preimage_mem_nhds (hV.mem_nhds hpV)
  obtain ⟨W,hWV,hW,hpW⟩ := mem_nhds_iff.mp hn
  let U : Set M := (coordinateChart p).source ∩ (coordinateChart p) ⁻¹' W
  refine ⟨P,U,(coordinateChart p).isOpen_inter_preimage hW,?_,fun _ h => h.1,?_⟩
  · refine ⟨?_,?_⟩
    · rw [coordinateChart_source]
      exact mem_chart_source Plane p
    · change coordinateChart p p ∈ W
      simpa [coordinateChart_apply,chartCoordinates,coordinateCenter,planeModel] using hpW
  · intro q hq j
    exact mem_iInter.mp (hWV hq.2) j
variable [T2Space M] [SecondCountableTopology M] [CompactSpace M]
omit [SecondCountableTopology M] in
theorem exists_finite_tangent_metric_decomposition (g : SmoothMetric M) :
    ∃ (t : Finset M) (P : t → PhaseBasis) (b : t → Fin 3 → M → ℝ),
      (∀ (i : t) j, ContMDiff planeModel 𝓘(ℝ) ∞ (b i j)) ∧
      (∀ (i : t) j, HasCompactSupport (b i j)) ∧
      (∀ (i : t) j, tsupport (b i j) ⊆ (coordinateChart (i : M)).source) ∧
      (∀ (i : t) j q, 0 ≤ b i j q) ∧
      (∀ (i : t) j, ContMDiffOn planeModel 𝓘(ℝ) ∞ (atlasPhase (i : M) ((P i).ξ j))
        (coordinateChart (i : M)).source) ∧
      ∀ (q : M) (v u : TangentSpace planeModel q),
        ∑ i, ∑ j, (b i j q)^2 *
          (scalarDifferential (atlasPhase (i : M) ((P i).ξ j)) q v : ℝ) *
          (scalarDifferential (atlasPhase (i : M) ((P i).ξ j)) q u : ℝ) = g.inner q v u := by
  classical
  choose P U hU hpU hsource hpos using exists_positive_metric_phase_neighborhood g
  obtain ⟨t,χ,hχ,hsupp,hcompact,hnonneg,hsquare⟩ :=
    exists_finite_smooth_square_partition (E := Plane) U hU hpU
  have hsource' (i : t) : tsupport (χ i) ⊆ (coordinateChart (i : M)).source :=
    (hsupp i).trans (hsource i)
  have hpos' (i : t) (q : M) (hq : q ∈ tsupport (χ i)) (j) :
      0 < (P i).Q j (coordinateMetric g (i : M) (coordinateChart (i : M) q)) :=
    hpos i q (hsupp i hq) j
  let b : t → Fin 3 → M → ℝ := fun i j => metricPhaseAmplitude g (i : M) ((P i).Q j) (χ i) 1
  obtain ⟨hbsmooth,hbcompact,hdecomp⟩ := global_metric_phase_decomposition g
    (fun i : t => (i : M)) (fun i : t => P i) χ (fun _ _ => 1)
    hχ hcompact hsource' hsquare (fun _ _ => one_ne_zero) hpos'
  refine ⟨t,(fun i : t => P i),b,hbsmooth,hbcompact,?_,?_,?_,?_⟩
  · intro i j
    exact (metricPhaseAmplitude_tsupport g (i : M) ((P i).Q j) (χ i) 1).trans (hsource' i)
  · intro i j q
    exact mul_nonneg (hnonneg i q) (div_nonneg (Real.sqrt_nonneg _) zero_le_one)
  · intro i j
    exact atlasPhase_smoothOn (i : M) ((P i).ξ j)
  · intro q v u
    simpa only [one_smul] using hdecomp q v u
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public def phaseExteriorDomain (q : M)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base) (O : Set M) :
    Set JetPolynomial.Base :=
  ((chart q).trans e) '' (O ∩ ((chart q).trans e).source)
lemma phaseExteriorDomain_properties (q : M)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base) (O : Set M) :
    ∀ y ∈ phaseExteriorDomain q e O,
      e.symm y ∈ (chart q).target ∧ (chart q).symm (e.symm y) ∈ O := by
  rintro y ⟨p,⟨hpO,hps⟩,rfl⟩
  have hpe : chart q p ∈ e.source := hps.2
  have he := e.left_inv hpe
  change e.symm (e (chart q p)) ∈ (chart q).target ∧
    (chart q).symm (e.symm (e (chart q p))) ∈ O
  rw [he,(chart q).left_inv hps.1]
  exact ⟨(chart q).map_source hps.1,hpO⟩
lemma phaseExteriorDomain_closure (q : M)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base) (O : Set M)
    {p : M} (hps : p ∈ ((chart q).trans e).source) (hpO : p ∈ closure O) :
    e (chart q p) ∈ closure (phaseExteriorDomain q e O) := by
  have hc : ContinuousAt ((chart q).trans e) p := ((chart q).trans e).continuousAt hps
  exact mem_closure_image hc (((chart q).trans e).open_source.closure_inter ⟨hpO,hps⟩)
namespace SmoothingAtlas
variable [IsManifold planeModel ∞ M] [CompactSpace M] (A : SmoothingAtlas M)
lemma phase_gram_at_source (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    {p : M} (hp : p ∈ ((chart (i : M)).trans e).source) (hw : A.weight i p ≠ 0) :
    NormalFrame.gramDet
      (SmallModes.coordDeriv SmallModes.dx (A.phaseRealChartMap i e.symm F)
        (baseEquiv (e (chart (i : M) p))))
      (SmallModes.coordDeriv SmallModes.dy (A.phaseRealChartMap i e.symm F)
        (baseEquiv (e (chart (i : M) p)))) ≠ 0 := by
  have hpe : chart (i : M) p ∈ e.source := hp.2
  apply A.phase_gram_ne_zero i e he hi hF
  · simpa only [baseEquiv.symm_apply_apply] using e.map_source hpe
  · rw [baseEquiv.symm_apply_apply,e.left_inv hpe,chartWeight,
      indicator_of_mem ((chart (i : M)).map_source hp.1),(chart (i : M)).left_inv hp.1]
    exact hw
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
omit [CompactSpace M] in
lemma cross_localize_restore (i : B.centers) (j : A.centers) (h : Base → V) :
    localize (i : M) (B.weight i) (restore (j : M) (A.outer j) h) =
      fun x => localize (i : M) (B.weight i) (A.outer j) x •
        h (transition (i : M) (j : M) x) := by
  funext x
  by_cases hi : x ∈ (chart (i : M)).target
  · by_cases hj : (chart (i : M)).symm x ∈ (chart (j : M)).source
    · simp only [localize,restore,indicator_of_mem hi,indicator_of_mem hj]
      rw [smul_smul]
      rfl
    · have hz : A.outer j ((chart (i : M)).symm x) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hp => hj (A.outer_support j hp))
      simp only [localize,restore,indicator_of_mem hi,indicator_of_notMem hj,hz,smul_zero,zero_smul]
  · simp only [localize,indicator_of_notMem hi,zero_smul]
lemma cross_localize_restore_bound (i : B.centers) (j : A.centers) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (h : Base → V) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContDiff ℝ ∞ h →
      WeightedEstimates.WeightedBound univ s m C h →
      WeightedEstimates.WeightedBound univ s m (D*C)
        (localize (i : M) (B.weight i) (restore (j : M) (A.outer j) h)) := by
  let K := (chart (i : M)) '' (tsupport (B.weight i) ∩ tsupport (A.outer j))
  have hK : IsCompact K :=
    ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact.image_of_continuousOn
      ((chart (i : M)).continuousOn.mono (fun _ h => B.weight_support i h.1))
  have hKO : K ⊆ (transition (i : M) (j : M)).source := by
    rintro x ⟨p,hp,rfl⟩
    refine ⟨(chart (i : M)).map_source (B.weight_support i hp.1),?_⟩
    change (chart (i : M)).symm (chart (i : M) p) ∈ (chart (j : M)).source
    rw [(chart (i : M)).left_inv (B.weight_support i hp.1)]
    exact A.outer_support j hp.2
  obtain ⟨D,hD,hd⟩ := compact_localized_composition_bound (V := V)
    (transition (i : M) (j : M)).open_source hK hKO
    (localize_smooth (i : M) (B.weight_smooth i) (B.weight_support i) (A.outer_smooth j))
    (localize_tsupport_inter (i : M) (B.weight_support i) (A.outer j))
    (transition_smooth (i : M) (j : M)) m
  refine ⟨D,hD,?_⟩
  intro h s C hs hs1 hC hh hb
  rw [A.cross_localize_restore B]
  exact hd h s C hs hs1 hC hh hb
theorem weightedBound_change_atlas (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (F : M → V) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContMDiff planeModel 𝓘(ℝ,V) ∞ F →
      A.WeightedBound s m C F → B.WeightedBound s m (D*C) F := by
  classical
  choose D hD hd using fun (i : B.centers) (j : A.centers) =>
    A.cross_localize_restore_bound (V := V) B i j m
  refine ⟨∑ i : B.centers, ∑ j : A.centers, D i j,
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hD i j)),?_⟩
  intro F s C hs hs1 hC hF hb i
  have hsum := WeightedEstimates.WeightedBound.finset_sum uniqueDiffOn_univ hs.le
    (Finset.univ : Finset A.centers) (fun j => D i j*C)
    (fun j => localize (i : M) (B.weight i)
      (restore (j : M) (A.outer j) (localize (j : M) (A.weight j) F)))
    (fun j _ => (localize_smooth (i : M) (B.weight_smooth i) (B.weight_support i)
      (restore_smooth (j : M) (A.outer_smooth j) (A.outer_support j)
        (localize_smooth (j : M) (A.weight_smooth j) (A.weight_support j) hF))).contDiffOn)
    (fun j _ => hd i j _ s C hs hs1 hC
      (localize_smooth (j : M) (A.weight_smooth j) (A.weight_support j) hF) (hb j))
  have he : localize (i : M) (B.weight i) F = fun x => ∑ j : A.centers,
      localize (i : M) (B.weight i)
        (restore (j : M) (A.outer j) (localize (j : M) (A.weight j) F)) x := by
    conv_lhs => rw [← A.sum_restore_localize F]
    exact localize_sum Finset.univ _ _ _
  rw [he]
  apply hsum.mono_const
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ hC
  exact Finset.single_le_sum
    (fun k _ => Finset.sum_nonneg (fun j _ => hD k j)) (Finset.mem_univ i)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Topology
namespace ClosedSurfaceR4.JetPolynomial
lemma jet_eventuallyEq {G H : Base → Space} {x : Base}
    (h : G =ᶠ[𝓝 x] H) (w : List (Fin 2)) (a : Fin 4) :
    jet G w a =ᶠ[𝓝 x] jet H w a := by
  induction w with
  | nil => exact h.mono (fun _ he => congrFun he a)
  | cons i w ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    exact congrArg (fun L : Base →L[ℝ] ℝ => L (coordinateVector i)) hy
namespace Expression
lemma eval_eq_of_eventuallyEq {G H : Base → Space} {x : Base}
    (h : G =ᶠ[𝓝 x] H) (e : Expression) (t : ℝ) :
    e.eval G (x,t) = e.eval H (x,t) := by
  induction e with
  | coeff c =>
    change c (lowJet G x,t) = c (lowJet H x,t)
    rw [lowJet_eventuallyEq h]
  | atom w a e ih =>
    change jet G w a x * e.eval G (x,t) = jet H w a x * e.eval H (x,t)
    rw [(jet_eventuallyEq h w a).self_of_nhds,ih]
  | add e f ihe ihf =>
    change e.eval G (x,t)+f.eval G (x,t) = e.eval H (x,t)+f.eval H (x,t)
    rw [ihe,ihf]
end Expression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance polynomialSupportFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polynomialSupportFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance polynomialSupportDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polynomialSupportDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polynomialSupportSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polynomialSupportSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma jetChartMap_eventually_zero (i : A.centers) {X : M → Space} {p : M}
    (hp : p ∈ (chart (i : M)).source) (hX : X =ᶠ[𝓝 p] 0) :
    A.jetChartMap i X =ᶠ[𝓝 (chart (i : M) p)] 0 := by
  have ht := (chart (i : M)).map_source hp
  have hc : Tendsto (chart (i : M)).symm (𝓝 (chart (i : M) p)) (𝓝 p) := by
    simpa only [(chart (i : M)).left_inv hp] using
      ((chart (i : M)).continuousAt_symm ht).tendsto
  have he := hX.comp_tendsto hc
  filter_upwards [he,(chart (i : M)).open_target.mem_nhds ht] with y hy hyt
  change X ((chart (i : M)).symm y) = 0 at hy
  change spaceCoordinates (localize (i : M) (A.outer i) X y) = 0
  simp only [localize,indicator_of_mem hyt,hy,smul_zero,map_zero]
lemma atlasPolynomialVariation_zero_of_notMem {n : A.centers → ℕ}
    (P : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression) (ε : ℝ)
    (F X : M → Space) {p : M} (hp : p ∉ tsupport X) :
    A.atlasPolynomialVariation P ε F X p = 0 := by
  classical
  unfold atlasPolynomialVariation tensorPlaneRestore
  apply Finset.sum_eq_zero
  intro i _
  by_cases ho : A.outer i p = 0
  · simp only [bundleRestore,ho,zero_smul]
  · have hps := A.outer_support i (subset_tsupport (A.outer i) ho)
    have hz := A.jetChartMap_eventually_zero i hps (notMem_tsupport_iff_eventuallyEq.mp hp)
    have hn : chart (i : M) p ∉ tsupport (A.jetChartMap i X) :=
      notMem_tsupport_iff_eventuallyEq.mpr hz
    have hcomp : (A.jetChartMap i X ∘ planeCoordinateIsometry.symm) ∘
        planeCoordinateIsometry = A.jetChartMap i X := by
      funext y
      simp only [Function.comp_apply,planeCoordinateIsometry.symm_apply_apply]
    have he : coordinateRealLinearized (P i) ε (A.jetChartMap i F)
        (A.jetChartMap i X ∘ planeCoordinateIsometry.symm) 0
        (planeCoordinateIsometry (chart (i : M) p)) = 0 := by
      funext k
      simp only [coordinateRealLinearized,linearized,hcomp,
        planeCoordinateIsometry.symm_apply_apply,Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro l _
      rw [(P i k l).variation_zero_of_notMem (A.jetChartMap i F) hn 0,mul_zero]
    simp only [bundleRestore,he,map_zero,smul_zero]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes NormalFrame VelocityFrame
lemma realSecondForm_smoothOn {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {U : Set Base}
    (hD : ∀ x ∈ U, gramDet (coordDeriv dx F x) (coordDeriv dy F x) ≠ 0)
    (v w : Base) : ContDiffOn ℝ ∞ (realSecondForm F v w) U := by
  intro x hx
  exact (contDiffAt_realNormalPart
    (contDiff_real_coordDeriv hF dx).contDiffAt
    (contDiff_real_coordDeriv hF dy).contDiffAt
    (contDiff_real_coordDeriv (contDiff_real_coordDeriv hF w) v).contDiffAt
    (hD x hx)).contDiffWithinAt
lemma realSecondForm_variable_smoothOn {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {U : Set Base}
    (hD : ∀ x ∈ U, gramDet (coordDeriv dx F x) (coordDeriv dy F x) ≠ 0)
    {v : Base → Base} (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ ∞ (fun x => realSecondForm F (v x) (v x) x) U := by
  have hx := realSecondForm_smoothOn hF hD dx dx
  have hxy := realSecondForm_smoothOn hF hD dx dy
  have hy := realSecondForm_smoothOn hF hD dy dy
  have hvx : ContDiffOn ℝ ∞ (fun x => (v x).1) U := contDiff_fst.comp_contDiffOn hv
  have hvy : ContDiffOn ℝ ∞ (fun x => (v x).2) U := contDiff_snd.comp_contDiffOn hv
  have hh := (((hvx.pow 2).smul hx).add
    ((((contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Base => (2:ℝ)) U).mul hvx).mul hvy).smul hxy)).add ((hvy.pow 2).smul hy)
  convert hh using 1
  funext x
  rw [realSecondForm_quadratic hF]
  rfl
lemma realBoundaryProfile_smooth {F : RField 4} (hF : ContDiff ℝ ∞ F) (z : ℝ) :
    ContDiff ℝ ∞ (realBoundaryProfile F z) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_real_coordDeriv hF dx
  · exact contDiff_real_coordDeriv hF dy
  · exact contDiff_real_coordDeriv (contDiff_real_coordDeriv hF dy) dy
  · exact contDiff_real_coordDeriv (contDiff_real_coordDeriv hF dy) dx
  · exact (contDiff_const : ContDiff ℝ ∞ (fun _ : Base => z)).smul (contDiff_real_coordDeriv (contDiff_real_coordDeriv hF dx) dx)
lemma profilePreferred_field_smoothOn {F : RField 4} (hF : ContDiff ℝ ∞ F) (z : ℝ)
    {U : Set Base} (hreg : ∀ x ∈ U, realBoundaryProfile F z x ∈ regularBoundaryProfiles) :
    ContDiffOn ℝ ∞ (fun x => profilePreferred (realBoundaryProfile F z x)) U := by
  intro x hx
  exact ((contDiffAt_profilePreferred (hreg x hx)).comp x
    (realBoundaryProfile_smooth hF z).contDiffAt).contDiffWithinAt
lemma realSecondForm_field_perp {F : RField 4} {x : Base}
    (hD : gramDet (coordDeriv dx F x) (coordDeriv dy F x) ≠ 0) (v w : Base) :
    coordDeriv dx F x ⬝ᵥ realSecondForm F v w x = 0 ∧
    coordDeriv dy F x ⬝ᵥ realSecondForm F v w x = 0 :=
  realNormalPart_perp _ _ _ hD
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open JetPolynomial JetVelocityCoordinates WeightedEstimates PeriodicExpansion
lemma primitiveJetProfile_bound_on {f : JetPolynomial.Base → Euclidean}
    {S : Set JetPolynomial.Base} (hS : IsOpen S)
    (hf : ContDiff ℝ ∞ f) {C z : ℝ} (hC : 0 ≤ C) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hb : WeightedBound S 1 2 C f) {p : JetPolynomial.Base} (hp : p ∈ S) :
    ‖primitiveJetProfile f z p‖ ≤ C := by
  have hw (vs : List (Fin 2)) (hlen : vs.length ≤ 2) :
      ‖iteratedDirectional (vs.map coordinateVector) f p‖ ≤ C := by
    have hv : ∀ v ∈ vs.map coordinateVector, ‖v‖ ≤ 1 := by
      intro v hv
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
      exact norm_coordinateVector_le j
    have hb' : WeightedBound S 1 (0+(vs.map coordinateVector).length) C f :=
      hb.mono_order (by simpa only [zero_add,List.length_map] using hlen)
    have hh := hb'.iteratedDirectional hS zero_lt_one hC hf.contDiffOn
      (vs.map coordinateVector) hv 0
    simpa only [one_pow,div_one] using hh.norm_le hp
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
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceVelocityFamily.Loop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem phase_profile_correction_bound (i : A.centers)
    {T : JetPolynomial.Base → JetPolynomial.Base} (hT : ContDiff ℝ ∞ T)
    {S : Set JetPolynomial.Base} (hS : IsOpen S) (hSc : IsCompact (closure S)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ F G : M → Space,
      ContMDiff planeModel spaceModel ∞ F → ContMDiff planeModel spaceModel ∞ G →
      ∀ C z : ℝ, 0 ≤ C → 0 ≤ z → z ≤ 1 → A.WeightedBound 1 2 C (G-F) →
      ∀ p ∈ S,
      ‖primitiveJetProfile (A.vectorChartRead i G ∘ T) z p-
        primitiveJetProfile (A.vectorChartRead i F ∘ T) z p‖ ≤ D*C := by
  obtain ⟨D₀,hD₀,hd⟩ := A.vectorChartRead_bound (V := Space) i 2
  obtain ⟨D₁,hD₁,hcomp⟩ := compact_composition_bound (E := Space) hT hS hSc 2
  refine ⟨D₁*D₀,mul_nonneg (by linarith) hD₀,?_⟩
  intro F G hF hG C z hC hz hz1 hdiff p hp
  have hb := hd (G-F) 1 C zero_lt_one le_rfl hC (hG.sub hF) hdiff
  have hc := hcomp (A.vectorChartRead i (G-F)) (D₀*C)
    (mul_nonneg hD₀ hC) (A.vectorChartRead_smooth i (hG.sub hF)) hb
  have hid : A.vectorChartRead i (G-F) ∘ T =
      (A.vectorChartRead i G ∘ T)-(A.vectorChartRead i F ∘ T) := by
    rw [A.vectorChartRead_sub]
    rfl
  rw [hid] at hc
  rw [← primitiveJetProfile_sub ((A.vectorChartRead_smooth i hG).comp hT)
    ((A.vectorChartRead_smooth i hF).comp hT)]
  have hh := primitiveJetProfile_bound_on hS
    (((A.vectorChartRead_smooth i hG).comp hT).sub ((A.vectorChartRead_smooth i hF).comp hT))
    (mul_nonneg (by linarith : 0 ≤ D₁) (mul_nonneg hD₀ hC)) hz hz1 hc hp
  change ‖primitiveJetProfile ((A.vectorChartRead i G ∘ T)-(A.vectorChartRead i F ∘ T)) z p‖ ≤
    D₁*(D₀*C) at hh
  exact hh.trans_eq (mul_assoc D₁ D₀ C).symm
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates GeometryPreservation SurfaceVelocityFamily.Loop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma phaseRealChartMap_eventuallyEq (i : A.centers)
    {T : JetPolynomial.Base → JetPolynomial.Base} (hT : ContDiff ℝ ∞ T)
    {F G : M → Space} {p : JetPolynomial.Base}
    (hp : T p ∈ (chart (i : M)).target)
    (hFG : F =ᶠ[𝓝 ((chart (i : M)).symm (T p))] G) :
    A.phaseRealChartMap i T F =ᶠ[𝓝 (baseEquiv p)] A.phaseRealChartMap i T G := by
  have hsource := (chart (i : M)).map_target hp
  have hz : F-G =ᶠ[𝓝 ((chart (i : M)).symm (T p))] 0 := by
    filter_upwards [hFG] with q hq
    simp only [Pi.sub_apply,hq,sub_self,Pi.zero_apply]
  have he := A.jetChartMap_eventually_zero i hsource hz
  rw [(chart (i : M)).right_inv hp] at he
  rw [A.jetChartMap_sub] at he
  have hg : A.jetChartMap i F =ᶠ[𝓝 (T p)] A.jetChartMap i G := by
    filter_upwards [he] with q hq
    exact sub_eq_zero.mp hq
  have ht := hT.continuous.tendsto p
  have hb := baseEquiv.symm.continuous.tendsto (baseEquiv p)
  rw [baseEquiv.symm_apply_apply] at hb
  exact hg.comp_tendsto (ht.comp hb)
lemma phase_profile_eq_on_exterior_closure (i : A.centers)
    {T : JetPolynomial.Base → JetPolynomial.Base} (hT : ContDiff ℝ ∞ T)
    {F G : M → Space} (hF : ContMDiff planeModel spaceModel ∞ F)
    (hG : ContMDiff planeModel spaceModel ∞ G) {O : Set JetPolynomial.Base}
    (hO : ∀ p ∈ O, T p ∈ (chart (i : M)).target)
    (hext : ∀ p ∈ O, F =ᶠ[𝓝 ((chart (i : M)).symm (T p))] G)
    (z : ℝ) :
    ∀ p ∈ closure O, realBoundaryProfile (A.phaseRealChartMap i T F) z (baseEquiv p) =
      realBoundaryProfile (A.phaseRealChartMap i T G) z (baseEquiv p) := by
  have he : EqOn (fun p => realBoundaryProfile (A.phaseRealChartMap i T F) z (baseEquiv p))
      (fun p => realBoundaryProfile (A.phaseRealChartMap i T G) z (baseEquiv p)) O := by
    intro p hp
    have hh := A.phaseRealChartMap_eventuallyEq i hT (hO p hp) (hext p hp)
    have hd (v : SmallModes.Base) := RealModes.coordDeriv_germ hh v
    have hdd (v w : SmallModes.Base) := RealModes.coordDeriv_germ (hd w) v
    funext j
    fin_cases j
    · exact (hd SmallModes.dx).eq_of_nhds
    · exact (hd SmallModes.dy).eq_of_nhds
    · exact (hdd SmallModes.dy SmallModes.dy).eq_of_nhds
    · exact (hdd SmallModes.dx SmallModes.dy).eq_of_nhds
    · exact congrArg (fun v => z • v) (hdd SmallModes.dx SmallModes.dx).eq_of_nhds
  exact he.closure ((realBoundaryProfile_smooth (A.phaseRealChartMap_smooth i hT hF) z).continuous.comp
    baseEquiv.continuous) ((realBoundaryProfile_smooth (A.phaseRealChartMap_smooth i hT hG) z).continuous.comp
    baseEquiv.continuous)
lemma phase_real_profile_correction_bound (i : A.centers)
    {T : JetPolynomial.Base → JetPolynomial.Base} (hT : ContDiff ℝ ∞ T)
    {S : Set JetPolynomial.Base} (hS : IsOpen S) (hSc : IsCompact (closure S)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ F G : M → Space,
      ContMDiff planeModel spaceModel ∞ F → ContMDiff planeModel spaceModel ∞ G →
      ∀ C z : ℝ, 0 ≤ C → 0 ≤ z → z ≤ 1 → A.WeightedBound 1 2 C (G-F) → ∀ p ∈ S,
      ‖realBoundaryProfile (A.phaseRealChartMap i T G) z (baseEquiv p)-
        realBoundaryProfile (A.phaseRealChartMap i T F) z (baseEquiv p)‖ ≤ D*C := by
  obtain ⟨D,hD,hbound⟩ := A.phase_profile_correction_bound i hT hS hSc
  refine ⟨‖boundaryProfileMap‖*D,mul_nonneg (norm_nonneg _) hD,?_⟩
  intro F G hF hG C z hC hz hz1 hb p hp
  rw [← A.phaseRealChartMap_profile i hT hG,← A.phaseRealChartMap_profile i hT hF,← map_sub]
  exact (boundaryProfileMap.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (hbound F G hF hG C z hC hz hz1 hb p hp)
      (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
theorem phase_exterior_profile_bound_closure (i : A.centers)
    {T : JetPolynomial.Base → JetPolynomial.Base} (hT : ContDiff ℝ ∞ T)
    {S : Set JetPolynomial.Base} (hS : IsOpen S) (hSc : IsCompact (closure S)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ F G V W : M → Space,
      ContMDiff planeModel spaceModel ∞ F → ContMDiff planeModel spaceModel ∞ G →
      ContMDiff planeModel spaceModel ∞ V → ContMDiff planeModel spaceModel ∞ W →
      ∀ b c : ℝ, 0 ≤ b → 0 ≤ c → A.WeightedBound 1 2 b (G-F) → A.WeightedBound 1 2 c (W-V) →
      ∀ O : Set JetPolynomial.Base, (∀ p ∈ O, T p ∈ (chart (i : M)).target) →
      (∀ p ∈ O, V =ᶠ[𝓝 ((chart (i : M)).symm (T p))] G) →
      ∀ p ∈ closure O ∩ S,
      ‖realBoundaryProfile (A.phaseRealChartMap i T W) 1 (baseEquiv p)-
        realBoundaryProfile (A.phaseRealChartMap i T F) 1 (baseEquiv p)‖ ≤ D*(b+c) := by
  obtain ⟨D,hD,hbound⟩ := A.phase_real_profile_correction_bound i hT hS hSc
  refine ⟨D,hD,?_⟩
  intro F G V W hF hG hV hW b c hb hc hGF hWV O hO hext p hp
  have he := A.phase_profile_eq_on_exterior_closure i hT hV hG hO hext 1 p hp.1
  have hfirst := hbound V W hV hW c 1 hc zero_le_one le_rfl hWV p hp.2
  have hsecond := hbound F G hF hG b 1 hb zero_le_one le_rfl hGF p hp.2
  have ht := norm_sub_le_norm_sub_add_norm_sub (realBoundaryProfile (A.phaseRealChartMap i T W) 1 (baseEquiv p))
    (realBoundaryProfile (A.phaseRealChartMap i T V) 1 (baseEquiv p))
    (realBoundaryProfile (A.phaseRealChartMap i T F) 1 (baseEquiv p))
  rw [he] at ht hfirst
  exact ht.trans ((add_le_add hfirst hsecond).trans_eq (by ring))
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma planeRead_eventuallyEq_at_source {F G : M → Space} {p : M}
    (hFG : F =ᶠ[𝓝 p] G) (i : A.centers) (hp : p ∈ (chart (i : M)).source) :
    (spaceCoordinates ∘ A.vectorPlaneRead i F) =ᶠ[
      𝓝 (planeCoordinateIsometry (chart (i : M) p))]
        (spaceCoordinates ∘ A.vectorPlaneRead i G) := by
  have ht : Tendsto (fun x : SmallModes.Base => (chart (i : M)).symm (planeCoordinateIsometry.symm x))
      (𝓝 (planeCoordinateIsometry (chart (i : M) p))) (𝓝 p) := by
    have hc : Tendsto (chart (i : M)).symm (𝓝 (chart (i : M) p)) (𝓝 p) := by
      simpa only [(chart (i : M)).left_inv hp] using
        ((chart (i : M)).continuousAt_symm ((chart (i : M)).map_source hp)).tendsto
    have hi : Tendsto planeCoordinateIsometry.symm
        (𝓝 (planeCoordinateIsometry (chart (i : M) p))) (𝓝 (chart (i : M) p)) := by
      simpa only [LinearIsometryEquiv.symm_apply_apply] using
        (planeCoordinateIsometry.symm.continuousAt (x := planeCoordinateIsometry (chart (i : M) p))).tendsto
    exact hc.comp hi
  filter_upwards [hFG.comp_tendsto ht] with x hx
  change spaceCoordinates (localize (i : M) (A.outer i) F (planeCoordinateIsometry.symm x)) =
    spaceCoordinates (localize (i : M) (A.outer i) G (planeCoordinateIsometry.symm x))
  unfold localize
  by_cases hxT : planeCoordinateIsometry.symm x ∈ (chart (i : M)).target
  · simp only [indicator_of_mem hxT]
    change F ((chart (i : M)).symm (planeCoordinateIsometry.symm x)) =
      G ((chart (i : M)).symm (planeCoordinateIsometry.symm x)) at hx
    rw [hx]
  · simp only [indicator_of_notMem hxT]
lemma planeRead_jets_eq_on_exterior_closure {F G : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hG : ContMDiff planeModel spaceModel ∞ G)
    {O : Set M} (hext : ∀ p ∈ O, F =ᶠ[𝓝 p] G)
    (i : A.centers) (m : ℕ) :
    ∀ p ∈ closure O, p ∈ (chart (i : M)).source →
      iteratedFDeriv ℝ m (spaceCoordinates ∘ A.vectorPlaneRead i F)
        (planeCoordinateIsometry (chart (i : M) p)) =
      iteratedFDeriv ℝ m (spaceCoordinates ∘ A.vectorPlaneRead i G)
        (planeCoordinateIsometry (chart (i : M) p)) := by
  let U := (chart (i : M)).source
  have hU : IsOpen U := (chart (i : M)).open_source
  let a := fun p => iteratedFDeriv ℝ m (spaceCoordinates ∘ A.vectorPlaneRead i F)
    (planeCoordinateIsometry (chart (i : M) p))
  let b := fun p => iteratedFDeriv ℝ m (spaceCoordinates ∘ A.vectorPlaneRead i G)
    (planeCoordinateIsometry (chart (i : M) p))
  have hca : ContinuousOn a U :=
    ((spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hF)).continuous_iteratedFDeriv
      (WithTop.coe_le_coe.mpr le_top)).comp_continuousOn (planeCoordinateIsometry.continuous.comp_continuousOn (chart (i : M)).continuousOn)
  have hcb : ContinuousOn b U :=
    ((spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hG)).continuous_iteratedFDeriv
      (WithTop.coe_le_coe.mpr le_top)).comp_continuousOn (planeCoordinateIsometry.continuous.comp_continuousOn (chart (i : M)).continuousOn)
  have he : EqOn a b (O ∩ U) := by
    intro p hp
    exact ((A.planeRead_eventuallyEq_at_source (hext p hp.1) i hp.2).iteratedFDeriv ℝ m).eq_of_nhds
  have hclosed := he.of_subset_closure (hca.mono inter_subset_right) (hcb.mono inter_subset_right)
    (fun p hp => ⟨subset_closure hp.1,hp.2⟩) hU.closure_inter
  exact fun p hp hpU => hclosed ⟨hp,hpU⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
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
theorem exterior_read_C2_bound_closure (j : A.centers) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ F G V W : M → Space,
      ContMDiff planeModel spaceModel ∞ F → ContMDiff planeModel spaceModel ∞ G →
      ContMDiff planeModel spaceModel ∞ V → ContMDiff planeModel spaceModel ∞ W →
      ∀ b c : ℝ, 0 ≤ b → 0 ≤ c →
      A.WeightedBound 1 2 b (G-F) → A.WeightedBound 1 2 c (W-V) →
      ∀ O : Set M, (∀ q ∈ O, V =ᶠ[𝓝 q] G) →
      ∀ p ∈ closure O, p ∈ tsupport (A.weight j) →
      ∀ m ≤ 2,
      ‖iteratedFDeriv ℝ m (spaceCoordinates ∘ A.vectorPlaneRead j (W-F))
        (planeCoordinateIsometry (chart (j : M) p))‖ ≤ D*(b+c) := by
  obtain ⟨D,hD,hd⟩ := A.vectorPlaneRead_bound (V := Space) j 2
  refine ⟨‖spaceCoordinates.toContinuousLinearMap‖*D,
    mul_nonneg (norm_nonneg _) hD,?_⟩
  intro F G V W hF hG hV hW b c hb hc hGF hWV O hext p hpO hp m hm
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
  have he' : ∀ q ∈ O, W-F =ᶠ[𝓝 q] H := by
    intro q hq
    filter_upwards [hext q hq] with x hx
    dsimp [H]
    rw [hx]
    abel
  have hjet := A.planeRead_jets_eq_on_exterior_closure (hW.sub hF) hH he' j m
    p hpO (A.weight_support j hp)
  change iteratedFDeriv ℝ m (spaceCoordinates ∘ A.vectorPlaneRead j (W-F))
    (planeCoordinateIsometry (chart (j : M) p)) = _ at hjet
  rw [hjet]
  simpa only [one_pow,one_mul,iteratedFDerivWithin_univ,mul_assoc] using
    hlinear m hm (planeCoordinateIsometry (chart (j : M) p)) (mem_univ _)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Filter
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes
lemma realBoundaryProfile_sub {F G : RField 4} (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) (z : ℝ) (p : Base) :
    realBoundaryProfile (G-F) z p = realBoundaryProfile G z p-realBoundaryProfile F z p := by
  have hd (v : Base) : coordDeriv v (G-F) = coordDeriv v G-coordDeriv v F := by
    funext y
    change (fderiv ℝ (G-F) y) v = _
    rw [fderiv_sub (hG.differentiable (by simp) y) (hF.differentiable (by simp) y)]
    rfl
  have hdd (v w : Base) : coordDeriv v (coordDeriv w (G-F)) =
      coordDeriv v (coordDeriv w G)-coordDeriv v (coordDeriv w F) := by
    rw [hd]
    funext y
    change (fderiv ℝ (coordDeriv w G-coordDeriv w F) y) v = _
    rw [fderiv_sub ((contDiff_real_coordDeriv hG w).differentiable (by simp) y)
      ((contDiff_real_coordDeriv hF w).differentiable (by simp) y)]
    rfl
  funext i
  fin_cases i
  · exact congrFun (hd dx) p
  · exact congrFun (hd dy) p
  · exact congrFun (hdd dy dy) p
  · exact congrFun (hdd dx dy) p
  · change z • coordDeriv dx (coordDeriv dx (G-F)) p =
      z • coordDeriv dx (coordDeriv dx G) p-z • coordDeriv dx (coordDeriv dx F) p
    rw [congrFun (hdd dx dx) p,Pi.sub_apply,smul_sub]
lemma realBoundaryProfile_one_bound {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (p : Base) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k F p‖ ≤ C) :
    ‖realBoundaryProfile F 1 p‖ ≤ C := by
  have h1 : ‖fderiv ℝ F p‖ ≤ C := by simpa only [norm_iteratedFDeriv_one] using hb 1 (by omega)
  have h2 : ‖fderiv ℝ (fderiv ℝ F) p‖ ≤ C := by
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact hb 2 (by omega)
  have hv (v : Base) (hv : ‖v‖ ≤ 1) : ‖coordDeriv v F p‖ ≤ C := by
    exact ((fderiv ℝ F p).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans (by simpa using h1))
  have hvw (v w : Base) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
      ‖coordDeriv v (coordDeriv w F) p‖ ≤ C := by
    rw [real_second_coordDeriv ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p)]
    exact ((fderiv ℝ (fderiv ℝ F) p v).le_opNorm w).trans
      ((mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans (by
        simpa only [mul_one] using ((fderiv ℝ (fderiv ℝ F) p).le_opNorm v).trans
          ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans (by simpa using h2))))
  have hx : ‖dx‖ ≤ 1 := by simp [dx]
  have hy : ‖dy‖ ≤ 1 := by simp [dy]
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro i
  fin_cases i
  · exact hv dx hx
  · exact hv dy hy
  · exact hvw dy dy hy hy
  · exact hvw dx dy hx hy
  · change ‖(1 : ℝ) • coordDeriv dx (coordDeriv dx F) p‖ ≤ C
    simpa only [one_smul] using hvw dx dx hx hx
end ClosedSurfaceR4.GeometryPreservation
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial RealModes SmallModes GeometryPreservation
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem exterior_profile_bound (j : A.centers)
    (houter : ∀ x ∈ tsupport (A.weight j), A.outer j =ᶠ[𝓝 x] (fun _ => 1)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ F G V W : M → Space,
      ContMDiff planeModel spaceModel ∞ F → ContMDiff planeModel spaceModel ∞ G →
      ContMDiff planeModel spaceModel ∞ V → ContMDiff planeModel spaceModel ∞ W →
      ∀ b c : ℝ, 0 ≤ b → 0 ≤ c →
      A.WeightedBound 1 2 b (G-F) → A.WeightedBound 1 2 c (W-V) →
      ∀ p ∈ tsupport (A.weight j), V =ᶠ[𝓝 p] G →
      ‖realBoundaryProfile (spaceCoordinates ∘ A.vectorPlaneRead j W) 1
        (planeCoordinateIsometry (chart (j : M) p))-
        realBoundaryProfile (spaceCoordinates ∘ A.vectorPlaneRead j F) 1
        (planeCoordinateIsometry (chart (j : M) p))‖ ≤ D*(b+c) := by
  obtain ⟨D,hD,hbound⟩ := A.exterior_read_C2_bound j houter
  refine ⟨D,hD,?_⟩
  intro F G V W hF hG hV hW b c hb hc hGF hWV p hp he
  have hF' := spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth j hF)
  have hW' := spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth j hW)
  rw [← realBoundaryProfile_sub hF' hW']
  have heq : (spaceCoordinates ∘ A.vectorPlaneRead j W)-(spaceCoordinates ∘ A.vectorPlaneRead j F) =
      spaceCoordinates ∘ A.vectorPlaneRead j (W-F) := by
    rw [A.vectorPlaneRead_sub]
    funext y
    exact (map_sub spaceCoordinates _ _).symm
  rw [heq]
  exact realBoundaryProfile_one_bound
    (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth j (hW.sub hF))) _
    (mul_nonneg hD (add_nonneg hb hc)) (hbound F G V W hF hG hV hW b c hb hc hGF hWV p hp he)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Filter
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial RealModes SmallModes GeometryPreservation
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem exterior_profile_bound_closure (j : A.centers) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ F G V W : M → Space,
      ContMDiff planeModel spaceModel ∞ F → ContMDiff planeModel spaceModel ∞ G →
      ContMDiff planeModel spaceModel ∞ V → ContMDiff planeModel spaceModel ∞ W →
      ∀ b c : ℝ, 0 ≤ b → 0 ≤ c →
      A.WeightedBound 1 2 b (G-F) → A.WeightedBound 1 2 c (W-V) →
      ∀ O : Set M, (∀ q ∈ O, V =ᶠ[𝓝 q] G) →
      ∀ p ∈ closure O, p ∈ tsupport (A.weight j) →
      ‖realBoundaryProfile (spaceCoordinates ∘ A.vectorPlaneRead j W) 1
        (planeCoordinateIsometry (chart (j : M) p))-
        realBoundaryProfile (spaceCoordinates ∘ A.vectorPlaneRead j F) 1
        (planeCoordinateIsometry (chart (j : M) p))‖ ≤ D*(b+c) := by
  obtain ⟨D,hD,hbound⟩ := A.exterior_read_C2_bound_closure j
  refine ⟨D,hD,?_⟩
  intro F G V W hF hG hV hW b c hb hc hGF hWV O hext p hpO hp
  have hF' := spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth j hF)
  have hW' := spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth j hW)
  rw [← realBoundaryProfile_sub hF' hW']
  have heq : (spaceCoordinates ∘ A.vectorPlaneRead j W)-(spaceCoordinates ∘ A.vectorPlaneRead j F) =
      spaceCoordinates ∘ A.vectorPlaneRead j (W-F) := by
    rw [A.vectorPlaneRead_sub]
    funext y
    exact (map_sub spaceCoordinates _ _).symm
  rw [heq]
  exact realBoundaryProfile_one_bound
    (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth j (hW.sub hF))) _
    (mul_nonneg hD (add_nonneg hb hc)) (hbound F G V W hF hG hV hW b c hb hc hGF hWV O hext p hpO hp)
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
theorem exterior_projected_normal_close_closure {F n : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hn : ContMDiff planeModel spaceModel ∞ n)
    (hunit : ∀ p, ‖n p‖ = 1)
    (hN : ∀ p v, inner ℝ (surfaceDifferential F p v) (n p) = 0)
    (hD : ∀ i p, p ∈ tsupport (A.weight i) →
      gramDet (coordDeriv dx (spaceCoordinates ∘ A.vectorPlaneRead i F)
        (planeCoordinateIsometry (chart (i : M) p)))
      (coordDeriv dy (spaceCoordinates ∘ A.vectorPlaneRead i F)
        (planeCoordinateIsometry (chart (i : M) p))) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ G V W : M → Space,
      ContMDiff planeModel spaceModel ∞ G → ContMDiff planeModel spaceModel ∞ V →
      ContMDiff planeModel spaceModel ∞ W → ∀ b c : ℝ, 0 ≤ b → 0 ≤ c → b+c < ρ →
      A.WeightedBound 1 2 b (G-F) → A.WeightedBound 1 2 c (W-V) →
      ∀ O : Set M, (∀ q ∈ O, V =ᶠ[𝓝 q] G) →
      ∀ p ∈ closure O,
      A.projectedNormalField W n p ≠ 0 ∧ ‖A.unitProjectedNormalField W n p-n p‖ < ε := by
  classical
  obtain ⟨δ,hδ,hnear⟩ := A.compact_atlas_projection_stability hF hn hunit hN hD hε
  choose D hD0 hbound using fun i => A.exterior_read_C2_bound_closure i
  obtain ⟨ρ,hρ,_,hle⟩ := finite_positive_threshold (fun i => δ/(D i+1))
    (fun i => div_pos hδ (by have := hD0 i; positivity))
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV hW b c hb hc hbc hGF hWV O hext p hpO
  apply hnear W p
  intro i hi v hv
  have hp := subset_tsupport (A.weight i) hi
  have hd := hbound i F G V W hF hG hV hW b c hb hc hGF hWV O hext p hpO hp 1 (by omega)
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
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates RealModes SmallModes GeometryPreservation
variable {M X : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A B : SmoothingAtlas M)
theorem cross_phase_exterior_control {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (hI : ∀ p, Function.Injective (surfaceDifferential F p)) (n : PreferredNormal F)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (i : B.centers) {T : JetPolynomial.Base → JetPolynomial.Base} (hT : ContDiff ℝ ∞ T)
    {S : Set JetPolynomial.Base} (hS : IsOpen S) (hSc : IsCompact (closure S))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ G V W : M → Space,
      ContMDiff planeModel spaceModel ∞ G → ContMDiff planeModel spaceModel ∞ V →
      ContMDiff planeModel spaceModel ∞ W → ∀ b c : ℝ, 0 ≤ b → 0 ≤ c → b+c < ρ →
      A.WeightedBound 1 2 b (G-F) → A.WeightedBound 1 2 c (W-V) →
      ∀ (O : Set M) (P : Set JetPolynomial.Base),
      (∀ y ∈ P, T y ∈ (chart (i : M)).target) →
      (∀ y ∈ P, (chart (i : M)).symm (T y) ∈ O) →
      (∀ y ∈ O, V =ᶠ[𝓝 y] G) → ∀ p ∈ closure O, ∀ q ∈ closure P ∩ S,
      A.projectedNormalField W n.vector p ≠ 0 ∧
      ‖spaceCoordinates (A.unitProjectedNormalField W n.vector p)-spaceCoordinates (n.vector p)‖ < ε ∧
      ‖realBoundaryProfile (B.phaseRealChartMap i T W) 1 (baseEquiv q)-
        realBoundaryProfile (B.phaseRealChartMap i T F) 1 (baseEquiv q)‖ < ε := by
  obtain ⟨D,hD,hbound⟩ := B.phase_exterior_profile_bound_closure i hT hS hSc
  obtain ⟨E,hE,hchange⟩ := A.weightedBound_change_atlas (V := Space) B 2
  let L := ‖spaceCoordinates.toContinuousLinearMap‖
  have hL : 0 ≤ L := norm_nonneg _
  have hLp : 0 < L+1 := by positivity
  obtain ⟨r,hr,hnorm⟩ := A.exterior_projected_normal_close_closure hF n.smooth n.unit n.normal
    (fun j y hy => A.planeRead_gram_of_immersion hF hI houter j hy) (div_pos hε hLp)
  have hDE : 0 ≤ D*E := mul_nonneg hD hE
  refine ⟨min r (ε/(D*E+1)),lt_min hr (div_pos hε (by positivity)),?_⟩
  intro G V W hG hV hW b c hb hc hbc hGF hWV O P hP hPO hext p hp q hq
  obtain ⟨hne,hnear⟩ := hnorm G V W hG hV hW b c hb hc
    (hbc.trans_le (min_le_left _ _)) hGF hWV O hext p hp
  have hprof := hbound F G V W hF hG hV hW (E*b) (E*c) (mul_nonneg hE hb) (mul_nonneg hE hc)
    (hchange (G-F) 1 b zero_lt_one le_rfl hb (hG.sub hF) hGF)
    (hchange (W-V) 1 c zero_lt_one le_rfl hc (hW.sub hV) hWV)
    P hP (fun y hy => hext _ (hPO y hy)) q hq
  have hsmall : D*(E*b+E*c) < ε := by
    have ht := (lt_div_iff₀ (by positivity : 0 < D*E+1)).mp
      (hbc.trans_le (min_le_right _ _))
    have hbc0 : 0 ≤ b+c := add_nonneg hb hc
    nlinarith
  refine ⟨hne,?_,hprof.trans_lt hsmall⟩
  rw [← map_sub]
  calc
    ‖spaceCoordinates (A.unitProjectedNormalField W n.vector p-n.vector p)‖ ≤
        L*‖A.unitProjectedNormalField W n.vector p-n.vector p‖ :=
      spaceCoordinates.toContinuousLinearMap.le_opNorm _
    _ ≤ (L+1)*‖A.unitProjectedNormalField W n.vector p-n.vector p‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L+1)*(ε/(L+1)) := mul_lt_mul_of_pos_left hnear hLp
    _ = ε := mul_div_cancel₀ _ hLp.ne'
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes NormalFrame VelocityFrame
public def boundaryJetSecond (J : BoundaryProfile) (v w : Base) : Vec :=
  realNormalPart (J 0) (J 1)
    ((v.1*w.1) • J 4+(v.1*w.2+v.2*w.1) • J 3+(v.2*w.2) • J 2)
public def boundaryJetCrossing (J : BoundaryProfile) (v w : Base) (κ : ℝ) : ℝ :=
  (boundaryJetSecond J v w ⬝ᵥ normalize (boundaryJetSecond J v v))^2+
    κ*NormalFrame.gramDet (v.1 • J 0+v.2 • J 1) (w.1 • J 0+w.2 • J 1)
lemma boundaryJetSecond_actual {F : RField 4} (hF : ContDiff ℝ ∞ F) (p v w : Base) :
    boundaryJetSecond (realBoundaryProfile F 1 p) v w = realSecondForm F v w p := by
  unfold boundaryJetSecond realBoundaryProfile realSecondForm
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,one_smul]
  rw [second_coordDeriv_bilinear hF v w p]
lemma boundaryJetCrossing_actual {F : RField 4} (hF : ContDiff ℝ ∞ F) (p v w : Base) (κ : ℝ) :
    boundaryJetCrossing (realBoundaryProfile F 1 p) v w κ = orderedCrossing F v w p κ := by
  unfold boundaryJetCrossing orderedCrossing
  rw [boundaryJetSecond_actual hF,boundaryJetSecond_actual hF]
  simp only [realBoundaryProfile,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [← coordDeriv_eq_basis F v,← coordDeriv_eq_basis F w]
lemma continuousAt_boundaryJetSecond {J : BoundaryProfile} (v w : Base)
    (hD : NormalFrame.gramDet (J 0) (J 1) ≠ 0) :
    ContinuousAt (fun a : BoundaryProfile × (Base × Base) => boundaryJetSecond a.1 a.2.1 a.2.2)
      (J,v,w) := by
  have h0 : ContDiff ℝ ∞ (fun a : BoundaryProfile × (Base × Base) => a.1 0) :=
    (ContinuousLinearMap.proj 0 : BoundaryProfile →L[ℝ] Vec).contDiff.comp contDiff_fst
  have h1 : ContDiff ℝ ∞ (fun a : BoundaryProfile × (Base × Base) => a.1 1) :=
    (ContinuousLinearMap.proj 1 : BoundaryProfile →L[ℝ] Vec).contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun a : BoundaryProfile × (Base × Base) =>
      (a.2.1.1*a.2.2.1) • a.1 4+(a.2.1.1*a.2.2.2+a.2.1.2*a.2.2.1) • a.1 3+
        (a.2.1.2*a.2.2.2) • a.1 2) := by fun_prop
  exact (contDiffAt_realNormalPart h0.contDiffAt h1.contDiffAt h2.contDiffAt hD).continuousAt
lemma continuousAt_boundaryJetCrossing {J : BoundaryProfile} {v w : Base} {κ : ℝ}
    (hD : NormalFrame.gramDet (J 0) (J 1) ≠ 0) (hP : boundaryJetSecond J v v ≠ 0) :
    ContinuousAt (fun a : BoundaryProfile × (Base × (Base × ℝ)) =>
      boundaryJetCrossing a.1 a.2.1 a.2.2.1 a.2.2.2) (J,v,w,κ) := by
  let Z := BoundaryProfile × (Base × (Base × ℝ))
  have hm : Continuous (fun a : Z => (a.1,a.2.1,a.2.2.1)) := by fun_prop
  have hp : Continuous (fun a : Z => (a.1,a.2.1,a.2.1)) := by fun_prop
  have hM := (continuousAt_boundaryJetSecond v w hD).comp
    (f := fun a : Z => (a.1,a.2.1,a.2.2.1)) (x := (J,v,w,κ)) hm.continuousAt
  have hV := (continuousAt_boundaryJetSecond v v hD).comp
    (f := fun a : Z => (a.1,a.2.1,a.2.1)) (x := (J,v,w,κ)) hp.continuousAt
  have hn := (normalize_smoothAt contDiffAt_id hP).continuousAt.comp
    (f := fun a : Z => boundaryJetSecond a.1 a.2.1 a.2.1) (x := (J,v,w,κ)) hV
  have hdot : ContinuousAt (fun a : Z => boundaryJetSecond a.1 a.2.1 a.2.2.1 ⬝ᵥ
      normalize (boundaryJetSecond a.1 a.2.1 a.2.1)) (J,v,w,κ) := by
    have hd : Continuous (fun p : Vec × Vec => p.1 ⬝ᵥ p.2) := by
      unfold dotProduct
      fun_prop
    exact hd.continuousAt.comp (f := fun a : Z =>
      (boundaryJetSecond a.1 a.2.1 a.2.2.1,normalize (boundaryJetSecond a.1 a.2.1 a.2.1)))
      (x := (J,v,w,κ)) (hM.prodMk hn)
  have hgram : Continuous (fun a : Z => a.2.2.2*
      NormalFrame.gramDet (a.2.1.1 • a.1 0+a.2.1.2 • a.1 1) (a.2.2.1.1 • a.1 0+a.2.2.1.2 • a.1 1)) := by
    have hp : Continuous (fun a : Z =>
        (a.2.1.1 • a.1 0+a.2.1.2 • a.1 1,a.2.2.1.1 • a.1 0+a.2.2.1.2 • a.1 1)) := by
      dsimp [Z]
      fun_prop
    exact (show Continuous (fun a : Z => a.2.2.2) by fun_prop).mul
      (contDiff_gram_pair.continuous.comp hp)
  exact (hdot.pow 2).add hgram.continuousAt
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Matrix Topology
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes NormalFrame VelocityFrame
public def boundaryJetAvoidance : Set (BoundaryProfile × (Vec × Base)) :=
  {a | NormalFrame.gramDet (a.1 0) (a.1 1) ≠ 0 ∧
    boundaryJetSecond a.1 a.2.2 a.2.2 ≠ 0 ∧
    a.2.1 ≠ -normalize (boundaryJetSecond a.1 a.2.2 a.2.2)}
lemma isOpen_boundaryJetAvoidance : IsOpen boundaryJetAvoidance := by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  let Z := BoundaryProfile × (Vec × Base)
  have hd : Continuous (fun a : Z => NormalFrame.gramDet (a.1 0) (a.1 1)) := by
    exact contDiff_gram_pair.continuous.comp (show Continuous (fun a : Z => (a.1 0,a.1 1)) by
      dsimp [Z]
      fun_prop)
  have hm : Continuous (fun a : Z => (a.1,a.2.2,a.2.2)) := by fun_prop
  have hP := (continuousAt_boundaryJetSecond a.2.2 a.2.2 ha.1).comp
    (f := fun a : Z => (a.1,a.2.2,a.2.2)) (x := a) hm.continuousAt
  have hnorm := (normalize_smoothAt contDiffAt_id ha.2.1).continuousAt.comp
    (f := fun a : Z => boundaryJetSecond a.1 a.2.2 a.2.2) (x := a) hP
  have hn : Continuous (fun a : Z => a.2.1) := by fun_prop
  have hne := (hn.continuousAt.sub hnorm.neg).eventually_ne (sub_ne_zero.mpr ha.2.2)
  filter_upwards [hd.continuousAt.eventually_ne ha.1,hP.eventually_ne ha.2.1,hne] with b hbD hbP hbn
  exact ⟨hbD,hbP,sub_ne_zero.mp hbn⟩
theorem compact_boundary_jet_avoidance {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {J : X → BoundaryProfile} {n : X → Vec} {v : X → Base}
    (hJ : Continuous J) (hn : Continuous n) (hv : Continuous v)
    (hold : ∀ x, (J x,n x,v x) ∈ boundaryJetAvoidance) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ∀ H : BoundaryProfile, ∀ m : Vec,
      ‖H-J x‖ < δ → ‖m-n x‖ < δ → (H,m,v x) ∈ boundaryJetAvoidance := by
  let f := fun x => (J x,n x,v x)
  have hf : Continuous f := hJ.prodMk (hn.prodMk hv)
  obtain ⟨δ,hδ,hsub⟩ := (isCompact_range hf).exists_cthickening_subset_open
    isOpen_boundaryJetAvoidance (by rintro _ ⟨x,rfl⟩; exact hold x)
  refine ⟨δ,hδ,?_⟩
  intro x H m hH hm
  apply hsub
  apply Metric.thickening_subset_cthickening
  apply Metric.mem_thickening_iff.mpr
  refine ⟨f x,mem_range_self x,?_⟩
  change dist (H,(m,v x)) (J x,(n x,v x)) < δ
  rw [Prod.dist_eq,dist_prod_same_right,dist_eq_norm,dist_eq_norm]
  exact max_lt hH hm
theorem compact_actual_exterior_avoidance {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {F : RField 4} (hF : ContDiff ℝ ∞ F) {p : X → Base} {n : X → Vec} {v : X → Base}
    (hp : Continuous p) (hn : Continuous n) (hv : Continuous v)
    (hD : ∀ x, NormalFrame.gramDet (coordDeriv dx F (p x)) (coordDeriv dy F (p x)) ≠ 0)
    (hP : ∀ x, realSecondForm F (v x) (v x) (p x) ≠ 0)
    (havoid : ∀ x, n x ≠ -normalize (realSecondForm F (v x) (v x) (p x))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ∀ G : RField 4, ContDiff ℝ ∞ G → ∀ m : Vec,
      ‖realBoundaryProfile G 1 (p x)-realBoundaryProfile F 1 (p x)‖ < δ →
      ‖m-n x‖ < δ → realSecondForm G (v x) (v x) (p x) ≠ 0 ∧
        m ≠ -normalize (realSecondForm G (v x) (v x) (p x)) := by
  have hJ : Continuous (fun x => realBoundaryProfile F 1 (p x)) :=
    (realBoundaryProfile_smooth hF 1).continuous.comp hp
  obtain ⟨δ,hδ,hclose⟩ := compact_boundary_jet_avoidance hJ hn hv (by
    intro x
    refine ⟨hD x,?_,?_⟩ <;> rw [boundaryJetSecond_actual hF]
    · exact hP x
    · exact havoid x)
  refine ⟨δ,hδ,?_⟩
  intro x G hG m hnear hm
  have hh := hclose x (realBoundaryProfile G 1 (p x)) m hnear hm
  simpa only [boundaryJetSecond_actual hG] using hh.2
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes NormalFrame
public def boundaryJetCurvature (J : BoundaryProfile) : ℝ :=
  (boundaryJetSecond J dx dx ⬝ᵥ boundaryJetSecond J dy dy -
    boundaryJetSecond J dx dy ⬝ᵥ boundaryJetSecond J dx dy) / gramDet (J 0) (J 1)
lemma boundaryJetCurvature_actual {F : RField 4} (hF : ContDiff ℝ ∞ F) (p : Base)
    (hD : gramDet (coordDeriv dx F p) (coordDeriv dy F p) ≠ 0) :
    boundaryJetCurvature (realBoundaryProfile F 1 p) =
      coordinateGaussianCurvature (realMetric F dx dx) (realMetric F dx dy)
        (realMetric F dy dy) p := by
  unfold boundaryJetCurvature
  rw [boundaryJetSecond_actual hF,boundaryJetSecond_actual hF,boundaryJetSecond_actual hF,
    gauss_metric_identity hF p hD]
  rfl
lemma continuousAt_boundaryJetCurvature {J : BoundaryProfile}
    (hD : gramDet (J 0) (J 1) ≠ 0) : ContinuousAt boundaryJetCurvature J := by
  have hB (v w : Base) : ContinuousAt (fun H => boundaryJetSecond H v w) J :=
    (continuousAt_boundaryJetSecond v w hD).comp
      (f := fun H => (H,v,w)) (x := J) (by fun_prop)
  have hd : Continuous (fun p : Vec × Vec => p.1 ⬝ᵥ p.2) := by
    unfold dotProduct
    fun_prop
  have hg : Continuous (fun H : BoundaryProfile => gramDet (H 0) (H 1)) :=
    contDiff_gram_pair.continuous.comp
      (show Continuous (fun H : BoundaryProfile => (H 0,H 1)) by fun_prop)
  exact ((hd.continuousAt.comp ((hB dx dx).prodMk (hB dy dy))).sub
    (hd.continuousAt.comp ((hB dx dy).prodMk (hB dx dy)))).div hg.continuousAt hD
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Matrix Topology
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes NormalFrame VelocityFrame
public def boundaryJetPositivity : Set (BoundaryProfile × (Vec × Base)) :=
  {a | NormalFrame.gramDet (a.1 0) (a.1 1) ≠ 0 ∧
    0 < boundaryJetSecond a.1 a.2.2 a.2.2 ⬝ᵥ a.2.1}
lemma isOpen_boundaryJetPositivity : IsOpen boundaryJetPositivity := by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  let Z := BoundaryProfile × (Vec × Base)
  have hd : Continuous (fun a : Z => NormalFrame.gramDet (a.1 0) (a.1 1)) :=
    contDiff_gram_pair.continuous.comp (show Continuous (fun a : Z => (a.1 0,a.1 1)) by
      dsimp [Z]
      fun_prop)
  have hm : Continuous (fun a : Z => (a.1,a.2.2,a.2.2)) := by fun_prop
  have hP := (continuousAt_boundaryJetSecond a.2.2 a.2.2 ha.1).comp
    (f := fun a : Z => (a.1,a.2.2,a.2.2)) (x := a) hm.continuousAt
  have hn : Continuous (fun a : Z => a.2.1) := by fun_prop
  have hdot : Continuous (fun p : Vec × Vec => p.1 ⬝ᵥ p.2) := by
    unfold dotProduct
    fun_prop
  have hh := hdot.continuousAt.comp (f := fun a : Z =>
    (boundaryJetSecond a.1 a.2.2 a.2.2,a.2.1)) (x := a) (hP.prodMk hn.continuousAt)
  filter_upwards [hd.continuousAt.eventually_ne ha.1,hh.eventually (isOpen_Ioi.mem_nhds ha.2)] with b hb hp
  exact ⟨hb,hp⟩
theorem compact_boundary_jet_positivity {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {J : X → BoundaryProfile} {n : X → Vec} {v : X → Base}
    (hJ : Continuous J) (hn : Continuous n) (hv : Continuous v)
    (hold : ∀ x, (J x,n x,v x) ∈ boundaryJetPositivity) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ∀ H : BoundaryProfile, ∀ m : Vec,
      ‖H-J x‖ < δ → ‖m-n x‖ < δ → 0 < boundaryJetSecond H (v x) (v x) ⬝ᵥ m := by
  let f := fun x => (J x,n x,v x)
  have hf : Continuous f := hJ.prodMk (hn.prodMk hv)
  obtain ⟨δ,hδ,hsub⟩ := (isCompact_range hf).exists_cthickening_subset_open
    isOpen_boundaryJetPositivity (by rintro _ ⟨x,rfl⟩; exact hold x)
  refine ⟨δ,hδ,?_⟩
  intro x H m hH hm
  apply And.right (a := NormalFrame.gramDet (H 0) (H 1) ≠ 0)
  change (H,m,v x) ∈ boundaryJetPositivity
  apply hsub
  apply Metric.thickening_subset_cthickening
  apply Metric.mem_thickening_iff.mpr
  refine ⟨f x,mem_range_self x,?_⟩
  change dist (H,(m,v x)) (J x,(n x,v x)) < δ
  rw [Prod.dist_eq,dist_prod_same_right,dist_eq_norm,dist_eq_norm]
  exact max_lt hH hm
theorem compact_actual_exterior_pairing {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {F : RField 4} (hF : ContDiff ℝ ∞ F) {p : X → Base} {n : X → Vec} {v : X → Base}
    (hp : Continuous p) (hn : Continuous n) (hv : Continuous v)
    (hD : ∀ x, NormalFrame.gramDet (coordDeriv dx F (p x)) (coordDeriv dy F (p x)) ≠ 0)
    (hpositive : ∀ x, 0 < realSecondForm F (v x) (v x) (p x) ⬝ᵥ n x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ∀ G : RField 4, ContDiff ℝ ∞ G → ∀ m : Vec,
      ‖realBoundaryProfile G 1 (p x)-realBoundaryProfile F 1 (p x)‖ < δ →
      ‖m-n x‖ < δ → 0 < realSecondForm G (v x) (v x) (p x) ⬝ᵥ m := by
  have hJ : Continuous (fun x => realBoundaryProfile F 1 (p x)) :=
    (realBoundaryProfile_smooth hF 1).continuous.comp hp
  obtain ⟨δ,hδ,hclose⟩ := compact_boundary_jet_positivity hJ hn hv (by
    intro x
    refine ⟨hD x,?_⟩
    rw [boundaryJetSecond_actual hF]
    exact hpositive x)
  refine ⟨δ,hδ,?_⟩
  intro x G hG m hnear hm
  simpa only [boundaryJetSecond_actual hG] using hclose x (realBoundaryProfile G 1 (p x)) m hnear hm
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Matrix Topology
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes NormalFrame VelocityFrame
public def boundaryJetCrossings : Set (BoundaryProfile × (Base × (Base × ℝ))) :=
  {a | NormalFrame.gramDet (a.1 0) (a.1 1) ≠ 0 ∧
    boundaryJetSecond a.1 a.2.1 a.2.1 ≠ 0 ∧
    boundaryJetSecond a.1 a.2.2.1 a.2.2.1 ≠ 0 ∧
    0 < boundaryJetCrossing a.1 a.2.1 a.2.2.1 a.2.2.2 ∧
    0 < boundaryJetCrossing a.1 a.2.2.1 a.2.1 a.2.2.2}
lemma isOpen_boundaryJetCrossings : IsOpen boundaryJetCrossings := by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  let Z := BoundaryProfile × (Base × (Base × ℝ))
  have hd : Continuous (fun a : Z => NormalFrame.gramDet (a.1 0) (a.1 1)) :=
    contDiff_gram_pair.continuous.comp (show Continuous (fun a : Z => (a.1 0,a.1 1)) by
      dsimp [Z]
      fun_prop)
  have hm : Continuous (fun a : Z => (a.1,a.2.1,a.2.1)) := by fun_prop
  have hn : Continuous (fun a : Z => (a.1,a.2.2.1,a.2.2.1)) := by fun_prop
  have hP := (continuousAt_boundaryJetSecond a.2.1 a.2.1 ha.1).comp
    (f := fun a : Z => (a.1,a.2.1,a.2.1)) (x := a) hm.continuousAt
  have hQ := (continuousAt_boundaryJetSecond a.2.2.1 a.2.2.1 ha.1).comp
    (f := fun a : Z => (a.1,a.2.2.1,a.2.2.1)) (x := a) hn.continuousAt
  have hc := continuousAt_boundaryJetCrossing (w := a.2.2.1) (κ := a.2.2.2) ha.1 ha.2.1
  have hswap : Continuous (fun a : Z => (a.1,a.2.2.1,a.2.1,a.2.2.2)) := by fun_prop
  have hr := (continuousAt_boundaryJetCrossing (w := a.2.1) (κ := a.2.2.2) ha.1 ha.2.2.1).comp
    (f := fun a : Z => (a.1,a.2.2.1,a.2.1,a.2.2.2)) (x := a) hswap.continuousAt
  filter_upwards [hd.continuousAt.eventually_ne ha.1,hP.eventually_ne ha.2.1,
    hQ.eventually_ne ha.2.2.1,hc.eventually (isOpen_Ioi.mem_nhds ha.2.2.2.1),
    hr.eventually (isOpen_Ioi.mem_nhds ha.2.2.2.2)] with b hb hP hQ hc hr
  exact ⟨hb,hP,hQ,hc,hr⟩
theorem compact_boundary_jet_crossings {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {J : X → BoundaryProfile} {v w : X → Base} {κ : X → ℝ}
    (hJ : Continuous J) (hv : Continuous v) (hw : Continuous w) (hκ : Continuous κ)
    (hold : ∀ x, (J x,v x,w x,κ x) ∈ boundaryJetCrossings) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ∀ H : BoundaryProfile,
      ‖H-J x‖ < δ → (H,v x,w x,κ x) ∈ boundaryJetCrossings := by
  let f := fun x => (J x,v x,w x,κ x)
  have hf : Continuous f := hJ.prodMk (hv.prodMk (hw.prodMk hκ))
  obtain ⟨δ,hδ,hsub⟩ := (isCompact_range hf).exists_cthickening_subset_open
    isOpen_boundaryJetCrossings (by rintro _ ⟨x,rfl⟩; exact hold x)
  refine ⟨δ,hδ,?_⟩
  intro x H hH
  apply hsub
  apply Metric.thickening_subset_cthickening
  apply Metric.mem_thickening_iff.mpr
  refine ⟨f x,mem_range_self x,?_⟩
  change dist (H,(v x,w x,κ x)) (J x,(v x,w x,κ x)) < δ
  rwa [dist_prod_same_right,dist_eq_norm]
theorem compact_actual_exterior_crossings {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {F : RField 4} (hF : ContDiff ℝ ∞ F) {p : X → Base} {v w : X → Base} {κ : X → ℝ}
    (hp : Continuous p) (hv : Continuous v) (hw : Continuous w) (hκ : Continuous κ)
    (hD : ∀ x, NormalFrame.gramDet (coordDeriv dx F (p x)) (coordDeriv dy F (p x)) ≠ 0)
    (hP : ∀ x, realSecondForm F (v x) (v x) (p x) ≠ 0)
    (hQ : ∀ x, realSecondForm F (w x) (w x) (p x) ≠ 0)
    (hcross : ∀ x, 0 < orderedCrossing F (v x) (w x) (p x) (κ x) ∧
      0 < orderedCrossing F (w x) (v x) (p x) (κ x)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ∀ G : RField 4, ContDiff ℝ ∞ G →
      ‖realBoundaryProfile G 1 (p x)-realBoundaryProfile F 1 (p x)‖ < δ →
      0 < orderedCrossing G (v x) (w x) (p x) (κ x) ∧
      0 < orderedCrossing G (w x) (v x) (p x) (κ x) := by
  have hJ : Continuous (fun x => realBoundaryProfile F 1 (p x)) :=
    (realBoundaryProfile_smooth hF 1).continuous.comp hp
  obtain ⟨δ,hδ,hclose⟩ := compact_boundary_jet_crossings hJ hv hw hκ (by
    intro x
    refine ⟨hD x,?_,?_,?_,?_⟩
    · rw [boundaryJetSecond_actual hF]; exact hP x
    · rw [boundaryJetSecond_actual hF]; exact hQ x
    · rw [boundaryJetCrossing_actual hF]; exact (hcross x).1
    · rw [boundaryJetCrossing_actual hF]; exact (hcross x).2)
  refine ⟨δ,hδ,?_⟩
  intro x G hG hnear
  have hh := (hclose x (realBoundaryProfile G 1 (p x)) hnear).2.2.2
  simpa only [boundaryJetCrossing_actual hG] using hh
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Matrix Topology
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes NormalFrame VelocityFrame
public def intrinsicBoundaryJetCrossings : Set (BoundaryProfile × (Base × Base)) :=
  {a | (a.1,a.2.1,a.2.2,boundaryJetCurvature a.1) ∈ boundaryJetCrossings}
lemma isOpen_intrinsicBoundaryJetCrossings : IsOpen intrinsicBoundaryJetCrossings := by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  have hc := (continuousAt_boundaryJetCurvature ha.1).comp
    (f := fun b : BoundaryProfile × (Base × Base) => b.1) (x := a)
    continuous_fst.continuousAt
  have hm : ContinuousAt (fun b : BoundaryProfile × (Base × Base) =>
      (b.1,b.2.1,b.2.2,boundaryJetCurvature b.1)) a :=
    continuous_fst.continuousAt.prodMk
      ((continuous_fst.comp continuous_snd).continuousAt.prodMk
        ((continuous_snd.comp continuous_snd).continuousAt.prodMk hc))
  exact hm.eventually (isOpen_boundaryJetCrossings.mem_nhds ha)
theorem compact_intrinsic_boundary_crossings {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {J : X → BoundaryProfile} {v w : X → Base}
    (hJ : Continuous J) (hv : Continuous v) (hw : Continuous w)
    (hold : ∀ x, (J x,v x,w x) ∈ intrinsicBoundaryJetCrossings) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ∀ H : BoundaryProfile,
      ‖H-J x‖ < δ → (H,v x,w x) ∈ intrinsicBoundaryJetCrossings := by
  let f := fun x => (J x,v x,w x)
  have hf : Continuous f := hJ.prodMk (hv.prodMk hw)
  obtain ⟨δ,hδ,hsub⟩ := (isCompact_range hf).exists_cthickening_subset_open
    isOpen_intrinsicBoundaryJetCrossings (by rintro _ ⟨x,rfl⟩; exact hold x)
  refine ⟨δ,hδ,?_⟩
  intro x H hH
  apply hsub
  apply Metric.thickening_subset_cthickening
  apply Metric.mem_thickening_iff.mpr
  refine ⟨f x,mem_range_self x,?_⟩
  change dist (H,(v x,w x)) (J x,(v x,w x)) < δ
  rwa [dist_prod_same_right,dist_eq_norm]
theorem compact_actual_intrinsic_crossings {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {F : RField 4} (hF : ContDiff ℝ ∞ F) {p : X → Base} {v w : X → Base}
    (hp : Continuous p) (hv : Continuous v) (hw : Continuous w)
    (hD : ∀ x, gramDet (coordDeriv dx F (p x)) (coordDeriv dy F (p x)) ≠ 0)
    (hP : ∀ x, realSecondForm F (v x) (v x) (p x) ≠ 0)
    (hQ : ∀ x, realSecondForm F (w x) (w x) (p x) ≠ 0)
    (hcross : ∀ x,
      let κ := coordinateGaussianCurvature (realMetric F dx dx) (realMetric F dx dy)
        (realMetric F dy dy) (p x)
      0 < orderedCrossing F (v x) (w x) (p x) κ ∧
        0 < orderedCrossing F (w x) (v x) (p x) κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ∀ G : RField 4, ContDiff ℝ ∞ G →
      ‖realBoundaryProfile G 1 (p x)-realBoundaryProfile F 1 (p x)‖ < δ →
      let κ := coordinateGaussianCurvature (realMetric G dx dx) (realMetric G dx dy)
        (realMetric G dy dy) (p x)
      0 < orderedCrossing G (v x) (w x) (p x) κ ∧
        0 < orderedCrossing G (w x) (v x) (p x) κ := by
  have hJ : Continuous (fun x => realBoundaryProfile F 1 (p x)) :=
    (realBoundaryProfile_smooth hF 1).continuous.comp hp
  obtain ⟨δ,hδ,hclose⟩ := compact_intrinsic_boundary_crossings hJ hv hw (by
    intro x
    change (realBoundaryProfile F 1 (p x),v x,w x,
      boundaryJetCurvature (realBoundaryProfile F 1 (p x))) ∈ boundaryJetCrossings
    rw [boundaryJetCurvature_actual hF _ (hD x)]
    refine ⟨hD x,?_,?_,?_,?_⟩
    · rw [boundaryJetSecond_actual hF]; exact hP x
    · rw [boundaryJetSecond_actual hF]; exact hQ x
    · rw [boundaryJetCrossing_actual hF]; exact (hcross x).1
    · rw [boundaryJetCrossing_actual hF]; exact (hcross x).2)
  refine ⟨δ,hδ,?_⟩
  intro x G hG hnear
  have hm := hclose x (realBoundaryProfile G 1 (p x)) hnear
  have hDG : gramDet (coordDeriv dx G (p x)) (coordDeriv dy G (p x)) ≠ 0 := hm.1
  have hh := hm.2.2.2
  rw [boundaryJetCurvature_actual hG _ hDG] at hh
  simpa only [boundaryJetCrossing_actual hG] using hh
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates RealModes SmallModes GeometryPreservation VelocityFrame
variable {M X : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [TopologicalSpace X] [CompactSpace X]
namespace SmoothingAtlas
variable (A B : SmoothingAtlas M)
theorem compact_phase_exterior_curve_preservation {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (hI : ∀ p, Function.Injective (surfaceDifferential F p)) (n : PreferredNormal F)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (i : B.centers) {T : JetPolynomial.Base → JetPolynomial.Base} (hT : ContDiff ℝ ∞ T)
    {S : Set JetPolynomial.Base} (hS : IsOpen S) (hSc : IsCompact (closure S))
    {p : X → M} {q : X → JetPolynomial.Base} (hp : Continuous p) (hq : Continuous q)
    {v : X → SmallModes.Base} (hv : Continuous v)
    (O : Set M) (P : Set JetPolynomial.Base)
    (hP : ∀ y ∈ P, T y ∈ (chart (i : M)).target)
    (hPO : ∀ y ∈ P, (chart (i : M)).symm (T y) ∈ O)
    (hpO : ∀ x, p x ∈ closure O) (hqP : ∀ x, q x ∈ closure P ∩ S)
    (hD : ∀ x, NormalFrame.gramDet
      (coordDeriv dx (B.phaseRealChartMap i T F) (baseEquiv (q x)))
      (coordDeriv dy (B.phaseRealChartMap i T F) (baseEquiv (q x))) ≠ 0)
    (hB : ∀ x, realSecondForm (B.phaseRealChartMap i T F) (v x) (v x) (baseEquiv (q x)) ≠ 0)
    (havoid : ∀ x, spaceCoordinates (n.vector (p x)) ≠
      -normalize (realSecondForm (B.phaseRealChartMap i T F) (v x) (v x) (baseEquiv (q x)))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ G V W : M → Space,
      ContMDiff planeModel spaceModel ∞ G → ContMDiff planeModel spaceModel ∞ V →
      ContMDiff planeModel spaceModel ∞ W → ∀ b c : ℝ, 0 ≤ b → 0 ≤ c → b+c < ρ →
      A.WeightedBound 1 2 b (G-F) → A.WeightedBound 1 2 c (W-V) →
      (∀ y ∈ O, V =ᶠ[𝓝 y] G) → ∀ x : X,
      A.projectedNormalField W n.vector (p x) ≠ 0 ∧
      realSecondForm (B.phaseRealChartMap i T W) (v x) (v x) (baseEquiv (q x)) ≠ 0 ∧
      spaceCoordinates (A.unitProjectedNormalField W n.vector (p x)) ≠
        -normalize (realSecondForm (B.phaseRealChartMap i T W) (v x) (v x) (baseEquiv (q x))) := by
  obtain ⟨δ,hδ,havoid'⟩ := compact_actual_exterior_avoidance (B.phaseRealChartMap_smooth i hT hF)
    (baseEquiv.continuous.comp hq) (spaceCoordinates.continuous.comp (n.smooth.continuous.comp hp))
    hv hD hB havoid
  obtain ⟨ρ,hρ,hcontrol⟩ := A.cross_phase_exterior_control B hF hI n houter i hT hS hSc hδ
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV hW b c hb hc hbc hGF hWV hext x
  obtain ⟨hne,hn,hj⟩ := hcontrol G V W hG hV hW b c hb hc hbc hGF hWV O P hP hPO hext
    (p x) (hpO x) (q x) (hqP x)
  exact ⟨hne,havoid' x _ (B.phaseRealChartMap_smooth i hT hW) _ hj hn⟩
theorem compact_phase_exterior_crossing_preservation {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (hI : ∀ p, Function.Injective (surfaceDifferential F p)) (n : PreferredNormal F)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (i : B.centers) {T : JetPolynomial.Base → JetPolynomial.Base} (hT : ContDiff ℝ ∞ T)
    {S : Set JetPolynomial.Base} (hS : IsOpen S) (hSc : IsCompact (closure S))
    {p : X → M} {q : X → JetPolynomial.Base} (hp : Continuous p) (hq : Continuous q)
    (O : Set M) (P : Set JetPolynomial.Base)
    (hP : ∀ y ∈ P, T y ∈ (chart (i : M)).target)
    (hPO : ∀ y ∈ P, (chart (i : M)).symm (T y) ∈ O)
    (hpO : ∀ x, p x ∈ closure O) (hqP : ∀ x, q x ∈ closure P ∩ S)
    (hD : ∀ x, NormalFrame.gramDet
      (coordDeriv dx (B.phaseRealChartMap i T F) (baseEquiv (q x)))
      (coordDeriv dy (B.phaseRealChartMap i T F) (baseEquiv (q x))) ≠ 0)
    {v w : X → SmallModes.Base} (hv : Continuous v) (hw : Continuous w)
    (hpositive : ∀ x,
      0 < realSecondForm (B.phaseRealChartMap i T F) (v x) (v x)
        (baseEquiv (q x)) ⬝ᵥ spaceCoordinates (n.vector (p x)) ∧
      0 < realSecondForm (B.phaseRealChartMap i T F) (w x) (w x)
        (baseEquiv (q x)) ⬝ᵥ spaceCoordinates (n.vector (p x)))
    (hcross : ∀ x,
      0 < orderedCrossing (B.phaseRealChartMap i T F) (v x) (w x)
        (baseEquiv (q x)) (coordinateGaussianCurvature (realMetric (B.phaseRealChartMap i T F) dx dx)
        (realMetric (B.phaseRealChartMap i T F) dx dy)
        (realMetric (B.phaseRealChartMap i T F) dy dy)
        (baseEquiv (q x))) ∧
      0 < orderedCrossing (B.phaseRealChartMap i T F) (w x) (v x)
        (baseEquiv (q x)) (coordinateGaussianCurvature (realMetric (B.phaseRealChartMap i T F) dx dx)
        (realMetric (B.phaseRealChartMap i T F) dx dy)
        (realMetric (B.phaseRealChartMap i T F) dy dy)
        (baseEquiv (q x)))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ G V W : M → Space,
      ContMDiff planeModel spaceModel ∞ G → ContMDiff planeModel spaceModel ∞ V →
      ContMDiff planeModel spaceModel ∞ W → ∀ b c : ℝ, 0 ≤ b → 0 ≤ c → b+c < ρ →
      A.WeightedBound 1 2 b (G-F) → A.WeightedBound 1 2 c (W-V) →
      (∀ y ∈ O, V =ᶠ[𝓝 y] G) →
      ∀ x : X,
      (0 < realSecondForm (B.phaseRealChartMap i T W) (v x) (v x)
        (baseEquiv (q x)) ⬝ᵥ
          spaceCoordinates (A.unitProjectedNormalField W n.vector (p x)) ∧
       0 < realSecondForm (B.phaseRealChartMap i T W) (w x) (w x)
        (baseEquiv (q x)) ⬝ᵥ
          spaceCoordinates (A.unitProjectedNormalField W n.vector (p x))) ∧
      (0 < orderedCrossing (B.phaseRealChartMap i T W) (v x) (w x)
        (baseEquiv (q x)) (coordinateGaussianCurvature (realMetric (B.phaseRealChartMap i T W) dx dx)
        (realMetric (B.phaseRealChartMap i T W) dx dy)
        (realMetric (B.phaseRealChartMap i T W) dy dy)
        (baseEquiv (q x))) ∧
       0 < orderedCrossing (B.phaseRealChartMap i T W) (w x) (v x)
        (baseEquiv (q x)) (coordinateGaussianCurvature (realMetric (B.phaseRealChartMap i T W) dx dx)
        (realMetric (B.phaseRealChartMap i T W) dx dy)
        (realMetric (B.phaseRealChartMap i T W) dy dy)
        (baseEquiv (q x)))) := by
  have hread := B.phaseRealChartMap_smooth i hT hF
  have hcoord := baseEquiv.continuous.comp hq
  have hn := spaceCoordinates.continuous.comp (n.smooth.continuous.comp hp)
  obtain ⟨δv,hδv,hvclose⟩ := compact_actual_exterior_pairing hread hcoord hn hv hD
    (fun x => (hpositive x).1)
  obtain ⟨δw,hδw,hwclose⟩ := compact_actual_exterior_pairing hread hcoord hn hw hD
    (fun x => (hpositive x).2)
  have hB (a : X → SmallModes.Base) (h : ∀ x, 0 < realSecondForm (B.phaseRealChartMap i T F)
      (a x) (a x) (baseEquiv (q x)) ⬝ᵥ spaceCoordinates (n.vector (p x))) :
      ∀ x, realSecondForm (B.phaseRealChartMap i T F) (a x) (a x)
        (baseEquiv (q x)) ≠ 0 := by
    intro x he
    have hx := h x
    rw [he,zero_dotProduct] at hx
    exact lt_irrefl 0 hx
  obtain ⟨δc,hδc,hcclose⟩ := compact_actual_intrinsic_crossings hread hcoord hv hw hD
    (hB v (fun x => (hpositive x).1)) (hB w (fun x => (hpositive x).2)) hcross
  let δ := min δv (min δw δc)
  have hδ : 0 < δ := lt_min hδv (lt_min hδw hδc)
  have hδv' : δ ≤ δv := min_le_left _ _
  have hδw' : δ ≤ δw := (min_le_right _ _).trans (min_le_left _ _)
  have hδc' : δ ≤ δc := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ρ,hρ,hcontrol⟩ := A.cross_phase_exterior_control B hF hI n houter i hT hS hSc hδ
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV hW b c hb hc hbc hGF hWV hext x
  obtain ⟨_,hnorm,hjet⟩ := hcontrol G V W hG hV hW b c hb hc hbc hGF hWV O P hP hPO hext
    (p x) (hpO x) (q x) (hqP x)
  have hW' := B.phaseRealChartMap_smooth i hT hW
  exact ⟨⟨hvclose x _ hW' _ (hjet.trans_le hδv') (hnorm.trans_le hδv'),
    hwclose x _ hW' _ (hjet.trans_le hδw') (hnorm.trans_le hδw')⟩,
    hcclose x _ hW' (hjet.trans_le hδc')⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates RealModes SmallModes GeometryPreservation VelocityFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A B : SmoothingAtlas M)
theorem compact_surface_phase_exterior_preservation
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    (n : PreferredNormal F)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (i : B.centers) (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {C : Set M} (hC : IsCompact C)
    (hCs : C ⊆ ((chart (i : M)).trans e).source)
    (hw : ∀ p ∈ C, B.weight i p ≠ 0)
    (hB : ∀ p ∈ C, realSecondForm (B.phaseRealChartMap i e.symm F) dy dy
      (baseEquiv (e (chart (i : M) p))) ≠ 0)
    (havoid : ∀ p ∈ C, spaceCoordinates (n.vector p) ≠
      -normalize (realSecondForm (B.phaseRealChartMap i e.symm F) dy dy
        (baseEquiv (e (chart (i : M) p))))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ G V W : M → Space,
      ContMDiff planeModel spaceModel ∞ G → ContMDiff planeModel spaceModel ∞ V →
      ContMDiff planeModel spaceModel ∞ W → ∀ b c : ℝ, 0 ≤ b → 0 ≤ c → b+c < ρ →
      A.WeightedBound 1 2 b (G-F) → A.WeightedBound 1 2 c (W-V) →
      ∀ O : Set M, (∀ y ∈ O, V =ᶠ[𝓝 y] G) → ∀ p ∈ C ∩ closure O,
      A.projectedNormalField W n.vector p ≠ 0 ∧
      realSecondForm (B.phaseRealChartMap i e.symm W) dy dy
        (baseEquiv (e (chart (i : M) p))) ≠ 0 ∧
      spaceCoordinates (A.unitProjectedNormalField W n.vector p) ≠
        -normalize (realSecondForm (B.phaseRealChartMap i e.symm W) dy dy
          (baseEquiv (e (chart (i : M) p)))) := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let Q : C → JetPolynomial.Base := fun p => e (chart (i : M) p)
  have hQ : Continuous Q := ((chart (i : M)).trans e).continuousOn.comp_continuous
    continuous_subtype_val (fun p => hCs p.property)
  have hK : IsCompact (Set.range Q) := isCompact_range hQ
  obtain ⟨S,hS,hKS,hSc,_⟩ := CollarVelocity.compact_open_thickening hK isOpen_univ (subset_univ _)
  obtain ⟨δ,hδ,hstab⟩ := compact_actual_exterior_avoidance (B.phaseRealChartMap_smooth i hi hF.1)
    (baseEquiv.continuous.comp hQ) (spaceCoordinates.continuous.comp
      (n.smooth.continuous.comp continuous_subtype_val)) continuous_const
    (fun p : C => B.phase_gram_at_source i e he hi hF (hCs p.property) (hw p p.property))
    (fun p : C => hB p p.property) (fun p : C => havoid p p.property)
  obtain ⟨ρ,hρ,hcontrol⟩ := A.cross_phase_exterior_control B hF.1 (IsSmoothIsometricImmersion.mfderiv_injective hF)
    n houter i hi hS hSc hδ
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV hW b c hb hc hbc hGF hWV O hext p hp
  let P := phaseExteriorDomain (i : M) e O
  have hP := phaseExteriorDomain_properties (i : M) e O
  obtain ⟨hne,hn,hj⟩ := hcontrol G V W hG hV hW b c hb hc hbc hGF hWV O P
    (fun y hy => (hP y hy).1) (fun y hy => (hP y hy).2) hext p hp.2
    (Q ⟨p,hp.1⟩) ⟨phaseExteriorDomain_closure (i : M) e O (hCs hp.1) hp.2,
      hKS (mem_range_self (⟨p,hp.1⟩ : C))⟩
  exact ⟨hne,hstab ⟨p,hp.1⟩ _ (B.phaseRealChartMap_smooth i hi hW) _ hj hn⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates RealModes SmallModes VelocityFrame NormalFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
public structure PhaseBoundaryCurve (B : SmoothingAtlas M) where
  index : B.centers
  phase : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base
  smooth : ContDiff ℝ ∞ phase
  inverse_smooth : ContDiff ℝ ∞ phase.symm
  carrier : Set M
  compact : IsCompact carrier
  source : carrier ⊆ ((chart (index : M)).trans phase).source
  active : ∀ p ∈ carrier, B.weight index p ≠ 0
namespace PhaseBoundaryCurve
variable {B : SmoothingAtlas M} (c : PhaseBoundaryCurve B)
public def coordinate (p : M) : SmallModes.Base := baseEquiv (c.phase (chart (c.index : M) p))
omit [CompactSpace M] in
lemma coordinate_continuous : ContinuousOn c.coordinate c.carrier :=
  baseEquiv.continuous.comp_continuousOn
    (((chart (c.index : M)).trans c.phase).continuousOn.mono c.source)
omit [CompactSpace M] in
lemma coordinate_compact : IsCompact (c.coordinate '' c.carrier) :=
  c.compact.image_of_continuousOn c.coordinate_continuous
lemma cutoff_exists : ∃ β : SmallModes.Base → ℝ, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧
    (∀ x ∈ c.coordinate '' c.carrier, β x = 1) ∧
    ∀ x ∈ tsupport β, baseEquiv.symm x ∈ c.phase.target ∧
      B.chartWeight c.index (c.phase.symm (baseEquiv.symm x)) ≠ 0 := by
  apply B.phase_curve_cutoff c.index c.phase c.inverse_smooth c.coordinate_compact
  · rintro x ⟨p,hp,rfl⟩
    have hs : chart (c.index : M) p ∈ c.phase.source := (c.source hp).2
    simpa only [coordinate,baseEquiv.symm_apply_apply] using c.phase.map_source hs
  · rintro x ⟨p,hp,rfl⟩
    have hs : chart (c.index : M) p ∈ c.phase.source := (c.source hp).2
    change B.chartWeight c.index (c.phase.symm (baseEquiv.symm (baseEquiv (c.phase (chart (c.index : M) p))))) ≠ 0
    rw [baseEquiv.symm_apply_apply,c.phase.left_inv hs,SmoothingAtlas.chartWeight,
      indicator_of_mem ((chart (c.index : M)).map_source (c.source hp).1),
      (chart (c.index : M)).left_inv (c.source hp).1]
    exact c.active p hp
public def cutoff : SmallModes.Base → ℝ := Classical.choose c.cutoff_exists
lemma cutoff_properties : ContDiff ℝ ∞ c.cutoff ∧ HasCompactSupport c.cutoff ∧
    (∀ x ∈ c.coordinate '' c.carrier, c.cutoff x = 1) ∧
    ∀ x ∈ tsupport c.cutoff, baseEquiv.symm x ∈ c.phase.target ∧
      B.chartWeight c.index (c.phase.symm (baseEquiv.symm x)) ≠ 0 :=
  Classical.choose_spec c.cutoff_exists
public def second (F : M → Space) (p : M) : Vec :=
  spaceCoordinates (B.phaseCurveSecondField c.index c.phase c.cutoff F
    (fun _ => dy) (fun _ => dy) p)
lemma second_smooth {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F) :
    ContMDiff planeModel 𝓘(ℝ,Vec) ∞ (c.second F) := by
  exact spaceCoordinates.contDiff.contMDiff.comp
    (B.phaseCurveSecondField_smooth c.index c.phase c.smooth c.inverse_smooth hF
      c.cutoff_properties.1 c.cutoff_properties.2.2.2 contDiff_const contDiff_const)
lemma second_eq (F : M → Space) {p : M} (hp : p ∈ c.carrier) :
    c.second F p = realSecondForm (B.phaseRealChartMap c.index c.phase.symm F)
      dy dy (c.coordinate p) := by
  apply B.phaseCurveSecondField_eq c.index c.phase c.cutoff F (fun _ => dy) (fun _ => dy)
    (c.source hp).1
  · exact B.outer_one c.index p (subset_tsupport _ (c.active p hp))
  · exact c.cutoff_properties.2.2.1 _ ⟨p,hp,rfl⟩
lemma second_transition (A : SmoothingAtlas M) (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    {p : M} (hp : p ∈ c.carrier)
    (hps : p ∈ (surfacePhaseChart (i : M) e).source) (hw : A.weight i p ≠ 0) :
    let T := surfacePhaseTransition (c.index : M) c.phase (i : M) e
    c.second F p = realSecondForm (A.phaseRealChartMap i e.symm F)
      (fderiv ℝ T (c.coordinate p) dy) (fderiv ℝ T (c.coordinate p) dy)
      (baseEquiv (e (chart (i : M) p))) := by
  have hpc : p ∈ (surfacePhaseChart (c.index : M) c.phase).source := c.source hp
  have hback : (surfacePhaseChart (c.index : M) c.phase).symm (c.coordinate p) = p :=
    (surfacePhaseChart (c.index : M) c.phase).left_inv hpc
  have hx : c.coordinate p ∈ (surfacePhaseTransition (c.index : M) c.phase (i : M) e).source := by
    refine ⟨(surfacePhaseChart (c.index : M) c.phase).map_source hpc,?_⟩
    change (surfacePhaseChart (c.index : M) c.phase).symm (c.coordinate p) ∈
      (surfacePhaseChart (i : M) e).source
    rwa [hback]
  have h := A.curveSecondField_transition B i c.index e c.phase he hi c.smooth c.inverse_smooth
    hF c.cutoff hx (by rw [hback]; exact c.active p hp) (by rwa [hback])
    (c.cutoff_properties.2.2.1 _ ⟨p,hp,rfl⟩)
  have ht : surfacePhaseTransition (c.index : M) c.phase (i : M) e (c.coordinate p) =
      baseEquiv (e (chart (i : M) p)) := by
    change (surfacePhaseChart (i : M) e)
      ((surfacePhaseChart (c.index : M) c.phase).symm (c.coordinate p)) = _
    rw [hback]
    rfl
  change spaceCoordinates (B.phaseCurveSecondField c.index c.phase c.cutoff F
    (fun _ => dy) (fun _ => dy)
    ((surfacePhaseChart (c.index : M) c.phase).symm (c.coordinate p))) =
    realSecondForm (A.phaseRealChartMap i e.symm F)
      (fderiv ℝ (surfacePhaseTransition (c.index : M) c.phase (i : M) e) (c.coordinate p) dy)
      (fderiv ℝ (surfacePhaseTransition (c.index : M) c.phase (i : M) e) (c.coordinate p) dy)
      (surfacePhaseTransition (c.index : M) c.phase (i : M) e (c.coordinate p)) at h
  rw [hback,ht] at h
  exact h
theorem exterior_preservation (A : SmoothingAtlas M)
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    (n : PreferredNormal F)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (hB : ∀ p ∈ c.carrier, c.second F p ≠ 0)
    (havoid : ∀ p ∈ c.carrier, spaceCoordinates (n.vector p) ≠ -normalize (c.second F p)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ G V W : M → Space,
      ContMDiff planeModel spaceModel ∞ G → ContMDiff planeModel spaceModel ∞ V →
      ContMDiff planeModel spaceModel ∞ W → ∀ b d : ℝ, 0 ≤ b → 0 ≤ d → b+d < ρ →
      A.WeightedBound 1 2 b (G-F) → A.WeightedBound 1 2 d (W-V) →
      ∀ O : Set M, (∀ y ∈ O, V =ᶠ[𝓝 y] G) → ∀ p ∈ c.carrier ∩ closure O,
      A.projectedNormalField W n.vector p ≠ 0 ∧ c.second W p ≠ 0 ∧
      spaceCoordinates (A.unitProjectedNormalField W n.vector p) ≠ -normalize (c.second W p) := by
  obtain ⟨ρ,hρ,hpres⟩ := A.compact_surface_phase_exterior_preservation B hF n houter
    c.index c.phase c.smooth c.inverse_smooth c.compact c.source c.active
    (fun p hp => by simpa only [c.second_eq F hp,coordinate] using hB p hp)
    (fun p hp => by simpa only [c.second_eq F hp,coordinate] using havoid p hp)
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV hW b d hb hd hbd hGF hWV O hext p hp
  simpa only [c.second_eq W hp.1,coordinate] using hpres G V W hG hV hW b d hb hd hbd hGF hWV O hext p hp
end PhaseBoundaryCurve
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4
open SurfaceJetCoordinates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
omit [IsManifold planeModel ∞ M] in
lemma surfacePhaseTransition_apply (q r : M)
    (e f : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base) {p : M}
    (hp : p ∈ (surfacePhaseChart q e).source) :
    surfacePhaseTransition q e r f (surfacePhaseChart q e p) = surfacePhaseChart r f p := by
  change (surfacePhaseChart r f) ((surfacePhaseChart q e).symm (surfacePhaseChart q e p)) = _
  rw [(surfacePhaseChart q e).left_inv hp]
omit [IsManifold planeModel ∞ M] in
lemma surfacePhaseTransition_source (q r : M)
    (e f : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base) {p : M}
    (hp : p ∈ (surfacePhaseChart q e).source) (hr : p ∈ (surfacePhaseChart r f).source) :
    surfacePhaseChart q e p ∈ (surfacePhaseTransition q e r f).source := by
  refine ⟨(surfacePhaseChart q e).map_source hp,?_⟩
  change (surfacePhaseChart q e).symm (surfacePhaseChart q e p) ∈ (surfacePhaseChart r f).source
  rwa [(surfacePhaseChart q e).left_inv hp]
omit [IsManifold planeModel ∞ M] in
lemma surfacePhaseTransition_cocycle_germ (q₁ q₂ q₃ : M)
    (e₁ e₂ e₃ : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    {p : M} (h₁ : p ∈ (surfacePhaseChart q₁ e₁).source)
    (h₂ : p ∈ (surfacePhaseChart q₂ e₂).source)
    (h₃ : p ∈ (surfacePhaseChart q₃ e₃).source) :
    surfacePhaseTransition q₂ e₂ q₃ e₃ ∘ surfacePhaseTransition q₁ e₁ q₂ e₂ =ᶠ[𝓝 (surfacePhaseChart q₁ e₁ p)] surfacePhaseTransition q₁ e₁ q₃ e₃ := by
  have h₁₂ := surfacePhaseTransition_source q₁ q₂ e₁ e₂ h₁ h₂
  have h₁₃ := surfacePhaseTransition_source q₁ q₃ e₁ e₃ h₁ h₃
  filter_upwards [(surfacePhaseTransition q₁ e₁ q₂ e₂).open_source.mem_nhds h₁₂,
    (surfacePhaseTransition q₁ e₁ q₃ e₃).open_source.mem_nhds h₁₃] with x hx _
  have hxs : (surfacePhaseChart q₁ e₁).symm x ∈ (surfacePhaseChart q₂ e₂).source := hx.2
  change (surfacePhaseChart q₃ e₃) ((surfacePhaseChart q₂ e₂).symm
    ((surfacePhaseChart q₂ e₂) ((surfacePhaseChart q₁ e₁).symm x))) = _
  rw [(surfacePhaseChart q₂ e₂).left_inv hxs]
  rfl
omit [IsManifold planeModel ∞ M] in
lemma surfacePhaseTransition_self_germ (q : M)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    {x : SmallModes.Base} (hx : x ∈ (surfacePhaseChart q e).target) :
    surfacePhaseTransition q e q e =ᶠ[𝓝 x] id := by
  filter_upwards [(surfacePhaseChart q e).open_target.mem_nhds hx] with y hy
  exact (surfacePhaseChart q e).right_inv hy
omit [IsManifold planeModel ∞ M] in
lemma surfacePhaseTransition_self_fderiv (q : M)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    {x : SmallModes.Base} (hx : x ∈ (surfacePhaseChart q e).target) :
    fderiv ℝ (surfacePhaseTransition q e q e) x = ContinuousLinearMap.id ℝ SmallModes.Base := by
  rw [(surfacePhaseTransition_self_germ q e hx).fderiv_eq,fderiv_id]
lemma surfacePhaseTransition_fderiv_cocycle (q₁ q₂ q₃ : M)
    (e₁ e₂ e₃ : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (hi₁ : ContDiff ℝ ∞ e₁.symm) (he₂ : ContDiff ℝ ∞ e₂)
    (hi₂ : ContDiff ℝ ∞ e₂.symm) (he₃ : ContDiff ℝ ∞ e₃)
    {p : M} (h₁ : p ∈ (surfacePhaseChart q₁ e₁).source)
    (h₂ : p ∈ (surfacePhaseChart q₂ e₂).source)
    (h₃ : p ∈ (surfacePhaseChart q₃ e₃).source) :
    fderiv ℝ (surfacePhaseTransition q₁ e₁ q₃ e₃) (surfacePhaseChart q₁ e₁ p) =
      (fderiv ℝ (surfacePhaseTransition q₂ e₂ q₃ e₃) (surfacePhaseChart q₂ e₂ p)).comp
        (fderiv ℝ (surfacePhaseTransition q₁ e₁ q₂ e₂) (surfacePhaseChart q₁ e₁ p)) := by
  have h₁₂ := surfacePhaseTransition_source q₁ q₂ e₁ e₂ h₁ h₂
  have h₂₃ := surfacePhaseTransition_source q₂ q₃ e₂ e₃ h₂ h₃
  have hd₁₂ := (((surfacePhaseTransition_smooth q₁ e₁ hi₁ q₂ e₂ he₂)
    (surfacePhaseChart q₁ e₁ p) h₁₂).contDiffAt
      ((surfacePhaseTransition q₁ e₁ q₂ e₂).open_source.mem_nhds h₁₂)).differentiableAt (by simp)
  have hd₂₃ := (((surfacePhaseTransition_smooth q₂ e₂ hi₂ q₃ e₃ he₃)
    (surfacePhaseChart q₂ e₂ p) h₂₃).contDiffAt
      ((surfacePhaseTransition q₂ e₂ q₃ e₃).open_source.mem_nhds h₂₃)).differentiableAt (by simp)
  have hg := surfacePhaseTransition_cocycle_germ q₁ q₂ q₃ e₁ e₂ e₃ h₁ h₂ h₃
  rw [← hg.fderiv_eq]
  have ht := surfacePhaseTransition_apply q₁ q₂ e₁ e₂ h₁
  rw [fderiv_comp _ (by rwa [ht]) hd₁₂,ht]
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates RealModes SmallModes VelocityFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace PhaseBoundaryCurve
variable {B : SmoothingAtlas M} (c d : PhaseBoundaryCurve B)
public def crossing (F : M → Space) (p : M) : ℝ :=
  let H := B.phaseRealChartMap c.index c.phase.symm F
  let T := surfacePhaseTransition (d.index : M) d.phase (c.index : M) c.phase
  let v := fderiv ℝ T (d.coordinate p) dy
  orderedCrossing H dy v (c.coordinate p)
    (coordinateGaussianCurvature (realMetric H dx dx) (realMetric H dx dy) (realMetric H dy dy)
      (c.coordinate p))
lemma crossing_transition (A : SmoothingAtlas M) (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    {p : M} (hc : p ∈ c.carrier) (hd : p ∈ d.carrier)
    (hp : p ∈ (surfacePhaseChart (i : M) e).source) (hw : A.weight i p ≠ 0) :
    let H := A.phaseRealChartMap i e.symm F
    let vc := fderiv ℝ (surfacePhaseTransition (c.index : M) c.phase (i : M) e) (c.coordinate p) dy
    let vd := fderiv ℝ (surfacePhaseTransition (d.index : M) d.phase (i : M) e) (d.coordinate p) dy
    let q := baseEquiv (e (chart (i : M) p))
    c.crossing d F p = orderedCrossing H vc vd q
      (coordinateGaussianCurvature (realMetric H dx dx) (realMetric H dx dy) (realMetric H dy dy) q) := by
  have hpc : p ∈ (surfacePhaseChart (c.index : M) c.phase).source := c.source hc
  have hpd : p ∈ (surfacePhaseChart (d.index : M) d.phase).source := d.source hd
  have hback : (surfacePhaseChart (c.index : M) c.phase).symm (c.coordinate p) = p :=
    (surfacePhaseChart (c.index : M) c.phase).left_inv hpc
  have hx : c.coordinate p ∈ (surfacePhaseTransition (c.index : M) c.phase (i : M) e).source :=
    surfacePhaseTransition_source _ _ _ _ hpc hp
  let u := fderiv ℝ (surfacePhaseTransition (d.index : M) d.phase (c.index : M) c.phase)
    (d.coordinate p) dy
  have ht := B.phase_intrinsic_crossing_transition A c.index i c.phase e c.smooth c.inverse_smooth
    he hi hF hx (by rw [hback]; exact c.active p hc) (by rwa [hback]) dy u
  have hq : surfacePhaseTransition (c.index : M) c.phase (i : M) e (c.coordinate p) =
      baseEquiv (e (chart (i : M) p)) := surfacePhaseTransition_apply _ _ _ _ hpc
  have hcoc := surfacePhaseTransition_fderiv_cocycle (d.index : M) (c.index : M) (i : M)
    d.phase c.phase e d.inverse_smooth c.smooth c.inverse_smooth he hpd hpc hp
  have hvec : fderiv ℝ (surfacePhaseTransition (c.index : M) c.phase (i : M) e) (c.coordinate p) u =
      fderiv ℝ (surfacePhaseTransition (d.index : M) d.phase (i : M) e) (d.coordinate p) dy := by
    exact (congrArg (fun L : SmallModes.Base →L[ℝ] SmallModes.Base => L dy) hcoc).symm
  dsimp only at ht ⊢
  change c.crossing d F p = _ at ht
  rw [hq,hvec] at ht
  exact ht
end PhaseBoundaryCurve
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates RealModes SmallModes VelocityFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace PhaseBoundaryCurve
variable {B : SmoothingAtlas M} (c d : PhaseBoundaryCurve B)
public def directionIn (p : M) : SmallModes.Base :=
  fderiv ℝ (surfacePhaseTransition (c.index : M) c.phase (d.index : M) d.phase) (c.coordinate p) dy
lemma second_in_chart {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    {p : M} (hc : p ∈ c.carrier) (hd : p ∈ d.carrier) :
    c.second F p = realSecondForm (B.phaseRealChartMap d.index d.phase.symm F)
      (c.directionIn d p) (c.directionIn d p) (d.coordinate p) :=
  c.second_transition B d.index d.phase d.smooth d.inverse_smooth hF hc (d.source hd) (d.active p hd)
lemma reverse_crossing_in_chart {g : SmoothMetric M} {F : M → Space}
    (hF : IsSmoothIsometricImmersion M g F) {p : M} (hc : p ∈ c.carrier) (hd : p ∈ d.carrier) :
    let H := B.phaseRealChartMap d.index d.phase.symm F
    c.crossing d F p = orderedCrossing H (c.directionIn d p) dy (d.coordinate p)
      (coordinateGaussianCurvature (realMetric H dx dx) (realMetric H dx dy) (realMetric H dy dy)
        (d.coordinate p)) := by
  have hh := c.crossing_transition d B d.index d.phase d.smooth d.inverse_smooth hF hc hd
    (d.source hd) (d.active p hd)
  have hx : d.coordinate p ∈ (surfacePhaseChart (d.index : M) d.phase).target :=
    (surfacePhaseChart (d.index : M) d.phase).map_source (d.source hd)
  dsimp only at hh ⊢
  change c.crossing d F p = orderedCrossing _ (c.directionIn d p)
    (fderiv ℝ (surfacePhaseTransition (d.index : M) d.phase (d.index : M) d.phase) (d.coordinate p) dy)
    (d.coordinate p) _ at hh
  rw [surfacePhaseTransition_self_fderiv _ _ hx,ContinuousLinearMap.id_apply] at hh
  exact hh
omit [CompactSpace M] in
lemma directionIn_continuousOn : ContinuousOn (c.directionIn d) (c.carrier ∩ d.carrier) := by
  let T := surfacePhaseTransition (c.index : M) c.phase (d.index : M) d.phase
  have ht : ContDiffOn ℝ ∞ (fun x => fderiv ℝ T x dy) T.source :=
    ((surfacePhaseTransition_smooth (c.index : M) c.phase c.inverse_smooth
      (d.index : M) d.phase d.smooth).fderiv_of_isOpen T.open_source (by simp)).clm_apply contDiffOn_const
  apply ht.continuousOn.comp (c.coordinate_continuous.mono inter_subset_left)
  intro p hp
  exact surfacePhaseTransition_source _ _ _ _ (c.source hp.1) (d.source hp.2)
end PhaseBoundaryCurve
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open RealModes SmallModes VelocityFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
variable {B : SmoothingAtlas M} {ι : Type*}
public structure FiniteBoundaryGeometry (curves : ι → PhaseBoundaryCurve B) (E : Set M)
    (F : M → Space) (n : PreferredNormal F) : Prop where
  nonzero : ∀ j p, p ∈ (curves j).carrier → (curves j).second F p ≠ 0
  avoids : ∀ j p, p ∈ (curves j).carrier →
    spaceCoordinates (n.vector p) ≠ -normalize ((curves j).second F p)
  positive : ∀ j k, j ≠ k → ∀ p ∈ E, p ∈ (curves j).carrier → p ∈ (curves k).carrier →
    0 < (curves j).second F p ⬝ᵥ spaceCoordinates (n.vector p)
  crossing : ∀ j k, j ≠ k → ∀ p ∈ E, p ∈ (curves j).carrier → p ∈ (curves k).carrier →
    0 < (curves j).crossing (curves k) F p
namespace FiniteBoundaryGeometry
lemma restrict {curves : ι → PhaseBoundaryCurve B} {E : Set M}
    {F : M → Space} {n : PreferredNormal F} (h : FiniteBoundaryGeometry curves E F n)
    {κ : Type*} (f : κ → ι) (hf : Function.Injective f) {E' : Set M} (hE : E' ⊆ E) :
    FiniteBoundaryGeometry (curves ∘ f) E' F n where
  nonzero j p hp := h.nonzero (f j) p hp
  avoids j p hp := h.avoids (f j) p hp
  positive j k hjk p hp hj hk := h.positive (f j) (f k) (fun he => hjk (hf he)) p (hE hp) hj hk
  crossing j k hjk p hp hj hk := h.crossing (f j) (f k) (fun he => hjk (hf he)) p (hE hp) hj hk
lemma pair_conditions {curves : ι → PhaseBoundaryCurve B} {E : Set M}
    {F : M → Space} {n : PreferredNormal F} (h : FiniteBoundaryGeometry curves E F n)
    {j k : ι} (hjk : j ≠ k) {p : M} (hp : p ∈ E)
    (hj : p ∈ (curves j).carrier) (hk : p ∈ (curves k).carrier) :
    0 < (curves j).second F p ⬝ᵥ spaceCoordinates (n.vector p) ∧
    0 < (curves k).second F p ⬝ᵥ spaceCoordinates (n.vector p) ∧
    0 < (curves j).crossing (curves k) F p ∧
    0 < (curves k).crossing (curves j) F p :=
  ⟨h.positive j k hjk p hp hj hk,h.positive k j hjk.symm p hp hk hj,
    h.crossing j k hjk p hp hj hk,h.crossing k j hjk.symm p hp hk hj⟩
end FiniteBoundaryGeometry
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
variable {B : SmoothingAtlas M} {ι : Type*} [Fintype ι]
public noncomputable def boundaryCrossingSet (curves : ι → PhaseBoundaryCurve B) (s : Set ι) : Set M :=
  {p | ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ p ∈ (curves i).carrier ∧ p ∈ (curves j).carrier}
omit [CompactSpace M] in
lemma boundaryCrossingSet_finite (curves : ι → PhaseBoundaryCurve B) (s : Set ι)
    (hpair : ∀ i j, i ≠ j → ((curves i).carrier ∩ (curves j).carrier).Finite) :
    (boundaryCrossingSet curves s).Finite := by
  classical
  have hU : (⋃ a : {a : ι × ι // a.1 ≠ a.2},
      (curves a.1.1).carrier ∩ (curves a.1.2).carrier).Finite :=
    Set.finite_iUnion (fun a => hpair a.1.1 a.1.2 a.2)
  apply hU.subset
  rintro p ⟨i,_,j,_,hij,hi,hj⟩
  exact mem_iUnion.mpr ⟨⟨(i,j),hij⟩,hi,hj⟩
omit [CompactSpace M] [Fintype ι] in
lemma boundaryCrossingSet_mono (curves : ι → PhaseBoundaryCurve B)
    {s t : Set ι} (hst : s ⊆ t) : boundaryCrossingSet curves s ⊆ boundaryCrossingSet curves t := by
  rintro p ⟨i,hi,j,hj,hij,hpi,hpj⟩
  exact ⟨i,hst hi,j,hst hj,hij,hpi,hpj⟩
omit [CompactSpace M] [Fintype ι] in
lemma boundaryCrossingSet_pair (curves : ι → PhaseBoundaryCurve B) {s : Set ι}
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) {p : M}
    (hpi : p ∈ (curves i).carrier) (hpj : p ∈ (curves j).carrier) :
    p ∈ boundaryCrossingSet curves s := ⟨i,hi,j,hj,hij,hpi,hpj⟩
omit [CompactSpace M] [Fintype ι] in
lemma boundaryCrossingSet_disjoint_next (curves : ι → PhaseBoundaryCurve B)
    {s : Set ι} {a : ι} (ha : a ∉ s)
    (htriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (curves i).carrier ∩ (curves j).carrier ∩ (curves k).carrier = ∅) :
    Disjoint (boundaryCrossingSet curves s) (curves a).carrier := by
  apply Set.disjoint_left.mpr
  rintro p ⟨i,hi,j,hj,hij,hpi,hpj⟩ hpa
  have hia : i ≠ a := fun he => ha (he ▸ hi)
  have hja : j ≠ a := fun he => ha (he ▸ hj)
  have hx : p ∈ (curves i).carrier ∩ (curves j).carrier ∩ (curves a).carrier := ⟨⟨hpi,hpj⟩,hpa⟩
  rw [htriple i j a hij hia hja] at hx
  exact hx
omit [Fintype ι] in
lemma finiteBoundaryGeometry_restrict_remaining {curves : ι → PhaseBoundaryCurve B}
    {t : Set ι} {F : M → Space} {n : PreferredNormal F}
    (h : FiniteBoundaryGeometry curves (boundaryCrossingSet curves t) F n)
    {s : Set ι} (hst : s ⊆ t) :
    FiniteBoundaryGeometry (fun i : s => curves i)
      (boundaryCrossingSet curves s) F n := by
  exact h.restrict Subtype.val Subtype.val_injective (boundaryCrossingSet_mono curves hst)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes RealModes VelocityFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
variable {B : SmoothingAtlas M} {ι : Type*} [Fintype ι]
lemma finite_boundary_step_geometry (curves : ι → PhaseBoundaryCurve B)
    {s : Set ι} {a : ι} (ha : a ∉ s)
    (hpair : ∀ i j, i ≠ j → ((curves i).carrier ∩ (curves j).carrier).Finite)
    (htriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (curves i).carrier ∩ (curves j).carrier ∩ (curves k).carrier = ∅)
    {F : M → Space} {n : PreferredNormal F}
    (h : FiniteBoundaryGeometry curves (boundaryCrossingSet curves (insert a s)) F n) :
    (boundaryCrossingSet curves s).Finite ∧
    Disjoint (boundaryCrossingSet curves s) (curves a).carrier ∧
    (∀ p ∈ (curves a).carrier,
      realSecondForm (B.phaseRealChartMap (curves a).index (curves a).phase.symm F)
        dy dy ((curves a).coordinate p) ≠ 0 ∧
      spaceCoordinates (n.vector p) ≠ -normalize
        (realSecondForm (B.phaseRealChartMap (curves a).index (curves a).phase.symm F)
          dy dy ((curves a).coordinate p))) ∧
    ∀ j ∈ s, ∀ p ∈ (curves j).carrier ∩ (curves a).carrier,
      0 < (curves j).second F p ⬝ᵥ spaceCoordinates (n.vector p) ∧
      0 < (curves a).crossing (curves j) F p ∧ 0 < (curves j).crossing (curves a) F p := by
  refine ⟨boundaryCrossingSet_finite curves s hpair,
    boundaryCrossingSet_disjoint_next curves ha htriple,?_,?_⟩
  · intro p hp
    rw [← (curves a).second_eq F hp]
    exact ⟨h.nonzero a p hp,h.avoids a p hp⟩
  · intro j hj p hp
    have hja : j ≠ a := fun he => ha (he ▸ hj)
    have hE : p ∈ boundaryCrossingSet curves (insert a s) :=
      boundaryCrossingSet_pair curves (mem_insert_of_mem _ hj) (mem_insert _ _) hja hp.1 hp.2
    exact ⟨h.positive j a hja p hE hp.1 hp.2,
      h.crossing a j hja.symm p hE hp.2 hp.1,h.crossing j a hja p hE hp.1 hp.2⟩
omit [CompactSpace M] [Fintype ι] in
lemma boundaryCrossingSet_select (curves : ι → PhaseBoundaryCurve B) (s : Set ι)
    (htriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (curves i).carrier ∩ (curves j).carrier ∩ (curves k).carrier = ∅) :
    ∃ left right : boundaryCrossingSet curves s → ι,
      (∀ p, left p ∈ s ∧ right p ∈ s ∧ left p ≠ right p ∧
        (p : M) ∈ (curves (left p)).carrier ∧ (p : M) ∈ (curves (right p)).carrier) ∧
      ∀ (p : boundaryCrossingSet curves s) j, (p : M) ∈ (curves j).carrier → j = left p ∨ j = right p := by
  classical
  have hex (p : boundaryCrossingSet curves s) :
      ∃ i j, i ∈ s ∧ j ∈ s ∧ i ≠ j ∧
        (p : M) ∈ (curves i).carrier ∧ (p : M) ∈ (curves j).carrier := by
    obtain ⟨i,hi,j,hj,hij,hpi,hpj⟩ := p.2
    exact ⟨i,j,hi,hj,hij,hpi,hpj⟩
  choose left right hchoice using hex
  refine ⟨left,right,hchoice,?_⟩
  intro p j hpj
  by_cases hl : j = left p
  · exact Or.inl hl
  by_cases hr : j = right p
  · exact Or.inr hr
  have hh := hchoice p
  have hx : (p : M) ∈ (curves (left p)).carrier ∩ (curves (right p)).carrier ∩ (curves j).carrier :=
    ⟨⟨hh.2.2.2.1,hh.2.2.2.2⟩,hpj⟩
  rw [htriple (left p) (right p) j hh.2.2.1 (Ne.symm hl) (Ne.symm hr)] at hx
  exact hx.elim
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes RealModes VelocityFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
variable {B : SmoothingAtlas M} {ι : Type*}
omit [CompactSpace M] in
lemma removed_boundary_crossings_subset (curves : ι → PhaseBoundaryCurve B) (a : ι) :
    boundaryCrossingSet (fun j : {j : ι // j ≠ a} => curves j) univ ⊆
      boundaryCrossingSet curves univ := by
  rintro p ⟨j,_,k,_,hjk,hj,hk⟩
  exact ⟨j,mem_univ _,k,mem_univ _,fun h => hjk (Subtype.ext h),hj,hk⟩
omit [CompactSpace M] in
lemma removed_boundary_crossings_disjoint (curves : ι → PhaseBoundaryCurve B) (a : ι)
    (htriple : ∀ j k l, j ≠ k → j ≠ l → k ≠ l →
      (curves j).carrier ∩ (curves k).carrier ∩ (curves l).carrier = ∅) :
    Disjoint (boundaryCrossingSet (fun j : {j : ι // j ≠ a} => curves j) univ)
      (curves a).carrier := by
  apply Set.disjoint_left.mpr
  rintro p ⟨j,_,k,_,hjk,hj,hk⟩ ha
  have hx : p ∈ (curves j).carrier ∩ (curves k).carrier ∩ (curves a).carrier := ⟨⟨hj,hk⟩,ha⟩
  rw [htriple j k a (fun h => hjk (Subtype.ext h)) j.2 k.2] at hx
  exact hx.elim
namespace FiniteBoundaryGeometry
lemma remove {curves : ι → PhaseBoundaryCurve B} {F : M → Space} {n : PreferredNormal F}
    (h : FiniteBoundaryGeometry curves (boundaryCrossingSet curves univ) F n) (a : ι) :
    FiniteBoundaryGeometry (fun j : {j : ι // j ≠ a} => curves j)
      (boundaryCrossingSet (fun j : {j : ι // j ≠ a} => curves j) univ) F n :=
  h.restrict Subtype.val Subtype.val_injective (removed_boundary_crossings_subset curves a)
lemma remove_frontier {curves : ι → PhaseBoundaryCurve B} {F : M → Space} {n : PreferredNormal F}
    (h : FiniteBoundaryGeometry curves (boundaryCrossingSet curves univ) F n) (a : ι) :
    ∀ (j : {j : ι // j ≠ a}) p, p ∈ (curves j).carrier ∩ (curves a).carrier →
      0 < (curves j).second F p ⬝ᵥ spaceCoordinates (n.vector p) ∧
      0 < (curves a).crossing (curves j) F p := by
  intro j p hp
  have hE := boundaryCrossingSet_pair curves (mem_univ j.val) (mem_univ a) j.2 hp.1 hp.2
  exact ⟨h.positive j a j.2 p hE hp.1 hp.2,h.crossing a j j.2.symm p hE hp.2 hp.1⟩
end FiniteBoundaryGeometry
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4
open SurfaceJetCoordinates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma surfacePhaseTransition_target_congr (p q r : M) (hqr : q = r)
    (e f g : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (hfg : ∀ x, f x = g x) :
    (surfacePhaseTransition p e q f : SmallModes.Base → SmallModes.Base) =
      surfacePhaseTransition p e r g := by
  subst r
  funext x
  change baseEquiv (f (FiniteOrderSmoothing.chart q ((surfacePhaseChart p e).symm x))) =
    baseEquiv (g (FiniteOrderSmoothing.chart q ((surfacePhaseChart p e).symm x)))
  rw [hfg]
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes
public def centeredConvexPhase (ell : Base) (L : ℝ) (c p : Base) : ℝ :=
  convexQuadraticPhase ell L (p-c)
lemma centeredConvexPhase_smooth (ell : Base) (L : ℝ) (c : Base) :
    ContDiff ℝ ∞ (centeredConvexPhase ell L c) :=
  (convexQuadraticPhase_smooth ell L).comp (contDiff_id.sub contDiff_const)
lemma centeredConvexPhase_hasFDerivAt (ell : Base) (L : ℝ) (c p : Base) :
    HasFDerivAt (centeredConvexPhase ell L c) (phaseLinear (ell+L • (p-c))) p := by
  have ht : HasFDerivAt (fun x : Base => x-c) (ContinuousLinearMap.id ℝ Base) p :=
    (hasFDerivAt_id p).sub_const c
  simpa only [centeredConvexPhase,Function.comp_def,ContinuousLinearMap.comp_id] using!
    (convexQuadraticPhase_hasFDerivAt ell L (p-c)).comp p ht
lemma centeredConvexPhase_coordDeriv (ell : Base) (L : ℝ) (c p v : Base) :
    coordDeriv v (centeredConvexPhase ell L c) p = phaseLinear (ell+L • (p-c)) v :=
  congrArg (fun f : Base →L[ℝ] ℝ => f v)
    (centeredConvexPhase_hasFDerivAt ell L c p).fderiv
lemma centeredConvexPhase_phaseDerivative (ell : Base) (L : ℝ) (c p : Base) :
    phaseDerivative (centeredConvexPhase ell L c) p = ell+L • (p-c) := by
  unfold phaseDerivative
  rw [(centeredConvexPhase_hasFDerivAt ell L c p).fderiv]
  ext <;> simp [phaseLinear_apply,dx,dy]
lemma centeredConvexPhase_second (ell : Base) (L : ℝ) (c p v w : Base) :
    coordDeriv v (coordDeriv w (centeredConvexPhase ell L c)) p =
      L*(v.1*w.1+v.2*w.2) := by
  have he : coordDeriv w (centeredConvexPhase ell L c) =
      fun p => phaseLinear ell w+L*phaseLinear w (p-c) := by
    funext q
    rw [centeredConvexPhase_coordDeriv]
    simp only [phaseLinear_apply,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul]
    ring
  have ht : HasFDerivAt (fun x : Base => x-c) (ContinuousLinearMap.id ℝ Base) p :=
    (hasFDerivAt_id p).sub_const c
  have hd : HasFDerivAt (fun x : Base => phaseLinear w (x-c)) (phaseLinear w) p := by
    simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using!
      ((phaseLinear w).hasFDerivAt (x := p-c)).comp p ht
  have hh := (hasFDerivAt_const (phaseLinear ell w) p).add (hd.const_mul L)
  rw [he]
  change (fderiv ℝ ((fun _ : Base => phaseLinear ell w)+
    fun x => L*phaseLinear w (x-c)) p) v = _
  rw [hh.fderiv]
  simp only [smul_apply,smul_eq_mul,zero_add,phaseLinear_apply]
  ring
lemma centeredConvexPhase_regular {ell c p : Base} {L : ℝ} (hL : 0 ≤ L)
    (hp : L*‖p-c‖ < ‖ell‖) : phaseDerivative (centeredConvexPhase ell L c) p ≠ 0 := by
  rw [centeredConvexPhase_phaseDerivative]
  intro he
  have heq : ell = -(L • (p-c)) := eq_neg_of_add_eq_zero_left he
  rw [heq,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hL] at hp
  exact lt_irrefl _ hp
lemma centeredConvexPhase_hessian (h : Base → PhaseMean.Tensor) (ell : Base) (L : ℝ)
    (c p v w : Base) :
    coordinateMetricHessian h (centeredConvexPhase ell L c) p v w =
      L*(v.1*w.1+v.2*w.2)-phaseLinear (ell+L • (p-c))
        (connectionContract (metricConnectionAt (h p,fderiv ℝ h p)) v w) := by
  rw [coordinateMetricHessian,centeredConvexPhase_second,centeredConvexPhase_phaseDerivative]
theorem centeredConvexPhase_hessian_lower {h : Base → PhaseMean.Tensor}
    {ell c p : Base} {L B K r : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hK : ‖ell‖ ≤ K) (hp : ‖p-c‖ ≤ r)
    (hGamma : ∀ i, ‖metricConnectionAt (h p,fderiv ℝ h p) i‖ ≤ B) (v : Base) :
    (L-4*B*(K+L*r))*(v.1^2+v.2^2) ≤
      coordinateMetricHessian h (centeredConvexPhase ell L c) p v v := by
  have hg1 : |ell.1+L*(p-c).1| ≤ K+L*r := by
    calc
      _ ≤ |ell.1|+|L*(p-c).1| := abs_add_le _ _
      _ ≤ K+L*r := by
        rw [abs_mul,abs_of_nonneg hL]
        exact add_le_add ((norm_fst_le ell).trans hK)
          (mul_le_mul_of_nonneg_left ((norm_fst_le (p-c)).trans hp) hL)
  have hg2 : |ell.2+L*(p-c).2| ≤ K+L*r := by
    calc
      _ ≤ |ell.2|+|L*(p-c).2| := abs_add_le _ _
      _ ≤ K+L*r := by
        rw [abs_mul,abs_of_nonneg hL]
        exact add_le_add ((norm_snd_le ell).trans hK)
          (mul_le_mul_of_nonneg_left ((norm_snd_le (p-c)).trans hp) hL)
  obtain ⟨hc1,hc2⟩ := connectionContract_diagonal_bound hB hGamma v
  let C := connectionContract (metricConnectionAt (h p,fderiv ℝ h p)) v v
  have hdot : |phaseLinear (ell+L • (p-c)) C| ≤
      4*B*(K+L*r)*(v.1^2+v.2^2) := by
    have hk : 0 ≤ K+L*r := (abs_nonneg _).trans hg1
    calc
      _ ≤ |ell.1+L*(p-c).1| * |C.1|+|ell.2+L*(p-c).2| * |C.2| := by
        simpa only [phaseLinear_apply,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
          Prod.smul_snd,smul_eq_mul,abs_mul] using
          abs_add_le ((ell.1+L*(p-c).1)*C.1) ((ell.2+L*(p-c).2)*C.2)
      _ ≤ (K+L*r)*(2*B*(v.1^2+v.2^2))+
          (K+L*r)*(2*B*(v.1^2+v.2^2)) :=
        add_le_add (mul_le_mul hg1 hc1 (abs_nonneg _) hk)
          (mul_le_mul hg2 hc2 (abs_nonneg _) hk)
      _ = _ := by ring
  rw [centeredConvexPhase_hessian]
  have hh := (le_abs_self (phaseLinear (ell+L • (p-c)) C)).trans hdot
  dsimp only [C] at hh
  nlinarith
theorem compact_uniform_centered_convex_phases {J : Set MetricFirstJet}
    (hJ : IsCompact J) (hdet : ∀ j ∈ J, metricJetDet j ≠ 0)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ L r : ℝ, 0 < L ∧ 0 < r ∧
      ∀ (h : Base → PhaseMean.Tensor) (ell c p : Base), ‖ell‖ ≤ K → ‖p-c‖ ≤ r →
        (h p,fderiv ℝ h p) ∈ J → ∀ v : Base,
        (L/2)*(v.1^2+v.2^2) ≤
          coordinateMetricHessian h (centeredConvexPhase ell L c) p v v := by
  obtain ⟨B,hB,hbound⟩ := compact_metricConnection_bound hJ hdet
  let L := 16*(B+1)*(K+1)
  let r := (16*(B+1))⁻¹
  have hBp : 0 < 16*(B+1) := by positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hr : 0 < r := inv_pos.mpr hBp
  have hLr : L*r = K+1 := by
    dsimp [L,r]
    field_simp [hBp.ne']
  have hsmall : 4*B*(K+L*r) ≤ L/2 := by
    rw [hLr]
    dsimp [L]
    nlinarith
  refine ⟨L,r,hL,hr,fun h ell c p hell hp hj v => ?_⟩
  have hb := centeredConvexPhase_hessian_lower hL.le hB hell hp (hbound _ hj) v
  nlinarith [mul_le_mul_of_nonneg_right hsmall (add_nonneg (sq_nonneg v.1) (sq_nonneg v.2))]
theorem compact_perturbed_centered_phase_margin (P : PhaseBasis)
    {T : Set PhaseMean.Tensor} (hT : IsCompact T)
    (hTpos : ∀ H ∈ T, ∀ i, 0 < P.Q i H)
    {J : Set MetricFirstJet} (hJ : IsCompact J)
    (hdet : ∀ j ∈ J, metricJetDet j ≠ 0) :
    ∃ L r eps : ℝ, 0 < L ∧ 0 < r ∧ 0 < eps ∧
      ∀ ell : Fin 3 → Base, ‖ell-P.ξ‖ < eps → ∀ c p : Base, ‖p-c‖ ≤ r →
        let xi := fun i => phaseDerivative (centeredConvexPhase (ell i) L c) p
        admissiblePhaseCovectors P xi ∧
        (∀ H ∈ T, ∀ i, 0 < perturbedPhaseCoefficient P xi i H) ∧
        ∀ h : Base → PhaseMean.Tensor, (h p,fderiv ℝ h p) ∈ J → ∀ i v,
          (L/2)*(v.1^2+v.2^2) ≤
            coordinateMetricHessian h (centeredConvexPhase (ell i) L c) p v v := by
  obtain ⟨eta,heta,hpert⟩ := compact_positive_phase_perturbation P hT hTpos
  obtain ⟨L,r,hL,hr,hess⟩ := compact_uniform_centered_convex_phases hJ hdet
    (show 0 ≤ ‖P.ξ‖+1 by positivity)
  let r' := min r (eta/(4*L))
  let eps := min (eta/4) 1
  have hr' : 0 < r' := lt_min hr (div_pos heta (mul_pos (by norm_num) hL))
  have heps : 0 < eps := lt_min (by positivity) zero_lt_one
  refine ⟨L,r',eps,hL,hr',heps,fun ell hell c p hp => ?_⟩
  dsimp only
  have hnorm : ‖(fun i => phaseDerivative (centeredConvexPhase (ell i) L c) p)-P.ξ‖ < eta := by
    have hbound : ‖(fun i => phaseDerivative (centeredConvexPhase (ell i) L c) p)-P.ξ‖ ≤
        ‖ell-P.ξ‖+L*‖p-c‖ := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      simp only [Pi.sub_apply,centeredConvexPhase_phaseDerivative]
      calc
        ‖ell i+L • (p-c)-P.ξ i‖ = ‖(ell i-P.ξ i)+L • (p-c)‖ := by congr 1; abel
        _ ≤ ‖ell i-P.ξ i‖+‖L • (p-c)‖ := norm_add_le _ _
        _ ≤ ‖ell-P.ξ‖+L*‖p-c‖ := by
          simpa only [Pi.sub_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hL.le] using
            add_le_add (norm_le_pi_norm (ell-P.ξ) i) (le_refl ‖L • (p-c)‖)
    have hpbound : L*‖p-c‖ ≤ eta/4 := by
      calc
        _ ≤ L*(eta/(4*L)) :=
          mul_le_mul_of_nonneg_left (hp.trans (min_le_right _ _)) hL.le
        _ = eta/4 := by field_simp [hL.ne']
    have hellbound : ‖ell-P.ξ‖ < eta/4 := hell.trans_le (min_le_left _ _)
    linarith
  obtain ⟨hinv,hnz,hpos⟩ := hpert _ hnorm
  refine ⟨⟨hinv,hnz⟩,hpos,fun h hj i v => ?_⟩
  apply hess h (ell i) c p _ (hp.trans (min_le_left _ _)) hj v
  calc
    ‖ell i‖ ≤ ‖ell i-P.ξ i‖+‖P.ξ i‖ := by simpa using norm_add_le (ell i-P.ξ i) (P.ξ i)
    _ ≤ ‖ell-P.ξ‖+‖P.ξ‖ := add_le_add (norm_le_pi_norm (ell-P.ξ) i) (norm_le_pi_norm P.ξ i)
    _ ≤ ‖P.ξ‖+1 := by
      have : ‖ell-P.ξ‖ < 1 := hell.trans_le (min_le_right _ _)
      linarith
public def centeredSpatialBasis (P : PhaseBasis) (ell : Fin 3 → Base) (L : ℝ)
    (c p : Base) : PhaseBasis :=
  resolvedPhaseBasis P (fun i => phaseDerivative (centeredConvexPhase (ell i) L c) p)
lemma centeredSpatialBasis_covectors (P : PhaseBasis) (ell : Fin 3 → Base) (L : ℝ)
    (c p : Base)
    (hp : admissiblePhaseCovectors P
      (fun i => phaseDerivative (centeredConvexPhase (ell i) L c) p)) :
    (centeredSpatialBasis P ell L c p).ξ =
      fun i => phaseDerivative (centeredConvexPhase (ell i) L c) p :=
  resolvedPhaseBasis_covectors P hp
lemma centeredSpatialBasis_coefficient_smoothAt (P : PhaseBasis) (ell : Fin 3 → Base)
    (L : ℝ) (c : Base) {p : Base}
    (hp : admissiblePhaseCovectors P
      (fun i => phaseDerivative (centeredConvexPhase (ell i) L c) p)) (i : Fin 3) :
    ContDiffAt ℝ ∞ (fun x => (centeredSpatialBasis P ell L c x).Q i) p := by
  have hs : ContDiffAt ℝ ∞
      (fun x : Base => fun j : Fin 3 => phaseDerivative (centeredConvexPhase (ell j) L c) x) p := by
    apply contDiffAt_pi.mpr
    intro j
    simp only [centeredConvexPhase_phaseDerivative]
    exact contDiffAt_const.add ((contDiffAt_id.sub contDiffAt_const).const_smul L)
  exact resolvedPhaseBasis_coefficient_smoothAt P hs hp i
theorem centered_convex_phase_charts_on_disk (ell : Fin 3 → Base)
    (hell : ∀ i, ell i ≠ 0) (c : Base) {L r₀ : ℝ} (hL : 0 ≤ L) (hr₀ : 0 < r₀) :
    ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧
      ∃ e : Fin 3 → OpenPartialHomeomorph Base Base,
        (∀ i x, (e i x).1 = centeredConvexPhase (ell i) L c x) ∧
        (∀ i, ContDiff ℝ ∞ (e i) ∧ ContDiffOn ℝ ∞ (e i).symm (e i).target) ∧
        ∀ i p, ‖p-c‖ ≤ r → p ∈ (e i).source := by
  have hcharts (i : Fin 3) :
      ∃ e : OpenPartialHomeomorph Base Base, c ∈ e.source ∧
        (∀ x, (e x).1 = centeredConvexPhase (ell i) L c x) ∧
        ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target := by
    apply exists_smooth_phase_chart (centeredConvexPhase_smooth (ell i) L c)
    apply centeredConvexPhase_regular hL
    simpa only [sub_self,norm_zero,mul_zero] using norm_pos_iff.mpr (hell i)
  choose e he0 hephase hesmooth heinverse using hcharts
  let U : Set Base := ⋂ i, (e i).source
  have hU : IsOpen U := isOpen_iInter_of_finite (fun i => (e i).open_source)
  have hc : c ∈ U := mem_iInter.mpr he0
  obtain ⟨eps,heps,hball⟩ := Metric.isOpen_iff.mp hU c hc
  refine ⟨min r₀ (eps/2),lt_min hr₀ (half_pos heps),min_le_left _ _,
    e,hephase,fun i => ⟨hesmooth i,heinverse i⟩,?_⟩
  intro i p hp
  have hpball : p ∈ Metric.ball c eps := by
    rw [Metric.mem_ball,dist_eq_norm]
    exact (hp.trans (min_le_right _ _)).trans_lt (by linarith)
  exact mem_iInter.mp (hball hpball) i
theorem compact_centered_spatial_basis (P : PhaseBasis)
    {T : Set PhaseMean.Tensor} (hT : IsCompact T)
    (hTpos : ∀ H ∈ T, ∀ i, 0 < P.Q i H)
    {J : Set MetricFirstJet} (hJ : IsCompact J)
    (hdet : ∀ j ∈ J, metricJetDet j ≠ 0) :
    ∃ L r eps : ℝ, 0 < L ∧ 0 < r ∧ 0 < eps ∧
      ∀ ell : Fin 3 → Base, ‖ell-P.ξ‖ < eps → ∀ c p : Base, ‖p-c‖ ≤ r →
        ((centeredSpatialBasis P ell L c p).ξ =
          fun i => phaseDerivative (centeredConvexPhase (ell i) L c) p) ∧
        (∀ H ∈ T, ∀ i, 0 < (centeredSpatialBasis P ell L c p).Q i H) ∧
        (∀ i, ContDiffAt ℝ ∞ (fun x => (centeredSpatialBasis P ell L c x).Q i) p) ∧
        ∀ h : Base → PhaseMean.Tensor, (h p,fderiv ℝ h p) ∈ J → ∀ i v,
          (L/2)*(v.1^2+v.2^2) ≤
            coordinateMetricHessian h (centeredConvexPhase (ell i) L c) p v v := by
  obtain ⟨L,r,eps,hL,hr,heps,hall⟩ :=
    compact_perturbed_centered_phase_margin P hT hTpos hJ hdet
  refine ⟨L,r,eps,hL,hr,heps,fun ell hell c p hp => ?_⟩
  obtain ⟨hxi,hpos,hess⟩ := hall ell hell c p hp
  refine ⟨centeredSpatialBasis_covectors P ell L c p hxi,?_,
    fun i => centeredSpatialBasis_coefficient_smoothAt P ell L c hxi i,hess⟩
  intro H hH i
  change 0 < (resolvedPhaseBasis P _).Q i H
  rw [resolvedPhaseBasis_coefficients P hxi i]
  exact hpos H hH i
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
namespace ClosedSurfaceR4.PublishedInputs
open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology
public abbrev Plane := EuclideanSpace ℝ (Fin 2)
public abbrev ThreeSpace := EuclideanSpace ℝ (Fin 3)
public def WhitneySurfaceInput (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace Plane M] [IsManifold 𝓘(ℝ, Plane) ∞ M] : Prop :=
  ∃ f : M → ThreeSpace, ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, ThreeSpace) 1 f ∧
    ∀ x, Function.Injective (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, ThreeSpace) f x)
public def criticalValues (f : Plane → Plane) : Set Plane :=
  f '' {x | ¬ Function.Surjective (fderiv ℝ f x)}
public def SardSurfaceInput : Prop :=
  ∀ f : Plane → Plane, ContDiff ℝ ∞ f → volume (criticalValues f) = 0
theorem sardSurfaceInput : SardSurfaceInput := by
  intro f hf
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun x => fderiv ℝ f x)
  · intro x _
    exact (hf.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
  · intro x hx
    change ¬ Function.Surjective (fderiv ℝ f x) at hx
    change LinearMap.det (fderiv ℝ f x).toLinearMap = 0
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot, ne_eq, LinearMap.ker_eq_bot]
    exact fun hinj => hx (LinearMap.injective_iff_surjective.mp hinj)
lemma not_mem_criticalValues_iff (f : Plane → Plane) (y : Plane) :
    y ∉ criticalValues f ↔ ∀ x, f x = y → Function.Surjective (fderiv ℝ f x) := by
  simp only [criticalValues, mem_image, mem_ofPred_eq, not_exists, not_and]
  constructor
  · intro h x hxy
    by_contra hn
    exact h x hn hxy
  · intro h x hn hxy
    exact hn (h x hxy)
theorem dense_simultaneous_regular_values (hSard : SardSurfaceInput)
    {ι : Type*} [Countable ι] (f : ι → Plane → Plane)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    Dense {y | ∀ i x, f i x = y → Function.Surjective (fderiv ℝ (f i) x)} := by
  have hnull : volume (⋃ i, criticalValues (f i)) = 0 :=
    measure_iUnion_null (fun i => hSard (f i) (hf i))
  have hae : ∀ᵐ y ∂volume, y ∉ ⋃ i, criticalValues (f i) := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hnull
  have hd := Measure.dense_of_ae hae
  simpa only [mem_iUnion, not_exists, not_mem_criticalValues_iff] using hd
theorem exists_simultaneous_regular_value (hSard : SardSurfaceInput)
    {ι : Type*} [Countable ι] (f : ι → Plane → Plane)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (U : Set Plane)
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, ∀ i x, f i x = y → Function.Surjective (fderiv ℝ (f i) x) := by
  obtain ⟨y, hy, hyU⟩ := (dense_simultaneous_regular_values hSard f hf).inter_open_nonempty U hU hne
  exact ⟨y, hy, hyU⟩
theorem exists_simultaneous_regular_value_unconditional
    {ι : Type*} [Countable ι] (f : ι → Plane → Plane)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (U : Set Plane)
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, ∀ i x, f i x = y → Function.Surjective (fderiv ℝ (f i) x) :=
  exists_simultaneous_regular_value sardSurfaceInput f hf U hU hne
end ClosedSurfaceR4.PublishedInputs
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PublishedInputs
lemma regular_point_locally_injective {f : Plane → Plane} (hf : ContDiff ℝ ∞ f)
    {x : Plane} (hreg : Function.Surjective (fderiv ℝ f x)) :
    ∃ U : Set Plane, IsOpen U ∧ x ∈ U ∧ U.InjOn f := by
  have hinj : Function.Injective (fderiv ℝ f x) :=
    LinearMap.injective_iff_surjective.mpr hreg
  let L : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.ofBijective (fderiv ℝ f x)
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hreg)
  have hd : HasFDerivAt f L.toContinuousLinearMap x :=
    (hf.differentiable (by simp) x).hasFDerivAt
  let e := hf.contDiffAt.toOpenPartialHomeomorph f hd (by simp)
  exact ⟨e.source,e.open_source,hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp),e.injOn⟩
theorem finite_compact_regular_fiber {f : Plane → Plane} (hf : ContDiff ℝ ∞ f)
    {K : Set Plane} (hK : IsCompact K) (y : Plane)
    (hreg : ∀ x ∈ K, f x = y → Function.Surjective (fderiv ℝ f x)) :
    (K ∩ {x | f x = y}).Finite := by
  have hcompact : IsCompact (K ∩ {x | f x = y}) :=
    hK.inter_right (isClosed_eq hf.continuous continuous_const)
  apply hcompact.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  obtain ⟨U,hU,hxU,hUinj⟩ := regular_point_locally_injective hf (hreg x hx.1 hx.2)
  refine ⟨U,hU,?_⟩
  ext z
  constructor
  · rintro ⟨hzU,hzK,hzy⟩
    exact mem_singleton_iff.mpr (hUinj hzU hxU (hzy.trans hx.2.symm))
  · rintro rfl
    exact ⟨hxU,hx⟩
theorem exists_simultaneous_finite_regular_fibers {ι : Type*} [Countable ι]
    (f : ι → Plane → Plane) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (K : ι → Set Plane) (hK : ∀ i, IsCompact (K i))
    (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, (∀ i x, f i x = y → Function.Surjective (fderiv ℝ (f i) x)) ∧
      ∀ i, (K i ∩ {x | f i x = y}).Finite := by
  obtain ⟨y,hy,hreg⟩ := exists_simultaneous_regular_value_unconditional f hf U hU hne
  exact ⟨y,hy,hreg,fun i => finite_compact_regular_fiber (hf i) (hK i) y
    (fun x _ hxy => hreg i x hxy)⟩
end ClosedSurfaceR4.PublishedInputs
end
end

section
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ClosedSurfaceR4.PublishedInputs
local instance tripleVolumeHaar : (volume : Measure (Plane × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _
theorem smooth_surface_image_volume_zero (f : Plane → Plane × ℝ)
    (hf : ContDiff ℝ ∞ f) : volume (Set.range f) = 0 := by
  let g : Plane × ℝ → Plane × ℝ := fun x => f x.1
  have hg : ContDiff ℝ ∞ g := hf.comp contDiff_fst
  have hdet (x : Plane × ℝ) : LinearMap.det (fderiv ℝ g x).toLinearMap = 0 := by
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot, ne_eq, LinearMap.ker_eq_bot]
    intro hinj
    have hd : fderiv ℝ g x = (fderiv ℝ f x.1).comp (ContinuousLinearMap.fst ℝ Plane ℝ) := by
      change fderiv ℝ (f ∘ (Prod.fst : Plane × ℝ → Plane)) x = _
      rw [fderiv_comp x (hf.differentiable (by simp) x.1) differentiableAt_fst, fderiv_fst]
    have hzero : fderiv ℝ g x (0,1) = fderiv ℝ g x 0 := by
      rw [hd]
      simp
    have he := congrArg Prod.snd (hinj hzero)
    exact one_ne_zero he
  have hnull : volume (g '' (univ : Set (Plane × ℝ))) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun x => fderiv ℝ g x)
    · intro x _
      exact (hg.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
    · intro x _
      exact hdet x
  have he : g '' (univ : Set (Plane × ℝ)) = Set.range f := by
    ext y
    constructor
    · rintro ⟨x,_,rfl⟩
      exact ⟨x.1,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨(x,0),mem_univ _,rfl⟩
  rwa [he] at hnull
theorem compact_surface_image_open_dense (f : Plane → Plane × ℝ)
    (hf : ContDiff ℝ ∞ f) {K : Set Plane} (hK : IsCompact K) :
    IsOpen (f '' K)ᶜ ∧ Dense (f '' K)ᶜ := by
  refine ⟨(hK.image hf.continuous).isClosed.isOpen_compl,?_⟩
  have hnull : volume (f '' K) = 0 := measure_mono_null (image_subset_range _ _)
    (smooth_surface_image_volume_zero f hf)
  apply Measure.dense_of_ae (μ := (volume : Measure (Plane × ℝ)))
  simpa only [ae_iff,mem_compl_iff,not_not,Set.ofPred_mem_eq] using hnull
end ClosedSurfaceR4.PublishedInputs
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseGeometry
public abbrev CurvePlane := ℝ × ℝ
public def curvePhaseVelocity (u v : ℝ → CurvePlane) (L t : ℝ) (ell : CurvePlane) : ℝ :=
  (ell.1+L*(u t).1)*(v t).1+(ell.2+L*(u t).2)*(v t).2
public def curvePhaseAcceleration (u v w : ℝ → CurvePlane) (L t : ℝ) (ell : CurvePlane) : ℝ :=
  L*((v t).1^2+(v t).2^2)+(ell.1+L*(u t).1)*(w t).1+
    (ell.2+L*(u t).2)*(w t).2
public def curvePhaseParameterGraph (u v : ℝ → CurvePlane) (L : ℝ)
    (x : CurvePlane) : CurvePlane :=
  ((-x.2*(v x.1).2-L*((u x.1).1*(v x.1).1+(u x.1).2*(v x.1).2))/(v x.1).1,x.2)
lemma curvePhaseParameterGraph_eq {u v : ℝ → CurvePlane} {L t : ℝ} {ell : CurvePlane}
    (hspeed : (v t).1 ≠ 0) (hcrit : curvePhaseVelocity u v L t ell = 0) :
    curvePhaseParameterGraph u v L (t,ell.2) = ell := by
  apply Prod.ext
  · change (-ell.2*(v t).2-L*((u t).1*(v t).1+(u t).2*(v t).2))/(v t).1 = ell.1
    apply (div_eq_iff hspeed).mpr
    dsimp [curvePhaseVelocity] at hcrit
    nlinarith
  · rfl
lemma curvePhaseParameterGraph_deriv_zero {u v w : ℝ → CurvePlane}
    {L t : ℝ} {ell : CurvePlane}
    (hu : HasDerivAt u (v t) t) (hv : HasDerivAt v (w t) t)
    (hspeed : (v t).1 ≠ 0)
    (hcrit : curvePhaseVelocity u v L t ell = 0)
    (hdeg : curvePhaseAcceleration u v w L t ell = 0) :
    HasDerivAt (fun s => curvePhaseParameterGraph u v L (s,ell.2)) 0 t := by
  have hu1 : HasDerivAt (fun s => (u s).1) (v t).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have hu2 : HasDerivAt (fun s => (u s).2) (v t).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have hv1 : HasDerivAt (fun s => (v s).1) (w t).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hv
  have hv2 : HasDerivAt (fun s => (v s).2) (w t).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hv
  have hn := (hv2.const_mul (-ell.2)).sub
    (((hu1.mul hv1).add (hu2.mul hv2)).const_mul L)
  have hquot := hn.div hv1 hspeed
  have hnval : -ell.2*(v t).2-L*((u t).1*(v t).1+(u t).2*(v t).2) =
      ell.1*(v t).1 := by
    dsimp [curvePhaseVelocity] at hcrit
    nlinarith
  have hnprime : -ell.2*(w t).2-
      L*(((v t).1*(v t).1+(u t).1*(w t).1)+
        ((v t).2*(v t).2+(u t).2*(w t).2)) = ell.1*(w t).1 := by
    dsimp [curvePhaseAcceleration] at hdeg
    nlinarith
  have hd := hquot.prodMk (hasDerivAt_const t ell.2)
  convert hd using 1
  · rfl
  · change (0 : CurvePlane) =
      (((-ell.2*(w t).2-L*(((v t).1*(v t).1+(u t).1*(w t).1)+
      ((v t).2*(v t).2+(u t).2*(w t).2)))*(v t).1-
      (-ell.2*(v t).2-L*((u t).1*(v t).1+(u t).2*(v t).2))*(w t).1)/
        ((v t).1)^2,0)
    rw [hnval,hnprime]
    ext <;> dsimp
    ring
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseGeometry
local instance curvePlaneVolumeHaar : (volume : Measure CurvePlane).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _
lemma curvePhaseParameterGraph_differentiableAt {u v : ℝ → CurvePlane} {L : ℝ}
    {x : CurvePlane} (hu : DifferentiableAt ℝ u x.1) (hv : DifferentiableAt ℝ v x.1)
    (hspeed : (v x.1).1 ≠ 0) :
    DifferentiableAt ℝ (curvePhaseParameterGraph u v L) x := by
  have huc : DifferentiableAt ℝ (fun z : CurvePlane => u z.1) x :=
    hu.comp x differentiableAt_fst
  have hvc : DifferentiableAt ℝ (fun z : CurvePlane => v z.1) x :=
    hv.comp x differentiableAt_fst
  have hsnd : DifferentiableAt ℝ (Prod.snd : CurvePlane → ℝ) x := differentiableAt_snd
  have hnum : DifferentiableAt ℝ (fun z : CurvePlane =>
      -z.2*(v z.1).2-L*((u z.1).1*(v z.1).1+(u z.1).2*(v z.1).2)) x :=
    (hsnd.neg.mul hvc.snd).sub
    (((huc.fst.mul hvc.fst).add (huc.snd.mul hvc.snd)).const_mul L)
  have hquot := hnum.mul (hvc.fst.inv hspeed)
  have heq' : curvePhaseParameterGraph u v L =
      fun z : CurvePlane => (((fun z : CurvePlane => -z.2 * (v z.1).2 - L * ((u z.1).1 * (v z.1).1 + (u z.1).2 * (v z.1).2)) *
        (fun x : CurvePlane => (v x.1).1)⁻¹) z, z.2) := by
    funext z; simp only [curvePhaseParameterGraph, Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv]
  rw [heq']
  exact hquot.prodMk hsnd
lemma curvePhaseParameterGraph_singular {u v w : ℝ → CurvePlane} {L t : ℝ}
    {ell : CurvePlane} (hu : HasDerivAt u (v t) t) (hv : HasDerivAt v (w t) t)
    (hspeed : (v t).1 ≠ 0)
    (hcrit : curvePhaseVelocity u v L t ell = 0)
    (hdeg : curvePhaseAcceleration u v w L t ell = 0) :
    ¬ Function.Surjective (fderiv ℝ (curvePhaseParameterGraph u v L) (t,ell.2)) := by
  have hdiff := curvePhaseParameterGraph_differentiableAt (L := L) (x := (t,ell.2))
    hu.differentiableAt hv.differentiableAt hspeed
  have hline : HasDerivAt (fun s : ℝ => (s,ell.2)) (1,0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t ell.2)
  have hchain := hdiff.hasFDerivAt.comp_hasDerivAt t hline
  have hz := curvePhaseParameterGraph_deriv_zero hu hv hspeed hcrit hdeg
  have hval : fderiv ℝ (curvePhaseParameterGraph u v L) (t,ell.2) (1,0) = 0 :=
    hchain.unique hz
  intro hsurj
  have hinj : Function.Injective (fderiv ℝ (curvePhaseParameterGraph u v L) (t,ell.2)) :=
    LinearMap.injective_iff_surjective.mpr hsurj
  have he : (1,0) = (0 : CurvePlane) := hinj (hval.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst he)
theorem curve_phase_degenerate_parameters_null
    (u v w : ℝ → CurvePlane) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hdu : ∀ t, HasDerivAt u (v t) t) (hdv : ∀ t, HasDerivAt v (w t) t) (L : ℝ) :
    volume {ell : CurvePlane | ∃ t, (v t).1 ≠ 0 ∧
      curvePhaseVelocity u v L t ell = 0 ∧ curvePhaseAcceleration u v w L t ell = 0} = 0 := by
  let f := curvePhaseParameterGraph u v L
  let S : Set CurvePlane := {z | (v z.1).1 ≠ 0 ∧ ¬ Function.Surjective (fderiv ℝ f z)}
  have hnull : volume (f '' S) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun x => fderiv ℝ f x)
    · intro x hx
      exact (curvePhaseParameterGraph_differentiableAt
        (hu.differentiable (by simp) x.1) (hv.differentiable (by simp) x.1) hx.1).hasFDerivAt.hasFDerivWithinAt
    · intro x hx
      change LinearMap.det (fderiv ℝ f x).toLinearMap = 0
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot,ne_eq,LinearMap.ker_eq_bot]
      exact fun hi => hx.2 (LinearMap.injective_iff_surjective.mp hi)
  apply measure_mono_null _ hnull
  rintro ell ⟨t,hspeed,hcrit,hdeg⟩
  exact ⟨(t,ell.2),⟨hspeed,curvePhaseParameterGraph_singular (hdu t) (hdv t)
    hspeed hcrit hdeg⟩,curvePhaseParameterGraph_eq hspeed hcrit⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseGeometry
local instance genericCurveVolumeHaar : (volume : Measure CurvePlane).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _
lemma curvePhaseVelocity_swap (u v : ℝ → CurvePlane) (L t : ℝ) (ell : CurvePlane) :
    curvePhaseVelocity (fun s => (u s).swap) (fun s => (v s).swap) L t ell.swap =
      curvePhaseVelocity u v L t ell := by
  dsimp [curvePhaseVelocity]
  ring
lemma curvePhaseAcceleration_swap (u v w : ℝ → CurvePlane) (L t : ℝ) (ell : CurvePlane) :
    curvePhaseAcceleration (fun s => (u s).swap) (fun s => (v s).swap)
      (fun s => (w s).swap) L t ell.swap = curvePhaseAcceleration u v w L t ell := by
  dsimp [curvePhaseAcceleration]
  ring
theorem curve_phase_all_degenerate_parameters_null
    (u v w : ℝ → CurvePlane) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hdu : ∀ t, HasDerivAt u (v t) t) (hdv : ∀ t, HasDerivAt v (w t) t) (L : ℝ) :
    volume {ell : CurvePlane | ∃ t, v t ≠ 0 ∧
      curvePhaseVelocity u v L t ell = 0 ∧ curvePhaseAcceleration u v w L t ell = 0} = 0 := by
  let B1 : Set CurvePlane := {ell | ∃ t, (v t).1 ≠ 0 ∧
    curvePhaseVelocity u v L t ell = 0 ∧ curvePhaseAcceleration u v w L t ell = 0}
  let B2 : Set CurvePlane := {ell | ∃ t, (v t).2 ≠ 0 ∧
    curvePhaseVelocity (fun s => (u s).swap) (fun s => (v s).swap) L t ell = 0 ∧
    curvePhaseAcceleration (fun s => (u s).swap) (fun s => (v s).swap)
      (fun s => (w s).swap) L t ell = 0}
  have h1 : volume B1 = 0 := curve_phase_degenerate_parameters_null u v w hu hv hdu hdv L
  have h2 : volume B2 = 0 := curve_phase_degenerate_parameters_null
    (fun s => (u s).swap) (fun s => (v s).swap) (fun s => (w s).swap)
    (hu.snd.prodMk hu.fst) (hv.snd.prodMk hv.fst)
    (fun t => (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hdu t))
    (fun t => (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hdv t)) L
  have hswap : Differentiable ℝ (Prod.swap : CurvePlane → CurvePlane) :=
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).differentiable
  have himage : volume (Prod.swap '' B2) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hswap.differentiableOn h2
  apply measure_mono_null _ (measure_union_null h1 himage)
  rintro ell ⟨t,hv0,hcrit,hdeg⟩
  by_cases hfirst : (v t).1 = 0
  · right
    have hsecond : (v t).2 ≠ 0 := by
      intro he
      apply hv0
      exact Prod.ext hfirst he
    refine ⟨ell.swap,⟨t,hsecond,?_,?_⟩,Prod.swap_swap ell⟩
    · simpa only [curvePhaseVelocity_swap] using hcrit
    · simpa only [curvePhaseAcceleration_swap] using hdeg
  · left
    exact ⟨t,hfirst,hcrit,hdeg⟩
theorem exists_nondegenerate_curve_phases {α : Type*} [Countable α]
    (u v w : α → ℝ → CurvePlane) (hu : ∀ a, ContDiff ℝ ∞ (u a))
    (hv : ∀ a, ContDiff ℝ ∞ (v a))
    (hdu : ∀ a t, HasDerivAt (u a) (v a t) t)
    (hdv : ∀ a t, HasDerivAt (v a) (w a t) t) (L : α → ℝ)
    (U : Set CurvePlane) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ ell ∈ U, ∀ a t, v a t ≠ 0 → curvePhaseVelocity (u a) (v a) (L a) t ell = 0 →
      curvePhaseAcceleration (u a) (v a) (w a) (L a) t ell ≠ 0 := by
  let B : α → Set CurvePlane := fun a => {ell | ∃ t, v a t ≠ 0 ∧
    curvePhaseVelocity (u a) (v a) (L a) t ell = 0 ∧
    curvePhaseAcceleration (u a) (v a) (w a) (L a) t ell = 0}
  have hb : volume (⋃ a, B a) = 0 := measure_iUnion_null (fun a =>
    curve_phase_all_degenerate_parameters_null (u a) (v a) (w a) (hu a) (hv a) (hdu a) (hdv a) (L a))
  have hdense : Dense (⋃ a, B a)ᶜ := Measure.dense_of_ae (μ := (volume : Measure CurvePlane))
    (by simpa only [ae_iff,mem_compl_iff,not_not,Set.ofPred_mem_eq] using hb)
  obtain ⟨ell,hell,hellB⟩ := hdense.inter_open_nonempty U hU hne
  refine ⟨ell,hell,?_⟩
  intro a t ht hc hz
  exact hellB (mem_iUnion.mpr ⟨a,t,ht,hc,hz⟩)
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set MeasureTheory
open scoped Topology
namespace ClosedSurfaceR4.PhaseGeometry
local instance nonparallelVolumeHaar : (volume : Measure CurvePlane).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _
public def covectorDet (v w : CurvePlane) : ℝ := v.1*w.2-v.2*w.1
public def covectorDetMap (v : CurvePlane) : CurvePlane →L[ℝ] ℝ :=
  v.1 • ContinuousLinearMap.snd ℝ ℝ ℝ-v.2 • ContinuousLinearMap.fst ℝ ℝ ℝ
lemma covectorDetMap_apply (v w : CurvePlane) : covectorDetMap v w = covectorDet v w := rfl
lemma covectorDetMap_surjective {v : CurvePlane} (hv : v ≠ 0) :
    Function.Surjective (covectorDetMap v) := by
  intro r
  by_cases hfirst : v.1 = 0
  · have hsecond : v.2 ≠ 0 := by
      intro hs
      exact hv (Prod.ext hfirst hs)
    refine ⟨(-r/v.2,0),?_⟩
    change v.1*0-v.2*(-r/v.2) = r
    field_simp
    ring
  · refine ⟨(0,r/v.1),?_⟩
    change v.1*(r/v.1)-v.2*0 = r
    field_simp
    ring
lemma dense_nonzero_covectors : Dense ({0} : Set CurvePlane)ᶜ := by
  apply Measure.dense_of_ae (μ := (volume : Measure CurvePlane))
  simp only [ae_iff,mem_singleton_iff,not_not]
  exact measure_singleton 0
lemma covectorDet_open_dense :
    IsOpen {z : CurvePlane × CurvePlane | covectorDet z.1 z.2 ≠ 0} ∧
      Dense {z : CurvePlane × CurvePlane | covectorDet z.1 z.2 ≠ 0} := by
  have hc : Continuous (fun z : CurvePlane × CurvePlane => covectorDet z.1 z.2) := by
    dsimp [covectorDet]
    fun_prop
  refine ⟨isOpen_ne.preimage hc,?_⟩
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨⟨v,w⟩,hvw⟩ := hne
  obtain ⟨A,B,hA,hB,hvA,hwB,hAB⟩ := isOpen_prod_iff.mp hU v w hvw
  obtain ⟨v',hv'A,hv'⟩ := dense_nonzero_covectors.inter_open_nonempty A hA ⟨v,hvA⟩
  have hv0 : v' ≠ 0 := hv'
  have hR : Dense ({0} : Set ℝ)ᶜ := by
    apply Measure.dense_of_ae (μ := (volume : Measure ℝ))
    simp only [ae_iff,mem_singleton_iff,not_not]
    exact measure_singleton 0
  have hd := hR.preimage ((covectorDetMap v').isOpenMap (covectorDetMap_surjective hv0))
  obtain ⟨w',hw'B,hw'⟩ := hd.inter_open_nonempty B hB ⟨w,hwB⟩
  refine ⟨(v',w'),hAB ⟨hv'A,hw'B⟩,?_⟩
  exact hw'
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set
namespace ClosedSurfaceR4.PhaseGeometry
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
public def phasePairProjection (i j : ι) : (ι → CurvePlane) →L[ℝ] (CurvePlane × CurvePlane) :=
  (ContinuousLinearMap.proj i).prod (ContinuousLinearMap.proj j)
omit [Fintype ι] in
lemma phasePairProjection_surjective {i j : ι} (hij : i ≠ j) :
    Function.Surjective (phasePairProjection i j) := by
  intro y
  refine ⟨Function.update (Function.update (fun _ => 0) i y.1) j y.2,?_⟩
  apply Prod.ext
  · simp [phasePairProjection,hij]
  · simp [phasePairProjection]
omit [Fintype ι] [DecidableEq ι] in
lemma phaseProjection_surjective (i : ι) :
    Function.Surjective (ContinuousLinearMap.proj i : (ι → CurvePlane) →L[ℝ] CurvePlane) := by
  intro y
  exact ⟨fun _ => y,rfl⟩
lemma shifted_covectorDet_open_dense (a b : CurvePlane) :
    IsOpen {z : CurvePlane × CurvePlane | covectorDet (z.1+a) (z.2+b) ≠ 0} ∧
      Dense {z : CurvePlane × CurvePlane | covectorDet (z.1+a) (z.2+b) ≠ 0} := by
  have he : (fun z : CurvePlane × CurvePlane => (z.1+a,z.2+b)) =
      (fun z => z + (a,b)) := rfl
  constructor
  · have hc : Continuous (fun z : CurvePlane × CurvePlane => (z.1+a,z.2+b)) := by fun_prop
    exact covectorDet_open_dense.1.preimage hc
  · change Dense ((fun z : CurvePlane × CurvePlane => (z.1+a,z.2+b)) ⁻¹'
        {z | covectorDet z.1 z.2 ≠ 0})
    rw [he]
    exact covectorDet_open_dense.2.preimage (isOpenMap_add_right (a,b))
lemma independent_covectorDet_open_dense {i j : ι} (hij : i ≠ j) (a b : CurvePlane) :
    IsOpen {ell : ι → CurvePlane | covectorDet (ell i+a) (ell j+b) ≠ 0} ∧
      Dense {ell : ι → CurvePlane | covectorDet (ell i+a) (ell j+b) ≠ 0} := by
  have h := shifted_covectorDet_open_dense a b
  exact ⟨h.1.preimage (phasePairProjection i j).continuous,
    h.2.preimage ((phasePairProjection i j).isOpenMap
      (phasePairProjection_surjective hij))⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes
public def pullCovectorMap (A : CurvePlane →L[ℝ] CurvePlane) : CurvePlane →L[ℝ] CurvePlane :=
  (((A dx).1 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
    ((A dx).2 • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
  (((A dy).1 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
    ((A dy).2 • ContinuousLinearMap.snd ℝ ℝ ℝ))
lemma pullCovectorMap_apply (A : CurvePlane →L[ℝ] CurvePlane) (v : CurvePlane) :
    pullCovectorMap A v = pullCovector A v := by
  ext <;> simp [pullCovectorMap,pullCovector] <;> ring
lemma pullCovectorMap_surjective (A : CurvePlane →L[ℝ] CurvePlane)
    (hA : coordDet A ≠ 0) : Function.Surjective (pullCovectorMap A) := by
  intro y
  refine ⟨(((A dy).2*y.1-(A dx).2*y.2)/coordDet A,
    ((A dx).1*y.2-(A dy).1*y.1)/coordDet A),?_⟩
  rw [pullCovectorMap_apply]
  ext <;> dsimp [pullCovector] <;> field_simp [hA] <;> dsimp [coordDet] <;> ring
lemma covectorDet_pullback (A : CurvePlane →L[ℝ] CurvePlane) (v w : CurvePlane) :
    covectorDet (pullCovector A v) (pullCovector A w) = coordDet A * covectorDet v w := by
  dsimp [covectorDet,pullCovector,coordDet]
  ring
lemma phaseLinear_ne_zero_on_kernel {v w t : CurvePlane}
    (hdet : covectorDet v w ≠ 0) (ht : t ≠ 0) (hv : phaseLinear v t = 0) :
    phaseLinear w t ≠ 0 := by
  intro hw
  by_cases ht1 : t.1 = 0
  · have ht2 : t.2 ≠ 0 := fun ht2 => ht (Prod.ext ht1 ht2)
    have he : covectorDet v w * t.2 = v.1 * phaseLinear w t-w.1 * phaseLinear v t := by
      dsimp [covectorDet,phaseLinear_apply]
      ring
    rw [hv,hw,mul_zero,mul_zero,sub_self] at he
    exact hdet ((mul_eq_zero.mp he).resolve_right ht2)
  · have he : covectorDet v w * t.1 = w.2 * phaseLinear v t-v.2 * phaseLinear w t := by
      dsimp [covectorDet,phaseLinear_apply]
      ring
    rw [hv,hw,mul_zero,mul_zero,sub_self] at he
    exact hdet ((mul_eq_zero.mp he).resolve_right ht1)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma independent_pulled_covectors_open_dense {i j : ι} (hij : i ≠ j)
    (A B : CurvePlane →L[ℝ] CurvePlane) (hA : coordDet A ≠ 0) (hB : coordDet B ≠ 0)
    (a b : CurvePlane) :
    IsOpen {ell : ι → CurvePlane |
      covectorDet (pullCovector A (ell i+a)) (pullCovector B (ell j+b)) ≠ 0} ∧
    Dense {ell : ι → CurvePlane |
      covectorDet (pullCovector A (ell i+a)) (pullCovector B (ell j+b)) ≠ 0} := by
  let T : (CurvePlane × CurvePlane) →L[ℝ] (CurvePlane × CurvePlane) :=
    ((pullCovectorMap A).comp (ContinuousLinearMap.fst ℝ CurvePlane CurvePlane)).prod
      ((pullCovectorMap B).comp (ContinuousLinearMap.snd ℝ CurvePlane CurvePlane))
  have hT : Function.Surjective T := by
    intro y
    obtain ⟨v,hv⟩ := pullCovectorMap_surjective A hA y.1
    obtain ⟨w,hw⟩ := pullCovectorMap_surjective B hB y.2
    exact ⟨(v,w),Prod.ext hv hw⟩
  let F : (ι → CurvePlane) → CurvePlane × CurvePlane :=
    fun ell => T (phasePairProjection i j ell+(a,b))
  have hF : Continuous F := by fun_prop
  have hopen : IsOpenMap F := (T.isOpenMap hT).comp
    ((isOpenMap_add_right (a,b)).comp
      ((phasePairProjection i j).isOpenMap (phasePairProjection_surjective hij)))
  have he : {ell : ι → CurvePlane |
      covectorDet (pullCovector A (ell i+a)) (pullCovector B (ell j+b)) ≠ 0} =
      F ⁻¹' {z | covectorDet z.1 z.2 ≠ 0} := by
    ext ell
    change covectorDet (pullCovector A (ell i+a)) (pullCovector B (ell j+b)) ≠ 0 ↔
      covectorDet (pullCovectorMap A (ell i+a)) (pullCovectorMap B (ell j+b)) ≠ 0
    rw [pullCovectorMap_apply,pullCovectorMap_apply]
  rw [he]
  exact ⟨covectorDet_open_dense.1.preimage hF,covectorDet_open_dense.2.preimage hopen⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes
lemma centered_phaseDerivative_comp {f : CurvePlane → CurvePlane}
    {x : CurvePlane} (hf : DifferentiableAt ℝ f x) (ell c : CurvePlane) (L : ℝ) :
    phaseDerivative (centeredConvexPhase ell L c ∘ f) x =
      pullCovector (fderiv ℝ f x) (ell+L • (f x-c)) := by
  unfold phaseDerivative
  rw [fderiv_comp x ((centeredConvexPhase_smooth ell L c).differentiable (by simp) _) hf,
    (centeredConvexPhase_hasFDerivAt ell L c (f x)).fderiv]
  rfl
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
lemma coordinateTransition_det_ne (q p : M) {x : CurvePlane}
    (hx : x ∈ (coordinateTransition q p).source) :
    coordDet (fderiv ℝ (coordinateTransition q p) x) ≠ 0 := by
  let e := coordinateTransition q p
  exact coordDet_fderiv_ne_zero_of_local_inverse e.open_source e.open_target
    (coordinateTransition_smoothOn q p) (coordinateTransition_symm_smoothOn q p)
    e.mapsTo (fun y hy => e.left_inv hy) hx
lemma actual_centered_phase_differential (q p : M) (ell c : CurvePlane) (L : ℝ)
    {x : CurvePlane} (hx : x ∈ (coordinateTransition q p).source) :
    phaseDerivative ((centeredConvexPhase ell L c ∘ coordinateChart q) ∘
      (coordinateChart p).symm) x =
      pullCovector (fderiv ℝ (coordinateTransition q p) x)
        (ell+L • (coordinateTransition q p x-c)) := by
  change phaseDerivative (centeredConvexPhase ell L c ∘ coordinateTransition q p) x = _
  exact centered_phaseDerivative_comp
    ((((coordinateTransition_smoothOn q p) x hx).contDiffAt
      ((coordinateTransition q p).open_source.mem_nhds hx)).differentiableAt (by simp)) ell c L
lemma actual_centered_phase_at (q p : M) (ell c : CurvePlane) (L : ℝ) {z : M}
    (hzp : z ∈ (coordinateChart p).source) (hzq : z ∈ (coordinateChart q).source) :
    phaseDerivative ((centeredConvexPhase ell L c ∘ coordinateChart q) ∘
      (coordinateChart p).symm) (coordinateChart p z) =
      pullCovector (fderiv ℝ (coordinateTransition q p) (coordinateChart p z))
        (ell+L • (coordinateChart q z-c)) := by
  rw [actual_centered_phase_differential q p ell c L (coordinateTransition_mem_chart q p hzp hzq),
    coordinateTransition_apply_chart q p hzp]
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes
public def circularParam (c : CurvePlane) (r t : ℝ) : CurvePlane :=
  (c.1+r*Real.cos t,c.2+r*Real.sin t)
public def circularVelocity (r t : ℝ) : CurvePlane := (-r*Real.sin t,r*Real.cos t)
lemma circularParam_smooth (c : CurvePlane) (r : ℝ) : ContDiff ℝ ∞ (circularParam c r) := by
  change ContDiff ℝ ∞ (fun t => (c.1+r*Real.cos t,c.2+r*Real.sin t))
  fun_prop
lemma circularParam_hasDerivAt (c : CurvePlane) (r t : ℝ) :
    HasDerivAt (circularParam c r) (circularVelocity r t) t := by
  have h := ((Real.hasDerivAt_cos t).const_mul r |>.const_add c.1).prodMk
    ((Real.hasDerivAt_sin t).const_mul r |>.const_add c.2)
  have he : circularVelocity r t = (r*(-Real.sin t),r*Real.cos t) := by
    simp only [circularVelocity, mul_neg, neg_mul]
  rw [he]
  exact h
lemma circularVelocity_ne_zero {r : ℝ} (hr : r ≠ 0) (t : ℝ) : circularVelocity r t ≠ 0 := by
  intro he
  have hs : Real.sin t = 0 := (mul_eq_zero.mp (congrArg Prod.fst he)).resolve_left (neg_ne_zero.mpr hr)
  have hc : Real.cos t = 0 := (mul_eq_zero.mp (congrArg Prod.snd he)).resolve_left hr
  have h := Real.sin_sq_add_cos_sq t
  simp [hs,hc] at h
lemma circularParam_radius (c : CurvePlane) (r t : ℝ) :
    circularRadiusSquared c (circularParam c r t) = r^2 := by
  dsimp [circularRadiusSquared,circularParam]
  nlinarith [Real.sin_sq_add_cos_sq t]
lemma circularParam_covers {c x : CurvePlane} {r : ℝ} (hr : 0 < r)
    (hx : circularRadiusSquared c x = r^2) :
    ∃ t ∈ Icc (-Real.pi) Real.pi, circularParam c r t = x := by
  let z : ℂ := ⟨x.1-c.1,x.2-c.2⟩
  have hn : ‖z‖ = r := by
    have hs : ‖z‖^2 = r^2 := by
      rw [Complex.sq_norm]
      simpa [Complex.normSq_apply,z,circularRadiusSquared,pow_two] using hx
    nlinarith [norm_nonneg z]
  refine ⟨z.arg,⟨(Complex.neg_pi_lt_arg z).le,Complex.arg_le_pi z⟩,?_⟩
  have hcos := Complex.norm_mul_cos_arg z
  have hsin := Complex.norm_mul_sin_arg z
  rw [hn] at hcos hsin
  apply Prod.ext <;> dsimp [circularParam]
  · dsimp [z] at hcos
    linarith
  · dsimp [z] at hsin
    linarith
end ClosedSurfaceR4.PhaseGeometry
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold planeModel ∞ M]
public def circularBoundary (p : M) (r : ℝ) : Set M :=
  (coordinateChart p).source ∩ (coordinateChart p) ⁻¹'
    {x | circularRadiusSquared (coordinateChart p p) x = r^2}
public def circularBoundaryParam (p : M) (r : ℝ) (t : ℝ) : M :=
  (coordinateChart p).symm (circularParam (coordinateChart p p) r t)
omit [IsManifold planeModel ∞ M] in
lemma circularBoundaryParam_target (p : M) {r : ℝ}
    (hreg : circularCoordinateRegion p r ⊆ (coordinateChart p).target) (t : ℝ) :
    circularParam (coordinateChart p p) r t ∈ (coordinateChart p).target :=
  hreg (le_of_eq (circularParam_radius _ _ _))
lemma circularBoundaryParam_smooth (p : M) {r : ℝ}
    (hreg : circularCoordinateRegion p r ⊆ (coordinateChart p).target) :
    ContMDiff 𝓘(ℝ) planeModel ∞ (circularBoundaryParam p r) := by
  intro t
  exact (((coordinateChart_symm_smoothOn p) _ (circularBoundaryParam_target p hreg t)).contMDiffAt
    ((coordinateChart p).open_target.mem_nhds (circularBoundaryParam_target p hreg t))).comp t
      ((circularParam_smooth _ r).contMDiff.contMDiffAt)
omit [IsManifold planeModel ∞ M] in
lemma circularBoundary_image (p : M) {r : ℝ} (hr : 0 < r)
    (hreg : circularCoordinateRegion p r ⊆ (coordinateChart p).target) :
    circularBoundary p r = circularBoundaryParam p r '' Icc (-Real.pi) Real.pi := by
  ext x
  constructor
  · rintro ⟨hxs,hx⟩
    obtain ⟨t,ht,he⟩ := circularParam_covers hr hx
    exact ⟨t,ht,by rw [circularBoundaryParam,he,(coordinateChart p).left_inv hxs]⟩
  · rintro ⟨t,ht,rfl⟩
    have htgt := circularBoundaryParam_target p hreg t
    refine ⟨(coordinateChart p).map_target htgt,?_⟩
    change circularRadiusSquared _ ((coordinateChart p) ((coordinateChart p).symm _)) = _
    rw [(coordinateChart p).right_inv htgt,circularParam_radius]
lemma circularBoundary_compact (p : M) {r : ℝ} (hr : 0 < r)
    (hreg : circularCoordinateRegion p r ⊆ (coordinateChart p).target) :
    IsCompact (circularBoundary p r) := by
  rw [circularBoundary_image p hr hreg]
  exact isCompact_Icc.image (circularBoundaryParam_smooth p hreg).continuous
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes
private lemma complex_radius_sq (c x : Base) :
    ‖Complex.equivRealProdCLM.symm x - Complex.equivRealProdCLM.symm c‖^2 =
      circularRadiusSquared c x := by
  rw [← map_sub,Complex.sq_norm]
  simp [Complex.equivRealProdCLM_symm_apply,Complex.normSq_apply,circularRadiusSquared,pow_two]
private lemma circular_region_ball (c : Base) {r : ℝ} (hr : 0 < r) :
    {x | circularRadiusSquared c x < r^2} =
      Complex.equivRealProdCLM.symm ⁻¹' ball (Complex.equivRealProdCLM.symm c) r := by
  ext x
  rw [mem_preimage,mem_ball,dist_eq_norm]
  change circularRadiusSquared c x < r^2 ↔ _
  rw [← complex_radius_sq]
  exact sq_lt_sq₀ (norm_nonneg _) hr.le
private lemma circular_region_closedBall (c : Base) {r : ℝ} (hr : 0 < r) :
    {x | circularRadiusSquared c x ≤ r^2} =
      Complex.equivRealProdCLM.symm ⁻¹' closedBall (Complex.equivRealProdCLM.symm c) r := by
  ext x
  rw [mem_preimage,mem_closedBall,dist_eq_norm]
  change circularRadiusSquared c x ≤ r^2 ↔ _
  rw [← complex_radius_sq]
  exact sq_le_sq₀ (norm_nonneg _) hr.le
lemma closure_circular_region (c : Base) {r : ℝ} (hr : 0 < r) :
    closure {x | circularRadiusSquared c x < r^2} = {x | circularRadiusSquared c x ≤ r^2} := by
  rw [circular_region_ball c hr]
  change closure (Complex.equivRealProdCLM.symm.toHomeomorph ⁻¹' ball
    (Complex.equivRealProdCLM.symm c) r) = _
  rw [← Complex.equivRealProdCLM.symm.toHomeomorph.preimage_closure,closure_ball _ hr.ne']
  exact (circular_region_closedBall c hr).symm
lemma interior_circular_region (c : Base) {r : ℝ} (hr : 0 < r) :
    interior {x | circularRadiusSquared c x ≤ r^2} = {x | circularRadiusSquared c x < r^2} := by
  rw [circular_region_closedBall c hr]
  change interior (Complex.equivRealProdCLM.symm.toHomeomorph ⁻¹' closedBall
    (Complex.equivRealProdCLM.symm c) r) = _
  rw [← Complex.equivRealProdCLM.symm.toHomeomorph.preimage_interior,interior_closedBall _ hr.ne']
  exact (circular_region_ball c hr).symm
end ClosedSurfaceR4.PhaseGeometry
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M]
omit [IsManifold planeModel ∞ M] [T2Space M] in
lemma circularDiskClosure_iff (q : M) {r : ℝ}
    (hreg : circularCoordinateRegion q r ⊆ (coordinateChart q).target) (p : M) :
    p ∈ circularDiskClosure q r ↔ p ∈ (coordinateChart q).source ∧
      circularRadiusSquared (coordinateChart q q) (coordinateChart q p) ≤ r^2 := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨(coordinateChart q).map_target (hreg hx),?_⟩
    rwa [(coordinateChart q).right_inv (hreg hx)]
  · rintro ⟨hp,hx⟩
    exact ⟨coordinateChart q p,hx,(coordinateChart q).left_inv hp⟩
omit [IsManifold planeModel ∞ M] in
lemma circularCoordinateDisk_closure (q : M) {r : ℝ} (hr : 0 < r)
    (hreg : circularCoordinateRegion q r ⊆ (coordinateChart q).target) :
    closure (circularCoordinateDisk q r) = circularDiskClosure q r := by
  let S := {x : SmallModes.Base | circularRadiusSquared (coordinateChart q q) x < r^2}
  have hI : (coordinateChart q).IsImage (circularCoordinateDisk q r) S := by
    intro p hp
    exact ⟨fun hx => ⟨hp,hx⟩,fun hx => hx.2⟩
  have hc : closure (circularCoordinateDisk q r) ⊆ circularDiskClosure q r := by
    apply closure_minimal _ (circularDiskClosure_compact q r hreg).isClosed
    intro p hp
    exact (circularDiskClosure_iff q hreg p).mpr ⟨hp.1,hp.2.le⟩
  apply Subset.antisymm hc
  intro p hp
  obtain ⟨hs,hx⟩ := (circularDiskClosure_iff q hreg p).mp hp
  apply (hI.closure hs).mp
  simpa only [S,closure_circular_region _ hr,mem_ofPred] using hx
omit [IsManifold planeModel ∞ M] [T2Space M] in
lemma circularDiskClosure_interior (q : M) {r : ℝ} (hr : 0 < r)
    (hreg : circularCoordinateRegion q r ⊆ (coordinateChart q).target) :
    interior (circularDiskClosure q r) = circularCoordinateDisk q r := by
  let S := {x : SmallModes.Base | circularRadiusSquared (coordinateChart q q) x ≤ r^2}
  have hI : (coordinateChart q).IsImage (circularDiskClosure q r) S := by
    intro p hp
    exact ⟨fun hx => (circularDiskClosure_iff q hreg p).mpr ⟨hp,hx⟩,
      fun hx => ((circularDiskClosure_iff q hreg p).mp hx).2⟩
  ext p
  constructor
  · intro hp
    have hs := circularDiskClosure_source q r hreg (interior_subset hp)
    have hx := (hI.interior hs).mpr hp
    exact ⟨hs,by simpa only [S,interior_circular_region _ hr,mem_ofPred,mem_preimage] using hx⟩
  · intro hp
    apply (circularCoordinateDisk_open q r).subset_interior_iff.mpr ?_ hp
    exact fun p hp => (circularDiskClosure_iff q hreg p).mpr ⟨hp.1,hp.2.le⟩
omit [IsManifold planeModel ∞ M] in
lemma circularCoordinateDisk_frontier (q : M) {r : ℝ} (hr : 0 < r)
    (hreg : circularCoordinateRegion q r ⊆ (coordinateChart q).target) :
    frontier (circularCoordinateDisk q r) = circularBoundary q r := by
  rw [frontier,circularCoordinateDisk_closure q hr hreg,
    (circularCoordinateDisk_open q r).interior_eq]
  ext p
  simp only [Set.mem_sdiff,circularDiskClosure_iff q hreg p,circularCoordinateDisk,circularBoundary,
    mem_inter_iff,mem_preimage,mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hp,hle⟩,hn⟩
    exact ⟨hp,le_antisymm hle (not_lt.mp (fun hlt => hn ⟨hp,hlt⟩))⟩
  · rintro ⟨hp,he⟩
    exact ⟨⟨hp,he.le⟩,fun hlt => (lt_irrefl _ (he ▸ hlt.2))⟩
omit [IsManifold planeModel ∞ M] in
lemma circularCoordinateDisk_regular (q : M) {r : ℝ} (hr : 0 < r)
    (hreg : circularCoordinateRegion q r ⊆ (coordinateChart q).target) :
    interior (closure (circularCoordinateDisk q r)) = circularCoordinateDisk q r := by
  rw [circularCoordinateDisk_closure q hr hreg,circularDiskClosure_interior q hr hreg]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped Topology
namespace ClosedSurfaceR4
open SmallModes
variable {M : Type*} [TopologicalSpace M]
lemma compact_phase_disk_geometry (E : OpenPartialHomeomorph M Base)
    {D : Set M} (hD : IsOpen D) (hK : IsCompact (closure D))
    (hS : closure D ⊆ E.source) :
    IsOpen (E '' D) ∧ closure (E '' D) = E '' closure D ∧
      frontier (E '' D) = E '' frontier D ∧ IsCompact (closure (E '' D)) := by
  have hSD : D ⊆ E.source := subset_trans subset_closure hS
  have hI : E.IsImage D (E '' D) := by
    intro p hp
    constructor
    · rintro ⟨q,hq,he⟩
      have hqp := E.injOn (hSD hq) hp he
      exact hqp ▸ hq
    · exact fun hpD => ⟨p,hpD,rfl⟩
  have hIE : E.target ∩ E '' D = E '' D := inter_eq_right.mpr (by
    rintro _ ⟨p,hp,rfl⟩
    exact E.map_source (hSD hp))
  have hO : IsOpen (E '' D) := by
    rw [← hIE]
    exact hI.isOpen_iff.mp (E.open_source.inter hD)
  have hC : IsCompact (E '' closure D) := hK.image_of_continuousOn (E.continuousOn.mono hS)
  have hc : closure (E '' D) = E '' closure D := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono subset_closure) hC.isClosed
    · rintro _ ⟨p,hp,rfl⟩
      exact (hI.closure (hS hp)).mpr hp
  have hf : frontier (E '' D) = E '' frontier D := by
    rw [frontier,hO.interior_eq,hc,frontier,hD.interior_eq]
    ext y
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,hn⟩
      exact ⟨p,⟨hp,fun hpD => hn ⟨p,hpD,rfl⟩⟩,rfl⟩
    · rintro ⟨p,⟨hp,hn⟩,rfl⟩
      refine ⟨⟨p,hp,rfl⟩,?_⟩
      rintro ⟨q,hq,he⟩
      have hqp := E.injOn (hSD hq) (hS hp) he
      exact hn (hqp ▸ hq)
  exact ⟨hO,hc,hf,hc ▸ hC⟩
lemma compact_phase_boundary_neighborhood {D Ω G : Set Base}
    (hD : IsOpen D) (hK : IsCompact (closure D))
    (hΩ : IsOpen Ω) (hDΩ : closure D ⊆ Ω)
    (hG : IsOpen G) (hDG : frontier D ⊆ G) :
    ∃ V : Set Base, IsOpen V ∧ IsCompact (closure V) ∧ closure D ⊆ V ∧
      closure V ⊆ Ω ∧ closure V \ D ⊆ G := by
  have hcover : closure D ⊆ Ω ∩ (D ∪ G) := by
    intro p hp
    refine ⟨hDΩ hp,?_⟩
    by_cases hi : p ∈ D
    · exact Or.inl hi
    · exact Or.inr (hDG ⟨hp,by simpa only [hD.interior_eq] using hi⟩)
  obtain ⟨V,hV,hKV,hVG⟩ := hK.exists_isOpen_closure_subset
    ((hΩ.inter (hD.union hG)).mem_nhdsSet.mpr hcover)
  obtain ⟨B,hB,hKB,hBc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  let W := V ∩ B
  have hWV : closure W ⊆ closure V := closure_mono inter_subset_left
  have hWB : closure W ⊆ closure B := closure_mono inter_subset_right
  refine ⟨W,hV.inter hB,hBc.of_isClosed_subset isClosed_closure hWB,
    fun p hp => ⟨hKV hp,hKB hp⟩,fun p hp => (hVG (hWV hp)).1,?_⟩
  intro p hp
  exact (hVG (hWV hp.1)).2.resolve_left hp.2
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4
open SurfaceJetCoordinates SmallModes RealModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
namespace PreferredNormal
variable {F : M → Space} (n : PreferredNormal F)
omit [IsManifold planeModel ∞ M] in
lemma pullback_normal_at (hF : ContMDiff planeModel spaceModel ∞ F)
    {u : Base → M} {x : Base} (hu : ContMDiffAt 𝓘(ℝ,Base) planeModel ∞ u x) (v : Base) :
    coordDeriv v (spaceCoordinates ∘ F ∘ u) x ⬝ᵥ spaceCoordinates (n.vector (u x)) = 0 := by
  have hF' : ContMDiff planeModel 𝓘(ℝ,NormalFrame.Vec) ∞ (spaceCoordinates ∘ F) :=
    spaceCoordinates.contDiff.contMDiff.comp hF
  change fderiv ℝ ((spaceCoordinates ∘ F) ∘ u) x v ⬝ᵥ _ = 0
  rw [← mfderiv_eq_fderiv,mfderiv_comp x (hF'.mdifferentiable (by simp)).mdifferentiableAt
    (hu.mdifferentiableAt (by simp))]
  rw [mfderiv_comp (u x)
    ((spaceCoordinates.contDiff (n := (∞ : ℕ∞ω))).contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (hF.mdifferentiable (by simp)).mdifferentiableAt,
    mfderiv_eq_fderiv,spaceCoordinates.fderiv]
  let vx : TangentSpace 𝓘(ℝ,Base) x := v
  let w : TangentSpace planeModel (u x) := mfderiv 𝓘(ℝ,Base) planeModel u x vx
  change spaceCoordinates (mfderiv planeModel spaceModel F (u x) w) ⬝ᵥ
    spaceCoordinates (n.vector (u x)) = 0
  exact (spaceCoordinates_dot _ _).trans (n.normal _ w)
public def inPhase (q : M) (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base) :
    Base → NormalFrame.Vec := spaceCoordinates ∘ n.vector ∘ (surfacePhaseChart q e).symm
lemma inPhase_smooth (q : M) (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (hi : ContDiff ℝ ∞ e.symm) :
    ContDiffOn ℝ ∞ (n.inPhase q e) (surfacePhaseChart q e).target :=
  (spaceCoordinates.contDiff.contMDiff.comp n.smooth |>.comp_contMDiffOn
    (surfacePhaseChart_symm_smooth q e hi)).contDiffOn
omit [IsManifold planeModel ∞ M] in
lemma inPhase_unit (q : M) (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (x : Base) : n.inPhase q e x ⬝ᵥ n.inPhase q e x = 1 := by
  change spaceCoordinates (n.vector _) ⬝ᵥ spaceCoordinates (n.vector _) = 1
  rw [spaceCoordinates_dot,real_inner_self_eq_norm_sq,n.unit]
  norm_num
lemma inPhase_normal (hF : ContMDiff planeModel spaceModel ∞ F)
    (q : M) (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (hi : ContDiff ℝ ∞ e.symm) {x : Base} (hx : x ∈ (surfacePhaseChart q e).target)
    (v : Base) : coordDeriv v (surfacePhaseMap q e F) x ⬝ᵥ n.inPhase q e x = 0 := by
  exact n.pullback_normal_at hF
    ((surfacePhaseChart_symm_smooth q e hi x hx).contMDiffAt
      ((surfacePhaseChart q e).open_target.mem_nhds hx)) v
end PreferredNormal
namespace FiniteOrderSmoothing.SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma preferred_normal_in_phase (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (n : PreferredNormal F)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (hi : ContDiff ℝ ∞ e.symm) {x : Base} (hx : x ∈ (surfacePhaseChart (i : M) e).target)
    (hw : A.weight i ((surfacePhaseChart (i : M) e).symm x) ≠ 0) (v : Base) :
    coordDeriv v (A.phaseRealChartMap i e.symm F) x ⬝ᵥ n.inPhase (i : M) e x = 0 := by
  have he := A.phaseRealChartMap_surface_germ i e F hx hw
  rw [coordDeriv,he.fderiv_eq]
  exact n.inPhase_normal hF (i : M) e hi hx v
end FiniteOrderSmoothing.SmoothingAtlas
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates SmallModes RealModes VelocityFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace PhaseBoundaryCurve
variable {B : SmoothingAtlas M} (c : PhaseBoundaryCurve B)
lemma frontier_avoidance {D : Set M} (hD : IsOpen D)
    (hDs : closure D ⊆ (surfacePhaseChart (c.index : M) c.phase).source)
    (hfront : c.carrier = frontier D)
    {F : M → Space} (n : PreferredNormal F)
    (hold : ∀ p ∈ c.carrier, c.second F p ≠ 0 ∧
      spaceCoordinates (n.vector p) ≠ -normalize (c.second F p)) :
    ∀ x ∈ frontier ((surfacePhaseChart (c.index : M) c.phase) '' D),
      realSecondForm (B.phaseRealChartMap c.index c.phase.symm F) dy dy x ≠ 0 ∧
      normalize (realSecondForm (B.phaseRealChartMap c.index c.phase.symm F) dy dy x) ≠
        -n.inPhase (c.index : M) c.phase x := by
  let E := surfacePhaseChart (c.index : M) c.phase
  have hK : IsCompact (closure D) := isClosed_closure.isCompact
  have h := compact_phase_disk_geometry E hD hK hDs
  intro x hx
  rw [h.2.2.1] at hx
  obtain ⟨p,hp,rfl⟩ := hx
  have hpc : p ∈ c.carrier := hfront.symm ▸ hp
  have hsec : c.second F p = realSecondForm (B.phaseRealChartMap c.index c.phase.symm F)
      dy dy (E p) := c.second_eq F hpc
  have hn : n.inPhase (c.index : M) c.phase (E p) = spaceCoordinates (n.vector p) := by
    change spaceCoordinates (n.vector (E.symm (E p))) = _
    rw [E.left_inv (hDs (frontier_subset_closure hp))]
  rw [← hsec,hn]
  refine ⟨(hold p hpc).1,?_⟩
  intro he
  apply (hold p hpc).2
  rw [he,neg_neg]
end PhaseBoundaryCurve
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates SmallModes RealModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
namespace SmoothingAtlas
variable (B : SmoothingAtlas M)
theorem phase_metric_region (j : B.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    {K : Set M} (hKs : K ⊆ (surfacePhaseChart (j : M) e).source)
    (hactive : ∀ p ∈ K, B.weight j p ≠ 0) {r : ℝ}
    (hsmall : ∀ p ∈ K, ‖coordinateChart (j : M) p-coordinateChart (j : M) (j : M)‖ < r) :
    ∃ Ω : Set Base, IsOpen Ω ∧ (surfacePhaseChart (j : M) e) '' K ⊆ Ω ∧
      Ω ⊆ (surfacePhaseChart (j : M) e).target ∧
      ∀ x ∈ Ω, B.weight j ((surfacePhaseChart (j : M) e).symm x) ≠ 0 ∧
        ‖coordinateChart (j : M) ((surfacePhaseChart (j : M) e).symm x)-
          coordinateChart (j : M) (j : M)‖ < r := by
  let E := surfacePhaseChart (j : M) e
  let P := {p : M | B.weight j p ≠ 0} ∩
    ((coordinateChart (j : M)).source ∩ (coordinateChart (j : M)) ⁻¹'
      Metric.ball (coordinateChart (j : M) (j : M)) r)
  have hP : IsOpen P := (isOpen_ne.preimage (B.weight_smooth j).continuous).inter
    ((coordinateChart (j : M)).isOpen_inter_preimage Metric.isOpen_ball)
  let W := E.source ∩ P
  have hW : IsOpen W := E.open_source.inter hP
  let Ω := E '' W
  refine ⟨Ω,E.isOpen_image_of_subset_source hW inter_subset_left,?_,?_,?_⟩
  · rintro x ⟨p,hp,rfl⟩
    refine ⟨p,⟨hKs hp,hactive p hp,?_,?_⟩,rfl⟩
    · have hs : p ∈ (chart (j : M)).source := (hKs hp).1
      simpa only [coordinateChart_source,chart_source] using hs
    · simpa only [Set.mem_preimage,Metric.mem_ball,dist_eq_norm] using hsmall p hp
  · rintro x ⟨p,hp,rfl⟩
    exact E.map_source hp.1
  · rintro x ⟨p,hp,rfl⟩
    rw [E.left_inv hp.1]
    exact ⟨hp.2.1,by simpa only [Set.mem_preimage,Metric.mem_ball,dist_eq_norm] using hp.2.2.2⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates SmallModes RealModes PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (B : SmoothingAtlas M)
public def circularPhaseBoundaryCurve (i : B.centers) {r r₀ : ℝ} (hr : 0 < r)
    (hsmall : r^2 < r₀^2)
    (hpos : ∀ p, 0 < B.weight i p ↔ p ∈ circularCoordinateDisk (i : M) r₀)
    (hreg : circularCoordinateRegion (i : M) r ⊆ (coordinateChart (i : M)).target)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    (hcover : ∀ x ∈ circularCoordinateRegion (i : M) r, baseEquiv.symm x ∈ e.source) :
    PhaseBoundaryCurve B where
  index := i
  phase := e
  smooth := he
  inverse_smooth := hi
  carrier := circularBoundary (i : M) r
  compact := circularBoundary_compact (i : M) hr hreg
  source := by
    intro p hp
    refine ⟨?_,?_⟩
    · change p ∈ (chart (i : M)).source
      rw [chart_source]
      simpa only [coordinateChart_source] using hp.1
    · have hx := hcover (coordinateChart (i : M) p) hp.2.le
      change baseEquiv.symm (baseEquiv (chart (i : M) p)) ∈ e.source at hx
      change chart (i : M) p ∈ e.source
      simpa only [baseEquiv.symm_apply_apply] using hx
  active := by
    intro p hp
    apply ne_of_gt ((hpos p).mpr ?_)
    exact ⟨hp.1,hp.2.trans_lt hsmall⟩
omit [CompactSpace M] in
@[simp] lemma circularPhaseBoundaryCurve_carrier (i : B.centers) {r r₀ : ℝ} (hr : 0 < r)
    (hsmall : r^2 < r₀^2)
    (hpos : ∀ p, 0 < B.weight i p ↔ p ∈ circularCoordinateDisk (i : M) r₀)
    (hreg : circularCoordinateRegion (i : M) r ⊆ (coordinateChart (i : M)).target)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    (hcover : ∀ x ∈ circularCoordinateRegion (i : M) r, baseEquiv.symm x ∈ e.source) :
    (B.circularPhaseBoundaryCurve i hr hsmall hpos hreg e he hi hcover).carrier =
      circularBoundary (i : M) r := rfl
omit [CompactSpace M] in
lemma circular_closed_disk_phase_source [T2Space M]
    (i : B.centers) {r : ℝ} (hr : 0 < r)
    (hreg : circularCoordinateRegion (i : M) r ⊆ (coordinateChart (i : M)).target)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (hcover : ∀ x ∈ circularCoordinateRegion (i : M) r, baseEquiv.symm x ∈ e.source) :
    closure (circularCoordinateDisk (i : M) r) ⊆ (surfacePhaseChart (i : M) e).source := by
  rw [circularCoordinateDisk_closure (i : M) hr hreg]
  intro p hp
  obtain ⟨hs,hx⟩ := (circularDiskClosure_iff (i : M) hreg p).mp hp
  refine ⟨?_,?_⟩
  · change p ∈ (chart (i : M)).source
    rw [chart_source]
    simpa only [coordinateChart_source] using hs
  · have h := hcover (coordinateChart (i : M) p) hx
    change baseEquiv.symm (baseEquiv (chart (i : M) p)) ∈ e.source at h
    change chart (i : M) p ∈ e.source
    simpa only [baseEquiv.symm_apply_apply] using h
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
  [IsManifold planeModel ∞ M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma vectorChartRead_germ (i : A.centers) (F : M → Space) {p : M}
    (hp : p ∈ tsupport (A.weight i))
    (ho : A.outer i =ᶠ[𝓝 p] (fun _ => (1 : ℝ))) :
    A.vectorChartRead i F =ᶠ[𝓝 (chart (i : M) p)] F ∘ (chart (i : M)).symm := by
  have hps := A.weight_support i hp
  have hpt := (chart (i : M)).map_source hps
  have ht : Tendsto (chart (i : M)).symm (𝓝 (chart (i : M) p)) (𝓝 p) := by
    have hc := ((chart (i : M)).continuousOn_symm _ hpt).continuousAt
      ((chart (i : M)).open_target.mem_nhds hpt)
    simpa only [(chart (i : M)).left_inv hps] using hc.tendsto
  filter_upwards [(chart (i : M)).open_target.mem_nhds hpt,ho.comp_tendsto ht] with y hy he
  change localize (i : M) (A.outer i) F y = _
  rw [localize,indicator_of_mem hy]
  simp only [Function.comp_apply] at he ⊢
  rw [he,one_pow,one_smul]
lemma localized_vectorChartRead_germ (i : A.centers) (F : M → Space) {p : M}
    (hp : p ∈ tsupport (A.weight i))
    (ho : A.outer i =ᶠ[𝓝 p] (fun _ => (1 : ℝ))) :
    localize (i : M) (A.weight i) F =ᶠ[𝓝 (chart (i : M) p)]
      (fun y => (A.chartWeight i y)^2 • A.vectorChartRead i F y) := by
  have hr := A.vectorChartRead_germ i F hp ho
  filter_upwards [(chart (i : M)).open_target.mem_nhds
    ((chart (i : M)).map_source (A.weight_support i hp)),hr] with y hy he
  simp only [localize,chartWeight,indicator_of_mem hy]
  rw [he]
  rfl
lemma vectorChartRead_normalize_germ (i : A.centers) (F : M → Space) {p : M}
    (hp : p ∈ tsupport (A.weight i))
    (ho : A.outer i =ᶠ[𝓝 p] (fun _ => (1 : ℝ))) :
    A.vectorChartRead i (SphericalJets.radialNormalize ∘ F) =ᶠ[𝓝 (chart (i : M) p)]
      SphericalJets.radialNormalize ∘ A.vectorChartRead i F := by
  have h₁ := A.vectorChartRead_germ i (SphericalJets.radialNormalize ∘ F) hp ho
  have h₂ := A.vectorChartRead_germ i F hp ho
  filter_upwards [h₁,h₂] with y h₁ h₂
  simp only [Function.comp_apply] at h₁ h₂ ⊢
  rw [h₁,h₂]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold Bundle
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial PhaseMean
local instance metricReadGermFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance metricReadGermFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance metricReadGermDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance metricReadGermDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance metricReadGermSectionNormed (p : M) :
    NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance metricReadGermSectionSpace (p : M) :
    NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma tensorPlaneRead_metric_outer_one (g : SmoothMetric M) (i : A.centers)
    {p : M} (hp : p ∈ (chart (i : M)).source) (ho : A.outer i p = 1) :
    A.tensorPlaneRead i g.inner (coordinateChart (i : M) p) =
      coordinateMetric g (i : M) (coordinateChart (i : M) p) := by
  change A.tensorChartRead i g.inner
    (planeCoordinateIsometry.symm (planeCoordinateIsometry (chart (i : M) p))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  have hread : A.tensorChartRead i g.inner (chart (i : M) p) =
      fiberToThree (A.bundleComponent A.tensorTriv i g.inner p) := by
    change fiberToThree (localize (i : M) (A.outer i)
      (A.bundleComponent A.tensorTriv i g.inner) (chart (i : M) p)) = _
    rw [localize_chart _ _ _ hp,ho]
    simp only [one_pow,one_smul]
  rw [hread]
  ext k
  rw [fiberToThree_apply,A.tensorComponent_metric g i hp]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  fin_cases k <;> simp [evaluate,firstDirection,secondDirection,SmallModes.dx,SmallModes.dy]
lemma tensorPlaneRead_metric_germ (g : SmoothMetric M) (i : A.centers)
    {p : M} (hp : p ∈ (chart (i : M)).source)
    (ho : A.outer i =ᶠ[𝓝 p] (fun _ => (1 : ℝ))) :
    A.tensorPlaneRead i g.inner =ᶠ[𝓝 (coordinateChart (i : M) p)] coordinateMetric g (i : M) := by
  let e := coordinateChart (i : M)
  have hps : p ∈ e.source := by simpa only [e,coordinateChart_source,chart_source] using hp
  have hpt := e.map_source hps
  have ht : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
    have hc := (e.continuousOn_symm _ hpt).continuousAt (e.open_target.mem_nhds hpt)
    simpa only [e.left_inv hps] using hc.tendsto
  filter_upwards [e.open_target.mem_nhds hpt,ho.comp_tendsto ht] with y hy hoy
  have hq : e.symm y ∈ (chart (i : M)).source := by
    simpa only [e,coordinateChart_source,chart_source] using e.map_target hy
  have he := A.tensorPlaneRead_metric_outer_one g i hq hoy
  change A.tensorPlaneRead i g.inner (e (e.symm y)) = coordinateMetric g (i : M) (e (e.symm y)) at he
  simpa only [e.right_inv hy] using he
lemma tensorPlaneRead_metric_firstJet (g : SmoothMetric M) (i : A.centers)
    {p : M} (hp : p ∈ (chart (i : M)).source)
    (ho : A.outer i =ᶠ[𝓝 p] (fun _ => (1 : ℝ))) :
    (A.tensorPlaneRead i g.inner (coordinateChart (i : M) p),
      fderiv ℝ (A.tensorPlaneRead i g.inner) (coordinateChart (i : M) p)) =
    (coordinateMetric g (i : M) (coordinateChart (i : M) p),
      fderiv ℝ (coordinateMetric g (i : M)) (coordinateChart (i : M) p)) := by
  have he := A.tensorPlaneRead_metric_germ g i hp ho
  exact Prod.ext he.eq_of_nhds he.fderiv_eq
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.JetPolynomial
public def realPhaseChart (e : OpenPartialHomeomorph Base Base) :
    OpenPartialHomeomorph SmallModes.Base SmallModes.Base :=
  (planeCoordinateIsometry.symm.toHomeomorph.transOpenPartialHomeomorph e).transHomeomorph
    planeCoordinateIsometry.toHomeomorph
lemma realPhaseChart_apply (e : OpenPartialHomeomorph Base Base) (x : SmallModes.Base) :
    realPhaseChart e x = planeCoordinateIsometry (e (planeCoordinateIsometry.symm x)) := rfl
lemma realPhaseChart_symm_apply (e : OpenPartialHomeomorph Base Base) (x : SmallModes.Base) :
    (realPhaseChart e).symm x = planeCoordinateIsometry (e.symm (planeCoordinateIsometry.symm x)) := rfl
lemma realPhaseChart_source (e : OpenPartialHomeomorph Base Base) :
    (realPhaseChart e).source = planeCoordinateIsometry.symm ⁻¹' e.source := rfl
lemma realPhaseChart_target (e : OpenPartialHomeomorph Base Base) :
    (realPhaseChart e).target = planeCoordinateIsometry.symm ⁻¹' e.target := rfl
lemma realPhaseChart_smooth (e : OpenPartialHomeomorph Base Base) (he : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ (realPhaseChart e) :=
  planeCoordinateIsometry.contDiff.comp (he.comp planeCoordinateIsometry.symm.contDiff)
lemma realPhaseChart_symm_smooth (e : OpenPartialHomeomorph Base Base) (hi : ContDiff ℝ ∞ e.symm) :
    ContDiff ℝ ∞ (realPhaseChart e).symm :=
  planeCoordinateIsometry.contDiff.comp (hi.comp planeCoordinateIsometry.symm.contDiff)
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Matrix Topology
namespace ClosedSurfaceR4.RealModes
open SmallModes NormalFrame PhaseGeometry
lemma induced_connection_slots {F : RField 4} (hF : ContDiff ℝ ∞ F) (p : Base)
    (i : Fin 3) :
    metricConnectionAt (inducedCoordinateMetric F p,fderiv ℝ (inducedCoordinateMetric F) p) i =
      let X := coordDeriv dx F p
      let Y := coordDeriv dy F p
      let C := (![coordDeriv dx (coordDeriv dx F) p,
        coordDeriv dx (coordDeriv dy F) p,coordDeriv dy (coordDeriv dy F) p] : Fin 3 → RVec 4) i
      (((Y ⬝ᵥ Y)*(X ⬝ᵥ C)-(X ⬝ᵥ Y)*(Y ⬝ᵥ C))/gramDet X Y,
       ((X ⬝ᵥ X)*(Y ⬝ᵥ C)-(X ⬝ᵥ Y)*(X ⬝ᵥ C))/gramDet X Y) := by
  have hcomm := real_second_coordDeriv_comm hF p dy dx
  fin_cases i <;>
    simp only [metricConnectionAt, metricJetDet, Matrix.cons_val_zero', Matrix.cons_val_succ']
  all_goals
    simp only [inducedCoordinateMetric_derivative hF]
    simp only [inducedCoordinateMetric, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    simp only [realMetric_partial hF, hcomm]
    simp only [realMetric, NormalFrame.gramDet, dotProduct_comm]
    congr 1 <;> congr 1 <;> ring
lemma second_connection_decomposition {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (p v w : Base) :
    let Gamma := metricConnectionAt (inducedCoordinateMetric F p,fderiv ℝ (inducedCoordinateMetric F) p)
    coordDeriv v (coordDeriv w F) p =
      fderiv ℝ F p (connectionContract Gamma v w) + realSecondForm F v w p := by
  dsimp only
  have hb (i : Fin 3) :
      (![coordDeriv dx (coordDeriv dx F) p,coordDeriv dx (coordDeriv dy F) p,
        coordDeriv dy (coordDeriv dy F) p] : Fin 3 → RVec 4) i =
      fderiv ℝ F p
        (metricConnectionAt (inducedCoordinateMetric F p,fderiv ℝ (inducedCoordinateMetric F) p) i) +
      realSecondTensor F p i := by
    rw [induced_connection_slots hF p i]
    change _ = coordDeriv _ F p + _
    conv_rhs => lhs; rw [coordDeriv_eq_basis]
    fin_cases i <;> simp only [realSecondTensor,Matrix.cons_val_zero',Matrix.cons_val_succ',
      realSecondForm,realNormalPart] <;> abel
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  change coordDeriv dx (coordDeriv dx F) p = _ at h0
  change coordDeriv dx (coordDeriv dy F) p = _ at h1
  change coordDeriv dy (coordDeriv dy F) p = _ at h2
  rw [second_coordDeriv_bilinear hF,h0,h1,h2,connectionContract,map_add,map_add,
    map_smul,map_smul,map_smul,realSecondForm_bilinear hF]
  simp only [realSecondTensor]
  module
lemma scalar_second_coordDeriv_comp {phi : Base → ℝ} {f : Base → Base}
    (hphi : ContDiff ℝ ∞ phi) (hf : ContDiff ℝ ∞ f) (v w p : Base) :
    coordDeriv v (coordDeriv w (phi ∘ f)) p =
      coordDeriv (fderiv ℝ f p v) (coordDeriv (fderiv ℝ f p w) phi) (f p) +
      fderiv ℝ phi (f p) (coordDeriv v (coordDeriv w f) p) := by
  have hDF : ContDiff ℝ ∞ (fderiv ℝ phi) := hphi.fderiv_right (m := ∞) (by simp)
  have hD1 := ((hDF.differentiable (by simp)) (f p)).hasFDerivAt.comp p
    ((hf.differentiable (by simp)) p).hasFDerivAt
  have hD2 := (((hf.fderiv_right (m := ∞) (by simp)).clm_apply
      (show ContDiff ℝ ∞ (fun _ : Base => w) from contDiff_const)).differentiable
    (by simp) p).hasFDerivAt
  have hp := hD1.clm_apply hD2
  have he : (fun q => (fderiv ℝ phi ∘ f) q (coordDeriv w f q)) = coordDeriv w (phi ∘ f) := by
    funext q
    simp only [coordDeriv,fderiv_comp q (hphi.differentiable (by simp) _) (hf.differentiable (by simp) _),
      ContinuousLinearMap.comp_apply,Function.comp_apply]
  change HasFDerivAt (fun q => (fderiv ℝ phi ∘ f) q (coordDeriv w f q)) _ p at hp
  rw [he] at hp
  have heval := congrArg (fun L => L v) hp.fderiv
  have hsecond := (((hDF.differentiable (by simp)) (f p)).hasFDerivAt.clm_apply
    (hasFDerivAt_const (fderiv ℝ f p w) (f p))).fderiv
  change fderiv ℝ (fun q => fderiv ℝ phi q (fderiv ℝ f p w)) (f p) = _ at hsecond
  change fderiv ℝ (coordDeriv (fderiv ℝ f p w) phi) (f p) = _ at hsecond
  change fderiv ℝ (coordDeriv w (phi ∘ f)) p v =
    fderiv ℝ (coordDeriv (fderiv ℝ f p w) phi) (f p) (fderiv ℝ f p v) +
    fderiv ℝ phi (f p) (fderiv ℝ (fun x => fderiv ℝ f x w) p v)
  rw [hsecond]
  simpa only [coordDeriv,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    zero_apply,map_zero,zero_add,add_zero,Function.comp_apply,add_comm] using heval
lemma phase_chart_connection_identity {F : RField 4} {f : Base → Base}
    (hF : ContDiff ℝ ∞ F) (hf : ContDiff ℝ ∞ f) (p : Base)
    (hImm : Function.Injective (fderiv ℝ F (f p)))
    (hdet : coordDet (fderiv ℝ f p) ≠ 0) :
    let oldGamma := metricConnectionAt (inducedCoordinateMetric F (f p),
      fderiv ℝ (inducedCoordinateMetric F) (f p))
    let newGamma := metricConnectionAt (inducedCoordinateMetric (F ∘ f) p,
      fderiv ℝ (inducedCoordinateMetric (F ∘ f)) p) 2
    fderiv ℝ f p newGamma = coordDeriv dy (coordDeriv dy f) p +
      connectionContract oldGamma (fderiv ℝ f p dy) (fderiv ℝ f p dy) := by
  dsimp only
  apply hImm
  have hD := gramDet_ne_zero_of_injective _ hImm
  have hs := second_coordDeriv_comp_smooth hF hf dy dy p
  rw [second_connection_decomposition hF] at hs
  have hn := second_connection_decomposition (hF.comp hf) p dy dy
  simp only [connectionContract,dy,zero_mul,one_mul,mul_zero,add_zero,zero_add,
    zero_smul,one_smul] at hn
  change coordDeriv dy (coordDeriv dy (F ∘ f)) p =
    fderiv ℝ (F ∘ f) p
      (metricConnectionAt (inducedCoordinateMetric (F ∘ f) p,
        fderiv ℝ (inducedCoordinateMetric (F ∘ f)) p) 2) +
      realSecondForm (F ∘ f) dy dy p at hn
  rw [realSecondForm_comp_smooth hF hf dy dy p hD hdet] at hn
  have he := hn.symm.trans hs
  rw [fderiv_comp p (hF.differentiable (by simp) _) (hf.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply] at he
  rw [map_add]
  apply add_right_cancel (b := realSecondForm F (fderiv ℝ f p dy) (fderiv ℝ f p dy) (f p))
  exact he.trans (by abel)
lemma phase_chart_hessian_dy {F : RField 4} {phi : Base → ℝ} {f : Base → Base}
    (hF : ContDiff ℝ ∞ F) (hphi : ContDiff ℝ ∞ phi) (hf : ContDiff ℝ ∞ f)
    (p : Base) (hphase : phi ∘ f =ᶠ[𝓝 p] Prod.fst)
    (hImm : Function.Injective (fderiv ℝ F (f p)))
    (hdet : coordDet (fderiv ℝ f p) ≠ 0) :
    coordinateMetricHessian (inducedCoordinateMetric (F ∘ f)) Prod.fst p dy dy =
      coordinateMetricHessian (inducedCoordinateMetric F) phi (f p)
        (fderiv ℝ f p dy) (fderiv ℝ f p dy) := by
  let a := fderiv ℝ f p dy
  let oldGamma := metricConnectionAt (inducedCoordinateMetric F (f p),
      fderiv ℝ (inducedCoordinateMetric F) (f p))
  let newGamma := metricConnectionAt (inducedCoordinateMetric (F ∘ f) p,
      fderiv ℝ (inducedCoordinateMetric (F ∘ f)) p) 2
  have hd : (fderiv ℝ phi (f p)).comp (fderiv ℝ f p) = ContinuousLinearMap.fst ℝ ℝ ℝ := by
    rw [← fderiv_comp p (hphi.differentiable (by simp) _) (hf.differentiable (by simp) _),
      hphase.fderiv_eq,fderiv_fst]
  have hs : coordDeriv dy (coordDeriv dy (phi ∘ f)) p = 0 := by
    have he : coordDeriv dy (phi ∘ f) =ᶠ[𝓝 p] coordDeriv dy Prod.fst := by
      filter_upwards [hphase.eventuallyEq_nhds] with x hx
      exact congrArg (fun L : Base →L[ℝ] ℝ => L dy) hx.fderiv_eq
    rw [coordDeriv,he.fderiv_eq]
    change coordDeriv dy (coordDeriv dy Prod.fst) p = 0
    have he : coordDeriv dy (Prod.fst : Base → ℝ) = fun _ => 0 := by
      funext q
      simp [coordDeriv,fderiv_fst,dy]
    rw [he]
    simp [coordDeriv]
  rw [scalar_second_coordDeriv_comp hphi hf] at hs
  have hc := phase_chart_connection_identity hF hf p hImm hdet
  change fderiv ℝ f p newGamma = _ + connectionContract oldGamma a a at hc
  have hp := congrArg (fderiv ℝ phi (f p)) hc
  rw [map_add] at hp
  have hn : fderiv ℝ phi (f p) (fderiv ℝ f p newGamma) = newGamma.1 := by
    change ((fderiv ℝ phi (f p)).comp (fderiv ℝ f p)) newGamma = _
    rw [hd]
    rfl
  rw [hn] at hp
  rw [coordinateMetricHessian_fst_dy,coordinateMetricHessian,
    phaseLinear_phaseDerivative]
  change -newGamma.1 = coordDeriv a (coordDeriv a phi) (f p) -
    fderiv ℝ phi (f p) (connectionContract oldGamma a a)
  change coordDeriv a (coordDeriv a phi) (f p) + _ = 0 at hs
  linarith
theorem negative_acceleration_in_phase_chart {F : RField 4} {phi : Base → ℝ}
    (hF : ContDiff ℝ ∞ F) (hphi : ContDiff ℝ ∞ phi)
    (e : OpenPartialHomeomorph Base Base) (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    (hphase : ∀ x, (e x).1 = phi x)
    (hImm : ∀ x ∈ e.source, Function.Injective (fderiv ℝ F x))
    (hHess : ∀ x ∈ e.source, ∀ v : Base, v ≠ 0 →
      0 < coordinateMetricHessian (inducedCoordinateMetric F) phi x v v)
    {p : Base} (hp : p ∈ e.target) :
    ∃ mu nu : ℝ, mu < 0 ∧ coordDeriv dy (coordDeriv dy (F ∘ e.symm)) p =
      mu • coordDeriv dx (F ∘ e.symm) p + nu • coordDeriv dy (F ∘ e.symm) p +
        realSecondForm (F ∘ e.symm) dy dy p := by
  have hcomp : phi ∘ e.symm =ᶠ[𝓝 p] Prod.fst := by
    filter_upwards [e.open_target.mem_nhds hp] with x hx
    change phi (e.symm x) = x.1
    rw [← hphase,e.right_inv hx]
  have hdet : coordDet (fderiv ℝ e.symm p) ≠ 0 :=
    coordDet_fderiv_ne_zero_of_local_inverse e.open_target e.open_source
      hi.contDiffOn he.contDiffOn (fun _ hx => e.map_target hx) (fun x hx => e.right_inv hx) hp
  apply negative_acceleration_of_positive_hessian (hF.comp hi) p
  rw [phase_chart_hessian_dy hF hphi hi p hcomp (hImm _ (e.map_target hp)) hdet]
  apply hHess _ (e.map_target hp)
  intro hz
  have hzero := inverse_chart_derivative_injective e he hi hp
    (hz.trans (map_zero (fderiv ℝ e.symm p)).symm)
  have hy : (dy : Base) ≠ 0 := by simp [dy]
  exact hy hzero
end ClosedSurfaceR4.RealModes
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
public def realChartMap (i : A.centers) (F : M → Space) : RField 4 :=
  A.jetChartMap i F ∘ baseEquiv.symm
lemma realChartMap_smooth (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) :
    ContDiff ℝ ∞ (A.realChartMap i F) :=
  (A.jetChartMap_smooth i hF).comp baseEquiv.symm.contDiff
lemma realChartMap_profile (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (z : ℝ) (p : JetPolynomial.Base) :
    boundaryProfileMap (SurfaceVelocityFamily.Loop.primitiveJetProfile (A.vectorChartRead i F) z p) =
      realBoundaryProfile (A.realChartMap i F) z (baseEquiv p) := by
  have he : (fun q => JetVelocityCoordinates.toEuclidean (A.realChartMap i F (baseEquiv q))) =
      A.vectorChartRead i F := by
    funext q
    change spaceCoordinates.symm
      (A.jetChartMap i F (baseEquiv.symm (baseEquiv q))) = A.vectorChartRead i F q
    rw [baseEquiv.symm_apply_apply]
    exact spaceCoordinates.symm_apply_apply _
  simpa only [he] using boundaryProfileMap_chart (A.realChartMap_smooth i hF) z p
lemma realChartMap_profile_error (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (z : ℝ) (p : JetPolynomial.Base)
    (J : EuclideanBoundaryProfile) {ε : ℝ} (hε : 0 < ε)
    (hclose : ‖SurfaceVelocityFamily.Loop.primitiveJetProfile (A.vectorChartRead i F) z p - J‖ <
      ε / (‖boundaryProfileMap‖ + 1)) :
    ‖realBoundaryProfile (A.realChartMap i F) z (baseEquiv p) - boundaryProfileMap J‖ < ε := by
  rw [← A.realChartMap_profile i hF z p, ← map_sub]
  calc
    ‖boundaryProfileMap _‖ ≤ ‖boundaryProfileMap‖ *
        ‖SurfaceVelocityFamily.Loop.primitiveJetProfile (A.vectorChartRead i F) z p - J‖ :=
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
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry SurfaceJetCoordinates
lemma coordinateMetricHessian_congr_germ {h k : Base → PhaseMean.Tensor} {p : Base}
    (hh : h =ᶠ[𝓝 p] k) (phi : Base → ℝ) (v w : Base) :
    coordinateMetricHessian h phi p v w = coordinateMetricHessian k phi p v w := by
  simp only [coordinateMetricHessian,hh.eq_of_nhds,hh.fderiv_eq]
namespace FiniteOrderSmoothing.SmoothingAtlas
open JetPolynomial
local instance phaseConvexFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance phaseConvexFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance phaseConvexDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance phaseConvexDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance phaseConvexSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance phaseConvexSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
variable (A : SmoothingAtlas M)
lemma realChartMap_metric_germ (i : A.centers) {g : SmoothMetric M} {F : M → Space}
    (hF : IsSmoothIsometricImmersion M g F) {p : M} (hp : A.weight i p ≠ 0)
    (ho : A.outer i =ᶠ[𝓝 p] (fun _ => 1)) :
    inducedCoordinateMetric (A.realChartMap i F) =ᶠ[𝓝 (coordinateChart (i : M) p)]
      coordinateMetric g (i : M) := by
  have hs := A.weight_support i (subset_tsupport _ hp)
  have hw : A.chartWeight i (baseEquiv.symm (coordinateChart (i : M) p)) ≠ 0 := by
    rw [show coordinateChart (i : M) p = baseEquiv (chart (i : M) p) from rfl,
      baseEquiv.symm_apply_apply]
    rw [chartWeight,indicator_of_mem ((chart (i : M)).map_source hs),(chart (i : M)).left_inv hs]
    exact hp
  have hmetric : g.inner = inducedTensor F := by
    funext q; ext v w; exact (hF.2 q v w).symm
  have hc : Continuous (fun y : SmallModes.Base => A.chartWeight i (baseEquiv.symm y)) :=
    (A.chartWeight_smooth i).continuous.comp baseEquiv.symm.continuous
  have hr : inducedCoordinateMetric (A.realChartMap i F) =ᶠ[𝓝 (coordinateChart (i : M) p)]
      A.tensorPlaneRead i g.inner := by
    filter_upwards [(isOpen_ne.preimage hc).mem_nhds hw] with y hy
    have hh := A.metric_read_on_weight i hF.1 hy
    rw [← hmetric] at hh
    change realMetricTensor (A.jetChartMap i F ∘ planeCoordinateIsometry.symm)
      (planeCoordinateIsometry (baseEquiv.symm y)) = _ at hh
    have hb : planeCoordinateIsometry (baseEquiv.symm y) = y := by
      change baseEquiv (baseEquiv.symm y) = y
      exact baseEquiv.apply_symm_apply y
    rw [hb] at hh
    exact hh
  exact hr.trans (A.tensorPlaneRead_metric_germ g i hs ho)
theorem phase_hessian_positive_of_metric (i : A.centers)
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    (houter : ∀ j p, p ∈ tsupport (A.weight j) → A.outer j =ᶠ[𝓝 p] (fun _ => 1))
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {phi : SmallModes.Base → ℝ} (hphi : ContDiff ℝ ∞ phi)
    (hphase : ∀ x, (realPhaseChart e x).1 = phi x)
    {p : M} (hp : p ∈ (surfacePhaseChart (i : M) e).source) (hw : A.weight i p ≠ 0)
    (hpositive : ∀ v : SmallModes.Base, v ≠ 0 →
      0 < coordinateMetricHessian (coordinateMetric g (i : M)) phi (coordinateChart (i : M) p) v v) :
    0 < coordinateMetricHessian (inducedCoordinateMetric (A.phaseRealChartMap i e.symm F))
      Prod.fst (baseEquiv (e (chart (i : M) p))) dy dy := by
  let er := realPhaseChart e
  let x := baseEquiv (e (chart (i : M) p))
  have hx : x ∈ er.target := by
    change baseEquiv.symm (baseEquiv (e (chart (i : M) p))) ∈ e.target
    rw [baseEquiv.symm_apply_apply]
    exact e.map_source hp.2
  have hback : er.symm x = coordinateChart (i : M) p := by
    change baseEquiv (e.symm (baseEquiv.symm (baseEquiv (e (chart (i : M) p))))) = _
    rw [baseEquiv.symm_apply_apply]
    have hps : chart (i : M) p ∈ e.source := hp.2
    exact (congrArg baseEquiv (e.left_inv hps)).trans (show baseEquiv (chart (i : M) p) = coordinateChart (i : M) p from rfl)
  have her := realPhaseChart_smooth e he
  have hir := realPhaseChart_symm_smooth e hi
  have hcomp : phi ∘ er.symm =ᶠ[𝓝 x] Prod.fst := by
    filter_upwards [er.open_target.mem_nhds hx] with y hy
    change phi (er.symm y) = y.1
    rw [← hphase,er.right_inv hy]
  have hdet : coordDet (fderiv ℝ er.symm x) ≠ 0 :=
    coordDet_fderiv_ne_zero_of_local_inverse er.open_target er.open_source hir.contDiffOn
      her.contDiffOn er.symm.mapsTo (fun y hy => er.right_inv hy) hx
  have hg := A.planeRead_gram_of_immersion hF.1 (IsSmoothIsometricImmersion.mfderiv_injective hF)
    houter i (subset_tsupport _ hw)
  have hI : Function.Injective (fderiv ℝ (A.realChartMap i F) (er.symm x)) := by
    rw [hback]
    exact injective_of_gramDet_ne_zero _ hg
  have hH := phase_chart_hessian_dy (A.realChartMap_smooth i hF.1) hphi hir x hcomp hI hdet
  have hmap : A.phaseRealChartMap i e.symm F = A.realChartMap i F ∘ er.symm := by
    funext y
    simp only [phaseRealChartMap,realChartMap,Function.comp_apply,er,realPhaseChart_symm_apply]
    have hb : (planeCoordinateIsometry : JetPolynomial.Base → SmallModes.Base) = baseEquiv := rfl
    have hbs : (planeCoordinateIsometry.symm : SmallModes.Base → JetPolynomial.Base) = baseEquiv.symm := rfl
    rw [hb,hbs,baseEquiv.symm_apply_apply]
  rw [hmap,hH,hback,
    coordinateMetricHessian_congr_germ (A.realChartMap_metric_germ i hF hw (houter i p (subset_tsupport _ hw)))]
  apply hpositive
  have hI' := inverse_chart_derivative_injective er her hir hx
  intro hz
  have hh : (dy : SmallModes.Base) = 0 := hI' (hz.trans (map_zero _).symm)
  exact (show (dy : SmallModes.Base) ≠ 0 by simp [dy]) hh
end FiniteOrderSmoothing.SmoothingAtlas
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
lemma coordinateMap_metric_evaluate {g : SmoothMetric M} {F : M → Space}
    (hF : IsSmoothIsometricImmersion M g F) (q : M) {x : Base}
    (hx : x ∈ coordinateDomain q) (v w : Base) :
    realMetric (coordinateMap F q) v w x = PhaseMean.evaluate (coordinateMetric g q x) v w := by
  have hi := ((coordinateInverse_smoothOn q) x hx).contMDiffAt
    ((coordinateDomain_open q).mem_nhds hx)
  have hm := (hF.1 (coordinateInverse q x)).mdifferentiableAt (by simp)
  have hic := hi.mdifferentiableAt (by simp)
  have hd := mfderiv_comp x hm hic
  rw [mfderiv_eq_fderiv] at hd
  have hs : DifferentiableAt ℝ (F ∘ coordinateInverse q) x := (hm.comp x hic).differentiableAt
  have he : fderiv ℝ (coordinateMap F q) x = spaceCoordinates.toContinuousLinearMap.comp
      ((mfderiv planeModel spaceModel F (coordinateInverse q x)).comp
        (mfderiv 𝓘(ℝ,Base) planeModel (coordinateInverse q) x)) := by
    change fderiv ℝ (spaceCoordinates ∘ (F ∘ coordinateInverse q)) x = _
    rw [fderiv_comp x spaceCoordinates.differentiableAt hs,spaceCoordinates.fderiv,hd]
    rfl
  rw [coordinateMetric_evaluate]
  change fderiv ℝ (coordinateMap F q) x v ⬝ᵥ fderiv ℝ (coordinateMap F q) x w = _
  rw [he]
  let vv : TangentSpace 𝓘(ℝ,Base) x := v
  let ww : TangentSpace 𝓘(ℝ,Base) x := w
  let dv : TangentSpace planeModel (coordinateInverse q x) :=
    mfderiv 𝓘(ℝ,Base) planeModel (coordinateInverse q) x vv
  let dw : TangentSpace planeModel (coordinateInverse q x) :=
    mfderiv 𝓘(ℝ,Base) planeModel (coordinateInverse q) x ww
  change spaceCoordinates (mfderiv planeModel spaceModel F (coordinateInverse q x) dv) ⬝ᵥ
    spaceCoordinates (mfderiv planeModel spaceModel F (coordinateInverse q x) dw) = g.inner _ dv dw
  exact (spaceCoordinates_dot _ _).trans (hF.2 _ dv dw)
lemma coordinateMap_metric {g : SmoothMetric M} {F : M → Space}
    (hF : IsSmoothIsometricImmersion M g F) (q : M) {x : Base}
    (hx : x ∈ coordinateDomain q) :
    inducedCoordinateMetric (coordinateMap F q) x = coordinateMetric g q x := by
  ext k
  fin_cases k
  · change realMetric (coordinateMap F q) dx dx x = coordinateMetric g q x 0
    simpa [PhaseMean.evaluate,dx,dy] using coordinateMap_metric_evaluate hF q hx dx dx
  · change realMetric (coordinateMap F q) dx dy x = coordinateMetric g q x 1
    simpa [PhaseMean.evaluate,dx,dy] using coordinateMap_metric_evaluate hF q hx dx dy
  · change realMetric (coordinateMap F q) dy dy x = coordinateMetric g q x 2
    simpa [PhaseMean.evaluate,dx,dy] using coordinateMap_metric_evaluate hF q hx dy dy
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates SmallModes RealModes PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma phaseRealChartMap_surface_germ_of_outer (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base) (F : M → Space)
    {x : SmallModes.Base} (hx : x ∈ (surfacePhaseChart (i : M) e).target)
    (ho : A.outer i =ᶠ[𝓝 ((surfacePhaseChart (i : M) e).symm x)] (fun _ => 1)) :
    A.phaseRealChartMap i e.symm F =ᶠ[𝓝 x] surfacePhaseMap (i : M) e F := by
  have hh := ho.comp_tendsto ((surfacePhaseChart (i : M) e).continuousAt_symm hx)
  filter_upwards [(surfacePhaseChart (i : M) e).open_target.mem_nhds hx,hh] with y hy hoy
  have hyt : e.symm (baseEquiv.symm y) ∈ (chart (i : M)).target := hy.2
  change spaceCoordinates (A.vectorChartRead i F (e.symm (baseEquiv.symm y))) =
    spaceCoordinates (F ((chart (i : M)).symm (e.symm (baseEquiv.symm y))))
  change A.outer i ((chart (i : M)).symm (e.symm (baseEquiv.symm y))) = 1 at hoy
  simp only [vectorChartRead,localize,indicator_of_mem hyt,hoy,one_pow,one_smul]
lemma realChartMap_germ_of_outer (i : A.centers) (F : M → Space) {p : M}
    (hp : p ∈ (chart (i : M)).source) (ho : A.outer i =ᶠ[𝓝 p] (fun _ => 1)) :
    A.realChartMap i F =ᶠ[𝓝 (coordinateChart (i : M) p)] coordinateMap F (i : M) := by
  let e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base := .refl _
  have hx : coordinateChart (i : M) p ∈ (surfacePhaseChart (i : M) e).target := by
    change (baseEquiv.symm (coordinateChart (i : M) p) ∈ Set.univ) ∧
      e.symm (baseEquiv.symm (coordinateChart (i : M) p)) ∈ (chart (i : M)).target
    refine ⟨mem_univ _,?_⟩
    rw [show coordinateChart (i : M) p = baseEquiv (chart (i : M) p) from rfl,
      baseEquiv.symm_apply_apply]
    exact (chart (i : M)).map_source hp
  have hback : (surfacePhaseChart (i : M) e).symm (coordinateChart (i : M) p) = p := by
    change (chart (i : M)).symm (baseEquiv.symm (coordinateChart (i : M) p)) = p
    rw [show coordinateChart (i : M) p = baseEquiv (chart (i : M) p) from rfl,
      baseEquiv.symm_apply_apply,(chart (i : M)).left_inv hp]
  have hh := A.phaseRealChartMap_surface_germ_of_outer i e F hx (by rwa [hback])
  exact hh
lemma realChartMap_metric_germ_of_outer (i : A.centers) {g : SmoothMetric M} {F : M → Space}
    (hF : IsSmoothIsometricImmersion M g F) {p : M}
    (hp : p ∈ (chart (i : M)).source) (ho : A.outer i =ᶠ[𝓝 p] (fun _ => 1)) :
    inducedCoordinateMetric (A.realChartMap i F) =ᶠ[𝓝 (coordinateChart (i : M) p)]
      coordinateMetric g (i : M) := by
  have hg := A.realChartMap_germ_of_outer i F hp ho
  have hpc : p ∈ (coordinateChart (i : M)).source := by
    simpa only [coordinateChart_source,chart_source] using hp
  have hpt : coordinateChart (i : M) p ∈ coordinateDomain (i : M) := by
    rw [← coordinateChart_target]
    exact (coordinateChart (i : M)).map_source hpc
  filter_upwards [hg.eventuallyEq_nhds,(coordinateDomain_open (i : M)).mem_nhds hpt] with y hy hyt
  rw [← coordinateMap_metric hF (i : M) hyt]
  simp only [inducedCoordinateMetric,realMetric,coordDeriv,hy.fderiv_eq]
lemma realChartMap_injective_of_outer (i : A.centers) {g : SmoothMetric M} {F : M → Space}
    (hF : IsSmoothIsometricImmersion M g F) {p : M}
    (hp : p ∈ (chart (i : M)).source) (ho : A.outer i =ᶠ[𝓝 p] (fun _ => 1)) :
    Function.Injective (fderiv ℝ (A.realChartMap i F) (coordinateChart (i : M) p)) := by
  rw [(A.realChartMap_germ_of_outer i F hp ho).fderiv_eq]
  apply coordinateMap_injective_of_immersion hF.1 (IsSmoothIsometricImmersion.mfderiv_injective hF)
  rw [← coordinateChart_target]
  apply (coordinateChart (i : M)).map_source
  simpa only [coordinateChart_source,chart_source] using hp
lemma preferred_normal_in_phase_of_outer (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (n : PreferredNormal F)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (hi : ContDiff ℝ ∞ e.symm) {x : SmallModes.Base}
    (hx : x ∈ (surfacePhaseChart (i : M) e).target)
    (ho : A.outer i =ᶠ[𝓝 ((surfacePhaseChart (i : M) e).symm x)] (fun _ => 1))
    (v : SmallModes.Base) :
    coordDeriv v (A.phaseRealChartMap i e.symm F) x ⬝ᵥ n.inPhase (i : M) e x = 0 := by
  rw [coordDeriv,(A.phaseRealChartMap_surface_germ_of_outer i e F hx ho).fderiv_eq]
  exact n.inPhase_normal hF (i : M) e hi hx v
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing.SmoothingAtlas
open JetPolynomial SurfaceJetCoordinates SmallModes RealModes PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
variable (A : SmoothingAtlas M)
theorem phase_hessian_positive_of_outer (i : A.centers)
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {phi : SmallModes.Base → ℝ} (hphi : ContDiff ℝ ∞ phi)
    (hphase : ∀ x, (realPhaseChart e x).1 = phi x)
    {p : M} (hp : p ∈ (surfacePhaseChart (i : M) e).source) (ho : A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (hpositive : ∀ v : SmallModes.Base, v ≠ 0 →
      0 < coordinateMetricHessian (coordinateMetric g (i : M)) phi (coordinateChart (i : M) p) v v) :
    0 < coordinateMetricHessian (inducedCoordinateMetric (A.phaseRealChartMap i e.symm F))
      Prod.fst (baseEquiv (e (chart (i : M) p))) dy dy := by
  let er := realPhaseChart e
  let x := baseEquiv (e (chart (i : M) p))
  have hx : x ∈ er.target := by
    change baseEquiv.symm (baseEquiv (e (chart (i : M) p))) ∈ e.target
    rw [baseEquiv.symm_apply_apply]
    exact e.map_source hp.2
  have hback : er.symm x = coordinateChart (i : M) p := by
    change baseEquiv (e.symm (baseEquiv.symm (baseEquiv (e (chart (i : M) p))))) = _
    rw [baseEquiv.symm_apply_apply]
    have hps : chart (i : M) p ∈ e.source := hp.2
    exact (congrArg baseEquiv (e.left_inv hps)).trans (show baseEquiv (chart (i : M) p) = coordinateChart (i : M) p from rfl)
  have her := realPhaseChart_smooth e he
  have hir := realPhaseChart_symm_smooth e hi
  have hcomp : phi ∘ er.symm =ᶠ[𝓝 x] Prod.fst := by
    filter_upwards [er.open_target.mem_nhds hx] with y hy
    change phi (er.symm y) = y.1
    rw [← hphase,er.right_inv hy]
  have hdet : coordDet (fderiv ℝ er.symm x) ≠ 0 :=
    coordDet_fderiv_ne_zero_of_local_inverse er.open_target er.open_source hir.contDiffOn
      her.contDiffOn er.symm.mapsTo (fun y hy => er.right_inv hy) hx
  have hI : Function.Injective (fderiv ℝ (A.realChartMap i F) (er.symm x)) := by
    rw [hback]
    exact A.realChartMap_injective_of_outer i hF hp.1 ho
  have hH := phase_chart_hessian_dy (A.realChartMap_smooth i hF.1) hphi hir x hcomp hI hdet
  have hmap : A.phaseRealChartMap i e.symm F = A.realChartMap i F ∘ er.symm := by
    funext y
    simp only [phaseRealChartMap,realChartMap,Function.comp_apply,er,realPhaseChart_symm_apply]
    have hb : (planeCoordinateIsometry : JetPolynomial.Base → SmallModes.Base) = baseEquiv := rfl
    have hbs : (planeCoordinateIsometry.symm : SmallModes.Base → JetPolynomial.Base) = baseEquiv.symm := rfl
    rw [hb,hbs,baseEquiv.symm_apply_apply]
  rw [hmap,hH,hback,
    coordinateMetricHessian_congr_germ (A.realChartMap_metric_germ_of_outer i hF hp.1 ho)]
  apply hpositive
  have hI' := inverse_chart_derivative_injective er her hir hx
  intro hz
  have hh : (dy : SmallModes.Base) = 0 := hI' (hz.trans (map_zero _).symm)
  exact (show (dy : SmallModes.Base) ≠ 0 by simp [dy]) hh
end ClosedSurfaceR4.FiniteOrderSmoothing.SmoothingAtlas
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates SmallModes RealModes PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma phaseRealChartMap_eq_real_comp (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base) (F : M → Space) :
    A.phaseRealChartMap i e.symm F = A.realChartMap i F ∘ (realPhaseChart e).symm := by
  funext y
  simp only [phaseRealChartMap,realChartMap,Function.comp_apply,realPhaseChart_symm_apply]
  have hb : (planeCoordinateIsometry : JetPolynomial.Base → SmallModes.Base) = baseEquiv := rfl
  have hbs : (planeCoordinateIsometry.symm : SmallModes.Base → JetPolynomial.Base) = baseEquiv.symm := rfl
  rw [hb,hbs,baseEquiv.symm_apply_apply]
lemma phase_injective_of_outer (i : A.centers)
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {p : M} (hp : p ∈ (surfacePhaseChart (i : M) e).source)
    (ho : A.outer i =ᶠ[𝓝 p] (fun _ => 1)) :
    Function.Injective (fderiv ℝ (A.phaseRealChartMap i e.symm F)
      (surfacePhaseChart (i : M) e p)) := by
  let er := realPhaseChart e
  let x := surfacePhaseChart (i : M) e p
  have hx : x ∈ er.target := by
    change baseEquiv.symm (baseEquiv (e (chart (i : M) p))) ∈ e.target
    rw [baseEquiv.symm_apply_apply]
    exact e.map_source hp.2
  have hback : er.symm x = coordinateChart (i : M) p := by
    change baseEquiv (e.symm (baseEquiv.symm (baseEquiv (e (chart (i : M) p))))) = _
    rw [baseEquiv.symm_apply_apply]
    have hps : chart (i : M) p ∈ e.source := hp.2
    exact (congrArg baseEquiv (e.left_inv hps)).trans rfl
  have hI : Function.Injective (fderiv ℝ (A.realChartMap i F) (er.symm x)) := by
    rw [hback]
    exact A.realChartMap_injective_of_outer i hF hp.1 ho
  rw [A.phaseRealChartMap_eq_real_comp,fderiv_comp _
    ((A.realChartMap_smooth i hF.1).differentiable (by simp) _)
    ((realPhaseChart_symm_smooth e hi).differentiable (by simp) _)]
  exact hI.comp (inverse_chart_derivative_injective er (realPhaseChart_smooth e he)
    (realPhaseChart_symm_smooth e hi) hx)
omit [CompactSpace M] in
lemma phase_outer_neighborhood (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    {T Ω : Set SmallModes.Base} (hΩ : IsOpen Ω)
    (hTΩ : T ⊆ Ω) (hΩe : Ω ⊆ (surfacePhaseChart (i : M) e).target)
    (hT : ∀ x ∈ T, A.outer i =ᶠ[𝓝 ((surfacePhaseChart (i : M) e).symm x)] (fun _ => 1)) :
    ∃ U : Set SmallModes.Base, IsOpen U ∧ T ⊆ U ∧ U ⊆ Ω ∧
      ∀ x ∈ U, A.outer i =ᶠ[𝓝 ((surfacePhaseChart (i : M) e).symm x)] (fun _ => 1) := by
  let P := {p : M | A.outer i =ᶠ[𝓝 p] (fun _ => 1)}
  have hP : IsOpen P := isOpen_setOfPred_eventually_nhds
  let E := surfacePhaseChart (i : M) e
  let U := Ω ∩ (E.target ∩ E.symm ⁻¹' P)
  have hU : IsOpen U := hΩ.inter (E.symm.isOpen_inter_preimage hP)
  exact ⟨U,hU,fun x hx => ⟨hTΩ hx,hΩe (hTΩ hx),hT x hx⟩,
    inter_subset_left,fun _ hx => hx.2.2⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates SmallModes RealModes VelocityFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
namespace SmoothingAtlas
variable (A B : SmoothingAtlas M)
lemma phase_germ_of_common_outer (i : A.centers) (j : B.centers)
    (hc : (i : M) = (j : M))
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base) (F : M → Space)
    {x : Base} (hx : x ∈ (surfacePhaseChart (j : M) e).target)
    (ho : A.outer i =ᶠ[𝓝 ((surfacePhaseChart (j : M) e).symm x)] (fun _ => 1))
    (hw : B.weight j ((surfacePhaseChart (j : M) e).symm x) ≠ 0) :
    A.phaseRealChartMap i e.symm F =ᶠ[𝓝 x] B.phaseRealChartMap j e.symm F := by
  have hxA : x ∈ (surfacePhaseChart (i : M) e).target := by rwa [hc]
  have hoA : A.outer i =ᶠ[𝓝 ((surfacePhaseChart (i : M) e).symm x)] (fun _ => 1) := by rwa [hc]
  have hA := A.phaseRealChartMap_surface_germ_of_outer i e F hxA hoA
  have hB := B.phaseRealChartMap_surface_germ j e F hx hw
  rw [hc] at hA
  exact hA.trans hB.symm
lemma phase_second_of_common_outer (i : A.centers) (j : B.centers)
    (hc : (i : M) = (j : M))
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base) (F : M → Space)
    {x : Base} (hx : x ∈ (surfacePhaseChart (j : M) e).target)
    (ho : A.outer i =ᶠ[𝓝 ((surfacePhaseChart (j : M) e).symm x)] (fun _ => 1))
    (hw : B.weight j ((surfacePhaseChart (j : M) e).symm x) ≠ 0) (v w : Base) :
    realSecondForm (A.phaseRealChartMap i e.symm F) v w x =
      realSecondForm (B.phaseRealChartMap j e.symm F) v w x :=
  (realSecondForm_eventuallyEq (A.phase_germ_of_common_outer B i j hc e F hx ho hw) v w).eq_of_nhds
lemma phase_crossing_of_common_outer (i : A.centers) (j : B.centers)
    (hc : (i : M) = (j : M))
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base) (F : M → Space)
    {x : Base} (hx : x ∈ (surfacePhaseChart (j : M) e).target)
    (ho : A.outer i =ᶠ[𝓝 ((surfacePhaseChart (j : M) e).symm x)] (fun _ => 1))
    (hw : B.weight j ((surfacePhaseChart (j : M) e).symm x) ≠ 0) (v w : Base) :
    orderedCrossing (A.phaseRealChartMap i e.symm F) v w x
        (coordinateGaussianCurvature (realMetric (A.phaseRealChartMap i e.symm F) dx dx)
          (realMetric (A.phaseRealChartMap i e.symm F) dx dy)
          (realMetric (A.phaseRealChartMap i e.symm F) dy dy) x) =
      orderedCrossing (B.phaseRealChartMap j e.symm F) v w x
        (coordinateGaussianCurvature (realMetric (B.phaseRealChartMap j e.symm F) dx dx)
          (realMetric (B.phaseRealChartMap j e.symm F) dx dy)
          (realMetric (B.phaseRealChartMap j e.symm F) dy dy) x) :=
  orderedCrossing_intrinsic_germ (A.phase_germ_of_common_outer B i j hc e F hx ho hw) v w
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
theorem exists_smoothingAtlas_prescribed_patch (q : M) {K U : Set M}
    (hK : IsCompact K) (hqK : q ∈ K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hUs : U ⊆ (chart q).source) :
    ∃ (A : SmoothingAtlas M) (i : A.centers), (i : M) = q ∧
      (∀ p ∈ K, 0 < A.weight i p) ∧ tsupport (A.weight i) ⊆ U ∧
      (∀ j p, 0 ≤ A.weight j p) ∧
      ∀ j p, p ∈ tsupport (A.weight j) → A.outer j =ᶠ[𝓝 p] (fun _ => 1) := by
  classical
  let V : M → Set M := fun p => if p = q then U else (chart p).source \ {q}
  have hV : ∀ p, IsOpen (V p) := by
    intro p
    by_cases hp : p = q
    · simpa only [V,if_pos hp] using hU
    · simpa only [V,if_neg hp] using (chart p).open_source.sdiff isClosed_singleton
  have hpV : ∀ p, p ∈ V p := by
    intro p
    by_cases hp : p = q
    · subst p; simpa only [V,if_pos rfl] using hKU hqK
    · simp only [V,if_neg hp,mem_sdiff,mem_singleton_iff]
      exact ⟨by rw [chart_source]; exact mem_chart_source Plane p,hp⟩
  obtain ⟨t,ψ,hψ,hsupp,_,hnon,hpart⟩ := exists_finite_smooth_square_partition
    (E := Plane) V hV hpV
  have hψ : ∀ i, ContMDiff planeModel 𝓘(ℝ) ∞ (ψ i) := by
    intro i
    simpa only [planeModel] using hψ i
  have hqt : q ∈ t := by
    by_contra hnot
    have hz (i : t) : ψ i q = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hh
      have hi : (i : M) ≠ q := fun he => hnot (he ▸ i.2)
      have hm := hsupp i hh
      simp only [V,if_neg hi,mem_sdiff,mem_singleton_iff] at hm
      exact hm.2 trivial
    have he := hpart q
    simp only [hz,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] at he
    norm_num at he
  let iq : t := ⟨q,hqt⟩
  obtain ⟨W,hW,hKW,hWU⟩ := hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hKU)
  obtain ⟨β,hβ,_,hβs,hβone⟩ := exists_contMDiff_support_eq_eq_one_iff
    (I := planeModel) (n := (⊤ : ℕ∞)) hW hK.isClosed hKW
  have hβU : tsupport β ⊆ U := by
    change closure (support β) ⊆ U
    rw [hβs]
    exact hWU
  let f : t → M → ℝ := fun i p => ψ i p + if i = iq then (β p)^2 else 0
  have hf : ∀ i, ContMDiff planeModel 𝓘(ℝ) ∞ (f i) := by
    intro i
    by_cases hi : i = iq
    · have heq : f i = ψ i + fun p => (β p)^2 := by
        funext p; simp only [f,if_pos hi,Pi.add_apply]
      rw [heq]
      exact (hψ i).add (hβ.pow 2)
    · simpa only [f,if_neg hi,add_zero] using hψ i
  have hfnon : ∀ i p, 0 ≤ f i p := by
    intro i p
    exact add_nonneg (hnon i p) (by split_ifs <;> positivity)
  have hfle : ∀ i p, ψ i p ≤ f i p := by
    intro i p
    exact le_add_of_nonneg_right (by split_ifs <;> positivity)
  have hfcover (p : M) : ∃ i, 0 < f i p := by
    by_contra hh
    have hz : ∀ i, ψ i p = 0 := by
      intro i
      have hni : ¬ 0 < f i p := fun h => hh ⟨i,h⟩
      exact le_antisymm ((hfle i p).trans (le_of_not_gt hni)) (hnon i p)
    have hp := hpart p
    simp only [hz,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] at hp
    norm_num at hp
  have hfV : ∀ i, tsupport (f i) ⊆ V i := by
    intro i
    by_cases hi : i = iq
    · subst i
      have hs : tsupport (f iq) ⊆ tsupport (ψ iq) ∪ tsupport β := by
        have heq : f iq = ψ iq + fun p => (β p)^2 := by
          funext p; simp [f]
        rw [heq]
        exact (tsupport_add _ _).trans (union_subset_union_right _ (show tsupport (fun p => (β p)^2) ⊆ tsupport β from by
          apply closure_mono
          intro p hp
          exact fun hz => hp (by change (β p)^2 = 0; rw [hz,zero_pow (by decide : 2 ≠ 0)])))
      apply hs.trans
      apply union_subset (hsupp iq)
      simpa only [V,show (iq : M) = q from rfl,if_pos rfl] using hβU
    · simpa only [f,if_neg hi,add_zero] using hsupp i
  obtain ⟨w,hw,hwnon,hwpos,hwsupp,hwsum⟩ := normalize_finite_positive_cutoffs f hf hfnon hfcover
  have hwV (i : t) : tsupport (w i) ⊆ V i := by rw [hwsupp]; exact hfV i
  have hwchart (i : t) : tsupport (w i) ⊆ (chart (i : M)).source := by
    intro p hp
    have hv := hwV i hp
    by_cases hi : (i : M) = q
    · have hu : p ∈ U := by simpa only [V,if_pos hi] using hv
      simpa only [hi] using hUs hu
    · have hh : p ∈ (chart (i : M)).source ∧ p ∉ ({q} : Set M) := by
        simpa only [V,if_neg hi,mem_sdiff] using hv
      exact hh.1
  have hout : ∀ i : t, ∃ chi : M → ℝ,
      ContMDiff planeModel 𝓘(ℝ) ∞ chi ∧ tsupport chi ⊆ (chart (i : M)).source ∧
      ∀ p ∈ tsupport (w i), chi =ᶠ[𝓝 p] (fun _ => 1) := by
    intro i
    have hc : IsCompact (tsupport (w i)) := (isClosed_tsupport _).isCompact
    obtain ⟨B,hB,hKB,hBc⟩ := hc.exists_isOpen_closure_subset
      ((chart (i : M)).open_source.mem_nhdsSet.mpr (hwchart i))
    obtain ⟨O,hO,hKO,hOc⟩ := hc.exists_isOpen_closure_subset (hB.mem_nhdsSet.mpr hKB)
    obtain ⟨chi,hchi,_,hchis,hchione⟩ := exists_contMDiff_support_eq_eq_one_iff
      (I := planeModel) (n := (⊤ : ℕ∞)) hB isClosed_closure hOc
    refine ⟨chi,hchi,?_,?_⟩
    · change closure (support chi) ⊆ _
      rw [hchis]
      exact hBc
    · intro p hp
      filter_upwards [hO.mem_nhds (hKO hp)] with y hy
      exact (hchione y).mp (subset_closure hy)
  choose chi hchi hchis hchione using hout
  let A : SmoothingAtlas M :=
    ⟨t,w,chi,hw,hwchart,hchi,hchis,fun i p hp => (hchione i p hp).eq_of_nhds,hwsum⟩
  refine ⟨A,iq,rfl,?_,?_,hwnon,hchione⟩
  · intro p hp
    apply (hwpos iq p).mpr
    change 0 < ψ iq p + if iq = iq then (β p)^2 else 0
    rw [if_pos rfl,(hβone p).mp hp]
    linarith [hnon iq p]
  · simpa only [V,show (iq : M) = q from rfl,if_pos rfl] using hwV iq
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Function Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem enlarge_outer_plateau (i : A.centers) {K : Set M}
    (hK : IsCompact K) (hKs : K ⊆ (chart (i : M)).source)
    (houter : ∀ j p, p ∈ tsupport (A.weight j) → A.outer j =ᶠ[𝓝 p] (fun _ => 1)) :
    ∃ B : SmoothingAtlas M, ∃ hcenters : B.centers = A.centers,
      (∀ j p, B.weight (hcenters.symm ▸ j) p = A.weight j p) ∧
      (∀ j p, p ∈ tsupport (B.weight j) → B.outer j =ᶠ[𝓝 p] (fun _ => 1)) ∧
      ∀ p ∈ K, B.outer (hcenters.symm ▸ i) =ᶠ[𝓝 p] (fun _ => 1) := by
  classical
  obtain ⟨W,hW,hKW,hWs⟩ := hK.exists_isOpen_closure_subset
    ((chart (i : M)).open_source.mem_nhdsSet.mpr hKs)
  obtain ⟨O,hO,hKO,hOW⟩ := hK.exists_isOpen_closure_subset (hW.mem_nhdsSet.mpr hKW)
  obtain ⟨β,hβ,_,hβs,hβone⟩ := exists_contMDiff_support_eq_eq_one_iff
    (I := planeModel) (n := (⊤ : ℕ∞)) hW isClosed_closure hOW
  have hβsupport : tsupport β ⊆ (chart (i : M)).source := by
    change closure (support β) ⊆ _
    rw [hβs]
    exact hWs
  have hβgerm : ∀ p ∈ K, β =ᶠ[𝓝 p] (fun _ => 1) := by
    intro p hp
    filter_upwards [hO.mem_nhds (hKO hp)] with y hy
    exact (hβone y).mp (subset_closure hy)
  let outer : A.centers → M → ℝ := fun j =>
    if j = i then fun p => A.outer j p + β p - A.outer j p * β p else A.outer j
  have hsmooth (j : A.centers) : ContMDiff planeModel 𝓘(ℝ) ∞ (outer j) := by
    by_cases hj : j = i
    · have he : outer j = (A.outer j + β) - A.outer j * β := by funext p; simp [outer,hj]
      rw [he]
      exact ((A.outer_smooth j).add hβ).sub ((A.outer_smooth j).mul hβ)
    · simpa only [outer,if_neg hj] using A.outer_smooth j
  have hsupp (j : A.centers) : tsupport (outer j) ⊆ (chart (j : M)).source := by
    by_cases hj : j = i
    · subst j
      apply subset_trans (b := tsupport (A.outer i) ∪ tsupport β) ?_
        (union_subset (A.outer_support i) hβsupport)
      apply closure_minimal _ ((isClosed_tsupport (A.outer i)).union (isClosed_tsupport β))
      · intro p hp
        by_contra hh
        have ho : A.outer i p = 0 := image_eq_zero_of_notMem_tsupport (fun ho => hh (Or.inl ho))
        have hb : β p = 0 := image_eq_zero_of_notMem_tsupport (fun hb => hh (Or.inr hb))
        apply hp
        simp [outer,ho,hb]
    · simpa only [outer,if_neg hj] using A.outer_support j
  have hgerm (j : A.centers) (p : M) (hp : p ∈ tsupport (A.weight j)) :
      outer j =ᶠ[𝓝 p] (fun _ => 1) := by
    filter_upwards [houter j p hp] with x hx
    by_cases hj : j = i
    · subst j; simp [outer,hx]
    · simp [outer,hj,hx]
  let B : SmoothingAtlas M := ⟨A.centers,A.weight,outer,A.weight_smooth,A.weight_support,
    hsmooth,hsupp,fun j p hp => (hgerm j p hp).eq_of_nhds,A.partition⟩
  refine ⟨B,rfl,fun _ _ => rfl,hgerm,?_⟩
  intro p hp
  filter_upwards [hβgerm p hp] with x hx
  change outer i x = 1
  simp [outer,hx]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
theorem exists_smoothingAtlas_prescribed_plateau (q : M) {K U P : Set M}
    (hK : IsCompact K) (hqK : q ∈ K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hUs : U ⊆ (chart q).source) (hP : IsCompact P) (hPs : P ⊆ (chart q).source) :
    ∃ (A : SmoothingAtlas M) (i : A.centers), (i : M) = q ∧
      (∀ p ∈ K, 0 < A.weight i p) ∧ tsupport (A.weight i) ⊆ U ∧
      (∀ j p, p ∈ tsupport (A.weight j) → A.outer j =ᶠ[𝓝 p] (fun _ => 1)) ∧
      ∀ p ∈ P, A.outer i =ᶠ[𝓝 p] (fun _ => 1) := by
  obtain ⟨A,i,hiq,hpos,hsupp,_hnon,ho⟩ := exists_smoothingAtlas_prescribed_patch q hK hqK hU hKU hUs
  have hPs' : P ⊆ (chart (i : M)).source := by simpa only [hiq] using hPs
  obtain ⟨B,hcenters,hw,hout,hplateau⟩ := A.enlarge_outer_plateau i hP hPs' ho
  have hcast {s t : Finset M} (h : s = t) (j : s) :
      ((h ▸ j : t) : M) = (j : M) := by
    subst t
    rfl
  refine ⟨B,hcenters.symm ▸ i,(hcast hcenters.symm i).trans hiq,?_,?_,hout,hplateau⟩
  · intro p hp
    rw [hw]
    exact hpos p hp
  · have he : B.weight (hcenters.symm ▸ i) = A.weight i := funext (hw i)
    rwa [he]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates SmallModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
theorem adapted_phase_primitive_atlas (q : M)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {K : Set M} (hK : IsCompact K) (hqK : q ∈ K)
    (hKs : K ⊆ (surfacePhaseChart q e).source)
    {V : Set Base} (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hKV : (surfacePhaseChart q e) '' K ⊆ V)
    (hVs : closure V ⊆ (surfacePhaseChart q e).target) :
    ∃ (A : SmoothingAtlas M) (i : A.centers)
      (f : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base),
      (i : M) = q ∧ (∀ x, f x = e x) ∧ (∀ x, f.symm x = e.symm x) ∧
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧
      (∀ p ∈ K, 0 < A.weight i p) ∧
      (∀ j p, p ∈ tsupport (A.weight j) → A.outer j =ᶠ[𝓝 p] (fun _ => 1)) ∧
      (A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ f.source ∧
      MapsTo f f.source (baseEquiv ⁻¹' V) ∧
      K ⊆ (surfacePhaseChart (i : M) f).source ∧
      ∀ x ∈ closure V, A.outer i =ᶠ[𝓝 ((surfacePhaseChart q e).symm x)] (fun _ => 1) := by
  let E := surfacePhaseChart q e
  let U := E.source ∩ E ⁻¹' V
  have hU : IsOpen U := E.isOpen_inter_preimage hV
  have hKU : K ⊆ U := fun p hp => ⟨hKs hp,hKV (mem_image_of_mem E hp)⟩
  let P := E.symm '' closure V
  have hP : IsCompact P := hVc.image_of_continuousOn (E.symm.continuousOn.mono hVs)
  have hPs : P ⊆ (chart q).source := by
    rintro _ ⟨x,hx,rfl⟩
    exact (E.map_target (hVs hx)).1
  obtain ⟨A,i,hiq,hpos,hweight,ho,hplateau⟩ := exists_smoothingAtlas_prescribed_plateau q
    hK hqK hU hKU (fun _ hp => hp.1.1) hP hPs
  let W := (fun x : JetPolynomial.Base => baseEquiv (e x)) ⁻¹' V
  have hW : IsOpen W := hV.preimage (baseEquiv.continuous.comp he.continuous)
  let f := e.restrOpen W hW
  have hsource : (A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ f.source := by
    rintro x ⟨p,hp,rfl⟩
    have hpU := hweight hp
    change chart (i : M) p ∈ e.source ∩ W
    rw [hiq]
    exact ⟨hpU.1.2,hpU.2⟩
  refine ⟨A,i,f,hiq,(fun _ => rfl),(fun _ => rfl),he,hi,hpos,ho,hsource,?_,?_,?_⟩
  · intro x hx
    exact hx.2
  · intro p hp
    have hu := hKU hp
    change p ∈ (chart (i : M)).source ∧ chart (i : M) p ∈ f.source
    rw [hiq]
    exact ⟨hu.1.1,hu.1.2,hu.2⟩
  · intro x hx
    exact hplateau _ ⟨x,hx,rfl⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates JetPolynomial SmallModes RealModes PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem primitive_outer_geometry (i : A.centers)
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    (n : PreferredNormal F)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {phi : SmallModes.Base → ℝ} (hphi : ContDiff ℝ ∞ phi)
    (hphase : ∀ x, (realPhaseChart e x).1 = phi x)
    {T Ω : Set SmallModes.Base} (hΩ : IsOpen Ω) (hTΩ : T ⊆ Ω)
    (hΩe : Ω ⊆ (surfacePhaseChart (i : M) e).target)
    (houter : ∀ x ∈ T, A.outer i =ᶠ[𝓝 ((surfacePhaseChart (i : M) e).symm x)] (fun _ => 1))
    (hconvex : ∀ x ∈ Ω, ∀ v : SmallModes.Base, v ≠ 0 →
      0 < coordinateMetricHessian (coordinateMetric g (i : M)) phi
        (coordinateChart (i : M) ((surfacePhaseChart (i : M) e).symm x)) v v) :
    ∃ U : Set SmallModes.Base, IsOpen U ∧ T ⊆ U ∧ U ⊆ Ω ∧
      ContDiffOn ℝ ∞ (n.inPhase (i : M) e) U ∧
      (∀ x ∈ U, Function.Injective (fderiv ℝ (A.phaseRealChartMap i e.symm F) x)) ∧
      (∀ x ∈ U, coordDeriv dx (A.phaseRealChartMap i e.symm F) x ⬝ᵥ n.inPhase (i : M) e x = 0 ∧
        coordDeriv dy (A.phaseRealChartMap i e.symm F) x ⬝ᵥ n.inPhase (i : M) e x = 0 ∧
        n.inPhase (i : M) e x ⬝ᵥ n.inPhase (i : M) e x = 1) ∧
      ∀ x ∈ U, 0 < coordinateMetricHessian
        (inducedCoordinateMetric (A.phaseRealChartMap i e.symm F)) Prod.fst x dy dy := by
  obtain ⟨U,hU,hTU,hUΩ,ho⟩ := A.phase_outer_neighborhood i e hΩ hTΩ hΩe houter
  let E := surfacePhaseChart (i : M) e
  have hUE : U ⊆ E.target := hUΩ.trans hΩe
  refine ⟨U,hU,hTU,hUΩ,(n.inPhase_smooth (i : M) e hi).mono hUE,?_,?_,?_⟩
  · intro x hx
    have hp := E.map_target (hUE hx)
    have hh := A.phase_injective_of_outer i hF e he hi hp (ho x hx)
    change Function.Injective (fderiv ℝ (A.phaseRealChartMap i e.symm F) (E (E.symm x))) at hh
    rwa [E.right_inv (hUE hx)] at hh
  · intro x hx
    exact ⟨A.preferred_normal_in_phase_of_outer i hF.1 n e hi (hUE hx) (ho x hx) dx,
      A.preferred_normal_in_phase_of_outer i hF.1 n e hi (hUE hx) (ho x hx) dy,
      n.inPhase_unit (i : M) e x⟩
  · intro x hx
    have hh := A.phase_hessian_positive_of_outer i hF e he hi hphi hphase
      (E.map_target (hUE hx)) (ho x hx) (hconvex x (hUΩ hx))
    change 0 < coordinateMetricHessian _ Prod.fst (E (E.symm x)) dy dy at hh
    rwa [E.right_inv (hUE hx)] at hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes NormalFrame VelocityFrame
lemma actual_intrinsic_crossing_continuousOn {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {U : Set Base} (hD : ∀ x ∈ U, gramDet (coordDeriv dx F x) (coordDeriv dy F x) ≠ 0)
    (hB : ∀ x ∈ U, realSecondForm F dy dy x ≠ 0)
    {v : Base → Base} (hv : ContinuousOn v U) :
    ContinuousOn (fun x => orderedCrossing F dy (v x) x
      (coordinateGaussianCurvature (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) x)) U := by
  let J := realBoundaryProfile F 1
  have hJ : Continuous J := (realBoundaryProfile_smooth hF 1).continuous
  have hκ : ContinuousOn (fun x => boundaryJetCurvature (J x)) U := by
    intro x hx
    exact ((continuousAt_boundaryJetCurvature (hD x hx)).comp hJ.continuousAt).continuousWithinAt
  have hcross : ContinuousOn (fun x => boundaryJetCrossing (J x) dy (v x)
      (boundaryJetCurvature (J x))) U := by
    intro x hx
    have hb : boundaryJetSecond (J x) dy dy ≠ 0 := by
      rw [boundaryJetSecond_actual hF]
      exact hB x hx
    exact (continuousAt_boundaryJetCrossing (J := J x) (v := dy) (w := v x)
      (κ := boundaryJetCurvature (J x)) (hD x hx) hb).comp_continuousWithinAt
      (f := fun y => (J y,dy,v y,boundaryJetCurvature (J y)))
      (hJ.continuousAt.continuousWithinAt.prodMk
        (continuousWithinAt_const.prodMk ((hv x hx).prodMk (hκ x hx))))
  exact hcross.congr (fun x hx => by
    dsimp only [J]
    rw [boundaryJetCrossing_actual hF,boundaryJetCurvature_actual hF x (hD x hx)])
theorem primitive_boundary_collar {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {Ω D : Set Base} (hΩ : IsOpen Ω) (hD : IsOpen D)
    (hDc : IsCompact (closure D)) (hDΩ : closure D ⊆ Ω)
    (hI : ∀ x ∈ Ω, gramDet (coordDeriv dx F x) (coordDeriv dy F x) ≠ 0)
    {n : Base → Vec} (hn : ContDiffOn ℝ ∞ n Ω)
    (hboundary : ∀ x ∈ frontier D, realSecondForm F dy dy x ≠ 0 ∧
      normalize (realSecondForm F dy dy x) ≠ -n x)
    {ι : Type*} [Finite ι] (C : ι → Set Base) (hC : ∀ i, IsClosed (C i))
    (v : ι → Base → Base) (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (hold : ∀ i x, x ∈ C i → x ∈ frontier D →
      0 < orderedCrossing F dy (v i x) x
        (coordinateGaussianCurvature (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) x)) :
    ∃ V : Set Base, IsOpen V ∧ IsCompact (closure V) ∧ closure D ⊆ V ∧ closure V ⊆ Ω ∧
      (∀ x ∈ closure V \ D, realSecondForm F dy dy x ≠ 0 ∧
        normalize (realSecondForm F dy dy x) ≠ -n x) ∧
      ∀ i x, x ∈ C i → x ∈ closure V \ D →
        0 < orderedCrossing F dy (v i x) x
          (coordinateGaussianCurvature (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) x) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let N := {x | x ∈ Ω ∧ realSecondForm F dy dy x ≠ 0 ∧
    normalize (realSecondForm F dy dy x) ≠ -n x}
  have hN : IsOpen N := nonopposite_region_open hΩ (realSecondForm_smoothOn hF hI dy dy) hn
  have hDN : frontier D ⊆ N := fun x hx => ⟨hDΩ (frontier_subset_closure hx),hboundary x hx⟩
  let Q := fun i x => orderedCrossing F dy (v i x) x
    (coordinateGaussianCurvature (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) x)
  have hQ (i : ι) : ContinuousOn (Q i) N :=
    actual_intrinsic_crossing_continuousOn hF (fun x hx => hI x hx.1)
      (fun _ hx => hx.2.1) ((hv i).continuous.continuousOn)
  let G := N ∩ ⋂ i, (C i)ᶜ ∪ (N ∩ (Q i) ⁻¹' Ioi 0)
  have hG : IsOpen G := hN.inter (isOpen_iInter_of_finite (fun i =>
    (hC i).isOpen_compl.union ((hQ i).isOpen_inter_preimage hN isOpen_Ioi)))
  have hDG : frontier D ⊆ G := by
    intro x hx
    refine ⟨hDN hx,mem_iInter.mpr fun i => ?_⟩
    by_cases hi : x ∈ C i
    · exact Or.inr ⟨hDN hx,hold i x hi hx⟩
    · exact Or.inl hi
  obtain ⟨V,hV,hVc,hDV,hVΩ,hVG⟩ := compact_phase_boundary_neighborhood hD hDc hΩ hDΩ hG hDG
  refine ⟨V,hV,hVc,hDV,hVΩ,fun x hx => (hVG hx).1.2,?_⟩
  intro i x hi hx
  exact (Or.resolve_left (mem_iInter.mp (hVG hx).2 i) (not_not.mpr hi)).2
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates SmallModes RealModes PhaseGeometry VelocityFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (B : SmoothingAtlas M)
theorem adapted_primitive_geometry (j : B.centers)
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    (n : PreferredNormal F)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {D : Set M} (hD : IsOpen D) (hqD : (j : M) ∈ D)
    (hDs : closure D ⊆ (surfacePhaseChart (j : M) e).source)
    {Ω : Set Base} (hΩ : IsOpen Ω)
    (hDΩ : (surfacePhaseChart (j : M) e) '' closure D ⊆ Ω)
    (hΩe : Ω ⊆ (surfacePhaseChart (j : M) e).target)
    (hactive : ∀ x ∈ Ω, B.weight j ((surfacePhaseChart (j : M) e).symm x) ≠ 0)
    {phi : Base → ℝ} (hphi : ContDiff ℝ ∞ phi)
    (hphase : ∀ x, (JetPolynomial.realPhaseChart e x).1 = phi x)
    (hconvex : ∀ x ∈ Ω, ∀ v : Base, v ≠ 0 →
      0 < coordinateMetricHessian (coordinateMetric g (j : M)) phi
        (coordinateChart (j : M) ((surfacePhaseChart (j : M) e).symm x)) v v)
    (hboundary : ∀ x ∈ frontier ((surfacePhaseChart (j : M) e) '' D),
      realSecondForm (B.phaseRealChartMap j e.symm F) dy dy x ≠ 0 ∧
      normalize (realSecondForm (B.phaseRealChartMap j e.symm F) dy dy x) ≠ -n.inPhase (j : M) e x) :
    ∃ (V : Set Base) (A : SmoothingAtlas M) (i : A.centers)
      (f : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base) (U : Set Base),
      IsOpen V ∧ IsCompact (closure V) ∧
      (surfacePhaseChart (j : M) e) '' closure D ⊆ V ∧ closure V ⊆ Ω ∧
      (i : M) = (j : M) ∧ (∀ x, f x = e x) ∧ (∀ x, f.symm x = e.symm x) ∧
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧
      (∀ p ∈ closure D, 0 < A.weight i p) ∧
      (∀ k p, p ∈ tsupport (A.weight k) → A.outer k =ᶠ[𝓝 p] (fun _ => 1)) ∧
      (A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ f.source ∧
      MapsTo f f.source (baseEquiv ⁻¹' V) ∧
      closure D ⊆ (surfacePhaseChart (i : M) f).source ∧
      IsOpen U ∧ closure V ⊆ U ∧ U ⊆ Ω ∧
      ContDiffOn ℝ ∞ (n.inPhase (j : M) e) U ∧
      (∀ x ∈ U, Function.Injective (fderiv ℝ (A.phaseRealChartMap i f.symm F) x)) ∧
      (∀ x ∈ U, coordDeriv dx (A.phaseRealChartMap i f.symm F) x ⬝ᵥ n.inPhase (j : M) e x = 0 ∧
        coordDeriv dy (A.phaseRealChartMap i f.symm F) x ⬝ᵥ n.inPhase (j : M) e x = 0 ∧
        n.inPhase (j : M) e x ⬝ᵥ n.inPhase (j : M) e x = 1) ∧
      (∀ x ∈ U, 0 < coordinateMetricHessian
        (inducedCoordinateMetric (A.phaseRealChartMap i f.symm F)) Prod.fst x dy dy) ∧
      ∀ x ∈ closure V \ ((surfacePhaseChart (j : M) e) '' D),
        realSecondForm (A.phaseRealChartMap i f.symm F) dy dy x ≠ 0 ∧
        normalize (realSecondForm (A.phaseRealChartMap i f.symm F) dy dy x) ≠ -n.inPhase (j : M) e x := by
  let E := surfacePhaseChart (j : M) e
  have hDc : IsCompact (closure D) := isClosed_closure.isCompact
  obtain ⟨hED,hEDcl,_hEDfront,hEDc⟩ := compact_phase_disk_geometry E hD hDc hDs
  have hEDΩ : closure (E '' D) ⊆ Ω := by rwa [hEDcl]
  have hgram : ∀ x ∈ Ω, NormalFrame.gramDet
      (coordDeriv dx (B.phaseRealChartMap j e.symm F) x)
      (coordDeriv dy (B.phaseRealChartMap j e.symm F) x) ≠ 0 := by
    intro x hx
    have hh := B.phase_gram_at_source j e he hi hF
      (E.map_target (hΩe hx)) (hactive x hx)
    change NormalFrame.gramDet _ _ ≠ 0 at hh
    have heq := E.right_inv (hΩe hx)
    change baseEquiv (e (chart (j : M) (E.symm x))) = x at heq
    rwa [heq] at hh
  obtain ⟨V,hV,hVc,hDV,hVΩ,hzero,_hcross⟩ := GeometryPreservation.primitive_boundary_collar
    (B.phaseRealChartMap_smooth j hi hF.1) hΩ hED hEDc hEDΩ hgram
    ((n.inPhase_smooth (j : M) e hi).mono hΩe) hboundary
    (fun _ : Fin 0 => (∅ : Set Base)) (fun _ => isClosed_empty)
    (fun _ : Fin 0 => (fun _ : Base => (0 : Base))) (fun _ => contDiff_const)
    (fun i => Fin.elim0 i)
  have hDV' : E '' closure D ⊆ V := by rwa [← hEDcl]
  obtain ⟨A,i,f,hij,hfe,hfi,hfs,hfis,hw,houter,hcover,hsource,hDf,hplateau⟩ :=
    adapted_phase_primitive_atlas (j : M) e he hi hDc (subset_closure hqD) hDs hV hVc hDV'
      (hVΩ.trans hΩe)
  have hΩA : Ω ⊆ (surfacePhaseChart (i : M) e).target := by rwa [hij]
  have hpA : ∀ x ∈ closure V,
      A.outer i =ᶠ[𝓝 ((surfacePhaseChart (i : M) e).symm x)] (fun _ => 1) := by
    simpa only [hij] using hplateau
  have hcvA : ∀ x ∈ Ω, ∀ v : Base, v ≠ 0 →
      0 < coordinateMetricHessian (coordinateMetric g (i : M)) phi
        (coordinateChart (i : M) ((surfacePhaseChart (i : M) e).symm x)) v v := by
    simpa only [hij] using hconvex
  obtain ⟨U,hU,hVU,hUΩ,hn,hI,hN,hH⟩ := A.primitive_outer_geometry i hF n e he hi
    hphi hphase hΩ hVΩ hΩA hpA hcvA
  have hm : A.phaseRealChartMap i f.symm F = A.phaseRealChartMap i e.symm F := by
    rw [show (f.symm : JetPolynomial.Base → JetPolynomial.Base) = e.symm from funext hfi]
  have hn' : n.inPhase (i : M) e = n.inPhase (j : M) e := by rw [hij]
  refine ⟨V,A,i,f,U,hV,hVc,hDV',hVΩ,hij,hfe,hfi,hfs,hfis,hw,houter,hcover,hsource,hDf,
    hU,hVU,hUΩ,?_,?_,?_,?_,?_⟩
  · rwa [hn'] at hn
  · rwa [hm]
  · rw [hm]
    simpa only [hn'] using hN
  · rwa [hm]
  · intro x hx
    rw [hm,A.phase_second_of_common_outer B i j hij e F (hΩe (hVΩ hx.1))
      (hplateau x hx.1) (hactive x (hVΩ hx.1)) dy dy]
    exact hzero x hx
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4
open SurfaceJetCoordinates SmallModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
theorem surface_phase_amplitude (q : M)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (hi : ContDiff ℝ ∞ e.symm)
    {D : Set M} (hDc : IsCompact (closure D))
    (hDs : closure D ⊆ (surfacePhaseChart q e).source)
    {f : M → ℝ} (hf : ContMDiff planeModel 𝓘(ℝ) ∞ f)
    (hf0 : ∀ p, 0 ≤ f p) (hfpos : ∀ p, 0 < f p ↔ p ∈ D) :
    ∃ a : SmallModes.Base → ℝ, ContDiff ℝ ∞ a ∧ (∀ x, 0 ≤ a x) ∧
      (∀ p ∈ (surfacePhaseChart q e).source, a (surfacePhaseChart q e p) = f p) ∧
      (∀ x, 0 < a x ↔ x ∈ (surfacePhaseChart q e) '' D) ∧
      ∀ x ∉ (surfacePhaseChart q e) '' closure D, a x = 0 := by
  let E := surfacePhaseChart q e
  let K := E '' closure D
  have hK : IsCompact K := hDc.image_of_continuousOn (E.continuousOn.mono hDs)
  have hKt : K ⊆ E.target := by
    rintro _ ⟨p,hp,rfl⟩
    exact E.map_source (hDs hp)
  obtain ⟨β,hβ,hβc,hβrange,hβs,hβone⟩ :=
    CollarVelocity.compact_cutoff hK E.open_target hKt
  have hraw : ContDiffOn ℝ ∞ (f ∘ E.symm) E.target := by
    exact (hf.comp_contMDiffOn (surfacePhaseChart_symm_smooth q e hi)).contDiffOn
  let a := fun x => β x * f (E.symm x)
  have ha : ContDiff ℝ ∞ a :=
    CollarVelocity.supported_local_mul E.open_target hβ hraw hβs
  have hzero {p : M} (hp : p ∉ D) : f p = 0 :=
    le_antisymm (le_of_not_gt (fun hh => hp ((hfpos p).mp hh))) (hf0 p)
  have heq (p : M) (hp : p ∈ E.source) : a (E p) = f p := by
    change β (E p)*f (E.symm (E p)) = f p
    rw [E.left_inv hp]
    by_cases hpD : p ∈ closure D
    · rw [hβone _ (mem_image_of_mem E hpD),one_mul]
    · rw [hzero (fun hh => hpD (subset_closure hh)),mul_zero]
  refine ⟨a,ha,fun x => mul_nonneg (hβrange x).1 (hf0 _),heq,?_,?_⟩
  · intro x
    constructor
    · intro hx
      have hbx : β x ≠ 0 := by intro hz; change 0 < β x*f (E.symm x) at hx; rw [hz,zero_mul] at hx; exact lt_irrefl _ hx
      have hxt : x ∈ E.target := hβs (subset_tsupport β hbx)
      have hfx : 0 < f (E.symm x) := by
        rw [← E.right_inv hxt,heq _ (E.map_target hxt)] at hx
        exact hx
      exact ⟨E.symm x,(hfpos _).mp hfx,E.right_inv hxt⟩
    · rintro ⟨p,hp,rfl⟩
      rw [heq _ (hDs (subset_closure hp))]
      exact (hfpos p).mpr hp
  · intro x hx
    by_cases hb0 : β x = 0
    · exact by change β x*f (E.symm x) = 0; rw [hb0,zero_mul]
    have hxt : x ∈ E.target := hβs (subset_tsupport β hb0)
    have hpD : E.symm x ∉ D := by
      intro hp
      exact hx ⟨E.symm x,subset_closure hp,E.right_inv hxt⟩
    exact by change β x*f (E.symm x) = 0; rw [hzero hpD,mul_zero]
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
public def supportedChartPullback (e : OpenPartialHomeomorph Base Base) (χ : Base → ℝ)
    (f : Base → V) (x : Base) : V := χ x • f (e x)
lemma supportedChartPullback_smooth (e : OpenPartialHomeomorph Base Base)
    {χ : Base → ℝ} {f : Base → V} (he : ContDiff ℝ ∞ e)
    (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (supportedChartPullback e χ f) := hχ.smul (hf.comp he)
lemma supportedChartPullback_support (e : OpenPartialHomeomorph Base Base)
    (hi : ContDiff ℝ ∞ e.symm) {χ : Base → ℝ} {f : Base → V} {K : Set Base}
    (hK : IsCompact K) (hχ : tsupport χ ⊆ e.source) (hf : tsupport f ⊆ K) :
    tsupport (supportedChartPullback e χ f) ⊆ e.symm '' K := by
  apply closure_minimal _ (hK.image hi.continuous).isClosed
  intro x hx
  have hn : χ x • f (e x) ≠ 0 := hx
  have hc : χ x ≠ 0 := fun hz => hn (by rw [hz,zero_smul])
  have hfx : f (e x) ≠ 0 := fun hz => hn (by rw [hz,smul_zero])
  exact ⟨e x,hf (subset_tsupport f hfx),e.left_inv (hχ (subset_tsupport χ hc))⟩
lemma supportedChartPullback_eq (e : OpenPartialHomeomorph Base Base)
    {χ : Base → ℝ} {f : Base → V} {K : Set Base}
    (hf : tsupport f ⊆ K) (hχ : ∀ x ∈ e.symm '' K, χ x = 1)
    {x : Base} (hx : x ∈ e.source) :
    supportedChartPullback e χ f x = f (e x) := by
  by_cases hz : f (e x) = 0
  · simp only [supportedChartPullback,hz,smul_zero]
  · have hxK : x ∈ e.symm '' K := ⟨e x,hf (subset_tsupport f hz),e.left_inv hx⟩
    simp only [supportedChartPullback,hχ x hxK,one_smul]
lemma supportedChartPullback_bound (e : OpenPartialHomeomorph Base Base)
    (he : ContDiff ℝ ∞ e) {χ : Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hcompact : HasCompactSupport χ) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : Base → V) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContDiff ℝ ∞ f →
      WeightedEstimates.WeightedBound univ s m C f →
      WeightedEstimates.WeightedBound univ s m (D*C) (supportedChartPullback e χ f) :=
  compact_localized_composition_bound isOpen_univ hcompact (subset_univ _)
    hχ (Subset.rfl) he.contDiffOn m
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance supportedVariationFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance supportedVariationFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance supportedVariationDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance supportedVariationDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance supportedVariationSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance supportedVariationSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma restore_chart_read_on_weight (i : A.centers) (u : ∀ p : M, CovariantTwoTensor p)
    {p : M} (hp : p ∈ tsupport (A.weight i)) (hu : ∀ v w, u p v w = u p w v) :
    A.bundleRestore A.tensorTriv i (fun x => fiberFromThree (A.tensorChartRead i u x)) p = u p := by
  have hsource := A.weight_support i hp
  have hc : ∀ v w, A.bundleComponent A.tensorTriv i u p v w =
      A.bundleComponent A.tensorTriv i u p w v := by
    intro v w
    rw [A.tensorComponent_apply i u hsource,A.tensorComponent_apply i u hsource]
    exact hu _ _
  change A.outer i p • (A.tensorTriv i).symmL ℝ p
    (fiberFromThree (A.tensorChartRead i u (chart (i : M) p))) = _
  rw [A.tensorChartRead_on_weight i u hp,fiberFromThree_toThree _ hc,
    A.outer_one i p hp,one_smul]
  exact (A.tensorTriv i).symmL_continuousLinearMapAt (A.tensorTriv_domain i hsource) _
theorem supported_polynomial_variation {n : A.centers → ℕ} {m : ℕ}
    (P : ∀ j : A.centers, Fin 3 → Fin (n j) → Expression)
    (i : A.centers) (Q : Fin 3 → Fin m → Expression)
    (F X : M → Space)
    (hsp : tsupport X ⊆ tsupport (A.weight i)) (ε : ℝ)
    (hread : ∀ x ∈ (A.chartWeightCompact i : Set Base),
      coordinateRealLinearized Q ε (A.jetChartMap i F)
          (A.jetChartMap i X ∘ planeCoordinateIsometry.symm) 0 (planeCoordinateIsometry x) =
        A.tensorChartRead i (A.atlasPolynomialVariation P ε F X) x) :
    A.atlasPolynomialVariation P ε F X = A.bundleRestore A.tensorTriv i
      (fun x => fiberFromThree (coordinateRealLinearized Q ε (A.jetChartMap i F)
        (A.jetChartMap i X ∘ planeCoordinateIsometry.symm) 0 (planeCoordinateIsometry x))) := by
  funext p
  by_cases hp : p ∈ tsupport (A.weight i)
  · have he := A.restore_chart_read_on_weight i (A.atlasPolynomialVariation P ε F X) hp
      (A.tensorPlaneRestore_symmetric _ p)
    have hr := hread (chart (i : M) p) ⟨p,hp,rfl⟩
    change _ = A.outer i p • (A.tensorTriv i).symmL ℝ p (fiberFromThree _)
    rw [hr]
    exact he.symm
  · have hX : p ∉ tsupport X := fun hx => hp (hsp hx)
    rw [A.atlasPolynomialVariation_zero_of_notMem P ε F X hX]
    by_cases ho : A.outer i p = 0
    · simp only [bundleRestore,ho,zero_smul]
    · have hsource := A.outer_support i (subset_tsupport (A.outer i) ho)
      have hn : chart (i : M) p ∉ tsupport (A.jetChartMap i X) :=
        notMem_tsupport_iff_eventuallyEq.mpr
          (A.jetChartMap_eventually_zero i hsource (notMem_tsupport_iff_eventuallyEq.mp hX))
      have hcomp : (A.jetChartMap i X ∘ planeCoordinateIsometry.symm) ∘
          planeCoordinateIsometry = A.jetChartMap i X := by
        funext y
        simp only [Function.comp_apply,planeCoordinateIsometry.symm_apply_apply]
      have hz : coordinateRealLinearized Q ε (A.jetChartMap i F)
          (A.jetChartMap i X ∘ planeCoordinateIsometry.symm) 0
          (planeCoordinateIsometry (chart (i : M) p)) = 0 := by
        funext k
        simp only [coordinateRealLinearized,linearized,hcomp,
          planeCoordinateIsometry.symm_apply_apply,Pi.zero_apply]
        apply Finset.sum_eq_zero
        intro l _
        rw [(Q k l).variation_zero_of_notMem (A.jetChartMap i F) hn 0,mul_zero]
      simp only [bundleRestore,hz,map_zero,smul_zero]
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
local instance restoredDirectionFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance restoredDirectionFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance restoredDirectionDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance restoredDirectionDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance restoredDirectionSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance restoredDirectionSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma jetChartMap_restored_direction (i : A.centers) (X : RealModes.RField 4)
    (hX : tsupport X ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    A.jetChartMap i (restore (i : M) (A.outer i)
      ((spaceCoordinates.symm ∘ X) ∘ planeCoordinateIsometry)) = X ∘ planeCoordinateIsometry := by
  have hsp := (tsupport_comp_subset (g := spaceCoordinates.symm) (map_zero _) X).trans hX
  funext x
  by_cases hx : x ∈ (chart (i : M)).target
  · change spaceCoordinates (localize (i : M) (A.outer i)
      (restore (i : M) (A.outer i) ((spaceCoordinates.symm ∘ X) ∘ planeCoordinateIsometry)) x) = _
    rw [localize,indicator_of_mem hx,A.restore_plane_in_coordinates i _ hsp hx]
    simp only [Function.comp_apply,map_smul,ContinuousLinearEquiv.apply_symm_apply]
    by_cases hz : X (planeCoordinateIsometry x) = 0
    · rw [hz,smul_zero]
    · have hp : (chart (i : M)).symm x ∈ tsupport (A.weight i) := by
        apply A.mem_weight_support_of_plane i ((chart (i : M)).map_target hx)
        rw [(chart (i : M)).right_inv hx]
        exact hX (subset_tsupport X hz)
      rw [A.outer_one i _ hp,one_pow,one_smul]
  · have hz : X (planeCoordinateIsometry x) = 0 := by
      by_contra hn
      obtain ⟨y,hy,he⟩ := hX (subset_tsupport X hn)
      have hyx : y = x := planeCoordinateIsometry.injective he
      subst y
      obtain ⟨p,hp,rfl⟩ := hy
      exact hx ((chart (i : M)).map_source (A.weight_support i hp))
    change spaceCoordinates (localize (i : M) (A.outer i) _ x) = _
    rw [localize,indicator_of_notMem hx,map_zero]
    exact hz.symm
theorem restored_polynomial_direction {n : A.centers → ℕ} {m : ℕ}
    (P : ∀ j : A.centers, Fin 3 → Fin (n j) → Expression)
    (i : A.centers) (Q : Fin 3 → Fin m → Expression)
    (F : M → Space) (X : RealModes.RField 4)
    (hsp : tsupport X ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) (ε : ℝ)
    (hread : ∀ x ∈ (A.chartWeightCompact i : Set Base),
      coordinateRealLinearized Q ε (A.jetChartMap i F) X 0 (planeCoordinateIsometry x) =
        A.tensorChartRead i (A.atlasPolynomialVariation P ε F
          (restore (i : M) (A.outer i) ((spaceCoordinates.symm ∘ X) ∘ planeCoordinateIsometry))) x) :
    A.atlasPolynomialVariation P ε F
      (restore (i : M) (A.outer i) ((spaceCoordinates.symm ∘ X) ∘ planeCoordinateIsometry)) =
      A.bundleRestore A.tensorTriv i (fun x => fiberFromThree
        (coordinateRealLinearized Q ε (A.jetChartMap i F) X 0 (planeCoordinateIsometry x))) := by
  have hs := A.restore_plane_tsupport i (spaceCoordinates.symm ∘ X)
    ((tsupport_comp_subset (g := spaceCoordinates.symm) (map_zero _) X).trans hsp)
  have he : A.jetChartMap i (restore (i : M) (A.outer i)
      ((spaceCoordinates.symm ∘ X) ∘ planeCoordinateIsometry)) ∘ planeCoordinateIsometry.symm = X := by
    rw [A.jetChartMap_restored_direction i X hsp]
    funext y
    simp only [Function.comp_apply,planeCoordinateIsometry.apply_symm_apply]
  have hh := A.supported_polynomial_variation P i Q F
    (restore (i : M) (A.outer i) ((spaceCoordinates.symm ∘ X) ∘ planeCoordinateIsometry)) hs ε
  simpa only [he] using hh (by simpa only [he] using hread)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.LocalPeriodicExpansion
open CovarianceCorrector
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : TopologicalSpace.Opens A}
lemma finiteAnsatz_eventuallyEq_on_zero (F : A → E) (U : ℕ → Family O E)
    (ℓ : A →L[ℝ] ℝ) (L : ℕ) (z : ℝ) {Z : Set A} (hZ : IsOpen Z)
    (hzero : ∀ i p, p ∈ Z → (U i).val p = 0) {p : A} (hp : p ∈ Z) :
    finiteAnsatz F U ℓ L z =ᶠ[𝓝 p] F := by
  filter_upwards [hZ.mem_nhds hp] with q hq
  simp only [finiteAnsatz,Family.fastValue,hzero _ q hq,
    ContinuousMap.zero_apply,smul_zero,Finset.sum_const_zero,add_zero]
lemma finiteAnsatz_eventuallyEq_off_support (F : A → E) (U : ℕ → Family O E)
    {K : Set A} (hK : IsClosed K) (hzero : ∀ i p, p ∉ K → (U i).val p = 0)
    (ℓ : A →L[ℝ] ℝ) (L : ℕ) (z : ℝ) {p : A} (hp : p ∉ K) :
    finiteAnsatz F U ℓ L z =ᶠ[𝓝 p] F :=
  finiteAnsatz_eventuallyEq_on_zero F U ℓ L z hK.isOpen_compl hzero hp
lemma finiteAnsatz_jets_eq_off_support (F : A → E) (U : ℕ → Family O E)
    {K : Set A} (hK : IsClosed K) (hzero : ∀ i p, p ∉ K → (U i).val p = 0)
    (ℓ : A →L[ℝ] ℝ) (L m : ℕ) (z : ℝ) {p : A} (hp : p ∉ K) :
    iteratedFDeriv ℝ m (finiteAnsatz F U ℓ L z) p = iteratedFDeriv ℝ m F p :=
  ((finiteAnsatz_eventuallyEq_off_support F U hK hzero ℓ L z hp).iteratedFDeriv ℝ m).eq_of_nhds
lemma finiteAnsatz_tsupport_sub (F : A → E) (U : ℕ → Family O E)
    {K : Set A} (hK : IsClosed K) (hzero : ∀ i p, p ∉ K → (U i).val p = 0)
    (ℓ : A →L[ℝ] ℝ) (L : ℕ) (z : ℝ) :
    tsupport (fun p => finiteAnsatz F U ℓ L z p-F p) ⊆ K := by
  apply closure_minimal _ hK
  intro p hp
  by_contra hpK
  apply (Function.mem_support.mp hp)
  rw [finiteAnsatz_eq_off_support F U hzero ℓ L z hpK,sub_self]
lemma finiteAnsatz_tsupport_jets_sub (F : A → E) (U : ℕ → Family O E)
    {K : Set A} (hK : IsClosed K) (hzero : ∀ i p, p ∉ K → (U i).val p = 0)
    (ℓ : A →L[ℝ] ℝ) (L m : ℕ) (z : ℝ) :
    tsupport (fun p => iteratedFDeriv ℝ m (finiteAnsatz F U ℓ L z) p-
      iteratedFDeriv ℝ m F p) ⊆ K := by
  apply closure_minimal _ hK
  intro p hp
  by_contra hpK
  apply (Function.mem_support.mp hp)
  rw [finiteAnsatz_jets_eq_off_support F U hK hzero ℓ L m z hpK,sub_self]
theorem finiteAnsatz_compact_support {F : A → E} (hF : ContDiff ℝ ∞ F)
    (U : ℕ → Family O E) {K : Set A} (hK : IsCompact K) (hKO : K ⊆ O)
    (hzero : ∀ i p, p ∉ K → (U i).val p = 0)
    (ℓ : A →L[ℝ] ℝ) (L : ℕ) (z : ℝ) :
    ContDiff ℝ ∞ (finiteAnsatz F U ℓ L z) ∧
      HasCompactSupport (fun p => finiteAnsatz F U ℓ L z p-F p) ∧
      tsupport (fun p => finiteAnsatz F U ℓ L z p-F p) ⊆ K ∧
      (∀ m, HasCompactSupport (fun p =>
        iteratedFDeriv ℝ m (finiteAnsatz F U ℓ L z) p-iteratedFDeriv ℝ m F p)) ∧
      ∀ p, p ∉ K → finiteAnsatz F U ℓ L z =ᶠ[𝓝 p] F := by
  have hs := finiteAnsatz_tsupport_sub F U hK.isClosed hzero ℓ L z
  refine ⟨finiteAnsatz_smooth_global hF U hK.isClosed hKO
    (fun i p _ hp => hzero i p hp) ℓ L z,
    hK.of_isClosed_subset (isClosed_tsupport _) hs,hs,?_,?_⟩
  · intro m
    exact hK.of_isClosed_subset (isClosed_tsupport _)
      (finiteAnsatz_tsupport_jets_sub F U hK.isClosed hzero ℓ L m z)
  · intro p hp
    exact finiteAnsatz_eventuallyEq_off_support F U hK.isClosed hzero ℓ L z hp
namespace Geometry
variable [FiniteDimensional ℝ A] [CompleteSpace E]
  {dy : A} (g : Geometry (E := E) O dy)
lemma finiteAnsatz_eventuallyEq_on_initial_zero (F : A → E) (U : ℕ → Family O E)
    (hcoeff : ∀ Z : Set A, IsOpen Z → Z ⊆ O →
      (∀ p ∈ Z, g.initial.val p = 0) → ∀ i p, p ∈ Z → (U i).val p = 0)
    {Z : Set A} (hZ : IsOpen Z) (hZO : Z ⊆ O)
    (hzero : ∀ p ∈ Z, g.initial.val p = 0)
    (ℓ : A →L[ℝ] ℝ) (L : ℕ) (z : ℝ) {p : A} (hp : p ∈ Z) :
    finiteAnsatz F U ℓ L z =ᶠ[𝓝 p] F :=
  finiteAnsatz_eventuallyEq_on_zero F U ℓ L z hZ (hcoeff Z hZ hZO hzero) hp
end Geometry
end ClosedSurfaceR4.LocalPeriodicExpansion
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation LocalPeriodicExpansion CovarianceCorrector
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def periodicAtlasAnsatz (i : A.centers) (F : M → Space)
    {O : TopologicalSpace.Opens JetPolynomial.Base} (U : ℕ → Family O Space)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ) : M → Space :=
  F+restore (i : M) (A.outer i)
    (finiteAnsatz (A.vectorChartRead i F) U ℓ L z-A.vectorChartRead i F)
lemma jetChartMap_restored_supported (i : A.centers) (H : JetPolynomial.Base → Space)
    (hH : tsupport H ⊆ (A.chartWeightCompact i : Set JetPolynomial.Base)) :
    A.jetChartMap i (restore (i : M) (A.outer i) H) = spaceCoordinates ∘ H := by
  let X : RealModes.RField 4 := spaceCoordinates ∘ H ∘ planeCoordinateIsometry.symm
  have hx : tsupport X ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) := by
    have hs := tsupport_comp_subset (g := spaceCoordinates) (map_zero _)
      (H ∘ planeCoordinateIsometry.symm)
    have ht := tsupport_comp_preimage H planeCoordinateIsometry.symm planeCoordinateIsometry.symm.continuous
    intro x hxx
    have hh := hH (ht (hs hxx))
    exact ⟨planeCoordinateIsometry.symm x,hh,planeCoordinateIsometry.apply_symm_apply x⟩
  have he : (spaceCoordinates.symm ∘ X) ∘ planeCoordinateIsometry = H := by
    funext x
    simp [X]
  have hh := A.jetChartMap_restored_direction i X hx
  rw [he] at hh
  funext x
  simpa only [X,Function.comp_apply,planeCoordinateIsometry.symm_apply_apply] using congrFun hh x
lemma periodicAtlasAnsatz_smooth (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    {O : TopologicalSpace.Opens JetPolynomial.Base} (U : ℕ → Family O Space)
    {K : Set JetPolynomial.Base} (hK : IsClosed K) (hKO : K ⊆ O)
    (hzero : ∀ j x, x ∉ K → (U j).val x = 0)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ) :
    ContMDiff planeModel spaceModel ∞ (A.periodicAtlasAnsatz i F U ℓ L z) := by
  have hlocal := finiteAnsatz_smooth_global (A.vectorChartRead_smooth i hF) U hK hKO
    (fun j x _ hx => hzero j x hx) ℓ L z
  exact hF.add (restore_smooth (i : M) (A.outer_smooth i) (A.outer_support i)
    (hlocal.sub (A.vectorChartRead_smooth i hF)))
lemma periodicAtlasAnsatz_coordinate (i : A.centers) (F : M → Space)
    {O : TopologicalSpace.Opens JetPolynomial.Base} (U : ℕ → Family O Space)
    {K : Set JetPolynomial.Base} (hK : IsClosed K)
    (hKA : K ⊆ (A.chartWeightCompact i : Set JetPolynomial.Base))
    (hzero : ∀ j x, x ∉ K → (U j).val x = 0)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ) :
    A.jetChartMap i (A.periodicAtlasAnsatz i F U ℓ L z) =
      spaceCoordinates ∘ finiteAnsatz (A.vectorChartRead i F) U ℓ L z := by
  have hs := (finiteAnsatz_tsupport_sub (A.vectorChartRead i F) U hK hzero ℓ L z).trans hKA
  unfold periodicAtlasAnsatz
  have hr := A.jetChartMap_restored_supported i
    (finiteAnsatz (A.vectorChartRead i F) U ℓ L z-A.vectorChartRead i F) hs
  rw [A.jetChartMap_add,hr]
  funext x
  change spaceCoordinates (A.vectorChartRead i F x)+
    spaceCoordinates (finiteAnsatz (A.vectorChartRead i F) U ℓ L z x-A.vectorChartRead i F x) = _
  rw [map_sub]
  change _ = spaceCoordinates (finiteAnsatz (A.vectorChartRead i F) U ℓ L z x)
  abel
lemma periodicAtlasAnsatz_eventuallyEq (i : A.centers) (F : M → Space)
    {O : TopologicalSpace.Opens JetPolynomial.Base} (U : ℕ → Family O Space)
    {K : Set JetPolynomial.Base} (hK : IsClosed K)
    (hKA : K ⊆ (A.chartWeightCompact i : Set JetPolynomial.Base))
    (hzero : ∀ j x, x ∉ K → (U j).val x = 0)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ)
    {p : M} (hp : p ∉ tsupport (A.weight i)) :
    A.periodicAtlasAnsatz i F U ℓ L z =ᶠ[𝓝 p] F := by
  let H := finiteAnsatz (A.vectorChartRead i F) U ℓ L z-A.vectorChartRead i F
  have hs := (finiteAnsatz_tsupport_sub (A.vectorChartRead i F) U hK hzero ℓ L z).trans hKA
  have hs' : tsupport (H ∘ planeCoordinateIsometry.symm) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) := by
    intro x hx
    have hh := hs (tsupport_comp_preimage H planeCoordinateIsometry.symm planeCoordinateIsometry.symm.continuous hx)
    exact ⟨planeCoordinateIsometry.symm x,hh,planeCoordinateIsometry.apply_symm_apply x⟩
  have he : (H ∘ planeCoordinateIsometry.symm) ∘ planeCoordinateIsometry = H := by
    funext x
    simp
  have ht := A.restore_plane_tsupport i (H ∘ planeCoordinateIsometry.symm) hs'
  rw [he] at ht
  have hz := notMem_tsupport_iff_eventuallyEq.mp (fun hx => hp (ht hx))
  filter_upwards [hz] with x hx
  change F x+restore (i : M) (A.outer i) H x = F x
  rw [hx]
  exact add_zero _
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
theorem single_map_restore_bound (i : A.centers) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : JetPolynomial.Base → Space), ContDiff ℝ ∞ f →
      ∀ (s C : ℝ), 0 < s → s ≤ 1 → 0 ≤ C →
      WeightedEstimates.WeightedBound univ s m C f →
      A.WeightedBound s m (D*C) (restore (i : M) (A.outer i) f) := by
  classical
  obtain ⟨D,hD,hd⟩ := A.restoration_bound (V := Space) m
  refine ⟨D,hD,?_⟩
  intro f hf s C hs hs1 hC hb
  have hh := hd (fun j => if j = i then f else 0) s C hs hs1 hC
    (by intro j; split_ifs; exact hf; exact contDiff_const)
    (by
      intro j
      split_ifs
      · exact hb
      · exact (weightedBound_zero _ s m).mono_const hC)
  have he : (∑ j : A.centers, restore (j : M) (A.outer j) (if j = i then f else 0)) =
      restore (i : M) (A.outer i) f := by
    funext p
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji,restore]
    · exact fun hi => False.elim (hi (Finset.mem_univ _))
  rw [he] at hh
  exact hh
theorem periodicAtlasAnsatz_increment_bound (i : A.centers) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G →
    ∀ (S : TopologicalSpace.Opens JetPolynomial.Base) (U : ℕ → Family S Space)
      (K : Set JetPolynomial.Base), IsClosed K → K ⊆ S →
      (∀ j p, p ∉ K → (U j).val p = 0) →
    ∀ (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C →
      WeightedEstimates.WeightedBound S s m C
        (finiteAnsatz (A.vectorChartRead i G) U ℓ L z-A.vectorChartRead i G) →
      A.WeightedBound s m (D*C) (A.periodicAtlasAnsatz i G U ℓ L z-G) := by
  obtain ⟨D,hD,hd⟩ := A.single_map_restore_bound i m
  refine ⟨D,hD,?_⟩
  intro G hG S U K hK hKS hzero ℓ L z s C hs hs1 hC hb
  let f := finiteAnsatz (A.vectorChartRead i G) U ℓ L z-A.vectorChartRead i G
  have hf : ContDiff ℝ ∞ f :=
    (finiteAnsatz_smooth_global (A.vectorChartRead_smooth i hG) U hK hKS
      (fun j p _ hp => hzero j p hp) ℓ L z).sub (A.vectorChartRead_smooth i hG)
  have hsupport : tsupport f ⊆ S :=
    (finiteAnsatz_tsupport_sub (A.vectorChartRead i G) U hK hzero ℓ L z).trans hKS
  have hglobal := hb.extend_support S.isOpen hsupport hC
  have hout := hd f hf s C hs hs1 hC hglobal
  have he : A.periodicAtlasAnsatz i G U ℓ L z-G = restore (i : M) (A.outer i) f := by
    funext p
    exact add_sub_cancel_left _ _
  rw [he]
  exact hout
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation LocalPeriodicExpansion CovarianceCorrector
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def phaseAtlasLocalIncrement (i : A.centers) (F : M → Space)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base) (χ : JetPolynomial.Base → ℝ)
    {O : TopologicalSpace.Opens JetPolynomial.Base} (U : ℕ → Family O Space)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ) : JetPolynomial.Base → Space :=
  supportedChartPullback e χ
    (finiteAnsatz (A.vectorChartRead i F ∘ e.symm) U ℓ L z - (A.vectorChartRead i F ∘ e.symm))
public def phaseAtlasAnsatz (i : A.centers) (F : M → Space)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base) (χ : JetPolynomial.Base → ℝ)
    {O : TopologicalSpace.Opens JetPolynomial.Base} (U : ℕ → Family O Space)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ) : M → Space :=
  F + restore (i : M) (A.outer i) (A.phaseAtlasLocalIncrement i F e χ U ℓ L z)
lemma phaseAtlasLocalIncrement_smooth (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {O : TopologicalSpace.Opens JetPolynomial.Base} (U : ℕ → Family O Space)
    {K : Set JetPolynomial.Base} (hK : IsClosed K) (hKO : K ⊆ O)
    (hzero : ∀ j x, x ∉ K → (U j).val x = 0)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ) :
    ContDiff ℝ ∞ (A.phaseAtlasLocalIncrement i F e χ U ℓ L z) := by
  have hG := (A.vectorChartRead_smooth i hF).comp hi
  exact supportedChartPullback_smooth e he hχ
    ((finiteAnsatz_smooth_global hG U hK hKO (fun j x _ hx => hzero j x hx) ℓ L z).sub hG)
omit [CompactSpace M] in
lemma phaseAtlasLocalIncrement_support (i : A.centers) (F : M → Space)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (hi : ContDiff ℝ ∞ e.symm) {χ : JetPolynomial.Base → ℝ} (hχ : tsupport χ ⊆ e.source)
    {O : TopologicalSpace.Opens JetPolynomial.Base} (U : ℕ → Family O Space)
    {K : Set JetPolynomial.Base} (hK : IsCompact K)
    (hzero : ∀ j x, x ∉ K → (U j).val x = 0)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ) :
    tsupport (A.phaseAtlasLocalIncrement i F e χ U ℓ L z) ⊆ e.symm '' K :=
  supportedChartPullback_support e hi hK hχ
    (finiteAnsatz_tsupport_sub _ U hK.isClosed hzero ℓ L z)
lemma phaseAtlasAnsatz_smooth (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {O : TopologicalSpace.Opens JetPolynomial.Base} (U : ℕ → Family O Space)
    {K : Set JetPolynomial.Base} (hK : IsClosed K) (hKO : K ⊆ O)
    (hzero : ∀ j x, x ∉ K → (U j).val x = 0)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ) :
    ContMDiff planeModel spaceModel ∞ (A.phaseAtlasAnsatz i F e χ U ℓ L z) :=
  hF.add (restore_smooth (i : M) (A.outer_smooth i) (A.outer_support i)
    (A.phaseAtlasLocalIncrement_smooth i hF e he hi hχ U hK hKO hzero ℓ L z))
lemma phaseAtlasAnsatz_coordinate (i : A.centers) (F : M → Space)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (hi : ContDiff ℝ ∞ e.symm) {χ : JetPolynomial.Base → ℝ} (hχ : tsupport χ ⊆ e.source)
    {O : TopologicalSpace.Opens JetPolynomial.Base} (U : ℕ → Family O Space)
    {K : Set JetPolynomial.Base} (hK : IsCompact K)
    (hKA : e.symm '' K ⊆ (A.chartWeightCompact i : Set JetPolynomial.Base))
    (hzero : ∀ j x, x ∉ K → (U j).val x = 0)
    (hχone : ∀ x ∈ e.symm '' K, χ x = 1)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ) {x : JetPolynomial.Base} (hx : x ∈ e.source) :
    A.jetChartMap i (A.phaseAtlasAnsatz i F e χ U ℓ L z) x =
      spaceCoordinates (finiteAnsatz (A.vectorChartRead i F ∘ e.symm) U ℓ L z (e x)) := by
  have hs := (A.phaseAtlasLocalIncrement_support i F e hi hχ U hK hzero ℓ L z).trans hKA
  have heq := A.jetChartMap_restored_supported i (A.phaseAtlasLocalIncrement i F e χ U ℓ L z) hs
  rw [phaseAtlasAnsatz,A.jetChartMap_add,heq]
  change spaceCoordinates (A.vectorChartRead i F x) +
    spaceCoordinates (supportedChartPullback e χ
      (finiteAnsatz (A.vectorChartRead i F ∘ e.symm) U ℓ L z -
        (A.vectorChartRead i F ∘ e.symm)) x) = _
  have hpull := supportedChartPullback_eq e
    (f := finiteAnsatz (A.vectorChartRead i F ∘ e.symm) U ℓ L z - (A.vectorChartRead i F ∘ e.symm))
    (show tsupport (finiteAnsatz (A.vectorChartRead i F ∘ e.symm) U ℓ L z - (A.vectorChartRead i F ∘ e.symm)) ⊆ K from
      finiteAnsatz_tsupport_sub _ U hK.isClosed hzero ℓ L z) hχone hx
  rw [hpull]
  simp only [Pi.sub_apply,Function.comp_apply,e.left_inv hx,map_sub]
  abel
lemma phaseAtlasAnsatz_eventuallyEq (i : A.centers) (F : M → Space)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (hi : ContDiff ℝ ∞ e.symm) {χ : JetPolynomial.Base → ℝ} (hχ : tsupport χ ⊆ e.source)
    {O : TopologicalSpace.Opens JetPolynomial.Base} (U : ℕ → Family O Space)
    {K : Set JetPolynomial.Base} (hK : IsCompact K)
    (hKA : e.symm '' K ⊆ (A.chartWeightCompact i : Set JetPolynomial.Base))
    (hzero : ∀ j x, x ∉ K → (U j).val x = 0)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ)
    {p : M} (hp : p ∉ tsupport (A.weight i)) :
    A.phaseAtlasAnsatz i F e χ U ℓ L z =ᶠ[𝓝 p] F := by
  let H := A.phaseAtlasLocalIncrement i F e χ U ℓ L z
  have hs : tsupport H ⊆ (A.chartWeightCompact i : Set JetPolynomial.Base) :=
    (A.phaseAtlasLocalIncrement_support i F e hi hχ U hK hzero ℓ L z).trans hKA
  have hs' : tsupport (H ∘ planeCoordinateIsometry.symm) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) := by
    intro x hx
    have hh := hs (tsupport_comp_preimage H planeCoordinateIsometry.symm planeCoordinateIsometry.symm.continuous hx)
    exact ⟨planeCoordinateIsometry.symm x,hh,planeCoordinateIsometry.apply_symm_apply x⟩
  have heq : (H ∘ planeCoordinateIsometry.symm) ∘ planeCoordinateIsometry = H := by
    funext x
    simp
  have ht := A.restore_plane_tsupport i (H ∘ planeCoordinateIsometry.symm) hs'
  rw [heq] at ht
  have hz := notMem_tsupport_iff_eventuallyEq.mp (fun h => hp (ht h))
  filter_upwards [hz] with x hx
  change F x + restore (i : M) (A.outer i) H x = F x
  rw [hx]
  exact add_zero _
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation LocalPeriodicExpansion CovarianceCorrector
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def phaseSurfaceSupport (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (K : Set JetPolynomial.Base) : Set M :=
  closure ((chart (i : M)).symm '' (e.symm '' K))
lemma phaseSurfaceSupport_subset_weight (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    {K : Set JetPolynomial.Base}
    (hKA : e.symm '' K ⊆ (A.chartWeightCompact i : Set JetPolynomial.Base)) :
    A.phaseSurfaceSupport i e K ⊆ tsupport (A.weight i) := by
  apply closure_minimal _ (isClosed_tsupport _)
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨p,hp,rfl⟩ := hKA hq
  simpa only [(chart (i : M)).left_inv (A.weight_support i hp)] using hp
omit [CompactSpace M] in
lemma phaseAtlasAnsatz_tsupport_sub (i : A.centers) (F : M → Space)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (hi : ContDiff ℝ ∞ e.symm) {χ : JetPolynomial.Base → ℝ} (hχ : tsupport χ ⊆ e.source)
    {O : TopologicalSpace.Opens JetPolynomial.Base} (U : ℕ → Family O Space)
    {K : Set JetPolynomial.Base} (hK : IsCompact K)
    (hzero : ∀ j x, x ∉ K → (U j).val x = 0)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ) :
    tsupport (A.phaseAtlasAnsatz i F e χ U ℓ L z-F) ⊆ A.phaseSurfaceSupport i e K := by
  let H := A.phaseAtlasLocalIncrement i F e χ U ℓ L z
  have he : A.phaseAtlasAnsatz i F e χ U ℓ L z-F = restore (i : M) (A.outer i) H := by
    funext p
    change F p+restore (i : M) (A.outer i) H p-F p = _
    abel
  rw [he]
  apply closure_minimal _ isClosed_closure
  intro p hp
  by_cases hs : p ∈ (chart (i : M)).source
  · have hn : H (chart (i : M) p) ≠ 0 := by
      intro hz
      apply hp
      simp only [restore,indicator_of_mem hs,hz,smul_zero]
    have hmem := A.phaseAtlasLocalIncrement_support i F e hi hχ U hK hzero ℓ L z
      (subset_tsupport H hn)
    apply subset_closure
    exact ⟨chart (i : M) p,hmem,(chart (i : M)).left_inv hs⟩
  · exact False.elim (hp (by simp only [restore,indicator_of_notMem hs]))
omit [CompactSpace M] in
lemma phaseAtlasAnsatz_eventuallyEq_precise (i : A.centers) (F : M → Space)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (hi : ContDiff ℝ ∞ e.symm) {χ : JetPolynomial.Base → ℝ} (hχ : tsupport χ ⊆ e.source)
    {O : TopologicalSpace.Opens JetPolynomial.Base} (U : ℕ → Family O Space)
    {K : Set JetPolynomial.Base} (hK : IsCompact K)
    (hzero : ∀ j x, x ∉ K → (U j).val x = 0)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ)
    {p : M} (hp : p ∉ A.phaseSurfaceSupport i e K) :
    A.phaseAtlasAnsatz i F e χ U ℓ L z =ᶠ[𝓝 p] F := by
  have hz := notMem_tsupport_iff_eventuallyEq.mp
    (fun h => hp (A.phaseAtlasAnsatz_tsupport_sub i F e hi hχ U hK hzero ℓ L z h))
  filter_upwards [hz] with q hq
  change A.phaseAtlasAnsatz i F e χ U ℓ L z q-F q = 0 at hq
  exact sub_eq_zero.mp hq
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma phaseSurfaceSupport_image (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    {C : Set M} (hC : IsClosed C) (hchart : C ⊆ (chart (i : M)).source)
    (hphase : (chart (i : M)) '' C ⊆ e.source) :
    A.phaseSurfaceSupport i e (e '' ((chart (i : M)) '' C)) = C := by
  have he : e.symm '' (e '' ((chart (i : M)) '' C)) = (chart (i : M)) '' C := by
    ext y
    constructor
    · rintro ⟨z,⟨q,hq,rfl⟩,rfl⟩
      simpa only [e.left_inv (hphase hq)] using hq
    · intro hy
      exact ⟨e y,⟨y,hy,rfl⟩,e.left_inv (hphase hy)⟩
  have hc : (chart (i : M)).symm '' ((chart (i : M)) '' C) = C := by
    ext p
    constructor
    · rintro ⟨q,⟨x,hx,rfl⟩,rfl⟩
      simpa only [(chart (i : M)).left_inv (hchart hx)] using hx
    · intro hp
      exact ⟨chart (i : M) p,⟨p,hp,rfl⟩,(chart (i : M)).left_inv (hchart hp)⟩
  rw [phaseSurfaceSupport,he,hc,hC.closure_eq]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem compact_primitive_support (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) {D : Set M} (hD : IsCompact D)
    (hDs : D ⊆ (surfacePhaseChart (i : M) e).source)
    (hactive : ∀ p ∈ D, A.weight i p ≠ 0) :
    ∃ K : Set JetPolynomial.Base, IsCompact K ∧ K ⊆ e.target ∧
      A.phaseSurfaceSupport i e K = D ∧
      e.symm '' K ⊆ (A.chartWeightCompact i : Set JetPolynomial.Base) ∧
      (∀ p ∈ D, e (chart (i : M) p) ∈ K) ∧
      (∀ y ∈ K, A.chartWeight i (e.symm y) ≠ 0) ∧
      ∃ χ : JetPolynomial.Base → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ e.source ∧ ∀ x ∈ e.symm '' K, χ x = 1 := by
  let C := (chart (i : M)) '' D
  have hC : IsCompact C := hD.image_of_continuousOn
    ((chart (i : M)).continuousOn.mono (fun _ hp => (hDs hp).1))
  have hCe : C ⊆ e.source := by
    rintro _ ⟨p,hp,rfl⟩
    exact (hDs hp).2
  let K := e '' C
  have hK : IsCompact K := hC.image he.continuous
  have hinv : e.symm '' K = C := by
    ext x
    constructor
    · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
      simpa only [e.left_inv (hCe hz)] using hz
    · exact fun hx => ⟨e x,⟨x,hx,rfl⟩,e.left_inv (hCe hx)⟩
  refine ⟨K,hK,?_,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact e.map_source (hCe hx)
  · exact A.phaseSurfaceSupport_image i e hD.isClosed
      (fun _ hp => (hDs hp).1) hCe
  · rw [hinv]
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨p,subset_tsupport _ (hactive p hp),rfl⟩
  · exact fun p hp => ⟨chart (i : M) p,⟨p,hp,rfl⟩,rfl⟩
  · rintro y ⟨x,⟨p,hp,rfl⟩,rfl⟩
    have hpe : chart (i : M) p ∈ e.source := (hDs hp).2
    rw [e.left_inv hpe,chartWeight,
      indicator_of_mem ((chart (i : M)).map_source (hDs hp).1),
      (chart (i : M)).left_inv (hDs hp).1]
    exact hactive p hp
  · obtain ⟨χ,hχ,hχc,_,hχs,hχone⟩ := CollarVelocity.compact_cutoff hC e.open_source hCe
    exact ⟨χ,hχ,hχc,hχs,fun x hx => hχone x (hinv ▸ hx)⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
public def localizedTensorPullback (T : Base → Base) (χ : Base → ℝ)
    (f : Base → PhaseMean.Tensor) (x : Base) : PhaseMean.Tensor :=
  χ x • tensorCoordinatePullbackValue T x (f (T x))
lemma localizedTensorPullback_smooth {T : Base → Base} {χ : Base → ℝ}
    {f : Base → PhaseMean.Tensor} (hT : ContDiff ℝ ∞ T) (hχ : ContDiff ℝ ∞ χ)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (localizedTensorPullback T χ f) :=
  hχ.smul ((tensorCoordinatePullbackValue_smooth hT).clm_apply (hf.comp hT))
theorem localized_tensor_pullback_bound {T : Base → Base} (hT : ContDiff ℝ ∞ T)
    {χ : Base → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {O W : Set Base} (hO : IsOpen O) (hW : IsOpen W)
    (hχO : tsupport χ ⊆ O) (hTW : MapsTo T O W) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : Base → PhaseMean.Tensor) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContDiff ℝ ∞ f →
      WeightedBound W s m C f →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (D*C) (localizedTensorPullback T χ f) := by
  obtain ⟨V,hV,hχV,hVO,hVc⟩ := exists_open_between_and_isCompact_closure hc hO hχO
  have hsub : V ⊆ O := subset_closure.trans hVO
  obtain ⟨D,hD,hd⟩ := fixed_tensor_coordinate_bound hT hV hVc hW (hTW.mono_left hsub) m
  obtain ⟨A,hA,ha⟩ := compact_local_weighted_bound hV isOpen_univ hVc
    subset_closure (subset_univ _) hχ.contDiffOn m
  refine ⟨2^m*A*D,by positivity,?_⟩
  intro f s C hs hs1 hC hf hb
  have hp := (ha s hs.le hs1).smul_real hV.uniqueDiffOn hs.le (zero_le_one.trans hA)
    (mul_nonneg hD hC) hχ.contDiffOn
    (((tensorCoordinatePullbackValue_smooth hT).clm_apply (hf.comp hT)).contDiffOn)
    (hd f s C hs hs1 hC hf.contDiffOn hb)
  have hg := localizedTensorPullback_smooth hT hχ hf
  intro j hj x _
  rw [iteratedFDerivWithin_univ]
  by_cases hx : x ∈ V
  · have ht : ContDiffAt ℝ (j : ℕ∞ω) (localizedTensorPullback T χ f) x :=
      (hg.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have hh := hp j hj x hx
    change s^j * ‖iteratedFDerivWithin ℝ j (localizedTensorPullback T χ f) V x‖ ≤ _ at hh
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn ht hx] at hh
    convert hh using 1
    first | rfl | ring
  · have hz : x ∉ tsupport χ := fun hx' => hx (hχV hx')
    have heq : localizedTensorPullback T χ f =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
      simp only [Pi.zero_apply] at hy
      simp only [localizedTensorPullback,hy,zero_smul]
    rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
    simp only [iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    positivity
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.JetPolynomial
public def firstPhaseCovector (T : Base → Base) (x : Base) : SmallModes.Base :=
  ((fderiv ℝ T x (coordinateVector 0)) 0,(fderiv ℝ T x (coordinateVector 1)) 0)
lemma tensorCoordinatePullback_first_square (T : Base → Base) (x : Base) (a : ℝ) :
    tensorCoordinatePullbackValue T x ![a^2,0,0] =
      a^2 • PhaseGeometry.covectorSquare (firstPhaseCovector T x) := by
  have hx : planeCoordinateIsometry.symm SmallModes.dx = coordinateVector 0 := by
    ext i
    fin_cases i <;> rfl
  have hy : planeCoordinateIsometry.symm SmallModes.dy = coordinateVector 1 := by
    ext i
    fin_cases i <;> rfl
  ext k
  rw [← tensorCoordinateJacobian_sum,Fin.sum_univ_three]
  fin_cases k <;> simp [tensorCoordinateJacobian,firstPhaseCovector,
    PhaseGeometry.covectorSquare,PhaseMean.firstDirection,PhaseMean.secondDirection,
    hx,hy] <;> ring
lemma localizedTensorPullback_first_square (T : Base → Base) (χ a : Base → ℝ) (x : Base) :
    localizedTensorPullback T χ (fun y => ![a y^2,0,0]) x =
      (χ x * (a (T x))^2) • PhaseGeometry.covectorSquare (firstPhaseCovector T x) := by
  rw [localizedTensorPullback,tensorCoordinatePullback_first_square,smul_smul]
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4
open SurfaceJetCoordinates
namespace JetPolynomial
lemma firstPhaseCovector_apply (T : Base → Base) (x v : Base) :
    phaseLinear (firstPhaseCovector T x) (baseEquiv v) = (fderiv ℝ T x v) 0 := by
  have hv : v = v 0 • coordinateVector 0 + v 1 • coordinateVector 1 := by
    ext k
    fin_cases k <;> simp [coordinateVector]
  conv_rhs => rw [hv]
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change (fderiv ℝ T x (coordinateVector 0)) 0 * v 0 +
    (fderiv ℝ T x (coordinateVector 1)) 0 * v 1 = _
  ring
end JetPolynomial
namespace FiniteOrderSmoothing.SmoothingAtlas
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
variable (A : SmoothingAtlas M)
lemma jetChart_tangentCoordinates (i : A.centers) {p : M}
    (hp : p ∈ (chart (i : M)).source) :
    mfderiv planeModel 𝓘(ℝ,JetPolynomial.Base) (chart (i : M)) p =
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap.comp
        ((trivializationAt Plane (TangentSpace planeModel) (i : M)).continuousLinearMapAt ℝ p) := by
  have hp' : p ∈ (chartAt Plane (i : M)).source := by simpa only [chart_source] using hp
  have hc := (contMDiffOn_chart (I := planeModel) (n := ∞) (x := (i : M)) p hp').contMDiffAt
    ((chartAt Plane (i : M)).open_source.mem_nhds hp')
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hp']
  change mfderiv planeModel 𝓘(ℝ,JetPolynomial.Base)
    ((EuclideanSpace.equiv (Fin 2) ℝ) ∘ chartAt Plane (i : M)) p = _
  rw [mfderiv_comp p
    (((EuclideanSpace.equiv (Fin 2) ℝ).contDiff (n := (∞ : ℕ∞ω))).contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (hc.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,
    (EuclideanSpace.equiv (Fin 2) ℝ).fderiv]
  rfl
lemma phaseFirst_mfderiv (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) {phi : M → ℝ} {p : M}
    (hp : p ∈ (chart (i : M)).source)
    (hphi : phi =ᶠ[𝓝 p] (fun q => (e (chart (i : M) q)) 0))
    (v : TangentSpace planeModel p) :
    mfderiv planeModel 𝓘(ℝ) phi p v =
      phaseLinear (JetPolynomial.firstPhaseCovector e (chart (i : M) p))
        (planeCoordinates
          ((trivializationAt Plane (TangentSpace planeModel) (i : M)).continuousLinearMapAt ℝ p v)) := by
  let f : JetPolynomial.Base → ℝ := fun y => e y 0
  have hf : ContDiff ℝ ∞ f := (contDiff_pi.mp he 0)
  have hc := (chart_smooth (i : M) p hp).contMDiffAt ((chart (i : M)).open_source.mem_nhds hp)
  rw [hphi.mfderiv_eq]
  change mfderiv planeModel 𝓘(ℝ) (f ∘ chart (i : M)) p v = _
  rw [mfderiv_comp p (hf.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (hc.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,A.jetChart_tangentCoordinates i hp]
  change fderiv ℝ f (chart (i : M) p)
    ((EuclideanSpace.equiv (Fin 2) ℝ)
      ((trivializationAt Plane (TangentSpace planeModel) (i : M)).continuousLinearMapAt ℝ p v)) = _
  rw [fderiv_apply (he.differentiable (by simp) _) 0]
  exact (JetPolynomial.firstPhaseCovector_apply e _ _).symm
end FiniteOrderSmoothing.SmoothingAtlas
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates PhaseGeometry
local instance globalPrimitiveFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance globalPrimitiveFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance globalPrimitiveDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance globalPrimitiveDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance globalPrimitiveSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance globalPrimitiveSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma localized_primitive_tensor_at (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (χ : JetPolynomial.Base → ℝ) (a : SmallModes.Base → ℝ)
    {phi : M → ℝ} {p : M} (hp : p ∈ (chart (i : M)).source)
    (hphi : phi =ᶠ[𝓝 p] (fun q => (e (chart (i : M) q)) 0)) :
    A.bundleRestore A.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![(a (baseEquiv q))^2,0,0]) y)) p =
      (A.outer i p * χ (chart (i : M) p) * (a (surfacePhaseChart (i : M) e p))^2) •
        phaseDifferentialSquare phi p := by
  ext v w
  rw [A.tensorRestore_apply i _ hp,localizedTensorPullback_first_square,map_smul]
  simp only [smul_apply,smul_eq_mul,fiberFromThree_apply,covectorSquare_evaluate]
  rw [← A.phaseFirst_mfderiv i e he hp hphi v,← A.phaseFirst_mfderiv i e he hp hphi w]
  let dv : ℝ := mfderiv planeModel 𝓘(ℝ) phi p v
  let dw : ℝ := mfderiv planeModel 𝓘(ℝ) phi p w
  change A.outer i p * (χ (chart (i : M) p) * (a (baseEquiv (e (chart (i : M) p))))^2 *
    (dv * dw)) =
    (A.outer i p * χ (chart (i : M) p) * (a (baseEquiv (e (chart (i : M) p))))^2) *
      (dv * dw)
  ring
theorem phase_primitive_global_tensor (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) {χ : JetPolynomial.Base → ℝ}
    (hχs : tsupport χ ⊆ e.source) {a : SmallModes.Base → ℝ}
    (ha0 : ∀ x, 0 ≤ a x) {D : Set M}
    (hDs : D ⊆ (surfacePhaseChart (i : M) e).source)
    (hapos : ∀ x, 0 < a x ↔ x ∈ (surfacePhaseChart (i : M) e) '' D)
    {f phi : M → ℝ}
    (haf : ∀ p ∈ D, a (surfacePhaseChart (i : M) e p) = f p)
    (hfzero : ∀ p ∉ D, f p = 0)
    (houter : ∀ p ∈ D, A.outer i p = 1)
    (hone : ∀ p ∈ D, χ (chart (i : M) p) = 1)
    (hphi : ∀ p ∈ D, phi =ᶠ[𝓝 p] (fun q => (e (chart (i : M) q)) 0)) :
    A.bundleRestore A.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![(a (baseEquiv q))^2,0,0]) y)) =
      fun p => (f p)^2 • phaseDifferentialSquare phi p := by
  funext p
  by_cases hpD : p ∈ D
  · rw [A.localized_primitive_tensor_at i e he χ a (hDs hpD).1 (hphi p hpD),
      houter p hpD,hone p hpD,haf p hpD,one_mul,one_mul]
  rw [hfzero p hpD,zero_pow (by decide : 2 ≠ 0),zero_smul]
  by_cases hp : p ∈ (chart (i : M)).source
  · have hzero : localizedTensorPullback e χ (fun q => ![(a (baseEquiv q))^2,0,0])
        (chart (i : M) p) = 0 := by
      by_cases hχ : χ (chart (i : M) p) = 0
      · simp only [localizedTensorPullback,hχ,zero_smul]
      have hep : p ∈ (surfacePhaseChart (i : M) e).source :=
        ⟨hp,hχs (subset_tsupport χ hχ)⟩
      have ha : a (surfacePhaseChart (i : M) e p) = 0 := by
        apply le_antisymm _ (ha0 _)
        apply le_of_not_gt
        intro hpos
        obtain ⟨q,hq,heq⟩ := (hapos _).mp hpos
        have hqp : q = p := (surfacePhaseChart (i : M) e).injOn (hDs hq) hep heq
        exact hpD (hqp ▸ hq)
      rw [localizedTensorPullback_first_square]
      change (χ (chart (i : M) p) * (a (surfacePhaseChart (i : M) e p))^2) • _ = 0
      rw [ha,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_smul]
    ext v w
    rw [A.tensorRestore_apply i _ hp,hzero,map_zero]
    simp
  · have ho : A.outer i p = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hp (A.outer_support i h))
    simp only [bundleRestore,ho,zero_smul]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates PhaseGeometry
local instance constructedSupportFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance constructedSupportFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
local instance constructedSupportDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance constructedSupportDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance constructedSupportSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance constructedSupportSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem constructed_primitive_support (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {D : Set M} (hDs : closure D ⊆ (surfacePhaseChart (i : M) e).source)
    (hactive : ∀ p ∈ closure D, A.weight i p ≠ 0)
    {f phi : M → ℝ} (hf : ContMDiff planeModel 𝓘(ℝ) ∞ f)
    (hf0 : ∀ p, 0 ≤ f p) (hfpos : ∀ p, 0 < f p ↔ p ∈ D)
    (hphi : ∀ p ∈ D, phi =ᶠ[𝓝 p] (fun q => (e (chart (i : M) q)) 0)) :
    ∃ K : Set JetPolynomial.Base, IsCompact K ∧ K ⊆ e.target ∧
      A.phaseSurfaceSupport i e K = closure D ∧
      e.symm '' K ⊆ (A.chartWeightCompact i : Set JetPolynomial.Base) ∧
      (∀ p ∈ closure D, e (chart (i : M) p) ∈ K) ∧
      (∀ y ∈ K, A.chartWeight i (e.symm y) ≠ 0) ∧
      ∃ χ : JetPolynomial.Base → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ e.source ∧ (∀ x ∈ e.symm '' K, χ x = 1) ∧
      ∃ a : SmallModes.Base → ℝ, ContDiff ℝ ∞ a ∧ (∀ x, 0 ≤ a x) ∧
        (∀ p ∈ (surfacePhaseChart (i : M) e).source, a (surfacePhaseChart (i : M) e p) = f p) ∧
        (∀ x, 0 < a x ↔ x ∈ (surfacePhaseChart (i : M) e) '' D) ∧
        (∀ x ∉ K, a (baseEquiv x) = 0) ∧
        A.bundleRestore A.tensorTriv i
          (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![(a (baseEquiv q))^2,0,0]) y)) =
          fun p => (f p)^2 • phaseDifferentialSquare phi p := by
  have hDc : IsCompact (closure D) := isClosed_closure.isCompact
  obtain ⟨K,hK,hKt,hSupport,hKA,hDK,hactiveK,χ,hχ,hχc,hχs,hχone⟩ :=
    A.compact_primitive_support i e he hDc hDs hactive
  obtain ⟨a,ha,ha0,haf,hapos,_haoff⟩ := surface_phase_amplitude (i : M) e hi hDc hDs hf hf0 hfpos
  have hfzero (p : M) (hp : p ∉ D) : f p = 0 :=
    le_antisymm (le_of_not_gt (fun hh => hp ((hfpos p).mp hh))) (hf0 p)
  have hχD (p : M) (hp : p ∈ D) : χ (chart (i : M) p) = 1 := by
    have hpe : chart (i : M) p ∈ e.source := (hDs (subset_closure hp)).2
    apply hχone
    exact ⟨e (chart (i : M) p),hDK p (subset_closure hp),e.left_inv hpe⟩
  have hzero (x : JetPolynomial.Base) (hx : x ∉ K) : a (baseEquiv x) = 0 := by
    apply le_antisymm _ (ha0 _)
    apply le_of_not_gt
    intro hpos
    obtain ⟨p,hp,heq⟩ := (hapos _).mp hpos
    apply hx
    have heqx := congrArg baseEquiv.symm heq
    change baseEquiv.symm (baseEquiv (e (chart (i : M) p))) = baseEquiv.symm (baseEquiv x) at heqx
    have hh : e (chart (i : M) p) = x := by
      simpa only [baseEquiv.symm_apply_apply] using heqx
    exact hh ▸ hDK p (subset_closure hp)
  refine ⟨K,hK,hKt,hSupport,hKA,hDK,hactiveK,χ,hχ,hχc,hχs,hχone,a,ha,ha0,haf,hapos,hzero,?_⟩
  exact A.phase_primitive_global_tensor i e he hχs ha0
    (fun _ hp => hDs (subset_closure hp)) hapos (fun p hp => haf p (hDs (subset_closure hp)))
    hfzero (fun p hp => A.outer_one i p (subset_tsupport _ (hactive p (subset_closure hp)))) hχD hphi
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates
 public def phaseWindow {V : Set SmallModes.Base} (hV : IsOpen V) : TopologicalSpace.Opens JetPolynomial.Base :=
  ⟨baseEquiv ⁻¹' V,hV.preimage baseEquiv.continuous⟩
lemma phaseWindow_closure {V : Set SmallModes.Base} (hV : IsOpen V) :
    closure (phaseWindow hV : Set JetPolynomial.Base) = baseEquiv ⁻¹' closure V :=
  (baseEquiv.toHomeomorph.preimage_closure V).symm
lemma phaseWindow_compact {V : Set SmallModes.Base} (hV : IsOpen V)
    (hVc : IsCompact (closure V)) : IsCompact (closure (phaseWindow hV : Set JetPolynomial.Base)) := by
  rw [phaseWindow_closure]
  exact baseEquiv.toHomeomorph.isCompact_preimage.mpr hVc
lemma phaseWindow_real_closure {V : Set SmallModes.Base} (hV : IsOpen V) :
    baseEquiv '' closure (phaseWindow hV : Set JetPolynomial.Base) = closure V := by
  rw [phaseWindow_closure]
  exact Set.image_preimage_eq _ baseEquiv.surjective
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma phaseSupport_image_contains (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    {K : Set JetPolynomial.Base} (hKt : K ⊆ e.target)
    (hKA : e.symm '' K ⊆ (A.chartWeightCompact i : Set JetPolynomial.Base))
    {y : JetPolynomial.Base} (hy : y ∈ K) :
    ∃ p ∈ A.phaseSurfaceSupport i e K, surfacePhaseChart (i : M) e p = baseEquiv y := by
  obtain ⟨p,hp,hpy⟩ := hKA (mem_image_of_mem e.symm hy)
  have hps := A.weight_support i hp
  refine ⟨p,?_,?_⟩
  · apply subset_closure
    exact ⟨e.symm y,mem_image_of_mem e.symm hy,by rw [← hpy,(chart (i : M)).left_inv hps]⟩
  · change baseEquiv (e (chart (i : M) p)) = baseEquiv y
    rw [hpy,e.right_inv (hKt hy)]
lemma phaseSupport_window (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    {K : Set JetPolynomial.Base} (hKt : K ⊆ e.target)
    (hKA : e.symm '' K ⊆ (A.chartWeightCompact i : Set JetPolynomial.Base))
    {V : Set SmallModes.Base} (hV : IsOpen V)
    (hCV : (surfacePhaseChart (i : M) e) '' A.phaseSurfaceSupport i e K ⊆ V) :
    K ⊆ (phaseWindow hV : Set JetPolynomial.Base) := by
  intro y hy
  obtain ⟨p,hp,heq⟩ := A.phaseSupport_image_contains i e hKt hKA hy
  change baseEquiv y ∈ V
  rw [← heq]
  exact hCV (mem_image_of_mem _ hp)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates SmallModes RealModes PhaseGeometry VelocityFrame
local instance patchFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance patchFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
local instance patchDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance patchDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance patchSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance patchSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
public structure SupportedPrimitivePatch (A : SmoothingAtlas M) (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (F : M → Space) (amp phi : M → ℝ) (D : Set M) where
  phase_smooth : ContDiff ℝ ∞ e
  inverse_smooth : ContDiff ℝ ∞ e.symm
  outer : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1)
  cover : (A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source
  cutoff : JetPolynomial.Base → ℝ
  cutoff_smooth : ContDiff ℝ ∞ cutoff
  cutoff_compact : HasCompactSupport cutoff
  cutoff_source : tsupport cutoff ⊆ e.source
  amplitude : SmallModes.Base → ℝ
  amplitude_smooth : ContDiff ℝ ∞ amplitude
  amplitude_nonneg : ∀ x, 0 ≤ amplitude x
  amplitude_surface : ∀ p ∈ (surfacePhaseChart (i : M) e).source,
    amplitude (surfacePhaseChart (i : M) e p) = amp p
  amplitude_positive : ∀ x, 0 < amplitude x ↔ x ∈ (surfacePhaseChart (i : M) e) '' D
  compactSet : Set JetPolynomial.Base
  compact : IsCompact compactSet
  target : compactSet ⊆ e.target
  support : A.phaseSurfaceSupport i e compactSet = closure D
  inverse_support : e.symm '' compactSet ⊆ (A.chartWeightCompact i : Set JetPolynomial.Base)
  cutoff_one : ∀ x ∈ e.symm '' compactSet, cutoff x = 1
  amplitude_off : ∀ x ∉ compactSet, amplitude (baseEquiv x) = 0
  compact_active : ∀ x ∈ compactSet, A.chartWeight i (e.symm x) ≠ 0
  closed_coordinates : ∀ p ∈ closure D, e (chart (i : M) p) ∈ compactSet
  source_closed : closure D ⊆ (surfacePhaseChart (i : M) e).source
  active_closed : ∀ p ∈ closure D, A.weight i p ≠ 0
  window : TopologicalSpace.Opens JetPolynomial.Base
  window_compact : IsCompact (closure (window : Set JetPolynomial.Base))
  phase_window : MapsTo e e.source window
  support_window : compactSet ⊆ window
  region : Set SmallModes.Base
  region_compact : IsCompact region
  window_region : baseEquiv '' closure (window : Set JetPolynomial.Base) ⊆ region
  openRegion : Set SmallModes.Base
  open_region : IsOpen openRegion
  region_open : region ⊆ openRegion
  normal : SmallModes.Base → NormalFrame.Vec
  normal_smooth : ContDiffOn ℝ ∞ normal openRegion
  immersion : ∀ x ∈ openRegion, Function.Injective (fderiv ℝ (A.phaseRealChartMap i e.symm F) x)
  normal_properties : ∀ x ∈ openRegion,
    coordDeriv dx (A.phaseRealChartMap i e.symm F) x ⬝ᵥ normal x = 0 ∧
    coordDeriv dy (A.phaseRealChartMap i e.symm F) x ⬝ᵥ normal x = 0 ∧ normal x ⬝ᵥ normal x = 1
  convexity : ∀ x ∈ openRegion, 0 < coordinateMetricHessian
    (inducedCoordinateMetric (A.phaseRealChartMap i e.symm F)) Prod.fst x dy dy
  boundary : ∀ x ∈ region, amplitude x = 0 →
    realSecondForm (A.phaseRealChartMap i e.symm F) dy dy x ≠ 0 ∧
    normalize (realSecondForm (A.phaseRealChartMap i e.symm F) dy dy x) ≠ -normal x
  tensor : A.bundleRestore A.tensorTriv i
    (fun y => fiberFromThree (localizedTensorPullback e cutoff (fun q => ![(amplitude (baseEquiv q))^2,0,0]) y)) =
      fun p => (amp p)^2 • SmoothingAtlas.phaseDifferentialSquare phi p
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem supported_primitive_patch (i : A.centers) {F : M → Space}
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    (houter : ∀ j p, p ∈ tsupport (A.weight j) → A.outer j =ᶠ[𝓝 p] (fun _ => 1))
    (hcover : (A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {D : Set M} (hDs : closure D ⊆ (surfacePhaseChart (i : M) e).source)
    (hactive : ∀ p ∈ closure D, A.weight i p ≠ 0)
    {amp phi : M → ℝ} (hamp : ContMDiff planeModel 𝓘(ℝ) ∞ amp)
    (hamp0 : ∀ p, 0 ≤ amp p) (hamppos : ∀ p, 0 < amp p ↔ p ∈ D)
    (hphi : ∀ p ∈ D, phi =ᶠ[𝓝 p] (fun q => (e (chart (i : M) q)) 0))
    {V U : Set SmallModes.Base} (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hDV : (surfacePhaseChart (i : M) e) '' closure D ⊆ V)
    (heV : MapsTo e e.source (baseEquiv ⁻¹' V))
    (hU : IsOpen U) (hVU : closure V ⊆ U)
    {n : SmallModes.Base → NormalFrame.Vec} (hn : ContDiffOn ℝ ∞ n U)
    (hI : ∀ x ∈ U, Function.Injective (fderiv ℝ (A.phaseRealChartMap i e.symm F) x))
    (hN : ∀ x ∈ U, coordDeriv dx (A.phaseRealChartMap i e.symm F) x ⬝ᵥ n x = 0 ∧
      coordDeriv dy (A.phaseRealChartMap i e.symm F) x ⬝ᵥ n x = 0 ∧ n x ⬝ᵥ n x = 1)
    (hH : ∀ x ∈ U, 0 < coordinateMetricHessian
      (inducedCoordinateMetric (A.phaseRealChartMap i e.symm F)) Prod.fst x dy dy)
    (hb : ∀ x ∈ closure V \ (surfacePhaseChart (i : M) e) '' D,
      realSecondForm (A.phaseRealChartMap i e.symm F) dy dy x ≠ 0 ∧
      normalize (realSecondForm (A.phaseRealChartMap i e.symm F) dy dy x) ≠ -n x) :
    Nonempty (SupportedPrimitivePatch A i e F amp phi D) := by
  obtain ⟨K,hK,hKt,hs,hKA,hDK,hKa,χ,hχ,hχc,hχs,hχone,a,ha,ha0,haf,hapos,haoff,htensor⟩ :=
    A.constructed_primitive_support i e he hi hDs hactive hamp hamp0 hamppos hphi
  have hKS : K ⊆ (phaseWindow hV : Set JetPolynomial.Base) := by
    apply A.phaseSupport_window i e hKt hKA hV
    rwa [hs]
  refine ⟨{
    phase_smooth := he, inverse_smooth := hi,
    outer := houter, cover := hcover, cutoff := χ, cutoff_smooth := hχ,
    cutoff_compact := hχc, cutoff_source := hχs, amplitude := a, amplitude_smooth := ha,
    amplitude_nonneg := ha0, amplitude_surface := haf, amplitude_positive := hapos,
    compactSet := K, compact := hK, target := hKt, support := hs, inverse_support := hKA,
    cutoff_one := hχone, amplitude_off := haoff, compact_active := hKa,
    closed_coordinates := hDK, source_closed := hDs, active_closed := hactive,
    window := phaseWindow hV, window_compact := phaseWindow_compact hV hVc,
    phase_window := heV, support_window := hKS, region := closure V, region_compact := hVc,
    window_region := ?_, openRegion := U, open_region := hU, region_open := hVU,
    normal := n, normal_smooth := hn, immersion := hI, normal_properties := hN,
    convexity := hH, boundary := ?_, tensor := htensor }⟩
  · rw [phaseWindow_real_closure]
  · intro x hx ha0x
    apply hb x ⟨hx,?_⟩
    intro hin
    have hp := (hapos x).mpr hin
    rw [ha0x] at hp
    exact lt_irrefl _ hp
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates SmallModes RealModes PhaseGeometry VelocityFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (B : SmoothingAtlas M)
theorem construct_supported_primitive_patch (j : B.centers)
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    (n : PreferredNormal F)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {D : Set M} (hD : IsOpen D) (hqD : (j : M) ∈ D)
    (hDs : closure D ⊆ (surfacePhaseChart (j : M) e).source)
    {Ω : Set Base} (hΩ : IsOpen Ω)
    (hDΩ : (surfacePhaseChart (j : M) e) '' closure D ⊆ Ω)
    (hΩe : Ω ⊆ (surfacePhaseChart (j : M) e).target)
    (hactive : ∀ x ∈ Ω, B.weight j ((surfacePhaseChart (j : M) e).symm x) ≠ 0)
    {localPhase : Base → ℝ} (hlocalPhase : ContDiff ℝ ∞ localPhase)
    (hphase : ∀ x, (JetPolynomial.realPhaseChart e x).1 = localPhase x)
    (hconvex : ∀ x ∈ Ω, ∀ v : Base, v ≠ 0 →
      0 < coordinateMetricHessian (coordinateMetric g (j : M)) localPhase
        (coordinateChart (j : M) ((surfacePhaseChart (j : M) e).symm x)) v v)
    (hboundary : ∀ x ∈ frontier ((surfacePhaseChart (j : M) e) '' D),
      realSecondForm (B.phaseRealChartMap j e.symm F) dy dy x ≠ 0 ∧
      normalize (realSecondForm (B.phaseRealChartMap j e.symm F) dy dy x) ≠ -n.inPhase (j : M) e x)
    {amp phi : M → ℝ} (hamp : ContMDiff planeModel 𝓘(ℝ) ∞ amp)
    (hamp0 : ∀ p, 0 ≤ amp p) (hamppos : ∀ p, 0 < amp p ↔ p ∈ D)
    (hphi : ∀ p ∈ D, phi =ᶠ[𝓝 p] (fun q => (e (chart (j : M) q)) 0)) :
    ∃ (A : SmoothingAtlas M) (i : A.centers)
      (f : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base),
      (i : M) = (j : M) ∧ (∀ x, f x = e x) ∧ (∀ x, f.symm x = e.symm x) ∧
      Nonempty (SupportedPrimitivePatch A i f F amp phi D) := by
  obtain ⟨V,A,i,f,U,hV,hVc,hDV,hVΩ,hij,hfe,hfi,hfs,hfis,hw,houter,hcover,hsource,hDf,
      hU,hVU,_hUΩ,hn,hI,hN,hH,hb⟩ := B.adapted_primitive_geometry j hF n e he hi
    hD hqD hDs hΩ hDΩ hΩe hactive hlocalPhase hphase hconvex hboundary
  have hE : (surfacePhaseChart (i : M) f : M → Base) = surfacePhaseChart (j : M) e := by
    funext p
    simp only [surfacePhaseChart_apply,hij,hfe]
  have hph : (fun q => (f (chart (i : M) q)) 0) = (fun q => (e (chart (j : M) q)) 0) := by
    funext p
    rw [hij,hfe]
  refine ⟨A,i,f,hij,hfe,hfi,?_⟩
  apply A.supported_primitive_patch i f hfs hfis houter hcover hDf
    (fun p hp => (hw p hp).ne') hamp hamp0 hamppos
    (by simpa only [hph] using hphi) hV hVc
    (by simpa only [hE] using hDV) hsource hU hVU hn hI hN hH
  simpa only [hE] using hb
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates SmallModes RealModes PhaseGeometry VelocityFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
namespace PhaseBoundaryCurve
variable {B : SmoothingAtlas M} (c : PhaseBoundaryCurve B)
theorem supported_circular_patch
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    (n : PreferredNormal F) {r r₀ R : ℝ} (hr : 0 < r)
    (hrr₀ : r^2 < r₀^2) (hrR : r < R)
    (hpos : ∀ p, 0 < B.weight c.index p ↔ p ∈ circularCoordinateDisk (c.index : M) r₀)
    (hreg : circularCoordinateRegion (c.index : M) r ⊆ (coordinateChart (c.index : M)).target)
    (hfront : c.carrier = circularBoundary (c.index : M) r)
    (hcover : ∀ x ∈ circularCoordinateRegion (c.index : M) r, baseEquiv.symm x ∈ c.phase.source)
    {localPhase : Base → ℝ} (hlocalPhase : ContDiff ℝ ∞ localPhase)
    (hphase : ∀ x, (JetPolynomial.realPhaseChart c.phase x).1 = localPhase x)
    (hconvex : ∀ p ∈ tsupport (B.weight c.index),
      ‖coordinateChart (c.index : M) p-coordinateChart (c.index : M) (c.index : M)‖ ≤ R →
      ∀ v : Base, v ≠ 0 → 0 < coordinateMetricHessian (coordinateMetric g (c.index : M))
        localPhase (coordinateChart (c.index : M) p) v v)
    (hboundary : ∀ p ∈ c.carrier, c.second F p ≠ 0 ∧
      spaceCoordinates (n.vector p) ≠ -normalize (c.second F p))
    {amp phi : M → ℝ} (hamp : ContMDiff planeModel 𝓘(ℝ) ∞ amp)
    (hamp0 : ∀ p, 0 ≤ amp p)
    (hamppos : ∀ p, 0 < amp p ↔ p ∈ circularCoordinateDisk (c.index : M) r)
    (hphi : ∀ p ∈ circularCoordinateDisk (c.index : M) r,
      phi =ᶠ[𝓝 p] (fun q => (c.phase (chart (c.index : M) q)) 0)) :
    ∃ (A : SmoothingAtlas M) (i : A.centers)
      (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base),
      (i : M) = (c.index : M) ∧ (∀ x, e x = c.phase x) ∧ (∀ x, e.symm x = c.phase.symm x) ∧
      Nonempty (SupportedPrimitivePatch A i e F amp phi (circularCoordinateDisk (c.index : M) r)) := by
  let D := circularCoordinateDisk (c.index : M) r
  have hD : IsOpen D := circularCoordinateDisk_open (c.index : M) r
  have hDs : closure D ⊆ (surfacePhaseChart (c.index : M) c.phase).source :=
    B.circular_closed_disk_phase_source c.index hr hreg c.phase hcover
  have hDj : (c.index : M) ∈ D := by
    refine ⟨?_,?_⟩
    · rw [coordinateChart_source]
      exact mem_chart_source Plane (c.index : M)
    · change circularRadiusSquared (coordinateChart (c.index : M) (c.index : M))
        (coordinateChart (c.index : M) (c.index : M)) < r^2
      simp only [circularRadiusSquared,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero]
      exact sq_pos_of_pos hr
  have hclosed (p : M) (hp : p ∈ closure D) :
      p ∈ (coordinateChart (c.index : M)).source ∧
        circularRadiusSquared (coordinateChart (c.index : M) (c.index : M))
          (coordinateChart (c.index : M) p) ≤ r^2 := by
    have hc : closure D = circularDiskClosure (c.index : M) r :=
      circularCoordinateDisk_closure (c.index : M) hr hreg
    exact (circularDiskClosure_iff (c.index : M) hreg p).mp (hc ▸ hp)
  have hw (p : M) (hp : p ∈ closure D) : B.weight c.index p ≠ 0 := by
    apply ne_of_gt ((hpos p).mpr ?_)
    exact ⟨(hclosed p hp).1,((hclosed p hp).2).trans_lt hrr₀⟩
  have hsmall (p : M) (hp : p ∈ closure D) :
      ‖coordinateChart (c.index : M) p-coordinateChart (c.index : M) (c.index : M)‖ < R := by
    have hh := circularRadiusSquared_le_norm (hclosed p hp).2
    rw [abs_of_pos hr] at hh
    exact hh.trans_lt hrR
  obtain ⟨Ω,hΩ,hDΩ,hΩe,hΩprop⟩ := B.phase_metric_region c.index c.phase hDs hw hsmall
  have hcv : ∀ x ∈ Ω, ∀ v : Base, v ≠ 0 →
      0 < coordinateMetricHessian (coordinateMetric g (c.index : M)) localPhase
        (coordinateChart (c.index : M) ((surfacePhaseChart (c.index : M) c.phase).symm x)) v v := by
    intro x hx v hv
    exact hconvex _ (subset_tsupport _ (hΩprop x hx).1) (hΩprop x hx).2.le v hv
  have hb := c.frontier_avoidance hD hDs
    (hfront.trans (circularCoordinateDisk_frontier (c.index : M) hr hreg).symm) n hboundary
  exact B.construct_supported_primitive_patch c.index hF n c.phase c.smooth c.inverse_smooth
    hD hDj hDs hΩ hDΩ hΩe (fun x hx => (hΩprop x hx).1)
    hlocalPhase hphase hcv hb hamp hamp0 hamppos hphi
end PhaseBoundaryCurve
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Matrix Topology
namespace ClosedSurfaceR4.RealModes
open SmallModes
private lemma scalar_partial_smooth_MetricGaussBound {f : Base → ℝ} (hf : ContDiff ℝ ∞ f) (v : Base) :
    ContDiff ℝ ∞ (coordDeriv v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const
private lemma inverseMetricPair_continuousOn {U : Set Base}
    {E F G a b c d : Base → ℝ} (hE : ContinuousOn E U) (hF : ContinuousOn F U)
    (hG : ContinuousOn G U) (ha : ContinuousOn a U) (hb : ContinuousOn b U)
    (hc : ContinuousOn c U) (hd : ContinuousOn d U)
    (hdet : ∀ x ∈ U, E x*G x-(F x)^2 ≠ 0) :
    ContinuousOn (fun x => inverseMetricPair (E x) (F x) (G x) (a x) (b x) (c x) (d x)) U :=
  ((((hG.mul ha).mul hc).sub (hF.mul ((ha.mul hd).add (hb.mul hc)))).add
    ((hE.mul hb).mul hd)).div ((hE.mul hG).sub (hF.pow 2)) hdet
lemma coordinateGauss_continuousOn {U : Set Base} {E F G : Base → ℝ}
    (hE : ContDiff ℝ ∞ E) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hdet : ∀ x ∈ U, E x*G x-(F x)^2 ≠ 0) :
    ContinuousOn (coordinateGauss E F G) U := by
  have he₁ := (scalar_partial_smooth_MetricGaussBound hE dx).continuous.continuousOn (s := U)
  have he₂ := (scalar_partial_smooth_MetricGaussBound hE dy).continuous.continuousOn (s := U)
  have hf₁ := (scalar_partial_smooth_MetricGaussBound hF dx).continuous.continuousOn (s := U)
  have hf₂ := (scalar_partial_smooth_MetricGaussBound hF dy).continuous.continuousOn (s := U)
  have hg₁ := (scalar_partial_smooth_MetricGaussBound hG dx).continuous.continuousOn (s := U)
  have hg₂ := (scalar_partial_smooth_MetricGaussBound hG dy).continuous.continuousOn (s := U)
  have hraw : ContinuousOn (fun p => (2*coordDeriv dx (coordDeriv dy F) p-
      coordDeriv dy (coordDeriv dy E) p-coordDeriv dx (coordDeriv dx G) p)/2) U := by
    exact ((continuousOn_const.mul
      (scalar_partial_smooth_MetricGaussBound (scalar_partial_smooth_MetricGaussBound hF dy) dx).continuous.continuousOn).sub
      (scalar_partial_smooth_MetricGaussBound (scalar_partial_smooth_MetricGaussBound hE dy) dy).continuous.continuousOn |>.sub
      (scalar_partial_smooth_MetricGaussBound (scalar_partial_smooth_MetricGaussBound hG dx) dx).continuous.continuousOn).div_const 2
  exact (hraw.sub (inverseMetricPair_continuousOn hE.continuous.continuousOn
    hF.continuous.continuousOn hG.continuous.continuousOn (he₁.div_const 2)
    (hf₁.sub (he₂.div_const 2)) (hf₂.sub (hg₁.div_const 2)) (hg₂.div_const 2) hdet)).add
    (inverseMetricPair_continuousOn hE.continuous.continuousOn
      hF.continuous.continuousOn hG.continuous.continuousOn (he₂.div_const 2)
      (hg₁.div_const 2) (he₂.div_const 2) (hg₁.div_const 2) hdet)
theorem compact_metric_gauss_bound {C : Set Base} (hC : IsCompact C)
    {E F G : Base → ℝ} (hE : ContDiff ℝ ∞ E) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hdet : ∀ x ∈ C, E x*G x-(F x)^2 ≠ 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ H : RField 4, ContDiff ℝ ∞ H → ∀ p ∈ C,
      NormalFrame.gramDet (coordDeriv dx H p) (coordDeriv dy H p) ≠ 0 →
      realMetric H dx dx =ᶠ[𝓝 p] E → realMetric H dx dy =ᶠ[𝓝 p] F →
      realMetric H dy dy =ᶠ[𝓝 p] G →
      |realSecondForm H dx dx p ⬝ᵥ realSecondForm H dy dy p-
        realSecondForm H dx dy p ⬝ᵥ realSecondForm H dx dy p| ≤ K := by
  have hc := coordinateGauss_continuousOn hE hF hG hdet
  obtain ⟨B,hB⟩ := (hC.image_of_continuousOn hc.abs).bddAbove
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro H hH p hp hD he hf hg
  rw [gauss_of_metric_germ hH p hD he hf hg]
  exact (hB (mem_image_of_mem _ hp)).trans (le_max_right _ _)
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open RealModes SurfaceJetCoordinates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem compact_phase_gauss_bound (i : A.centers)
    {T : JetPolynomial.Base → JetPolynomial.Base} (hT : ContDiff ℝ ∞ T)
    (g : SmoothMetric M) {C : Set SmallModes.Base} (hC : IsCompact C)
    (hactive : ∀ x ∈ C, A.chartWeight i (T (baseEquiv.symm x)) ≠ 0)
    (hdet : ∀ x ∈ C, A.phaseMetricRead i T g x 0 * A.phaseMetricRead i T g x 2 -
      (A.phaseMetricRead i T g x 1)^2 ≠ 0) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ F : M → Space, IsSmoothIsometricImmersion M g F → ∀ x ∈ C,
      |coordinateGauss (realMetric (A.phaseRealChartMap i T F) SmallModes.dx SmallModes.dx)
        (realMetric (A.phaseRealChartMap i T F) SmallModes.dx SmallModes.dy)
        (realMetric (A.phaseRealChartMap i T F) SmallModes.dy SmallModes.dy) x| ≤ B := by
  have hm := A.phaseMetricRead_smooth i hT g
  have hc := coordinateGauss_continuousOn (contDiff_pi.mp hm 0) (contDiff_pi.mp hm 1)
    (contDiff_pi.mp hm 2) hdet
  obtain ⟨B,hB⟩ := (hC.image_of_continuousOn hc.abs).bddAbove
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro F hF x hx
  rw [A.phaseGauss_isometry i hT hF (hactive x hx)]
  exact (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Matrix Topology
namespace ClosedSurfaceR4.RealModes
open SmallModes
private lemma scalar_partial_smooth_SmoothMetricGauss {f : Base → ℝ} (hf : ContDiff ℝ ∞ f) (v : Base) :
    ContDiff ℝ ∞ (coordDeriv v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const
private lemma inverseMetricPair_smoothOn {U : Set Base}
    {E F G a b c d : Base → ℝ} (hE : ContDiffOn ℝ ∞ E U) (hF : ContDiffOn ℝ ∞ F U)
    (hG : ContDiffOn ℝ ∞ G U) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U)
    (hdet : ∀ x ∈ U, E x*G x-(F x)^2 ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => inverseMetricPair (E x) (F x) (G x) (a x) (b x) (c x) (d x)) U :=
  ((((hG.mul ha).mul hc).sub (hF.mul ((ha.mul hd).add (hb.mul hc)))).add
    ((hE.mul hb).mul hd)).div ((hE.mul hG).sub (hF.pow 2)) hdet
lemma coordinateGauss_smoothOn {U : Set Base} {E F G : Base → ℝ}
    (hE : ContDiff ℝ ∞ E) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hdet : ∀ x ∈ U, E x*G x-(F x)^2 ≠ 0) :
    ContDiffOn ℝ ∞ (coordinateGauss E F G) U := by
  have he₁ := (scalar_partial_smooth_SmoothMetricGauss hE dx).contDiffOn (s := U)
  have he₂ := (scalar_partial_smooth_SmoothMetricGauss hE dy).contDiffOn (s := U)
  have hf₁ := (scalar_partial_smooth_SmoothMetricGauss hF dx).contDiffOn (s := U)
  have hf₂ := (scalar_partial_smooth_SmoothMetricGauss hF dy).contDiffOn (s := U)
  have hg₁ := (scalar_partial_smooth_SmoothMetricGauss hG dx).contDiffOn (s := U)
  have hg₂ := (scalar_partial_smooth_SmoothMetricGauss hG dy).contDiffOn (s := U)
  have hraw : ContDiffOn ℝ ∞ (fun p => (2*coordDeriv dx (coordDeriv dy F) p-
      coordDeriv dy (coordDeriv dy E) p-coordDeriv dx (coordDeriv dx G) p)/2) U := by
    exact ((contDiffOn_const.mul
      (scalar_partial_smooth_SmoothMetricGauss (scalar_partial_smooth_SmoothMetricGauss hF dy) dx).contDiffOn).sub
      (scalar_partial_smooth_SmoothMetricGauss (scalar_partial_smooth_SmoothMetricGauss hE dy) dy).contDiffOn |>.sub
      (scalar_partial_smooth_SmoothMetricGauss (scalar_partial_smooth_SmoothMetricGauss hG dx) dx).contDiffOn).div_const 2
  exact (hraw.sub (inverseMetricPair_smoothOn hE.contDiffOn
    hF.contDiffOn hG.contDiffOn (he₁.div_const 2)
    (hf₁.sub (he₂.div_const 2)) (hf₂.sub (hg₁.div_const 2)) (hg₂.div_const 2) hdet)).add
    (inverseMetricPair_smoothOn hE.contDiffOn
      hF.contDiffOn hG.contDiffOn (he₂.div_const 2)
      (hg₁.div_const 2) (he₂.div_const 2) (hg₁.div_const 2) hdet)
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open RealModes SurfaceJetCoordinates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem phase_gauss_representative (i : A.centers)
    {T : JetPolynomial.Base → JetPolynomial.Base} (hT : ContDiff ℝ ∞ T)
    (g : SmoothMetric M) {C : Set SmallModes.Base} (hC : IsCompact C)
    (hactive : ∀ x ∈ C, A.chartWeight i (T (baseEquiv.symm x)) ≠ 0)
    (hdet : ∀ x ∈ C, A.phaseMetricRead i T g x 0 * A.phaseMetricRead i T g x 2 -
      (A.phaseMetricRead i T g x 1)^2 ≠ 0) :
    ∃ V : Set SmallModes.Base, IsOpen V ∧ C ⊆ V ∧
    ∃ k : SmallModes.Base → ℝ, ContDiff ℝ ∞ k ∧
      (∀ x ∈ V, k x = coordinateGauss (fun y => A.phaseMetricRead i T g y 0)
        (fun y => A.phaseMetricRead i T g y 1) (fun y => A.phaseMetricRead i T g y 2) x) ∧
    ∃ B : ℝ, 1 ≤ B ∧ (∀ x ∈ C, |k x| ≤ B) ∧
      ∀ F : M → Space, IsSmoothIsometricImmersion M g F → ∀ x ∈ C,
        coordinateGauss (realMetric (A.phaseRealChartMap i T F) SmallModes.dx SmallModes.dx)
          (realMetric (A.phaseRealChartMap i T F) SmallModes.dx SmallModes.dy)
          (realMetric (A.phaseRealChartMap i T F) SmallModes.dy SmallModes.dy) x = k x := by
  let D := fun x => A.phaseMetricRead i T g x 0 * A.phaseMetricRead i T g x 2 -
    (A.phaseMetricRead i T g x 1)^2
  let U : Set SmallModes.Base := {x | D x ≠ 0}
  have hm := A.phaseMetricRead_smooth i hT g
  have hd : Continuous D := ((contDiff_pi.mp hm 0).mul (contDiff_pi.mp hm 2) |>.sub
    ((contDiff_pi.mp hm 1).pow 2)).continuous
  have hU : IsOpen U := isOpen_ne.preimage hd
  have hCU : C ⊆ U := hdet
  have hkg := coordinateGauss_smoothOn (contDiff_pi.mp hm 0) (contDiff_pi.mp hm 1)
    (contDiff_pi.mp hm 2) (show ∀ x ∈ U, D x ≠ 0 from fun _ hx => hx)
  obtain ⟨V,hV,hCV,_,k,hk,heq⟩ := CollarVelocity.compact_smooth_extension hC hU hCU hkg
  obtain ⟨B,hB⟩ := (hC.image hk.continuous.abs).bddAbove
  refine ⟨V,hV,hCV,k,hk,heq,max 1 B,le_max_left _ _,?_,?_⟩
  · intro x hx
    exact (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  · intro F hF x hx
    rw [A.phaseGauss_isometry i hT hF (hactive x hx)]
    exact (heq (hCV hx)).symm
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
namespace ClosedSurfaceR4
variable {X ι κ : Type*} [TopologicalSpace X] [T2Space X] [Fintype ι] [Fintype κ]
theorem finite_crossing_neighborhoods (x : ι → X) (hx : Function.Injective x)
    (left right : ι → κ) (C : κ → Set X) (hC : ∀ k, IsClosed (C k))
    (honly : ∀ i k, x i ∈ C k → k = left i ∨ k = right i)
    (V : ι → Set X) (hV : ∀ i, IsOpen (V i)) (hxV : ∀ i, x i ∈ V i) :
    ∃ O : ι → Set X, (∀ i, IsOpen (O i)) ∧ (∀ i, x i ∈ O i) ∧
      (∀ i, O i ⊆ V i) ∧ Pairwise (fun i j => Disjoint (O i) (O j)) ∧
      ∀ i k y, y ∈ O i → y ∈ C k → k = left i ∨ k = right i := by
  classical
  obtain ⟨W,hW,hdisj⟩ := (Set.finite_range x).t2_separation
  let O : ι → Set X := fun i => W (x i) ∩ V i ∩
    ⋂ k : κ, if k = left i ∨ k = right i then univ else (C k)ᶜ
  have hopen (i : ι) : IsOpen (O i) := by
    apply ((hW (x i)).2.inter (hV i)).inter
    apply isOpen_iInter_of_finite
    intro k
    split_ifs
    · exact isOpen_univ
    · exact (hC k).isOpen_compl
  have hmem (i : ι) : x i ∈ O i := by
    refine ⟨⟨(hW (x i)).1,hxV i⟩,?_⟩
    apply mem_iInter.mpr
    intro k
    split_ifs with h
    · trivial
    · exact fun hc => h (honly i k hc)
  refine ⟨O,hopen,hmem,(fun i y hy => hy.1.2),?_,?_⟩
  · intro i j hij
    exact (hdisj (mem_range_self i) (mem_range_self j) (fun h => hij (hx h))).mono
      (fun y hy => hy.1.1) (fun y hy => hy.1.1)
  · intro i k y hy hyC
    by_contra h
    have hy' := mem_iInter.mp hy.2 k
    simp only [h,ite_false,mem_compl_iff] at hy'
    exact hy' hyC
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.VelocityFrame
variable {E F ι : Type*}
public def finiteDisjointAdjustment [AddCommGroup F] (s : Finset ι) (n : E → F) (g : ι → E → F) : E → F :=
  fun x => n x + ∑ i ∈ s, (g i x - n x)
lemma finiteDisjointAdjustment_smoothOn
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Finset ι} {n : E → F}
    {g : ι → E → F} {U : Set E} (hn : ContDiffOn ℝ ∞ n U)
    (hg : ∀ i ∈ s, ContDiffOn ℝ ∞ (g i) U) :
    ContDiffOn ℝ ∞ (finiteDisjointAdjustment s n g) U := by
  exact hn.add (ContDiffOn.sum fun i hi => (hg i hi).sub hn)
lemma finiteDisjointAdjustment_of_mem [AddCommGroup F] [DecidableEq ι] {s : Finset ι} {n : E → F}
    {g : ι → E → F} {O : ι → Set E}
    (hdisj : (↑s : Set ι).Pairwise fun i j => Disjoint (O i) (O j))
    (hext : ∀ i ∈ s, ∀ x ∉ O i, g i x = n x)
    {i : ι} (hi : i ∈ s) {x : E} (hx : x ∈ O i) :
    finiteDisjointAdjustment s n g x = g i x := by
  have hz : ∀ j ∈ s, j ≠ i → g j x-n x = 0 := by
    intro j hj hji
    apply sub_eq_zero.mpr
    apply hext j hj x
    intro hxj
    exact Set.disjoint_left.mp (hdisj hj hi hji) hxj hx
  unfold finiteDisjointAdjustment
  rw [Finset.sum_eq_single i (fun j hj hji => hz j hj hji) (by simp [hi])]
  abel
lemma finiteDisjointAdjustment_of_exterior [AddCommGroup F] {s : Finset ι} {n : E → F}
    {g : ι → E → F} {O : ι → Set E}
    (hext : ∀ i ∈ s, ∀ x ∉ O i, g i x = n x)
    {x : E} (hx : ∀ i ∈ s, x ∉ O i) :
    finiteDisjointAdjustment s n g x = n x := by
  unfold finiteDisjointAdjustment
  have hz : ∑ i ∈ s, (g i x-n x) = 0 := Finset.sum_eq_zero fun i hi => by
    rw [hext i hi x (hx i hi),sub_self]
  rw [hz,add_zero]
lemma finiteDisjointAdjustment_property [AddCommGroup F] [DecidableEq ι] {s : Finset ι} {n : E → F}
    {g : ι → E → F} {O : ι → Set E} {U : Set E} {P : E → F → Prop}
    (hdisj : (↑s : Set ι).Pairwise fun i j => Disjoint (O i) (O j))
    (hext : ∀ i ∈ s, ∀ x ∉ O i, g i x = n x)
    (hn : ∀ x ∈ U, P x (n x))
    (hg : ∀ i ∈ s, ∀ x ∈ U ∩ O i, P x (g i x)) :
    ∀ x ∈ U, P x (finiteDisjointAdjustment s n g x) := by
  intro x hx
  by_cases hex : ∃ i ∈ s, x ∈ O i
  · obtain ⟨i,hi,hxi⟩ := hex
    rw [finiteDisjointAdjustment_of_mem hdisj hext hi hxi]
    exact hg i hi x ⟨hx,hxi⟩
  · have hout : ∀ i ∈ s, x ∉ O i := by
      intro i hi hxi
      exact hex ⟨i,hi,hxi⟩
    rw [finiteDisjointAdjustment_of_exterior hext hout]
    exact hn x hx
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame
lemma unit_not_negative_normalize {n p : Vec} (hp : 0 < p ⬝ᵥ n) :
    n ≠ -normalize p := by
  intro he
  have h := normalize_dot_pos hp
  rw [he,dotProduct_neg,normalize_unit (nonzero_of_dot_pos hp)] at h
  norm_num at h
theorem admissible_crossing_path {n p q : Vec} (hn : n ⬝ᵥ n = 1)
    (hchoice : (0 < p ⬝ᵥ n ∧ 0 < q ⬝ᵥ n) ∨
      (0 < p ⬝ᵥ q ∧ ∃ m : Vec, n ⬝ᵥ m = 0 ∧ 0 < p ⬝ᵥ m ∧ 0 < q ⬝ᵥ m)) :
    ∃ γ : ℝ → Vec, ContDiffOn ℝ ∞ γ (Icc (0 : ℝ) 1) ∧ γ 0 = n ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        γ t ⬝ᵥ γ t = 1 ∧ γ t ≠ -normalize p ∧ γ t ≠ -normalize q ∧
        ∀ v : Vec, v ⬝ᵥ n = 0 → v ⬝ᵥ p = 0 → v ⬝ᵥ γ t = 0) ∧
      0 < p ⬝ᵥ γ 1 ∧ 0 < q ⬝ᵥ γ 1 := by
  rcases hchoice with hpos | ⟨hacute,m,hnm,hpm,hqm⟩
  · refine ⟨fun _ => n,contDiffOn_const,rfl,?_,hpos.1,hpos.2⟩
    exact fun _ _ => ⟨hn,unit_not_negative_normalize hpos.1,
      unit_not_negative_normalize hpos.2,fun _ hv _ => hv⟩
  · let γ : ℝ → Vec := fun t => first n (normalize p) t
    have hγ : ContDiffOn ℝ ∞ γ (Icc (0 : ℝ) 1) := by
      intro t ht
      exact (crossing_normal_path_smoothAt
        (n := fun _ : ℝ => n) (p := fun _ : ℝ => p) (m := fun _ : ℝ => m)
        contDiffAt_const contDiffAt_const contDiffAt_id hn hnm hpm ht).contDiffWithinAt
    refine ⟨γ,hγ,first_zero hn,?_,?_⟩
    · intro t ht
      obtain ⟨hunit,hp,hq⟩ := crossing_normal_path hn hnm hpm hqm ht
      refine ⟨hunit,hp,hq,?_⟩
      intro v hvn hvp
      change v ⬝ᵥ normalize (blend n (normalize p) t) = 0
      apply dot_normalize_zero
      simp only [blend,dotProduct_add,dotProduct_smul,smul_eq_mul,hvn,
        show v ⬝ᵥ normalize p = 0 from dot_normalize_zero hvp,mul_zero,add_zero]
    · exact crossing_normal_path_endpoint hpm hacute
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Matrix Topology
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem supported_crossing_adjustment {U W : Set E} (hU : IsOpen U) (hW : IsOpen W)
    (hWU : W ⊆ U) {n p q m : E → Vec} {χ : E → ℝ}
    (hn : ContDiffOn ℝ ∞ n U) (hp : ContDiffOn ℝ ∞ p W)
    (hχ : ContDiff ℝ ∞ χ) (hχrange : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hχsupport : tsupport χ ⊆ W) (hnunit : ∀ x ∈ U, n x ⬝ᵥ n x = 1)
    (hgeom : ∀ x ∈ W, n x ⬝ᵥ m x = 0 ∧ 0 < p x ⬝ᵥ m x ∧
      0 < q x ⬝ᵥ m x ∧ 0 < p x ⬝ᵥ q x) :
    let g := fun x => first (n x) (normalize (p x)) (χ x)
    ContDiffOn ℝ ∞ g U ∧
      (∀ x ∈ U, g x ⬝ᵥ g x = 1) ∧
      (∀ x ∈ U, x ∉ tsupport χ → g x = n x) ∧
      (∀ x ∈ W, g x ≠ -normalize (p x) ∧ g x ≠ -normalize (q x)) ∧
      (∀ x ∈ W, χ x = 1 → 0 < p x ⬝ᵥ g x ∧ 0 < q x ⬝ᵥ g x) ∧
      (∀ x ∈ U, ∀ v : Vec, v ⬝ᵥ n x = 0 → v ⬝ᵥ p x = 0 → v ⬝ᵥ g x = 0) := by
  dsimp only
  have hzero (x : E) (hx : x ∉ tsupport χ) : χ x = 0 := by
    by_contra he
    exact hx (subset_tsupport χ (Function.mem_support.mpr he))
  have heq (x : E) (hxU : x ∈ U) (hx : x ∉ tsupport χ) :
      first (n x) (normalize (p x)) (χ x) = n x := by
    rw [hzero x hx,first_zero (hnunit x hxU)]
  refine ⟨?_,?_,heq,?_,?_,?_⟩
  · intro x hxU
    by_cases hxW : x ∈ W
    · exact (crossing_normal_path_smoothAt
        (hn.contDiffAt (hU.mem_nhds hxU)) (hp.contDiffAt (hW.mem_nhds hxW))
        hχ.contDiffAt (hnunit x hxU) (hgeom x hxW).1 (hgeom x hxW).2.1
        (hχrange x)).contDiffWithinAt
    · have hx : x ∉ tsupport χ := fun h => hxW (hχsupport h)
      apply ((hn.contDiffAt (hU.mem_nhds hxU)).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx,hU.mem_nhds hxU] with y hy hyU
      simp only [Pi.zero_apply] at hy
      rw [hy,first_zero (hnunit y hyU)]
  · intro x hxU
    by_cases hxW : x ∈ W
    · exact (crossing_normal_path (hnunit x hxU) (hgeom x hxW).1
        (hgeom x hxW).2.1 (hgeom x hxW).2.2.1 (hχrange x)).1
    · rw [heq x hxU (fun h => hxW (hχsupport h))]
      exact hnunit x hxU
  · intro x hx
    exact (crossing_normal_path (hnunit x (hWU hx)) (hgeom x hx).1
      (hgeom x hx).2.1 (hgeom x hx).2.2.1 (hχrange x)).2
  · intro x hx hχx
    rw [hχx]
    exact crossing_normal_path_endpoint (hgeom x hx).2.1 (hgeom x hx).2.2.2
  · intro x _ v hvn hvp
    change v ⬝ᵥ normalize (blend (n x) (normalize (p x)) (χ x)) = 0
    apply dot_normalize_zero
    simp only [blend,dotProduct_add,dotProduct_smul,smul_eq_mul,hvn,
      show v ⬝ᵥ normalize (p x) = 0 from dot_normalize_zero hvp,mul_zero,add_zero]
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Matrix Topology
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem crossing_halfplane_neighborhood {U : Set E} (hU : IsOpen U)
    {n p q : E → Vec} (hn : ContDiffOn ℝ ∞ n U)
    (hp : ContDiffOn ℝ ∞ p U) (hq : ContDiffOn ℝ ∞ q U)
    (hunit : ∀ x ∈ U, n x ⬝ᵥ n x = 1) {x : E} (hx : x ∈ U) {w : Vec}
    (hnw : n x ⬝ᵥ w = 0) (hpw : 0 < p x ⬝ᵥ w) (hqw : 0 < q x ⬝ᵥ w)
    (hpq : 0 < p x ⬝ᵥ q x) :
    ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∃ m : E → Vec, ContDiffOn ℝ ∞ m U ∧
        ∀ y ∈ W, n y ⬝ᵥ m y = 0 ∧ 0 < p y ⬝ᵥ m y ∧
          0 < q y ⬝ᵥ m y ∧ 0 < p y ⬝ᵥ q y := by
  let m : E → Vec := fun y => w-(n y ⬝ᵥ w) • n y
  have hm : ContDiffOn ℝ ∞ m U :=
    contDiffOn_const.sub ((dot_smoothOn hn contDiffOn_const).smul hn)
  have hmx : m x = w := by simp [m,hnw]
  have hP : ∀ᶠ y in 𝓝 x, 0 < p y ⬝ᵥ m y :=
    ((dot_smoothOn hp hm).contDiffAt (hU.mem_nhds hx)).continuousAt
      (Ioi_mem_nhds (by simpa only [hmx] using hpw))
  have hQ : ∀ᶠ y in 𝓝 x, 0 < q y ⬝ᵥ m y :=
    ((dot_smoothOn hq hm).contDiffAt (hU.mem_nhds hx)).continuousAt
      (Ioi_mem_nhds (by simpa only [hmx] using hqw))
  have hPQ : ∀ᶠ y in 𝓝 x, 0 < p y ⬝ᵥ q y :=
    ((dot_smoothOn hp hq).contDiffAt (hU.mem_nhds hx)).continuousAt (Ioi_mem_nhds hpq)
  have hnb : {y | y ∈ U ∧ 0 < p y ⬝ᵥ m y ∧ 0 < q y ⬝ᵥ m y ∧ 0 < p y ⬝ᵥ q y} ∈ 𝓝 x := by
    filter_upwards [hU.mem_nhds hx,hP,hQ,hPQ] with y hy hyP hyQ hyPQ
    exact ⟨hy,hyP,hyQ,hyPQ⟩
  obtain ⟨W,hsub,hW,hxW⟩ := mem_nhds_iff.mp hnb
  refine ⟨W,hW,hxW,fun y hy => (hsub hy).1,m,hm,?_⟩
  intro y hy
  obtain ⟨hyU,hyP,hyQ,hyPQ⟩ := hsub hy
  refine ⟨?_,hyP,hyQ,hyPQ⟩
  simp only [m,dotProduct_sub,dotProduct_smul,smul_eq_mul,hunit y hyU,mul_one,sub_self]
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem local_crossing_adjustment {U O : Set E} (hU : IsOpen U) (hO : IsOpen O)
    {n p q : E → Vec} (hn : ContDiffOn ℝ ∞ n U)
    (hp : ContDiffOn ℝ ∞ p U) (hq : ContDiffOn ℝ ∞ q U)
    (hunit : ∀ y ∈ U, n y ⬝ᵥ n y = 1) {x : E} (hx : x ∈ U) (hxO : x ∈ O)
    {w : Vec} (hnw : n x ⬝ᵥ w = 0) (hpw : 0 < p x ⬝ᵥ w)
    (hqw : 0 < q x ⬝ᵥ w) (hpq : 0 < p x ⬝ᵥ q x) :
    ∃ g : E → Vec, ContDiffOn ℝ ∞ g U ∧
      (∀ y ∈ U, g y ⬝ᵥ g y = 1) ∧
      (∀ y ∈ U, y ∉ O → g y = n y) ∧
      (∀ y ∈ U, n y ≠ -normalize (p y) → g y ≠ -normalize (p y)) ∧
      (∀ y ∈ U, n y ≠ -normalize (q y) → g y ≠ -normalize (q y)) ∧
      (∀ y ∈ U, ∀ v : Vec, v ⬝ᵥ n y = 0 → v ⬝ᵥ p y = 0 → v ⬝ᵥ g y = 0) ∧
      0 < p x ⬝ᵥ g x ∧ 0 < q x ⬝ᵥ g x := by
  obtain ⟨W,hW,hxW,hWU,m,_,hgeom⟩ :=
    crossing_halfplane_neighborhood hU hn hp hq hunit hx hnw hpw hqw hpq
  obtain ⟨χ,hχ,_,hχrange,hχsupport,hχone⟩ := CollarVelocity.compact_cutoff
    (isCompact_singleton : IsCompact ({x} : Set E)) (hW.inter hO)
    (by intro y hy; simpa only [mem_inter_iff,mem_singleton_iff.mp hy] using And.intro hxW hxO)
  have hs : tsupport χ ⊆ W := hχsupport.trans inter_subset_left
  obtain ⟨hg,hgu,hge,hga,hgpos,hgperp⟩ := supported_crossing_adjustment hU hW hWU
    hn (hp.mono hWU) hχ hχrange hs hunit hgeom
  let g : E → Vec := fun y => first (n y) (normalize (p y)) (χ y)
  have hpos := hgpos x hxW (hχone x (mem_singleton x))
  refine ⟨g,hg,hgu,?_,?_,?_,hgperp,hpos⟩
  · intro y hy hyO
    exact hge y hy (fun h => hyO (hχsupport h).2)
  · intro y hy hanti
    by_cases hyW : y ∈ W
    · exact (hga y hyW).1
    · exact fun he => hanti ((hge y hy (fun h => hyW (hs h))).symm.trans he)
  · intro y hy hanti
    by_cases hyW : y ∈ W
    · exact (hga y hyW).2
    · exact fun he => hanti ((hge y hy (fun h => hyW (hs h))).symm.trans he)
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem local_crossing_adjustment_of_choice {U O : Set E} (hU : IsOpen U) (hO : IsOpen O)
    {n p q : E → Vec} (hn : ContDiffOn ℝ ∞ n U)
    (hp : ContDiffOn ℝ ∞ p U) (hq : ContDiffOn ℝ ∞ q U)
    (hunit : ∀ y ∈ U, n y ⬝ᵥ n y = 1) {x : E} (hx : x ∈ U) (hxO : x ∈ O)
    (hchoice : (0 < p x ⬝ᵥ n x ∧ 0 < q x ⬝ᵥ n x) ∨
      (0 < p x ⬝ᵥ q x ∧ ∃ w : Vec, n x ⬝ᵥ w = 0 ∧
        0 < p x ⬝ᵥ w ∧ 0 < q x ⬝ᵥ w)) :
    ∃ g : E → Vec, ContDiffOn ℝ ∞ g U ∧
      (∀ y ∈ U, g y ⬝ᵥ g y = 1) ∧
      (∀ y ∈ U, y ∉ O → g y = n y) ∧
      (∀ y ∈ U, n y ≠ -normalize (p y) → g y ≠ -normalize (p y)) ∧
      (∀ y ∈ U, n y ≠ -normalize (q y) → g y ≠ -normalize (q y)) ∧
      (∀ y ∈ U, ∀ v : Vec, v ⬝ᵥ n y = 0 → v ⬝ᵥ p y = 0 → v ⬝ᵥ g y = 0) ∧
      0 < p x ⬝ᵥ g x ∧ 0 < q x ⬝ᵥ g x := by
  rcases hchoice with hpos | ⟨hpq,w,hnw,hpw,hqw⟩
  · exact ⟨n,hn,hunit,fun _ _ _ => rfl,fun _ _ h => h,fun _ _ h => h,
      fun _ _ _ h _ => h,hpos⟩
  · exact local_crossing_adjustment hU hO hn hp hq hunit hx hxO hnw hpw hqw hpq
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
theorem finite_crossing_normals {U : Set E} (hU : IsOpen U)
    {n : E → Vec} (hn : ContDiffOn ℝ ∞ n U)
    (hunit : ∀ y ∈ U, n y ⬝ᵥ n y = 1)
    (v : κ → E → Vec) (hv : ∀ k, ContDiffOn ℝ ∞ (v k) U)
    (left right : ι → κ) (x : ι → E) (hx : ∀ i, x i ∈ U)
    (O : ι → Set E) (hO : ∀ i, IsOpen (O i)) (hxo : ∀ i, x i ∈ O i)
    (hdisj : Pairwise fun i j => Disjoint (O i) (O j))
    (C : κ → Set E)
    (hcurves : ∀ i k y, y ∈ O i → y ∈ C k → k = left i ∨ k = right i)
    (hchoice : ∀ i,
      (0 < v (left i) (x i) ⬝ᵥ n (x i) ∧ 0 < v (right i) (x i) ⬝ᵥ n (x i)) ∨
      (0 < v (left i) (x i) ⬝ᵥ v (right i) (x i) ∧
        ∃ w : Vec, n (x i) ⬝ᵥ w = 0 ∧
          0 < v (left i) (x i) ⬝ᵥ w ∧ 0 < v (right i) (x i) ⬝ᵥ w)) :
    ∃ g : E → Vec, ContDiffOn ℝ ∞ g U ∧
      (∀ y ∈ U, g y ⬝ᵥ g y = 1) ∧
      (∀ y ∈ U, (∀ i, y ∉ O i) → g y = n y) ∧
      (∀ k y, y ∈ U → y ∈ C k → n y ≠ -normalize (v k y) →
        g y ≠ -normalize (v k y)) ∧
      (∀ y ∈ U, ∀ w : Vec, w ⬝ᵥ n y = 0 →
        (∀ k, w ⬝ᵥ v k y = 0) → w ⬝ᵥ g y = 0) ∧
      ∀ i, 0 < v (left i) (x i) ⬝ᵥ g (x i) ∧
        0 < v (right i) (x i) ⬝ᵥ g (x i) := by
  classical
  choose f hfs hfu hfe hfl hfr hfn hfp using fun i =>
    local_crossing_adjustment_of_choice hU (hO i) hn (hv (left i)) (hv (right i))
      hunit (hx i) (hxo i) (hchoice i)
  let f' : ι → E → Vec := fun i y => if y ∈ U then f i y else n y
  have hfeq (i : ι) {y : E} (hy : y ∈ U) : f' i y = f i y := by simp only [f',hy,ite_true]
  have hfext : ∀ i ∈ (Finset.univ : Finset ι), ∀ y ∉ O i, f' i y = n y := by
    intro i _ y hy
    by_cases hyU : y ∈ U
    · rw [hfeq i hyU]
      exact hfe i y hyU hy
    · simp only [f',hyU,ite_false]
  have hd : ((Finset.univ : Finset ι) : Set ι).Pairwise fun i j => Disjoint (O i) (O j) :=
    fun i _ j _ hij => hdisj hij
  let g := finiteDisjointAdjustment Finset.univ n f'
  have heq (i : ι) {y : E} (hy : y ∈ U) (hyO : y ∈ O i) : g y = f i y :=
    (finiteDisjointAdjustment_of_mem hd hfext (Finset.mem_univ i) hyO).trans (hfeq i hy)
  have hprop {P : E → Vec → Prop} (hnP : ∀ y ∈ U, P y (n y))
      (hfP : ∀ i y, y ∈ U ∩ O i → P y (f i y)) : ∀ y ∈ U, P y (g y) := by
    apply finiteDisjointAdjustment_property hd hfext hnP
    intro i _ y hy
    rw [hfeq i hy.1]
    exact hfP i y hy
  refine ⟨g,?_,?_,?_,?_,?_,?_⟩
  · apply finiteDisjointAdjustment_smoothOn hn
    intro i _
    apply (hfs i).congr
    intro y hy
    exact hfeq i hy
  · exact hprop (P := fun _ a => a ⬝ᵥ a = 1) hunit (fun i y hy => hfu i y hy.1)
  · intro y _ hy
    exact finiteDisjointAdjustment_of_exterior hfext (fun i _ => hy i)
  · intro k y hy hyC hanti
    apply hprop (P := fun z a => z ∈ C k → n z ≠ -normalize (v k z) → a ≠ -normalize (v k z))
      (fun _ _ _ h => h) ?_ y hy hyC hanti
    intro i z hz hzC hzanti
    rcases hcurves i k z hz.2 hzC with rfl | rfl
    · exact hfl i z hz.1 hzanti
    · exact hfr i z hz.1 hzanti
  · intro y hy w hwn hwv
    exact hprop (P := fun z a => w ⬝ᵥ n z = 0 → (∀ k, w ⬝ᵥ v k z = 0) → w ⬝ᵥ a = 0)
      (fun _ _ h _ => h)
      (fun i z hz h hzv => hfn i z hz.1 w h (hzv (left i))) y hy hwn hwv
  · intro i
    rw [heq i (hx i) (hxo i)]
    exact hfp i
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes NormalFrame VelocityFrame
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
theorem actual_finite_crossing_normal {F : RField 4} (hF : ContDiff ℝ ∞ F) (z : ℝ)
    {U V : Set Base} (hV : IsOpen V)
    (hreg : ∀ y ∈ U, realBoundaryProfile F z y ∈ regularBoundaryProfiles)
    (Y : κ → Base → Base) (hY : ∀ k, ContDiffOn ℝ ∞ (Y k) U)
    (left right : ι → κ) (x : ι → Base) (hxinj : Function.Injective x)
    (hxU : ∀ i, x i ∈ U) (hxV : ∀ i, x i ∈ V)
    (C : κ → Set Base) (hC : ∀ k, IsClosed (C k))
    (honly : ∀ i k, x i ∈ C k → k = left i ∨ k = right i)
    (hchoice : ∀ i,
      (0 < realSecondForm F (Y (left i) (x i)) (Y (left i) (x i)) (x i) ⬝ᵥ
          profilePreferred (realBoundaryProfile F z (x i)) ∧
       0 < realSecondForm F (Y (right i) (x i)) (Y (right i) (x i)) (x i) ⬝ᵥ
          profilePreferred (realBoundaryProfile F z (x i))) ∨
      (0 < realSecondForm F (Y (left i) (x i)) (Y (left i) (x i)) (x i) ⬝ᵥ
          realSecondForm F (Y (right i) (x i)) (Y (right i) (x i)) (x i) ∧
        ∃ w : Vec, profilePreferred (realBoundaryProfile F z (x i)) ⬝ᵥ w = 0 ∧
          0 < realSecondForm F (Y (left i) (x i)) (Y (left i) (x i)) (x i) ⬝ᵥ w ∧
          0 < realSecondForm F (Y (right i) (x i)) (Y (right i) (x i)) (x i) ⬝ᵥ w))
    (hU : IsOpen U) :
    ∃ g : Base → Vec, ContDiffOn ℝ ∞ g U ∧
      (∀ y ∈ U, g y ⬝ᵥ g y = 1) ∧
      (∀ y ∈ U, ∀ w : Base, coordDeriv w F y ⬝ᵥ g y = 0) ∧
      (∀ y ∈ U, y ∉ V → g y = profilePreferred (realBoundaryProfile F z y)) ∧
      (∀ k y, y ∈ U → y ∈ C k →
        profilePreferred (realBoundaryProfile F z y) ≠
          -normalize (realSecondForm F (Y k y) (Y k y) y) →
        g y ≠ -normalize (realSecondForm F (Y k y) (Y k y) y)) ∧
      ∀ i, 0 < realSecondForm F (Y (left i) (x i)) (Y (left i) (x i)) (x i) ⬝ᵥ g (x i) ∧
        0 < realSecondForm F (Y (right i) (x i)) (Y (right i) (x i)) (x i) ⬝ᵥ g (x i) := by
  let n : Base → Vec := fun y => profilePreferred (realBoundaryProfile F z y)
  let P : κ → Base → Vec := fun k y => realSecondForm F (Y k y) (Y k y) y
  have hD : ∀ y ∈ U, gramDet (coordDeriv dx F y) (coordDeriv dy F y) ≠ 0 :=
    fun y hy => (hreg y hy).1
  have hPs : ∀ k, ContDiffOn ℝ ∞ (P k) U :=
    fun k => realSecondForm_variable_smoothOn hF hD (hY k)
  have hns : ContDiffOn ℝ ∞ n U := profilePreferred_field_smoothOn hF z hreg
  have hnu : ∀ y ∈ U, n y ⬝ᵥ n y = 1 := fun y hy => profilePreferred_unit (hreg y hy)
  obtain ⟨O,hO,hxo,hOV,hdisj,hcurve⟩ := finite_crossing_neighborhoods x hxinj left right C hC honly
    (fun _ => V) (fun _ => hV) hxV
  obtain ⟨g,hg,hgu,hge,hga,hgn,hgp⟩ := finite_crossing_normals hU hns hnu P hPs left right x hxU
    O hO hxo hdisj C hcurve hchoice
  refine ⟨g,hg,hgu,?_,?_,hga,hgp⟩
  · intro y hy w
    have hnperp := profilePreferred_perp (hreg y hy)
    have hperp (d : Base) (hd : coordDeriv d F y ⬝ᵥ n y = 0)
        (hsecond : ∀ k, coordDeriv d F y ⬝ᵥ P k y = 0) : coordDeriv d F y ⬝ᵥ g y = 0 :=
      hgn y hy _ hd hsecond
    have hxg := hperp dx hnperp.1
      (fun k => (realSecondForm_field_perp (hD y hy) (Y k y) (Y k y)).1)
    have hyg := hperp dy hnperp.2
      (fun k => (realSecondForm_field_perp (hD y hy) (Y k y) (Y k y)).2)
    rw [coordDeriv_eq_basis F w y]
    simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,hxg,hyg,mul_zero,add_zero]
  · intro y hy hyV
    exact hge y hy (fun i h => hyV (hOV i h))
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
namespace ClosedSurfaceR4.GeometryPreservation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma mixed_difference_norm_bound {n m : E} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    {S D N L k t u sHi d T : ℝ} (hS : 0 < S) (hShi : S ≤ sHi)
    (hD : |D| ≤ d) (ht : |t| ≤ T) (hu : |u| ≤ T) :
    ‖frameVector n m (slopeMixed S D N L k t u)-
      frameVector n m (slopePure S D N L k t)‖ ≤ 2*T*(d+sHi*T+|N|) := by
  rw [← frameVector_sub,mixed_sub_left hS.ne',frameVector_smul,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (frameVector_norm_le hn hm _) (abs_nonneg _)).trans
    (crossing_slope_bound hS.le hShi hD ht hu)
lemma slopeMixed_symm (S D N L k t u : ℝ) :
    slopeMixed S D N L k t u = slopeMixed S D N L k u t := by
  ext <;> dsimp [slopeMixed] <;> ring
lemma pure_difference_norm_bound {n m : E} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    {S D N L k t u sHi d T : ℝ} (hS : 0 < S) (hShi : S ≤ sHi)
    (hD : |D| ≤ d) (ht : |t| ≤ T) (hu : |u| ≤ T) :
    ‖frameVector n m (slopePure S D N L k u)-
      frameVector n m (slopePure S D N L k t)‖ ≤ 4*T*(d+sHi*T+|N|) := by
  let P := frameVector n m (slopePure S D N L k t)
  let Q := frameVector n m (slopePure S D N L k u)
  let Z := frameVector n m (slopeMixed S D N L k t u)
  have hP : ‖Z-P‖ ≤ 2*T*(d+sHi*T+|N|) := mixed_difference_norm_bound hn hm hS hShi hD ht hu
  have hQ : ‖Z-Q‖ ≤ 2*T*(d+sHi*T+|N|) := by
    dsimp [Z,Q]
    rw [slopeMixed_symm]
    exact mixed_difference_norm_bound hn hm hS hShi hD hu ht
  have hsplit : Q-P = (Q-Z)+(Z-P) := by abel
  have hh := norm_add_le (Q-Z) (Z-P)
  rw [← hsplit,norm_sub_rev Q Z] at hh
  change ‖Q-P‖ ≤ _
  linarith
lemma inner_pos_of_difference_lt_norm {P Q : E} (h : ‖Q-P‖ < ‖P‖) :
    0 < inner ℝ P Q := by
  have hP : P ≠ 0 := by intro hz; rw [hz,norm_zero] at h; exact (not_lt_of_ge (norm_nonneg _) h)
  have hb := mixed_projection_lower (Z := Q) hP
  have hp : 0 < inner ℝ Q (‖P‖⁻¹ • P) := by linarith
  rw [real_inner_smul_right] at hp
  have hi : 0 < ‖P‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hP)
  rw [real_inner_comm]
  nlinarith
lemma double_product_bound {N t B T : ℝ} (hB : 0 ≤ B) (hN : |N| ≤ B) (ht : |t| ≤ T) :
    |2*N*t| ≤ 2*B*T := by
  simp only [abs_mul,show |(2 : ℝ)| = 2 by norm_num]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hN (by norm_num)) ht
    (abs_nonneg _) (by positivity)
theorem longitudinal_normal_choice (sHi d B T : ℝ) (hsHi : 0 ≤ sHi)
    (hd : 0 ≤ d) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    ∃ J : ℝ, 0 < J ∧ ∀ n m : E, ‖n‖ = 1 → ‖m‖ = 1 → inner ℝ m n = 0 →
    ∀ S D N L k t u : ℝ, 0 < S → S ≤ sHi → |D| ≤ d → |N| ≤ B →
      |t| ≤ T → |u| ≤ T → J < |L| →
      let P := frameVector n m (slopePure S D N L k t)
      let Q := frameVector n m (slopePure S D N L k u)
      0 < inner ℝ P Q ∧ ∃ w : E, inner ℝ n w = 0 ∧ 0 < inner ℝ P w ∧ 0 < inner ℝ Q w := by
  let J := 2*B*T+4*T*(d+sHi*T+B)+1
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨J,hJ,?_⟩
  intro n m hn hm hmn S D N L k t u hS hShi hD hN ht hu hL
  dsimp only
  let P := frameVector n m (slopePure S D N L k t)
  let Q := frameVector n m (slopePure S D N L k u)
  have hpn := longitudinal_norm_lower (S := S) (D := D) (N := N) (L := L) (k := k) hm hmn hB hN ht
  have hdiff := pure_difference_norm_bound (N := N) (L := L) (k := k) hn hm hS hShi hD ht hu
  have hdiff' : ‖Q-P‖ ≤ 4*T*(d+sHi*T+B) := hdiff.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hN) (by positivity))
  have hnear : ‖Q-P‖ < ‖P‖ := by dsimp [J] at hL; linarith
  refine ⟨inner_pos_of_difference_lt_norm hnear,?_⟩
  have htm : inner ℝ P m = L+2*N*t := frameVector_inner_second hm hmn _
  have hum : inner ℝ Q m = L+2*N*u := frameVector_inner_second hm hmn _
  have htb := abs_le.mp (double_product_bound hB hN ht)
  have hub := abs_le.mp (double_product_bound hB hN hu)
  have hbig : 2*B*T < |L| := by
    dsimp [J] at hL
    have hh : 0 ≤ 4*T*(d+sHi*T+B) := by positivity
    linarith
  have hnm : inner ℝ n m = 0 := by rw [real_inner_comm]; exact hmn
  by_cases hL0 : 0 ≤ L
  · refine ⟨m,hnm,?_,?_⟩
    · change 0 < inner ℝ P m
      change inner ℝ P m = L+2*N*t at htm
      rw [abs_of_nonneg hL0] at hbig
      linarith
    · change 0 < inner ℝ Q m
      change inner ℝ Q m = L+2*N*u at hum
      rw [abs_of_nonneg hL0] at hbig
      linarith
  · refine ⟨-m,by simp [hnm],?_,?_⟩
    · change 0 < inner ℝ P (-m)
      change inner ℝ P m = L+2*N*t at htm
      rw [inner_neg_right]
      rw [abs_of_neg (lt_of_not_ge hL0)] at hbig
      linarith
    · change 0 < inner ℝ Q (-m)
      change inner ℝ Q m = L+2*N*u at hum
      rw [inner_neg_right]
      rw [abs_of_neg (lt_of_not_ge hL0)] at hbig
      linarith
end ClosedSurfaceR4.GeometryPreservation
end
end
end OAI

namespace OAI.SM
open scoped Classical ContDiff Topology
open Bundle Manifold
public def m11 : Prop := ∀ (f : OAI.ClosedSurfaceR4.PublishedInputs.Plane → OAI.ClosedSurfaceR4.PublishedInputs.Plane × ℝ), ContDiff ℝ ∞ f → ∀ {K : Set OAI.ClosedSurfaceR4.PublishedInputs.Plane}, IsCompact K → IsOpen (f '' K)ᶜ ∧ Dense (f '' K)ᶜ
end OAI.SM

section
open Bundle Manifold
open scoped ContDiff
namespace OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.SM.m11
def H2 : Prop := OAI.SM.m1 → OAI.SM.m2 → OAI.SM.m3 → OAI.SM.m4 → OAI.SM.m5 → OAI.SM.m6 → OAI.SM.m7 → OAI.SM.m8 → OAI.SM.m9 → OAI.SM.m10 → OAI.SM.m11 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace OMA.S_mo_78026.Plane M] [IsManifold OMA.S_mo_78026.I₂ ∞ M] [CompactSpace M] (g : Bundle.ContMDiffRiemannianMetric OMA.S_mo_78026.I₂ ∞ OMA.S_mo_78026.Plane (fun p : M ↦ TangentSpace OMA.S_mo_78026.I₂ p)), ∃ F : M → OMA.S_mo_78026.Space, ContMDiff OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ ∞ F ∧ (∀ p, Function.Injective (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p)) ∧ ∀ p (v w : TangentSpace OMA.S_mo_78026.I₂ p), @inner ℝ OMA.S_mo_78026.Space _ (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p v) (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p w) = g.inner p v w
theorem main : H1 → H2 → OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hk
end OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
