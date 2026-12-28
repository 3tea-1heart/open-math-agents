import OMAReductions.R_overcharged_atoms_have_no_bound_state_R1
import Mathlib

namespace OverchargedVirial

open BigOperators MeasureTheory Filter Topology
open scoped Pointwise
open OMA.S_overcharged_atoms_have_no_bound_state

/-! ### Section 0: Basic volume, finrank, and L2 utilities -/

private instance config_isNegInvariant (N : ℕ) : (volume : Measure (Fin N → E3)).IsNegInvariant := by
  constructor
  ext s hs
  change (Measure.map Neg.neg volume) s = volume s
  rw [Measure.map_apply measurable_neg hs]
  have hpre : Neg.neg ⁻¹' s = (-1 : ℝ) • s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (-1 : ℝ) ≠ 0),
      inv_neg, inv_one, neg_smul, one_smul]
  rw [hpre, Measure.addHaar_smul]
  simp

private instance config_regular (N : ℕ) : (volume : Measure (Fin N → E3)).Regular := by
  let e1 : (Fin N × Fin 3 → ℝ) ≃ₜ (Fin N → Fin 3 → ℝ) :=
    { toFun := fun f i j => f (i, j)
      invFun := fun g p => g p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_pi (fun i => continuous_pi (fun j => continuous_apply (i, j)))
      continuous_invFun := continuous_pi (fun p => (continuous_apply p.2).comp (continuous_apply p.1)) }
  let e2 : (Fin N → Fin 3 → ℝ) ≃ₜ (Fin N → E3) :=
    Homeomorph.piCongrRight (fun _ => (EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph)
  let e : (Fin N × Fin 3 → ℝ) ≃ₜ (Fin N → E3) := e1.trans e2
  have hmap1 : Measure.map e1.symm volume = volume := by
    symm
    apply Measure.pi_eq
    intro t ht
    rw [Measure.map_apply e1.symm.continuous.measurable (MeasurableSet.univ_pi ht)]
    have hpre : e1.symm ⁻¹' (Set.univ.pi t) =
        Set.univ.pi (fun i : Fin N => Set.univ.pi (fun j : Fin 3 => t (i, j))) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Prod.forall]
      rfl
    rw [hpre, show (volume : Measure (Fin N → Fin 3 → ℝ)) = Measure.pi (fun _ => volume) from rfl,
      Measure.pi_pi]
    calc ∏ i : Fin N, volume (Set.univ.pi (fun j : Fin 3 => t (i, j)))
        = ∏ i : Fin N, ∏ j : Fin 3, volume (t (i, j)) := by
            apply Finset.prod_congr rfl; intro i _
            exact Measure.pi_pi (fun _ : Fin 3 => volume) (fun j => t (i, j))
      _ = ∏ p : Fin N × Fin 3, volume (t p) :=
          (Fintype.prod_prod_type (fun p : Fin N × Fin 3 => volume (t p))).symm
  have hmap1' : Measure.map e1 volume = volume := by
    calc Measure.map e1 volume
        = Measure.map e1 (Measure.map e1.symm volume) := by rw [hmap1]
      _ = Measure.map (e1 ∘ e1.symm) volume :=
          Measure.map_map e1.continuous.measurable e1.symm.continuous.measurable
      _ = volume := by simp [Function.comp_def]
  have hmap2 : Measure.map e2 volume = volume := by
    have hmp_l := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
    have h1 := Measure.pi_map_pi (μ := fun _ : Fin N => (volume : Measure (Fin 3 → ℝ)))
      (f := fun _ => (EuclideanSpace.equiv (Fin 3) ℝ).symm)
      (fun _ => (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.measurable.aemeasurable)
    have h2 : Measure.map ((EuclideanSpace.equiv (Fin 3) ℝ).symm) (volume : Measure (Fin 3 → ℝ)) = volume :=
      hmp_l.map_eq
    change Measure.map (fun x : Fin N → Fin 3 → ℝ => fun i : Fin N =>
      (EuclideanSpace.equiv (Fin 3) ℝ).symm (x i)) (Measure.pi (fun _ => volume)) =
      Measure.pi (fun _ => volume)
    simpa [h2] using h1
  have hmap : Measure.map e volume = volume := by
    rw [show (e : (Fin N × Fin 3 → ℝ) → (Fin N → E3)) = e2 ∘ e1 from rfl,
      ← Measure.map_map e2.continuous.measurable e1.continuous.measurable, hmap1', hmap2]
  rw [← hmap]
  exact Measure.Regular.map e

private lemma finrank_config (N : ℕ) : Module.finrank ℝ (Fin N → E3) = 3 * N := by
  rw [Module.finrank_pi_fintype]
  have h3 : Module.finrank ℝ E3 = 3 := by
    simp [E3, finrank_euclideanSpace]
  simp [h3, mul_comm]

private lemma volume_univ_e3 : volume (Set.univ : Set E3) = ⊤ := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h1 : volume (Set.univ : Set E3) = volume (Set.univ : Set (Fin 3 → ℝ)) :=
    hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet
  rw [h1, show (volume : Measure (Fin 3 → ℝ)) = Measure.pi (fun _ : Fin 3 => volume) from rfl,
    Measure.pi_univ]
  simp

private lemma volume_univ_config {N : ℕ} (hN : 1 ≤ N) :
    volume (Set.univ : Set (Fin N → E3)) = ⊤ := by
  rw [show (volume : Measure (Fin N → E3)) = Measure.pi (fun _ : Fin N => volume) from rfl,
    Measure.pi_univ]
  simp [Finset.prod_const, show N ≠ 0 by omega]

private lemma volume_singleton_zero_e3 : volume ({0} : Set E3) = 0 := by
  have hsub : ({0} : Set E3) = ((⊥ : Submodule ℝ E3) : Set E3) := by
    ext x; simp
  rw [hsub]
  apply Measure.addHaar_submodule
  intro htop
  have hmem : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ (⊥ : Submodule ℝ E3) :=
    htop.symm ▸ Submodule.mem_top
  simp at hmem

private lemma lintegral_comp_smul_config {N : ℕ} {c : ℝ} (hc : 0 < c)
    (f : (Fin N → E3) → ENNReal) (hf : AEMeasurable f volume) :
    ∫⁻ x : Fin N → E3, f (c • x) = ENNReal.ofReal (c ^ (3 * N))⁻¹ * ∫⁻ x : Fin N → E3, f x := by
  have hmap : Measure.map (fun x : Fin N → E3 => c • x) volume =
      ENNReal.ofReal (c ^ (3 * N))⁻¹ • volume := by
    ext s hs
    rw [Measure.map_apply (measurable_const_smul c) hs, Measure.smul_apply, smul_eq_mul]
    have hpre : (fun x : Fin N → E3 => c • x) ⁻¹' s = c⁻¹ • s := by
      ext x
      simp only [Set.mem_preimage]
      constructor
      · intro hx; exact ⟨c • x, hx, by simp [smul_smul, hc.ne']⟩
      · rintro ⟨y, hy, rfl⟩; simpa [smul_smul, hc.ne'] using hy
    rw [hpre, Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hc.le), finrank_config,
      inv_pow]
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (Fin N → E3)) hc.ne'
  have hmap_ae : AEMeasurable f (Measure.map (fun x : Fin N → E3 => c • x) volume) := by
    rw [hmap]
    exact hf.smul_measure _
  calc ∫⁻ x : Fin N → E3, f (c • x)
      = ∫⁻ x : Fin N → E3, f x ∂(Measure.map (fun x : Fin N → E3 => c • x) volume) :=
        (lintegral_map' hmap_ae (measurable_const_smul c).aemeasurable).symm
    _ = ∫⁻ x : Fin N → E3, f x ∂(ENNReal.ofReal (c ^ (3 * N))⁻¹ • volume) := by rw [hmap]
    _ = ENNReal.ofReal (c ^ (3 * N))⁻¹ * ∫⁻ x : Fin N → E3, f x := by
        rw [lintegral_smul_measure, smul_eq_mul]

private lemma memLp_two_of_lintegral_sq_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hmeas : AEStronglyMeasurable f μ)
    (hlt : ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ < ⊤) :
    MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine ⟨(hmeas.norm.pow 2), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x => sq_nonneg ‖f x‖))]
  exact hlt

private lemma lintegral_ofReal_sq_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have hint : Integrable (fun x => ‖f x‖ ^ 2) μ := hf.norm.integrable_sq
  have h1 := ofReal_integral_norm_eq_lintegral_enorm hint
  have h2 : ∫⁻ x, ‖(‖f x‖ ^ 2)‖ₑ ∂μ = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ := by
    apply lintegral_congr
    intro x
    rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
  rw [← h2, ← h1]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => Real.norm_of_nonneg (sq_nonneg _))

private lemma norm_integral_star_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, star (f x) * g x ∂μ‖ ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hconj : Real.HolderConjugate 2 2 := by
    constructor <;> norm_num
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hcs := integral_mul_norm_le_Lp_mul_Lq hconj (h2.symm ▸ hf) (h2.symm ▸ hg)
  have hcast : ∀ x, ‖star (f x) * g x‖ = ‖f x‖ * ‖g x‖ := fun x => by
    rw [norm_mul, norm_star]
  have hpow : ∀ h : α → ℂ, (∫ x, ‖h x‖ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) =
      Real.sqrt (∫ x, ‖h x‖ ^ 2 ∂μ) := fun h => by
    rw [Real.sqrt_eq_rpow]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by norm_cast)
  calc ‖∫ x, star (f x) * g x ∂μ‖
      ≤ ∫ x, ‖star (f x) * g x‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := integral_congr_ae (Eventually.of_forall hcast)
    _ ≤ (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) *
          (∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := hcs
    _ = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by rw [hpow, hpow]

private lemma integrable_star_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => star (f x) * g x) μ := by
  have hstar : MemLp (fun x => star (f x)) 2 μ := by
    refine ⟨hf.aestronglyMeasurable.star, ?_⟩
    rw [eLpNorm_congr_norm_ae (f := fun x => star (f x)) (g := f)
      (Eventually.of_forall (fun x => norm_star (f x)))]
    exact hf.eLpNorm_lt_top
  exact hstar.integrable_mul hg

private lemma sq_add_le_two (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

private lemma sq_add3_le_three (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma integral_norm_sq_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    ∫ x, ‖f x - h x‖ ^ 2 ∂μ ≤
      2 * (∫ x, ‖f x - g x‖ ^ 2 ∂μ + ∫ x, ‖g x - h x‖ ^ 2 ∂μ) := by
  have h1 : Integrable (fun x => ‖f x - h x‖ ^ 2) μ := (hf.sub hh).norm.integrable_sq
  have h2 : Integrable (fun x => ‖f x - g x‖ ^ 2) μ := (hf.sub hg).norm.integrable_sq
  have h3 : Integrable (fun x => ‖g x - h x‖ ^ 2) μ := (hg.sub hh).norm.integrable_sq
  rw [← integral_add h2 h3, ← integral_const_mul]
  apply integral_mono h1 ((h2.add h3).const_mul 2)
  intro x
  have htri : ‖f x - h x‖ ≤ ‖f x - g x‖ + ‖g x - h x‖ := by
    calc ‖f x - h x‖ = ‖(f x - g x) + (g x - h x)‖ := by congr 1; ring
      _ ≤ ‖f x - g x‖ + ‖g x - h x‖ := norm_add_le _ _
  have hsq : ‖f x - h x‖ ^ 2 ≤ (‖f x - g x‖ + ‖g x - h x‖) ^ 2 := by
    nlinarith [norm_nonneg (f x - h x)]
  exact hsq.trans (sq_add_le_two _ _)

private lemma sqrt_integral_norm_sq_triangle {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) ≤
      Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) + Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hIf : Integrable (fun x => ‖f x‖ ^ 2) μ := hf.norm.integrable_sq
  have hIg : Integrable (fun x => ‖g x‖ ^ 2) μ := hg.norm.integrable_sq
  have hId : Integrable (fun x => ‖f x - g x‖ ^ 2) μ := (hf.sub hg).norm.integrable_sq
  have hIprod : Integrable (fun x => ‖f x - g x‖ * ‖g x‖) μ :=
    (hf.sub hg).norm.integrable_mul hg.norm
  have hle : ∫ x, ‖f x‖ ^ 2 ∂μ ≤
      ∫ x, ‖f x - g x‖ ^ 2 ∂μ + 2 * ∫ x, ‖f x - g x‖ * ‖g x‖ ∂μ + ∫ x, ‖g x‖ ^ 2 ∂μ := by
    have hsum_eq : ∫ x, ‖f x - g x‖ ^ 2 ∂μ + 2 * ∫ x, ‖f x - g x‖ * ‖g x‖ ∂μ + ∫ x, ‖g x‖ ^ 2 ∂μ =
        ∫ x, (‖f x - g x‖ ^ 2 + 2 * (‖f x - g x‖ * ‖g x‖) + ‖g x‖ ^ 2) ∂μ := by
      have h1 : ∫ x, ‖f x - g x‖ ^ 2 ∂μ + 2 * ∫ x, ‖f x - g x‖ * ‖g x‖ ∂μ =
          ∫ x, (‖f x - g x‖ ^ 2 + 2 * (‖f x - g x‖ * ‖g x‖)) ∂μ := by
        rw [← integral_const_mul 2]
        exact (integral_add hId (hIprod.const_mul 2)).symm
      rw [h1]
      exact (integral_add (hId.add (hIprod.const_mul 2)) hIg).symm
    rw [hsum_eq]
    apply integral_mono hIf ((hId.add (hIprod.const_mul 2)).add hIg)
    intro x
    dsimp only [Pi.add_apply]
    have htri : ‖f x‖ ≤ ‖f x - g x‖ + ‖g x‖ := by
      calc ‖f x‖ = ‖(f x - g x) + g x‖ := by congr 1; ring
        _ ≤ ‖f x - g x‖ + ‖g x‖ := norm_add_le _ _
    nlinarith [norm_nonneg (f x), htri]
  have hcs : ∫ x, ‖f x - g x‖ * ‖g x‖ ∂μ ≤
      Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
    have hconj : Real.HolderConjugate 2 2 := by constructor <;> norm_num
    have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have h0 := integral_mul_norm_le_Lp_mul_Lq hconj (h2.symm ▸ (hf.sub hg)) (h2.symm ▸ hg)
    have hpow : ∀ h : α → ℂ, (∫ x, ‖h x‖ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) =
        Real.sqrt (∫ x, ‖h x‖ ^ 2 ∂μ) := fun h => by
      rw [Real.sqrt_eq_rpow]; congr 1; apply integral_congr_ae
      exact Eventually.of_forall (fun x => by norm_cast)
    rwa [hpow, hpow] at h0
  have hnn1 : 0 ≤ ∫ x, ‖f x - g x‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hnn2 : 0 ≤ ∫ x, ‖g x‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hsq : ∫ x, ‖f x‖ ^ 2 ∂μ ≤
      (Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) + Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) ^ 2 := by
    nlinarith [Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private lemma tendsto_integral_norm_sq_of_l2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {fn : ℕ → α → ℂ} {f : α → ℂ} (hfn : ∀ k, MemLp (fn k) 2 μ) (hf : MemLp f 2 μ)
    (ht : Tendsto (fun k => ∫ x, ‖fn k x - f x‖ ^ 2 ∂μ) atTop (nhds 0)) :
    Tendsto (fun k => ∫ x, ‖fn k x‖ ^ 2 ∂μ) atTop (nhds (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
  have hsqrt : Tendsto (fun k => Real.sqrt (∫ x, ‖fn k x - f x‖ ^ 2 ∂μ)) atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp ht
  have hsqrt_fn : Tendsto (fun k => Real.sqrt (∫ x, ‖fn k x‖ ^ 2 ∂μ)) atTop
      (nhds (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ))) := by
    rw [Metric.tendsto_atTop] at hsqrt ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hsqrt ε hε
    refine ⟨K, fun k hk => ?_⟩
    have hd : Real.sqrt (∫ x, ‖fn k x - f x‖ ^ 2 ∂μ) < ε := by
      have := hK k hk
      simpa [Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using this
    have h1 := sqrt_integral_norm_sq_triangle (hfn k) hf
    have h2 := sqrt_integral_norm_sq_triangle hf (hfn k)
    have hsym : ∫ x, ‖f x - fn k x‖ ^ 2 ∂μ = ∫ x, ‖fn k x - f x‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by dsimp; rw [norm_sub_rev])
    rw [hsym] at h2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hsq := (continuous_pow 2).continuousAt.tendsto.comp hsqrt_fn
  simpa [Function.comp_def, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] using hsq

private lemma tendsto_integral_star_mul_left {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {fn : ℕ → α → ℂ} {f g : α → ℂ} (hfn : ∀ k, MemLp (fn k) 2 μ) (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) (ht : Tendsto (fun k => ∫ x, ‖fn k x - f x‖ ^ 2 ∂μ) atTop (nhds 0)) :
    Tendsto (fun k => ∫ x, star (fn k x) * g x ∂μ) atTop (nhds (∫ x, star (f x) * g x ∂μ)) := by
  have hsqrt : Tendsto (fun k => Real.sqrt (∫ x, ‖fn k x - f x‖ ^ 2 ∂μ) *
      Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun k => Real.sqrt (∫ x, ‖fn k x - f x‖ ^ 2 ∂μ)) atTop (nhds 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp ht
    simpa using h1.mul_const (Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hsqrt)
  rw [← integral_sub (integrable_star_mul (hfn k) hg) (integrable_star_mul hf hg)]
  have heq : (fun x => star (fn k x) * g x - star (f x) * g x) =
      (fun x => star ((fn k - f) x) * g x) := by
    ext x; simp [sub_mul]
  rw [heq]
  exact norm_integral_star_mul_le ((hfn k).sub hf) hg

private lemma tendsto_integral_star_mul_both {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {fn gn : ℕ → α → ℂ} {f g : α → ℂ}
    (hfn : ∀ k, MemLp (fn k) 2 μ) (hf : MemLp f 2 μ)
    (hgn : ∀ k, MemLp (gn k) 2 μ) (hg : MemLp g 2 μ)
    (htf : Tendsto (fun k => ∫ x, ‖fn k x - f x‖ ^ 2 ∂μ) atTop (nhds 0))
    (htg : Tendsto (fun k => ∫ x, ‖gn k x - g x‖ ^ 2 ∂μ) atTop (nhds 0)) :
    Tendsto (fun k => ∫ x, star (fn k x) * gn k x ∂μ) atTop
      (nhds (∫ x, star (f x) * g x ∂μ)) := by
  have hfn_norm : Tendsto (fun k => Real.sqrt (∫ x, ‖fn k x‖ ^ 2 ∂μ)) atTop
      (nhds (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ))) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_integral_norm_sq_of_l2 hfn hf htf)
  have hbd : Tendsto (fun k => Real.sqrt (∫ x, ‖fn k x‖ ^ 2 ∂μ) *
      Real.sqrt (∫ x, ‖gn k x - g x‖ ^ 2 ∂μ) +
      Real.sqrt (∫ x, ‖fn k x - f x‖ ^ 2 ∂μ) *
      Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) atTop (nhds 0) := by
    have hg_sq : Tendsto (fun k => Real.sqrt (∫ x, ‖gn k x - g x‖ ^ 2 ∂μ)) atTop (nhds 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp htg
    have hf_sq : Tendsto (fun k => Real.sqrt (∫ x, ‖fn k x - f x‖ ^ 2 ∂μ)) atTop (nhds 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp htf
    simpa using (hfn_norm.mul hg_sq).add (hf_sq.mul_const _)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hbd)
  rw [← integral_sub (integrable_star_mul (hfn k) (hgn k)) (integrable_star_mul hf hg)]
  have hsplit : (fun x => star (fn k x) * gn k x - star (f x) * g x) =
      (fun x => star (fn k x) * (gn k - g) x + star ((fn k - f) x) * g x) := by
    ext x; simp [mul_sub, sub_mul]
  have hadd_eq : ∫ x, (star (fn k x) * (gn k - g) x + star ((fn k - f) x) * g x) ∂μ =
      ∫ x, star (fn k x) * (gn k - g) x ∂μ + ∫ x, star ((fn k - f) x) * g x ∂μ :=
    integral_add (integrable_star_mul (hfn k) ((hgn k).sub hg))
      (integrable_star_mul ((hfn k).sub hf) hg)
  rw [hsplit, hadd_eq]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_integral_star_mul_le (hfn k) ((hgn k).sub hg))
      (norm_integral_star_mul_le ((hfn k).sub hf) hg))

private lemma integral_norm_sq_pos_of_not_ae_zero {N : ℕ} {f : (Fin N → E3) → ℂ}
    (hmem : MemLp f 2) (hne : ¬ f =ᵐ[volume] 0) :
    0 < ∫ x : Fin N → E3, ‖f x‖ ^ 2 := by
  have hint : Integrable (fun x : Fin N → E3 => ‖f x‖ ^ 2) := hmem.norm.integrable_sq
  have hnn : 0 ≤ᵐ[volume] fun x : Fin N → E3 => ‖f x‖ ^ 2 :=
    Eventually.of_forall (fun _ => sq_nonneg _)
  have hge : 0 ≤ ∫ x : Fin N → E3, ‖f x‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  rcases eq_or_lt_of_le hge with h0 | hpos
  · exfalso
    have hae0 : (fun x : Fin N → E3 => ‖f x‖ ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp h0.symm
    apply hne
    filter_upwards [hae0] with x hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · exact hpos

/-! ### Section 1: 3D Hardy inequality for C_c^1(E3, C) and slices -/

private lemma integral_fderiv_single_eq_zero {h : E3 → ℝ}
    (hh : ContDiff ℝ 1 h) (hsupp : HasCompactSupport h) (a : Fin 3) :
    ∫ x : E3, fderiv ℝ h x (EuclideanSpace.single a 1) = 0 := by
  let ea : E3 := EuclideanSpace.single a 1
  have hdf_cont : Continuous (fun x : E3 => fderiv ℝ h x ea) :=
    ((hh.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply continuous_const
  have hdf_supp : HasCompactSupport (fun x : E3 => fderiv ℝ h x ea) := hsupp.fderiv_apply ℝ ea
  have hdf_int : Integrable (fun x : E3 => fderiv ℝ h x ea) volume :=
    hdf_cont.integrable_of_hasCompactSupport hdf_supp
  let e1 : (Fin 3 → ℝ) ≃ᵐ E3 := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hmp1 : MeasurePreserving e1 volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm e1.symm
  let e2 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) a
  have hmp2 : MeasurePreserving e2 volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) a
  let e : ℝ × (Fin 2 → ℝ) ≃ᵐ E3 := e2.symm.trans e1
  have hmp : MeasurePreserving e volume volume := hmp1.comp (hmp2.symm e2)
  have hpull : ∫ x : E3, fderiv ℝ h x ea =
      ∫ p : ℝ × (Fin 2 → ℝ), fderiv ℝ h (e p) ea := (hmp.integral_comp' (g := fun x => fderiv ℝ h x ea)).symm
  rw [hpull]
  have hint_p : Integrable (fun p : ℝ × (Fin 2 → ℝ) => fderiv ℝ h (e p) ea) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hdf_int
  change ∫ p : ℝ × (Fin 2 → ℝ), fderiv ℝ h (e p) ea ∂(volume.prod volume) = 0
  rw [integral_prod_symm _ hint_p]
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_ball (0 : E3)
  have hR_pos : 0 < max R 1 := by positivity
  let R' : ℝ := max R 1
  have hzero_out : ∀ x : E3, R' ≤ ‖x‖ → h x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hb : dist x 0 < R := Metric.mem_ball.mp (hR hmem)
    rw [dist_zero_right] at hb
    have : R ≤ R' := le_max_left R 1
    linarith
  have hd_zero_out : ∀ x : E3, R' ≤ ‖x‖ → fderiv ℝ h x ea = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ h z ea)
    intro hmem
    have hmem' : x ∈ tsupport h := tsupport_fderiv_apply_subset ℝ ea hmem
    have hb : dist x 0 < R := Metric.mem_ball.mp (hR hmem')
    rw [dist_zero_right] at hb
    have : R ≤ R' := le_max_left R 1
    linarith
  have hinner : ∀ y : Fin 2 → ℝ, ∫ t : ℝ, fderiv ℝ h (e (t, y)) ea = 0 := by
    intro y
    let γ : ℝ → E3 := fun t => e (t, y)
    have hγ_eq : ∀ t : ℝ, γ t = γ 0 + t • ea := by
      intro t
      ext b
      change (a.insertNth (α := fun _ : Fin 3 => ℝ) t y) b =
        (a.insertNth (α := fun _ : Fin 3 => ℝ) 0 y) b + t * (EuclideanSpace.single a 1) b
      by_cases hb : b = a
      · subst hb; simp [Fin.insertNth_apply_same]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hb
        simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ ea t := by
      intro t
      have heq : γ = fun s => γ 0 + s • ea := funext hγ_eq
      rw [heq]
      have h1 : HasDerivAt (fun s : ℝ => s • ea) ((1 : ℝ) • ea) t :=
        (hasDerivAt_id t).smul_const ea
      simpa using h1.const_add (γ 0)
    have hcomp_deriv : ∀ t : ℝ, HasDerivAt (fun s => h (γ s)) (fderiv ℝ h (γ t) ea) t := by
      intro t
      exact (hh.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hnorm_ge : ∀ t : ℝ, |t| ≤ ‖γ t‖ := by
      intro t
      have hcoord : (γ t) a = t := by
        change (a.insertNth (α := fun _ : Fin 3 => ℝ) t y) a = t
        simp [Fin.insertNth_apply_same]
      calc |t| = Real.sqrt (((γ t) a) ^ 2) := by rw [hcoord, Real.sqrt_sq_eq_abs]
        _ ≤ Real.sqrt (∑ b : Fin 3, ((γ t) b) ^ 2) :=
            Real.sqrt_le_sqrt (Finset.single_le_sum (fun b _ => sq_nonneg ((γ t) b)) (Finset.mem_univ a))
        _ = ‖γ t‖ := by simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    have hsupp_t : ∀ t : ℝ, t ∉ Set.Ioc (-R') R' → fderiv ℝ h (γ t) ea = 0 := by
      intro t ht
      apply hd_zero_out
      have hge : R' ≤ |t| := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      exact hge.trans (hnorm_ge t)
    have hcont_t : Continuous (fun t : ℝ => fderiv ℝ h (γ t) ea) :=
      hdf_cont.comp (by
        have heq : γ = fun s => γ 0 + s • ea := funext hγ_eq
        rw [heq]; fun_prop)
    have h1 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := (volume : Measure ℝ)) hsupp_t
    rw [← h1, ← intervalIntegral.integral_of_le (by linarith : -R' ≤ R'),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hcomp_deriv t)
        (hcont_t.intervalIntegrable _ _)]
    have hpos_z : h (γ R') = 0 := hzero_out _ (by
      have := hnorm_ge R'; rwa [abs_of_pos hR_pos] at this)
    have hneg_z : h (γ (-R')) = 0 := hzero_out _ (by
      have := hnorm_ge (-R'); rwa [abs_neg, abs_of_pos hR_pos] at this)
    rw [hpos_z, hneg_z, sub_self]
  calc ∫ y : Fin 2 → ℝ, ∫ t : ℝ, fderiv ℝ h (e (t, y)) ea
      = ∫ y : Fin 2 → ℝ, ∫ t : ℝ, fderiv ℝ h (e (t, y)) ea := rfl
    _ = ∫ _y : Fin 2 → ℝ, (0 : ℝ) := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun y => hinner y)
    _ = 0 := by simp

private lemma hardy_3d_eps {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x : E3, ‖f x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤
      4 * ∑ a : Fin 3, ∫ x : E3, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2 := by
  let r2 : E3 → ℝ := fun x => ‖x‖ ^ 2 + ε ^ 2
  have hr2_pos : ∀ x : E3, 0 < r2 x := fun x => by dsimp [r2]; positivity
  have hr2_cd : ContDiff ℝ 1 r2 := by
    have hnorm : r2 = fun x : E3 => (∑ b : Fin 3, (x b) ^ 2) + ε ^ 2 := by
      ext x; simp [r2, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    exact (ContDiff.sum (fun b _ => ((EuclideanSpace.proj (𝕜 := ℝ) b).contDiff).pow 2)).add contDiff_const
  let w : Fin 3 → E3 → ℝ := fun a x => x a / r2 x
  have hw_cd : ∀ a : Fin 3, ContDiff ℝ 1 (w a) := fun a =>
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.div hr2_cd (fun x => (hr2_pos x).ne')
  have hw_deriv : ∀ (a : Fin 3) (x : E3),
      fderiv ℝ (w a) x (EuclideanSpace.single a 1) = (r2 x - 2 * (x a) ^ 2) / (r2 x) ^ 2 := by
    intro a x
    let ea : E3 := EuclideanSpace.single a 1
    have hγ : HasDerivAt (fun t : ℝ => x + t • ea) ea 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • ea) ((1 : ℝ) • ea) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const ea
      simpa using h1.const_add x
    have h1 : HasDerivAt (fun t : ℝ => w a (x + t • ea)) (fderiv ℝ (w a) x ea) 0 := by
      have hdf := ((hw_cd a).differentiable (by norm_num) (x + (0 : ℝ) • ea)).hasFDerivAt
      have hcomp := hdf.comp_hasDerivAt 0 hγ
      convert hcomp using 1
      all_goals first | rfl | (rw [zero_smul, add_zero]) | exact Subsingleton.elim _ _
    have heq : (fun t : ℝ => w a (x + t • ea)) =
        (fun t : ℝ => (x a + t) / (r2 x + 2 * x a * t + t ^ 2)) := by
      ext t
      have hxa : (x + t • ea) a = x a + t := by simp [ea]
      have hsum : r2 (x + t • ea) = r2 x + 2 * x a * t + t ^ 2 := by
        have hdiff : ∑ b : Fin 3, ((x + t • ea) b) ^ 2 - ∑ b : Fin 3, (x b) ^ 2 =
            2 * x a * t + t ^ 2 := by
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ b : Fin 3, (x.ofLp b + t * ea.ofLp b) ^ 2 - (x.ofLp b) ^ 2 =
              if b = a then 2 * x.ofLp a * t + t ^ 2 else 0 := by
            intro b
            by_cases hb : b = a
            · subst hb; simp [ea]; ring
            · simp [ea, hb]
          change ∑ b : Fin 3, ((x.ofLp b + t * ea.ofLp b) ^ 2 - (x.ofLp b) ^ 2) = _
          simp [hterm]
        simp only [r2, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at hdiff ⊢
        linarith
      simp [w, hxa, hsum]
    have hnum : HasDerivAt (fun t : ℝ => x a + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (x a)
    have hden : HasDerivAt (fun t : ℝ => r2 x + 2 * x a * t + t ^ 2) (2 * x a) 0 := by
      have hd1 : HasDerivAt (fun t : ℝ => 2 * x a * t) (2 * x a) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * x a)
      have hd2 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ))
      have hd12 := (hd1.const_add (r2 x)).add hd2
      rwa [add_zero] at hd12
    have h2 : HasDerivAt (fun t : ℝ => (x a + t) / (r2 x + 2 * x a * t + t ^ 2))
        ((1 * r2 x - x a * (2 * x a)) / (r2 x) ^ 2) 0 := by
      have hdiv := hnum.div hden (by simpa using (hr2_pos x).ne')
      simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        one_mul] at hdiv
      convert hdiv using 1
      all_goals first | rfl | ring | exact Subsingleton.elim _ _
    rw [heq] at h1
    have huniq := h1.unique h2
    rw [huniq]
    ring
  let g : E3 → ℝ := fun x => ‖f x‖ ^ 2
  have hg_eq : g = fun x => (f x).re ^ 2 + (f x).im ^ 2 := by
    ext x
    dsimp [g]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hg_cd : ContDiff ℝ 1 g := by
    rw [hg_eq]
    have hre : ContDiff ℝ 1 (fun x => (f x).re) := Complex.reCLM.contDiff.comp hf
    have him : ContDiff ℝ 1 (fun x => (f x).im) := Complex.imCLM.contDiff.comp hf
    exact (hre.pow 2).add (him.pow 2)
  have hg_supp : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact hsupp.isCompact
    intro x hx
    rw [Function.mem_support] at hx
    apply subset_tsupport
    intro h0
    apply hx
    simp [g, h0]
  have hg_deriv_bound : ∀ (a : Fin 3) (x : E3),
      |fderiv ℝ g x (EuclideanSpace.single a 1)| ≤
        2 * ‖f x‖ * ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ := by
    intro a x
    let ea : E3 := EuclideanSpace.single a 1
    let df : ℂ := fderiv ℝ f x ea
    have hre_d : HasFDerivAt (fun z => (f z).re) (Complex.reCLM.comp (fderiv ℝ f x)) x :=
      Complex.reCLM.hasFDerivAt.comp x (hf.differentiable (by norm_num) x).hasFDerivAt
    have him_d : HasFDerivAt (fun z => (f z).im) (Complex.imCLM.comp (fderiv ℝ f x)) x :=
      Complex.imCLM.hasFDerivAt.comp x (hf.differentiable (by norm_num) x).hasFDerivAt
    have hg_d := (hre_d.pow 2).add (him_d.pow 2)
    have hval : fderiv ℝ g x ea = 2 * ((f x).re * df.re + (f x).im * df.im) := by
      have hfd := hg_d.fderiv
      change fderiv ℝ ((fun x => (f x).re ^ 2) + fun x => (f x).im ^ 2) x = _ at hfd
      have hgeq : g = (fun x => (f x).re ^ 2) + fun x => (f x).im ^ 2 := hg_eq
      rw [hgeq, hfd]
      simp [df]
      ring
    rw [hval, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcs : ((f x).re * df.re + (f x).im * df.im) ^ 2 ≤ (‖f x‖ * ‖df‖) ^ 2 := by
      simp only [mul_pow, Complex.sq_norm, Complex.normSq_apply]
      nlinarith [sq_nonneg ((f x).re * df.im - (f x).im * df.re)]
    have hcs' : |(f x).re * df.re + (f x).im * df.im| ≤ ‖f x‖ * ‖df‖ := by
      nlinarith [abs_nonneg ((f x).re * df.re + (f x).im * df.im), norm_nonneg (f x),
        norm_nonneg df, mul_nonneg (norm_nonneg (f x)) (norm_nonneg df),
        sq_abs ((f x).re * df.re + (f x).im * df.im)]
    linarith
  have hibp : ∀ a : Fin 3,
      ∫ x : E3, g x * fderiv ℝ (w a) x (EuclideanSpace.single a 1) =
        -∫ x : E3, fderiv ℝ g x (EuclideanSpace.single a 1) * w a x := by
    intro a
    let ea : E3 := EuclideanSpace.single a 1
    have hprod_cd : ContDiff ℝ 1 (fun x => g x * w a x) := hg_cd.mul (hw_cd a)
    have hprod_supp : HasCompactSupport (fun x => g x * w a x) := hg_supp.mul_right
    have hz := integral_fderiv_single_eq_zero hprod_cd hprod_supp a
    have hprod_rule : ∀ x : E3, fderiv ℝ (fun z => g z * w a z) x ea =
        g x * fderiv ℝ (w a) x ea + fderiv ℝ g x ea * w a x := by
      intro x
      have hd := (hg_cd.differentiable (by norm_num) x).hasFDerivAt.mul
        ((hw_cd a).differentiable (by norm_num) x).hasFDerivAt
      change fderiv ℝ (g * w a) x ea = _
      rw [hd.fderiv]
      simp [mul_comm, add_comm]
    have hI1 : Integrable (fun x : E3 => g x * fderiv ℝ (w a) x ea) volume :=
      (hg_cd.continuous.mul (((hw_cd a).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply
        continuous_const)).integrable_of_hasCompactSupport hg_supp.mul_right
    have hI2 : Integrable (fun x : E3 => fderiv ℝ g x ea * w a x) volume :=
      ((((hg_cd.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).mul
        (hw_cd a).continuous)).integrable_of_hasCompactSupport (hg_supp.fderiv_apply ℝ ea).mul_right
    have hsum : (∫ x : E3, g x * fderiv ℝ (w a) x ea) + (∫ x : E3, fderiv ℝ g x ea * w a x) = 0 := by
      rw [← integral_add hI1 hI2]
      convert hz using 1
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => (hprod_rule x).symm)
    linarith
  have hI_int : Integrable (fun x : E3 => g x / r2 x) volume :=
    (hg_cd.continuous.div hr2_cd.continuous (fun x => (hr2_pos x).ne')).integrable_of_hasCompactSupport
      (by
        apply HasCompactSupport.of_support_subset_isCompact hg_supp.isCompact
        intro x hx; rw [Function.mem_support] at hx
        exact subset_tsupport g (by intro h0; simp [h0] at hx))
  have hJ_int : ∀ a : Fin 3, Integrable (fun x : E3 => ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2) volume :=
    fun a => ((((hf.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2)).integrable_of_hasCompactSupport
      (by
        apply HasCompactSupport.of_support_subset_isCompact (hsupp.fderiv_apply ℝ (EuclideanSpace.single a 1)).isCompact
        intro x hx; rw [Function.mem_support] at hx
        exact subset_tsupport _ (by intro h0; simp [h0] at hx))
  have hsum_int1 : ∀ a : Fin 3, Integrable (fun x : E3 => g x * fderiv ℝ (w a) x (EuclideanSpace.single a 1)) volume :=
    fun a => (hg_cd.continuous.mul (((hw_cd a).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply
      continuous_const)).integrable_of_hasCompactSupport hg_supp.mul_right
  have hsum_int2 : ∀ a : Fin 3, Integrable (fun x : E3 => -(fderiv ℝ g x (EuclideanSpace.single a 1) * w a x)) volume :=
    fun a => ((((hg_cd.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).mul
      (hw_cd a).continuous)).neg.integrable_of_hasCompactSupport
      ((hg_supp.fderiv_apply ℝ (EuclideanSpace.single a 1)).mul_right).neg
  have hlow : ∫ x : E3, g x / r2 x ≤
      ∑ a : Fin 3, ∫ x : E3, g x * fderiv ℝ (w a) x (EuclideanSpace.single a 1) := by
    rw [← integral_finsetSum Finset.univ (fun a _ => hsum_int1 a)]
    apply integral_mono hI_int (integrable_finsetSum Finset.univ (fun a _ => hsum_int1 a))
    intro x
    dsimp only
    have hnorm_eq : ∑ a : Fin 3, (x a) ^ 2 = ‖x‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have hcalc : ∑ a : Fin 3, g x * fderiv ℝ (w a) x (EuclideanSpace.single a 1) =
        g x * (‖x‖ ^ 2 + 3 * ε ^ 2) / (r2 x) ^ 2 := by
      simp_rw [hw_deriv, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hnorm_eq]
      simp only [r2]
      ring
    rw [hcalc]
    have hrp := hr2_pos x
    rw [div_le_div_iff₀ hrp (pow_pos hrp 2)]
    dsimp [g, r2]
    nlinarith [sq_nonneg ‖f x‖, sq_nonneg ε,
      mul_nonneg (sq_nonneg ‖f x‖) (show 0 ≤ ‖x‖ ^ 2 + ε ^ 2 by positivity),
      mul_nonneg (sq_nonneg ‖f x‖) (sq_nonneg ε)]
  have hup : ∑ a : Fin 3, ∫ x : E3, -(fderiv ℝ g x (EuclideanSpace.single a 1) * w a x) ≤
      (1 / 2 : ℝ) * (∫ x : E3, g x / r2 x) +
        2 * ∑ a : Fin 3, ∫ x : E3, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2 := by
    rw [← integral_finsetSum Finset.univ (fun a _ => hsum_int2 a),
      ← integral_finsetSum Finset.univ (fun a _ => hJ_int a),
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hI_int.const_mul (1 / 2)) ((integrable_finsetSum Finset.univ (fun a _ => hJ_int a)).const_mul 2)]
    apply integral_mono (integrable_finsetSum Finset.univ (fun a _ => hsum_int2 a))
      ((hI_int.const_mul (1 / 2)).add ((integrable_finsetSum Finset.univ (fun a _ => hJ_int a)).const_mul 2))
    intro x
    have hterm : ∀ a : Fin 3,
        -(fderiv ℝ g x (EuclideanSpace.single a 1) * w a x) ≤
          (1 / 2 : ℝ) * g x * ((x a) ^ 2 / (r2 x) ^ 2) +
            2 * ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2 := by
      intro a
      have h1 := neg_le_abs (fderiv ℝ g x (EuclideanSpace.single a 1) * w a x)
      rw [abs_mul] at h1
      have hwabs : |w a x| = |x a| / r2 x := by
        simp [w, abs_div, abs_of_pos (hr2_pos x)]
      have h2 := mul_le_mul_of_nonneg_right (hg_deriv_bound a x) (abs_nonneg (w a x))
      rw [hwabs] at h1 h2
      let A : ℝ := ‖f x‖ * |x a| / r2 x
      let B : ℝ := ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖
      have h3 : 2 * ‖f x‖ * B * (|x a| / r2 x) = 2 * A * B := by dsimp [A]; ring
      have h4 : 2 * A * B ≤ (1 / 2 : ℝ) * A ^ 2 + 2 * B ^ 2 := by
        nlinarith [sq_nonneg (A - 2 * B)]
      have h5 : A ^ 2 = g x * ((x a) ^ 2 / (r2 x) ^ 2) := by
        dsimp [A, g]; rw [div_pow, mul_pow, sq_abs]; ring
      rw [h5, ← mul_assoc] at h4
      linarith
    have hsum_le := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hterm a)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum] at hsum_le
    have hnorm_eq : ∑ a : Fin 3, (x a) ^ 2 = ‖x‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [hnorm_eq] at hsum_le
    have hfrac : ‖x‖ ^ 2 / (r2 x) ^ 2 ≤ 1 / r2 x := by
      have hrp := hr2_pos x
      rw [div_le_div_iff₀ (pow_pos hrp 2) hrp]
      dsimp [r2]
      nlinarith [sq_nonneg ‖x‖, sq_nonneg ε]
    have hg_nn : 0 ≤ (1 / 2 : ℝ) * g x := by dsimp [g]; positivity
    have hmul := mul_le_mul_of_nonneg_left hfrac hg_nn
    have hrew : (1 / 2 : ℝ) * g x * (1 / r2 x) = (1 / 2 : ℝ) * (g x / r2 x) := by ring
    dsimp only [Pi.add_apply]
    linarith
  have heq_ibp : ∑ a : Fin 3, ∫ x : E3, g x * fderiv ℝ (w a) x (EuclideanSpace.single a 1) =
      ∑ a : Fin 3, ∫ x : E3, -(fderiv ℝ g x (EuclideanSpace.single a 1) * w a x) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [integral_neg, hibp a]
  change ∫ x : E3, g x / r2 x ≤ _
  linarith

private lemma hardy_3d_cc1 {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) :
    ∫⁻ x : E3, ENNReal.ofReal (‖f x‖ ^ 2 / ‖x‖ ^ 2) ≤
      ENNReal.ofReal (4 * ∑ a : Fin 3, ∫ x : E3, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2) := by
  let fn : ℕ → E3 → ENNReal := fun k x =>
    ENNReal.ofReal (‖f x‖ ^ 2 / (‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2))
  have hmeas : ∀ k, Measurable (fn k) := fun k => by
    apply ENNReal.measurable_ofReal.comp
    exact ((hf.continuous.norm.pow 2).div
      ((continuous_norm.pow 2).add continuous_const)
      (fun x => (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) (pow_pos (one_div_pos.mpr (by positivity)) 2)).ne')).measurable
  have hmono : Monotone fn := by
    intro k₁ k₂ hk x
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_left (sq_nonneg _)
      (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) (pow_pos (one_div_pos.mpr (by positivity)) 2))
    have hle : (1 / ((k₂ : ℝ) + 1)) ^ 2 ≤ (1 / ((k₁ : ℝ) + 1)) ^ 2 := by
      have h1 : (0 : ℝ) < (k₁ : ℝ) + 1 := by positivity
      have h2 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
      have h3 : 1 / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le h1 h2
      exact pow_le_pow_left₀ (by positivity) h3 2
    linarith
  have hae : (fun x : E3 => ENNReal.ofReal (‖f x‖ ^ 2 / ‖x‖ ^ 2)) =ᵐ[volume]
      (fun x : E3 => ⨆ k : ℕ, fn k x) := by
    have hne0 : ∀ᵐ x : E3 ∂volume, x ≠ 0 := by
      rw [ae_iff]; simpa using volume_singleton_zero_e3
    filter_upwards [hne0] with x hx
    have hxpos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
    have hle : ∀ k : ℕ, fn k x ≤ ENNReal.ofReal (‖f x‖ ^ 2 / ‖x‖ ^ 2) := fun k =>
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (sq_nonneg _) hxpos
        (by linarith [sq_nonneg (1 / ((k : ℝ) + 1))]))
    have htend : Tendsto (fun k : ℕ => fn k x) atTop (nhds (ENNReal.ofReal (‖f x‖ ^ 2 / ‖x‖ ^ 2))) := by
      apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      have h0 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)) ^ 2) atTop (nhds 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
      have hden : Tendsto (fun k : ℕ => ‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2) atTop (nhds (‖x‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add h0
      exact tendsto_const_nhds.div hden hxpos.ne'
    exact le_antisymm
      (le_of_tendsto' htend (fun k => le_iSup (fun k => fn k x) k))
      (iSup_le hle)
  rw [lintegral_congr_ae hae, lintegral_iSup hmeas hmono]
  apply iSup_le
  intro k
  have hε : 0 < (1 / ((k : ℝ) + 1)) := by positivity
  have hbd := hardy_3d_eps hf hsupp hε
  have hint : Integrable (fun x : E3 => ‖f x‖ ^ 2 / (‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2)) volume :=
    ((hf.continuous.norm.pow 2).div ((continuous_norm.pow 2).add continuous_const)
      (fun x => (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)).ne')).integrable_of_hasCompactSupport
      (by
        apply HasCompactSupport.of_support_subset_isCompact hsupp.isCompact
        intro x hx; rw [Function.mem_support] at hx
        exact subset_tsupport f (by intro h0; simp [h0] at hx))
  have hof : ∫⁻ x : E3, fn k x =
      ENNReal.ofReal (∫ x : E3, ‖f x‖ ^ 2 / (‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall (fun x => by positivity))]
  rw [hof]
  exact ENNReal.ofReal_le_ofReal hbd

private lemma hardy_slice_cc1 {N : ℕ} {φ : (Fin N → E3) → ℂ}
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (i : Fin N) (c : ({k : Fin N // k ≠ i} → E3) → E3)
    (hc_meas : Measurable c) :
    ∫⁻ x : Fin N → E3,
        ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x i - c (fun k => x k.val)‖ ^ 2) ≤
      ENNReal.ofReal (4 * ∑ a : Fin 3, ∫ x : Fin N → E3, ‖fderiv ℝ φ x (dir i a)‖ ^ 2) := by
  let eqSub : (Fin N → E3) ≃ᵐ (({k : Fin N // k = i} → E3) × ({k : Fin N // k ≠ i} → E3)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => E3) (fun k => k = i)
  let eqOne : E3 ≃ᵐ ({k : Fin N // k = i} → E3) := by
    letI : Unique {k : Fin N // k = i} :=
      { default := ⟨i, rfl⟩, uniq := fun k => Subtype.ext k.property }
    exact (MeasurableEquiv.funUnique {k : Fin N // k = i} E3).symm
  have hmp_one : MeasurePreserving eqOne volume volume := by
    let : Unique {k : Fin N // k = i} :=
      { default := ⟨i, rfl⟩, uniq := fun k => Subtype.ext k.property }
    exact (volume_preserving_funUnique {k : Fin N // k = i} E3).symm
      (MeasurableEquiv.funUnique {k : Fin N // k = i} E3)
  let ev : (E3 × ({k : Fin N // k ≠ i} → E3)) ≃ᵐ (Fin N → E3) :=
    (MeasurableEquiv.prodCongr eqOne (MeasurableEquiv.refl ({k : Fin N // k ≠ i} → E3))).trans eqSub.symm
  have hmp_ev : MeasurePreserving ev (volume.prod volume) volume := by
    have hmp_sub := (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin N => E3) (fun k => k = i)).symm eqSub
    have hmp_prod : MeasurePreserving (Prod.map eqOne id) (volume.prod volume) (volume.prod volume) :=
      hmp_one.prod (MeasurePreserving.id (volume : Measure ({k : Fin N // k ≠ i} → E3)))
    have hvol_eq : @Measure.pi {k : Fin N // k = i} (fun _ => E3) (Fintype.subtypeEq i) (fun _ => inferInstance) (fun _ => volume) =
        @Measure.pi {k : Fin N // k = i} (fun _ => E3) (Subtype.fintype (fun k => k = i)) (fun _ => inferInstance) (fun _ => volume) :=
      congrArg (fun ft : Fintype {k : Fin N // k = i} => @Measure.pi {k : Fin N // k = i} (fun _ => E3) ft (fun _ => inferInstance) (fun _ => volume)) (Subsingleton.elim _ _)
    have hmp_sub' : MeasurePreserving eqSub.symm (volume.prod volume) volume := by
      refine ⟨eqSub.symm.measurable, ?_⟩
      show Measure.map (⇑eqSub.symm) ((@Measure.pi {k : Fin N // k = i} (fun _ => E3) (Fintype.subtypeEq i) (fun _ => inferInstance) (fun _ => volume)).prod volume) = volume
      rw [hvol_eq]
      exact hmp_sub.map_eq
    exact hmp_sub'.comp hmp_prod
  have hev_i : ∀ z y, ev (z, y) i = z := fun z y => by
    simp [ev, eqSub, eqOne, MeasurableEquiv.piEquivPiSubtypeProd]
    rfl
  have hev_ne : ∀ z y (k : {k : Fin N // k ≠ i}), ev (z, y) k.val = y k := fun z y k => by
    simp [ev, eqSub, eqOne, MeasurableEquiv.piEquivPiSubtypeProd, k.property]
    rfl
  have hev_add : ∀ z y (v : E3), ev (z + v, y) = ev (z, y) + Pi.single i v := by
    intro z y v
    funext k
    by_cases hk : k = i
    · subst hk; simp [hev_i, Pi.single_eq_same]
    · simp [hev_ne z y ⟨k, hk⟩, hev_ne (z + v) y ⟨k, hk⟩, Pi.single_eq_of_ne hk]
  have hmeas_lhs : Measurable (fun x : Fin N → E3 =>
      ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x i - c (fun k => x k.val)‖ ^ 2)) := by
    apply ENNReal.measurable_ofReal.comp
    refine ((hφ.continuous.norm.pow 2).measurable).div ?_
    exact (((continuous_apply i).measurable.sub
      (hc_meas.comp (measurable_pi_lambda _ (fun k => measurable_pi_apply k.val)))).norm).pow_const 2
  have hpull_l : ∫⁻ x : Fin N → E3,
        ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x i - c (fun k => x k.val)‖ ^ 2) =
      ∫⁻ y : {k : Fin N // k ≠ i} → E3, ∫⁻ z : E3,
        ENNReal.ofReal (‖φ (ev (z, y))‖ ^ 2 / ‖z - c y‖ ^ 2) := by
    rw [← hmp_ev.lintegral_comp hmeas_lhs]
    change ∫⁻ p : E3 × ({k : Fin N // k ≠ i} → E3),
        (fun x => ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x i - c (fun k => x k.val)‖ ^ 2)) (ev p) ∂(volume.prod volume) = _
    rw [lintegral_prod
      (fun p : E3 × ({k : Fin N // k ≠ i} → E3) =>
        ENNReal.ofReal (‖φ (ev p)‖ ^ 2 / ‖(ev p) i - c (fun k => (ev p) k.val)‖ ^ 2))
      (hmeas_lhs.comp hmp_ev.measurable).aemeasurable,
      lintegral_lintegral_swap
        (f := fun z y => ENNReal.ofReal (‖φ (ev (z, y))‖ ^ 2 / ‖(ev (z, y)) i - c (fun k => (ev (z, y)) k.val)‖ ^ 2))
        (hmeas_lhs.comp hmp_ev.measurable).aemeasurable]
    apply lintegral_congr; intro y
    apply lintegral_congr; intro z
    simp [hev_i, hev_ne]
  have hslice_bd : ∀ y : {k : Fin N // k ≠ i} → E3,
      ∫⁻ z : E3, ENNReal.ofReal (‖φ (ev (z, y))‖ ^ 2 / ‖z - c y‖ ^ 2) ≤
        ENNReal.ofReal 4 * ∑ a : Fin 3,
          ∫⁻ z : E3, ENNReal.ofReal (‖fderiv ℝ φ (ev (z, y)) (dir i a)‖ ^ 2) := by
    intro y
    let fy : E3 → ℂ := fun w => φ (ev (w + c y, y))
    have haff : ContDiff ℝ 1 (fun w : E3 => ev (w + c y, y)) := by
      have heq : (fun w : E3 => ev (w + c y, y)) =
          (fun w : E3 => ev (c y, y) + (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N => E3) i) w) := by
        ext w k
        by_cases hk : k = i
        · subst hk; simp [hev_i, add_comm]
        · simp [hev_ne _ _ ⟨k, hk⟩, Pi.single_eq_of_ne hk]
      rw [heq]
      exact contDiff_const.add (ContinuousLinearMap.contDiff _)
    have hfy_cd : ContDiff ℝ 1 fy := hφ.comp haff
    have hfy_supp : HasCompactSupport fy := by
      obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_ball (0 : Fin N → E3)
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (max R 0 + ‖c y‖))
      intro w hw
      rw [Function.mem_support] at hw
      have hmem : ev (w + c y, y) ∈ tsupport φ := subset_tsupport φ hw
      have hdist : ‖ev (w + c y, y)‖ < R := by simpa [dist_zero_right] using Metric.mem_ball.mp (hR hmem)
      have hnorm : ‖w + c y‖ ≤ ‖ev (w + c y, y)‖ := by
        simpa [hev_i] using norm_le_pi_norm (ev (w + c y, y)) i
      have htri : ‖w‖ ≤ ‖w + c y‖ + ‖c y‖ := by
        calc ‖w‖ = ‖(w + c y) - c y‖ := by congr 1; abel
          _ ≤ ‖w + c y‖ + ‖c y‖ := norm_sub_le _ _
      simp only [Metric.mem_closedBall, dist_zero_right]
      linarith [le_max_left R 0]
    have hfy_deriv : ∀ (a : Fin 3) (w : E3),
        fderiv ℝ fy w (EuclideanSpace.single a 1) =
          fderiv ℝ φ (ev (w + c y, y)) (dir i a) := by
      intro a w
      have hlin : HasFDerivAt (fun u : E3 => ev (u + c y, y))
          (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N => E3) i) w := by
        have heq : (fun u : E3 => ev (u + c y, y)) =
            (fun u : E3 => ev (c y, y) +
              (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N => E3) i) u) := by
          ext u k
          by_cases hk : k = i
          · subst hk; simp [hev_i, add_comm]
          · simp [hev_ne _ _ ⟨k, hk⟩, Pi.single_eq_of_ne hk]
        rw [heq]
        simpa using (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N => E3) i).hasFDerivAt.const_add (ev (c y, y))
      have hd := (hφ.differentiable (by norm_num) (ev (w + c y, y))).hasFDerivAt.comp w hlin
      change fderiv ℝ (φ ∘ fun u => ev (u + c y, y)) w _ = _
      rw [hd.fderiv]
      simp [dir, ContinuousLinearMap.single_apply]
    have hh3 := hardy_3d_cc1 hfy_cd hfy_supp
    have hshift_l : ∫⁻ z : E3, ENNReal.ofReal (‖φ (ev (z, y))‖ ^ 2 / ‖z - c y‖ ^ 2) =
        ∫⁻ w : E3, ENNReal.ofReal (‖fy w‖ ^ 2 / ‖w‖ ^ 2) := by
      rw [← lintegral_add_right_eq_self (μ := volume)
        (fun z : E3 => ENNReal.ofReal (‖φ (ev (z, y))‖ ^ 2 / ‖z - c y‖ ^ 2)) (c y)]
      apply lintegral_congr; intro w; simp [fy]
    have hshift_r : ∀ a : Fin 3,
        ∫⁻ w : E3, ENNReal.ofReal (‖fderiv ℝ fy w (EuclideanSpace.single a 1)‖ ^ 2) =
        ∫⁻ z : E3, ENNReal.ofReal (‖fderiv ℝ φ (ev (z, y)) (dir i a)‖ ^ 2) := by
      intro a
      simp_rw [hfy_deriv]
      exact lintegral_add_right_eq_self
        (fun z : E3 => ENNReal.ofReal (‖fderiv ℝ φ (ev (z, y)) (dir i a)‖ ^ 2)) (c y)
    rw [hshift_l]
    refine hh3.trans_eq ?_
    have hJ_int : ∀ a : Fin 3,
        Integrable (fun w : E3 => ‖fderiv ℝ fy w (EuclideanSpace.single a 1)‖ ^ 2) volume :=
      fun a => ((((hfy_cd.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2)).integrable_of_hasCompactSupport
        (by
          apply HasCompactSupport.of_support_subset_isCompact (hfy_supp.fderiv_apply ℝ _).isCompact
          intro w hw; rw [Function.mem_support] at hw
          exact subset_tsupport (fun x => fderiv ℝ fy x (EuclideanSpace.single a 1))
            (by intro h0; simp [h0] at hw))
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_sum_of_nonneg (fun a _ => integral_nonneg (fun _ => sq_nonneg _))]
    congr 1
    apply Finset.sum_congr rfl; intro a _
    rw [ofReal_integral_eq_lintegral_ofReal (hJ_int a) (Eventually.of_forall (fun _ => sq_nonneg _)),
      hshift_r a]
  rw [hpull_l]
  calc ∫⁻ y, ∫⁻ z, ENNReal.ofReal (‖φ (ev (z, y))‖ ^ 2 / ‖z - c y‖ ^ 2)
      ≤ ∫⁻ y, ENNReal.ofReal 4 * ∑ a : Fin 3,
          ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ φ (ev (z, y)) (dir i a)‖ ^ 2) :=
        lintegral_mono hslice_bd
    _ = ENNReal.ofReal 4 * ∑ a : Fin 3, ∫⁻ y, ∫⁻ z,
          ENNReal.ofReal (‖fderiv ℝ φ (ev (z, y)) (dir i a)‖ ^ 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum]
        intro a _
        have hma : Measurable (fun x : Fin N → E3 => ENNReal.ofReal (‖fderiv ℝ φ x (dir i a)‖ ^ 2)) :=
          ENNReal.measurable_ofReal.comp
            ((((hφ.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2).measurable)
        exact ((hma.comp hmp_ev.measurable).comp measurable_swap).lintegral_prod_right'
    _ = ENNReal.ofReal (4 * ∑ a : Fin 3, ∫ x : Fin N → E3, ‖fderiv ℝ φ x (dir i a)‖ ^ 2) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
          ENNReal.ofReal_sum_of_nonneg (fun a _ => integral_nonneg (fun _ => sq_nonneg _))]
        congr 1
        apply Finset.sum_congr rfl; intro a _
        have hma : Measurable (fun x : Fin N → E3 => ENNReal.ofReal (‖fderiv ℝ φ x (dir i a)‖ ^ 2)) :=
          ENNReal.measurable_ofReal.comp
            ((((hφ.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2).measurable)
        have hpull_r : ∫⁻ y, ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ φ (ev (z, y)) (dir i a)‖ ^ 2) =
            ∫⁻ x : Fin N → E3, ENNReal.ofReal (‖fderiv ℝ φ x (dir i a)‖ ^ 2) := by
          rw [← lintegral_lintegral_swap
            (f := fun z y => ENNReal.ofReal (‖fderiv ℝ φ (ev (z, y)) (dir i a)‖ ^ 2))
            (hma.comp hmp_ev.measurable).aemeasurable,
            ← lintegral_prod
              (fun p : E3 × ({k : Fin N // k ≠ i} → E3) => ENNReal.ofReal (‖fderiv ℝ φ (ev p) (dir i a)‖ ^ 2))
              (hma.comp hmp_ev.measurable).aemeasurable,
            hmp_ev.lintegral_comp hma]
        have hia : Integrable (fun x : Fin N → E3 => ‖fderiv ℝ φ x (dir i a)‖ ^ 2) volume :=
          ((((hφ.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2)).integrable_of_hasCompactSupport
            (by
              apply HasCompactSupport.of_support_subset_isCompact (hsupp.fderiv_apply ℝ (dir i a)).isCompact
              intro x hx; rw [Function.mem_support] at hx
              exact subset_tsupport (fun x => fderiv ℝ φ x (dir i a)) (by intro h0; simp [h0] at hx))
        rw [hpull_r, ofReal_integral_eq_lintegral_ofReal hia (Eventually.of_forall (fun _ => sq_nonneg _))]

/-! ### Section 2: Translation continuity, mollification, and C_c^1 density in H^1 -/

private lemma tendsto_l2_sub_right {N : ℕ} {f : (Fin N → E3) → ℂ} (hf : MemLp f 2) :
    Tendsto (fun y : Fin N → E3 => ∫ x : Fin N → E3, ‖f (x - y) - f x‖ ^ 2) (nhds 0) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη_pos : 0 < Real.sqrt (ε / 12) := Real.sqrt_pos.mpr (by positivity)
  have heps_ne : ENNReal.ofReal (Real.sqrt (ε / 12)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hη_pos).ne'
  obtain ⟨g, hgsupp, hglp, hgcont, hgmem⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ENNReal) ≠ ⊤) heps_ne
  have hfg_sq : ∫ x : Fin N → E3, ‖f x - g x‖ ^ 2 ≤ ε / 12 := by
    have heq := eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ENNReal) ≠ 0)
      (by norm_num : (2 : ENNReal) ≠ ⊤) (f := f - g) (μ := volume)
    rw [ENNReal.toReal_ofNat] at heq
    have h1 := hglp
    rw [heq] at h1
    have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one] at h2
    have hof_sq : ENNReal.ofReal (Real.sqrt (ε / 12)) ^ (2 : ℝ) = ENNReal.ofReal (ε / 12) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    have hlhs : ∫⁻ x, ‖(f - g) x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∫ x, ‖f x - g x‖ ^ 2) := by
      change ∫⁻ x, ‖(f - g) x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖(f - g) x‖ ^ 2)
      rw [← lintegral_ofReal_sq_eq (hf.sub hgmem)]
      apply lintegral_congr; intro x
      simp only [Pi.sub_apply]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hlhs, hof_sq] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
  obtain ⟨R, hR⟩ := hgsupp.isCompact.isBounded.subset_ball (0 : Fin N → E3)
  let K : Set (Fin N → E3) := Metric.closedBall 0 (max R 0 + 1)
  have hK_fin : volume K < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  let volK : ℝ := (volume K).toReal
  have hguc : UniformContinuous g := hgsupp.uniformContinuous_of_continuous hgcont
  have hδg_pos : 0 < Real.sqrt (ε / (6 * (volK + 1))) := Real.sqrt_pos.mpr (by positivity)
  rw [Metric.uniformContinuous_iff] at hguc
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hguc (Real.sqrt (ε / (6 * (volK + 1)))) hδg_pos
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (lt_min hδ₀_pos zero_lt_one)) ?_
  intro y hy
  have hy_lt : ‖y‖ < min δ₀ 1 := by simpa [dist_zero_right] using Metric.mem_ball.mp hy
  have hy_δ : ‖y‖ < δ₀ := lt_of_lt_of_le hy_lt (min_le_left _ _)
  have hy_1 : ‖y‖ < 1 := lt_of_lt_of_le hy_lt (min_le_right _ _)
  have hshift_f : MemLp (fun x : Fin N → E3 => f (x - y)) 2 :=
    hf.comp_measurePreserving (measurePreserving_sub_right volume y)
  have hshift_g : MemLp (fun x : Fin N → E3 => g (x - y)) 2 :=
    hgmem.comp_measurePreserving (measurePreserving_sub_right volume y)
  have hIfg : Integrable (fun x => ‖f x - g x‖ ^ 2) volume := (hf.sub hgmem).norm.integrable_sq
  have hIsfg : Integrable (fun x => ‖f (x - y) - g (x - y)‖ ^ 2) volume :=
    (hshift_f.sub hshift_g).norm.integrable_sq
  have hIg : Integrable (fun x => ‖g (x - y) - g x‖ ^ 2) volume :=
    (hshift_g.sub hgmem).norm.integrable_sq
  have hbd_pt : ∀ x, ‖f (x - y) - f x‖ ^ 2 ≤
      3 * (‖f (x - y) - g (x - y)‖ ^ 2 + ‖g (x - y) - g x‖ ^ 2 + ‖g x - f x‖ ^ 2) := by
    intro x
    have htri : ‖f (x - y) - f x‖ ≤
        ‖f (x - y) - g (x - y)‖ + ‖g (x - y) - g x‖ + ‖g x - f x‖ := by
      calc ‖f (x - y) - f x‖
          = ‖(f (x - y) - g (x - y)) + (g (x - y) - g x) + (g x - f x)‖ := by congr 1; ring
        _ ≤ ‖(f (x - y) - g (x - y)) + (g (x - y) - g x)‖ + ‖g x - f x‖ := norm_add_le _ _
        _ ≤ ‖f (x - y) - g (x - y)‖ + ‖g (x - y) - g x‖ + ‖g x - f x‖ := by
            linarith [norm_add_le (f (x - y) - g (x - y)) (g (x - y) - g x)]
    have hsq : ‖f (x - y) - f x‖ ^ 2 ≤
        (‖f (x - y) - g (x - y)‖ + ‖g (x - y) - g x‖ + ‖g x - f x‖) ^ 2 := by
      nlinarith [norm_nonneg (f (x - y) - f x)]
    exact hsq.trans (sq_add3_le_three _ _ _)
  have hIg_le : ∫ x, ‖g (x - y) - g x‖ ^ 2 ≤ ε / (6 * (volK + 1)) * volK := by
    have hpt : ∀ x, ‖g (x - y) - g x‖ ^ 2 ≤
        K.indicator (fun _ => ε / (6 * (volK + 1))) x := by
      intro x
      by_cases hxK : x ∈ K
      · rw [Set.indicator_of_mem hxK]
        have hd : dist (x - y) x < δ₀ := by simpa [dist_eq_norm] using hy_δ
        have hlt := hδ₀ hd
        rw [dist_eq_norm] at hlt
        nlinarith [norm_nonneg (g (x - y) - g x), Real.sq_sqrt (show 0 ≤ ε / (6 * (volK + 1)) by positivity)]
      · rw [Set.indicator_of_notMem hxK]
        have hxgt : max R 0 + 1 < ‖x‖ := by
          simpa [K, Metric.mem_closedBall, dist_zero_right] using hxK
        have hg1 : g x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => by
          have : ‖x‖ < R := by simpa [dist_zero_right] using Metric.mem_ball.mp (hR hm)
          linarith [le_max_left R 0])
        have hg2 : g (x - y) = 0 := image_eq_zero_of_notMem_tsupport (fun hm => by
          have : ‖x - y‖ < R := by simpa [dist_zero_right] using Metric.mem_ball.mp (hR hm)
          have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
            calc ‖x‖ = ‖(x - y) + y‖ := by congr 1; abel
              _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
          linarith [le_max_left R 0])
        simp [hg1, hg2]
    have hIK : Integrable (K.indicator (fun _ : Fin N → E3 => ε / (6 * (volK + 1)))) volume :=
      (integrableOn_const (hs := hK_fin.ne)).integrable_indicator measurableSet_closedBall
    calc ∫ x, ‖g (x - y) - g x‖ ^ 2
        ≤ ∫ x, K.indicator (fun _ => ε / (6 * (volK + 1))) x := integral_mono hIg hIK hpt
      _ = volK * (ε / (6 * (volK + 1))) := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
          simp [K, volK, Measure.real]
      _ = ε / (6 * (volK + 1)) * volK := mul_comm _ _
  have hshift_eq : ∫ x, ‖f (x - y) - g (x - y)‖ ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 :=
    integral_sub_right_eq_self (fun x => ‖f x - g x‖ ^ 2) y
  have hsym_eq : ∫ x, ‖g x - f x‖ ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 :=
    integral_congr_ae (Eventually.of_forall (fun x => by dsimp only; rw [norm_sub_rev]))
  have htot : ∫ x, ‖f (x - y) - f x‖ ^ 2 ≤
      3 * ((∫ x, ‖f (x - y) - g (x - y)‖ ^ 2) + (∫ x, ‖g (x - y) - g x‖ ^ 2) + (∫ x, ‖g x - f x‖ ^ 2)) := by
    have hsum_eq : 3 * ((∫ x, ‖f (x - y) - g (x - y)‖ ^ 2) + (∫ x, ‖g (x - y) - g x‖ ^ 2) + (∫ x, ‖g x - f x‖ ^ 2)) =
        ∫ x, 3 * (‖f (x - y) - g (x - y)‖ ^ 2 + ‖g (x - y) - g x‖ ^ 2 + ‖g x - f x‖ ^ 2) := by
      have h1 : (∫ x, ‖f (x - y) - g (x - y)‖ ^ 2) + (∫ x, ‖g (x - y) - g x‖ ^ 2) =
          ∫ x, (‖f (x - y) - g (x - y)‖ ^ 2 + ‖g (x - y) - g x‖ ^ 2) :=
        (integral_add hIsfg hIg).symm
      have h2 : (∫ x, (‖f (x - y) - g (x - y)‖ ^ 2 + ‖g (x - y) - g x‖ ^ 2)) + (∫ x, ‖g x - f x‖ ^ 2) =
          ∫ x, (‖f (x - y) - g (x - y)‖ ^ 2 + ‖g (x - y) - g x‖ ^ 2 + ‖g x - f x‖ ^ 2) :=
        (integral_add (hIsfg.add hIg) (hgmem.sub hf).norm.integrable_sq).symm
      rw [h1, h2, ← integral_const_mul]
    rw [hsum_eq]
    exact integral_mono ((hshift_f.sub hf).norm.integrable_sq)
      (((hIsfg.add hIg).add (hgmem.sub hf).norm.integrable_sq).const_mul 3) hbd_pt
  rw [hshift_eq, hsym_eq] at htot
  have hfrac_lt : ε / (6 * (volK + 1)) * volK < ε / 6 := by
    have hvk_nn : 0 ≤ volK := ENNReal.toReal_nonneg
    have hpos : 0 < volK + 1 := by linarith
    have heq_f : ε / (6 * (volK + 1)) * volK = (ε / 6) * (volK / (volK + 1)) := by
      field_simp [hpos.ne']
    rw [heq_f]
    have hlt1 : volK / (volK + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
    nlinarith
  have hnn : 0 ≤ ∫ x, ‖f (x - y) - f x‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  change dist (∫ x, ‖f (x - y) - f x‖ ^ 2) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

private noncomputable def moll {N : ℕ} (δ : ℝ) (hδ : 0 < δ) : (Fin N → E3) → ℝ :=
  (⟨δ / 2, δ, by linarith, by linarith⟩ : ContDiffBump (0 : Fin N → E3)).normed volume

private lemma moll_props {N : ℕ} (δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ 1 (moll (N := N) δ hδ) ∧
    HasCompactSupport (moll (N := N) δ hδ) ∧
    (∀ y, 0 ≤ moll (N := N) δ hδ y) ∧
    (∫ y : Fin N → E3, moll δ hδ y = 1) ∧
    (∀ y, δ ≤ ‖y‖ → moll (N := N) δ hδ y = 0) := by
  let b : ContDiffBump (0 : Fin N → E3) := ⟨δ / 2, δ, by linarith, by linarith⟩
  refine ⟨b.contDiff_normed (n := 1), b.hasCompactSupport_normed, b.nonneg_normed,
    b.integral_normed, ?_⟩
  intro y hy
  by_contra hne
  have hmem : y ∈ Function.support (b.normed volume) := hne
  rw [b.support_normed_eq] at hmem
  have : ‖y‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hmem
  linarith

private noncomputable def conv {N : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (u : (Fin N → E3) → ℂ) (x : Fin N → E3) : ℂ :=
  ∫ y : Fin N → E3, (moll δ hδ y : ℂ) * u (x - y)

private lemma conv_eq_swap {N : ℕ} (δ : ℝ) (hδ : 0 < δ) (u : (Fin N → E3) → ℂ) (x : Fin N → E3) :
    conv δ hδ u x = ∫ z : Fin N → E3, (moll δ hδ (x - z) : ℂ) * u z := by
  unfold conv
  have := integral_sub_left_eq_self (fun z : Fin N → E3 => (moll δ hδ (x - z) : ℂ) * u z) volume x
  simpa using this

private lemma continuous_smulRight_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (fun p : (E →L[ℝ] ℝ) × ℂ => p.1.smulRight p.2) := by
  have hb : IsBoundedBilinearMap ℝ (fun p : (E →L[ℝ] ℝ) × ℂ => p.1.smulRight p.2) :=
    { add_left := fun f g c => by ext v; simp [add_smul]
      smul_left := fun r f c => by ext v; simp; ring
      add_right := fun f c d => by ext v; simp [smul_add]
      smul_right := fun r f c => by ext v; simp; ring
      bound := ⟨1, zero_lt_one, fun f c => by
        rw [one_mul]
        apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        intro v
        simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
        calc ‖f v‖ * ‖c‖ ≤ (‖f‖ * ‖v‖) * ‖c‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm f v) (norm_nonneg c)
          _ = ‖f‖ * ‖c‖ * ‖v‖ := by ring⟩ }
  exact hb.continuous

private lemma conv_contDiff_and_fderiv {N : ℕ} (δ : ℝ) (hδ : 0 < δ)
    {u : (Fin N → E3) → ℂ} (hu : MemLp u 2) :
    ContDiff ℝ 1 (conv δ hδ u) ∧
    ∀ x v, fderiv ℝ (conv δ hδ u) x v =
      ∫ z : Fin N → E3, (fderiv ℝ (moll δ hδ) (x - z) v : ℂ) * u z := by
  obtain ⟨hcd, hsupp, hnn, hint1, hzero⟩ := moll_props (N := N) δ hδ
  have hfd_cont : Continuous (fderiv ℝ (moll (N := N) δ hδ)) :=
    (hcd.fderiv_right (m := 0) (by norm_num)).continuous
  have hfd_supp : HasCompactSupport (fderiv ℝ (moll (N := N) δ hδ)) := hsupp.fderiv ℝ
  obtain ⟨B, hB⟩ := hfd_supp.exists_bound_of_continuous hfd_cont
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcd.continuous
  let mkL : (Fin N → E3) → (Fin N → E3) → (Fin N → E3) →L[ℝ] ℂ := fun x z =>
    (fderiv ℝ (moll δ hδ) (x - z)).smulRight (u z)
  have hmkL_apply : ∀ x z v, mkL x z v = (fderiv ℝ (moll δ hδ) (x - z) v : ℂ) * u z := by
    intro x z v; simp [mkL, Complex.real_smul]
  have hmkL_norm : ∀ x z, ‖mkL x z‖ ≤ ‖fderiv ℝ (moll δ hδ) (x - z)‖ * ‖u z‖ := by
    intro x z
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [hmkL_apply, norm_mul, Complex.norm_real]
    calc ‖fderiv ℝ (moll δ hδ) (x - z) v‖ * ‖u z‖
        ≤ (‖fderiv ℝ (moll δ hδ) (x - z)‖ * ‖v‖) * ‖u z‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg _)
      _ = ‖fderiv ℝ (moll δ hδ) (x - z)‖ * ‖u z‖ * ‖v‖ := by ring
  have hball_int : ∀ (x₀ : Fin N → E3) (r : ℝ),
      Integrable ((Metric.closedBall x₀ r).indicator (fun z => ‖u z‖)) volume := by
    intro x₀ r
    have hK_meas : MeasurableSet (Metric.closedBall x₀ r) := measurableSet_closedBall
    have hK_fin : volume (Metric.closedBall x₀ r) < ⊤ := (isCompact_closedBall _ _).measure_lt_top
    have h1 : MemLp ((Metric.closedBall x₀ r).indicator (fun _ : Fin N → E3 => (1 : ℝ))) 2 volume := by
      haveI : Fact (volume (Metric.closedBall x₀ r) < ⊤) := ⟨hK_fin⟩
      exact memLp_indicator_const 2 hK_meas (1 : ℝ) (Or.inr hK_fin.ne)
    have hmul := h1.integrable_mul hu.norm
    convert hmul using 1
    ext z; by_cases hz : z ∈ Metric.closedBall x₀ r <;> simp [hz]
  have hmkL_aem : ∀ x : Fin N → E3, AEStronglyMeasurable (mkL x) volume := by
    intro x
    have h1 : Continuous (fun z : Fin N → E3 => fderiv ℝ (moll δ hδ) (x - z)) :=
      hfd_cont.comp (continuous_const.sub continuous_id)
    have hsm : StronglyMeasurable (fun z : Fin N → E3 =>
        (fderiv ℝ (moll δ hδ) (x - z)).smulRight (hu.aestronglyMeasurable.mk u z)) :=
      (continuous_smulRight_clm (E := Fin N → E3)).comp_stronglyMeasurable
        (h1.stronglyMeasurable.prodMk hu.aestronglyMeasurable.stronglyMeasurable_mk)
    refine hsm.aestronglyMeasurable.congr ?_
    filter_upwards [hu.aestronglyMeasurable.ae_eq_mk.symm] with z hz
    simp [mkL, hz]
  have hhas : ∀ x₀ : Fin N → E3,
      HasFDerivAt (conv δ hδ u) (∫ z : Fin N → E3, mkL x₀ z) x₀ := by
    intro x₀
    have heq : conv δ hδ u = fun x => ∫ z : Fin N → E3, (moll δ hδ (x - z) : ℂ) * u z :=
      funext (conv_eq_swap δ hδ u)
    rw [heq]
    let K : Set (Fin N → E3) := Metric.closedBall x₀ (δ + 1)
    let bound : (Fin N → E3) → ℝ := fun z => max B 0 * K.indicator (fun z => ‖u z‖) z
    have hbound_int : Integrable bound volume := (hball_int x₀ (δ + 1)).const_mul (max B 0)
    have hF_meas : ∀ x : Fin N → E3,
        AEStronglyMeasurable (fun z => (moll δ hδ (x - z) : ℂ) * u z) volume :=
      fun x => ((Complex.continuous_ofReal.comp (hcd.continuous.comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable).mul hu.aestronglyMeasurable
    have hF_int : Integrable (fun z => (moll δ hδ (x₀ - z) : ℂ) * u z) volume := by
      refine ((hball_int x₀ (δ + 1)).const_mul (max C 0)).mono' (hF_meas x₀)
        (Eventually.of_forall (fun z => ?_))
      by_cases hz : z ∈ K
      · rw [Set.indicator_of_mem hz, norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left _ _)) (norm_nonneg _)
      · have hgt : δ < ‖x₀ - z‖ := by
          have h1 : δ + 1 < ‖z - x₀‖ := by simpa [K, Metric.mem_closedBall, dist_eq_norm] using hz
          rw [norm_sub_rev] at h1; linarith
        simp [hzero _ hgt.le]
        exact mul_nonneg (le_max_right C 0) (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
    have hF'_meas : AEStronglyMeasurable (mkL x₀) volume := hmkL_aem x₀
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.ball x₀ 1) (bound := bound)
      (Metric.ball_mem_nhds x₀ zero_lt_one) (Eventually.of_forall hF_meas) hF_int hF'_meas
    · refine Eventually.of_forall (fun z x hx => ?_)
      have hxz : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
      by_cases hz : z ∈ K
      · dsimp [bound]; rw [Set.indicator_of_mem hz]
        exact (hmkL_norm x z).trans
          (mul_le_mul_of_nonneg_right ((hB _).trans (le_max_left _ _)) (norm_nonneg _))
      · have hgt : δ < ‖x - z‖ := by
          have h1 : δ + 1 < ‖z - x₀‖ := by simpa [K, Metric.mem_closedBall, dist_eq_norm] using hz
          have htri : ‖z - x₀‖ ≤ ‖x - z‖ + ‖x - x₀‖ := by
            calc ‖z - x₀‖ = ‖(z - x) + (x - x₀)‖ := by congr 1; abel
              _ ≤ ‖z - x‖ + ‖x - x₀‖ := norm_add_le _ _
              _ = ‖x - z‖ + ‖x - x₀‖ := by rw [norm_sub_rev]
          linarith
        have hfd0 : fderiv ℝ (moll δ hδ) (x - z) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hmem
          have hmem' : x - z ∈ tsupport (moll δ hδ) := tsupport_fderiv_subset ℝ hmem
          let b : ContDiffBump (0 : Fin N → E3) := ⟨δ / 2, δ, by linarith, by linarith⟩
          have : x - z ∈ Metric.closedBall (0 : Fin N → E3) δ := by
            rwa [moll, b.tsupport_normed_eq] at hmem'
          have : ‖x - z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using this
          linarith
        simp [bound, mkL, hfd0]
        exact mul_nonneg (le_max_right B 0) (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
    · exact hbound_int
    · refine Eventually.of_forall (fun z x _ => ?_)
      have hsub : HasFDerivAt (fun y : Fin N → E3 => y - z) (ContinuousLinearMap.id ℝ (Fin N → E3)) x :=
        (hasFDerivAt_id (𝕜 := ℝ) x).sub_const z
      have hd1 : HasFDerivAt (fun y : Fin N → E3 => moll δ hδ (y - z)) (fderiv ℝ (moll δ hδ) (x - z)) x := by
        have h := (hcd.differentiable (by norm_num) (x - z)).hasFDerivAt.comp x hsub
        rwa [ContinuousLinearMap.comp_id] at h
      have hd2 := hd1.smul_const (u z)
      convert hd2 using 1
      ext y; simp [Complex.real_smul]
  have hL_cont : Continuous (fun x => ∫ z : Fin N → E3, mkL x z) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let K : Set (Fin N → E3) := Metric.closedBall x₀ (δ + 1)
    let bound : (Fin N → E3) → ℝ := fun z => max B 0 * K.indicator (fun z => ‖u z‖) z
    have hbound_int : Integrable bound volume := (hball_int x₀ (δ + 1)).const_mul (max B 0)
    have hcont_ball : ContinuousOn (fun x => ∫ z : Fin N → E3, mkL x z) (Metric.ball x₀ 1) := by
      have : Continuous (fun x : Metric.ball x₀ 1 => ∫ z : Fin N → E3, mkL x.val z) := by
        apply continuous_of_dominated (bound := bound)
        · intro x
          exact hmkL_aem x.val
        · intro x
          refine Eventually.of_forall (fun z => ?_)
          have hxz : ‖x.val - x₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp x.property
          by_cases hz : z ∈ K
          · dsimp [bound]; rw [Set.indicator_of_mem hz]
            exact (hmkL_norm x.val z).trans
              (mul_le_mul_of_nonneg_right ((hB _).trans (le_max_left _ _)) (norm_nonneg _))
          · have hgt : δ < ‖x.val - z‖ := by
              have h1 : δ + 1 < ‖z - x₀‖ := by simpa [K, Metric.mem_closedBall, dist_eq_norm] using hz
              have htri : ‖z - x₀‖ ≤ ‖x.val - z‖ + ‖x.val - x₀‖ := by
                calc ‖z - x₀‖ = ‖(z - x.val) + (x.val - x₀)‖ := by congr 1; abel
                  _ ≤ ‖z - x.val‖ + ‖x.val - x₀‖ := norm_add_le _ _
                  _ = ‖x.val - z‖ + ‖x.val - x₀‖ := by rw [norm_sub_rev]
              linarith
            have hfd0 : fderiv ℝ (moll δ hδ) (x.val - z) = 0 := by
              apply image_eq_zero_of_notMem_tsupport
              intro hmem
              have hmem' : x.val - z ∈ tsupport (moll δ hδ) := tsupport_fderiv_subset ℝ hmem
              let b : ContDiffBump (0 : Fin N → E3) := ⟨δ / 2, δ, by linarith, by linarith⟩
              have : x.val - z ∈ Metric.closedBall (0 : Fin N → E3) δ := by
                rwa [moll, b.tsupport_normed_eq] at hmem'
              have : ‖x.val - z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using this
              linarith
            simp [bound, mkL, hfd0]
            exact mul_nonneg (le_max_right B 0) (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
        · exact hbound_int
        · refine Eventually.of_forall (fun z => ?_)
          have h1 : Continuous (fun x : Metric.ball x₀ 1 => fderiv ℝ (moll δ hδ) (x.val - z)) :=
            hfd_cont.comp (continuous_subtype_val.sub continuous_const)
          exact continuous_smulRight_clm.comp (h1.prodMk continuous_const)
      exact continuousOn_iff_continuous_domRestrict.mpr this
    exact hcont_ball.continuousAt (Metric.ball_mem_nhds x₀ zero_lt_one)
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (hhas x).differentiableAt, ?_⟩, ?_⟩
  · simpa [funext fun x => (hhas x).fderiv] using hL_cont
  · intro x v
    rw [(hhas x).fderiv]
    have hint_L : Integrable (mkL x) volume := by
      have hm : AEStronglyMeasurable (mkL x) volume := hmkL_aem x
      refine ((hball_int x δ).const_mul (max B 0)).mono' hm (Eventually.of_forall (fun z => ?_))
      by_cases hz : z ∈ Metric.closedBall x δ
      · rw [Set.indicator_of_mem hz]
        exact (hmkL_norm x z).trans
          (mul_le_mul_of_nonneg_right ((hB _).trans (le_max_left _ _)) (norm_nonneg _))
      · have hgt : δ < ‖x - z‖ := by
          have h1 : δ < ‖z - x‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
          rwa [norm_sub_rev] at h1
        have hfd0 : fderiv ℝ (moll δ hδ) (x - z) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hmem
          have hmem' : x - z ∈ tsupport (moll δ hδ) := tsupport_fderiv_subset ℝ hmem
          let b : ContDiffBump (0 : Fin N → E3) := ⟨δ / 2, δ, by linarith, by linarith⟩
          have : x - z ∈ Metric.closedBall (0 : Fin N → E3) δ := by
            rwa [moll, b.tsupport_normed_eq] at hmem'
          have : ‖x - z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using this
          linarith
        simp [mkL, hfd0]
        exact mul_nonneg (le_max_right B 0) (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
    rw [ContinuousLinearMap.integral_apply hint_L v]
    apply integral_congr_ae
    exact Eventually.of_forall (fun z => hmkL_apply x z v)

private lemma conv_fderiv_eq_conv_weakGrad {N : ℕ} (δ : ℝ) (hδ : 0 < δ)
    {u : (Fin N → E3) → ℂ} {h : Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hu : MemLp u 2)
    (hwg : ∀ φ : (Fin N → E3) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ i a,
      ∫ x, u x * (fderiv ℝ φ x (dir i a) : ℂ) = -∫ x, h i a x * (φ x : ℂ))
    (x : Fin N → E3) (i : Fin N) (a : Fin 3) :
    fderiv ℝ (conv δ hδ u) x (dir i a) = conv δ hδ (h i a) x := by
  obtain ⟨hcd, hsupp, _, _, _⟩ := moll_props (N := N) δ hδ
  rw [(conv_contDiff_and_fderiv δ hδ hu).2 x (dir i a), conv_eq_swap]
  let φ : (Fin N → E3) → ℝ := fun z => moll δ hδ (x - z)
  have hφ_cd : ContDiff ℝ 1 φ := hcd.comp (contDiff_const.sub contDiff_id)
  have hφ_supp : HasCompactSupport φ := by
    let b : ContDiffBump (0 : Fin N → E3) := ⟨δ / 2, δ, by linarith, by linarith⟩
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x δ)
    intro z hz
    rw [Function.mem_support] at hz
    have hm : x - z ∈ tsupport (moll δ hδ) := subset_tsupport _ hz
    have : x - z ∈ Metric.closedBall (0 : Fin N → E3) δ := by
      rwa [moll, b.tsupport_normed_eq] at hm
    simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using this
  have hφ_fd : ∀ z, fderiv ℝ φ z (dir i a) = -fderiv ℝ (moll δ hδ) (x - z) (dir i a) := by
    intro z
    have hsub : HasFDerivAt (fun w : Fin N → E3 => x - w) (-ContinuousLinearMap.id ℝ (Fin N → E3)) z := by
      simpa using (hasFDerivAt_id (𝕜 := ℝ) z).const_sub x
    have hd := (hcd.differentiable (by norm_num) (x - z)).hasFDerivAt.comp z hsub
    change fderiv ℝ (moll δ hδ ∘ fun w => x - w) z (dir i a) = _
    rw [hd.fderiv]
    simp
  have h := hwg φ hφ_cd hφ_supp i a
  have h1 : ∫ z, (fderiv ℝ (moll δ hδ) (x - z) (dir i a) : ℂ) * u z =
      -∫ z, u z * (fderiv ℝ φ z (dir i a) : ℂ) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall (fun z => by dsimp only; rw [hφ_fd z]; push_cast; ring)
  rw [h1, h, neg_neg]
  apply integral_congr_ae
  exact Eventually.of_forall (fun z => by simp [φ, mul_comm])

private lemma conv_l2_bound {N : ℕ} (δ : ℝ) (hδ : 0 < δ)
    {u : (Fin N → E3) → ℂ} (hu : MemLp u 2) :
    MemLp (conv δ hδ u) 2 ∧ ∫ x : Fin N → E3, ‖conv δ hδ u x‖ ^ 2 ≤ ∫ x : Fin N → E3, ‖u x‖ ^ 2 := by
  obtain ⟨hcd, hsupp, hnn, hint1, hzero⟩ := moll_props (N := N) δ hδ
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcd.continuous
  let u' := hu.aestronglyMeasurable.mk u
  have hu'_sm : StronglyMeasurable u' := hu.aestronglyMeasurable.stronglyMeasurable_mk
  have hu'_ae : u =ᵐ[volume] u' := hu.aestronglyMeasurable.ae_eq_mk
  have hu'_mem : MemLp u' 2 := hu.ae_eq hu'_ae
  have hconv_eq : ∀ x, conv δ hδ u x = conv δ hδ u' x := by
    intro x
    apply integral_congr_ae
    have hqmp := Measure.measurePreserving_sub_left volume x
    filter_upwards [hqmp.quasiMeasurePreserving.ae_eq_comp hu'_ae] with y hy
    change (moll δ hδ y : ℂ) * u (x - y) = (moll δ hδ y : ℂ) * u' (x - y)
    dsimp only [Function.comp_def] at hy
    rw [hy]
  have hpt : ∀ x, ENNReal.ofReal (‖conv δ hδ u' x‖ ^ 2) ≤
      ∫⁻ y, ENNReal.ofReal (moll δ hδ y * ‖u' (x - y)‖ ^ 2) := by
    intro x
    have hsqrt_m : MemLp (fun y : Fin N → E3 => Real.sqrt (moll δ hδ y)) 2 volume := by
      rw [memLp_two_iff_integrable_sq_norm (hcd.continuous.sqrt.aestronglyMeasurable)]
      have hint_m : Integrable (moll (N := N) δ hδ) volume :=
        hcd.continuous.integrable_of_hasCompactSupport hsupp
      refine hint_m.congr (Eventually.of_forall (fun y => ?_))
      dsimp only
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hnn y)]
    have hshift_u : MemLp (fun y => u' (x - y)) 2 volume :=
      hu'_mem.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
    have hconj : Real.HolderConjugate 2 2 := by constructor <;> norm_num
    have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have hcs_r : MemLp (fun y : Fin N → E3 => Real.sqrt (moll δ hδ y) * ‖u' (x - y)‖) 2 volume := by
      have hmr : AEStronglyMeasurable (fun y : Fin N → E3 => Real.sqrt (moll δ hδ y) * ‖u' (x - y)‖) volume :=
        hsqrt_m.aestronglyMeasurable.mul hshift_u.norm.aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hmr]
      have hsm_le : ∀ y, ‖Real.sqrt (moll δ hδ y) * ‖u' (x - y)‖‖ ^ 2 ≤
          max C 0 * ‖u' (x - y)‖ ^ 2 := by
        intro y
        rw [Real.norm_of_nonneg (by positivity), mul_pow, Real.sq_sqrt (hnn y)]
        exact mul_le_mul_of_nonneg_right ((le_trans (le_abs_self _) (hC y)).trans (le_max_left _ _)) (sq_nonneg _)
      exact (hshift_u.norm.integrable_sq.const_mul (max C 0)).mono' (hmr.norm.pow 2)
        (Eventually.of_forall (fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsm_le y))
    have hsqrt_m' : MemLp (fun y : Fin N → E3 => Real.sqrt (moll δ hδ y)) (ENNReal.ofReal 2) volume := by
      simpa [h2] using hsqrt_m
    have hcs_r' : MemLp (fun y : Fin N → E3 => Real.sqrt (moll δ hδ y) * ‖u' (x - y)‖) (ENNReal.ofReal 2) volume := by
      simpa [h2] using hcs_r
    have hcs := integral_mul_norm_le_Lp_mul_Lq hconj hsqrt_m' hcs_r'
    have hsq_le : ‖conv δ hδ u' x‖ ^ 2 ≤ ∫ y, moll δ hδ y * ‖u' (x - y)‖ ^ 2 := by
      have h1 : ‖conv δ hδ u' x‖ ≤ ∫ y, moll δ hδ y * ‖u' (x - y)‖ := by
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        apply integral_congr_ae
        exact Eventually.of_forall (fun y => by
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn y)])
      have h2' : ∫ y, moll δ hδ y * ‖u' (x - y)‖ =
          ∫ y, ‖Real.sqrt (moll δ hδ y)‖ * ‖Real.sqrt (moll δ hδ y) * ‖u' (x - y)‖‖ := by
        apply integral_congr_ae
        refine Eventually.of_forall (fun y => ?_)
        dsimp only
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity),
          ← mul_assoc, Real.mul_self_sqrt (hnn y)]
      have hl : (∫ y : Fin N → E3, ‖Real.sqrt (moll δ hδ y)‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = 1 := by
        have heq : ∫ y : Fin N → E3, ‖Real.sqrt (moll δ hδ y)‖ ^ (2 : ℝ) = ∫ y : Fin N → E3, moll δ hδ y := by
          apply integral_congr_ae; refine Eventually.of_forall (fun y => ?_)
          dsimp only
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; norm_cast; exact Real.sq_sqrt (hnn y)
        rw [heq, hint1, Real.one_rpow]
      have hr : (∫ y, ‖Real.sqrt (moll δ hδ y) * ‖u' (x - y)‖‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) =
          Real.sqrt (∫ y, moll δ hδ y * ‖u' (x - y)‖ ^ 2) := by
        rw [Real.sqrt_eq_rpow]; congr 1
        apply integral_congr_ae; refine Eventually.of_forall (fun y => ?_)
        dsimp only
        rw [Real.norm_of_nonneg (by positivity)]; norm_cast
        rw [mul_pow, Real.sq_sqrt (hnn y)]
      rw [h2'] at h1
      rw [hl, one_mul, hr] at hcs
      have hle := h1.trans hcs
      nlinarith [norm_nonneg (conv δ hδ u' x),
        Real.sq_sqrt (integral_nonneg (μ := volume) (fun y : Fin N → E3 => mul_nonneg (hnn y) (sq_nonneg ‖u' (x - y)‖)))]
    have hint_y : Integrable (fun y => moll δ hδ y * ‖u' (x - y)‖ ^ 2) volume :=
      (hshift_u.norm.integrable_sq.const_mul (max C 0)).mono'
        (hcd.continuous.aestronglyMeasurable.mul hshift_u.norm.integrable_sq.aestronglyMeasurable)
        (Eventually.of_forall (fun y => by
          rw [Real.norm_of_nonneg (mul_nonneg (hnn y) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right ((le_trans (le_abs_self _) (hC y)).trans (le_max_left _ _)) (sq_nonneg _)))
    calc ENNReal.ofReal (‖conv δ hδ u' x‖ ^ 2)
        ≤ ENNReal.ofReal (∫ y, moll δ hδ y * ‖u' (x - y)‖ ^ 2) := ENNReal.ofReal_le_ofReal hsq_le
      _ = ∫⁻ y, ENNReal.ofReal (moll δ hδ y * ‖u' (x - y)‖ ^ 2) :=
          ofReal_integral_eq_lintegral_ofReal hint_y
            (Eventually.of_forall (fun y => mul_nonneg (hnn y) (sq_nonneg _)))
  have hmeas_xy : Measurable (fun p : (Fin N → E3) × (Fin N → E3) =>
      ENNReal.ofReal (moll δ hδ p.2 * ‖u' (p.1 - p.2)‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((hcd.continuous.measurable.comp measurable_snd).mul
        ((hu'_sm.measurable.comp (measurable_fst.sub measurable_snd)).norm.pow_const 2))
  have hlin_le : ∫⁻ x, ENNReal.ofReal (‖conv δ hδ u x‖ ^ 2) ≤
      ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) := by
    calc ∫⁻ x, ENNReal.ofReal (‖conv δ hδ u x‖ ^ 2)
        = ∫⁻ x, ENNReal.ofReal (‖conv δ hδ u' x‖ ^ 2) := by
          apply lintegral_congr; intro x; rw [hconv_eq]
      _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (moll δ hδ y * ‖u' (x - y)‖ ^ 2) := lintegral_mono hpt
      _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (moll δ hδ y * ‖u' (x - y)‖ ^ 2) :=
          lintegral_lintegral_swap hmeas_xy.aemeasurable
      _ = ∫⁻ y, ENNReal.ofReal (moll δ hδ y) * ∫⁻ x, ENNReal.ofReal (‖u' x‖ ^ 2) := by
          apply lintegral_congr; intro y
          simp_rw [ENNReal.ofReal_mul (hnn y)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (‖u' x‖ ^ 2)) y]
      _ = (∫⁻ y, ENNReal.ofReal (moll δ hδ y)) * ∫⁻ x, ENNReal.ofReal (‖u' x‖ ^ 2) :=
          lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hcd.continuous.measurable)
      _ = ∫⁻ x, ENNReal.ofReal (‖u' x‖ ^ 2) := by
          rw [← ofReal_integral_eq_lintegral_ofReal
            (hcd.continuous.integrable_of_hasCompactSupport hsupp) (Eventually.of_forall hnn),
            hint1, ENNReal.ofReal_one, one_mul]
      _ = ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) := by
          apply lintegral_congr_ae
          filter_upwards [hu'_ae] with x hx; rw [hx]
  have hmem : MemLp (conv δ hδ u) 2 :=
    memLp_two_of_lintegral_sq_lt_top
      (conv_contDiff_and_fderiv δ hδ hu).1.continuous.aestronglyMeasurable
      (lt_of_le_of_lt hlin_le (by rw [lintegral_ofReal_sq_eq hu]; exact ENNReal.ofReal_lt_top))
  refine ⟨hmem, ?_⟩
  rw [lintegral_ofReal_sq_eq hmem, lintegral_ofReal_sq_eq hu] at hlin_le
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun _ => sq_nonneg _))).mp hlin_le

private lemma tendsto_conv_l2 {N : ℕ} {u : (Fin N → E3) → ℂ} (hu : MemLp u 2) :
    Tendsto (fun k : ℕ => ∫ x : Fin N → E3,
      ‖conv (1 / ((k : ℝ) + 1)) (by positivity) u x - u x‖ ^ 2) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htr := Metric.tendsto_nhds.mp (tendsto_l2_sub_right hu) (ε / 2) (by linarith)
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp htr
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / r)
  refine ⟨K, fun k hk => ?_⟩
  let δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < r := by
    dsimp [δ]
    have h1 : 1 / r < (k : ℝ) + 1 := by
      have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have h2 : 0 < (k : ℝ) + 1 := by positivity
    exact (div_lt_iff₀ h2).mpr (by
      have := (div_lt_iff₀ hr_pos).mp h1
      linarith)
  obtain ⟨hcd, hsupp, hnn, hint1, hzero⟩ := moll_props (N := N) δ hδ_pos
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcd.continuous
  let u' := hu.aestronglyMeasurable.mk u
  have hu'_sm : StronglyMeasurable u' := hu.aestronglyMeasurable.stronglyMeasurable_mk
  have hu'_ae : u =ᵐ[volume] u' := hu.aestronglyMeasurable.ae_eq_mk
  have hu'_mem : MemLp u' 2 := hu.ae_eq hu'_ae
  have hdiff_eq : ∀ᵐ x ∂volume, conv δ hδ_pos u x - u x =
      ∫ y : Fin N → E3, (moll δ hδ_pos y : ℂ) * (u' (x - y) - u' x) := by
    filter_upwards [hu'_ae] with x hx
    have hconv_eq : conv δ hδ_pos u x = conv δ hδ_pos u' x := by
      apply integral_congr_ae
      filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hu'_ae] with y hy
      change (moll δ hδ_pos y : ℂ) * u (x - y) = (moll δ hδ_pos y : ℂ) * u' (x - y)
      dsimp only [Function.comp_def] at hy
      rw [hy]
    rw [hconv_eq, hx]
    have h1 : ∫ y : Fin N → E3, (moll δ hδ_pos y : ℂ) * u' x = u' x := by
      rw [integral_mul_const]
      have : ∫ y : Fin N → E3, (moll δ hδ_pos y : ℂ) = ((∫ y : Fin N → E3, moll δ hδ_pos y : ℝ) : ℂ) :=
        integral_ofReal
      rw [this, hint1, Complex.ofReal_one, one_mul]
    have hI1 : Integrable (fun y => (moll δ hδ_pos y : ℂ) * u' (x - y)) volume := by
      have hsh := hu'_mem.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
      have hm_mem : MemLp (fun y : Fin N → E3 => (moll δ hδ_pos y : ℂ)) 2 volume := by
        have hmc : AEStronglyMeasurable (fun y : Fin N → E3 => (moll δ hδ_pos y : ℂ)) volume :=
          (Complex.continuous_ofReal.comp hcd.continuous).aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq_norm hmc]
        exact ((Complex.continuous_ofReal.comp hcd.continuous).norm.pow 2).integrable_of_hasCompactSupport
          (μ := volume)
          (by
            apply HasCompactSupport.of_support_subset_isCompact hsupp.isCompact
            intro y hy; rw [Function.mem_support] at hy
            exact subset_tsupport (moll δ hδ_pos) (by intro h0; simp [h0] at hy))
      exact hm_mem.integrable_mul hsh
    have hI2 : Integrable (fun y => (moll δ hδ_pos y : ℂ) * u' x) volume :=
      (Complex.continuous_ofReal.comp hcd.continuous).integrable_of_hasCompactSupport
        (hsupp.comp_left Complex.ofReal_zero) |>.mul_const (u' x)
    conv_lhs => rw [← h1, conv, ← integral_sub hI1 hI2]
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => by ring)
  have hpt : ∀ᵐ x ∂volume, ENNReal.ofReal (‖conv δ hδ_pos u x - u x‖ ^ 2) ≤
      ∫⁻ y, ENNReal.ofReal (moll δ hδ_pos y * ‖u' (x - y) - u' x‖ ^ 2) := by
    filter_upwards [hdiff_eq] with x hx
    rw [hx]
    have hsh := hu'_mem.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
    have hsqrt_m : MemLp (fun y : Fin N → E3 => Real.sqrt (moll δ hδ_pos y)) 2 volume := by
      rw [memLp_two_iff_integrable_sq_norm (hcd.continuous.sqrt.aestronglyMeasurable)]
      have hint_m : Integrable (moll (N := N) δ hδ_pos) volume :=
        hcd.continuous.integrable_of_hasCompactSupport hsupp
      exact hint_m.congr (Eventually.of_forall (fun y => by
        dsimp only
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hnn y)]))
    have hcs_r : MemLp (fun y => Real.sqrt (moll δ hδ_pos y) * ‖u' (x - y) - u' x‖) 2 volume := by
      have hm_r : AEStronglyMeasurable (fun y => Real.sqrt (moll δ hδ_pos y) * ‖u' (x - y) - u' x‖) volume :=
        hsqrt_m.aestronglyMeasurable.mul (hsh.aestronglyMeasurable.sub aestronglyMeasurable_const).norm
      rw [memLp_two_iff_integrable_sq_norm hm_r]
      have hdom : Integrable (fun y => 2 * (moll δ hδ_pos y * ‖u' (x - y)‖ ^ 2 + moll δ hδ_pos y * ‖u' x‖ ^ 2)) volume := by
        refine (Integrable.add ?_ ?_).const_mul 2
        · exact (hsh.norm.integrable_sq.const_mul (max C 0)).mono'
            (hcd.continuous.aestronglyMeasurable.mul hsh.norm.integrable_sq.aestronglyMeasurable)
            (Eventually.of_forall (fun y => by
              rw [Real.norm_of_nonneg (mul_nonneg (hnn y) (sq_nonneg _))]
              exact mul_le_mul_of_nonneg_right ((le_trans (le_abs_self _) (hC y)).trans (le_max_left _ _)) (sq_nonneg _)))
        · exact (hcd.continuous.integrable_of_hasCompactSupport hsupp).mul_const (‖u' x‖ ^ 2)
      refine hdom.mono' (hm_r.norm.pow 2) (Eventually.of_forall (fun y => ?_))
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity),
        mul_pow, Real.sq_sqrt (hnn y)]
      have htri : ‖u' (x - y) - u' x‖ ^ 2 ≤ 2 * (‖u' (x - y)‖ ^ 2 + ‖u' x‖ ^ 2) :=
        (by nlinarith [norm_sub_le (u' (x - y)) (u' x), norm_nonneg (u' (x - y) - u' x)] :
          ‖u' (x - y) - u' x‖ ^ 2 ≤ (‖u' (x - y)‖ + ‖u' x‖) ^ 2).trans (sq_add_le_two _ _)
      nlinarith [hnn y]
    have hint_y : Integrable (fun y => moll δ hδ_pos y * ‖u' (x - y) - u' x‖ ^ 2) volume := by
      convert hcs_r.norm.integrable_sq using 1
      ext y; rw [Real.norm_of_nonneg (by positivity), mul_pow, Real.sq_sqrt (hnn y)]
    have hconj : Real.HolderConjugate 2 2 := by constructor <;> norm_num
    have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have hsqrt_m' : MemLp (fun y : Fin N → E3 => Real.sqrt (moll δ hδ_pos y)) (ENNReal.ofReal 2) volume := by
      simpa [h2] using hsqrt_m
    have hcs_r' : MemLp (fun y : Fin N → E3 => Real.sqrt (moll δ hδ_pos y) * ‖u' (x - y) - u' x‖) (ENNReal.ofReal 2) volume := by
      simpa [h2] using hcs_r
    have hcs := integral_mul_norm_le_Lp_mul_Lq hconj hsqrt_m' hcs_r'
    have hsq_le : ‖∫ y, (moll δ hδ_pos y : ℂ) * (u' (x - y) - u' x)‖ ^ 2 ≤
        ∫ y, moll δ hδ_pos y * ‖u' (x - y) - u' x‖ ^ 2 := by
      have h1 : ‖∫ y, (moll δ hδ_pos y : ℂ) * (u' (x - y) - u' x)‖ ≤
          ∫ y, moll δ hδ_pos y * ‖u' (x - y) - u' x‖ := by
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        apply integral_congr_ae; exact Eventually.of_forall (fun y => by
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn y)])
      have h2' : ∫ y, moll δ hδ_pos y * ‖u' (x - y) - u' x‖ =
          ∫ y, ‖Real.sqrt (moll δ hδ_pos y)‖ * ‖Real.sqrt (moll δ hδ_pos y) * ‖u' (x - y) - u' x‖‖ := by
        apply integral_congr_ae; refine Eventually.of_forall (fun y => ?_)
        dsimp only
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity),
          ← mul_assoc, Real.mul_self_sqrt (hnn y)]
      have hl : (∫ y : Fin N → E3, ‖Real.sqrt (moll δ hδ_pos y)‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = 1 := by
        have heq : ∫ y : Fin N → E3, ‖Real.sqrt (moll δ hδ_pos y)‖ ^ (2 : ℝ) = ∫ y : Fin N → E3, moll δ hδ_pos y := by
          apply integral_congr_ae; refine Eventually.of_forall (fun y => ?_)
          dsimp only
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; norm_cast; exact Real.sq_sqrt (hnn y)
        rw [heq, hint1, Real.one_rpow]
      have hr' : (∫ y, ‖Real.sqrt (moll δ hδ_pos y) * ‖u' (x - y) - u' x‖‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) =
          Real.sqrt (∫ y, moll δ hδ_pos y * ‖u' (x - y) - u' x‖ ^ 2) := by
        rw [Real.sqrt_eq_rpow]; congr 1
        apply integral_congr_ae; refine Eventually.of_forall (fun y => ?_)
        dsimp only
        rw [Real.norm_of_nonneg (by positivity)]; norm_cast
        rw [mul_pow, Real.sq_sqrt (hnn y)]
      rw [h2'] at h1; rw [hl, one_mul, hr'] at hcs
      have hle := h1.trans hcs
      nlinarith [norm_nonneg (∫ y, (moll δ hδ_pos y : ℂ) * (u' (x - y) - u' x)),
        Real.sq_sqrt (integral_nonneg (μ := volume) (fun y : Fin N → E3 => mul_nonneg (hnn y) (sq_nonneg ‖u' (x - y) - u' x‖)))]
    calc ENNReal.ofReal (‖∫ y, (moll δ hδ_pos y : ℂ) * (u' (x - y) - u' x)‖ ^ 2)
        ≤ ENNReal.ofReal (∫ y, moll δ hδ_pos y * ‖u' (x - y) - u' x‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal hsq_le
      _ = ∫⁻ y, ENNReal.ofReal (moll δ hδ_pos y * ‖u' (x - y) - u' x‖ ^ 2) :=
          ofReal_integral_eq_lintegral_ofReal hint_y
            (Eventually.of_forall (fun y => mul_nonneg (hnn y) (sq_nonneg _)))
  have hmeas_xy : Measurable (fun p : (Fin N → E3) × (Fin N → E3) =>
      ENNReal.ofReal (moll δ hδ_pos p.2 * ‖u' (p.1 - p.2) - u' p.1‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((hcd.continuous.measurable.comp measurable_snd).mul
        (((hu'_sm.measurable.comp (measurable_fst.sub measurable_snd)).sub
          (hu'_sm.measurable.comp measurable_fst)).norm.pow_const 2))
  have hlin_le : ∫⁻ x, ENNReal.ofReal (‖conv δ hδ_pos u x - u x‖ ^ 2) ≤ ENNReal.ofReal (ε / 2) := by
    calc ∫⁻ x, ENNReal.ofReal (‖conv δ hδ_pos u x - u x‖ ^ 2)
        ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (moll δ hδ_pos y * ‖u' (x - y) - u' x‖ ^ 2) :=
          lintegral_mono_ae hpt
      _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (moll δ hδ_pos y * ‖u' (x - y) - u' x‖ ^ 2) :=
          lintegral_lintegral_swap hmeas_xy.aemeasurable
      _ = ∫⁻ y, ENNReal.ofReal (moll δ hδ_pos y) * ∫⁻ x, ENNReal.ofReal (‖u (x - y) - u x‖ ^ 2) := by
          apply lintegral_congr; intro y
          simp_rw [ENNReal.ofReal_mul (hnn y)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1; apply lintegral_congr_ae
          filter_upwards [(measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp hu'_ae,
            hu'_ae] with x hx1 hx2
          change ENNReal.ofReal (‖u' (x - y) - u' x‖ ^ 2) = ENNReal.ofReal (‖u (x - y) - u x‖ ^ 2)
          rw [show u (x - y) = u' (x - y) from hx1, hx2]
      _ ≤ ∫⁻ y, ENNReal.ofReal (moll δ hδ_pos y) * ENNReal.ofReal (ε / 2) := by
          apply lintegral_mono; intro y
          by_cases hy : δ ≤ ‖y‖
          · simp [hzero y hy]
          · apply mul_le_mul_of_nonneg_left _ bot_le
            have hmem_b : y ∈ Metric.ball (0 : Fin N → E3) r := by
              rw [Metric.mem_ball, dist_zero_right]; linarith
            have hd := hr hmem_b
            have hsh := hu.comp_measurePreserving (measurePreserving_sub_right volume y)
            change ∫⁻ x, ENNReal.ofReal (‖((u ∘ fun x => x - y) - u) x‖ ^ 2) ≤ _
            rw [lintegral_ofReal_sq_eq (hsh.sub hu)]
            apply ENNReal.ofReal_le_ofReal
            have : ∫ x, ‖u (x - y) - u x‖ ^ 2 < ε / 2 := by
              have hnn : 0 ≤ ∫ x, ‖u (x - y) - u x‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
              change dist (∫ x, ‖u (x - y) - u x‖ ^ 2) 0 < ε / 2 at hd
              rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
              exact hd
            exact this.le
      _ = (∫⁻ y, ENNReal.ofReal (moll δ hδ_pos y)) * ENNReal.ofReal (ε / 2) :=
          lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hcd.continuous.measurable)
      _ = ENNReal.ofReal (ε / 2) := by
          rw [← ofReal_integral_eq_lintegral_ofReal
            (hcd.continuous.integrable_of_hasCompactSupport hsupp) (Eventually.of_forall hnn),
            hint1, ENNReal.ofReal_one, one_mul]
  have hle : ∫ x, ‖conv δ hδ_pos u x - u x‖ ^ 2 ≤ ε / 2 := by
    change ∫⁻ x, ENNReal.ofReal (‖(conv δ hδ_pos u - u) x‖ ^ 2) ≤ _ at hlin_le
    rw [lintegral_ofReal_sq_eq ((conv_l2_bound δ hδ_pos hu).1.sub hu)] at hlin_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlin_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  linarith

private lemma conv_hasCompactSupport {N : ℕ} (δ : ℝ) (hδ : 0 < δ)
    {u : (Fin N → E3) → ℂ} {R : ℝ} (hzero : ∀ z, R ≤ ‖z‖ → u z = 0) :
    HasCompactSupport (conv δ hδ u) := by
  obtain ⟨_, _, _, _, hmzero⟩ := moll_props (N := N) δ hδ
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin N → E3) (max R 0 + δ))
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hxout
  have hgt : max R 0 + δ < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hxout
  apply hx
  unfold conv
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall (fun y => ?_)
  by_cases hy : δ ≤ ‖y‖
  · simp [hmzero y hy]
  · have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
      calc ‖x‖ = ‖(x - y) + y‖ := by congr 1; abel
        _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
    have hge : R ≤ ‖x - y‖ := by linarith [le_max_left R 0]
    simp [hzero (x - y) hge]

private lemma cc1_approx_h1 {N : ℕ} {u : (Fin N → E3) → ℂ}
    {h : Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hu : MemLp u 2) (hh : ∀ i a, MemLp (h i a) 2)
    (hwg : ∀ φ : (Fin N → E3) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ i a,
      ∫ x, u x * (fderiv ℝ φ x (dir i a) : ℂ) = -∫ x, h i a x * (φ x : ℂ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : (Fin N → E3) → ℂ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      (∫ x, ‖φ x - u x‖ ^ 2) < ε ∧
      (∀ i a, (∫ x, ‖fderiv ℝ φ x (dir i a) - h i a x‖ ^ 2) < ε) := by
  let b : ContDiffBump (0 : Fin N → E3) := ⟨1, 2, by norm_num, by norm_num⟩
  have hb_cd : ContDiff ℝ 1 (fun x : Fin N → E3 => b x) := b.contDiff (n := 1)
  have hb_supp : HasCompactSupport (fun x : Fin N → E3 => b x) := b.hasCompactSupport
  obtain ⟨Mfd, hMfd⟩ := (hb_supp.fderiv ℝ).exists_bound_of_continuous
    (hb_cd.fderiv_right (m := 0) (by norm_num)).continuous
  let χ : ℕ → (Fin N → E3) → ℝ := fun k x => b (((k : ℝ) + 1)⁻¹ • x)
  have hχ_cd : ∀ k, ContDiff ℝ 1 (χ k) := fun k =>
    hb_cd.comp (contDiff_id.const_smul ((k : ℝ) + 1)⁻¹)
  have hχ_supp : ∀ k, HasCompactSupport (χ k) := fun k => by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin N → E3) (2 * ((k : ℝ) + 1)))
    intro x hx; rw [Function.mem_support] at hx
    by_contra hout
    have hgt : 2 * ((k : ℝ) + 1) < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hout
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hdist : 2 ≤ dist (((k : ℝ) + 1)⁻¹ • x) 0 := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      have := (le_div_iff₀ hpos).mpr (by linarith : 2 * ((k : ℝ) + 1) ≤ ‖x‖)
      simpa [div_eq_inv_mul] using this
    exact hx (b.zero_of_le_dist hdist)
  have hχ_zero : ∀ (k : ℕ) (x : Fin N → E3), 2 * ((k : ℝ) + 1) ≤ ‖x‖ → χ k x = 0 := fun k x hx => by
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    apply b.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    have := (le_div_iff₀ hpos).mpr hx
    simpa [div_eq_inv_mul] using this
  have hχ_one : ∀ (k : ℕ) (x : Fin N → E3), ‖x‖ ≤ (k : ℝ) + 1 → χ k x = 1 := fun k x hx => by
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    apply b.one_of_mem_closedBall
    simp only [Metric.mem_closedBall, dist_zero_right, norm_smul]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    have := (div_le_one hpos).mpr hx
    simpa [div_eq_inv_mul] using this
  have hχ_fd_bd : ∀ k x i a,
      ‖fderiv ℝ (χ k) x (dir i a)‖ ≤ max Mfd 0 / ((k : ℝ) + 1) := by
    intro k x i a
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hfd : fderiv ℝ (χ k) x = ((k : ℝ) + 1)⁻¹ • fderiv ℝ (fun y => b y) (((k : ℝ) + 1)⁻¹ • x) :=
      fderiv_comp_smul (f := fun y => b y) ((k : ℝ) + 1)⁻¹
    rw [hfd]
    simp only [smul_apply, smul_eq_mul, norm_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    have hdn : ‖dir i a‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      by_cases hj : j = i
      · subst hj; simp [dir, Pi.single_eq_same]
      · simp [dir, Pi.single_eq_of_ne hj]
    calc ((k : ℝ) + 1)⁻¹ * ‖fderiv ℝ (fun y => b y) (((k : ℝ) + 1)⁻¹ • x) (dir i a)‖
        ≤ ((k : ℝ) + 1)⁻¹ * (‖fderiv ℝ (fun y => b y) (((k : ℝ) + 1)⁻¹ • x)‖ * ‖dir i a‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (inv_nonneg.mpr hpos.le)
      _ ≤ ((k : ℝ) + 1)⁻¹ * (max Mfd 0 * 1) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hpos.le)
          exact mul_le_mul ((hMfd _).trans (le_max_left _ _)) hdn (norm_nonneg _) (le_max_right _ _)
      _ = max Mfd 0 / ((k : ℝ) + 1) := by ring
  let uR : ℕ → (Fin N → E3) → ℂ := fun k x => (χ k x : ℂ) * u x
  let hR : ℕ → Fin N → Fin 3 → (Fin N → E3) → ℂ := fun k i a x =>
    (χ k x : ℂ) * h i a x + (fderiv ℝ (χ k) x (dir i a) : ℂ) * u x
  have hχ_mem_mul : ∀ (k : ℕ) {f : (Fin N → E3) → ℂ}, MemLp f 2 → MemLp (fun x => (χ k x : ℂ) * f x) 2 := by
    intro k f hf
    have hmf : AEStronglyMeasurable (fun x => (χ k x : ℂ) * f x) volume :=
      (Complex.continuous_ofReal.comp (hχ_cd k).continuous).aestronglyMeasurable.mul
        hf.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmf]
    exact hf.norm.integrable_sq.mono' (hmf.norm.pow 2)
      (Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real,
          Real.norm_of_nonneg b.nonneg, mul_pow]
        have hle1 : (b (((k : ℝ) + 1)⁻¹ • x)) ^ 2 ≤ 1 := by
          nlinarith [b.nonneg (x := ((k : ℝ) + 1)⁻¹ • x), b.le_one (x := ((k : ℝ) + 1)⁻¹ • x)]
        nlinarith [sq_nonneg ‖f x‖]))
  have huR_mem : ∀ k, MemLp (uR k) 2 := fun k => hχ_mem_mul k hu
  have hhR_mem : ∀ k i a, MemLp (hR k i a) 2 := fun k i a => by
    apply (hχ_mem_mul k (hh i a)).add
    have hmd : AEStronglyMeasurable (fun x => (fderiv ℝ (χ k) x (dir i a) : ℂ) * u x) volume :=
      (Complex.continuous_ofReal.comp (((hχ_cd k).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply
        continuous_const)).aestronglyMeasurable.mul hu.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmd]
    refine (hu.norm.integrable_sq.const_mul ((max Mfd 0 / ((k : ℝ) + 1)) ^ 2)).mono'
      (hmd.norm.pow 2)
      (Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, mul_pow]
        have h1 := hχ_fd_bd k x i a
        exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (fderiv ℝ (χ k) x (dir i a))]) (sq_nonneg _)))
  have huR_wg : ∀ k (φ : (Fin N → E3) → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ i a,
      ∫ x, uR k x * (fderiv ℝ φ x (dir i a) : ℂ) = -∫ x, hR k i a x * (φ x : ℂ) := by
    intro k φ hφ hφs i a
    have hprod_cd : ContDiff ℝ 1 (fun x => χ k x * φ x) := (hχ_cd k).mul hφ
    have hprod_s : HasCompactSupport (fun x => χ k x * φ x) := (hχ_supp k).mul_right
    have h_eq := hwg (fun x => χ k x * φ x) hprod_cd hprod_s i a
    have hpr : ∀ x, fderiv ℝ (fun y => χ k y * φ y) x (dir i a) =
        χ k x * fderiv ℝ φ x (dir i a) + fderiv ℝ (χ k) x (dir i a) * φ x := fun x => by
      have hd := ((hχ_cd k).differentiable (by norm_num) x).hasFDerivAt.mul
        (hφ.differentiable (by norm_num) x).hasFDerivAt
      change fderiv ℝ (χ k * φ) x (dir i a) = _
      rw [hd.fderiv]; simp [mul_comm]
    have hI1 : Integrable (fun x => uR k x * (fderiv ℝ φ x (dir i a) : ℂ)) volume := by
      have hfm : MemLp (fun x => (fderiv ℝ φ x (dir i a) : ℂ)) 2 volume := by
        have hmc : AEStronglyMeasurable (fun x => (fderiv ℝ φ x (dir i a) : ℂ)) volume :=
          (Complex.continuous_ofReal.comp ((hφ.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply
            continuous_const)).aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq_norm hmc]
        have hcont : Continuous (fun x : Fin N → E3 => ‖fderiv ℝ φ x (dir i a)‖ ^ 2) :=
          ((hφ.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2
        have hcs : HasCompactSupport (fun x : Fin N → E3 => ‖fderiv ℝ φ x (dir i a)‖ ^ 2) := by
          apply HasCompactSupport.of_support_subset_isCompact (hφs.fderiv_apply ℝ (dir i a)).isCompact
          intro x hx; rw [Function.mem_support] at hx
          exact subset_tsupport (fun z : Fin N → E3 => fderiv ℝ φ z (dir i a))
            (fun h0 => by dsimp only at h0; simp [h0] at hx)
        simpa [Complex.norm_real] using hcont.integrable_of_hasCompactSupport hcs
      exact (huR_mem k).integrable_mul hfm
    have hI2 : Integrable (fun x => (fderiv ℝ (χ k) x (dir i a) : ℂ) * u x * (φ x : ℂ)) volume := by
      have hfm : MemLp (fun x => (φ x : ℂ)) 2 volume := by
        have hmc : AEStronglyMeasurable (fun x => (φ x : ℂ)) volume :=
          (Complex.continuous_ofReal.comp hφ.continuous).aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq_norm hmc]
        exact ((Complex.continuous_ofReal.comp hφ.continuous).norm.pow 2).integrable_of_hasCompactSupport
          (μ := volume)
          (by
            apply HasCompactSupport.of_support_subset_isCompact hφs.isCompact
            intro x hx; rw [Function.mem_support] at hx
            exact subset_tsupport φ (fun h0 => by simp [h0] at hx))
      have hu2 : MemLp (fun x => (fderiv ℝ (χ k) x (dir i a) : ℂ) * u x) 2 volume := by
        have hmd : AEStronglyMeasurable (fun x => (fderiv ℝ (χ k) x (dir i a) : ℂ) * u x) volume :=
          (Complex.continuous_ofReal.comp (((hχ_cd k).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply
            continuous_const)).aestronglyMeasurable.mul hu.aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq_norm hmd]
        exact (hu.norm.integrable_sq.const_mul ((max Mfd 0 / ((k : ℝ) + 1)) ^ 2)).mono' (hmd.norm.pow 2)
          (Eventually.of_forall (fun x => by
            rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, mul_pow]
            have h1 := hχ_fd_bd k x i a
            exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (fderiv ℝ (χ k) x (dir i a))]) (sq_nonneg _)))
      exact hu2.integrable_mul hfm
    have hI3 : Integrable (fun x => (χ k x : ℂ) * h i a x * (φ x : ℂ)) volume := by
      have hfm : MemLp (fun x => (φ x : ℂ)) 2 volume := by
        have hmc : AEStronglyMeasurable (fun x => (φ x : ℂ)) volume :=
          (Complex.continuous_ofReal.comp hφ.continuous).aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq_norm hmc]
        exact ((Complex.continuous_ofReal.comp hφ.continuous).norm.pow 2).integrable_of_hasCompactSupport
          (μ := volume)
          (by
            apply HasCompactSupport.of_support_subset_isCompact hφs.isCompact
            intro x hx; rw [Function.mem_support] at hx
            exact subset_tsupport φ (fun h0 => by simp [h0] at hx))
      exact (hχ_mem_mul k (hh i a)).integrable_mul hfm
    have heq_l : ∫ x, u x * (fderiv ℝ (fun y => χ k y * φ y) x (dir i a) : ℂ) =
        (∫ x, uR k x * (fderiv ℝ φ x (dir i a) : ℂ)) +
        (∫ x, (fderiv ℝ (χ k) x (dir i a) : ℂ) * u x * (φ x : ℂ)) := by
      rw [← integral_add hI1 hI2]
      apply integral_congr_ae; refine Eventually.of_forall (fun x => ?_)
      dsimp only
      rw [hpr]; push_cast; dsimp [uR]; ring
    have heq_r : ∫ x, hR k i a x * (φ x : ℂ) =
        (∫ x, (χ k x : ℂ) * h i a x * (φ x : ℂ)) +
        (∫ x, (fderiv ℝ (χ k) x (dir i a) : ℂ) * u x * (φ x : ℂ)) := by
      rw [← integral_add hI3 hI2]
      apply integral_congr_ae; refine Eventually.of_forall (fun x => ?_)
      dsimp [hR]; ring
    rw [heq_l] at h_eq
    rw [heq_r]
    have h' : ∫ x, h i a x * ((χ k x * φ x : ℝ) : ℂ) =
        ∫ x, (χ k x : ℂ) * h i a x * (φ x : ℂ) := by
      apply integral_congr_ae; refine Eventually.of_forall (fun x => by push_cast; ring)
    rw [h'] at h_eq
    linear_combination h_eq
  have ht_χ : ∀ {f : (Fin N → E3) → ℂ}, MemLp f 2 →
      Tendsto (fun k : ℕ => ∫ x, ‖(χ k x : ℂ) * f x - f x‖ ^ 2) atTop (nhds 0) := by
    intro f hf
    have ht := tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ ^ 2)
      (fun k => ((hχ_mem_mul k hf).sub hf).norm.integrable_sq.aestronglyMeasurable)
      hf.norm.integrable_sq
      (fun k => Eventually.of_forall (fun x => by
        dsimp only [Pi.sub_apply]
        rw [Real.norm_of_nonneg (sq_nonneg _),
          show (χ k x : ℂ) * f x - f x = ((χ k x - 1 : ℝ) : ℂ) * f x by push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        have h1 : (χ k x - 1) ^ 2 ≤ 1 := by
          nlinarith [b.nonneg (x := ((k : ℝ) + 1)⁻¹ • x), b.le_one (x := ((k : ℝ) + 1)⁻¹ • x)]
        nlinarith [sq_nonneg ‖f x‖]))
      (Eventually.of_forall (fun x => by
        obtain ⟨K, hK⟩ := exists_nat_gt ‖x‖
        refine tendsto_atTop_of_eventually_const (i₀ := K) (fun k hk => ?_)
        have hle : ‖x‖ ≤ (k : ℝ) + 1 := by
          have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        change ‖(χ k x : ℂ) * f x - f x‖ ^ 2 = 0
        rw [hχ_one k x hle]; simp))
    simpa using ht
  have ht_uR : Tendsto (fun k => ∫ x, ‖uR k x - u x‖ ^ 2) atTop (nhds 0) := ht_χ hu
  have ht_hR : ∀ i a, Tendsto (fun k => ∫ x, ‖hR k i a x - h i a x‖ ^ 2) atTop (nhds 0) := by
    intro i a
    have hbd_t : Tendsto (fun k : ℕ =>
        2 * ((∫ x, ‖(χ k x : ℂ) * h i a x - h i a x‖ ^ 2) +
          (max Mfd 0 / ((k : ℝ) + 1)) ^ 2 * ∫ x, ‖u x‖ ^ 2)) atTop (nhds 0) := by
      have h1 := ht_χ (hh i a)
      have h2 : Tendsto (fun k : ℕ => (max Mfd 0 / ((k : ℝ) + 1)) ^ 2) atTop (nhds 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (max Mfd 0)
        simpa [div_eq_mul_inv] using this.pow 2
      simpa using (h1.add (h2.mul_const (∫ x, ‖u x‖ ^ 2))).const_mul 2
    refine squeeze_zero (fun k => integral_nonneg (fun _ => sq_nonneg _)) (fun k => ?_) hbd_t
    have hI1 : Integrable (fun x => ‖(χ k x : ℂ) * h i a x - h i a x‖ ^ 2) volume :=
      ((hχ_mem_mul k (hh i a)).sub (hh i a)).norm.integrable_sq
    have hI2 : Integrable (fun x => (max Mfd 0 / ((k : ℝ) + 1)) ^ 2 * ‖u x‖ ^ 2) volume :=
      hu.norm.integrable_sq.const_mul ((max Mfd 0 / ((k : ℝ) + 1)) ^ 2)
    have hsum_eq : 2 * ((∫ x, ‖(χ k x : ℂ) * h i a x - h i a x‖ ^ 2) +
          (max Mfd 0 / ((k : ℝ) + 1)) ^ 2 * ∫ x, ‖u x‖ ^ 2) =
        ∫ x, 2 * (‖(χ k x : ℂ) * h i a x - h i a x‖ ^ 2 +
          (max Mfd 0 / ((k : ℝ) + 1)) ^ 2 * ‖u x‖ ^ 2) := by
      have hadd := (integral_add hI1 hI2).symm
      rw [← integral_const_mul ((max Mfd 0 / ((k : ℝ) + 1)) ^ 2), hadd, ← integral_const_mul 2]
    rw [hsum_eq]
    apply integral_mono ((hhR_mem k i a).sub (hh i a)).norm.integrable_sq
      ((hI1.add hI2).const_mul 2)
    intro x
    dsimp only [Pi.add_apply, Pi.sub_apply]
    have htri : ‖hR k i a x - h i a x‖ ≤
        ‖(χ k x : ℂ) * h i a x - h i a x‖ + ‖(fderiv ℝ (χ k) x (dir i a) : ℂ) * u x‖ := by
      calc ‖hR k i a x - h i a x‖
          = ‖((χ k x : ℂ) * h i a x - h i a x) + (fderiv ℝ (χ k) x (dir i a) : ℂ) * u x‖ := by
            congr 1; dsimp [hR]; ring
        _ ≤ _ := norm_add_le _ _
    have hsq : ‖hR k i a x - h i a x‖ ^ 2 ≤
        2 * (‖(χ k x : ℂ) * h i a x - h i a x‖ ^ 2 +
          ‖(fderiv ℝ (χ k) x (dir i a) : ℂ) * u x‖ ^ 2) :=
      (by nlinarith [norm_nonneg (hR k i a x - h i a x)] : ‖hR k i a x - h i a x‖ ^ 2 ≤ _).trans
        (sq_add_le_two _ _)
    have hfd_sq : ‖(fderiv ℝ (χ k) x (dir i a) : ℂ) * u x‖ ^ 2 ≤
        (max Mfd 0 / ((k : ℝ) + 1)) ^ 2 * ‖u x‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, mul_pow]
      have h1 := hχ_fd_bd k x i a
      exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (fderiv ℝ (χ k) x (dir i a))]) (sq_nonneg _)
    linarith
  have hev_u : ∀ᶠ k in atTop, ∫ x, ‖uR k x - u x‖ ^ 2 < ε / 4 :=
    (Metric.tendsto_atTop.mp ht_uR (ε / 4) (by linarith)) |> fun ⟨K, hK⟩ =>
      Filter.eventually_atTop.mpr ⟨K, fun k hk => by
        have hd := hK k hk
        have hnn : 0 ≤ ∫ x, ‖uR k x - u x‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd; exact hd⟩
  have hev_h : ∀ᶠ k in atTop, ∀ i a, ∫ x, ‖hR k i a x - h i a x‖ ^ 2 < ε / 4 := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro a
    exact (Metric.tendsto_atTop.mp (ht_hR i a) (ε / 4) (by linarith)) |> fun ⟨K, hK⟩ =>
      Filter.eventually_atTop.mpr ⟨K, fun k hk => by
        have hd := hK k hk
        have hnn : 0 ≤ ∫ x, ‖hR k i a x - h i a x‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd; exact hd⟩
  obtain ⟨K, hKu, hKh⟩ := (hev_u.and hev_h).exists
  have hm_u : ∀ᶠ m : ℕ in atTop,
      ∫ x, ‖conv (1 / ((m : ℝ) + 1)) (by positivity) (uR K) x - uR K x‖ ^ 2 < ε / 4 :=
    (Metric.tendsto_atTop.mp (tendsto_conv_l2 (huR_mem K)) (ε / 4) (by linarith)) |> fun ⟨M, hM⟩ =>
      Filter.eventually_atTop.mpr ⟨M, fun m hm => by
        have hd := hM m hm
        have hnn : 0 ≤ ∫ x, ‖conv (1 / ((m : ℝ) + 1)) (by positivity) (uR K) x - uR K x‖ ^ 2 :=
          integral_nonneg (fun _ => sq_nonneg _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd; exact hd⟩
  have hm_h : ∀ᶠ m : ℕ in atTop, ∀ i a,
      ∫ x, ‖conv (1 / ((m : ℝ) + 1)) (by positivity) (hR K i a) x - hR K i a x‖ ^ 2 < ε / 4 := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro a
    exact (Metric.tendsto_atTop.mp (tendsto_conv_l2 (hhR_mem K i a)) (ε / 4) (by linarith)) |> fun ⟨M, hM⟩ =>
      Filter.eventually_atTop.mpr ⟨M, fun m hm => by
        have hd := hM m hm
        have hnn : 0 ≤ ∫ x, ‖conv (1 / ((m : ℝ) + 1)) (by positivity) (hR K i a) x - hR K i a x‖ ^ 2 :=
          integral_nonneg (fun _ => sq_nonneg _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd; exact hd⟩
  obtain ⟨M, hMu, hMh⟩ := (hm_u.and hm_h).exists
  let δ : ℝ := 1 / ((M : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  let φ : (Fin N → E3) → ℂ := conv δ hδ (uR K)
  refine ⟨φ, (conv_contDiff_and_fderiv δ hδ (huR_mem K)).1,
    conv_hasCompactSupport δ hδ (R := 2 * ((K : ℝ) + 1)) (fun z hz => by simp [uR, hχ_zero K z hz]), ?_, ?_⟩
  · have htri := integral_norm_sq_sub_le (conv_l2_bound δ hδ (huR_mem K)).1 (huR_mem K) hu
    linarith
  · intro i a
    have hfdeq : ∀ x, fderiv ℝ φ x (dir i a) = conv δ hδ (hR K i a) x :=
      fun x => conv_fderiv_eq_conv_weakGrad δ hδ (huR_mem K) (huR_wg K) x i a
    simp_rw [hfdeq]
    have htri := integral_norm_sq_sub_le (conv_l2_bound δ hδ (hhR_mem K i a)).1 (hhR_mem K i a) (hh i a)
    linarith [hKh i a, hMh i a]

/-! ### Section 3: Hardy for H^1, V * psi in L2, and extension of eigenfunction equation -/

private lemma hardy_slice_h1 {N : ℕ} {u : (Fin N → E3) → ℂ}
    {h : Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hu : MemLp u 2) (hh : ∀ i a, MemLp (h i a) 2)
    (hwg : ∀ φ : (Fin N → E3) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ i a,
      ∫ x, u x * (fderiv ℝ φ x (dir i a) : ℂ) = -∫ x, h i a x * (φ x : ℂ))
    (i : Fin N) (c : (Fin N → E3) → E3) (hc_eq : ∀ x, c x = 0 ∨ ∃ j, j ≠ i ∧ c x = x j)
    (hc_sub : ∃ c' : ({k : Fin N // k ≠ i} → E3) → E3, Measurable c' ∧ ∀ x, c x = c' (fun k => x k.val)) :
    ∫⁻ x : Fin N → E3, ENNReal.ofReal (‖u x‖ ^ 2 / ‖x i - c x‖ ^ 2) ≤
      ENNReal.ofReal (4 * ∑ a : Fin 3, ∫ x : Fin N → E3, ‖h i a x‖ ^ 2) := by
  obtain ⟨c', hc'_meas, hc'_eq⟩ := hc_sub
  have hex : ∀ k : ℕ, ∃ φ : (Fin N → E3) → ℂ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      (∫ x, ‖φ x - u x‖ ^ 2) < 1 / ((k : ℝ) + 1) ∧
      (∀ i' a, (∫ x, ‖fderiv ℝ φ x (dir i' a) - h i' a x‖ ^ 2) < 1 / ((k : ℝ) + 1)) :=
    fun k => cc1_approx_h1 hu hh hwg (by positivity)
  choose φ hφcd hφsupp hφu hφh using hex
  have hφ_mem : ∀ k, MemLp (φ k) 2 := fun k =>
    (memLp_two_iff_integrable_sq_norm (hφcd k).continuous.aestronglyMeasurable).mpr
      ((hφcd k).continuous.norm.pow 2 |>.integrable_of_hasCompactSupport
        (by
          apply HasCompactSupport.of_support_subset_isCompact (hφsupp k).isCompact
          intro x hx; rw [Function.mem_support] at hx
          exact subset_tsupport (φ k) (by intro h0; simp [h0] at hx)))
  have hφd_mem : ∀ k a, MemLp (fun x => fderiv ℝ (φ k) x (dir i a)) 2 := fun k a =>
    (memLp_two_iff_integrable_sq_norm
      (((hφcd k).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).aestronglyMeasurable).mpr
      ((((hφcd k).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2
        |>.integrable_of_hasCompactSupport
        (by
          apply HasCompactSupport.of_support_subset_isCompact ((hφsupp k).fderiv_apply ℝ (dir i a)).isCompact
          intro x hx; rw [Function.mem_support] at hx
          exact subset_tsupport (fun x => fderiv ℝ (φ k) x (dir i a)) (by intro h0; simp [h0] at hx)))
  have ht_eLp : Tendsto (fun k => eLpNorm (φ k - u) 2 volume) atTop (nhds 0) := by
    have ht0 : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ ((2 : ℝ)⁻¹)) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (nhds 0) := by
        simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] using
        (ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹)).continuousAt.tendsto.comp h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0
      (fun _ => bot_le) (fun k => ?_)
    have heq := eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ENNReal) ≠ 0)
      (by norm_num : (2 : ENNReal) ≠ ⊤) (f := φ k - u) (μ := volume)
    rw [ENNReal.toReal_ofNat] at heq
    rw [heq, ← one_div]
    apply ENNReal.rpow_le_rpow _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hlhs : ∫⁻ x, ‖(φ k - u) x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖φ k x - u x‖ ^ 2) := by
      change ∫⁻ x, ‖(φ k - u) x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖(φ k - u) x‖ ^ 2)
      rw [← lintegral_ofReal_sq_eq ((hφ_mem k).sub hu)]
      apply lintegral_congr; intro x
      simp only [Pi.sub_apply]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    change ∫⁻ x, ‖(φ k - u) x‖ₑ ^ (2 : ℝ) ≤ _
    rw [hlhs]
    exact ENNReal.ofReal_le_ofReal (hφu k).le
  have htm : TendstoInMeasure volume φ atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0)
      (fun k => (hφ_mem k).aestronglyMeasurable) hu.aestronglyMeasurable ht_eLp
  obtain ⟨ns, hns, hns_ae⟩ := htm.exists_seq_tendsto_ae
  let F : ℕ → (Fin N → E3) → ENNReal := fun k x =>
    ENNReal.ofReal (‖φ (ns k) x‖ ^ 2 / ‖x i - c' (fun l => x l.val)‖ ^ 2)
  have hF_meas : ∀ k, Measurable (F k) := fun k => by
    apply ENNReal.measurable_ofReal.comp
    exact ((hφcd (ns k)).continuous.norm.pow 2).measurable.div
      (((continuous_apply i).measurable.sub
        (hc'_meas.comp (measurable_pi_lambda _ (fun l => measurable_pi_apply l.val)))).norm.pow_const 2)
  have hae_lim : (fun x : Fin N → E3 => ENNReal.ofReal (‖u x‖ ^ 2 / ‖x i - c x‖ ^ 2)) =ᵐ[volume]
      (fun x => liminf (fun k => F k x) atTop) := by
    filter_upwards [hns_ae] with x hx
    have hft : Tendsto (fun k => F k x) atTop
        (nhds (ENNReal.ofReal (‖u x‖ ^ 2 / ‖x i - c x‖ ^ 2))) := by
      rw [hc'_eq x]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (((hx.norm.pow 2).div_const _))
    exact hft.liminf_eq.symm
  have ht_grad : ∀ a : Fin 3,
      Tendsto (fun k => ∫ x : Fin N → E3, ‖fderiv ℝ (φ (ns k)) x (dir i a)‖ ^ 2) atTop
        (nhds (∫ x : Fin N → E3, ‖h i a x‖ ^ 2)) := by
    intro a
    refine tendsto_integral_norm_sq_of_l2 (fun k => hφd_mem (ns k) a) (hh i a) ?_
    refine squeeze_zero (fun k => integral_nonneg (fun _ => sq_nonneg _))
      (fun k => (hφh (ns k) i a).le) ?_
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hns.tendsto_atTop
  have ht_rhs : Tendsto (fun k => ENNReal.ofReal (4 * ∑ a : Fin 3,
      ∫ x : Fin N → E3, ‖fderiv ℝ (φ (ns k)) x (dir i a)‖ ^ 2)) atTop
      (nhds (ENNReal.ofReal (4 * ∑ a : Fin 3, ∫ x : Fin N → E3, ‖h i a x‖ ^ 2))) := by
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    apply Tendsto.const_mul
    exact tendsto_finsetSum _ (fun a _ => ht_grad a)
  calc ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2 / ‖x i - c x‖ ^ 2)
      = ∫⁻ x, liminf (fun k => F k x) atTop := lintegral_congr_ae hae_lim
    _ ≤ liminf (fun k => ∫⁻ x, F k x) atTop := lintegral_liminf_le hF_meas
    _ ≤ liminf (fun k => ENNReal.ofReal (4 * ∑ a : Fin 3,
          ∫ x, ‖fderiv ℝ (φ (ns k)) x (dir i a)‖ ^ 2)) atTop := by
        apply liminf_le_liminf
        · exact Eventually.of_forall (fun k => hardy_slice_cc1 (hφcd (ns k)) (hφsupp (ns k)) i c' hc'_meas)
        · exact isBoundedUnder_of ⟨0, fun _ => bot_le⟩
        · exact ht_rhs.isCoboundedUnder_ge
    _ = ENNReal.ofReal (4 * ∑ a : Fin 3, ∫ x, ‖h i a x‖ ^ 2) := ht_rhs.liminf_eq

private lemma memLp_potential_mul {N : ℕ} (Z : ℝ) {u : (Fin N → E3) → ℂ}
    {h : Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hu : MemLp u 2) (hh : ∀ i a, MemLp (h i a) 2)
    (hwg : ∀ φ : (Fin N → E3) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ i a,
      ∫ x, u x * (fderiv ℝ φ x (dir i a) : ℂ) = -∫ x, h i a x * (φ x : ℂ)) :
    MemLp (fun x : Fin N → E3 => (potential Z x : ℂ) * u x) 2 := by
  have h1 : ∀ i : Fin N, MemLp (fun x : Fin N → E3 => (-(Z / ‖x i‖) : ℂ) * u x) 2 := by
    intro i
    have hbd := hardy_slice_h1 hu hh hwg i (fun _ => 0)
      (fun _ => Or.inl rfl) ⟨fun _ => 0, measurable_const, fun _ => rfl⟩
    have hm : AEStronglyMeasurable (fun x : Fin N → E3 => (-(Z / ‖x i‖) : ℂ) * u x) volume := by
      have hm1 : Measurable (fun x : Fin N → E3 => ((-(Z / ‖x i‖) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          ((measurable_const.div (continuous_apply i : Continuous (fun x : Fin N → E3 => x i)).norm.measurable).neg)
      convert hm1.aestronglyMeasurable.mul hu.aestronglyMeasurable using 1
      ext x; push_cast; rfl
    apply memLp_two_of_lintegral_sq_lt_top hm
    have hrew : (fun x : Fin N → E3 => ENNReal.ofReal (‖(-(Z / ‖x i‖) : ℂ) * u x‖ ^ 2)) =
        (fun x => ENNReal.ofReal (Z ^ 2) * ENNReal.ofReal (‖u x‖ ^ 2 / ‖x i - 0‖ ^ 2)) := by
      ext x
      rw [← ENNReal.ofReal_mul (sq_nonneg Z)]
      congr 1
      rw [norm_mul, norm_neg, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _), mul_pow, div_pow, sq_abs, sub_zero]
      ring
    rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt hbd ENNReal.ofReal_lt_top)
  have h2 : ∀ i j : Fin N, i < j →
      MemLp (fun x : Fin N → E3 => ((1 / dist (x i) (x j) : ℝ) : ℂ) * u x) 2 := by
    intro i j hij
    have hbd := hardy_slice_h1 hu hh hwg i (fun x => x j)
      (fun x => Or.inr ⟨j, hij.ne', rfl⟩)
      ⟨fun y : {k : Fin N // k ≠ i} → E3 => y ⟨j, hij.ne'⟩,
        measurable_pi_apply (⟨j, hij.ne'⟩ : {k : Fin N // k ≠ i}), fun _ => rfl⟩
    have hm : AEStronglyMeasurable (fun x : Fin N → E3 => ((1 / dist (x i) (x j) : ℝ) : ℂ) * u x) volume :=
      (Complex.continuous_ofReal.measurable.comp
        (measurable_const.div ((continuous_apply i).dist (continuous_apply j)).measurable)).aestronglyMeasurable.mul
        hu.aestronglyMeasurable
    apply memLp_two_of_lintegral_sq_lt_top hm
    have hrew : (fun x : Fin N → E3 => ENNReal.ofReal (‖((1 / dist (x i) (x j) : ℝ) : ℂ) * u x‖ ^ 2)) =
        (fun x => ENNReal.ofReal (‖u x‖ ^ 2 / ‖x i - x j‖ ^ 2)) := by
      ext x; congr 1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_one,
        abs_of_nonneg dist_nonneg, dist_eq_norm, mul_pow, div_pow, one_pow]
      ring
    rw [hrew]
    exact lt_of_le_of_lt hbd ENNReal.ofReal_lt_top
  have hrew : (fun x : Fin N → E3 => (potential Z x : ℂ) * u x) =
      (fun x => (∑ i : Fin N, (-(Z / ‖x i‖) : ℂ) * u x) +
        ∑ i : Fin N, ∑ j : Fin N,
          if i < j then ((1 / dist (x i) (x j) : ℝ) : ℂ) * u x else 0) := by
    ext x
    unfold potential
    push_cast
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> simp
  rw [hrew]
  refine (memLp_finsetSum Finset.univ (fun i _ => h1 i)).add ?_
  refine memLp_finsetSum Finset.univ (fun i _ => memLp_finsetSum Finset.univ (fun j _ => ?_))
  split_ifs with hij
  · exact h2 i j hij
  · exact MemLp.zero

private lemma eigen_ext_h1 {N : ℕ} {Z E : ℝ}
    {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ}
    {g : (Fin N → Fin 2) → Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hψ_mem : ∀ s, MemLp (ψ s) 2) (hg_mem : ∀ s i a, MemLp (g s i a) 2)
    (hψ_wg : IsWeakGrad ψ g)
    (heq : ∀ φ : (Fin N → Fin 2) → (Fin N → E3) → ℂ,
      (∀ s, ContDiff ℝ 1 (φ s) ∧ HasCompactSupport (φ s)) →
        (1 / 2 : ℂ) * (∑ s, ∑ i, ∑ a, ∫ x, star (fderiv ℝ (φ s) x (dir i a)) * g s i a x) +
          (∑ s, ∫ x, (potential Z x : ℂ) * star (φ s x) * ψ s x) =
        (E : ℂ) * ∑ s, ∫ x, star (φ s x) * ψ s x)
    {φ : (Fin N → Fin 2) → (Fin N → E3) → ℂ}
    {h : (Fin N → Fin 2) → Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hφ_mem : ∀ s, MemLp (φ s) 2) (hh_mem : ∀ s i a, MemLp (h s i a) 2)
    (hφ_wg : IsWeakGrad φ h) :
    (1 / 2 : ℂ) * (∑ s, ∑ i, ∑ a, ∫ x, star (h s i a x) * g s i a x) +
        (∑ s, ∫ x, (potential Z x : ℂ) * star (φ s x) * ψ s x) =
      (E : ℂ) * ∑ s, ∫ x, star (φ s x) * ψ s x := by
  have hV_mem : ∀ s, MemLp (fun x => (potential Z x : ℂ) * ψ s x) 2 := fun s =>
    memLp_potential_mul Z (hψ_mem s) (hg_mem s)
      (fun η hη hηs i a => hψ_wg η hη hηs s i a)
  have hex : ∀ (k : ℕ) (s : Fin N → Fin 2), ∃ η : (Fin N → E3) → ℂ,
      ContDiff ℝ 1 η ∧ HasCompactSupport η ∧
      (∫ x, ‖η x - φ s x‖ ^ 2) < 1 / ((k : ℝ) + 1) ∧
      (∀ i a, (∫ x, ‖fderiv ℝ η x (dir i a) - h s i a x‖ ^ 2) < 1 / ((k : ℝ) + 1)) :=
    fun k s => cc1_approx_h1 (hφ_mem s) (hh_mem s)
      (fun η hη hηs i a => hφ_wg η hη hηs s i a) (by positivity)
  choose φk hcd hsupp hφk_err hh_err using hex
  have hφk_mem : ∀ k s, MemLp (φk k s) 2 := fun k s =>
    (memLp_two_iff_integrable_sq_norm (hcd k s).continuous.aestronglyMeasurable).mpr
      (((hcd k s).continuous.norm.pow 2).integrable_of_hasCompactSupport
        (by
          apply HasCompactSupport.of_support_subset_isCompact (hsupp k s).isCompact
          intro x hx; rw [Function.mem_support] at hx
          exact subset_tsupport (φk k s) (by intro h0; simp [h0] at hx)))
  have hd_mem : ∀ k s i a, MemLp (fun x => fderiv ℝ (φk k s) x (dir i a)) 2 := fun k s i a =>
    (memLp_two_iff_integrable_sq_norm
      (((hcd k s).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).aestronglyMeasurable).mpr
      ((((hcd k s).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2
        |>.integrable_of_hasCompactSupport
        (by
          apply HasCompactSupport.of_support_subset_isCompact ((hsupp k s).fderiv_apply ℝ (dir i a)).isCompact
          intro x hx; rw [Function.mem_support] at hx
          exact subset_tsupport (fun x => fderiv ℝ (φk k s) x (dir i a)) (by intro h0; simp [h0] at hx)))
  have ht_φ : ∀ s, Tendsto (fun k => ∫ x, ‖φk k s x - φ s x‖ ^ 2) atTop (nhds 0) := fun s =>
    squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => (hφk_err k s).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht_h : ∀ s i a,
      Tendsto (fun k => ∫ x, ‖fderiv ℝ (φk k s) x (dir i a) - h s i a x‖ ^ 2) atTop (nhds 0) :=
    fun s i a =>
      squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => (hh_err k s i a).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht_lhs : Tendsto (fun k =>
      (1 / 2 : ℂ) * (∑ s, ∑ i, ∑ a, ∫ x, star (fderiv ℝ (φk k s) x (dir i a)) * g s i a x) +
        (∑ s, ∫ x, (potential Z x : ℂ) * star (φk k s x) * ψ s x)) atTop
      (nhds ((1 / 2 : ℂ) * (∑ s, ∑ i, ∑ a, ∫ x, star (h s i a x) * g s i a x) +
        (∑ s, ∫ x, (potential Z x : ℂ) * star (φ s x) * ψ s x))) := by
    apply Tendsto.add
    · apply Tendsto.const_mul
      refine tendsto_finsetSum _ (fun s _ => tendsto_finsetSum _ (fun i _ =>
        tendsto_finsetSum _ (fun a _ => ?_)))
      exact tendsto_integral_star_mul_left (fun k => hd_mem k s i a) (hh_mem s i a)
        (hg_mem s i a) (ht_h s i a)
    · refine tendsto_finsetSum _ (fun s _ => ?_)
      have hrew : ∀ (u : (Fin N → E3) → ℂ) x,
          (potential Z x : ℂ) * star (u x) * ψ s x = star (u x) * ((potential Z x : ℂ) * ψ s x) :=
        fun u x => by ring
      simp_rw [hrew]
      exact tendsto_integral_star_mul_left (fun k => hφk_mem k s) (hφ_mem s) (hV_mem s) (ht_φ s)
  have ht_rhs : Tendsto (fun k => (E : ℂ) * ∑ s, ∫ x, star (φk k s x) * ψ s x) atTop
      (nhds ((E : ℂ) * ∑ s, ∫ x, star (φ s x) * ψ s x)) := by
    apply Tendsto.const_mul
    exact tendsto_finsetSum _ (fun s _ =>
      tendsto_integral_star_mul_left (fun k => hφk_mem k s) (hφ_mem s) (hψ_mem s) (ht_φ s))
  have hconst : ∀ k,
      (1 / 2 : ℂ) * (∑ s, ∑ i, ∑ a, ∫ x, star (fderiv ℝ (φk k s) x (dir i a)) * g s i a x) +
        (∑ s, ∫ x, (potential Z x : ℂ) * star (φk k s x) * ψ s x) =
      (E : ℂ) * ∑ s, ∫ x, star (φk k s x) * ψ s x :=
    fun k => heq (φk k) (fun s => ⟨hcd k s, hsupp k s⟩)
  exact tendsto_nhds_unique ht_lhs (ht_rhs.congr (fun k => (hconst k).symm))

/-! ### Section 4: Unitary dilation, Weidmann potential cancellation, and limit -/

private noncomputable def dil {N : ℕ} (c : ℝ) (f : (Fin N → E3) → ℂ) (x : Fin N → E3) : ℂ :=
  ((c ^ ((3 * N : ℝ) / 2) : ℝ) : ℂ) * f (c • x)

private lemma dil_norm_sq_eq {N : ℕ} {c : ℝ} (hc : 0 < c) (f : (Fin N → E3) → ℂ) (x : Fin N → E3) :
    ‖dil c f x‖ ^ 2 = c ^ (3 * N) * ‖f (c • x)‖ ^ 2 := by
  unfold dil
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hc.le _), mul_pow]
  congr 1
  rw [← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc.le]
  have hexp : (3 * (N : ℝ)) / 2 * ((2 : ℕ) : ℝ) = ((3 * N : ℕ) : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast]

private lemma dil_memLp {N : ℕ} {c : ℝ} (hc : 0 < c) {f : (Fin N → E3) → ℂ} (hf : MemLp f 2) :
    MemLp (dil c f) 2 := by
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (Fin N → E3)) hc.ne'
  have hmeas : AEStronglyMeasurable (dil c f) volume :=
    aestronglyMeasurable_const.mul (hf.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)
  apply memLp_two_of_lintegral_sq_lt_top hmeas
  have hrew : (fun x : Fin N → E3 => ENNReal.ofReal (‖dil c f x‖ ^ 2)) =
      (fun x => ENNReal.ofReal (c ^ (3 * N)) * ENNReal.ofReal (‖f (c • x)‖ ^ 2)) := by
    ext x
    rw [dil_norm_sq_eq hc, ENNReal.ofReal_mul (pow_nonneg hc.le _)]
  rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_comp_smul_config hc (fun x => ENNReal.ofReal (‖f x‖ ^ 2))
      (ENNReal.measurable_ofReal.comp_aemeasurable (hf.aestronglyMeasurable.norm.pow 2).aemeasurable),
    ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hc.le _),
    mul_inv_cancel₀ (pow_pos hc _).ne', ENNReal.ofReal_one, one_mul, lintegral_ofReal_sq_eq hf]
  exact ENNReal.ofReal_lt_top

private lemma dil_integral_norm_sq {N : ℕ} {c : ℝ} (hc : 0 < c) {f : (Fin N → E3) → ℂ} :
    ∫ x : Fin N → E3, ‖dil c f x‖ ^ 2 = ∫ x : Fin N → E3, ‖f x‖ ^ 2 := by
  simp_rw [dil_norm_sq_eq hc]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun x : Fin N → E3 => ‖f x‖ ^ 2) c (hR := hc.le),
    finrank_config, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_pos hc _).ne', one_mul]

private lemma dil_isWeakGrad {N : ℕ} {c : ℝ} (hc : 0 < c)
    {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ}
    {g : (Fin N → Fin 2) → Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hwg : IsWeakGrad ψ g) :
    IsWeakGrad (fun s => dil c (ψ s)) (fun s i a x => (c : ℂ) * dil c (g s i a) x) := by
  intro φ hφ hφs s i a
  let φc : (Fin N → E3) → ℝ := fun y => φ (c⁻¹ • y)
  have hφc_cd : ContDiff ℝ 1 φc :=
    hφ.comp (contDiff_id.const_smul c⁻¹)
  have hφc_supp : HasCompactSupport φc := by
    obtain ⟨R, hR⟩ := hφs.isCompact.isBounded.subset_ball (0 : Fin N → E3)
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (max R 0 * c))
    intro y hy; rw [Function.mem_support] at hy
    have hmem : c⁻¹ • y ∈ tsupport φ := subset_tsupport _ hy
    have hd : ‖c⁻¹ • y‖ < R := by simpa [dist_zero_right] using Metric.mem_ball.mp (hR hmem)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)] at hd
    simp only [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖y‖ < R * c := by
      have := (mul_lt_mul_iff_left₀ hc).mpr hd
      simpa [← mul_assoc, hc.ne', mul_comm] using this
    nlinarith [le_max_left R 0]
  have hφc_fd : ∀ x : Fin N → E3,
      fderiv ℝ φ x (dir i a) = c * fderiv ℝ φc (c • x) (dir i a) := by
    intro x
    have h1 : fderiv ℝ φc (c • x) = c⁻¹ • fderiv ℝ φ (c⁻¹ • (c • x)) :=
      fderiv_comp_smul (f := φ) c⁻¹
    rw [h1]
    simp [smul_smul, hc.ne', ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hL : ∫ x, dil c (ψ s) x * (fderiv ℝ φ x (dir i a) : ℂ) =
      ((c ^ ((3 * N : ℝ) / 2) * c * (c ^ (3 * N))⁻¹ : ℝ) : ℂ) *
        ∫ y, ψ s y * (fderiv ℝ φc y (dir i a) : ℂ) := by
    have hrew : (fun x => dil c (ψ s) x * (fderiv ℝ φ x (dir i a) : ℂ)) =
        (fun x => ((c ^ ((3 * N : ℝ) / 2) * c : ℝ) : ℂ) *
          (ψ s (c • x) * (fderiv ℝ φc (c • x) (dir i a) : ℂ))) := by
      ext x; unfold dil; rw [hφc_fd]; push_cast; ring
    rw [hrew, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg volume
        (fun y => ψ s y * (fderiv ℝ φc y (dir i a) : ℂ)) c (hR := hc.le),
      finrank_config, Complex.real_smul, ← mul_assoc]
    push_cast; ring
  have hR : -∫ x, (c : ℂ) * dil c (g s i a) x * (φ x : ℂ) =
      -((c ^ ((3 * N : ℝ) / 2) * c * (c ^ (3 * N))⁻¹ : ℝ) : ℂ) *
        ∫ y, g s i a y * (φc y : ℂ) := by
    have hrew : (fun x => (c : ℂ) * dil c (g s i a) x * (φ x : ℂ)) =
        (fun x => ((c ^ ((3 * N : ℝ) / 2) * c : ℝ) : ℂ) *
          (g s i a (c • x) * (φc (c • x) : ℂ))) := by
      ext x; unfold dil; simp only [φc, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]; push_cast; ring
    rw [hrew, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg volume
        (fun y => g s i a y * (φc y : ℂ)) c (hR := hc.le),
      finrank_config, Complex.real_smul, ← mul_assoc]
    push_cast; ring
  rw [hL, hwg φc hφc_cd hφc_supp s i a, hR]
  ring

private lemma potential_smul' {N : ℕ} (Z c : ℝ) (hc : 0 < c) (x : Fin N → E3) :
    potential Z (c • x) = c⁻¹ * potential Z x := by
  unfold potential
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    change -(Z / ‖c • x i‖) = _
    rw [norm_smul, Real.norm_of_nonneg hc.le]; field_simp
  · apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    split_ifs
    · change 1 / dist (c • x i) (c • x j) = _
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
      field_simp
    · ring

private lemma star_integral_dil_inv {N : ℕ} {c : ℝ} (hc : 0 < c) (f : (Fin N → E3) → ℂ) :
    star (∫ x : Fin N → E3, star (dil c⁻¹ f x) * f x) =
      ∫ x : Fin N → E3, star (dil c f x) * f x := by
  have h1 : star (∫ x : Fin N → E3, star (dil c⁻¹ f x) * f x) =
      ∫ x : Fin N → E3, star (f x) * dil c⁻¹ f x := by
    rw [Complex.star_def, ← integral_conj]
    apply integral_congr_ae
    refine Eventually.of_forall (fun x => by simp [Complex.star_def, mul_comm])
  rw [h1]
  have h2 := Measure.integral_comp_smul_of_nonneg volume
    (fun x : Fin N → E3 => star (f x) * dil c⁻¹ f x) c (hR := hc.le)
  rw [finrank_config, Complex.real_smul] at h2
  have h3 : ∫ x : Fin N → E3, star (f x) * dil c⁻¹ f x =
      ((c ^ (3 * N) : ℝ) : ℂ) * ∫ y : Fin N → E3, star (f (c • y)) * dil c⁻¹ f (c • y) := by
    rw [h2, ← mul_assoc]
    have hcc : ((c ^ (3 * N) : ℝ) : ℂ) * (((c ^ (3 * N))⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (pow_pos hc _).ne', Complex.ofReal_one]
    rw [hcc, one_mul]
  rw [h3, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall (fun y => ?_)
  unfold dil
  simp only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, Complex.star_def, map_mul, Complex.conj_ofReal]
  have hpow : c ^ (3 * N) * (c⁻¹) ^ ((3 * N : ℝ) / 2) = c ^ ((3 * N : ℝ) / 2) := by
    rw [Real.inv_rpow hc.le, ← Real.rpow_natCast c (3 * N), ← Real.rpow_neg hc.le,
      ← Real.rpow_add hc]
    congr 1; push_cast; ring
  have hpow_c : ((c ^ (3 * N) : ℝ) : ℂ) * (((c⁻¹) ^ ((3 * N : ℝ) / 2) : ℝ) : ℂ) =
      ((c ^ ((3 * N : ℝ) / 2) : ℝ) : ℂ) := by exact_mod_cast hpow
  calc ((c ^ (3 * N) : ℝ) : ℂ) * ((starRingEnd ℂ) (f (c • y)) * ((((c⁻¹) ^ ((3 * N : ℝ) / 2) : ℝ) : ℂ) * f y))
      = (((c ^ (3 * N) : ℝ) : ℂ) * (((c⁻¹) ^ ((3 * N : ℝ) / 2) : ℝ) : ℂ)) * ((starRingEnd ℂ) (f (c • y)) * f y) := by ring
    _ = ((c ^ ((3 * N : ℝ) / 2) : ℝ) : ℂ) * (starRingEnd ℂ) (f (c • y)) * f y := by rw [hpow_c]; ring

private lemma star_integral_potential_dil_inv {N : ℕ} (Z : ℝ) {c : ℝ} (hc : 0 < c)
    (f : (Fin N → E3) → ℂ) :
    star (∫ x : Fin N → E3, (potential Z x : ℂ) * star (dil c⁻¹ f x) * f x) =
      (c⁻¹ : ℂ) * ∫ x : Fin N → E3, (potential Z x : ℂ) * star (dil c f x) * f x := by
  have h1 : star (∫ x : Fin N → E3, (potential Z x : ℂ) * star (dil c⁻¹ f x) * f x) =
      ∫ x : Fin N → E3, (potential Z x : ℂ) * star (f x) * dil c⁻¹ f x := by
    rw [Complex.star_def, ← integral_conj]
    apply integral_congr_ae
    refine Eventually.of_forall (fun x => by simp [Complex.star_def, mul_comm, mul_left_comm, mul_assoc])
  rw [h1]
  have h2 := Measure.integral_comp_smul_of_nonneg volume
    (fun x : Fin N → E3 => (potential Z x : ℂ) * star (f x) * dil c⁻¹ f x) c (hR := hc.le)
  rw [finrank_config, Complex.real_smul] at h2
  have h3 : ∫ x : Fin N → E3, (potential Z x : ℂ) * star (f x) * dil c⁻¹ f x =
      ((c ^ (3 * N) : ℝ) : ℂ) *
        ∫ y : Fin N → E3, (potential Z (c • y) : ℂ) * star (f (c • y)) * dil c⁻¹ f (c • y) := by
    rw [h2, ← mul_assoc]
    have hcc : ((c ^ (3 * N) : ℝ) : ℂ) * (((c ^ (3 * N))⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (pow_pos hc _).ne', Complex.ofReal_one]
    rw [hcc, one_mul]
  rw [h3, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall (fun y => ?_)
  dsimp only
  rw [potential_smul' Z c hc y]
  unfold dil
  simp only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, Complex.star_def, map_mul, Complex.conj_ofReal]
  have hpow : c ^ (3 * N) * (c⁻¹) ^ ((3 * N : ℝ) / 2) = c ^ ((3 * N : ℝ) / 2) := by
    rw [Real.inv_rpow hc.le, ← Real.rpow_natCast c (3 * N), ← Real.rpow_neg hc.le,
      ← Real.rpow_add hc]
    congr 1; push_cast; ring
  have hpow_c : ((c ^ (3 * N) : ℝ) : ℂ) * (((c⁻¹) ^ ((3 * N : ℝ) / 2) : ℝ) : ℂ) =
      ((c ^ ((3 * N : ℝ) / 2) : ℝ) : ℂ) := by exact_mod_cast hpow
  push_cast
  calc (c : ℂ) ^ (3 * N) *
        ((c⁻¹ : ℂ) * (potential Z y : ℂ) * (starRingEnd ℂ) (f (c • y)) *
          ((((c⁻¹) ^ ((3 * N : ℝ) / 2) : ℝ) : ℂ) * f y))
      = (c⁻¹ : ℂ) * ((((c ^ (3 * N) : ℝ) : ℂ) * (((c⁻¹) ^ ((3 * N : ℝ) / 2) : ℝ) : ℂ)) *
          (potential Z y : ℂ) * (starRingEnd ℂ) (f (c • y)) * f y) := by
          rw [Complex.ofReal_pow]; ring
    _ = (c⁻¹ : ℂ) * ((potential Z y : ℂ) *
          (((c ^ ((3 * N : ℝ) / 2) : ℝ) : ℂ) * (starRingEnd ℂ) (f (c • y))) * f y) := by rw [hpow_c]; ring

private lemma tendsto_dil_l2 {N : ℕ} {f : (Fin N → E3) → ℂ} (hf : MemLp f 2) :
    Tendsto (fun k : ℕ => ∫ x : Fin N → E3,
      ‖dil (1 + 1 / ((k : ℝ) + 2)) f x - f x‖ ^ 2) atTop (nhds 0) := by
  let ck : ℕ → ℝ := fun k => 1 + 1 / ((k : ℝ) + 2)
  have hck_pos : ∀ k, 0 < ck k := fun k => by dsimp [ck]; positivity
  have hck_ge1 : ∀ k, 1 ≤ ck k := fun k => by dsimp [ck]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
  have hck_le2 : ∀ k, ck k ≤ 2 := fun k => by
    dsimp [ck]
    have : 1 / ((k : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith
  have hck_tend : Tendsto ck atTop (nhds 1) := by
    have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (nhds 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, Nat.cast_add, add_assoc, (by norm_num : (1 : ℝ) + 1 = 2)] using this
    simpa [ck] using tendsto_const_nhds.add h0
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hη_pos : 0 < Real.sqrt (ε / 12) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨g, hgsupp, hglp, hgcont, hgmem⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ENNReal) ≠ ⊤)
      ((ENNReal.ofReal_pos.mpr hη_pos).ne' : ENNReal.ofReal (Real.sqrt (ε / 12)) ≠ 0)
  have hfg_sq : ∫ x, ‖f x - g x‖ ^ 2 ≤ ε / 12 := by
    have heq := eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ENNReal) ≠ 0)
      (by norm_num : (2 : ENNReal) ≠ ⊤) (f := f - g) (μ := volume)
    rw [ENNReal.toReal_ofNat] at heq
    have h1 := hglp
    rw [heq] at h1
    have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one] at h2
    have hof_sq : ENNReal.ofReal (Real.sqrt (ε / 12)) ^ (2 : ℝ) = ENNReal.ofReal (ε / 12) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    have hlhs : ∫⁻ x, ‖(f - g) x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖f x - g x‖ ^ 2) := by
      change ∫⁻ x, ‖(f - g) x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖(f - g) x‖ ^ 2)
      rw [← lintegral_ofReal_sq_eq (hf.sub hgmem)]
      apply lintegral_congr; intro x
      simp only [Pi.sub_apply]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hlhs, hof_sq] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
  obtain ⟨R, hR⟩ := hgsupp.isCompact.isBounded.subset_ball (0 : Fin N → E3)
  obtain ⟨Cg, hCg⟩ := hgsupp.exists_bound_of_continuous hgcont
  let K : Set (Fin N → E3) := Metric.closedBall 0 (max R 0)
  let B : ℝ := ((2 : ℝ) ^ ((3 * N : ℝ) / 2) + 1) * max Cg 0
  have hgtend : Tendsto (fun k => ∫ x, ‖dil (ck k) g x - g x‖ ^ 2) atTop (nhds 0) := by
    have hdom : Integrable (K.indicator (fun _ : Fin N → E3 => B ^ 2)) volume :=
      (integrableOn_const (hs := (isCompact_closedBall (0 : Fin N → E3) (max R 0)).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    have ht := tendsto_integral_of_dominated_convergence (K.indicator (fun _ => B ^ 2))
      (fun k => ((dil_memLp (hck_pos k) hgmem).sub hgmem).norm.integrable_sq.aestronglyMeasurable)
      hdom
      (fun k => Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hx : x ∈ K
        · rw [Set.indicator_of_mem hx]
          have h1 : ‖dil (ck k) g x - g x‖ ≤ B := by
            calc ‖dil (ck k) g x - g x‖
                ≤ ‖dil (ck k) g x‖ + ‖g x‖ := norm_sub_le _ _
              _ = (ck k) ^ ((3 * N : ℝ) / 2) * ‖g (ck k • x)‖ + ‖g x‖ := by
                  rw [dil, norm_mul, Complex.norm_real,
                    Real.norm_of_nonneg (Real.rpow_nonneg (hck_pos k).le _)]
              _ ≤ (2 : ℝ) ^ ((3 * N : ℝ) / 2) * max Cg 0 + max Cg 0 := by
                  apply add_le_add
                  · exact mul_le_mul (Real.rpow_le_rpow (hck_pos k).le (hck_le2 k) (by positivity))
                      ((hCg _).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
                  · exact (hCg _).trans (le_max_left _ _)
              _ = B := by dsimp [B]; ring
          dsimp only [Pi.sub_apply]
          nlinarith [norm_nonneg (dil (ck k) g x - g x)]
        · rw [Set.indicator_of_notMem hx]
          have hxgt : max R 0 < ‖x‖ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hx
          have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => by
            have : ‖x‖ < R := by simpa [dist_zero_right] using Metric.mem_ball.mp (hR hm)
            linarith [le_max_left R 0])
          have hgc0 : g (ck k • x) = 0 := image_eq_zero_of_notMem_tsupport (fun hm => by
            have : ‖ck k • x‖ < R := by simpa [dist_zero_right] using Metric.mem_ball.mp (hR hm)
            rw [norm_smul, Real.norm_of_nonneg (hck_pos k).le] at this
            nlinarith [hck_ge1 k, le_max_left R 0, norm_nonneg x])
          simp [dil, hg0, hgc0]))
      (Eventually.of_forall (fun x => by
        have h1 : Tendsto (fun k => (ck k) ^ ((3 * N : ℝ) / 2)) atTop (nhds 1) := by
          have := (Real.continuousAt_rpow_const 1 ((3 * N : ℝ) / 2) (Or.inl one_ne_zero)).tendsto.comp hck_tend
          simpa [Function.comp_def] using this
        have h2 : Tendsto (fun k => g (ck k • x)) atTop (nhds (g x)) := by
          have hs : Tendsto (fun k => ck k • x) atTop (nhds ((1 : ℝ) • x)) := hck_tend.smul_const x
          rw [one_smul] at hs
          exact (hgcont.tendsto x).comp hs
        have h3 : Tendsto (fun k => dil (ck k) g x) atTop (nhds (g x)) := by
          have := (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul h2
          simpa [dil] using this
        simpa using (h3.sub_const (g x)).norm.pow 2))
    simpa using ht
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hgtend (ε / 6) (by linarith)
  refine ⟨K₀, fun k hk => ?_⟩
  have hg_lt : ∫ x, ‖dil (ck k) g x - g x‖ ^ 2 < ε / 6 := by
    have h := hK₀ k hk
    have hnn : 0 ≤ ∫ x, ‖dil (ck k) g x - g x‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
    exact h
  have h1 := dil_memLp (hck_pos k) hf
  have h2 := dil_memLp (hck_pos k) hgmem
  have hI1 := (h1.sub h2).norm.integrable_sq
  have hI2 := (h2.sub hgmem).norm.integrable_sq
  have hI3 := (hgmem.sub hf).norm.integrable_sq
  have htot : ∫ x, ‖dil (ck k) f x - f x‖ ^ 2 ≤
      3 * ((∫ x, ‖dil (ck k) f x - dil (ck k) g x‖ ^ 2) +
        (∫ x, ‖dil (ck k) g x - g x‖ ^ 2) + (∫ x, ‖g x - f x‖ ^ 2)) := by
    have hsum_eq : 3 * ((∫ x, ‖dil (ck k) f x - dil (ck k) g x‖ ^ 2) +
        (∫ x, ‖dil (ck k) g x - g x‖ ^ 2) + (∫ x, ‖g x - f x‖ ^ 2)) =
        ∫ x, 3 * (‖dil (ck k) f x - dil (ck k) g x‖ ^ 2 +
          ‖dil (ck k) g x - g x‖ ^ 2 + ‖g x - f x‖ ^ 2) := by
      have h12 : (∫ x, ‖dil (ck k) f x - dil (ck k) g x‖ ^ 2) +
          (∫ x, ‖dil (ck k) g x - g x‖ ^ 2) =
          ∫ x, (‖dil (ck k) f x - dil (ck k) g x‖ ^ 2 + ‖dil (ck k) g x - g x‖ ^ 2) :=
        (integral_add hI1 hI2).symm
      have h123 : (∫ x, (‖dil (ck k) f x - dil (ck k) g x‖ ^ 2 + ‖dil (ck k) g x - g x‖ ^ 2)) +
          (∫ x, ‖g x - f x‖ ^ 2) =
          ∫ x, (‖dil (ck k) f x - dil (ck k) g x‖ ^ 2 + ‖dil (ck k) g x - g x‖ ^ 2 + ‖g x - f x‖ ^ 2) :=
        (integral_add (hI1.add hI2) hI3).symm
      rw [h12, h123, ← integral_const_mul]
    rw [hsum_eq]
    exact integral_mono ((h1.sub hf).norm.integrable_sq)
      (((hI1.add hI2).add hI3).const_mul 3) (fun x => by
        dsimp only [Pi.add_apply, Pi.sub_apply]
        have htri : ‖dil (ck k) f x - f x‖ ≤
            ‖dil (ck k) f x - dil (ck k) g x‖ + ‖dil (ck k) g x - g x‖ + ‖g x - f x‖ := by
          calc ‖dil (ck k) f x - f x‖
              = ‖(dil (ck k) f x - dil (ck k) g x) + (dil (ck k) g x - g x) + (g x - f x)‖ := by
                congr 1; ring
            _ ≤ ‖(dil (ck k) f x - dil (ck k) g x) + (dil (ck k) g x - g x)‖ + ‖g x - f x‖ :=
                norm_add_le _ _
            _ ≤ _ := by linarith [norm_add_le (dil (ck k) f x - dil (ck k) g x) (dil (ck k) g x - g x)]
        exact (by nlinarith [norm_nonneg (dil (ck k) f x - f x)] :
          ‖dil (ck k) f x - f x‖ ^ 2 ≤ _).trans (sq_add3_le_three _ _ _))
  have hdil_sub : ∫ x, ‖dil (ck k) f x - dil (ck k) g x‖ ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 := by
    have : ∀ x, dil (ck k) f x - dil (ck k) g x = dil (ck k) (f - g) x := by
      intro x; simp [dil, mul_sub]
    simp_rw [this]
    rw [dil_integral_norm_sq (hck_pos k)]
    rfl
  have hsym : ∫ x, ‖g x - f x‖ ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 :=
    integral_congr_ae (Eventually.of_forall (fun x => by dsimp only; rw [norm_sub_rev]))
  rw [hdil_sub, hsym] at htot
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  linarith

/-! ### Section 5: Strict positivity of weak gradient and main theorem -/

private lemma grad_pos_of_not_ae_zero {N : ℕ} (hN : 1 ≤ N)
    {u : (Fin N → E3) → ℂ} {h : Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hu : MemLp u 2) (hh : ∀ i a, MemLp (h i a) 2)
    (hwg : ∀ φ : (Fin N → E3) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ i a,
      ∫ x, u x * (fderiv ℝ φ x (dir i a) : ℂ) = -∫ x, h i a x * (φ x : ℂ))
    (hne : ¬ u =ᵐ[volume] 0) :
    0 < ∑ i : Fin N, ∑ a : Fin 3, ∫ x : Fin N → E3, ‖h i a x‖ ^ 2 := by
  by_contra hnot
  push Not at hnot
  have hall_zero : ∀ i a, ∫ x : Fin N → E3, ‖h i a x‖ ^ 2 = 0 := by
    intro i a
    have hnn : ∀ i' a', 0 ≤ ∫ x : Fin N → E3, ‖h i' a' x‖ ^ 2 :=
      fun _ _ => integral_nonneg (fun _ => sq_nonneg _)
    have hle1 : ∫ x, ‖h i a x‖ ^ 2 ≤ ∑ a' : Fin 3, ∫ x, ‖h i a' x‖ ^ 2 :=
      Finset.single_le_sum (fun a' _ => hnn i a') (Finset.mem_univ a)
    have hle2 : ∑ a' : Fin 3, ∫ x, ‖h i a' x‖ ^ 2 ≤ ∑ i' : Fin N, ∑ a' : Fin 3, ∫ x, ‖h i' a' x‖ ^ 2 :=
      Finset.single_le_sum (fun i' _ => Finset.sum_nonneg (fun a' _ => hnn i' a')) (Finset.mem_univ i)
    linarith [hnn i a]
  have hae0 : ∀ i a, h i a =ᵐ[volume] 0 := by
    intro i a
    by_contra hni
    linarith [integral_norm_sq_pos_of_not_ae_zero (hh i a) hni, hall_zero i a]
  have hconv_zero : ∀ k : ℕ, conv (1 / ((k : ℝ) + 1)) (by positivity) u = 0 := by
    intro k
    let δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    let φ : (Fin N → E3) → ℂ := conv δ hδ u
    have hcd := (conv_contDiff_and_fderiv δ hδ hu).1
    have hfd_dir : ∀ x i a, fderiv ℝ φ x (dir i a) = 0 := by
      intro x i a
      rw [conv_fderiv_eq_conv_weakGrad δ hδ hu hwg x i a, conv_eq_swap]
      apply integral_eq_zero_of_ae
      filter_upwards [hae0 i a] with z hz
      simp [hz]
    have hfd_all : ∀ x, fderiv ℝ φ x = 0 := by
      intro x
      ext v
      have hv : v = ∑ i : Fin N, ∑ a : Fin 3, (v i a) • dir i a := by
        funext j; ext b
        simp [dir, Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      simp_rw [map_sum, map_smul, hfd_dir, smul_zero, Finset.sum_const_zero]
      simp
    have hconst : ∀ x, φ x = φ 0 := fun x =>
      is_const_of_fderiv_eq_zero (hcd.differentiable (by norm_num)) hfd_all x 0
    have hmem : MemLp φ 2 := (conv_l2_bound δ hδ hu).1
    have hlt : ∫⁻ x : Fin N → E3, ENNReal.ofReal (‖φ 0‖ ^ 2) < ⊤ := by
      have heq : (fun x : Fin N → E3 => ENNReal.ofReal (‖φ 0‖ ^ 2)) =
          (fun x => ENNReal.ofReal (‖φ x‖ ^ 2)) := by ext x; rw [hconst x]
      rw [heq, lintegral_ofReal_sq_eq hmem]
      exact ENNReal.ofReal_lt_top
    rw [lintegral_const, volume_univ_config hN] at hlt
    have hc0 : φ 0 = 0 := by
      by_contra hne0
      have hpos : 0 < ENNReal.ofReal (‖φ 0‖ ^ 2) :=
        ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr hne0) 2)
      rw [ENNReal.mul_top hpos.ne'] at hlt
      exact (lt_irrefl ⊤) hlt
    funext x
    change φ x = 0
    rw [hconst x, hc0]
  have ht := tendsto_conv_l2 hu
  have hconst_t : (fun k : ℕ => ∫ x : Fin N → E3,
      ‖conv (1 / ((k : ℝ) + 1)) (by positivity) u x - u x‖ ^ 2) =
      (fun _ => ∫ x : Fin N → E3, ‖u x‖ ^ 2) := by
    funext k
    rw [hconv_zero k]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by simp)
  rw [hconst_t] at ht
  have hz : ∫ x : Fin N → E3, ‖u x‖ ^ 2 = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  linarith [integral_norm_sq_pos_of_not_ae_zero hu hne]

theorem negative_energy {Z N : ℕ} (hN : 1 ≤ N) {E : ℝ}
    {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ}
    (heig : IsEigenfunction (Z : ℝ) E ψ) : E < 0 := by
  rcases heig with ⟨⟨s₀, hs₀⟩, _, g, hψ_mem, hg_mem, hψ_wg, heq_cc1⟩
  let ck : ℕ → ℝ := fun k => 1 + 1 / ((k : ℝ) + 2)
  have hck_pos : ∀ k, 0 < ck k := fun k => by dsimp [ck]; positivity
  have hck_ne1 : ∀ k, ck k ≠ 1 := fun k => by
    dsimp [ck]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
  let aFn : ℝ → ℂ := fun c =>
    (1 / 2 : ℂ) * ∑ s, ∑ i, ∑ a, ∫ x, star ((c : ℂ) * dil c (g s i a) x) * g s i a x
  let bFn : ℝ → ℂ := fun c =>
    ∑ s, ∫ x, (potential (Z : ℝ) x : ℂ) * star (dil c (ψ s) x) * ψ s x
  let cFn : ℝ → ℂ := fun c =>
    ∑ s, ∫ x, star (dil c (ψ s) x) * ψ s x
  have hdil_eq : ∀ c : ℝ, 0 < c → aFn c + bFn c = (E : ℂ) * cFn c := by
    intro c hc
    exact eigen_ext_h1 hψ_mem hg_mem hψ_wg heq_cc1
      (fun s => dil_memLp hc (hψ_mem s))
      (fun s i a => (dil_memLp hc (hg_mem s i a)).const_mul (c : ℂ))
      (dil_isWeakGrad hc hψ_wg)
  have hvir : ∀ k : ℕ, aFn (ck k) = -(ck k : ℂ) * (E : ℂ) * cFn (ck k) := by
    intro k
    let c : ℝ := ck k
    have hc : 0 < c := hck_pos k
    have h1 := hdil_eq c hc
    have h2 := congrArg star (hdil_eq c⁻¹ (inv_pos.mpr hc))
    have ha_s : star (aFn c⁻¹) = (c⁻¹ : ℂ) ^ 2 * aFn c := by
      simp only [aFn, Complex.star_def, map_mul, map_sum, Complex.conj_ofReal]
      have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
        rw [one_div, map_inv₀, map_ofNat]
      rw [hhalf, mul_left_comm ((c⁻¹ : ℂ) ^ 2) (1 / 2 : ℂ)]
      congr 1
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      have hl : (starRingEnd ℂ) (∫ x, (c⁻¹ : ℂ) * (starRingEnd ℂ) (dil c⁻¹ (g s i a) x) * g s i a x) =
          (c⁻¹ : ℂ) * star (∫ x, star (dil c⁻¹ (g s i a) x) * g s i a x) := by
        have : (fun x => (c⁻¹ : ℂ) * (starRingEnd ℂ) (dil c⁻¹ (g s i a) x) * g s i a x) =
            (fun x => (c⁻¹ : ℂ) * ((starRingEnd ℂ) (dil c⁻¹ (g s i a) x) * g s i a x)) := by
          ext x; ring
        rw [this, integral_const_mul, map_mul]; simp
      have hr : ∫ x, (c : ℂ) * (starRingEnd ℂ) (dil c (g s i a) x) * g s i a x =
          (c : ℂ) * ∫ x, star (dil c (g s i a) x) * g s i a x := by
        have : (fun x => (c : ℂ) * (starRingEnd ℂ) (dil c (g s i a) x) * g s i a x) =
            (fun x => (c : ℂ) * (star (dil c (g s i a) x) * g s i a x)) := by
          ext x; simp [mul_assoc]
        rw [this, integral_const_mul]
      rw [Complex.ofReal_inv]
      rw [hl, hr, star_integral_dil_inv hc]
      have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      field_simp [hcc]
    have hb_s : star (bFn c⁻¹) = (c⁻¹ : ℂ) * bFn c := by
      simp only [bFn, Complex.star_def, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s _
      simpa [Complex.star_def] using star_integral_potential_dil_inv (Z : ℝ) hc (ψ s)
    have hc_s : star (cFn c⁻¹) = cFn c := by
      simp only [cFn, Complex.star_def, map_sum]
      apply Finset.sum_congr rfl; intro s _
      simpa [Complex.star_def] using star_integral_dil_inv hc (ψ s)
    simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal] at h2
    rw [show (starRingEnd ℂ) (aFn c⁻¹) = star (aFn c⁻¹) from rfl,
      show (starRingEnd ℂ) (bFn c⁻¹) = star (bFn c⁻¹) from rfl,
      show (starRingEnd ℂ) (cFn c⁻¹) = star (cFn c⁻¹) from rfl,
      ha_s, hb_s, hc_s] at h2
    have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have hne1 : (1 : ℂ) - (c : ℂ)⁻¹ ≠ 0 := by
      intro hz
      have hinv : (c : ℂ)⁻¹ = 1 := (sub_eq_zero.mp hz).symm
      have : (c : ℂ) = 1 := by simpa using congrArg Inv.inv hinv
      exact hck_ne1 k (Complex.ofReal_injective this)
    have hmul : (1 - (c : ℂ)⁻¹) * (aFn c + (c : ℂ) * (E : ℂ) * cFn c) = 0 := by
      have h2' : (c : ℂ)⁻¹ * aFn c + bFn c = (c : ℂ) * (E : ℂ) * cFn c := by
        have := congrArg ((c : ℂ) * ·) h2
        have hc1 : (c : ℂ) * (c : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hcc
        linear_combination this - (c : ℂ)⁻¹ * aFn c * hc1 - bFn c * hc1
      have hc3 : (c : ℂ) * (c : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hcc
      linear_combination h1 - h2' - (E : ℂ) * cFn c * hc3
    have hz : aFn c + (c : ℂ) * (E : ℂ) * cFn c = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hne1
    linear_combination hz
  have hck_tend : Tendsto (fun k => (ck k : ℂ)) atTop (nhds 1) := by
    apply Complex.continuous_ofReal.continuousAt.tendsto.comp
    have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (nhds 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, Nat.cast_add, add_assoc, (by norm_num : (1 : ℝ) + 1 = 2)] using this
    simpa [ck] using tendsto_const_nhds.add h0
  have ht_a : Tendsto (fun k => aFn (ck k)) atTop
      (nhds (((1 / 2 : ℝ) * ∑ s, ∑ i, ∑ a, ∫ x, ‖g s i a x‖ ^ 2 : ℝ) : ℂ)) := by
    have hsum_t : Tendsto (fun k =>
        ∑ s, ∑ i, ∑ a, ∫ x, star ((ck k : ℂ) * dil (ck k) (g s i a) x) * g s i a x) atTop
        (nhds (∑ s, ∑ i, ∑ a, ∫ x, star (g s i a x) * g s i a x)) := by
      refine tendsto_finsetSum _ (fun s _ => tendsto_finsetSum _ (fun i _ =>
        tendsto_finsetSum _ (fun a _ => ?_)))
      have hrew : ∀ k, ∫ x, star ((ck k : ℂ) * dil (ck k) (g s i a) x) * g s i a x =
          (ck k : ℂ) * ∫ x, star (dil (ck k) (g s i a) x) * g s i a x := fun k => by
        rw [← integral_const_mul]
        apply integral_congr_ae; exact Eventually.of_forall (fun x => by simp [mul_assoc])
      simp_rw [hrew]
      simpa using hck_tend.mul
        (tendsto_integral_star_mul_left (fun k => dil_memLp (hck_pos k) (hg_mem s i a))
          (hg_mem s i a) (hg_mem s i a) (tendsto_dil_l2 (hg_mem s i a)))
    have hlim : (((1 / 2 : ℝ) * ∑ s, ∑ i, ∑ a, ∫ x, ‖g s i a x‖ ^ 2 : ℝ) : ℂ) =
        (1 / 2 : ℂ) * ∑ s, ∑ i, ∑ a, ∫ x, star (g s i a x) * g s i a x := by
      rw [Complex.ofReal_mul, Complex.ofReal_sum, show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num]
      congr 1
      apply Finset.sum_congr rfl; intro s _
      rw [Complex.ofReal_sum]; apply Finset.sum_congr rfl; intro i _
      rw [Complex.ofReal_sum]; apply Finset.sum_congr rfl; intro a _
      refine (Complex.ofRealCLM.integral_comp_comm ((hg_mem s i a).norm.integrable_sq)).symm.trans ?_
      apply integral_congr_ae
      refine Eventually.of_forall (fun x => by
        dsimp only [Complex.ofRealCLM_apply]
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq])
    exact hlim ▸ hsum_t.const_mul (1 / 2 : ℂ)
  have ht_c : Tendsto (fun k => -(ck k : ℂ) * (E : ℂ) * cFn (ck k)) atTop
      (nhds ((-E * ∑ s, ∫ x, ‖ψ s x‖ ^ 2 : ℝ) : ℂ)) := by
    have hsum_t : Tendsto (fun k => cFn (ck k)) atTop
        (nhds (∑ s, ∫ x, star (ψ s x) * ψ s x)) := by
      refine tendsto_finsetSum _ (fun s _ => ?_)
      exact tendsto_integral_star_mul_left (fun k => dil_memLp (hck_pos k) (hψ_mem s))
        (hψ_mem s) (hψ_mem s) (tendsto_dil_l2 (hψ_mem s))
    have hlim : ((-E * ∑ s, ∫ x, ‖ψ s x‖ ^ 2 : ℝ) : ℂ) =
        (-(1 : ℂ) * (E : ℂ)) * ∑ s, ∫ x, star (ψ s x) * ψ s x := by
      rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sum, neg_one_mul]
      congr 1
      apply Finset.sum_congr rfl; intro s _
      refine (Complex.ofRealCLM.integral_comp_comm ((hψ_mem s).norm.integrable_sq)).symm.trans ?_
      apply integral_congr_ae
      refine Eventually.of_forall (fun x => by
        dsimp only [Complex.ofRealCLM_apply]
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq])
    exact hlim ▸ ((hck_tend.neg).mul_const (E : ℂ)).mul hsum_t
  have hreal_c : (((1 / 2 : ℝ) * ∑ s, ∑ i, ∑ a, ∫ x, ‖g s i a x‖ ^ 2 : ℝ) : ℂ) =
      ((-E * ∑ s, ∫ x, ‖ψ s x‖ ^ 2 : ℝ) : ℂ) :=
    tendsto_nhds_unique ht_a (ht_c.congr (fun k => (hvir k).symm))
  have hreal : (1 / 2 : ℝ) * ∑ s, ∑ i, ∑ a, ∫ x, ‖g s i a x‖ ^ 2 =
      -E * ∑ s, ∫ x, ‖ψ s x‖ ^ 2 := Complex.ofReal_injective hreal_c
  have hnorm_pos : 0 < ∑ s : Fin N → Fin 2, ∫ x : Fin N → E3, ‖ψ s x‖ ^ 2 := by
    have hs₀_pos : 0 < ∫ x : Fin N → E3, ‖ψ s₀ x‖ ^ 2 :=
      integral_norm_sq_pos_of_not_ae_zero (hψ_mem s₀) hs₀
    exact lt_of_lt_of_le hs₀_pos
      (Finset.single_le_sum (f := fun s : Fin N → Fin 2 => ∫ x : Fin N → E3, ‖ψ s x‖ ^ 2)
        (fun s _ => integral_nonneg (fun _ => sq_nonneg _)) (Finset.mem_univ s₀))
  have hgrad_pos : 0 < ∑ s : Fin N → Fin 2, ∑ i : Fin N, ∑ a : Fin 3,
      ∫ x : Fin N → E3, ‖g s i a x‖ ^ 2 := by
    have hs₀_pos : 0 < ∑ i : Fin N, ∑ a : Fin 3, ∫ x : Fin N → E3, ‖g s₀ i a x‖ ^ 2 :=
      grad_pos_of_not_ae_zero hN (hψ_mem s₀) (hg_mem s₀)
        (fun φ hφ hφs i a => hψ_wg φ hφ hφs s₀ i a) hs₀
    exact lt_of_lt_of_le hs₀_pos
      (Finset.single_le_sum (f := fun s : Fin N → Fin 2 => ∑ i : Fin N, ∑ a : Fin 3,
          ∫ x : Fin N → E3, ‖g s i a x‖ ^ 2)
        (fun s _ => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun a _ =>
          integral_nonneg (fun _ => sq_nonneg _))))
        (Finset.mem_univ s₀))
  nlinarith

end OverchargedVirial

theorem OMA.solution : OMA.R_overcharged_atoms_have_no_bound_state_R1.H1 :=
  fun _ _ _ hN _ _ heig => OverchargedVirial.negative_energy hN heig
