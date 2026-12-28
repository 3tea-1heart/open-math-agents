import OMAStatements.S_molecular_ground_state_density_strictly_positive

-- Reduction molecular-ground-state-density-strictly-positive.R1 of Is the ground-state electron density of a neutral molecule strictly positive at every point?
-- Credit: @Katsurado
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_molecular_ground_state_density_strictly_positive_R1

open OMA.S_molecular_ground_state_density_strictly_positive MeasureTheory Filter Topology
open Metric

/- Use a unit-height external potential on an open ball of radius r.
   A node forces an energy increase of at most order r^5. Coordinate
   rounding permits a finite grid at every scale on each bounded set.
   The three remaining inputs are form integrability, regularity of
   wavefunction increments, and a lower response test on these grids.

   For comparison, cubic_response and grid_test_of_cubic establish the
   converse to the response test under explicit gap and compactness
   assumptions. These extra assumptions are used only in that direction. -/

/-- Form-domain integrability for the original molecular potential. This
    separates the Hardy estimate from all claims about minimizers. -/
def H1 : Prop :=
  ∀ (M : ℕ) (Z : Fin M → ℕ) (R : Fin M → E3) (n : ℕ), 1 ≤ M → (∀ k, 1 ≤ Z k) →
    Function.Injective R → n + 1 = ∑ k, Z k →
    let v := fun x => -∑ k, (Z k : ℝ) / dist x (R k)
    ∀ φ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ,
      Admissible φ → ∀ s, Integrable (fun x => ((∑ i, v (x i)) +
        ∑ i, ∑ j, if i < j then 1 / dist (x i) (x j) else 0) * ‖φ s x‖ ^ 2)

/-- Local L² Lipschitz control of increments in the first coordinate.
    No assumption that a prescribed slice is itself square integrable. -/
def H2 : Prop :=
  ∀ (M : ℕ) (Z : Fin M → ℕ) (R : Fin M → E3) (n : ℕ), 1 ≤ M → (∀ k, 1 ≤ Z k) →
    Function.Injective R → n + 1 = ∑ k, Z k →
    ∀ ψ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ,
      IsGroundState (fun x => -∑ k, (Z k : ℝ) / dist x (R k)) ψ →
      (∀ s, Continuous (ψ s)) → ∀ (y : E3) (s : Fin (n + 1) → Fin 2),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z : E3, dist z y ≤ 2 →
        let u := fun t : Fin n → E3 => ψ s (Fin.cons z t) - ψ s (Fin.cons y t)
        MemLp u 2 ∧ (∫ t, ‖u t‖ ^ 2) ≤ C * dist z y ^ 2

/-- Finite grids of energy tests at each fixed molecule and scale. On
    bounded sets of probe centers, the increase divided by the fifth
    power of the radius can be made uniformly larger than any integer.
    Neither the density nor a choice of ground state enters this test. -/
def H3 : Prop :=
  ∀ (M : ℕ) (Z : Fin M → ℕ) (R : Fin M → E3) (n : ℕ), 1 ≤ M → (∀ k, 1 ≤ Z k) →
    Function.Injective R → n + 1 = ∑ k, Z k →
    let v := fun x => -∑ k, (Z k : ℝ) / dist x (R k)
    let E := fun w : E3 → ℝ => sInf {e : ℝ | ∃ φ :
      (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ, Admissible φ ∧ e = energy w φ}
    ∀ m b : ℕ, ∃ k : ℕ,
      let r := ((k : ℝ) + 1)⁻¹
      ∀ a : Fin 3 → ℤ,
        let q : E3 := WithLp.toLp 2 (fun i => (a i : ℝ) * (r / 2))
        ‖q‖ ≤ (m : ℝ) → E v + (b : ℝ) * r ^ 5 <
          E (fun z => v z + (ball q r).indicator (fun _ => (1 : ℝ)) z)

lemma ball_volume (q : E3) (r : ℝ) (hr : 0 < r) :
    volume.real (ball q r) = r ^ 3 * volume.real (ball (0 : E3) 1) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos _ q hr, ENNReal.toReal_mul,
    finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (by positivity)]
  rfl

lemma split_config {n : ℕ} :
    MeasurePreserving (fun p : E3 × (Fin n → E3) => Fin.cons p.1 p.2 : _ → Fin (n + 1) → E3)
      (volume.prod volume) volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0
  have he : (fun p : E3 × (Fin n → E3) => Fin.cons p.1 p.2 : _ → Fin (n + 1) → E3) =
      ⇑e.symm := by
    funext p
    exact (Fin.insertNth_zero' p.1 p.2).symm
  rw [he]
  exact MeasurePreserving.symm e
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0)

lemma split_mass {n : ℕ} (w : (Fin (n + 1) → E3) → ℝ) (hw : Integrable w) :
    (∫ x, w x) = ∫ z : E3, ∫ t : Fin n → E3, w (Fin.cons z t) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0
  have he : MeasurableEmbedding
      (fun p : E3 × (Fin n → E3) => Fin.cons p.1 p.2 : _ → Fin (n + 1) → E3) := by
    rw [show (fun p : E3 × (Fin n → E3) => Fin.cons p.1 p.2 : _ → Fin (n + 1) → E3) =
      ⇑e.symm from funext fun p => (Fin.insertNth_zero' p.1 p.2).symm]
    exact e.symm.measurableEmbedding
  rw [← split_config.integral_comp he w]
  exact integral_prod _ ((split_config.integrable_comp hw.aestronglyMeasurable).2 hw)

lemma slice_zero {n : ℕ}
    (ψ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ) (y : E3)
    (h : ¬ 0 < density ψ y) (s : Fin (n + 1) → Fin 2)
    (hi : MemLp (fun t : Fin n → E3 => ψ s (Fin.cons y t)) 2) :
    ∀ᵐ t : Fin n → E3, ψ s (Fin.cons y t) = 0 := by
  let a := fun σ : Fin (n + 1) → Fin 2 => ∫ t : Fin n → E3, ‖ψ σ (Fin.cons y t)‖ ^ 2
  have ha (σ) : 0 ≤ a σ := integral_nonneg fun _ => sq_nonneg _
  have hz : ∑ σ, a σ = 0 := by
    refine le_antisymm (le_of_not_gt ?_) (Finset.sum_nonneg fun σ _ => ha σ)
    exact fun hp => h (mul_pos (by positivity : 0 < (n : ℝ) + 1) hp)
  have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ => ha σ)).1 hz s (Finset.mem_univ s)
  have hv := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).1 hi)).1 hs
  filter_upwards [hv] with t ht
  simpa using ht

/-- Differences with nearby sections suffice. Fubini supplies one good
    neighbor even when the distinguished point is in the exceptional set. -/
lemma slice_mem {n : ℕ} (u : (Fin (n + 1) → E3) → ℂ)
    (hu : MemLp u 2) (hc : Continuous u) (y : E3)
    (hd : ∀ z : E3, dist z y ≤ 2 →
      MemLp (fun t : Fin n → E3 => u (Fin.cons z t) - u (Fin.cons y t)) 2) :
    MemLp (fun t : Fin n → E3 => u (Fin.cons y t)) 2 := by
  have hm := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have hi : Integrable (fun p : E3 × (Fin n → E3) => ‖u (Fin.cons p.1 p.2)‖ ^ 2)
      (volume.prod volume) := (split_config.integrable_comp hm.aestronglyMeasurable).2 hm
  obtain ⟨z, hz, hz'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos volume y (show (0 : ℝ) < 2 by norm_num)).ne'
    (ae_restrict_of_ae hi.prod_right_ae)
  have hcz : Continuous (fun t : Fin n → E3 => u (Fin.cons z t)) :=
    hc.comp (Continuous.finCons (A := fun _ : Fin (n + 1) => E3) continuous_const continuous_id)
  have hj := (memLp_two_iff_integrable_sq_norm hcz.aestronglyMeasurable).2 hz'
  have hk := hj.sub (hd z (mem_ball.mp hz).le)
  have heq : (fun t : Fin n → E3 => u (Fin.cons y t)) =
      (fun t : Fin n → E3 => u (Fin.cons z t)) -
        (fun t : Fin n → E3 => u (Fin.cons z t) - u (Fin.cons y t)) := by
    funext t
    simp
  rw [heq]
  exact hk

lemma probe_integrable {n : ℕ} (u : (Fin (n + 1) → E3) → ℂ)
    (hu : MemLp u 2) (i : Fin (n + 1)) (q : E3) (r : ℝ) :
    Integrable (fun x => (ball q r).indicator (fun _ => (1 : ℝ)) (x i) * ‖u x‖ ^ 2) := by
  have hm := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have hb : MeasurableSet {x : Fin (n + 1) → E3 | x i ∈ ball q r} :=
    (measurable_pi_apply i) measurableSet_ball
  refine (hm.indicator hb).congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x i ∈ ball q r <;> simp [Set.indicator, hx, -Metric.mem_ball]

lemma probe_first {n : ℕ} (u : (Fin (n + 1) → E3) → ℂ) (hu : MemLp u 2)
    (q : E3) (r : ℝ) :
    (∫ x, (ball q r).indicator (fun _ => (1 : ℝ)) (x 0) * ‖u x‖ ^ 2) =
      ∫ z in ball q r, ∫ t : Fin n → E3, ‖u (Fin.cons z t)‖ ^ 2 := by
  rw [split_mass _ (probe_integrable u hu 0 q r), ← integral_indicator measurableSet_ball]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ ball q r <;> simp [Set.indicator, hz]

/-- Quadratic vanishing of the slice mass gives the fifth power of the
    radius, including for a probe whose center is displaced from the node. -/
lemma probe_bound {n : ℕ} (u : (Fin (n + 1) → E3) → ℂ) (hu : MemLp u 2)
    (y : E3) (hz : ∀ᵐ t : Fin n → E3, u (Fin.cons y t) = 0)
    (C : ℝ) (hC : 0 ≤ C) (hd : ∀ z : E3, dist z y ≤ 2 →
      (∫ t : Fin n → E3, ‖u (Fin.cons z t) - u (Fin.cons y t)‖ ^ 2) ≤ C * dist z y ^ 2)
    (q : E3) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) (hq : dist q y < r) :
    (∫ x, (ball q r).indicator (fun _ => (1 : ℝ)) (x 0) * ‖u x‖ ^ 2) ≤
      4 * C * volume.real (ball (0 : E3) 1) * r ^ 5 := by
  rw [probe_first u hu]
  calc
    _ ≤ ∫ _z in ball q r, C * (2 * r) ^ 2 := by
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _
      · exact integrableOn_const measure_ball_lt_top.ne
      · apply (ae_restrict_iff' measurableSet_ball).2
        refine Eventually.of_forall fun z h => ?_
        have ht : dist z y ≤ 2 * r := by
          linarith [dist_triangle z q y, mem_ball.mp h]
        calc
          _ = ∫ t : Fin n → E3, ‖u (Fin.cons z t) - u (Fin.cons y t)‖ ^ 2 := by
            apply integral_congr_ae
            filter_upwards [hz] with t ht'
            simp [ht']
          _ ≤ C * dist z y ^ 2 := hd z (by linarith)
          _ ≤ C * (2 * r) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ht 2) hC
    _ = _ := by rw [setIntegral_const, smul_eq_mul, ball_volume q r hr]; ring

/-- Permute positions in the integral and reindex the entire spin sum.
    This uses antisymmetry only almost everywhere. -/
lemma spin_swap {n : ℕ}
    (ψ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ) (hψ : Admissible ψ)
    (a : E3 → ℝ) (i : Fin (n + 1)) :
    (∑ s, ∫ x, a (x i) * ‖ψ s x‖ ^ 2) =
      ∑ s, ∫ x, a (x 0) * ‖ψ s x‖ ^ 2 := by
  let σ := Equiv.swap i 0
  let τ := (Equiv.piCongrLeft (fun _ : Fin (n + 1) => Fin 2) σ).symm
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => E3) σ
  have hm := MeasurePreserving.symm e
    (volume_measurePreserving_piCongrLeft (fun _ : Fin (n + 1) => E3) σ)
  rw [← Equiv.sum_comp τ (fun s => ∫ x, a (x i) * ‖ψ s x‖ ^ 2)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← hm.integral_comp' (fun x => a (x i) * ‖ψ (τ s) x‖ ^ 2)]
  apply integral_congr_ae
  filter_upwards [hψ.2.2 σ s] with x hx
  change a (x (σ i)) * ‖ψ (s ∘ σ) (x ∘ σ)‖ ^ 2 = _
  rw [hx, show σ i = 0 from Equiv.swap_apply_left i 0]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

/-- Exact finite perturbation formula on the antisymmetric form domain. -/
lemma energy_probe {n : ℕ} (v : E3 → ℝ)
    (ψ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ) (hψ : Admissible ψ)
    (hv : ∀ s, Integrable (fun x => ((∑ i, v (x i)) +
      ∑ i, ∑ j, if i < j then 1 / dist (x i) (x j) else 0) * ‖ψ s x‖ ^ 2))
    (q : E3) (r : ℝ) :
    energy (fun z => v z + (ball q r).indicator (fun _ => (1 : ℝ)) z) ψ =
      energy v ψ + ((n : ℝ) + 1) *
        ∑ s, ∫ x, (ball q r).indicator (fun _ => (1 : ℝ)) (x 0) * ‖ψ s x‖ ^ 2 := by
  let a := (ball q r).indicator (fun _ => (1 : ℝ))
  let W := fun x : Fin (n + 1) → E3 =>
    ∑ i, ∑ j, if i < j then 1 / dist (x i) (x j) else 0
  have h (s : Fin (n + 1) → Fin 2) :
      (∫ x, ((∑ i, (v (x i) + a (x i))) + W x) * ‖ψ s x‖ ^ 2) =
        (∫ x, ((∑ i, v (x i)) + W x) * ‖ψ s x‖ ^ 2) +
          ∑ i, ∫ x, a (x i) * ‖ψ s x‖ ^ 2 := by
    have hf : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
        Integrable (fun x => a (x i) * ‖ψ s x‖ ^ 2) :=
      fun i _ => probe_integrable _ (hψ.1.1 s) i q r
    rw [← integral_finsetSum _ hf, ← integral_add (hv s) (integrable_finsetSum _ hf)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, W]
    ring
  unfold energy
  change kinetic ψ + (∑ s, ∫ x, ((∑ i, (v (x i) + a (x i))) + W x) * ‖ψ s x‖ ^ 2) =
    kinetic ψ + (∑ s, ∫ x, ((∑ i, v (x i)) + W x) * ‖ψ s x‖ ^ 2) +
      ((n : ℝ) + 1) * ∑ s, ∫ x, a (x 0) * ‖ψ s x‖ ^ 2
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← add_assoc, Finset.sum_comm (f :=
    fun s i => ∫ x, a (x i) * ‖ψ s x‖ ^ 2)]
  simp_rw [spin_swap ψ hψ a]
  simp [nsmul_eq_mul]

/-- A single node makes all sufficiently close probes cheap, with a
    common constant independent of both center and radius. -/
lemma nodal_bound {n : ℕ} (v : E3 → ℝ)
    (ψ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ) (hψ : Admissible ψ)
    (hc : ∀ s, Continuous (ψ s))
    (hv : ∀ s, Integrable (fun x => ((∑ i, v (x i)) +
      ∑ i, ∑ j, if i < j then 1 / dist (x i) (x j) else 0) * ‖ψ s x‖ ^ 2))
    (y : E3) (h : ¬ 0 < density ψ y)
    (hd : ∀ s, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : E3, dist z y ≤ 2 →
      let u := fun t : Fin n → E3 => ψ s (Fin.cons z t) - ψ s (Fin.cons y t)
      MemLp u 2 ∧ (∫ t, ‖u t‖ ^ 2) ≤ C * dist z y ^ 2) :
    ∃ B : ℝ, ∀ q : E3, ∀ r : ℝ, 0 < r → r ≤ 1 → dist q y < r →
      energy (fun z => v z + (ball q r).indicator (fun _ => (1 : ℝ)) z) ψ ≤
        energy v ψ + B * r ^ 5 := by
  choose C hC hD using hd
  let A := fun s => 4 * C s * volume.real (ball (0 : E3) 1)
  refine ⟨((n : ℝ) + 1) * ∑ s, A s, ?_⟩
  intro q r hr hr' hq
  rw [energy_probe v ψ hψ hv, mul_assoc, Finset.sum_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity))
  intro s _
  have hu := hψ.1.1 s
  have hi := slice_mem _ hu (hc s) y (fun z hz => (hD s z hz).1)
  exact probe_bound _ hu y (slice_zero ψ y h s hi) (C s) (hC s)
    (fun z hz => (hD s z hz).2) q r hr hr' hq

/-- Compare the perturbed infimum to the value of the old minimizer.
    No ground state for the perturbed potential is required. -/
lemma inf_probe {n : ℕ} (v : E3 → ℝ)
    (ψ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ) (hψ : IsGroundState v ψ)
    (hv : ∀ φ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ,
      Admissible φ → ∀ s, Integrable (fun x => ((∑ i, v (x i)) +
        ∑ i, ∑ j, if i < j then 1 / dist (x i) (x j) else 0) * ‖φ s x‖ ^ 2))
    (q : E3) (r : ℝ) :
    let w := fun z => v z + (ball q r).indicator (fun _ => (1 : ℝ)) z
    let E := fun u : E3 → ℝ => sInf {e : ℝ | ∃ φ :
      (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ, Admissible φ ∧ e = energy u φ}
    E w - E v ≤ energy w ψ - energy v ψ := by
  intro w E
  have hleast : IsLeast {e : ℝ | ∃ φ : (Fin (n + 1) → Fin 2) →
      (Fin (n + 1) → E3) → ℂ, Admissible φ ∧ e = energy v φ} (energy v ψ) := by
    refine ⟨⟨ψ, hψ.1, rfl⟩, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    exact hψ.2 φ hφ
  have hE : E v = energy v ψ := hleast.csInf_eq
  rw [hE]
  refine sub_le_sub (csInf_le ?_ ⟨ψ, hψ.1, rfl⟩) le_rfl
  refine ⟨energy v ψ, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  rw [show energy w φ = _ from energy_probe v φ hφ (hv φ hφ) q r]
  refine (hψ.2 φ hφ).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) ?_))
  refine Finset.sum_nonneg fun s _ => integral_nonneg fun x => ?_
  apply mul_nonneg _ (sq_nonneg _)
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- Rounding down on a mesh of side half the radius always produces a
    probe containing the required point, also for negative coordinates. -/
lemma grid_cover (y : E3) (r : ℝ) (hr : 0 < r) :
    ∃ a : Fin 3 → ℤ,
      dist (WithLp.toLp 2 (fun i => (a i : ℝ) * (r / 2)) : E3) y < r := by
  let a := fun i : Fin 3 => ⌊y i / (r / 2)⌋
  let q : E3 := WithLp.toLp 2 (fun i => (a i : ℝ) * (r / 2))
  have h : 0 < r / 2 := by positivity
  have step (i : Fin 3) : ‖(q - y) i‖ ^ 2 ≤ (r / 2) ^ 2 := by
    have hlo : (a i : ℝ) * (r / 2) ≤ y i := (le_div_iff₀ h).mp (Int.floor_le _)
    have hhi : y i < ((a i : ℝ) + 1) * (r / 2) :=
      (div_lt_iff₀ h).mp (Int.lt_floor_add_one _)
    apply pow_le_pow_left₀ (norm_nonneg _)
    change ‖(a i : ℝ) * (r / 2) - y i‖ ≤ r / 2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  refine ⟨a, ?_⟩
  change dist q y < r
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr.le, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  nlinarith [step 0, step 1, step 2]

/-- At a given radius the bounded-center test uses only finitely many
    lattice points, even though the integer grid itself is infinite. -/
lemma finite_grid (m r : ℝ) (hr : 0 < r) :
    {a : Fin 3 → ℤ |
      ‖(WithLp.toLp 2 (fun i => (a i : ℝ) * (r / 2)) : E3)‖ ≤ m}.Finite := by
  obtain ⟨L, hL⟩ := exists_nat_gt (m / (r / 2))
  refine (Set.finite_Icc (fun _ : Fin 3 => -(L : ℤ)) (fun _ => (L : ℤ))).subset ?_
  intro a ha
  let q : E3 := WithLp.toLp 2 (fun i => (a i : ℝ) * (r / 2))
  have h (i : Fin 3) : |a i| ≤ (L : ℤ) := by
    have hi : ‖(a i : ℝ) * (r / 2)‖ ≤ m := (PiLp.norm_apply_le q i).trans ha
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < r / 2)] at hi
    have hl : |(a i : ℝ)| ≤ (L : ℝ) :=
      ((le_div_iff₀ (by positivity : 0 < r / 2)).2 hi).trans hL.le
    exact_mod_cast hl
  exact ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩

/- Sharpness check in the other direction, for an arbitrary fixed
   potential. The extra gap and compactness assumptions below are used
   only here and are not required for the reduction. -/

lemma probe_triangle {n : ℕ} (u f : (Fin (n + 1) → E3) → ℂ)
    (hu : MemLp u 2) (hf : MemLp f 2) (q : E3) (r : ℝ) :
    (∫ x, (ball q r).indicator (fun _ => (1 : ℝ)) (x 0) * ‖u x‖ ^ 2) ≤
      2 * (∫ x, (ball q r).indicator (fun _ => (1 : ℝ)) (x 0) * ‖f x‖ ^ 2) +
        2 * ∫ x, ‖u x - f x‖ ^ 2 := by
  have hi := probe_integrable _ hf 0 q r
  have hd : Integrable (fun x => ‖u x - f x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (hu.sub hf).aestronglyMeasurable).1 (hu.sub hf)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul 2) (hd.const_mul 2)]
  apply integral_mono (probe_integrable _ hu 0 q r) ((hi.const_mul 2).add (hd.const_mul 2))
  intro x
  by_cases hx : x 0 ∈ ball q r
  · simp only [Pi.add_apply, Set.indicator_of_mem hx, one_mul]
    nlinarith [sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)) |>.2
      (norm_le_insert' (u x) (f x)), sq_nonneg (‖f x‖ - ‖u x - f x‖)]
  · simp only [Pi.add_apply, Set.indicator_of_notMem hx, zero_mul, mul_zero, zero_add]
    positivity

lemma integrate_density {n : ℕ}
    (ψ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ) (hψ : Admissible ψ)
    (q : E3) (r : ℝ) :
    Integrable (density ψ) ∧
    (∫ z in ball q r, density ψ z) = ((n : ℝ) + 1) *
      ∑ s, ∫ x, (ball q r).indicator (fun _ => (1 : ℝ)) (x 0) * ‖ψ s x‖ ^ 2 := by
  have hi (s) : Integrable
      (fun z : E3 => ∫ t : Fin n → E3, ‖ψ s (Fin.cons z t)‖ ^ 2) := by
    have hs := hψ.1.1 s
    have hm := (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).1 hs
    have h : Integrable (fun p : E3 × (Fin n → E3) => ‖ψ s (Fin.cons p.1 p.2)‖ ^ 2)
        (volume.prod volume) := (split_config.integrable_comp hm.aestronglyMeasurable).2 hm
    exact h.integral_prod_left
  refine ⟨(integrable_finsetSum Finset.univ (fun s _ => hi s)).const_mul _, ?_⟩
  unfold density
  rw [integral_const_mul, integral_finsetSum _ (fun s _ => (hi s).integrableOn)]
  exact congrArg _ (Finset.sum_congr rfl fun s _ => (probe_first _ (hψ.1.1 s) q r).symm)

lemma compact_floor (S : Set C(E3, ℝ)) (hs : IsCompact S) (hne : S.Nonempty)
    (hp : ∀ f ∈ S, ∀ z, 0 < f z) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ f ∈ S, ∀ z : E3, ‖z‖ ≤ (m : ℝ) + 1 → c ≤ f z := by
  let T := closedBall (0 : E3) ((m : ℝ) + 1)
  have ht : IsCompact T := isCompact_closedBall _ _
  have he : T.Nonempty := ⟨0, mem_closedBall_self (by positivity)⟩
  have hc : Continuous (fun p : C(E3, ℝ) × E3 => p.1 p.2) :=
    continuous_fst.eval continuous_snd
  obtain ⟨p, him, hlo⟩ := (hs.prod ht).exists_isMinOn (hne.prod he) hc.continuousOn
  refine ⟨p.1 p.2, hp p.1 him.1 p.2, ?_⟩
  intro f hf z hz
  have hez : z ∈ T := mem_closedBall.mpr (by rwa [dist_zero_right])
  have hx : (f, z) ∈ S ×ˢ T := ⟨hf, hez⟩
  exact hlo hx

lemma density_probe_lower {n : ℕ}
    (ψ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ) (hψ : Admissible ψ)
    (q : E3) (r c : ℝ) (hr : 0 < r) (hc : ∀ z ∈ ball q r, c ≤ density ψ z) :
    (c * volume.real (ball (0 : E3) 1)) * r ^ 3 ≤ ((n : ℝ) + 1) *
      ∑ s, ∫ x, (ball q r).indicator (fun _ => (1 : ℝ)) (x 0) * ‖ψ s x‖ ^ 2 := by
  obtain ⟨hi, he⟩ := integrate_density ψ hψ q r
  rw [← he]
  calc
    _ = ∫ _z in ball q r, c := by
      rw [setIntegral_const, smul_eq_mul, ball_volume q r hr]
      ring
    _ ≤ _ := by
      refine integral_mono_ae (integrableOn_const measure_ball_lt_top.ne) hi.integrableOn ?_
      exact (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall hc)

lemma probe_gap_bound {n : ℕ} (v : E3 → ℝ)
    (ψ φ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ)
    (hψ : Admissible ψ) (hφ : Admissible φ)
    (hv : ∀ s, Integrable (fun x => ((∑ i, v (x i)) +
      ∑ i, ∑ j, if i < j then 1 / dist (x i) (x j) else 0) * ‖φ s x‖ ^ 2))
    (e G : ℝ) (he : e ≤ energy v φ) (hG : 0 ≤ G)
    (hgap : (∑ s, ∫ x, ‖ψ s x - φ s x‖ ^ 2) ≤ G * (energy v φ - e))
    (q : E3) (r c : ℝ) (hr : 0 < r) (hc : ∀ z ∈ ball q r, c ≤ density ψ z) :
    (c * volume.real (ball (0 : E3) 1)) * r ^ 3 ≤
      (2 + 2 * ((n : ℝ) + 1) * G) *
        (energy (fun z => v z + (ball q r).indicator (fun _ => (1 : ℝ)) z) φ - e) := by
  let P := fun u : (Fin (n + 1) → E3) → ℂ =>
    ∫ x, (ball q r).indicator (fun _ => (1 : ℝ)) (x 0) * ‖u x‖ ^ 2
  have hsum : (∑ s, P (ψ s)) ≤ 2 * (∑ s, P (φ s)) + 2 * G * (energy v φ - e) := by
    have ht := Finset.sum_le_sum (s := Finset.univ)
      (fun s _ => probe_triangle _ _ (hψ.1.1 s) (hφ.1.1 s) q r)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at ht
    refine ht.trans (add_le_add le_rfl ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hgap (by norm_num)
  have hp : 0 ≤ ∑ s, P (φ s) := by
    refine Finset.sum_nonneg fun s _ => integral_nonneg fun x => ?_
    exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)
  rw [energy_probe v φ hφ hv]
  refine (density_probe_lower ψ hψ q r c hr hc).trans ?_
  have hn : 0 ≤ (n : ℝ) + 1 := by positivity
  refine (mul_le_mul_of_nonneg_left hsum hn).trans ?_
  change _ ≤ (2 + 2 * ((n : ℝ) + 1) * G) *
    (energy v φ + ((n : ℝ) + 1) * (∑ s, P (φ s)) - e)
  linarith only [he, mul_nonneg (mul_nonneg (sq_nonneg ((n : ℝ) + 1)) hG) hp]

/-- Under a quantitative gap to the ground-state family and compactness
    of its continuous densities, pointwise positivity actually forces a
    cubic lower response, uniformly on bounded sets. The minimizing
    state used in the gap estimate may depend on the trial function. -/
lemma cubic_response {n : ℕ} (v : E3 → ℝ)
    (φ₀ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ) (h₀ : Admissible φ₀)
    (hv : ∀ φ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ,
      Admissible φ → ∀ s, Integrable (fun x => ((∑ i, v (x i)) +
        ∑ i, ∑ j, if i < j then 1 / dist (x i) (x j) else 0) * ‖φ s x‖ ^ 2))
    (G : ℝ) (hG : 0 ≤ G)
    (hgap : ∀ φ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ,
      Admissible φ → ∃ ψ, IsGroundState v ψ ∧ (∀ s, Continuous (ψ s)) ∧
        Continuous (density ψ) ∧
        (∑ s, ∫ x, ‖ψ s x - φ s x‖ ^ 2) ≤ G * (energy v φ - energy v ψ))
    (hcompact : IsCompact {f : C(E3, ℝ) | ∃ ψ :
      (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ,
      IsGroundState v ψ ∧ (∀ s, Continuous (ψ s)) ∧ (f : E3 → ℝ) = density ψ})
    (hpos : ∀ ψ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ,
      IsGroundState v ψ → (∀ s, Continuous (ψ s)) → ∀ y : E3, 0 < density ψ y)
    (m : ℕ) :
    let E := fun u : E3 → ℝ => sInf {e : ℝ | ∃ φ :
      (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ, Admissible φ ∧ e = energy u φ}
    ∃ d : ℝ, 0 < d ∧ ∀ q : E3, ‖q‖ ≤ (m : ℝ) → ∀ r : ℝ, 0 < r → r ≤ 1 →
      E v + d * r ^ 3 ≤ E (fun z => v z + (ball q r).indicator (fun _ => (1 : ℝ)) z) := by
  intro E
  let S := {f : C(E3, ℝ) | ∃ ψ :
      (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ,
      IsGroundState v ψ ∧ (∀ s, Continuous (ψ s)) ∧ (f : E3 → ℝ) = density ψ}
  have hne : S.Nonempty := by
    obtain ⟨ψ, hg, hc, hd, _⟩ := hgap φ₀ h₀
    exact ⟨⟨density ψ, hd⟩, ψ, hg, hc, rfl⟩
  have hp : ∀ f ∈ S, ∀ z, 0 < f z := by
    rintro f ⟨ψ, hg, hc, he⟩ z
    rw [he]
    exact hpos ψ hg hc z
  obtain ⟨c, hc, hlow⟩ := compact_floor S hcompact hne hp m
  let A := 2 + 2 * ((n : ℝ) + 1) * G
  have ha : 0 < A := by unfold A; positivity
  have hvol : 0 < volume.real (ball (0 : E3) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  refine ⟨c * volume.real (ball (0 : E3) 1) / A, div_pos (mul_pos hc hvol) ha, ?_⟩
  intro q hq r hr hr'
  let w := fun z => v z + (ball q r).indicator (fun _ => (1 : ℝ)) z
  refine le_csInf ⟨energy w φ₀, φ₀, h₀, rfl⟩ ?_
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨ψ, hg, hcont, hd, he⟩ := hgap φ hφ
  have hy : ∀ z ∈ ball q r, c ≤ density ψ z := by
    intro z hz
    apply hlow ⟨density ψ, hd⟩ ⟨ψ, hg, hcont, rfl⟩ z
    have ht := dist_triangle z q 0
    rw [dist_zero_right, dist_zero_right] at ht
    linarith [mem_ball.mp hz]
  have hu := probe_gap_bound v ψ φ hg.1 hφ (hv φ hφ) _ G (hg.2 φ hφ) hG he q r c hr hy
  have hleast : IsLeast {e : ℝ | ∃ u : (Fin (n + 1) → Fin 2) →
      (Fin (n + 1) → E3) → ℂ, Admissible u ∧ e = energy v u} (energy v ψ) := by
    refine ⟨⟨ψ, hg.1, rfl⟩, ?_⟩
    rintro _ ⟨u, h, rfl⟩
    exact hg.2 u h
  rw [show E v = energy v ψ from hleast.csInf_eq, ← le_sub_iff_add_le', div_mul_eq_mul_div,
    div_le_iff₀ ha, mul_comm (_ - _) A]
  exact hu

lemma grid_test_of_cubic (E : (E3 → ℝ) → ℝ) (v : E3 → ℝ) (m b : ℕ)
    (h : ∃ d : ℝ, 0 < d ∧ ∀ q : E3, ‖q‖ ≤ (m : ℝ) → ∀ r : ℝ, 0 < r → r ≤ 1 →
      E v + d * r ^ 3 ≤ E (fun z => v z + (ball q r).indicator (fun _ => (1 : ℝ)) z)) :
    ∃ k : ℕ, let r := ((k : ℝ) + 1)⁻¹
             ∀ a : Fin 3 → ℤ,
               let q : E3 := WithLp.toLp 2 (fun i => (a i : ℝ) * (r / 2))
               ‖q‖ ≤ (m : ℝ) → E v + (b : ℝ) * r ^ 5 <
                 E (fun z => v z + (ball q r).indicator (fun _ => (1 : ℝ)) z) := by
  obtain ⟨d, hd, bound⟩ := h
  obtain ⟨k, hk⟩ := exists_nat_gt ((b : ℝ) / d)
  refine ⟨k, ?_⟩
  intro r a q hq
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have hbr : (b : ℝ) * r < d := by
    unfold r
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hd).1 hk]
  have hs : (b : ℝ) * r ^ 2 < d := by
    rw [sq, ← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) hr').trans_lt hbr
  refine lt_of_lt_of_le (add_lt_add_right ?_ _) (bound q hq r hr hr')
  calc
    _ = ((b : ℝ) * r ^ 2) * r ^ 3 := by ring
    _ < _ := mul_lt_mul_of_pos_right hs (pow_pos hr _)

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_molecular_ground_state_density_strictly_positive.main := by
  intro hform hreg htest M Z R n hM hZ hR hn ψ hψ hc y
  by_contra h
  let v := fun x => -∑ k, (Z k : ℝ) / dist x (R k)
  have hv := hform M Z R n hM hZ hR hn
  obtain ⟨B, cheap⟩ := nodal_bound v ψ hψ.1 hc (hv ψ hψ.1) y h
    (hreg M Z R n hM hZ hR hn ψ hψ hc y)
  obtain ⟨m, hm⟩ := exists_nat_gt (‖y‖ + 1)
  obtain ⟨b, hb⟩ := exists_nat_gt B
  obtain ⟨k, test⟩ := htest M Z R n hM hZ hR hn m b
  let r := ((k : ℝ) + 1)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  obtain ⟨a, ha⟩ := grid_cover y r hr
  let q : E3 := WithLp.toLp 2 (fun i => (a i : ℝ) * (r / 2))
  have hq : ‖q‖ ≤ (m : ℝ) := by
    have ht := dist_triangle q y 0
    rw [dist_zero_right, dist_zero_right] at ht
    change dist q y < r at ha
    linarith
  let w := fun z => v z + (ball q r).indicator (fun _ => (1 : ℝ)) z
  let E := fun u : E3 → ℝ => sInf {e : ℝ | ∃ φ :
    (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ, Admissible φ ∧ e = energy u φ}
  have lower : E v + (b : ℝ) * r ^ 5 < E w := test a hq
  have upper : E w - E v ≤ energy w ψ - energy v ψ := inf_probe v ψ hψ hv q r
  have cost : energy w ψ ≤ energy v ψ + B * r ^ 5 := cheap q r hr hr' ha
  linarith only [lower, upper, cost, mul_lt_mul_of_pos_right hb (pow_pos hr 5)]

end OMA.R_molecular_ground_state_density_strictly_positive_R1
