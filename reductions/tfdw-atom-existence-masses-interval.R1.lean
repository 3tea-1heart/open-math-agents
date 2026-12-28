import OMAStatements.S_tfdw_atom_existence_masses_interval

-- Reduction tfdw-atom-existence-masses-interval.R1 of If an atom can hold m electrons in Thomas-Fermi-Dirac-von Weizsäcker theory, can it hold every smaller number?
-- Credit: @Katsurado
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_tfdw_atom_existence_masses_interval_R1

open OMA.S_tfdw_atom_existence_masses_interval MeasureTheory Filter Topology
open Metric

/-!
For a radius sequence R, the n-th probe charges one unit for each of
the first n balls missed by a unit of mass. Q is the excess of the
penalized infimum over the unperturbed infimum, in units of 1/(n+1).

A minimizer allows a sparse choice of radii with summable tails.
Conversely, a uniform bound on Q along arbitrarily large depths forces
a minimizing sequence to retain its mass. The last input H3 compares
these scalar responses for two masses at the same radii. It remains
a separate conjecture, even for the atomic potential.
-/

/-- One fixed exponent of the Sobolev embedding in dimension three. -/
def H1 : Prop :=
  ∀ u : E3 → ℝ, Admissible u → Integrable (fun x => (u x ^ 2) ^ (5 / 3 : ℝ))

/-- Local compactness on a bounded kinetic sublevel and weak lower
    semicontinuity of the Dirichlet form. The limit may have smaller
    mass. There is no potential or interaction in this step. -/
def H2 : Prop :=
  ∀ (m : ℝ), 0 < m → ∀ (u : ℕ → E3 → ℝ) (K : ℝ), (∀ j, Admissible (u j) ∧
      (∫ x, u j x ^ 2) = m ∧ dirichlet (fun x => (u j x : ℂ)) ≤ K) →
      ∃ (v : E3 → ℝ) (s : ℕ → ℕ), Admissible v ∧ StrictMono s ∧
        (∀ i : ℕ, Tendsto (fun j => ∫ x in ball (0 : E3) (i : ℝ), u (s j) x ^ 2)
          atTop (𝓝 (∫ x in ball (0 : E3) (i : ℝ), v x ^ 2))) ∧
        (∀ᵐ x, Tendsto (fun j => u (s j) x) atTop (𝓝 (v x))) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
          dirichlet (fun x => (v x : ℂ)) - ε < dirichlet (fun x => (u (s j) x : ℂ))

/-- Comparison of two scalar energy responses along arbitrarily large
    depths. Each probe is a finite sum of bounded radial steps. After
    division by n+1 the added potential has height at most one. -/
def H3 : Prop :=
  ∀ Z t d m M : ℝ, 0 < Z → 0 < t → 0 < d → 0 < m → m < M →
    ∀ R : ℕ → ℕ, StrictMono R →
    let I := fun a : ℝ => sInf {e : ℝ | ∃ u, Admissible u ∧
      (∫ x, u x ^ 2) = a ∧ e = tfdw Z t d u}
    let Q := fun (a : ℝ) (n : ℕ) => sInf {e : ℝ | ∃ u, Admissible u ∧
      (∫ x, u x ^ 2) = a ∧ e = ((n : ℝ) + 1) * (tfdw Z t d u - I a) +
        ∑ i ∈ Finset.range n, (a - ∫ x in ball (0 : E3) (R i : ℝ), u x ^ 2)}
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℕ, ∃ n : ℕ, b ≤ n ∧ Q m n ≤ C * (1 + Q M n)

/-- Set aside half the Thomas-Fermi term for the singular potential. -/
lemma free_floor (t d p : ℝ) (ht : 0 < t) (hp : 0 ≤ p) :
    -(d ^ 2 / (2 * t)) * p ≤ t / 2 * p ^ (5 / 3 : ℝ) - d * p ^ (4 / 3 : ℝ) := by
  let a := p ^ (1 / 3 : ℝ)
  have h5 : p ^ (5 / 3 : ℝ) = p * a ^ 2 := by
    unfold a
    rw [← Real.rpow_mul_natCast hp, show (5 / 3 : ℝ) = 1 + 1 / 3 * (↑(2 : ℕ) : ℝ) by norm_num,
      Real.rpow_add_of_nonneg hp (by norm_num) (by norm_num), Real.rpow_one]
  have h4 : p ^ (4 / 3 : ℝ) = p * a := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add_of_nonneg hp
      (by norm_num) (by norm_num), Real.rpow_one]
  rw [h5, h4]
  field_simp
  nlinarith only [mul_nonneg hp (sq_nonneg (t * a - d))]

/-- Either the local kinetic density absorbs the attraction or the
    density lies below the explicit crossover value. -/
lemma nuclear_core (Z t x p : ℝ) (hZ : 0 < Z) (ht : 0 < t) (hx : 0 < x) (hp : 0 ≤ p) :
    Z / x * p ≤ t / 2 * p ^ (5 / 3 : ℝ) +
      Z * (2 * Z / t) ^ (3 / 2 : ℝ) * x ^ (-(5 / 2 : ℝ)) := by
  rcases le_total (Z / x) (t / 2 * p ^ (2 / 3 : ℝ)) with h | h
  · have h5 : p ^ (5 / 3 : ℝ) = p ^ (2 / 3 : ℝ) * p := by
      rw [show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num,
        Real.rpow_add_of_nonneg hp (by norm_num) (by norm_num), Real.rpow_one]
    rw [h5, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h hp).trans (le_add_of_nonneg_right (by positivity))
  · have hl : p ^ (2 / 3 : ℝ) ≤ (2 * Z / t) / x := by
      field_simp at h ⊢
      linarith
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg hp _) hl (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [← Real.rpow_mul hp, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one,
      Real.div_rpow (by positivity) hx.le] at hh
    refine le_add_of_nonneg_of_le (by positivity) ((mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ Z / x)).trans_eq ?_)
    rw [Real.rpow_neg hx.le, show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num,
      Real.rpow_add hx, Real.rpow_one]
    ring

lemma kernel_integrable :
    Integrable ((ball (0 : E3) 1).indicator (fun x => ‖x‖ ^ (-(5 / 2 : ℝ)))) := by
  apply (integrable_indicator_iff measurableSet_ball).2
  refine integrableOn_ball_of_norm_le_rpow (C := (1 : ℝ)) (α := (5 / 2 : ℝ))
    (by simp [E3]) (by norm_num [E3]) ?_ ?_
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]
  · exact Measurable.aestronglyMeasurable (by fun_prop)

lemma mass_integrable {u : E3 → ℝ} (hu : Admissible u) :
    Integrable (fun x => u x ^ 2) := by
  have h := hu.2.1
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h

lemma mass_rescale (u : E3 → ℝ) (hu : Admissible u) (a : ℝ) (ha : 0 ≤ a) :
    Admissible (fun x => a * u x) := by
  obtain ⟨hn, hm, g, hg, hw⟩ := hu
  refine ⟨fun x => mul_nonneg ha (hn x), ?_, fun i x => (a : ℂ) * g i x,
    fun i => (hg i).const_mul _, ?_⟩
  · simpa only [Complex.ofReal_mul] using hm.const_mul (a : ℂ)
  · intro φ hφ hs i
    simp only [Complex.ofReal_mul, mul_assoc, integral_const_mul]
    rw [hw φ hφ hs i, mul_neg]

lemma mass_nonempty {u : E3 → ℝ} (hu : Admissible u)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M) (hmu : (∫ x, u x ^ 2) = M) :
    ∃ v, Admissible v ∧ (∫ x, v x ^ 2) = m := by
  refine ⟨_, mass_rescale u hu (Real.sqrt (m / M)) (Real.sqrt_nonneg _), ?_⟩
  simp_rw [mul_pow, Real.sq_sqrt (div_nonneg hm.le hM.le)]
  rw [integral_const_mul, hmu, div_mul_cancel₀ _ hM.ne']

lemma mass_balls {u : E3 → ℝ} (hu : Admissible u) :
    Tendsto (fun i : ℕ => ∫ x in ball (0 : E3) (i : ℝ), u x ^ 2)
      atTop (𝓝 (∫ x, u x ^ 2)) := by
  have hm : Monotone (fun i : ℕ => ball (0 : E3) (i : ℝ)) :=
    fun _ _ h => ball_subset_ball (Nat.cast_le.mpr h)
  simpa only [iUnion_ball_nat, Measure.restrict_univ] using
    tendsto_setIntegral_of_monotone (fun _ => measurableSet_ball) hm
      (mass_integrable hu).integrableOn

lemma mass_in_ball {u : E3 → ℝ} (hu : Admissible u) (r : ℕ) :
    (∫ x in ball (0 : E3) (r : ℝ), u x ^ 2) ≤ ∫ x, u x ^ 2 :=
  setIntegral_le_integral (mass_integrable hu) (Eventually.of_forall fun _ => sq_nonneg _)

lemma pointwise_floor (Z t d p : ℝ) (x : E3) (hZ : 0 < Z) (ht : 0 < t) (hp : 0 ≤ p) :
    (-(d ^ 2 / (2 * t) + Z)) * p +
      (-(Z * (2 * Z / t) ^ (3 / 2 : ℝ))) *
        (ball (0 : E3) 1).indicator (fun z => ‖z‖ ^ (-(5 / 2 : ℝ))) x ≤
      t * p ^ (5 / 3 : ℝ) - d * p ^ (4 / 3 : ℝ) - Z / ‖x‖ * p := by
  have h := free_floor t d p ht hp
  have htf : 0 ≤ t * p ^ (5 / 3 : ℝ) := by positivity
  by_cases hx : x ∈ ball (0 : E3) 1
  · rw [Set.indicator_of_mem hx]
    by_cases hz : ‖x‖ = 0
    · rw [hz, div_zero, zero_mul]
      have : 0 ≤ Z * (2 * Z / t) ^ (3 / 2 : ℝ) * (0 : ℝ) ^ (-(5 / 2 : ℝ)) := by positivity
      linarith [mul_nonneg hZ.le hp]
    · have ha := nuclear_core Z t ‖x‖ p hZ ht (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)) hp
      linarith [mul_nonneg hZ.le hp]
  · rw [Set.indicator_of_notMem hx, mul_zero]
    have hx' : 1 ≤ ‖x‖ := by simpa [mem_ball] using hx
    have ha : Z / ‖x‖ ≤ Z := div_le_self hZ.le hx'
    linarith [mul_le_mul_of_nonneg_right ha hp]


lemma signed_integrable (hf : H1) (Z t d : ℝ) (hZ : 0 < Z) (ht : 0 < t) (hd : 0 < d)
    {u : E3 → ℝ} (hu : Admissible u) :
    Integrable (fun x => t * (u x ^ 2) ^ (5 / 3 : ℝ) -
      d * (u x ^ 2) ^ (4 / 3 : ℝ) - Z / ‖x‖ * u x ^ 2) := by
  have hp := (mass_integrable hu).aemeasurable
  refine integrable_of_le_of_le ?_ ?_ ?_
    (((mass_integrable hu).const_mul (-(d ^ 2 / (2 * t) + Z))).add
      (kernel_integrable.const_mul (-(Z * (2 * Z / t) ^ (3 / 2 : ℝ)))))
    ((hf u hu).const_mul t)
  · exact (((aemeasurable_const.mul (hf u hu).aemeasurable).sub
      (aemeasurable_const.mul (hp.pow_const (4 / 3 : ℝ)))).sub
        ((aemeasurable_const.div measurable_norm.aemeasurable).mul hp)).aestronglyMeasurable
  · exact Eventually.of_forall fun x => pointwise_floor Z t d _ x hZ ht (sq_nonneg _)
  · refine Eventually.of_forall fun x => ?_
    exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))

/-- A uniform bound at fixed mass, also controlling the original weak
    gradient infimum on every energy sublevel. -/
lemma energy_floor (hf : H1) (Z t d m : ℝ) (hZ : 0 < Z) (ht : 0 < t) (hd : 0 < d) :
    ∃ B : ℝ, ∀ u, Admissible u → (∫ x, u x ^ 2) = m →
      B ≤ tfdw Z t d u ∧ dirichlet (fun x => (u x : ℂ)) + B ≤ tfdw Z t d u := by
  let a := -(d ^ 2 / (2 * t) + Z)
  let b := -(Z * (2 * Z / t) ^ (3 / 2 : ℝ))
  let w := (ball (0 : E3) 1).indicator (fun z => ‖z‖ ^ (-(5 / 2 : ℝ)))
  refine ⟨a * m + b * (∫ x, w x), ?_⟩
  intro u hu hmass
  have hk : 0 ≤ dirichlet (fun x => (u x : ℂ)) := by
    apply Real.sInf_nonneg
    rintro _ ⟨g, _, _, rfl⟩
    exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hc : 0 ≤ (1 / 2 : ℝ) * ∫ x, ∫ y, u x ^ 2 * u y ^ 2 / dist x y := by
    exact mul_nonneg (by norm_num) (integral_nonneg fun x =>
      integral_nonneg fun y => div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) dist_nonneg)
  have hi := integral_mono (((mass_integrable hu).const_mul a).add (kernel_integrable.const_mul b))
    (signed_integrable hf Z t d hZ ht hd hu) (fun x => pointwise_floor Z t d (u x ^ 2) x hZ ht (sq_nonneg _))
  simp only [Pi.add_apply] at hi
  rw [integral_add ((mass_integrable hu).const_mul a) (kernel_integrable.const_mul b),
    integral_const_mul, integral_const_mul, hmass] at hi
  unfold tfdw
  exact ⟨le_trans (le_add_of_nonneg_left hk)
    ((add_le_add le_rfl hi).trans (le_add_of_nonneg_right hc)),
    (add_le_add le_rfl hi).trans (le_add_of_nonneg_right hc)⟩

/-- Fatou for nonnegative real energies, in a form that can be added
    to the lower bound for the kinetic energy. -/
lemma fatou_lower {X : Type} [MeasurableSpace X] {μ : Measure X}
    (f : ℕ → X → ℝ) (g : X → ℝ)
    (hf : ∀ j, Integrable (f j) μ) (hg : Integrable g μ)
    (hn : ∀ j x, 0 ≤ f j x) (hp : ∀ x, 0 ≤ g x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (g x)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, (∫ x, g x ∂μ) - ε < ∫ x, f j x ∂μ := by
  by_cases h : 0 < ∫ x, g x ∂μ
  · have hi : ENNReal.ofReal (∫ x, g x ∂μ) ≤
        liminf (fun j => ∫⁻ x, ENNReal.ofReal (f j x) ∂μ) atTop := by
      rw [ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hp)]
      refine le_trans ?_ (lintegral_liminf_le'
        (fun j => (hf j).aemeasurable.ennreal_ofReal))
      apply lintegral_mono_ae
      filter_upwards [hl] with x hx
      exact (ENNReal.tendsto_ofReal hx).liminf_eq.ge
    have hh := eventually_lt_of_lt_liminf (lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff h).2 (sub_lt_self _ hε)) hi)
    filter_upwards [hh] with j hj
    rw [← ofReal_integral_eq_lintegral_ofReal (hf j) (Eventually.of_forall (hn j))] at hj
    exact lt_of_not_ge fun he => hj.not_ge (ENNReal.ofReal_le_ofReal he)
  · exact Eventually.of_forall fun j =>
      (sub_lt_self _ hε).trans_le ((not_lt.mp h).trans (integral_nonneg (hn j)))

/-- Translate the integrable singular majorant along the diagonal.
    This also justifies passing between product and iterated integrals. -/
lemma hartree_integrable (hf : H1) {u : E3 → ℝ} (hu : Admissible u) :
    Integrable (fun z : E3 × E3 => u z.1 ^ 2 * u z.2 ^ 2 / dist z.1 z.2)
      (volume.prod volume) := by
  let w := (ball (0 : E3) 1).indicator (fun x => ‖x‖ ^ (-(5 / 2 : ℝ)))
  have hm := mass_integrable hu
  have ha := hm.mul_prod (((hf u hu).const_mul 2).add hm)
  have hw := hm.mul_prod kernel_integrable
  have hb := ((measurePreserving_prod_sub volume volume).integrable_comp
    hw.aestronglyMeasurable).2 hw
  refine (ha.add hb).mono' ?_ (Eventually.of_forall fun z => ?_)
  · exact (((hm.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hm.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).div
      (measurable_fst.dist measurable_snd).aemeasurable).aestronglyMeasurable
  · have h := pointwise_floor 1 2 0 (u z.2 ^ 2) (z.2 - z.1) (by norm_num)
      (by norm_num) (sq_nonneg _)
    norm_num [one_div] at h
    have hi : u z.2 ^ 2 / dist z.1 z.2 ≤
        2 * (u z.2 ^ 2) ^ (5 / 3 : ℝ) + u z.2 ^ 2 + w (z.2 - z.1) := by
      rw [dist_comm, dist_eq_norm, div_eq_inv_mul]
      unfold w
      linarith only [h]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans_eq (mul_add _ _ _)

lemma hartree_lower (hf : H1) (u : ℕ → E3 → ℝ) (v : E3 → ℝ)
    (hu : ∀ j, Admissible (u j)) (hv : Admissible v)
    (hl : ∀ᵐ x, Tendsto (fun j => u j x) atTop (𝓝 (v x)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, (∫ x, ∫ y, v x ^ 2 * v y ^ 2 / dist x y) - ε <
      ∫ x, ∫ y, u j x ^ 2 * u j y ^ 2 / dist x y := by
  let F := fun (w : E3 → ℝ) (z : E3 × E3) => w z.1 ^ 2 * w z.2 ^ 2 / dist z.1 z.2
  have hp (w : E3 → ℝ) (z : E3 × E3) : 0 ≤ F w z := by unfold F; positivity
  have h : ∀ᵐ z ∂(volume.prod volume : Measure (E3 × E3)),
      Tendsto (fun j => F (u j) z) atTop (𝓝 (F v z)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hl,
      Measure.quasiMeasurePreserving_snd.ae hl] with z hx hy
    exact ((hx.pow 2).mul (hy.pow 2)).div_const _
  have he := fatou_lower (fun j => F (u j)) (F v) (fun j => hartree_integrable hf (hu j))
    (hartree_integrable hf hv) (fun j => hp (u j)) (hp v) h ε hε
  filter_upwards [he] with j hj
  rw [integral_prod _ (hartree_integrable hf hv), integral_prod _ (hartree_integrable hf (hu j))] at hj
  exact hj

/-- Subtract an integrable floor from each signed density before
    using Fatou. The correction cancels because the mass is retained. -/
lemma density_lower (hf : H1) (Z t d m : ℝ) (hZ : 0 < Z) (ht : 0 < t) (hd : 0 < d)
    (u : ℕ → E3 → ℝ) (v : E3 → ℝ) (hu : ∀ j, Admissible (u j)) (hv : Admissible v)
    (hm : ∀ j, (∫ x, u j x ^ 2) = m) (hv' : (∫ x, v x ^ 2) = m)
    (hl : ∀ᵐ x, Tendsto (fun j => u j x) atTop (𝓝 (v x))) (ε : ℝ) (hε : 0 < ε) :
    let F := fun (q : E3 → ℝ) (x : E3) => t * (q x ^ 2) ^ (5 / 3 : ℝ) -
      d * (q x ^ 2) ^ (4 / 3 : ℝ) - Z / ‖x‖ * q x ^ 2
    ∀ᶠ j in atTop, (∫ x, F v x) - ε < ∫ x, F (u j) x := by
  intro F
  let a := -(d ^ 2 / (2 * t) + Z)
  let b := -(Z * (2 * Z / t) ^ (3 / 2 : ℝ))
  let w := (ball (0 : E3) 1).indicator (fun z => ‖z‖ ^ (-(5 / 2 : ℝ)))
  let G := fun (q : E3 → ℝ) (x : E3) => a * q x ^ 2 + b * w x
  let P := fun (q : E3 → ℝ) (x : E3) => F q x - G q x
  have hG (q : E3 → ℝ) (hq : Admissible q) : Integrable (G q) :=
    ((mass_integrable hq).const_mul a).add (kernel_integrable.const_mul b)
  have hP (q : E3 → ℝ) (hq : Admissible q) : Integrable (P q) :=
    (signed_integrable hf Z t d hZ ht hd hq).sub (hG q hq)
  have hp (q : E3 → ℝ) (x : E3) : 0 ≤ P q x :=
    sub_nonneg.mpr (pointwise_floor Z t d _ x hZ ht (sq_nonneg _))
  have hi (q : E3 → ℝ) (hq : Admissible q) (hq' : (∫ x, q x ^ 2) = m) :
      (∫ x, P q x) = (∫ x, F q x) - (a * m + b * ∫ x, w x) := by
    unfold P
    have hF : Integrable (F q) := signed_integrable hf Z t d hZ ht hd hq
    rw [integral_sub hF (hG q hq)]
    unfold G
    rw [integral_add ((mass_integrable hq).const_mul a) (kernel_integrable.const_mul b),
      integral_const_mul, integral_const_mul, hq']
  have htend : ∀ᵐ x, Tendsto (fun j => P (u j) x) atTop (𝓝 (P v x)) := by
    filter_upwards [hl] with x hx
    have hs := hx.pow 2
    exact ((((hs.rpow_const (Or.inr (by norm_num : 0 ≤ (5 / 3 : ℝ)))).const_mul t).sub
      ((hs.rpow_const (Or.inr (by norm_num : 0 ≤ (4 / 3 : ℝ)))).const_mul d)).sub
      (hs.const_mul (Z / ‖x‖))).sub ((hs.const_mul a).add_const (b * w x))
  have he := fatou_lower (fun j => P (u j)) (P v) (fun j => hP _ (hu j)) (hP v hv)
    (fun j => hp (u j)) (hp v) htend ε hε
  filter_upwards [he] with j hj
  rw [hi v hv hv', hi _ (hu j) (hm j)] at hj
  linarith only [hj]

/-- Once the local limit has the right mass, only the Dirichlet
    lower bound is needed as input. -/
lemma energy_lower (hf : H1) (Z t d m I : ℝ) (hZ : 0 < Z) (ht : 0 < t) (hd : 0 < d)
    (u : ℕ → E3 → ℝ) (v : E3 → ℝ) (hu : ∀ j, Admissible (u j)) (hv : Admissible v)
    (hm : ∀ j, (∫ x, u j x ^ 2) = m) (hv' : (∫ x, v x ^ 2) = m)
    (hl : ∀ᵐ x, Tendsto (fun j => u j x) atTop (𝓝 (v x)))
    (hk : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      dirichlet (fun x => (v x : ℂ)) - ε < dirichlet (fun x => (u j x : ℂ)))
    (he : Tendsto (fun j => tfdw Z t d (u j)) atTop (𝓝 I)) :
    tfdw Z t d v ≤ I := by
  by_contra! h
  let ε := (tfdw Z t d v - I) / 4
  have hε : 0 < ε := div_pos (sub_pos.mpr h) (by norm_num)
  have h1 := density_lower hf Z t d m hZ ht hd u v hu hv hm hv' hl ε hε
  have h2 := hartree_lower hf u v hu hv hl ε hε
  have h3 := he.eventually (gt_mem_nhds (lt_add_of_pos_right I hε))
  obtain ⟨j, hj, hj₁, hj₂, hj₃⟩ := ((hk ε hε).and (h1.and (h2.and h3))).exists
  have heq : 4 * ε = tfdw Z t d v - I := by unfold ε; ring
  unfold tfdw at hj₃ heq
  linarith only [heq, hε, hj, hj₁, hj₂, hj₃]

/-- Select radii for one fixed state. No moment or decay rate is
    assumed. Enlarging each radius preserves the required bound. -/
lemma sparse_radii {u : E3 → ℝ} (hu : Admissible u) {M : ℝ} (hm : (∫ x, u x ^ 2) = M) :
    ∃ R : ℕ → ℕ, StrictMono R ∧ ∀ n : ℕ,
      (∑ i ∈ Finset.range n, (M - ∫ x in ball (0 : E3) (R i : ℝ), u x ^ 2)) ≤ 2 := by
  have ht := mass_balls hu
  rw [hm] at ht
  have h (i : ℕ) : ∃ a : ℕ, ∀ j ≥ a,
      M - (∫ x in ball (0 : E3) (j : ℝ), u x ^ 2) ≤ (1 / 2 : ℝ) ^ i := by
    have he : 0 < (1 / 2 : ℝ) ^ i := by positivity
    obtain ⟨a, ha⟩ := eventually_atTop.1 (ht.eventually
      (lt_mem_nhds (show M - (1 / 2 : ℝ) ^ i < M by linarith)))
    refine ⟨a, fun j hj => ?_⟩
    linarith [ha j hj]
  choose a ha using h
  let R := fun i : ℕ => i + ∑ j ∈ Finset.range (i + 1), a j
  have he (i : ℕ) : a i ≤ R i := by
    unfold R
    rw [Finset.sum_range_succ]
    omega
  have hi : StrictMono R := by
    apply strictMono_nat_of_lt_succ
    intro i
    unfold R
    rw [Finset.sum_range_succ _ (i + 1)]
    omega
  exact ⟨R, hi, fun n =>
    (Finset.sum_le_sum (fun i _ => ha i _ (he i))).trans (sum_geometric_two_le n)⟩

lemma tail_nonneg {u : E3 → ℝ} (hu : Admissible u) {m : ℝ}
    (hm : (∫ x, u x ^ 2) = m) (R : ℕ → ℕ) (i : ℕ) :
    0 ≤ m - ∫ x in ball (0 : E3) (R i : ℝ), u x ^ 2 :=
  sub_nonneg.mpr ((mass_in_ball hu _).trans_eq hm)

/-- A single bound on cumulative leakage controls every earlier
    individual tail. This is used before taking the local limit. -/
lemma tail_bound {u : E3 → ℝ} (hu : Admissible u) {m : ℝ}
    (hm : (∫ x, u x ^ 2) = m) {R : ℕ → ℕ} (hR : StrictMono R)
    {i n : ℕ} (hin : i < n) :
    ((i : ℝ) + 1) * (m - ∫ x in ball (0 : E3) (R i : ℝ), u x ^ 2) ≤
      ∑ j ∈ Finset.range n, (m - ∫ x in ball (0 : E3) (R j : ℝ), u x ^ 2) := by
  let f := fun j : ℕ => m - ∫ x in ball (0 : E3) (R j : ℝ), u x ^ 2
  calc
    _ = ∑ _j ∈ Finset.range (i + 1), f i := by simp [f, nsmul_eq_mul, mul_sub]
    _ ≤ ∑ j ∈ Finset.range (i + 1), f j := by
      refine Finset.sum_le_sum fun j hj => sub_le_sub le_rfl ?_
      have hji := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact setIntegral_mono_set (mass_integrable hu).integrableOn
        (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hx =>
          ball_subset_ball (Nat.cast_le.mpr (hR.monotone hji)) hx)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hin)
      (fun j _ _ => tail_nonneg hu hm R j)

/-- No charge is lost by a local limit of states with uniformly
    bounded cumulative penalties at depths tending to infinity. -/
lemma retained_mass {m C : ℝ} {R : ℕ → ℕ} (hR : StrictMono R)
    (u : ℕ → E3 → ℝ) (v : E3 → ℝ) (hv : Admissible v)
    (hu : ∀ j, Admissible (u j)) (hm : ∀ j, (∫ x, u j x ^ 2) = m)
    (hpen : ∀ j, (∑ i ∈ Finset.range j,
      (m - ∫ x in ball (0 : E3) (R i : ℝ), u j x ^ 2)) ≤ C)
    (s : ℕ → ℕ) (hs : StrictMono s)
    (hl : ∀ k : ℕ, Tendsto (fun j => ∫ x in ball (0 : E3) (k : ℝ), u (s j) x ^ 2)
      atTop (𝓝 (∫ x in ball (0 : E3) (k : ℝ), v x ^ 2))) :
    (∫ x, v x ^ 2) = m := by
  apply le_antisymm
  · refine le_of_tendsto (mass_balls hv) (Eventually.of_forall fun k => ?_)
    exact le_of_tendsto (hl k) (Eventually.of_forall fun j =>
      (mass_in_ball (hu (s j)) k).trans_eq (hm (s j)))
  · by_contra! h
    have hpos := sub_pos.mpr h
    obtain ⟨i, hi⟩ := exists_nat_gt (C / (m - ∫ x, v x ^ 2))
    have hb : ((i : ℝ) + 1) * (m - ∫ x in ball (0 : E3) (R i : ℝ), v x ^ 2) ≤ C := by
      have ht := (tendsto_const_nhds.sub (hl (R i)) :
        Tendsto (fun j => m - ∫ x in ball (0 : E3) (R i : ℝ), u (s j) x ^ 2)
          atTop (𝓝 (m - ∫ x in ball (0 : E3) (R i : ℝ), v x ^ 2)))
      apply le_of_tendsto (ht.const_mul ((i : ℝ) + 1))
      filter_upwards [hs.tendsto_atTop.eventually (eventually_gt_atTop i)] with j hj
      exact (tail_bound (hu _) (hm _) hR hj).trans (hpen _)
    have he := mul_le_mul_of_nonneg_left (sub_le_sub_left (mass_in_ball hv (R i)) m)
      (by positivity : 0 ≤ (i : ℝ) + 1)
    linarith only [he, hb, hpos, (div_lt_iff₀ hpos).1 hi]

/-- Select one state at each depth. A cofinal supply of bounds on the
    infima suffices. Neither a penalized minimizer nor the existence of
    a solution at this mass is required. -/
lemma select_states (E : (E3 → ℝ) → ℝ) (m I C : ℝ) (R : ℕ → ℕ)
    (hne : ∃ u, Admissible u ∧ (∫ x, u x ^ 2) = m)
    (hI : ∀ u, Admissible u → (∫ x, u x ^ 2) = m → I ≤ E u)
    (hQ : ∀ j : ℕ, ∃ n : ℕ, j ≤ n ∧
      sInf {e : ℝ | ∃ u, Admissible u ∧ (∫ x, u x ^ 2) = m ∧
        e = ((n : ℝ) + 1) * (E u - I) +
          ∑ i ∈ Finset.range n, (m - ∫ x in ball (0 : E3) (R i : ℝ), u x ^ 2)} ≤ C) :
    ∃ u : ℕ → E3 → ℝ, ∀ j : ℕ, Admissible (u j) ∧ (∫ x, u j x ^ 2) = m ∧
      E (u j) ≤ I + (C + 1) / ((j : ℝ) + 1) ∧
      (∑ i ∈ Finset.range j, (m - ∫ x in ball (0 : E3) (R i : ℝ), u j x ^ 2)) ≤ C + 1 := by
  classical
  obtain ⟨u₀, hu₀, hm₀⟩ := hne
  suffices ∀ j : ℕ, ∃ u, Admissible u ∧ (∫ x, u x ^ 2) = m ∧
      E u ≤ I + (C + 1) / ((j : ℝ) + 1) ∧
      (∑ i ∈ Finset.range j, (m - ∫ x in ball (0 : E3) (R i : ℝ), u x ^ 2)) ≤ C + 1 from
    Classical.axiomOfChoice this
  intro j
  obtain ⟨n, hn, hb⟩ := hQ j
  obtain ⟨_, ⟨u, hu, hm, rfl⟩, hcost⟩ := exists_lt_of_csInf_lt
    (by exact ⟨_, u₀, hu₀, hm₀, rfl⟩) (lt_of_le_of_lt hb (by linarith : C < C + 1))
  have h0 := sub_nonneg.mpr (hI u hu hm)
  have hn0 : 0 ≤ ((n : ℝ) + 1) * (E u - I) := mul_nonneg (by positivity) h0
  have hsum : 0 ≤ ∑ i ∈ Finset.range n,
      (m - ∫ x in ball (0 : E3) (R i : ℝ), u x ^ 2) :=
    Finset.sum_nonneg fun i _ => tail_nonneg hu hm R i
  refine ⟨u, hu, hm, ?_, ?_⟩
  · rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity), mul_comm]
    have hj : (j : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
    exact (mul_le_mul_of_nonneg_right hj h0).trans (by linarith only [hcost, hsum])
  · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
      (fun i _ _ => tail_nonneg hu hm R i)).trans ?_
    linarith only [hn0, hcost]

/-- The response bound yields a minimizer by local compactness and
    the independently proved retention of mass. -/
lemma bounded_attains (hf : H1) (hc : H2) (Z t d m I C : ℝ)
    (hZ : 0 < Z) (ht : 0 < t) (hd : 0 < d) (hm : 0 < m) (hC : 0 ≤ C)
    {R : ℕ → ℕ} (hR : StrictMono R)
    (hne : ∃ u, Admissible u ∧ (∫ x, u x ^ 2) = m)
    (hI : ∀ u, Admissible u → (∫ x, u x ^ 2) = m → I ≤ tfdw Z t d u)
    (hQ : ∀ j : ℕ, ∃ n : ℕ, j ≤ n ∧
      sInf {e : ℝ | ∃ u, Admissible u ∧ (∫ x, u x ^ 2) = m ∧
        e = ((n : ℝ) + 1) * (tfdw Z t d u - I) +
          ∑ i ∈ Finset.range n, (m - ∫ x in ball (0 : E3) (R i : ℝ), u x ^ 2)} ≤ C) :
    Attained Z t d m := by
  obtain ⟨u, hu⟩ := select_states (tfdw Z t d) m I C R hne hI hQ
  obtain ⟨B, hB⟩ := energy_floor hf Z t d m hZ ht hd
  have hk (j : ℕ) :
      dirichlet (fun x => (u j x : ℂ)) ≤ I + (C + 1) - B := by
    have hle : (C + 1) / ((j : ℝ) + 1) ≤ C + 1 :=
      div_le_self (by linarith) (by simp)
    rw [le_sub_iff_add_le]
    exact (hB _ (hu j).1 (hu j).2.1).2.trans ((hu j).2.2.1.trans (add_le_add le_rfl hle))
  have hl : Tendsto (fun j => tfdw Z t d (u j)) atTop (𝓝 I) := by
    have hz : Tendsto (fun j : ℕ => (C + 1) / ((j : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [mul_one_div, mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C + 1)
    have hh : Tendsto (fun j : ℕ => I + (C + 1) / ((j : ℝ) + 1)) atTop (𝓝 I) := by
      simpa only [add_zero] using hz.const_add I
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun j => hI _ (hu j).1 (hu j).2.1) (fun j => (hu j).2.2.1)
  obtain ⟨v, s, hv, hs, hlocal, hae, hgrad⟩ := hc m hm u _
    (fun j => ⟨(hu j).1, (hu j).2.1, hk j⟩)
  have hmass := retained_mass hR u v hv (fun j => (hu j).1)
    (fun j => (hu j).2.1) (fun j => (hu j).2.2.2) s hs hlocal
  have hlim := energy_lower hf Z t d m I hZ ht hd (fun j => u (s j)) v
    (fun j => (hu _).1) hv (fun j => (hu _).2.1) hmass hae hgrad (hl.comp hs.tendsto_atTop)
  exact ⟨v, hv, hmass, fun w hw hw' => hlim.trans (hI w hw hw')⟩

/-- Any actual minimizer supplies a single sequence of radii that
    controls the perturbed infima at every depth. -/
lemma response_upper (E : (E3 → ℝ) → ℝ) (M : ℝ)
    (u : E3 → ℝ) (hu : Admissible u) (hm : (∫ x, u x ^ 2) = M)
    (hmin : ∀ v, Admissible v → (∫ x, v x ^ 2) = M → E u ≤ E v) :
    let I := sInf {e : ℝ | ∃ v, Admissible v ∧ (∫ x, v x ^ 2) = M ∧ e = E v}
    ∃ R : ℕ → ℕ, StrictMono R ∧ ∀ n : ℕ,
      sInf {e : ℝ | ∃ v, Admissible v ∧ (∫ x, v x ^ 2) = M ∧
        e = ((n : ℝ) + 1) * (E v - I) +
          ∑ i ∈ Finset.range n, (M - ∫ x in ball (0 : E3) (R i : ℝ), v x ^ 2)} ≤ 2 := by
  intro I
  have hl : IsLeast {e : ℝ | ∃ v, Admissible v ∧ (∫ x, v x ^ 2) = M ∧ e = E v} (E u) := by
    refine ⟨⟨u, hu, hm, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, hvm, rfl⟩
    exact hmin v hv hvm
  obtain ⟨R, hR, hpen⟩ := sparse_radii hu hm
  refine ⟨R, hR, fun n => ?_⟩
  rw [show I = E u from hl.csInf_eq]
  refine le_trans (csInf_le ?_ (by exact ⟨u, hu, hm, rfl⟩)) ?_
  · refine ⟨0, ?_⟩
    rintro _ ⟨v, hv, hvm, rfl⟩
    exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (hmin v hv hvm)))
      (Finset.sum_nonneg fun i _ => tail_nonneg hv hvm R i)
  · simpa only [sub_self, mul_zero, zero_add] using hpen n

/-- At a feasible mass, attainment is equivalent to a cofinal bound
    on one family of penalized energy infima. This characterization
    uses only the two analytic inputs, independently of any comparison
    between masses. -/
lemma response_criterion (hf : H1) (hc : H2) (Z t d m : ℝ)
    (hZ : 0 < Z) (ht : 0 < t) (hd : 0 < d) (hm : 0 < m)
    (hne : ∃ u, Admissible u ∧ (∫ x, u x ^ 2) = m) :
    let I := sInf {e : ℝ | ∃ u, Admissible u ∧ (∫ x, u x ^ 2) = m ∧ e = tfdw Z t d u}
    Attained Z t d m ↔ ∃ (R : ℕ → ℕ) (C : ℝ), StrictMono R ∧ 0 ≤ C ∧
      ∀ j : ℕ, ∃ n : ℕ, j ≤ n ∧
        sInf {e : ℝ | ∃ u, Admissible u ∧ (∫ x, u x ^ 2) = m ∧
          e = ((n : ℝ) + 1) * (tfdw Z t d u - I) +
            ∑ i ∈ Finset.range n, (m - ∫ x in ball (0 : E3) (R i : ℝ), u x ^ 2)} ≤ C := by
  intro I
  constructor
  · rintro ⟨u, hu, hmu, hmin⟩
    obtain ⟨R, hR, hup⟩ := response_upper (tfdw Z t d) m u hu hmu hmin
    exact ⟨R, 2, hR, by norm_num, fun j => ⟨j, le_rfl, hup j⟩⟩
  · rintro ⟨R, C, hR, hC, hQ⟩
    obtain ⟨B, hB⟩ := energy_floor hf Z t d m hZ ht hd
    refine bounded_attains hf hc Z t d m I C hZ ht hd hm hC hR hne ?_ hQ
    intro v hv hmv
    refine csInf_le ⟨B, ?_⟩ ⟨v, hv, hmv, rfl⟩
    rintro _ ⟨w, hw, hmw, rfl⟩
    exact (hB w hw hmw).1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_tfdw_atom_existence_masses_interval.main := by
  intro hf hc hcmp Z t d hZ ht hd m M hm hmM hM
  rcases hmM.eq_or_lt with rfl | hlt
  · exact hM
  obtain ⟨u, hu, hmu, hmin⟩ := hM
  obtain ⟨R, hR, hup⟩ := response_upper (tfdw Z t d) M u hu hmu hmin
  obtain ⟨C, hC, cmp⟩ := hcmp Z t d m M hZ ht hd hm hlt R hR
  let I := fun a : ℝ => sInf {e : ℝ | ∃ v, Admissible v ∧
    (∫ x, v x ^ 2) = a ∧ e = tfdw Z t d v}
  let Q := fun (a : ℝ) (n : ℕ) => sInf {e : ℝ | ∃ v, Admissible v ∧
    (∫ x, v x ^ 2) = a ∧ e = ((n : ℝ) + 1) * (tfdw Z t d v - I a) +
      ∑ i ∈ Finset.range n, (a - ∫ x in ball (0 : E3) (R i : ℝ), v x ^ 2)}
  have hne := mass_nonempty hu hm (hm.trans hlt) hmu
  refine (response_criterion hf hc Z t d m hZ ht hd hm hne).2
    ⟨R, C * 3, hR, by positivity, ?_⟩
  intro j
  obtain ⟨n, hn, hcmpn⟩ := cmp j
  refine ⟨n, hn, ?_⟩
  have hb : Q M n ≤ 2 := hup n
  change Q m n ≤ C * 3
  exact (show Q m n ≤ C * (1 + Q M n) from hcmpn).trans
    (mul_le_mul_of_nonneg_left (by linarith only [hb]) hC)

end OMA.R_tfdw_atom_existence_masses_interval_R1
