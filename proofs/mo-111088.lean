import OMAStatements.S_mo_111088

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace OMA_mo_111088_Proof

open OMA.S_mo_111088

/-! ### Section 1: Reduction to (0, 0), case n = 0, continuous bounded extension, and rational path map -/

lemma exitDelay_shift_origin {n : ℕ} {Ω : Type*}
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (xbar : EuclideanSpace ℝ (Fin n))
    (tbar η : ℝ) (y : EuclideanSpace ℝ (Fin n)) (s : ℝ) (ω : Ω) :
    exitDelay W xbar tbar η (y + xbar) (s + tbar) ω =
      exitDelay W 0 0 η y s ω := by
  unfold exitDelay
  congr 1
  ext u
  simp [add_assoc, add_comm, add_left_comm]

lemma F_shift_origin {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (xbar : EuclideanSpace ℝ (Fin n))
    (tbar η : ℝ) (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    F P W xbar tbar η f p =
      F P W 0 0 η (fun q => f (q.1 + xbar, q.2 + tbar)) (p.1 - xbar, p.2 - tbar) := by
  unfold F
  have h1 : exitDelay W xbar tbar η p.1 p.2 =
      exitDelay W 0 0 η (p.1 - xbar) (p.2 - tbar) := by
    funext ω
    have := exitDelay_shift_origin W xbar tbar η (p.1 - xbar) (p.2 - tbar) ω
    simpa [sub_add_cancel] using this
  simp_rw [h1]
  congr 1
  funext ω
  congr 1
  ext i
  · change p.1.ofLp i + (W _ ω).ofLp i = (p.1.ofLp i - xbar.ofLp i) + (W _ ω).ofLp i + xbar.ofLp i
    ring
  · change p.2 + ↑(exitDelay W 0 0 η (p.1 - xbar) (p.2 - tbar) ω) =
        (p.2 - tbar) + ↑(exitDelay W 0 0 η (p.1 - xbar) (p.2 - tbar) ω) + tbar
    ring

lemma differentiableAt_zero_case {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 0)) (η : ℝ) (hη : 0 < η)
    (f : EuclideanSpace ℝ (Fin 0) × ℝ → ℝ) :
    DifferentiableAt ℝ (F P W 0 0 η f) (0, 0) := by
  have heq : F P W 0 0 η f =ᶠ[𝓝 ((0 : EuclideanSpace ℝ (Fin 0)), (0 : ℝ))]
      fun _ => f (0, η) := by
    have hmem : {p : EuclideanSpace ℝ (Fin 0) × ℝ | |p.2| < η} ∈
        𝓝 ((0 : EuclideanSpace ℝ (Fin 0)), (0 : ℝ)) := by
      have ho : IsOpen {p : EuclideanSpace ℝ (Fin 0) × ℝ | |p.2| < η} :=
        isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
      exact ho.mem_nhds (by simpa using hη)
    filter_upwards [hmem] with p hp
    have hp_lo : -η < p.2 := (abs_lt.mp hp).1
    have hp_hi : p.2 < η := (abs_lt.mp hp).2
    let d : ℝ≥0 := ⟨η - p.2, by linarith⟩
    have hdelay : ∀ ω, exitDelay W 0 0 η p.1 p.2 ω = d := by
      intro ω
      unfold exitDelay
      have hset : {s : ℝ≥0 | η ≤ Real.sqrt (‖p.1 + W s ω - 0‖ ^ 2 + (p.2 + (s : ℝ) - 0) ^ 2)} =
          Set.Ici d := by
        ext s
        have hzero : p.1 + W s ω - 0 = 0 := Subsingleton.elim _ _
        change η ≤ Real.sqrt (‖p.1 + W s ω - 0‖ ^ 2 + (p.2 + (s : ℝ) - 0) ^ 2) ↔ d ≤ s
        rw [hzero, norm_zero, zero_pow (by norm_num), zero_add, sub_zero,
          Real.sqrt_sq_eq_abs, ← NNReal.coe_le_coe]
        change η ≤ |p.2 + (s : ℝ)| ↔ η - p.2 ≤ (s : ℝ)
        constructor
        · intro h
          have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.2
          by_cases hpos : 0 ≤ p.2 + (s : ℝ)
          · rw [abs_of_nonneg hpos] at h; linarith
          · rw [abs_of_neg (lt_of_not_ge hpos)] at h; linarith
        · intro h
          have hpos : 0 ≤ p.2 + (s : ℝ) := by linarith
          rw [abs_of_nonneg hpos]
          linarith
      rw [hset, csInf_Ici]
    unfold F
    have hfun : (fun ω => f (p.1 + W (exitDelay W 0 0 η p.1 p.2 ω) ω,
        p.2 + (exitDelay W 0 0 η p.1 p.2 ω : ℝ))) = fun _ => f (0, η) := by
      funext ω
      rw [hdelay ω]
      have h0 : p.1 + W d ω = 0 := Subsingleton.elim _ _
      have h1 : p.2 + (d : ℝ) = η := by change p.2 + (η - p.2) = η; ring
      rw [h0, h1]
    rw [hfun, integral_const, probReal_univ, one_smul]
  exact (differentiableAt_const (f (0, η))).congr_of_eventuallyEq heq

/-- Euclidean space-time norm on `(EuclideanSpace ℝ (Fin n)) × ℝ`. -/
noncomputable def stNorm {n : ℕ} (p : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2)

lemma stNorm_nonneg {n : ℕ} (p : EuclideanSpace ℝ (Fin n) × ℝ) : 0 ≤ stNorm p :=
  Real.sqrt_nonneg _

lemma continuous_stNorm {n : ℕ} : Continuous (@stNorm n) := by
  unfold stNorm
  fun_prop

lemma stNorm_add_le {n : ℕ} (p q : EuclideanSpace ℝ (Fin n) × ℝ) :
    stNorm (p.1 + q.1, p.2 + q.2) ≤ stNorm p + stNorm q := by
  unfold stNorm
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  apply Real.sqrt_le_sqrt
  have h1 : ‖p.1 + q.1‖ ^ 2 ≤ (‖p.1‖ + ‖q.1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  have h2 : (p.2 + q.2) ^ 2 ≤ (|p.2| + |q.2|) ^ 2 := by
    have hab : |p.2 + q.2| ≤ |p.2| + |q.2| := abs_add_le _ _
    have hsq : |p.2 + q.2| ^ 2 ≤ (|p.2| + |q.2|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hab 2
    rwa [sq_abs] at hsq
  have hcs : ‖p.1‖ * ‖q.1‖ + |p.2| * |q.2| ≤
      Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2) * Real.sqrt (‖q.1‖ ^ 2 + q.2 ^ 2) := by
    have hsq : (‖p.1‖ * ‖q.1‖ + |p.2| * |q.2|) ^ 2 ≤
        (‖p.1‖ ^ 2 + p.2 ^ 2) * (‖q.1‖ ^ 2 + q.2 ^ 2) := by
      have : 0 ≤ (‖p.1‖ * |q.2| - |p.2| * ‖q.1‖) ^ 2 := sq_nonneg _
      nlinarith [sq_abs p.2, sq_abs q.2]
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le hsq
  have hsq1 : Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2) ^ 2 = ‖p.1‖ ^ 2 + p.2 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hsq2 : Real.sqrt (‖q.1‖ ^ 2 + q.2 ^ 2) ^ 2 = ‖q.1‖ ^ 2 + q.2 ^ 2 :=
    Real.sq_sqrt (by positivity)
  nlinarith [sq_abs p.2, sq_abs q.2]

/-- Continuous bounded extension of `f` from the sphere `{p | stNorm p = η}` to all of `E × ℝ`. -/
lemma exists_cont_bounded_ext {n : ℕ} {η : ℝ} (hη : 0 < η)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hf : ContinuousOn f {p | stNorm p = η}) :
    ∃ (ft : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (M : ℝ),
      Continuous ft ∧ 0 ≤ M ∧ (∀ p, |ft p| ≤ M) ∧ (∀ p, stNorm p = η → ft p = f p) := by
  let S : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {p | stNorm p = η}
  have hS_closed : IsClosed S := isClosed_eq continuous_stNorm continuous_const
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n) × ℝ)]
    refine ⟨η, fun p hp => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    have hsq : ‖p.1‖ ^ 2 + p.2 ^ 2 = η ^ 2 := by
      have h0 : 0 ≤ ‖p.1‖ ^ 2 + p.2 ^ 2 := by positivity
      have := congrArg (· ^ 2) hp
      simpa [stNorm, Real.sq_sqrt h0] using this
    apply max_le
    · nlinarith [norm_nonneg p.1, sq_nonneg p.2]
    · rw [Real.norm_eq_abs]
      have : |p.2| ^ 2 ≤ η ^ 2 := by nlinarith [sq_abs p.2, sq_nonneg ‖p.1‖]
      nlinarith [abs_nonneg p.2]
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  obtain ⟨M₀, hM₀⟩ := hS_compact.exists_bound_of_continuousOn hf
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hM_bound : ∀ p ∈ S, |f p| ≤ M := fun p hp =>
    (by simpa [Real.norm_eq_abs] using hM₀ p hp : |f p| ≤ M₀).trans (le_max_left _ _)
  let α : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun p => max 0 (min 1 (2 * stNorm p / η - 1))
  let proj : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ :=
    fun p => if stNorm p = 0 then (0, η) else ((η / stNorm p) • p.1, (η / stNorm p) * p.2)
  let ft : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => α p * f (proj p)
  have hα_cont : Continuous α := by
    unfold α
    have := @continuous_stNorm n
    fun_prop
  have hα_nonneg : ∀ p, 0 ≤ α p := fun p => le_max_left _ _
  have hα_le_one : ∀ p, α p ≤ 1 := fun p => max_le zero_le_one (min_le_left _ _)
  have hproj_mem : ∀ p, proj p ∈ S := by
    intro p
    show stNorm (proj p) = η
    unfold proj
    split_ifs with h0
    · simp [stNorm, Real.sqrt_sq hη.le]
    · have hr_pos : 0 < stNorm p := lt_of_le_of_ne (stNorm_nonneg p) (Ne.symm h0)
      change Real.sqrt (‖(η / stNorm p) • p.1‖ ^ 2 + ((η / stNorm p) * p.2) ^ 2) = η
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hη.le hr_pos.le)]
      have hsq : ‖p.1‖ ^ 2 + p.2 ^ 2 = (stNorm p) ^ 2 := by
        unfold stNorm; exact (Real.sq_sqrt (by positivity)).symm
      have hcalc : (η / stNorm p * ‖p.1‖) ^ 2 + (η / stNorm p * p.2) ^ 2 = η ^ 2 := by
        calc (η / stNorm p * ‖p.1‖) ^ 2 + (η / stNorm p * p.2) ^ 2
            = (η / stNorm p) ^ 2 * (‖p.1‖ ^ 2 + p.2 ^ 2) := by ring
          _ = (η / stNorm p) ^ 2 * (stNorm p) ^ 2 := by rw [hsq]
          _ = η ^ 2 := by field_simp [hr_pos.ne']
      rw [hcalc, Real.sqrt_sq hη.le]
  refine ⟨ft, M, ?_, hM_nonneg, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : stNorm p < η / 2
    · have hopen : IsOpen {q : EuclideanSpace ℝ (Fin n) × ℝ | stNorm q < η / 2} :=
        isOpen_lt continuous_stNorm continuous_const
      have hev : ft =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hp] with q hq
        have hle : 2 * stNorm q / η - 1 ≤ 0 := by
          have : 2 * stNorm q / η < 1 := by rw [div_lt_one hη]; linarith
          linarith
        have hα0 : α q = 0 := by
          simp only [α]
          exact max_eq_left ((min_le_right _ _).trans hle)
        simp [ft, hα0]
      exact continuousAt_const.congr hev.symm
    · have hr_pos : η / 3 < stNorm p := by linarith
      have hopen : IsOpen {q : EuclideanSpace ℝ (Fin n) × ℝ | η / 3 < stNorm q} :=
        isOpen_lt continuous_const continuous_stNorm
      let proj' : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ :=
        fun q => ((η / stNorm q) • q.1, (η / stNorm q) * q.2)
      have hproj'_eq : proj =ᶠ[𝓝 p] proj' := by
        filter_upwards [hopen.mem_nhds hr_pos] with q hq
        have hne : stNorm q ≠ 0 := ne_of_gt (by linarith)
        simp [proj, proj', hne]
      have hproj'_cont : ContinuousAt proj' p := by
        have hne : stNorm p ≠ 0 := ne_of_gt (by linarith)
        have hdiv : ContinuousAt (fun q => η / stNorm q) p :=
          continuousAt_const.div continuous_stNorm.continuousAt hne
        exact (hdiv.smul continuousAt_fst).prodMk (hdiv.mul continuousAt_snd)
      have hproj_cont : ContinuousAt proj p := hproj'_cont.congr hproj'_eq.symm
      have hf_proj : ContinuousAt (fun q => f (proj q)) p :=
        ((hf (proj p) (hproj_mem p)).comp hproj_cont.continuousWithinAt
          (mapsTo_univ_iff.mpr hproj_mem)).continuousAt Filter.univ_mem
      exact hα_cont.continuousAt.mul hf_proj
  · intro p
    simp only [ft, abs_mul]
    rw [abs_of_nonneg (hα_nonneg p)]
    calc α p * |f (proj p)| ≤ 1 * M :=
          mul_le_mul (hα_le_one p) (hM_bound _ (hproj_mem p)) (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  · intro p hp
    have hα1 : α p = 1 := by
      simp only [α, hp]
      have : 2 * η / η - 1 = 1 := by field_simp [hη.ne']; ring
      rw [this]; norm_num
    have hproj1 : proj p = p := by
      simp only [proj, hp, hη.ne', ↓reduceIte, div_self hη.ne', one_smul, one_mul]
    simp [ft, hα1, hproj1]

/-- For a continuous path `w` with `w 0 = 0` and any `p` with `stNorm p < η`, the exit time
achieves `stNorm = η` exactly. -/
lemma exitDelay_hits_sphere {n : ℕ} {Ω : Type*}
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) {η : ℝ} (hη : 0 < η)
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : stNorm p < η)
    {ω : Ω} (h0 : W 0 ω = 0) (hcont : Continuous (W · ω)) :
    stNorm (p.1 + W (exitDelay W 0 0 η p.1 p.2 ω) ω,
            p.2 + (exitDelay W 0 0 η p.1 p.2 ω : ℝ)) = η := by
  let g : ℝ≥0 → ℝ := fun s => stNorm (p.1 + W s ω, p.2 + (s : ℝ))
  let A : Set ℝ≥0 := {s : ℝ≥0 | η ≤ g s}
  have hg_cont : Continuous g := by
    unfold g
    exact continuous_stNorm.comp
      ((continuous_const.add hcont).prodMk (continuous_const.add NNReal.continuous_coe))
  have hA_closed : IsClosed A := isClosed_le continuous_const hg_cont
  have hA_ne : A.Nonempty := by
    let t₀ : ℝ≥0 := ⟨η + |p.2|, by positivity⟩
    refine ⟨t₀, ?_⟩
    show η ≤ Real.sqrt (‖p.1 + W t₀ ω‖ ^ 2 + (p.2 + (η + |p.2|)) ^ 2)
    have h1 : η ≤ p.2 + (η + |p.2|) := by linarith [neg_abs_le p.2]
    have hsq : η ^ 2 ≤ (p.2 + (η + |p.2|)) ^ 2 := by nlinarith
    calc η = Real.sqrt (η ^ 2) := (Real.sqrt_sq hη.le).symm
      _ ≤ Real.sqrt (‖p.1 + W t₀ ω‖ ^ 2 + (p.2 + (η + |p.2|)) ^ 2) := by
        apply Real.sqrt_le_sqrt
        linarith [sq_nonneg ‖p.1 + W t₀ ω‖]
  have hτ_eq : exitDelay W 0 0 η p.1 p.2 ω = sInf A := by
    unfold exitDelay A g stNorm; simp
  rw [hτ_eq]
  have hmem : sInf A ∈ A := hA_closed.csInf_mem hA_ne (OrderBot.bddBelow A)
  have hge : η ≤ g (sInf A) := hmem
  by_contra hne
  have hgt : η < g (sInf A) := lt_of_le_of_ne hge (Ne.symm hne)
  have hg0 : g 0 < η := by simpa [g, h0] using hp
  have hivt : η ∈ Set.Icc (g 0) (g (sInf A)) := ⟨hg0.le, hge⟩
  obtain ⟨s, hsIcc, hgs⟩ := intermediate_value_Icc bot_le hg_cont.continuousOn hivt
  have hsA : s ∈ A := by show η ≤ g s; linarith
  have hle : sInf A ≤ s := csInf_le (OrderBot.bddBelow A) hsA
  have hseq : s = sInf A := le_antisymm hsIcc.2 hle
  rw [hseq] at hgs
  linarith

/-- Rational-path deterministic hitting time on `(Fin n → ℝ) × ℝ` × `(Fin n → ℚ≥0 → ℝ)`. -/
noncomputable def toEucl {n : ℕ} (x : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 x

lemma continuous_toEucl {n : ℕ} : Continuous (@toEucl n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous

lemma measurable_toEucl {n : ℕ} : Measurable (@toEucl n) :=
  continuous_toEucl.measurable

noncomputable def coordStNorm {n : ℕ} (p : (Fin n → ℝ) × ℝ) : ℝ :=
  stNorm (toEucl p.1, p.2)

noncomputable def ratExitSet {n : ℕ} (η : ℝ) (p : (Fin n → ℝ) × ℝ)
    (u : Fin n → ℚ≥0 → ℝ) : Set ℝ≥0 :=
  {t : ℝ≥0 | ∀ m : ℕ, ∃ q : ℚ≥0,
    (q : ℝ) ≤ (t : ℝ) + 1 / ((m : ℝ) + 1) ∧
    η - 1 / ((m : ℝ) + 1) < coordStNorm (fun i => p.1 i + u i q, p.2 + (q : ℝ))}

noncomputable def ratExitTime {n : ℕ} (η : ℝ) (p : (Fin n → ℝ) × ℝ)
    (u : Fin n → ℚ≥0 → ℝ) : ℝ≥0 :=
  sInf (ratExitSet η p u)

lemma ratExitSet_nonempty {n : ℕ} (η : ℝ) (p : (Fin n → ℝ) × ℝ) (u : Fin n → ℚ≥0 → ℝ) :
    (ratExitSet η p u).Nonempty := by
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt (max 0 (η + |p.2|))
  refine ⟨(q₀ : ℝ≥0), fun m => ⟨(q₀ : ℚ≥0), ?_, ?_⟩⟩
  · simp only [NNRat.cast_natCast, NNReal.coe_natCast]
    have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  · simp only [NNRat.cast_natCast]
    have h1 : η ≤ p.2 + (q₀ : ℝ) := by
      have : η + |p.2| < (q₀ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq₀
      linarith [neg_abs_le p.2]
    have h2 : η ≤ coordStNorm (fun i => p.1 i + u i q₀, p.2 + (q₀ : ℝ)) := by
      unfold coordStNorm stNorm
      by_cases hη0 : 0 ≤ η
      · have hsq : η ^ 2 ≤ (p.2 + (q₀ : ℝ)) ^ 2 := by nlinarith
        calc η = Real.sqrt (η ^ 2) := (Real.sqrt_sq hη0).symm
          _ ≤ Real.sqrt (‖toEucl (fun i => p.1 i + u i q₀)‖ ^ 2 + (p.2 + (q₀ : ℝ)) ^ 2) := by
            apply Real.sqrt_le_sqrt
            linarith [sq_nonneg ‖toEucl (fun i => p.1 i + u i q₀)‖]
      · exact (le_of_lt (not_le.mp hη0)).trans (Real.sqrt_nonneg _)
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith

lemma ratExitTime_le_iff {n : ℕ} (η : ℝ) (p : (Fin n → ℝ) × ℝ)
    (u : Fin n → ℚ≥0 → ℝ) (t : ℝ≥0) :
    ratExitTime η p u ≤ t ↔ t ∈ ratExitSet η p u := by
  constructor
  · intro hle m
    have hne := ratExitSet_nonempty η p u
    have hpos : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1)) := by positivity
    have hlt : (ratExitTime η p u : ℝ) < (t : ℝ) + 1 / (2 * ((m : ℝ) + 1)) := by
      have : (ratExitTime η p u : ℝ) ≤ (t : ℝ) := hle
      linarith
    have hlt_nn : ratExitTime η p u < t + ⟨1 / (2 * ((m : ℝ) + 1)), hpos.le⟩ := by
      exact_mod_cast hlt
    obtain ⟨t', ht'mem, ht'lt⟩ := exists_lt_of_csInf_lt hne hlt_nn
    obtain ⟨q, hq1, hq2⟩ := ht'mem (2 * m + 1)
    have hcast : ((2 * m + 1 : ℕ) : ℝ) + 1 = 2 * ((m : ℝ) + 1) := by push_cast; ring
    rw [hcast] at hq1 hq2
    refine ⟨q, ?_, ?_⟩
    · have ht'r : (t' : ℝ) < (t : ℝ) + 1 / (2 * ((m : ℝ) + 1)) := by exact_mod_cast ht'lt
      have hhalf : 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
        field_simp; ring
      linarith
    · have hle1 : 1 / (2 * ((m : ℝ) + 1)) ≤ 1 / ((m : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      linarith
  · intro ht
    exact csInf_le (OrderBot.bddBelow _) ht

lemma measurable_ratExitTime {n : ℕ} (η : ℝ) :
    Measurable (fun x : ((Fin n → ℝ) × ℝ) × (Fin n → ℚ≥0 → ℝ) => ratExitTime η x.1 x.2) := by
  refine measurable_of_Iic fun t => ?_
  have hpre : (fun x : ((Fin n → ℝ) × ℝ) × (Fin n → ℚ≥0 → ℝ) => ratExitTime η x.1 x.2) ⁻¹'
      Set.Iic t =
      ⋂ m : ℕ, ⋃ q : ℚ≥0, ⋃ (_ : (q : ℝ) ≤ (t : ℝ) + 1 / ((m : ℝ) + 1)),
        {x : ((Fin n → ℝ) × ℝ) × (Fin n → ℚ≥0 → ℝ) |
          η - 1 / ((m : ℝ) + 1) < coordStNorm (fun i => x.1.1 i + x.2 i q, x.1.2 + (q : ℝ))} := by
    ext x
    simp [ratExitTime_le_iff, ratExitSet]
  rw [hpre]
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => ?_
  have hm : Measurable (fun x : ((Fin n → ℝ) × ℝ) × (Fin n → ℚ≥0 → ℝ) =>
      coordStNorm (fun i => x.1.1 i + x.2 i q, x.1.2 + (q : ℝ))) := by
    unfold coordStNorm
    refine continuous_stNorm.measurable.comp (Measurable.prodMk ?_ ?_)
    · refine measurable_toEucl.comp (measurable_pi_lambda _ fun i => ?_)
      exact ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).add
        ((measurable_pi_apply q).comp ((measurable_pi_apply i).comp measurable_snd))
    · exact (measurable_snd.comp measurable_fst).add measurable_const
  exact measurableSet_lt measurable_const hm

lemma ratExitTime_eq_exitDelay {n : ℕ} {Ω : Type*}
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (p : (Fin n → ℝ) × ℝ) {ω : Ω} (hcont : Continuous (W · ω)) :
    ratExitTime η p (fun i q => W (q : ℝ≥0) ω i) =
      exitDelay W 0 0 η (toEucl p.1) p.2 ω := by
  let g : ℝ≥0 → ℝ := fun s => stNorm (toEucl p.1 + W s ω, p.2 + (s : ℝ))
  have hg_cont : Continuous g := by
    unfold g
    exact continuous_stNorm.comp
      ((continuous_const.add hcont).prodMk (continuous_const.add NNReal.continuous_coe))
  have hg_rat : ∀ q : ℚ≥0, coordStNorm (fun i => p.1 i + W (q : ℝ≥0) ω i, p.2 + (q : ℝ)) =
      g (q : ℝ≥0) := by
    intro q
    unfold coordStNorm g
    have heq : toEucl (fun i => p.1 i + W (q : ℝ≥0) ω i) = toEucl p.1 + W (q : ℝ≥0) ω := by
      ext i; simp [toEucl]
    rw [heq]
    have hq : ((q : ℝ≥0) : ℝ) = (q : ℝ) := by norm_cast
    rw [hq]
  have hdelay : exitDelay W 0 0 η (toEucl p.1) p.2 ω = sInf {s : ℝ≥0 | η ≤ g s} := by
    unfold exitDelay g stNorm; simp
  rw [hdelay]
  have hA_closed : IsClosed {s : ℝ≥0 | η ≤ g s} := isClosed_le continuous_const hg_cont
  have hA_ne : {s : ℝ≥0 | η ≤ g s}.Nonempty := by
    let t₀ : ℝ≥0 := ⟨max 0 η + |p.2|, by positivity⟩
    refine ⟨t₀, ?_⟩
    show η ≤ Real.sqrt (‖toEucl p.1 + W t₀ ω‖ ^ 2 + (p.2 + (max 0 η + |p.2|)) ^ 2)
    by_cases hη0 : 0 ≤ η
    · have h1 : η ≤ p.2 + (max 0 η + |p.2|) := by linarith [le_max_right (0 : ℝ) η, neg_abs_le p.2]
      have hsq : η ^ 2 ≤ (p.2 + (max 0 η + |p.2|)) ^ 2 := by nlinarith
      calc η = Real.sqrt (η ^ 2) := (Real.sqrt_sq hη0).symm
        _ ≤ Real.sqrt (‖toEucl p.1 + W t₀ ω‖ ^ 2 + (p.2 + (max 0 η + |p.2|)) ^ 2) := by
          apply Real.sqrt_le_sqrt; linarith [sq_nonneg ‖toEucl p.1 + W t₀ ω‖]
    · exact (le_of_lt (not_le.mp hη0)).trans (Real.sqrt_nonneg _)
  apply le_antisymm
  · rw [ratExitTime_le_iff]
    intro m
    let τ : ℝ≥0 := sInf {s : ℝ≥0 | η ≤ g s}
    have hτ_ge : η ≤ g τ := hA_closed.csInf_mem hA_ne (OrderBot.bddBelow _)
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hnhds : {s : ℝ≥0 | η - 1 / ((m : ℝ) + 1) < g s} ∈ 𝓝 τ :=
      (isOpen_lt continuous_const hg_cont).mem_nhds (show η - 1 / ((m : ℝ) + 1) < g τ by linarith)
    rw [Metric.mem_nhds_iff] at hnhds
    obtain ⟨ε, hε, hball⟩ := hnhds
    let δ : ℝ := min ε (1 / ((m : ℝ) + 1))
    have hδ : 0 < δ := lt_min hε hm
    obtain ⟨q₀, hq₀_lo, hq₀_hi⟩ := exists_rat_btwn (show (τ : ℝ) < (τ : ℝ) + δ by linarith)
    have hq₀_nonneg : (0 : ℚ) ≤ q₀ := by
      have : (0 : ℝ) ≤ (q₀ : ℝ) := (τ.2).trans hq₀_lo.le
      exact_mod_cast this
    let q : ℚ≥0 := ⟨q₀, hq₀_nonneg⟩
    have hq_cast : (q : ℝ) = (q₀ : ℝ) := rfl
    refine ⟨q, ?_, ?_⟩
    · have : δ ≤ 1 / ((m : ℝ) + 1) := min_le_right _ _
      rw [hq_cast]; linarith
    · rw [hg_rat q]
      apply hball
      rw [Metric.mem_ball, NNReal.dist_eq]
      have hdist : |(q : ℝ) - (τ : ℝ)| < ε := by
        rw [hq_cast, abs_of_pos (by linarith)]
        have : δ ≤ ε := min_le_left _ _
        linarith
      exact hdist
  · let τ : ℝ≥0 := ratExitTime η p (fun i q => W (q : ℝ≥0) ω i)
    have hτ : τ ∈ ratExitSet η p (fun i q => W (q : ℝ≥0) ω i) :=
      (ratExitTime_le_iff η p _ τ).mp le_rfl
    have hseq : ∀ m : ℕ, ∃ q : ℚ≥0,
        (q : ℝ) ≤ (τ : ℝ) + 1 / ((m : ℝ) + 1) ∧ η - 1 / ((m : ℝ) + 1) < g (q : ℝ≥0) := by
      intro m
      obtain ⟨q, h1, h2⟩ := hτ m
      exact ⟨q, h1, by rwa [← hg_rat q]⟩
    choose q hq1 hq2 using hseq
    have hcomp : IsCompact (Set.Icc (0 : ℝ≥0) (τ + 1)) := isCompact_Icc
    have hmem_Icc : ∀ m : ℕ, ((q m : ℚ≥0) : ℝ≥0) ∈ Set.Icc (0 : ℝ≥0) (τ + 1) := by
      intro m
      refine ⟨bot_le, ?_⟩
      change ((q m : ℚ≥0) : ℝ) ≤ (τ : ℝ) + 1
      have : 1 / ((m : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith [hq1 m]
    obtain ⟨s, hsIcc, φ, hφmono, hφtend⟩ := hcomp.tendsto_subseq hmem_Icc
    have hs_le : s ≤ τ := by
      have h1 : Tendsto (fun k => ((q (φ k) : ℚ≥0) : ℝ)) atTop (𝓝 (s : ℝ)) :=
        (NNReal.continuous_coe.tendsto s).comp hφtend
      have h2 : Tendsto (fun k => (τ : ℝ) + 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 ((τ : ℝ) + 0)) := by
        refine tendsto_const_nhds.add ?_
        have hnat : Tendsto (fun k => ((φ k : ℕ) : ℝ) + 1) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp hφmono.tendsto_atTop).atTop_add tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop hnat
      rw [add_zero] at h2
      have hle_r : (s : ℝ) ≤ (τ : ℝ) := le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k => hq1 (φ k))
      exact_mod_cast hle_r
    have hs_ge : η ≤ g s := by
      have hg_tend : Tendsto (fun k => g ((q (φ k) : ℚ≥0) : ℝ≥0)) atTop (𝓝 (g s)) :=
        (hg_cont.tendsto s).comp hφtend
      have hlo_tend : Tendsto (fun k => η - 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 (η - 0)) := by
        refine tendsto_const_nhds.sub ?_
        have hnat : Tendsto (fun k => ((φ k : ℕ) : ℝ) + 1) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp hφmono.tendsto_atTop).atTop_add tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop hnat
      rw [sub_zero] at hlo_tend
      exact le_of_tendsto_of_tendsto hlo_tend hg_tend (Eventually.of_forall fun k => (hq2 (φ k)).le)
    exact (csInf_le (OrderBot.bddBelow {s : ℝ≥0 | η ≤ g s})
      (show s ∈ {t : ℝ≥0 | η ≤ g t} from hs_ge)).trans hs_le

/-- Integer index `⌊(k+1) * t⌋` for rational dyadic-like approximation. -/
noncomputable def approxIdx (k : ℕ) (t : ℝ≥0) : ℕ :=
  Nat.floor (((k : ℝ) + 1) * (t : ℝ))

def idxToRat (k m : ℕ) : ℚ≥0 :=
  (m : ℚ≥0) / ((k + 1 : ℕ) : ℚ≥0)

noncomputable def approxRat (k : ℕ) (t : ℝ≥0) : ℚ≥0 :=
  idxToRat k (approxIdx k t)

lemma measurable_approxIdx (k : ℕ) : Measurable (approxIdx k) := by
  unfold approxIdx
  exact Measurable.nat_floor (measurable_const.mul NNReal.continuous_coe.measurable)

lemma tendsto_approxRat (t : ℝ≥0) :
    Tendsto (fun k : ℕ => ((approxRat k t : ℚ≥0) : ℝ≥0)) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  have hbound : ∀ k : ℕ, |(((approxRat k t : ℚ≥0) : ℝ≥0) : ℝ) - (t : ℝ)| ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hval : (((approxRat k t : ℚ≥0) : ℝ≥0) : ℝ) =
        (Nat.floor (((k : ℝ) + 1) * (t : ℝ)) : ℝ) / ((k : ℝ) + 1) := by
      unfold approxRat idxToRat approxIdx
      push_cast
      rfl
    rw [hval]
    have hlo : (Nat.floor (((k : ℝ) + 1) * (t : ℝ)) : ℝ) ≤ ((k : ℝ) + 1) * (t : ℝ) :=
      Nat.floor_le (by positivity)
    have hhi : ((k : ℝ) + 1) * (t : ℝ) < (Nat.floor (((k : ℝ) + 1) * (t : ℝ)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hk]
      have hmul : (-(1 / ((k : ℝ) + 1)) + (t : ℝ)) * ((k : ℝ) + 1) =
          ((k : ℝ) + 1) * (t : ℝ) - 1 := by field_simp [hk.ne']; ring
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hk]
      have hmul : (1 / ((k : ℝ) + 1) + (t : ℝ)) * ((k : ℝ) + 1) =
          1 + ((k : ℝ) + 1) * (t : ℝ) := by field_simp [hk.ne']
      linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq]
  have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hk 1
  exact (hbound k).trans_lt (h1.trans_lt hN)

/-- Jointly measurable rational-path exit value matching `ft(x + W τ, t + τ)` on continuous paths. -/
noncomputable def ratExitVal {n : ℕ} (η M : ℝ)
    (ft : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (p : (Fin n → ℝ) × ℝ) (u : Fin n → ℚ≥0 → ℝ) : ℝ :=
  (Filter.limsup (fun k : ℕ =>
    ENNReal.ofReal (ft (toEucl (fun i => p.1 i + u i (approxRat k (ratExitTime η p u))),
      p.2 + ((approxRat k (ratExitTime η p u) : ℚ≥0) : ℝ)) + M)) atTop).toReal - M

lemma measurable_ratExitVal {n : ℕ} (η M : ℝ)
    {ft : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hft : Continuous ft) :
    Measurable (fun x : ((Fin n → ℝ) × ℝ) × (Fin n → ℚ≥0 → ℝ) => ratExitVal η M ft x.1 x.2) := by
  unfold ratExitVal
  refine (ENNReal.measurable_toReal.comp (Measurable.limsup fun k => ?_)).sub measurable_const
  refine ENNReal.measurable_ofReal.comp ((hft.measurable.comp (Measurable.prodMk ?_ ?_)).add measurable_const)
  · refine measurable_toEucl.comp (measurable_pi_lambda _ fun i => ?_)
    have hm : Measurable (fun x : ((Fin n → ℝ) × ℝ) × (Fin n → ℚ≥0 → ℝ) =>
        approxIdx k (ratExitTime η x.1 x.2)) :=
      (measurable_approxIdx k).comp (measurable_ratExitTime η)
    have heval : Measurable (fun x : ((Fin n → ℝ) × ℝ) × (Fin n → ℚ≥0 → ℝ) =>
        x.2 i (idxToRat k (approxIdx k (ratExitTime η x.1 x.2)))) := by
      have hpair : Measurable (fun y : ℕ × (ℚ≥0 → ℝ) => y.2 (idxToRat k y.1)) :=
        measurable_from_prod_countable_right fun m => measurable_pi_apply (idxToRat k m)
      exact hpair.comp (hm.prodMk ((measurable_pi_apply i).comp measurable_snd))
    exact ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).add heval
  · have hm : Measurable (fun x : ((Fin n → ℝ) × ℝ) × (Fin n → ℚ≥0 → ℝ) =>
        ((idxToRat k (approxIdx k (ratExitTime η x.1 x.2)) : ℚ≥0) : ℝ)) :=
      (measurable_of_countable (fun m : ℕ => ((idxToRat k m : ℚ≥0) : ℝ))).comp
        ((measurable_approxIdx k).comp (measurable_ratExitTime η))
    exact (measurable_snd.comp measurable_fst).add hm

lemma ratExitVal_bound {n : ℕ} (η M : ℝ) (hM : 0 ≤ M)
    {ft : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hbound : ∀ p, |ft p| ≤ M)
    (p : (Fin n → ℝ) × ℝ) (u : Fin n → ℚ≥0 → ℝ) :
    |ratExitVal η M ft p u| ≤ M := by
  unfold ratExitVal
  have hle : Filter.limsup (fun k : ℕ =>
      ENNReal.ofReal (ft (toEucl (fun i => p.1 i + u i (approxRat k (ratExitTime η p u))),
        p.2 + ((approxRat k (ratExitTime η p u) : ℚ≥0) : ℝ)) + M)) atTop ≤
      ENNReal.ofReal (2 * M) := by
    refine Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun k => ?_)
    apply ENNReal.ofReal_le_ofReal
    have hb := (abs_le.mp (hbound (toEucl (fun i => p.1 i + u i (approxRat k (ratExitTime η p u))),
      p.2 + ((approxRat k (ratExitTime η p u) : ℚ≥0) : ℝ)))).2
    linarith
  have htoReal : (Filter.limsup (fun k : ℕ =>
      ENNReal.ofReal (ft (toEucl (fun i => p.1 i + u i (approxRat k (ratExitTime η p u))),
        p.2 + ((approxRat k (ratExitTime η p u) : ℚ≥0) : ℝ)) + M)) atTop).toReal ≤ 2 * M := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (by linarith)] at h1
  rw [abs_le]
  constructor
  · linarith [ENNReal.toReal_nonneg (a := Filter.limsup (fun k : ℕ =>
      ENNReal.ofReal (ft (toEucl (fun i => p.1 i + u i (approxRat k (ratExitTime η p u))),
        p.2 + ((approxRat k (ratExitTime η p u) : ℚ≥0) : ℝ)) + M)) atTop)]
  · linarith

lemma ratExitVal_eq_on_cont {n : ℕ} {Ω : Type*}
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (η M : ℝ)
    {ft : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hft : Continuous ft)
    (hbound : ∀ p, |ft p| ≤ M)
    (p : (Fin n → ℝ) × ℝ) {ω : Ω} (hcont : Continuous (W · ω)) :
    ratExitVal η M ft p (fun i q => W (q : ℝ≥0) ω i) =
      ft (toEucl p.1 + W (exitDelay W 0 0 η (toEucl p.1) p.2 ω) ω,
          p.2 + (exitDelay W 0 0 η (toEucl p.1) p.2 ω : ℝ)) := by
  unfold ratExitVal
  rw [ratExitTime_eq_exitDelay W η p hcont]
  set τ : ℝ≥0 := exitDelay W 0 0 η (toEucl p.1) p.2 ω
  have hLim : Tendsto (fun k : ℕ =>
      ENNReal.ofReal (ft (toEucl (fun i => p.1 i + W (approxRat k τ : ℝ≥0) ω i),
        p.2 + ((approxRat k τ : ℚ≥0) : ℝ)) + M))
      atTop (𝓝 (ENNReal.ofReal (ft (toEucl p.1 + W τ ω, p.2 + (τ : ℝ)) + M))) := by
    have hpt : Tendsto (fun k : ℕ =>
        (toEucl (fun i => p.1 i + W (approxRat k τ : ℝ≥0) ω i),
         p.2 + ((approxRat k τ : ℚ≥0) : ℝ)))
        atTop (𝓝 (toEucl p.1 + W τ ω, p.2 + (τ : ℝ))) := by
      have heq : ∀ k, toEucl (fun i => p.1 i + W (approxRat k τ : ℝ≥0) ω i) =
          toEucl p.1 + W (approxRat k τ : ℝ≥0) ω := by
        intro k; ext i; simp [toEucl]
      have hcast : ∀ k, ((approxRat k τ : ℚ≥0) : ℝ) = (((approxRat k τ : ℚ≥0) : ℝ≥0) : ℝ) := by
        intro k; norm_cast
      simp_rw [heq, hcast]
      exact (tendsto_const_nhds.add ((hcont.tendsto τ).comp (tendsto_approxRat τ))).prodMk_nhds
        (tendsto_const_nhds.add ((NNReal.continuous_coe.tendsto τ).comp (tendsto_approxRat τ)))
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      (((hft.tendsto _).comp hpt).add tendsto_const_nhds)
  rw [hLim.limsup_eq]
  have hnn : 0 ≤ ft (toEucl p.1 + W τ ω, p.2 + (τ : ℝ)) + M := by
    have hb := (abs_le.mp (hbound (toEucl p.1 + W τ ω, p.2 + (τ : ℝ)))).1
    linarith
  rw [ENNReal.toReal_ofReal hnn]
  ring

/-! ### Section 2: Weak Markov Property, Gaussian Chernoff Bound, and 1D Etemadi O(h²) Bound -/

/-- Tonelli's theorem for a product of measurable `ℝ≥0∞`-valued coordinate functions on `Fin n`. -/
lemma lintegral_fin_nat_prod_eq_prod {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    {f : (i : Fin n) → E i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : Fin n) → E i, ∏ i : Fin n, f i (x i) ∂(Measure.pi μ) =
    ∏ i : Fin n, ∫⁻ y, f i y ∂(μ i) := by
  induction n with
  | zero =>
    simp [Measure.pi_empty_univ]
  | succ n ih =>
    have h1 := ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _) (fun x : (i : Fin (n + 1)) → E i => ∏ i : Fin (n + 1), f i (x i))
    rw [← h1]
    have hfun : (fun a : E 0 × ((j : Fin n) → E (Fin.succAbove 0 j)) =>
        ∏ i : Fin (n + 1), f i ((MeasurableEquiv.piFinSuccAbove E 0).symm a i)) =
        fun a => f 0 a.1 * ∏ j : Fin n, f (Fin.succAbove 0 j) (a.2 j) := by
      funext a
      rw [Fin.prod_univ_succ]
      congr 1
    have hg : Measurable (fun v : (j : Fin n) → E (Fin.succAbove 0 j) =>
        ∏ j : Fin n, f (Fin.succAbove 0 j) (v j)) :=
      Finset.measurable_prod _ fun j _ => (hf (Fin.succAbove 0 j)).comp (measurable_pi_apply j)
    rw [hfun, lintegral_prod_mul (hf 0).aemeasurable hg.aemeasurable]
    rw [ih (E := fun j => E (Fin.succAbove 0 j)) (μ := fun j => μ (Fin.succAbove 0 j)) (fun j => hf _)]
    exact (Fin.prod_univ_succ fun i => ∫⁻ y, f i y ∂(μ i)).symm

/-- Any two 1D pre-Brownian motions have the exact same law on `ℚ≥0 → ℝ`. -/
lemma isPreBrownianReal_map_rat_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsPreBrownianReal B₁ P) (h₂ : IsPreBrownianReal B₂ P) :
    P.map (fun ω (q : ℚ≥0) => B₁ (q : ℝ≥0) ω) = P.map (fun ω (q : ℚ≥0) => B₂ (q : ℝ≥0) ω) := by
  have hm₁ : AEMeasurable (fun ω (q : ℚ≥0) => B₁ (q : ℝ≥0) ω) P :=
    aemeasurable_pi_lambda _ fun q => h₁.aemeasurable (q : ℝ≥0)
  have hm₂ : AEMeasurable (fun ω (q : ℚ≥0) => B₂ (q : ℝ≥0) ω) P :=
    aemeasurable_pi_lambda _ fun q => h₂.aemeasurable (q : ℝ≥0)
  have : IsProbabilityMeasure (P.map (fun ω (q : ℚ≥0) => B₁ (q : ℝ≥0) ω)) :=
    Measure.isProbabilityMeasure_map hm₁
  have : IsProbabilityMeasure (P.map (fun ω (q : ℚ≥0) => B₂ (q : ℝ≥0) ω)) :=
    Measure.isProbabilityMeasure_map hm₂
  refine ext_of_generate_finite (measurableCylinders (fun _ : ℚ≥0 => ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun s hs => ?_) (by simp)
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders _).mp hs
  have hcyl : MeasurableSet (cylinder (α := fun _ : ℚ≥0 => ℝ) I S) := by
    unfold cylinder
    exact (measurable_pi_lambda _ fun q : I => measurable_pi_apply q.1) hS
  rw [Measure.map_apply_of_aemeasurable hm₁ hcyl,
      Measure.map_apply_of_aemeasurable hm₂ hcyl]
  let emb : ℚ≥0 ↪ ℝ≥0 := ⟨(↑), NNRat.cast_injective⟩
  let I' : Finset ℝ≥0 := I.map emb
  let proj : (I' → ℝ) → (I → ℝ) := fun v q => v ⟨(q.1 : ℝ≥0), Finset.mem_map_of_mem emb q.2⟩
  have hproj_meas : Measurable proj :=
    measurable_pi_lambda _ fun q => measurable_pi_apply _
  have hpre : ∀ (B : ℝ≥0 → Ω → ℝ),
      (fun ω (q : ℚ≥0) => B (q : ℝ≥0) ω) ⁻¹' cylinder (α := fun _ : ℚ≥0 => ℝ) I S =
      (fun ω => I'.restrict (B · ω)) ⁻¹' (proj ⁻¹' S) := by
    intro B; ext ω; simp only [mem_preimage, cylinder, proj, Finset.restrict]; rfl
  rw [hpre B₁, hpre B₂]
  have hS' : MeasurableSet (proj ⁻¹' S) := hproj_meas hS
  rw [← Measure.map_apply_of_aemeasurable (h₁.hasLaw I').aemeasurable hS',
      ← Measure.map_apply_of_aemeasurable (h₂.hasLaw I').aemeasurable hS',
      (h₁.hasLaw I').map_eq, (h₂.hasLaw I').map_eq]

/-- Product-of-pairs measure pushforward to product of pi-measures on `Fin n`. -/
lemma pi_prod_map_unzip {n : ℕ} {α β : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Measure (α i)) (ν : ∀ i, Measure (β i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.pi fun i => (μ i).prod (ν i)).map
      (fun z : ∀ i, α i × β i => (fun i => (z i).1, fun i => (z i).2)) =
    (Measure.pi μ).prod (Measure.pi ν) := by
  let unzip : (∀ i, α i × β i) → (∀ i, α i) × (∀ i, β i) :=
    fun z => (fun i => (z i).1, fun i => (z i).2)
  have hunzip : Measurable unzip :=
    (measurable_pi_lambda _ fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_lambda _ fun i => measurable_snd.comp (measurable_pi_apply i))
  let zip : (∀ i, α i) × (∀ i, β i) → (∀ i, α i × β i) := fun p i => (p.1 i, p.2 i)
  have hzip : Measurable zip :=
    measurable_pi_lambda _ fun i =>
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  have hmap_zip : ((Measure.pi μ).prod (Measure.pi ν)).map zip =
      Measure.pi fun i => (μ i).prod (ν i) := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hzip (MeasurableSet.univ_pi hs)]
    have hprod_ind : ((Measure.pi μ).prod (Measure.pi ν)) (zip ⁻¹' Set.univ.pi s) =
        ∫⁻ a, (Measure.pi ν) {b | ∀ i, (a i, b i) ∈ s i} ∂(Measure.pi μ) := by
      rw [Measure.prod_apply (hzip (MeasurableSet.univ_pi hs))]
      congr 1; funext a; congr 1; ext b; simp [zip]
    rw [hprod_ind]
    have hinner : ∀ a : ∀ i, α i,
        (Measure.pi ν) {b | ∀ i, (a i, b i) ∈ s i} =
        ∏ i : Fin n, (ν i) (Prod.mk (a i) ⁻¹' s i) := by
      intro a
      have hset : {b : ∀ i, β i | ∀ i, (a i, b i) ∈ s i} =
          Set.univ.pi (fun i => Prod.mk (a i) ⁻¹' s i) := by
        ext b; simp
      rw [hset, Measure.pi_pi]
    simp_rw [hinner]
    rw [lintegral_fin_nat_prod_eq_prod (f := fun i x => (ν i) (Prod.mk x ⁻¹' s i))
      (fun i => measurable_measure_prodMk_left (hs i))]
    congr 1; funext i
    rw [← Measure.prod_apply (hs i)]
  have hcomp : (Measure.pi fun i => (μ i).prod (ν i)).map unzip =
      ((Measure.pi μ).prod (Measure.pi ν)).map (unzip ∘ zip) := by
    rw [← hmap_zip, Measure.map_map hunzip hzip]
  have hid : unzip ∘ zip = id := by
    funext ⟨a, b⟩; rfl
  rw [hcomp, hid, Measure.map_id]

/-- Exact Gaussian density formula for `Measure.pi (fun _ : Fin n => gaussianReal 0 h)`. -/
noncomputable def gaussProdPDF (n : ℕ) (h : ℝ≥0) (z : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, gaussianPDFReal 0 h (z i)

lemma gaussProdPDF_nonneg (n : ℕ) (h : ℝ≥0) (z : Fin n → ℝ) : 0 ≤ gaussProdPDF n h z :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

lemma measurable_gaussProdPDF (n : ℕ) (h : ℝ≥0) : Measurable (gaussProdPDF n h) :=
  Finset.measurable_prod _ fun i _ => (measurable_gaussianPDFReal 0 h).comp (measurable_pi_apply i)

lemma pi_gaussianReal_eq_withDensity (n : ℕ) {h : ℝ≥0} (hh : h ≠ 0) :
    Measure.pi (fun _ : Fin n => gaussianReal 0 h) =
    (volume : Measure (Fin n → ℝ)).withDensity (fun z : Fin n → ℝ => ENNReal.ofReal (gaussProdPDF n h z)) := by
  refine Measure.pi_eq (α := fun _ : Fin n => ℝ) (μ := fun _ : Fin n => gaussianReal 0 h) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hprod : ∀ z : Fin n → ℝ,
      ENNReal.ofReal (gaussProdPDF n h z) = ∏ i : Fin n, gaussianPDF 0 h (z i) := by
    intro z
    unfold gaussProdPDF
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)]
    rfl
  simp_rw [hprod]
  have h1 : ∫⁻ z in Set.univ.pi s, ∏ i : Fin n, gaussianPDF 0 h (z i) ∂(volume : Measure (Fin n → ℝ)) =
      ∫⁻ z, ∏ i : Fin n, (s i).indicator (gaussianPDF 0 h) (z i)
        ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)) := by
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    congr 1; funext z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hz i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_univ_pi, not_forall] at hz
      obtain ⟨i₀, hi₀⟩ := hz
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
  rw [h1, lintegral_fin_nat_prod_eq_prod (f := fun i => (s i).indicator (gaussianPDF 0 h))
    (fun i => (measurable_gaussianPDF 0 h).indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i), gaussianReal_of_var_ne_zero 0 hh, withDensity_apply _ (hs i)]

lemma integral_pi_gaussianReal {n : ℕ} {h : ℝ≥0} (hh : h ≠ 0)
    (g : (Fin n → ℝ) → ℝ) :
    ∫ z : Fin n → ℝ, g z ∂(Measure.pi fun _ : Fin n => gaussianReal 0 h) =
    ∫ z : Fin n → ℝ, gaussProdPDF n h z * g z ∂volume := by
  have hm : Measurable (fun z : Fin n → ℝ => ENNReal.ofReal (gaussProdPDF n h z)) :=
    ENNReal.measurable_ofReal.comp (measurable_gaussProdPDF n h)
  rw [pi_gaussianReal_eq_withDensity n hh,
      integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1; funext z
  rw [ENNReal.toReal_ofReal (gaussProdPDF_nonneg n h z), smul_eq_mul]

/-- 1D Gaussian Chernoff tail bound: `gaussianReal 0 v {x | a ≤ |x|} ≤ 2 * exp(-a² / (2 v))`. -/
lemma gaussianReal_abs_ge_le {v : ℝ≥0} (hv : 0 < (v : ℝ)) {a : ℝ} (ha : 0 < a) :
    (gaussianReal 0 v {x : ℝ | a ≤ |x|}).toReal ≤ 2 * Real.exp (-(a ^ 2 / (2 * (v : ℝ)))) := by
  have hhalf : ∀ s : ℝ, s = 1 ∨ s = -1 →
      (gaussianReal 0 v {x : ℝ | a ≤ s * x}).toReal ≤ Real.exp (-(a ^ 2 / (2 * (v : ℝ)))) := by
    intro s hs
    let t : ℝ := a / (v : ℝ)
    have ht : 0 < t := div_pos ha hv
    have hst_sq : (s * t) ^ 2 = t ^ 2 := by rcases hs with rfl | rfl <;> ring
    have hmgf : ∫ x, Real.exp ((s * t) * x) ∂(gaussianReal 0 v) =
        Real.exp ((v : ℝ) * t ^ 2 / 2) := by
      have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) (s * t)
      simpa [mgf, hst_sq] using h
    have hint : Integrable (fun x => Real.exp ((s * t) * x)) (gaussianReal 0 v) :=
      integrable_exp_mul_gaussianReal (μ := 0) (v := v) (s * t)
    have hmarkov : Real.exp (t * a) * (gaussianReal 0 v {x : ℝ | Real.exp (t * a) ≤ Real.exp ((s * t) * x)}).toReal ≤
        ∫ x, Real.exp ((s * t) * x) ∂(gaussianReal 0 v) := by
      simpa [Measure.real] using
        mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le) hint (Real.exp (t * a))
    have hsub : {x : ℝ | a ≤ s * x} ⊆ {x : ℝ | Real.exp (t * a) ≤ Real.exp ((s * t) * x)} := by
      intro x hx
      show Real.exp (t * a) ≤ Real.exp ((s * t) * x)
      apply Real.exp_le_exp.mpr
      have : t * a ≤ t * (s * x) := mul_le_mul_of_nonneg_left hx ht.le
      linarith
    have hmono : (gaussianReal 0 v {x : ℝ | a ≤ s * x}).toReal ≤
        (gaussianReal 0 v {x : ℝ | Real.exp (t * a) ≤ Real.exp ((s * t) * x)}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hstep : Real.exp (t * a) * (gaussianReal 0 v {x : ℝ | a ≤ s * x}).toReal ≤
        Real.exp ((v : ℝ) * t ^ 2 / 2) :=
      (mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le).trans (hmarkov.trans hmgf.le)
    rw [mul_comm, ← le_div_iff₀ (Real.exp_pos (t * a)), ← Real.exp_sub] at hstep
    have hexp_eq : (v : ℝ) * t ^ 2 / 2 - t * a = -(a ^ 2 / (2 * (v : ℝ))) := by
      dsimp only [t]
      field_simp [hv.ne']
      ring
    rwa [hexp_eq] at hstep
  have hunion : {x : ℝ | a ≤ |x|} ⊆ {x : ℝ | a ≤ 1 * x} ∪ {x : ℝ | a ≤ (-1) * x} := by
    intro x hx
    change a ≤ 1 * x ∨ a ≤ (-1) * x
    change a ≤ |x| at hx
    rcases le_or_gt 0 x with h | h
    · left; rw [abs_of_nonneg h] at hx; linarith
    · right; rw [abs_of_neg h] at hx; linarith
  have hmeas : (gaussianReal 0 v {x : ℝ | a ≤ |x|}).toReal ≤
      (gaussianReal 0 v {x : ℝ | a ≤ 1 * x}).toReal +
      (gaussianReal 0 v {x : ℝ | a ≤ (-1) * x}).toReal := by
    have h1 := measure_mono (μ := gaussianReal 0 v) hunion
    have h2 := h1.trans (measure_union_le _ _)
    have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h2
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h3
  linarith [hhalf 1 (Or.inl rfl), hhalf (-1) (Or.inr rfl)]

lemma exp_neg_inv_le_sq {c h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    Real.exp (-(c / h)) ≤ 2 * h ^ 2 / c ^ 2 := by
  have hx : 0 ≤ c / h := by positivity
  have h1 : (c / h) ^ 2 / 2 ≤ Real.exp (c / h) := by
    have := Real.sum_le_exp_of_nonneg hx 3
    simp [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have hpos : 0 < (c / h) ^ 2 / 2 := by positivity
  rw [Real.exp_neg]
  calc (Real.exp (c / h))⁻¹ ≤ ((c / h) ^ 2 / 2)⁻¹ := inv_anti₀ hpos h1
    _ = 2 * h ^ 2 / c ^ 2 := by field_simp [hc.ne', hh.ne']

lemma gaussianReal_abs_ge_le_sq {v : ℝ≥0} {h : ℝ} (hv : (v : ℝ) ≤ h) (hh : 0 < h) {a : ℝ} (ha : 0 < a) :
    (gaussianReal 0 v {x : ℝ | a ≤ |x|}).toReal ≤ 16 * h ^ 2 / a ^ 4 := by
  by_cases hv0 : v = 0
  · subst hv0
    rw [gaussianReal_zero_var]
    have h0 : (0 : ℝ) ∉ {x : ℝ | a ≤ |x|} := by simp [not_le.mpr ha]
    rw [Measure.dirac_apply' _ (measurableSet_le measurable_const continuous_abs.measurable)]
    simp [Set.indicator_of_notMem h0]
    positivity
  · have hv_pos : 0 < (v : ℝ) := lt_of_le_of_ne v.2 (by exact_mod_cast Ne.symm hv0)
    have h1 := gaussianReal_abs_ge_le hv_pos ha
    have h2 : Real.exp (-(a ^ 2 / (2 * (v : ℝ)))) ≤ Real.exp (-(a ^ 2 / (2 * h))) := by
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      exact div_le_div_of_nonneg_left (sq_nonneg a) (by positivity) (by linarith)
    have h3 : Real.exp (-(a ^ 2 / (2 * h))) ≤ 2 * h ^ 2 / (a ^ 2 / 2) ^ 2 := by
      have : a ^ 2 / (2 * h) = (a ^ 2 / 2) / h := by ring
      rw [this]
      exact exp_neg_inv_le_sq (by positivity) hh
    have h4 : 2 * (2 * h ^ 2 / (a ^ 2 / 2) ^ 2) = 16 * h ^ 2 / a ^ 4 := by
      field_simp [ha.ne']; ring
    linarith

/-- 1D Etemadi bound on a finite grid `t₀ < t₁ < ... < t_m ≤ h` for a pre-Brownian motion `B`. -/
lemma isPreBrownianReal_finite_sup_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {h : ℝ≥0} (hh : 0 < (h : ℝ)) {a : ℝ} (ha : 0 < a)
    (hsmall : 2 * Real.exp (-((a / 2) ^ 2 / (2 * (h : ℝ)))) ≤ 1 / 2)
    (S : Finset ℚ≥0) (hS : ∀ q ∈ S, (q : ℝ≥0) ≤ h) :
    (P {ω | ∃ q ∈ S, a ≤ |B (q : ℝ≥0) ω|}).toReal ≤
      4 * Real.exp (-((a / 2) ^ 2 / (2 * (h : ℝ)))) := by
  let L : List ℚ≥0 := S.sort (· ≤ ·)
  have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hL_mem : ∀ q, q ∈ L ↔ q ∈ S := fun q => Finset.mem_sort _
  let m : ℕ := L.length
  let qf : Fin m → ℚ≥0 := fun k => L.get k
  have hqf_mono : ∀ j k : Fin m, j ≤ k → (qf j : ℝ≥0) ≤ (qf k : ℝ≥0) := by
    intro j k hjk
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · have hle : qf j ≤ qf k := List.pairwise_iff_get.mp hL_sorted j k hlt
      exact_mod_cast hle
  have hqf_le_h : ∀ k : Fin m, (qf k : ℝ≥0) ≤ h := fun k =>
    hS (qf k) ((hL_mem (qf k)).mp (List.get_mem L k))
  let E : Set Ω := {ω | ∃ k : Fin m, a ≤ |B (qf k : ℝ≥0) ω|}
  have hE_eq : {ω | ∃ q ∈ S, a ≤ |B (q : ℝ≥0) ω|} = E := by
    ext ω
    constructor
    · rintro ⟨q, hqS, hqa⟩
      have hqL : q ∈ L := (hL_mem q).mpr hqS
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hqL
      exact ⟨k, hqa⟩
    · rintro ⟨k, hka⟩
      exact ⟨qf k, (hL_mem (qf k)).mp (List.get_mem L k), hka⟩
  rw [hE_eq]
  let A : Fin m → Set Ω := fun k =>
    {ω | (∀ j : Fin m, j < k → |B (qf j : ℝ≥0) ω| < a) ∧ a ≤ |B (qf k : ℝ≥0) ω|}
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro j k hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω hj hk
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_lt_of_ge hj.2 (hk.1 j hlt)
    · exact not_lt_of_ge hk.2 (hj.1 k hgt)
  have hE_union : E = ⋃ k : Fin m, A k := by
    ext ω
    constructor
    · intro hω
      have hex : ∃ n : ℕ, ∃ hn : n < m, a ≤ |B (qf ⟨n, hn⟩ : ℝ≥0) ω| := by
        rcases hω with ⟨k, hk⟩; exact ⟨k.1, k.2, hk⟩
      classical
      let k0 : ℕ := Nat.find hex
      have hk0 := Nat.find_spec hex
      rcases hk0 with ⟨hk0_lt, hk0_ge⟩
      refine Set.mem_iUnion.mpr ⟨⟨k0, hk0_lt⟩, ?_, hk0_ge⟩
      intro j hj
      by_contra hnot
      exact Nat.find_min hex hj ⟨j.2, not_lt.mp hnot⟩
    · intro hω
      rcases Set.mem_iUnion.mp hω with ⟨k, hk⟩
      exact ⟨k, hk.2⟩
  let B_h_ge : Set Ω := {ω | a / 2 ≤ |B h ω|}
  have hsplit : ∀ k : Fin m, A k ⊆ (A k ∩ B_h_ge) ∪ (A k ∩ {ω | a / 2 ≤ |B h ω - B (qf k : ℝ≥0) ω|}) := by
    intro k ω hω
    by_cases h1 : a / 2 ≤ |B h ω|
    · exact Or.inl ⟨hω, h1⟩
    · refine Or.inr ⟨hω, ?_⟩
      have htri : |B (qf k : ℝ≥0) ω| ≤ |B h ω| + |B h ω - B (qf k : ℝ≥0) ω| := by
        have h1 := abs_sub_le (B (qf k : ℝ≥0) ω) (B h ω) 0
        rw [abs_sub_comm (B (qf k : ℝ≥0) ω) (B h ω)] at h1
        have h2 : |B (qf k : ℝ≥0) ω| ≤ |B h ω - B (qf k : ℝ≥0) ω| + |B h ω| := by
          simpa [sub_zero] using h1
        linarith
      change a / 2 ≤ |B h ω - B (qf k : ℝ≥0) ω|
      linarith [hω.2, not_le.mp h1]
  have hAk_indep : ∀ k : Fin m,
      P (A k ∩ {ω | a / 2 ≤ |B h ω - B (qf k : ℝ≥0) ω|}) =
      P (A k) * P {ω | a / 2 ≤ |B h ω - B (qf k : ℝ≥0) ω|} := by
    intro k
    let t₀ : ℝ≥0 := qf k
    have hind := hB.indepFun_shift t₀
    let δt : ℝ≥0 := h - t₀
    have hadd : t₀ + δt = h := add_tsub_cancel_of_le (hqf_le_h k)
    let φ : (ℝ≥0 → ℝ) → ℝ := fun f => f δt
    let ψ : (Set.Iic t₀ → ℝ) → (Fin m → ℝ) := fun g j =>
      if hjk : j ≤ k then g ⟨(qf j : ℝ≥0), hqf_mono j k hjk⟩ else 0
    have hφ : Measurable φ := measurable_pi_apply δt
    have hψ : Measurable ψ := by
      refine measurable_pi_lambda _ fun j => ?_
      by_cases hjk : j ≤ k
      · simp only [ψ, hjk, ↓reduceDIte]; exact measurable_pi_apply _
      · simp only [ψ, hjk, ↓reduceDIte]; exact measurable_const
    have hind2 : IndepFun (fun ω => B h ω - B t₀ ω) (fun ω j => ψ (fun t => B t.1 ω) j) P := by
      have := hind.comp hφ hψ
      convert this using 1
      · funext ω; simp [φ, hadd]
      · rfl
    let S₁ : Set ℝ := {x | a / 2 ≤ |x|}
    let S₂ : Set (Fin m → ℝ) :=
      {v | (∀ j : Fin m, j < k → |v j| < a) ∧ a ≤ |v k|}
    have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_const continuous_abs.measurable
    have hS₂ : MeasurableSet S₂ := by
      have h1 : MeasurableSet {v : Fin m → ℝ | ∀ j : Fin m, j < k → |v j| < a} := by
        have heq : {v : Fin m → ℝ | ∀ j : Fin m, j < k → |v j| < a} =
            ⋂ j : Fin m, ⋂ (_ : j < k), {v : Fin m → ℝ | |v j| < a} := by ext v; simp
        rw [heq]
        exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
          measurableSet_lt (continuous_abs.measurable.comp (measurable_pi_apply j)) measurable_const
      have h2 : MeasurableSet {v : Fin m → ℝ | a ≤ |v k|} :=
        measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_pi_apply k))
      exact h1.inter h2
    have hpre₂ : (fun ω j => ψ (fun t => B t.1 ω) j) ⁻¹' S₂ = A k := by
      ext ω
      simp only [mem_preimage, S₂, A, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun j hjk => ?_, ?_⟩
        · have := h1 j hjk
          simpa [ψ, le_of_lt hjk] using this
        · simpa [ψ, le_rfl] using h2
      · rintro ⟨h1, h2⟩
        refine ⟨fun j hjk => ?_, ?_⟩
        · simpa [ψ, le_of_lt hjk] using h1 j hjk
        · simpa [ψ, le_rfl] using h2
    have hmul := hind2.measure_inter_preimage_eq_mul S₁ S₂ hS₁ hS₂
    rw [hpre₂, Set.inter_comm] at hmul
    simpa [S₁, t₀, mul_comm] using hmul
  have hinc_bound : ∀ k : Fin m,
      (P {ω | a / 2 ≤ |B h ω - B (qf k : ℝ≥0) ω|}).toReal ≤
      2 * Real.exp (-((a / 2) ^ 2 / (2 * (h : ℝ)))) := by
    intro k
    have hlaw := hB.hasLaw_sub h (qf k : ℝ≥0)
    have hS : MeasurableSet {x : ℝ | a / 2 ≤ |x|} :=
      measurableSet_le measurable_const continuous_abs.measurable
    have hmeas_eq : P {ω | a / 2 ≤ |B h ω - B (qf k : ℝ≥0) ω|} =
        gaussianReal 0 (nndist (h : ℝ) ((qf k : ℝ≥0) : ℝ)) {x : ℝ | a / 2 ≤ |x|} := by
      have hpre : {ω | a / 2 ≤ |B h ω - B (qf k : ℝ≥0) ω|} =
          (B h - B (qf k : ℝ≥0)) ⁻¹' {x : ℝ | a / 2 ≤ |x|} := rfl
      rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hS, hlaw.map_eq]
      rfl
    rw [hmeas_eq]
    have hvar_le : (nndist (h : ℝ) ((qf k : ℝ≥0) : ℝ) : ℝ) ≤ (h : ℝ) := by
      rw [coe_nndist, Real.dist_eq]
      have h1 : ((qf k : ℝ≥0) : ℝ) ≤ (h : ℝ) := hqf_le_h k
      rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      linarith [(qf k : ℝ≥0).2]
    by_cases hv0 : nndist (h : ℝ) ((qf k : ℝ≥0) : ℝ) = 0
    · rw [hv0, gaussianReal_zero_var,
        Measure.dirac_apply' _ hS,
        Set.indicator_of_notMem (by simp [not_le.mpr (half_pos ha)])]
      simp; positivity
    · have hv_pos : 0 < (nndist (h : ℝ) ((qf k : ℝ≥0) : ℝ) : ℝ) :=
        lt_of_le_of_ne (NNReal.coe_nonneg _) (by exact_mod_cast Ne.symm hv0)
      have h1 := gaussianReal_abs_ge_le hv_pos (half_pos ha)
      have h2 : Real.exp (-((a / 2) ^ 2 / (2 * (nndist (h : ℝ) ((qf k : ℝ≥0) : ℝ) : ℝ)))) ≤
          Real.exp (-((a / 2) ^ 2 / (2 * (h : ℝ)))) := by
        apply Real.exp_le_exp.mpr
        apply neg_le_neg
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      linarith
  have hA_nm : ∀ k : Fin m, NullMeasurableSet (A k) P := by
    intro k
    have h1 : NullMeasurableSet {ω | ∀ j : Fin m, j < k → |B (qf j : ℝ≥0) ω| < a} P := by
      have heq : {ω | ∀ j : Fin m, j < k → |B (qf j : ℝ≥0) ω| < a} =
          ⋂ j : Fin m, ⋂ (_ : j < k), (fun ω => |B (qf j : ℝ≥0) ω|) ⁻¹' Set.Iio a := by
        ext ω; simp
      rw [heq]
      exact NullMeasurableSet.iInter fun j => NullMeasurableSet.iInter fun _ =>
        (continuous_abs.measurable.comp_aemeasurable (hB.aemeasurable _)).nullMeasurable measurableSet_Iio
    have h2 : NullMeasurableSet {ω | a ≤ |B (qf k : ℝ≥0) ω|} P :=
      (continuous_abs.measurable.comp_aemeasurable (hB.aemeasurable _)).nullMeasurable measurableSet_Ici
    exact h1.inter h2
  have hB_h_nm : NullMeasurableSet B_h_ge P :=
    (continuous_abs.measurable.comp_aemeasurable (hB.aemeasurable h)).nullMeasurable measurableSet_Ici
  have hPE : (P E).toReal = ∑ k : Fin m, (P (A k)).toReal := by
    rw [hE_union, measure_iUnion₀ (fun j k hne => (hA_disj hne).aedisjoint) hA_nm,
        tsum_fintype, ENNReal.toReal_sum (fun k _ => measure_ne_top P (A k))]
  have hP_inter : ∑ k : Fin m, (P (A k ∩ B_h_ge)).toReal ≤ (P B_h_ge).toReal := by
    have hdisj2 : Pairwise (Function.onFun (AEDisjoint P) fun k => A k ∩ B_h_ge) := fun j k hne =>
      ((hA_disj hne).mono Set.inter_subset_left Set.inter_subset_left).aedisjoint
    have hnm2 : ∀ k : Fin m, NullMeasurableSet (A k ∩ B_h_ge) P := fun k => (hA_nm k).inter hB_h_nm
    have hsum : ∑ k : Fin m, (P (A k ∩ B_h_ge)).toReal = (P (⋃ k : Fin m, A k ∩ B_h_ge)).toReal := by
      rw [measure_iUnion₀ hdisj2 hnm2, tsum_fintype, ENNReal.toReal_sum (fun k _ => measure_ne_top P _)]
    rw [hsum]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_right))
  have hP_step : ∀ k : Fin m,
      (P (A k)).toReal ≤ (P (A k ∩ B_h_ge)).toReal +
        (P (A k)).toReal * (2 * Real.exp (-((a / 2) ^ 2 / (2 * (h : ℝ))))) := by
    intro k
    have h1 := (measure_mono (μ := P) (hsplit k)).trans (measure_union_le _ _)
    rw [hAk_indep k] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)⟩) h1
    rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
        ENNReal.toReal_mul] at h2
    have h3 : (P (A k)).toReal * (P {ω | a / 2 ≤ |B h ω - B (qf k : ℝ≥0) ω|}).toReal ≤
        (P (A k)).toReal * (2 * Real.exp (-((a / 2) ^ 2 / (2 * (h : ℝ))))) :=
      mul_le_mul_of_nonneg_left (hinc_bound k) ENNReal.toReal_nonneg
    linarith
  have hsum_step : (P E).toReal ≤ (P B_h_ge).toReal +
      (P E).toReal * (2 * Real.exp (-((a / 2) ^ 2 / (2 * (h : ℝ))))) := by
    calc (P E).toReal = ∑ k : Fin m, (P (A k)).toReal := hPE
      _ ≤ ∑ k : Fin m, ((P (A k ∩ B_h_ge)).toReal +
            (P (A k)).toReal * (2 * Real.exp (-((a / 2) ^ 2 / (2 * (h : ℝ)))))) :=
          Finset.sum_le_sum fun k _ => hP_step k
      _ = (∑ k : Fin m, (P (A k ∩ B_h_ge)).toReal) +
            (∑ k : Fin m, (P (A k)).toReal) * (2 * Real.exp (-((a / 2) ^ 2 / (2 * (h : ℝ))))) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ (P B_h_ge).toReal + (P E).toReal * (2 * Real.exp (-((a / 2) ^ 2 / (2 * (h : ℝ))))) := by
          rw [hPE]; linarith
  have hPBh : (P B_h_ge).toReal ≤ 2 * Real.exp (-((a / 2) ^ 2 / (2 * (h : ℝ)))) := by
    have hlaw := hB.hasLaw_eval h
    have hS : MeasurableSet {x : ℝ | a / 2 ≤ |x|} :=
      measurableSet_le measurable_const continuous_abs.measurable
    have heq : P B_h_ge = gaussianReal 0 h {x : ℝ | a / 2 ≤ |x|} := by
      rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable hS]; rfl
    rw [heq]
    exact gaussianReal_abs_ge_le hh (half_pos ha)
  have hhalf_PE : (P E).toReal * (2 * Real.exp (-((a / 2) ^ 2 / (2 * (h : ℝ))))) ≤ (P E).toReal * (1 / 2) :=
    mul_le_mul_of_nonneg_left hsmall ENNReal.toReal_nonneg
  linarith

/-- Full rational supremum bound on `[0, h]` for 1D pre-Brownian motion: `O(h²)` for all `h > 0`. -/
lemma isPreBrownianReal_rat_sup_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {h : ℝ≥0} (hh : 0 < (h : ℝ)) {a : ℝ} (ha : 0 < a) :
    (P {ω | ∃ q : ℚ≥0, (q : ℝ≥0) ≤ h ∧ a ≤ |B (q : ℝ≥0) ω|}).toReal ≤
      512 * (h : ℝ) ^ 2 / a ^ 4 := by
  by_cases hsmall : 2 * Real.exp (-((a / 2) ^ 2 / (2 * (h : ℝ)))) ≤ 1 / 2
  · have hne : Nonempty {q : ℚ≥0 // (q : ℝ≥0) ≤ h} := ⟨⟨0, by simp⟩⟩
    obtain ⟨f, hf⟩ := exists_surjective_nat {q : ℚ≥0 // (q : ℝ≥0) ≤ h}
    let S : ℕ → Finset ℚ≥0 := fun N => (Finset.range (N + 1)).image (fun k => (f k).1)
    let U : ℕ → Set Ω := fun N => {ω | ∃ q ∈ S N, a ≤ |B (q : ℝ≥0) ω|}
    have hmono : Monotone U := by
      intro M N hMN ω ⟨q, hq, hqa⟩
      refine ⟨q, ?_, hqa⟩
      simp only [S, Finset.mem_image, Finset.mem_range] at hq ⊢
      rcases hq with ⟨k, hk, rfl⟩
      exact ⟨k, by omega, rfl⟩
    have hunion : {ω | ∃ q : ℚ≥0, (q : ℝ≥0) ≤ h ∧ a ≤ |B (q : ℝ≥0) ω|} = ⋃ N : ℕ, U N := by
      ext ω
      constructor
      · rintro ⟨q, hqh, hqa⟩
        obtain ⟨k, hk⟩ := hf ⟨q, hqh⟩
        refine Set.mem_iUnion.mpr ⟨k, q, ?_, hqa⟩
        simp only [S, Finset.mem_image, Finset.mem_range]
        exact ⟨k, Nat.lt_succ_self k, congrArg Subtype.val hk⟩
      · intro hω
        rcases Set.mem_iUnion.mp hω with ⟨N, q, hq, hqa⟩
        simp only [S, Finset.mem_image, Finset.mem_range] at hq
        rcases hq with ⟨k, _, rfl⟩
        exact ⟨(f k).1, (f k).2, hqa⟩
    have hlim : Tendsto (fun N => (P (U N)).toReal) atTop
        (𝓝 (P (⋃ N, U N)).toReal) := by
      have h1 := tendsto_measure_iUnion_atTop (μ := P) hmono
      exact (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp h1
    have hboundN : ∀ N : ℕ, (P (U N)).toReal ≤ 4 * Real.exp (-((a / 2) ^ 2 / (2 * (h : ℝ)))) := by
      intro N
      apply isPreBrownianReal_finite_sup_bound hB hh ha hsmall (S N)
      intro q hq
      simp only [S, Finset.mem_image, Finset.mem_range] at hq
      rcases hq with ⟨k, _, rfl⟩
      exact (f k).2
    have hle_exp : (P {ω | ∃ q : ℚ≥0, (q : ℝ≥0) ≤ h ∧ a ≤ |B (q : ℝ≥0) ω|}).toReal ≤
        4 * Real.exp (-((a / 2) ^ 2 / (2 * (h : ℝ)))) := by
      rw [hunion]
      exact le_of_tendsto hlim (Eventually.of_forall hboundN)
    have hexp_sq : Real.exp (-((a / 2) ^ 2 / (2 * (h : ℝ)))) ≤ 128 * (h : ℝ) ^ 2 / a ^ 4 := by
      have heq : (a / 2) ^ 2 / (2 * (h : ℝ)) = (a ^ 2 / 8) / (h : ℝ) := by ring
      rw [heq]
      have h1 := exp_neg_inv_le_sq (c := a ^ 2 / 8) (by positivity) hh
      have h2 : 2 * (h : ℝ) ^ 2 / (a ^ 2 / 8) ^ 2 = 128 * (h : ℝ) ^ 2 / a ^ 4 := by
        field_simp [ha.ne']; ring
      linarith
    have h4 : 4 * (128 * (h : ℝ) ^ 2 / a ^ 4) = 512 * (h : ℝ) ^ 2 / a ^ 4 := by ring
    linarith
  · have hgt : 1 / 2 < 2 * Real.exp (-((a / 2) ^ 2 / (2 * (h : ℝ)))) := not_le.mp hsmall
    have hexp_sq : Real.exp (-((a / 2) ^ 2 / (2 * (h : ℝ)))) ≤ 128 * (h : ℝ) ^ 2 / a ^ 4 := by
      have heq : (a / 2) ^ 2 / (2 * (h : ℝ)) = (a ^ 2 / 8) / (h : ℝ) := by ring
      rw [heq]
      have h1 := exp_neg_inv_le_sq (c := a ^ 2 / 8) (by positivity) hh
      have h2 : 2 * (h : ℝ) ^ 2 / (a ^ 2 / 8) ^ 2 = 128 * (h : ℝ) ^ 2 / a ^ 4 := by
        field_simp [ha.ne']; ring
      linarith
    have hP1 : (P {ω | ∃ q : ℚ≥0, (q : ℝ≥0) ≤ h ∧ a ≤ |B (q : ℝ≥0) ω|}).toReal ≤ 1 := by
      have hle : P {ω | ∃ q : ℚ≥0, (q : ℝ≥0) ≤ h ∧ a ≤ |B (q : ℝ≥0) ω|} ≤ 1 := prob_le_one
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
    have h4 : 4 * (128 * (h : ℝ) ^ 2 / a ^ 4) = 512 * (h : ℝ) ^ 2 / a ^ 4 := by ring
    linarith

/-- Coordinate-space version `coordF` of `F` with continuous bounded extension `ft`. -/
noncomputable def coordF {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (η M : ℝ)
    (ft : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (p : (Fin n → ℝ) × ℝ) : ℝ :=
  ∫ ω, ratExitVal η M ft p (fun i q => W (q : ℝ≥0) ω i) ∂P

lemma isStdBrownian_ae_cont_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hW : IsStdBrownian W P) :
    ∀ᵐ ω ∂P, W 0 ω = 0 ∧ Continuous (W · ω) := by
  have h0 : ∀ᵐ ω ∂P, ∀ i : Fin n, W 0 ω i = 0 :=
    ae_all_iff.mpr fun i => (hW.1 i).eval_zero_ae_eq_zero
  have hc : ∀ᵐ ω ∂P, ∀ i : Fin n, Continuous (fun t => W t ω i) :=
    ae_all_iff.mpr fun i => (hW.1 i).cont
  filter_upwards [h0, hc] with ω hω0 hωc
  constructor
  · ext i; exact hω0 i
  · exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi hωc)

lemma coordF_eq_F_on_U {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hW : IsStdBrownian W P)
    {η M : ℝ} (hη : 0 < η)
    {f ft : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hft : Continuous ft)
    (hbound : ∀ p, |ft p| ≤ M) (hext : ∀ p, stNorm p = η → ft p = f p)
    {p : (Fin n → ℝ) × ℝ} (hp : coordStNorm p < η) :
    coordF P W η M ft p = F P W 0 0 η f (toEucl p.1, p.2) := by
  unfold coordF F
  refine integral_congr_ae ?_
  filter_upwards [isStdBrownian_ae_cont_zero hW] with ω ⟨h0, hcont⟩
  rw [ratExitVal_eq_on_cont W η M hft hbound p hcont]
  exact hext _ (exitDelay_hits_sphere W hη hp h0 hcont)

lemma coordF_bound {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {η M : ℝ} (hM : 0 ≤ M)
    {ft : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hbound : ∀ p, |ft p| ≤ M)
    (p : (Fin n → ℝ) × ℝ) :
    |coordF P W η M ft p| ≤ M := by
  unfold coordF
  calc |∫ ω, ratExitVal η M ft p (fun i q => W (q : ℝ≥0) ω i) ∂P|
      ≤ ∫ ω, |ratExitVal η M ft p (fun i q => W (q : ℝ≥0) ω i)| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ _ω, M ∂P := by
        by_cases hint : Integrable (fun ω => |ratExitVal η M ft p (fun i q => W (q : ℝ≥0) ω i)|) P
        · exact integral_mono hint (integrable_const M) (fun ω => ratExitVal_bound η M hM hbound p _)
        · rw [integral_undef hint, integral_const, probReal_univ, one_smul]; exact hM
    _ = M := by simp

lemma measurable_ratExitVal_comp {n : ℕ} {α : Type*} [MeasurableSpace α] (η M : ℝ)
    {ft : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hft : Continuous ft)
    {g₁ : α → (Fin n → ℝ) × ℝ} {g₂ : α → Fin n → ℚ≥0 → ℝ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    Measurable (fun a => ratExitVal η M ft (g₁ a) (g₂ a)) := by
  intro s hs
  exact (hg₁.prodMk hg₂) (measurable_ratExitVal η M hft hs)

lemma measurable_ratExitVal_snd {n : ℕ} (η M : ℝ)
    {ft : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hft : Continuous ft)
    (p : (Fin n → ℝ) × ℝ) :
    Measurable (fun u : Fin n → ℚ≥0 → ℝ => ratExitVal η M ft p u) :=
  measurable_ratExitVal_comp η M hft measurable_const measurable_id

lemma aemeasurable_ratExitVal_snd {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (η M : ℝ) {ft : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hft : Continuous ft)
    (p : (Fin n → ℝ) × ℝ) {g : Ω → Fin n → ℚ≥0 → ℝ} (hg : AEMeasurable g P) :
    AEMeasurable (fun ω => ratExitVal η M ft p (g ω)) P :=
  (measurable_ratExitVal_snd η M hft p).comp_aemeasurable hg

lemma measurable_coordF {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hW : IsStdBrownian W P)
    {η M : ℝ} (hM : 0 ≤ M) {ft : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hft : Continuous ft)
    (hbound : ∀ p, |ft p| ≤ M) :
    Measurable (coordF P W η M ft) := by
  have hmW : AEMeasurable (fun ω (i : Fin n) (q : ℚ≥0) => W (q : ℝ≥0) ω i) P :=
    aemeasurable_pi_lambda _ fun i => aemeasurable_pi_lambda _ fun q => (hW.1 i).aemeasurable (q : ℝ≥0)
  let ν : Measure (Fin n → ℚ≥0 → ℝ) := P.map (fun ω (i : Fin n) (q : ℚ≥0) => W (q : ℝ≥0) ω i)
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hmW
  have heq : coordF P W η M ft = fun p =>
      (∫⁻ u, ENNReal.ofReal (ratExitVal η M ft p u + M) ∂ν).toReal - M := by
    funext p
    unfold coordF
    have hm_u : Measurable (fun u : Fin n → ℚ≥0 → ℝ => ratExitVal η M ft p u) :=
      measurable_ratExitVal_snd η M hft p
    have h1 : ∫ ω, ratExitVal η M ft p (fun i (q : ℚ≥0) => W (q : ℝ≥0) ω i) ∂P =
        ∫ u, ratExitVal η M ft p u ∂ν :=
      (integral_map hmW hm_u.aestronglyMeasurable).symm
    rw [h1]
    have hint : Integrable (fun u : Fin n → ℚ≥0 → ℝ => ratExitVal η M ft p u) ν :=
      Integrable.of_bound hm_u.aestronglyMeasurable M
        (ae_of_all _ fun u => by simpa [Real.norm_eq_abs] using ratExitVal_bound η M hM hbound p u)
    have hnn : ∀ u : Fin n → ℚ≥0 → ℝ, 0 ≤ ratExitVal η M ft p u + M := fun u => by
      linarith [(abs_le.mp (ratExitVal_bound η M hM hbound p u)).1]
    have hadd : ∫ u : Fin n → ℚ≥0 → ℝ, (ratExitVal η M ft p u + M) ∂ν =
        (∫ u : Fin n → ℚ≥0 → ℝ, ratExitVal η M ft p u ∂ν) + M := by
      rw [integral_add hint (integrable_const M), integral_const, probReal_univ, one_smul]
    have hl : (∫⁻ u : Fin n → ℚ≥0 → ℝ, ENNReal.ofReal (ratExitVal η M ft p u + M) ∂ν).toReal =
        ∫ u : Fin n → ℚ≥0 → ℝ, (ratExitVal η M ft p u + M) ∂ν :=
      (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn)
        (hm_u.add measurable_const).aestronglyMeasurable).symm
    rw [hl, hadd]
    ring
  rw [heq]
  have hm_pos : Measurable (fun x : ((Fin n → ℝ) × ℝ) × (Fin n → ℚ≥0 → ℝ) =>
      ENNReal.ofReal (ratExitVal η M ft x.1 x.2 + M)) :=
    ENNReal.measurable_ofReal.comp ((measurable_ratExitVal η M hft).add measurable_const)
  exact (ENNReal.measurable_toReal.comp (hm_pos.lintegral_prod_right')).sub measurable_const

/-- `n`-dimensional Weak Markov inequality for `coordF` with Gaussian kernel `gaussProdPDF n h`. -/
lemma coordF_weak_markov_bound {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hW : IsStdBrownian W P)
    {η M : ℝ} (hM : 0 ≤ M)
    {ft : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hft : Continuous ft)
    (hbound : ∀ p, |ft p| ≤ M)
    {h : ℝ≥0} (hh : 0 < (h : ℝ)) {δ : ℝ} (hδ : 0 < δ)
    {p : (Fin n → ℝ) × ℝ} (hp : coordStNorm p + δ + (h : ℝ) < η) :
    |coordF P W η M ft p -
        ∫ z : Fin n → ℝ, gaussProdPDF n h z * coordF P W η M ft (fun i => p.1 i + z i, p.2 + (h : ℝ)) ∂volume| ≤
      2 * M * ((n : ℝ) * (512 * (h : ℝ) ^ 2 / (δ / ((n : ℝ) + 1)) ^ 4)) := by
  let a : ℝ := δ / ((n : ℝ) + 1)
  have ha : 0 < a := by positivity
  let X : Fin n → Ω → (ℚ≥0 → ℝ) := fun i ω q => W (h + (q : ℝ≥0)) ω i - W h ω i
  let Y : Fin n → Ω → ℝ × ({q : ℚ≥0 // (q : ℝ≥0) ≤ h} → ℝ) :=
    fun i ω => (W h ω i, fun q => W (q.1 : ℝ≥0) ω i)
  have hmX : ∀ i, AEMeasurable (X i) P := fun i =>
    aemeasurable_pi_lambda _ fun q => ((hW.1 i).aemeasurable _).sub ((hW.1 i).aemeasurable _)
  have hmY : ∀ i, AEMeasurable (Y i) P := fun i =>
    ((hW.1 i).aemeasurable _).prodMk (aemeasurable_pi_lambda _ fun q => (hW.1 i).aemeasurable _)
  have hXY_indep_i : ∀ i, IndepFun (X i) (Y i) P := by
    intro i
    have hind := (hW.1 i).toIsPreBrownianReal.indepFun_shift h
    let φ : (ℝ≥0 → ℝ) → (ℚ≥0 → ℝ) := fun f q => f (q : ℝ≥0)
    let ψ : (Set.Iic h → ℝ) → ℝ × ({q : ℚ≥0 // (q : ℝ≥0) ≤ h} → ℝ) :=
      fun g => (g ⟨h, Set.mem_Iic.mpr le_rfl⟩, fun q => g ⟨(q.1 : ℝ≥0), Set.mem_Iic.mpr q.2⟩)
    have hφ : Measurable φ := measurable_pi_lambda _ fun q => measurable_pi_apply (q : ℝ≥0)
    have hψ : Measurable ψ :=
      (measurable_pi_apply (⟨h, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic h)).prodMk
        (measurable_pi_lambda _ fun q => measurable_pi_apply (⟨(q.1 : ℝ≥0), Set.mem_Iic.mpr q.2⟩ : Set.Iic h))
    exact hind.comp hφ hψ
  have hXY_iIndep : iIndepFun (fun i ω => (X i ω, Y i ω)) P := by
    let g : ∀ _ : Fin n, (ℝ≥0 → ℝ) → (ℚ≥0 → ℝ) × (ℝ × ({q : ℚ≥0 // (q : ℝ≥0) ≤ h} → ℝ)) :=
      fun _ f => (fun q => f (h + (q : ℝ≥0)) - f h, (f h, fun q => f (q.1 : ℝ≥0)))
    have hg : ∀ i, Measurable (g i) := fun _ =>
      (measurable_pi_lambda _ fun (q : ℚ≥0) =>
          (measurable_pi_apply (h + (q : ℝ≥0))).sub (measurable_pi_apply h)).prodMk
        ((measurable_pi_apply h).prodMk
          (measurable_pi_lambda _ fun (q : {q : ℚ≥0 // (q : ℝ≥0) ≤ h}) =>
            measurable_pi_apply (q.1 : ℝ≥0)))
    exact hW.2.comp g hg
  have hX_iIndep : iIndepFun X P := by
    let g : ∀ _ : Fin n, (ℝ≥0 → ℝ) → (ℚ≥0 → ℝ) := fun _ f q => f (h + (q : ℝ≥0)) - f h
    have hg : ∀ i, Measurable (g i) := fun _ =>
      measurable_pi_lambda _ fun (q : ℚ≥0) =>
        (measurable_pi_apply (h + (q : ℝ≥0))).sub (measurable_pi_apply h)
    exact hW.2.comp g hg
  have hY_iIndep : iIndepFun Y P := by
    let g : ∀ _ : Fin n, (ℝ≥0 → ℝ) → ℝ × ({q : ℚ≥0 // (q : ℝ≥0) ≤ h} → ℝ) :=
      fun _ f => (f h, fun q => f (q.1 : ℝ≥0))
    have hg : ∀ i, Measurable (g i) := fun _ =>
      (measurable_pi_apply h).prodMk
        (measurable_pi_lambda _ fun (q : {q : ℚ≥0 // (q : ℝ≥0) ≤ h}) =>
          measurable_pi_apply (q.1 : ℝ≥0))
    exact hW.2.comp g hg
  have hW_iIndep : iIndepFun (fun i ω (q : ℚ≥0) => W (q : ℝ≥0) ω i) P := by
    let g : ∀ _ : Fin n, (ℝ≥0 → ℝ) → (ℚ≥0 → ℝ) := fun _ f q => f (q : ℝ≥0)
    have hg : ∀ i, Measurable (g i) := fun _ =>
      measurable_pi_lambda _ fun (q : ℚ≥0) => measurable_pi_apply (q : ℝ≥0)
    exact hW.2.comp g hg
  have hmap_prod :
      P.map (fun ω => (fun i => X i ω, fun i => Y i ω)) =
      (P.map (fun ω i => X i ω)).prod (P.map (fun ω i => Y i ω)) := by
    have h1 := hXY_iIndep.map_fun_eq_pi_map (fun i => (hmX i).prodMk (hmY i))
    have h2 : ∀ i, P.map (fun ω => (X i ω, Y i ω)) = (P.map (X i)).prod (P.map (Y i)) :=
      fun i => (hXY_indep_i i).map_prod_eq_prod_map_map (hmX i) (hmY i)
    simp_rw [h2] at h1
    let unzip : (∀ _ : Fin n, (ℚ≥0 → ℝ) × (ℝ × ({q : ℚ≥0 // (q : ℝ≥0) ≤ h} → ℝ))) →
        (Fin n → ℚ≥0 → ℝ) × (Fin n → ℝ × ({q : ℚ≥0 // (q : ℝ≥0) ≤ h} → ℝ)) :=
      fun z => (fun i => (z i).1, fun i => (z i).2)
    have hunzip : Measurable unzip :=
      (measurable_pi_lambda _ fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
        (measurable_pi_lambda _ fun i => measurable_snd.comp (measurable_pi_apply i))
    have hprobX : ∀ i, IsProbabilityMeasure (P.map (X i)) := fun i => Measure.isProbabilityMeasure_map (hmX i)
    have hprobY : ∀ i, IsProbabilityMeasure (P.map (Y i)) := fun i => Measure.isProbabilityMeasure_map (hmY i)
    have h3 : P.map (fun ω => (fun i => X i ω, fun i => Y i ω)) =
        (P.map (fun ω i => (X i ω, Y i ω))).map unzip := by
      rw [AEMeasurable.map_map_of_aemeasurable hunzip.aemeasurable
        (aemeasurable_pi_lambda _ fun i => (hmX i).prodMk (hmY i))]
      rfl
    rw [h3, h1, pi_prod_map_unzip, ← hX_iIndep.map_fun_eq_pi_map hmX, ← hY_iIndep.map_fun_eq_pi_map hmY]
  have hlaw_X : P.map (fun ω i => X i ω) = P.map (fun ω i (q : ℚ≥0) => W (q : ℝ≥0) ω i) := by
    have hmW : ∀ i, AEMeasurable (fun ω (q : ℚ≥0) => W (q : ℝ≥0) ω i) P :=
      fun i => aemeasurable_pi_lambda _ fun q => (hW.1 i).aemeasurable _
    rw [hX_iIndep.map_fun_eq_pi_map hmX, hW_iIndep.map_fun_eq_pi_map hmW]
    congr 1; funext i
    exact isPreBrownianReal_map_rat_eq ((hW.1 i).toIsPreBrownianReal.shift h) (hW.1 i).toIsPreBrownianReal
  let GoodY : Set (Fin n → ℝ × ({q : ℚ≥0 // (q : ℝ≥0) ≤ h} → ℝ)) :=
    {y | ∀ i : Fin n, ∀ q : {q : ℚ≥0 // (q : ℝ≥0) ≤ h}, |(y i).2 q| < a}
  have hGoodY_meas : MeasurableSet GoodY := by
    have heq : GoodY = ⋂ i : Fin n, ⋂ q : {q : ℚ≥0 // (q : ℝ≥0) ≤ h},
        {y : Fin n → ℝ × ({q : ℚ≥0 // (q : ℝ≥0) ≤ h} → ℝ) | |(y i).2 q| < a} := by
      ext y; simp [GoodY]
    rw [heq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun q =>
      measurableSet_lt (continuous_abs.measurable.comp
        ((measurable_pi_apply q).comp (measurable_snd.comp (measurable_pi_apply i)))) measurable_const
  let E_good : Set Ω := (fun ω i => Y i ω) ⁻¹' GoodY
  have hshift_eq : ∀ᵐ ω ∂P, ω ∈ E_good →
      ratExitVal η M ft p (fun i q => W (q : ℝ≥0) ω i) =
      ratExitVal η M ft (fun i => p.1 i + (Y i ω).1, p.2 + (h : ℝ)) (fun i => X i ω) := by
    filter_upwards [isStdBrownian_ae_cont_zero hW] with ω ⟨h0, hcont⟩ hgood
    have hcont_shift : Continuous (fun s : ℝ≥0 => W (h + s) ω - W h ω) :=
      (hcont.comp (continuous_const.add continuous_id)).sub continuous_const
    rw [ratExitVal_eq_on_cont W η M hft hbound p hcont]
    have hX_eq : (fun i => X i ω) = fun i (q : ℚ≥0) => (W (h + (q : ℝ≥0)) ω - W h ω) i := by
      funext i q; simp [X]
    rw [hX_eq, ratExitVal_eq_on_cont (fun s ω' => W (h + s) ω' - W h ω') η M hft hbound _ hcont_shift]
    have hstay : ∀ s : ℝ≥0, s ≤ h → stNorm (toEucl p.1 + W s ω, p.2 + (s : ℝ)) < η := by
      intro s hs
      have hcoord : ∀ i : Fin n, |W s ω i| ≤ a := by
        intro i
        have hcont_i : Continuous (fun t : ℝ≥0 => |W t ω i|) :=
          continuous_abs.comp ((EuclideanSpace.proj i).continuous.comp hcont)
        have hsub : s ∈ closure {t : ℝ≥0 | ∃ q : ℚ≥0, (q : ℝ≥0) = t ∧ (q : ℝ≥0) ≤ h} := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          by_cases hs0 : s = 0
          · refine ⟨0, ⟨0, by simp, by simp⟩, by simpa [hs0] using hε⟩
          · have hs_pos : (0 : ℝ) < (s : ℝ) := lt_of_le_of_ne s.2 (by exact_mod_cast Ne.symm hs0)
            let lo : ℝ := max 0 ((s : ℝ) - ε)
            have hlo_lt : lo < (s : ℝ) := max_lt hs_pos (by linarith)
            obtain ⟨q₀, hq₀_lo, hq₀_hi⟩ := exists_rat_btwn hlo_lt
            have hq₀_nn : (0 : ℚ) ≤ q₀ := by
              have : (0 : ℝ) ≤ (q₀ : ℝ) := (le_max_left _ _).trans hq₀_lo.le
              exact_mod_cast this
            let q : ℚ≥0 := ⟨q₀, hq₀_nn⟩
            refine ⟨(q : ℝ≥0), ⟨q, rfl, ?_⟩, ?_⟩
            · have hq_le_s : (q : ℝ≥0) ≤ s := by exact_mod_cast hq₀_hi.le
              exact hq_le_s.trans hs
            · rw [NNReal.dist_eq]
              have hq_cast : ((q : ℝ≥0) : ℝ) = (q₀ : ℝ) := rfl
              rw [hq_cast, abs_of_pos (by linarith)]
              have : (s : ℝ) - ε ≤ lo := le_max_right _ _
              linarith
        have hclosed : IsClosed {t : ℝ≥0 | |W t ω i| ≤ a} := isClosed_le hcont_i continuous_const
        have hsub_le : {t : ℝ≥0 | ∃ q : ℚ≥0, (q : ℝ≥0) = t ∧ (q : ℝ≥0) ≤ h} ⊆
            {t : ℝ≥0 | |W t ω i| ≤ a} := by
          rintro t ⟨q, rfl, hqh⟩
          exact (hgood i ⟨q, hqh⟩).le
        exact (closure_minimal hsub_le hclosed) hsub
      have hW_norm : ‖W s ω‖ ≤ δ := by
        have hsq : ‖W s ω‖ ^ 2 = ∑ i : Fin n, (W s ω i) ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
        have hle_sum : ∑ i : Fin n, (W s ω i) ^ 2 ≤ (n : ℝ) * a ^ 2 := by
          calc ∑ i : Fin n, (W s ω i) ^ 2 ≤ ∑ _i : Fin n, a ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                have := pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
                rwa [sq_abs] at this
            _ = (n : ℝ) * a ^ 2 := by simp
        have hle_δ : (n : ℝ) * a ^ 2 ≤ δ ^ 2 := by
          simp only [a]
          have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
          rw [div_pow, mul_div_assoc', div_le_iff₀ hpos]
          have hn : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
          nlinarith [sq_nonneg δ]
        have hsq_le : ‖W s ω‖ ^ 2 ≤ δ ^ 2 := by linarith
        nlinarith [norm_nonneg (W s ω)]
      have hst_W : stNorm (W s ω, (s : ℝ)) ≤ δ + (h : ℝ) := by
        unfold stNorm
        have hs_le : (s : ℝ) ≤ (h : ℝ) := hs
        have h1 : ‖W s ω‖ ^ 2 + (s : ℝ) ^ 2 ≤ (δ + (h : ℝ)) ^ 2 := by
          nlinarith [norm_nonneg (W s ω), s.2]
        rw [← Real.sqrt_sq (by linarith [hδ, h.2] : 0 ≤ δ + (h : ℝ))]
        exact Real.sqrt_le_sqrt h1
      calc stNorm (toEucl p.1 + W s ω, p.2 + (s : ℝ))
          ≤ stNorm (toEucl p.1, p.2) + stNorm (W s ω, (s : ℝ)) :=
            stNorm_add_le (toEucl p.1, p.2) (W s ω, (s : ℝ))
        _ ≤ coordStNorm p + (δ + (h : ℝ)) := by unfold coordStNorm; linarith
        _ < η := by linarith
    have heucl_add : toEucl (fun i => p.1 i + (Y i ω).1) = toEucl p.1 + W h ω := by
      ext i; simp [toEucl, Y]
    rw [heucl_add]
    have hdelay_shift : exitDelay W 0 0 η (toEucl p.1) p.2 ω =
        h + exitDelay (fun s ω' => W (h + s) ω' - W h ω') 0 0 η (toEucl p.1 + W h ω) (p.2 + (h : ℝ)) ω := by
      let A1 : Set ℝ≥0 := {s : ℝ≥0 | η ≤ stNorm (toEucl p.1 + W s ω, p.2 + (s : ℝ))}
      let A2 : Set ℝ≥0 := {s : ℝ≥0 | η ≤ stNorm (toEucl p.1 + W (h + s) ω, p.2 + ((h + s : ℝ≥0) : ℝ))}
      have hA1_eq : exitDelay W 0 0 η (toEucl p.1) p.2 ω = sInf A1 := by
        unfold exitDelay A1 stNorm; simp
      have hA2_eq : exitDelay (fun s ω' => W (h + s) ω' - W h ω') 0 0 η (toEucl p.1 + W h ω) (p.2 + (h : ℝ)) ω =
          sInf A2 := by
        unfold exitDelay
        congr 1; ext s
        change η ≤ Real.sqrt (‖toEucl p.1 + W h ω + (W (h + s) ω - W h ω) - 0‖ ^ 2 + (p.2 + (h : ℝ) + (s : ℝ) - 0) ^ 2) ↔
          η ≤ Real.sqrt (‖toEucl p.1 + W (h + s) ω‖ ^ 2 + (p.2 + ((h + s : ℝ≥0) : ℝ)) ^ 2)
        have hvec : toEucl p.1 + W h ω + (W (h + s) ω - W h ω) - 0 = toEucl p.1 + W (h + s) ω := by abel
        have htime : p.2 + (h : ℝ) + (s : ℝ) - 0 = p.2 + ((h + s : ℝ≥0) : ℝ) := by push_cast; ring
        rw [hvec, htime]
      rw [hA1_eq, hA2_eq]
      have hA1_ne : A1.Nonempty := by
        let t₀ : ℝ≥0 := ⟨max 0 η + |p.2|, by positivity⟩
        refine ⟨t₀, ?_⟩
        change η ≤ Real.sqrt (‖toEucl p.1 + W t₀ ω‖ ^ 2 + (p.2 + (t₀ : ℝ)) ^ 2)
        by_cases hη0 : 0 ≤ η
        · have h1 : η ≤ p.2 + (max 0 η + |p.2|) := by linarith [le_max_right (0 : ℝ) η, neg_abs_le p.2]
          have hsq : η ^ 2 ≤ (p.2 + (max 0 η + |p.2|)) ^ 2 := by nlinarith
          have ht₀ : (t₀ : ℝ) = max 0 η + |p.2| := rfl
          calc η = Real.sqrt (η ^ 2) := (Real.sqrt_sq hη0).symm
            _ ≤ Real.sqrt (‖toEucl p.1 + W t₀ ω‖ ^ 2 + (p.2 + (t₀ : ℝ)) ^ 2) := by
              apply Real.sqrt_le_sqrt; rw [ht₀]; linarith [sq_nonneg ‖toEucl p.1 + W t₀ ω‖]
        · exact (le_of_lt (not_le.mp hη0)).trans (Real.sqrt_nonneg _)
      have hA1_gt_h : ∀ s ∈ A1, h ≤ s := fun s hs => by
        by_contra hlt
        exact not_le_of_gt (hstay s (le_of_lt (not_le.mp hlt))) hs
      have hA2_ne : A2.Nonempty := by
        obtain ⟨s, hs⟩ := hA1_ne
        have hle := hA1_gt_h s hs
        refine ⟨s - h, ?_⟩
        change η ≤ stNorm (toEucl p.1 + W (h + (s - h)) ω, p.2 + ((h + (s - h) : ℝ≥0) : ℝ))
        rw [add_tsub_cancel_of_le hle]
        exact hs
      have hA2_closed : IsClosed A2 := by
        unfold A2
        refine isClosed_le continuous_const (continuous_stNorm.comp ?_)
        refine (continuous_const.add (hcont.comp (continuous_const.add continuous_id))).prodMk ?_
        exact continuous_const.add (NNReal.continuous_coe.comp (continuous_const.add continuous_id))
      apply le_antisymm
      · have hmem2 : sInf A2 ∈ A2 := hA2_closed.csInf_mem hA2_ne (OrderBot.bddBelow A2)
        exact csInf_le (OrderBot.bddBelow A1) hmem2
      · refine le_csInf hA1_ne fun s hs => ?_
        have hle := hA1_gt_h s hs
        have hmem : s - h ∈ A2 := by
          change η ≤ stNorm (toEucl p.1 + W (h + (s - h)) ω, p.2 + ((h + (s - h) : ℝ≥0) : ℝ))
          rw [add_tsub_cancel_of_le hle]
          exact hs
        have hle2 : sInf A2 ≤ s - h := csInf_le (OrderBot.bddBelow A2) hmem
        calc h + sInf A2 ≤ h + (s - h) := by gcongr
          _ = s := add_tsub_cancel_of_le hle
    rw [hdelay_shift]
    congr 1
    ext i
    · change (toEucl p.1).ofLp i + (W (h + _) ω).ofLp i =
        ((toEucl p.1).ofLp i + (W h ω).ofLp i) + ((W (h + _) ω).ofLp i - (W h ω).ofLp i)
      ring
    · push_cast; ring
  have hmY_all : AEMeasurable (fun ω i => Y i ω) P := aemeasurable_pi_lambda _ hmY
  have hmX_all : AEMeasurable (fun ω i => X i ω) P := aemeasurable_pi_lambda _ hmX
  have hmW_all : AEMeasurable (fun ω (i : Fin n) (q : ℚ≥0) => W (q : ℝ≥0) ω i) P :=
    aemeasurable_pi_lambda _ fun i => aemeasurable_pi_lambda _ fun q => (hW.1 i).aemeasurable _
  have hE_good_nm : NullMeasurableSet E_good P := hmY_all.nullMeasurable hGoodY_meas
  let μX : Measure (Fin n → ℚ≥0 → ℝ) := P.map (fun ω i => X i ω)
  let μY : Measure (Fin n → ℝ × ({q : ℚ≥0 // (q : ℝ≥0) ≤ h} → ℝ)) := P.map (fun ω i => Y i ω)
  have : IsProbabilityMeasure μX := Measure.isProbabilityMeasure_map hmX_all
  have : IsProbabilityMeasure μY := Measure.isProbabilityMeasure_map hmY_all
  let Φ : (Fin n → ℚ≥0 → ℝ) × (Fin n → ℝ × ({q : ℚ≥0 // (q : ℝ≥0) ≤ h} → ℝ)) → ℝ :=
    fun xy => GoodY.indicator
      (fun y => ratExitVal η M ft (fun i => p.1 i + (y i).1, p.2 + (h : ℝ)) xy.1) xy.2
  have hΦ_meas : Measurable Φ := by
    have hbase : Measurable (fun xy : (Fin n → ℚ≥0 → ℝ) × (Fin n → ℝ × ({q : ℚ≥0 // (q : ℝ≥0) ≤ h} → ℝ)) =>
        ratExitVal η M ft (fun i => p.1 i + (xy.2 i).1, p.2 + (h : ℝ)) xy.1) := by
      refine measurable_ratExitVal_comp η M hft ?_ measurable_fst
      refine Measurable.prodMk ?_ measurable_const
      exact measurable_pi_lambda _ fun i =>
        measurable_const.add (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))
    have hset : MeasurableSet ((Set.univ : Set (Fin n → ℚ≥0 → ℝ)) ×ˢ GoodY) :=
      MeasurableSet.univ.prod hGoodY_meas
    have hΦ_eq : Φ = ((Set.univ : Set (Fin n → ℚ≥0 → ℝ)) ×ˢ GoodY).indicator
        (fun xy => ratExitVal η M ft (fun i => p.1 i + (xy.2 i).1, p.2 + (h : ℝ)) xy.1) := by
      funext ⟨x, y⟩
      by_cases hy : y ∈ GoodY <;> simp [Φ, hy]
    rw [hΦ_eq]
    exact hbase.indicator hset
  have hΦ_bound : ∀ xy, |Φ xy| ≤ M := by
    rintro ⟨x, y⟩
    by_cases hy : y ∈ GoodY
    · simp only [Φ, Set.indicator_of_mem hy]
      exact ratExitVal_bound η M hM hbound _ _
    · simp only [Φ, Set.indicator_of_notMem hy, abs_zero]
      exact hM
  have hΦ_int : Integrable Φ (μX.prod μY) :=
    Integrable.of_bound hΦ_meas.aestronglyMeasurable M (ae_of_all _ fun xy => by simpa [Real.norm_eq_abs] using hΦ_bound xy)
  have hgood_eq :
      ∫ ω, E_good.indicator (fun ω => ratExitVal η M ft p (fun i q => W (q : ℝ≥0) ω i)) ω ∂P =
      ∫ ω, E_good.indicator (fun ω => coordF P W η M ft (fun i => p.1 i + W h ω i, p.2 + (h : ℝ))) ω ∂P := by
    have h1 : ∫ ω, E_good.indicator (fun ω => ratExitVal η M ft p (fun i q => W (q : ℝ≥0) ω i)) ω ∂P =
        ∫ ω, Φ (fun i => X i ω, fun i => Y i ω) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hshift_eq] with ω hω
      by_cases hg : ω ∈ E_good
      · simp only [Set.indicator_of_mem hg, Φ]
        have hy : (fun i => Y i ω) ∈ GoodY := hg
        rw [Set.indicator_of_mem hy]
        exact hω hg
      · simp only [Set.indicator_of_notMem hg, Φ]
        have hy : (fun i => Y i ω) ∉ GoodY := hg
        rw [Set.indicator_of_notMem hy]
    rw [h1, ← integral_map (hmX_all.prodMk hmY_all) hΦ_meas.aestronglyMeasurable, hmap_prod,
        integral_prod_symm Φ hΦ_int]
    have hinner : ∀ y : Fin n → ℝ × ({q : ℚ≥0 // (q : ℝ≥0) ≤ h} → ℝ),
        ∫ x, Φ (x, y) ∂μX =
        GoodY.indicator (fun y => coordF P W η M ft (fun i => p.1 i + (y i).1, p.2 + (h : ℝ))) y := by
      intro y
      by_cases hy : y ∈ GoodY
      · simp only [Φ, Set.indicator_of_mem hy]
        unfold μX coordF
        rw [hlaw_X]
        have hm_u : Measurable (fun u : Fin n → ℚ≥0 → ℝ =>
            ratExitVal η M ft (fun i => p.1 i + (y i).1, p.2 + (h : ℝ)) u) :=
          measurable_ratExitVal_snd η M hft (fun i => p.1 i + (y i).1, p.2 + (h : ℝ))
        exact integral_map hmW_all hm_u.aestronglyMeasurable
      · simp [Φ, hy]
    simp_rw [hinner]
    have hm_rhs : Measurable (GoodY.indicator fun y : Fin n → ℝ × ({q : ℚ≥0 // (q : ℝ≥0) ≤ h} → ℝ) =>
        coordF P W η M ft (fun i => p.1 i + (y i).1, p.2 + (h : ℝ))) := by
      refine Measurable.indicator ?_ hGoodY_meas
      refine (measurable_coordF hW hM hft hbound).comp (Measurable.prodMk ?_ measurable_const)
      exact measurable_pi_lambda _ fun i => measurable_const.add (measurable_fst.comp (measurable_pi_apply i))
    rw [integral_map hmY_all hm_rhs.aestronglyMeasurable]
    congr 1
  -- Step 3: Rewrite `∫ z, gaussProdPDF n h z * coordF ...` as `∫ ω, coordF (p.1 + W h ω, p.2 + h) ∂P`
  have hWh_iIndep : iIndepFun (fun i ω => W h ω i) P :=
    hW.2.comp (fun _ f => f h) (fun _ => measurable_pi_apply h)
  have hmWh : ∀ i : Fin n, AEMeasurable (fun ω => W h ω i) P := fun i => (hW.1 i).aemeasurable h
  have hWh_law : P.map (fun ω i => W h ω i) = Measure.pi (fun _ : Fin n => gaussianReal 0 h) := by
    rw [hWh_iIndep.map_fun_eq_pi_map hmWh]
    congr 1; funext i
    exact ((hW.1 i).hasLaw_eval h).map_eq
  have hh_ne : h ≠ 0 := by exact_mod_cast hh.ne'
  have hgauss_eq :
      ∫ z : Fin n → ℝ, gaussProdPDF n h z * coordF P W η M ft (fun i => p.1 i + z i, p.2 + (h : ℝ)) ∂volume =
      ∫ ω, coordF P W η M ft (fun i => p.1 i + W h ω i, p.2 + (h : ℝ)) ∂P := by
    rw [← integral_pi_gaussianReal hh_ne, ← hWh_law]
    have hm_g : Measurable (fun z : Fin n → ℝ => coordF P W η M ft (fun i => p.1 i + z i, p.2 + (h : ℝ))) :=
      (measurable_coordF hW hM hft hbound).comp
        ((measurable_pi_lambda _ fun i => measurable_const.add (measurable_pi_apply i)).prodMk measurable_const)
    exact integral_map (aemeasurable_pi_lambda _ hmWh) hm_g.aestronglyMeasurable
  rw [hgauss_eq]
  -- Step 4: Bound difference by `2 * M * (P E_goodᶜ).toReal`
  let g1 : Ω → ℝ := fun ω => ratExitVal η M ft p (fun i (q : ℚ≥0) => W (q : ℝ≥0) ω i)
  let g2 : Ω → ℝ := fun ω => coordF P W η M ft (fun i => p.1 i + W h ω i, p.2 + (h : ℝ))
  have hg1_int : Integrable g1 P := by
    have hm : AEMeasurable g1 P :=
      aemeasurable_ratExitVal_snd η M hft p hmW_all
    exact Integrable.of_bound hm.aestronglyMeasurable M
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using ratExitVal_bound η M hM hbound p _)
  have hg2_int : Integrable g2 P := by
    have hm : AEMeasurable g2 P :=
      ((measurable_coordF hW hM hft hbound).comp
        ((measurable_pi_lambda _ fun i => measurable_const.add (measurable_pi_apply i)).prodMk measurable_const)).comp_aemeasurable
        (aemeasurable_pi_lambda _ hmWh)
    exact Integrable.of_bound hm.aestronglyMeasurable M
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using coordF_bound hM hbound _)
  have hdiff_eq : coordF P W η M ft p - ∫ ω, g2 ω ∂P =
      ∫ ω, E_goodᶜ.indicator (fun ω => g1 ω - g2 ω) ω ∂P := by
    have hsplit1 : ∫ ω, g1 ω ∂P =
        (∫ ω, E_good.indicator g1 ω ∂P) + (∫ ω, E_goodᶜ.indicator g1 ω ∂P) := by
      rw [← integral_add (hg1_int.indicator₀ hE_good_nm) (hg1_int.indicator₀ hE_good_nm.compl)]
      congr 1; funext ω; exact (congr_fun (Set.indicator_self_add_compl E_good g1) ω).symm
    have hsplit2 : ∫ ω, g2 ω ∂P =
        (∫ ω, E_good.indicator g2 ω ∂P) + (∫ ω, E_goodᶜ.indicator g2 ω ∂P) := by
      rw [← integral_add (hg2_int.indicator₀ hE_good_nm) (hg2_int.indicator₀ hE_good_nm.compl)]
      congr 1; funext ω; exact (congr_fun (Set.indicator_self_add_compl E_good g2) ω).symm
    change (∫ ω, g1 ω ∂P) - (∫ ω, g2 ω ∂P) = _
    rw [hsplit1, hsplit2, hgood_eq]
    have hsub : (∫ ω, E_goodᶜ.indicator g1 ω ∂P) - (∫ ω, E_goodᶜ.indicator g2 ω ∂P) =
        ∫ ω, E_goodᶜ.indicator (fun ω => g1 ω - g2 ω) ω ∂P := by
      rw [← integral_sub (hg1_int.indicator₀ hE_good_nm.compl) (hg2_int.indicator₀ hE_good_nm.compl)]
      congr 1; funext ω
      by_cases hω : ω ∈ E_goodᶜ <;> simp [hω]
    linarith
  rw [hdiff_eq]
  have hbound_diff : |∫ ω, E_goodᶜ.indicator (fun ω => g1 ω - g2 ω) ω ∂P| ≤
      2 * M * (P E_goodᶜ).toReal := by
    calc |∫ ω, E_goodᶜ.indicator (fun ω => g1 ω - g2 ω) ω ∂P|
        ≤ ∫ ω, |E_goodᶜ.indicator (fun ω => g1 ω - g2 ω) ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, E_goodᶜ.indicator (fun _ => 2 * M) ω ∂P := by
          refine integral_mono (((hg1_int.sub hg2_int).indicator₀ hE_good_nm.compl).abs)
            ((integrable_const (2 * M)).indicator₀ hE_good_nm.compl) fun ω => ?_
          by_cases hω : ω ∈ E_goodᶜ
          · simp only [Set.indicator_of_mem hω]
            have h1 := ratExitVal_bound η M hM hbound p (fun i q => W (q : ℝ≥0) ω i)
            have h2 := coordF_bound (P := P) (W := W) (η := η) hM hbound (fun i => p.1 i + W h ω i, p.2 + (h : ℝ))
            calc |g1 ω - g2 ω| ≤ |g1 ω| + |g2 ω| := abs_sub _ _
              _ ≤ M + M := add_le_add h1 h2
              _ = 2 * M := by ring
          · simp [Set.indicator_of_notMem hω]
      _ = 2 * M * (P E_goodᶜ).toReal := by
          rw [integral_indicator₀ hE_good_nm.compl, setIntegral_const, smul_eq_mul, mul_comm]
          rfl
  -- Step 5: Bound `(P E_goodᶜ).toReal` by union over `i : Fin n` + 1D Etemadi bound
  have hEc_sub : E_goodᶜ ⊆ ⋃ i : Fin n, {ω | ∃ q : ℚ≥0, (q : ℝ≥0) ≤ h ∧ a ≤ |W (q : ℝ≥0) ω i|} := by
    intro ω hω
    simp only [E_good, GoodY, mem_compl_iff, mem_preimage, mem_ofPred_eq, not_forall, not_lt] at hω
    rcases hω with ⟨i, q, hqa⟩
    exact Set.mem_iUnion.mpr ⟨i, q.1, q.2, hqa⟩
  have hEc_bound : (P E_goodᶜ).toReal ≤ (n : ℝ) * (512 * (h : ℝ) ^ 2 / a ^ 4) := by
    have h1 : P E_goodᶜ ≤ ∑ i : Fin n, P {ω | ∃ q : ℚ≥0, (q : ℝ≥0) ≤ h ∧ a ≤ |W (q : ℝ≥0) ω i|} :=
      (measure_mono hEc_sub).trans (measure_iUnion_fintype_le P _)
    have h2 : (P E_goodᶜ).toReal ≤ ∑ i : Fin n,
        (P {ω | ∃ q : ℚ≥0, (q : ℝ≥0) ≤ h ∧ a ≤ |W (q : ℝ≥0) ω i|}).toReal := by
      have hne : ∑ i : Fin n, P {ω | ∃ q : ℚ≥0, (q : ℝ≥0) ≤ h ∧ a ≤ |W (q : ℝ≥0) ω i|} ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top P _
      have := ENNReal.toReal_mono hne h1
      rwa [ENNReal.toReal_sum (fun i _ => measure_ne_top P _)] at this
    calc (P E_goodᶜ).toReal
        ≤ ∑ i : Fin n, (P {ω | ∃ q : ℚ≥0, (q : ℝ≥0) ≤ h ∧ a ≤ |W (q : ℝ≥0) ω i|}).toReal := h2
      _ ≤ ∑ _i : Fin n, (512 * (h : ℝ) ^ 2 / a ^ 4) :=
          Finset.sum_le_sum fun i _ => isPreBrownianReal_rat_sup_bound (hW.1 i).toIsPreBrownianReal hh ha
      _ = (n : ℝ) * (512 * (h : ℝ) ^ 2 / a ^ 4) := by simp
  calc |∫ ω, E_goodᶜ.indicator (fun ω => g1 ω - g2 ω) ω ∂P|
      ≤ 2 * M * (P E_goodᶜ).toReal := hbound_diff
    _ ≤ 2 * M * ((n : ℝ) * (512 * (h : ℝ) ^ 2 / a ^ 4)) :=
        mul_le_mul_of_nonneg_left hEc_bound (by positivity)

/-- `n`-D Gaussian tail bound on `{z | ∃ i, ρ ≤ |z i|}`: `O(h²)`. -/
lemma gaussProdPDF_tail_bound (n : ℕ) {h : ℝ≥0} (hh : 0 < (h : ℝ)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ z in {z : Fin n → ℝ | ∃ i : Fin n, ρ ≤ |z i|}, gaussProdPDF n h z ∂volume ≤
      (n : ℝ) * (16 * (h : ℝ) ^ 2 / ρ ^ 4) := by
  have hh_ne : h ≠ 0 := by exact_mod_cast hh.ne'
  let S : Set (Fin n → ℝ) := {z | ∃ i : Fin n, ρ ≤ |z i|}
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋃ i : Fin n, {z : Fin n → ℝ | ρ ≤ |z i|} := by ext z; simp [S]
    rw [heq]
    exact MeasurableSet.iUnion fun i =>
      measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_pi_apply i))
  have hEq : ∫ z in S, gaussProdPDF n h z ∂volume =
      (Measure.pi (fun _ : Fin n => gaussianReal 0 h) S).toReal := by
    have h1 := integral_pi_gaussianReal (n := n) hh_ne (S.indicator (fun _ => (1 : ℝ)))
    have h2 : ∫ z : Fin n → ℝ, S.indicator (fun _ => (1 : ℝ)) z
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 h) =
        (Measure.pi (fun _ : Fin n => gaussianReal 0 h) S).toReal := by
      rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one]; rfl
    rw [← h2, h1, ← integral_indicator hS_meas]
    congr 1; funext z
    by_cases hz : z ∈ S <;> simp [hz]
  rw [hEq]
  have hS_eq : S = ⋃ i : Fin n, {z : Fin n → ℝ | ρ ≤ |z i|} := by ext z; simp [S]
  rw [hS_eq]
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => gaussianReal 0 h
  have h1 : μ (⋃ i : Fin n, {z : Fin n → ℝ | ρ ≤ |z i|}) ≤
      ∑ i : Fin n, μ {z : Fin n → ℝ | ρ ≤ |z i|} := measure_iUnion_fintype_le μ _
  have hne : ∑ i : Fin n, μ {z : Fin n → ℝ | ρ ≤ |z i|} ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top μ _
  have h2 := ENNReal.toReal_mono hne h1
  rw [ENNReal.toReal_sum (fun i _ => measure_ne_top μ _)] at h2
  have hcoord : ∀ i : Fin n, μ {z : Fin n → ℝ | ρ ≤ |z i|} = gaussianReal 0 h {x : ℝ | ρ ≤ |x|} := by
    intro i
    have hset : {z : Fin n → ℝ | ρ ≤ |z i|} =
        Set.univ.pi (fun j => if j = i then {x : ℝ | ρ ≤ |x|} else Set.univ) := by
      ext z; simp
    rw [hset, Measure.pi_pi]
    have hprod : ∏ j : Fin n, gaussianReal 0 h (if j = i then {x : ℝ | ρ ≤ |x|} else Set.univ) =
        gaussianReal 0 h {x : ℝ | ρ ≤ |x|} := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    exact hprod
  simp_rw [hcoord] at h2
  calc (μ (⋃ i : Fin n, {z : Fin n → ℝ | ρ ≤ |z i|})).toReal
      ≤ ∑ _i : Fin n, (gaussianReal 0 h {x : ℝ | ρ ≤ |x|}).toReal := h2
    _ ≤ ∑ _i : Fin n, (16 * (h : ℝ) ^ 2 / ρ ^ 4) :=
        Finset.sum_le_sum fun _ _ => gaussianReal_abs_ge_le_sq le_rfl hh hρ
    _ = (n : ℝ) * (16 * (h : ℝ) ^ 2 / ρ ^ 4) := by simp

/-! ### Section 3: Heat kernel calculus, heat semigroup, and weak backward heat equation -/

lemma inv_pow_mul_exp_neg_div_le (k : ℕ) {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    τ⁻¹ ^ k * Real.exp (-(c / τ)) ≤ (k.factorial : ℝ) / c ^ k := by
  have h1 : (c / τ) ^ k / (k.factorial : ℝ) ≤ Real.exp (c / τ) :=
    Real.pow_div_factorial_le_exp (c / τ) (by positivity) k
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpos : 0 < (c / τ) ^ k / (k.factorial : ℝ) := by positivity
  have hexp : Real.exp (-(c / τ)) ≤ (k.factorial : ℝ) / (c / τ) ^ k := by
    rw [Real.exp_neg]
    calc (Real.exp (c / τ))⁻¹ ≤ ((c / τ) ^ k / (k.factorial : ℝ))⁻¹ :=
          inv_anti₀ hpos h1
      _ = (k.factorial : ℝ) / (c / τ) ^ k := by rw [inv_div]
  calc τ⁻¹ ^ k * Real.exp (-(c / τ))
      ≤ τ⁻¹ ^ k * ((k.factorial : ℝ) / (c / τ) ^ k) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (k.factorial : ℝ) / c ^ k := by
        rw [div_pow, inv_pow]
        field_simp [hc.ne', hτ.ne']

lemma sq_mul_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) (x : ℝ) :
    x ^ 2 * Real.exp (-a * x ^ 2) ≤ (2 / a) * Real.exp (-(a / 2) * x ^ 2) := by
  have h1 : (a / 2) * x ^ 2 ≤ Real.exp ((a / 2) * x ^ 2) := by
    linarith [Real.add_one_le_exp ((a / 2) * x ^ 2)]
  have h2 : (a / 2) * x ^ 2 * Real.exp (-a * x ^ 2) ≤
      Real.exp ((a / 2) * x ^ 2) * Real.exp (-a * x ^ 2) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  rw [← Real.exp_add] at h2
  have hexp_eq : (a / 2) * x ^ 2 + -a * x ^ 2 = -(a / 2) * x ^ 2 := by ring
  rw [hexp_eq] at h2
  have h3 : x ^ 2 * Real.exp (-a * x ^ 2) =
      (2 / a) * ((a / 2) * x ^ 2 * Real.exp (-a * x ^ 2)) := by
    field_simp [ha.ne']
  rw [h3]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

lemma abs_mul_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |x| * Real.exp (-a * x ^ 2) ≤ (1 + 2 / a) * Real.exp (-(a / 2) * x ^ 2) := by
  have hle : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  have hexp_le : Real.exp (-a * x ^ 2) ≤ Real.exp (-(a / 2) * x ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg x]
  calc |x| * Real.exp (-a * x ^ 2)
      ≤ (1 + x ^ 2) * Real.exp (-a * x ^ 2) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = Real.exp (-a * x ^ 2) + x ^ 2 * Real.exp (-a * x ^ 2) := by ring
    _ ≤ Real.exp (-(a / 2) * x ^ 2) + (2 / a) * Real.exp (-(a / 2) * x ^ 2) :=
        add_le_add hexp_le (sq_mul_exp_neg_mul_sq_le ha x)
    _ = (1 + 2 / a) * Real.exp (-(a / 2) * x ^ 2) := by ring

/-- Space-time Lebesgue translation invariance helpers on `(Fin n → ℝ) × ℝ`. -/
lemma measurePreserving_sub_right_st {n : ℕ} (v : (Fin n → ℝ) × ℝ) :
    MeasurePreserving (fun p : (Fin n → ℝ) × ℝ => p - v) volume volume :=
  (measurePreserving_sub_right (volume : Measure (Fin n → ℝ)) v.1).prod
    (measurePreserving_sub_right (volume : Measure ℝ) v.2)

lemma measurePreserving_add_right_st {n : ℕ} (v : (Fin n → ℝ) × ℝ) :
    MeasurePreserving (fun p : (Fin n → ℝ) × ℝ => p + v) volume volume :=
  (measurePreserving_add_right (volume : Measure (Fin n → ℝ)) v.1).prod
    (measurePreserving_add_right (volume : Measure ℝ) v.2)

lemma measurePreserving_sub_left_st {n : ℕ} (v : (Fin n → ℝ) × ℝ) :
    MeasurePreserving (fun p : (Fin n → ℝ) × ℝ => v - p) volume volume :=
  ((volume : Measure (Fin n → ℝ)).measurePreserving_sub_left v.1).prod
    ((volume : Measure ℝ).measurePreserving_sub_left v.2)

lemma integrable_comp_sub_right_st {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ}
    (hf : Integrable f volume) (v : (Fin n → ℝ) × ℝ) :
    Integrable (fun p : (Fin n → ℝ) × ℝ => f (p - v)) volume :=
  (measurePreserving_sub_right_st v).integrable_comp_emb
    (Homeomorph.subRight v).measurableEmbedding |>.mpr hf

lemma integral_sub_right_st {n : ℕ} (f : (Fin n → ℝ) × ℝ → ℝ) (v : (Fin n → ℝ) × ℝ) :
    ∫ p : (Fin n → ℝ) × ℝ, f (p - v) = ∫ p : (Fin n → ℝ) × ℝ, f p :=
  (measurePreserving_sub_right_st v).integral_comp
    (Homeomorph.subRight v).measurableEmbedding f

lemma integral_add_right_st {n : ℕ} (f : (Fin n → ℝ) × ℝ → ℝ) (v : (Fin n → ℝ) × ℝ) :
    ∫ p : (Fin n → ℝ) × ℝ, f (p + v) = ∫ p : (Fin n → ℝ) × ℝ, f p :=
  (measurePreserving_add_right_st v).integral_comp
    (Homeomorph.addRight v).measurableEmbedding f

lemma integral_sub_left_st {n : ℕ} (f : (Fin n → ℝ) × ℝ → ℝ) (v : (Fin n → ℝ) × ℝ) :
    ∫ p : (Fin n → ℝ) × ℝ, f (v - p) = ∫ p : (Fin n → ℝ) × ℝ, f p :=
  (measurePreserving_sub_left_st v).integral_comp
    (Homeomorph.subLeft v).measurableEmbedding f

/-- 1D heat kernel `(2πr)^{-1/2} exp(-x² / (2r))`. -/
noncomputable def hk1 (r x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * r))⁻¹ * Real.exp (-(x ^ 2 / (2 * r)))

/-- First spatial derivative `∂_x hk1`. -/
noncomputable def hk1_dx (r x : ℝ) : ℝ :=
  -(x / r) * hk1 r x

/-- Second spatial derivative `∂_x² hk1`. -/
noncomputable def hk1_dxx (r x : ℝ) : ℝ :=
  ((x ^ 2 - r) / r ^ 2) * hk1 r x

/-- `n`-dimensional product heat kernel. -/
noncomputable def hkN (n : ℕ) (r : ℝ) (z : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, hk1 r (z i)

lemma hk1_pos {r : ℝ} (hr : 0 < r) (x : ℝ) : 0 < hk1 r x := by
  unfold hk1
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

lemma hk1_nonneg (r x : ℝ) : 0 ≤ hk1 r x := by
  unfold hk1
  positivity

lemma hkN_nonneg (n : ℕ) (r : ℝ) (z : Fin n → ℝ) : 0 ≤ hkN n r z :=
  Finset.prod_nonneg fun i _ => hk1_nonneg r (z i)

lemma hk1_eq_gaussianPDFReal (h : ℝ≥0) (x : ℝ) :
    hk1 (h : ℝ) x = gaussianPDFReal 0 h x := by
  simp [hk1, gaussianPDFReal, neg_div]

lemma hkN_eq_gaussProdPDF (n : ℕ) (h : ℝ≥0) (z : Fin n → ℝ) :
    hkN n (h : ℝ) z = gaussProdPDF n h z := by
  unfold hkN gaussProdPDF
  refine Finset.prod_congr rfl fun i _ => hk1_eq_gaussianPDFReal h (z i)

lemma continuous_hk1_x (r : ℝ) : Continuous (hk1 r) := by
  unfold hk1
  fun_prop

lemma continuous_hk1_dx_x (r : ℝ) : Continuous (hk1_dx r) := by
  unfold hk1_dx
  exact (continuous_id.div_const r).neg.mul (continuous_hk1_x r)

lemma continuous_hk1_dxx_x (r : ℝ) : Continuous (hk1_dxx r) := by
  unfold hk1_dxx
  exact (((continuous_pow 2).sub continuous_const).div_const (r ^ 2)).mul (continuous_hk1_x r)

lemma continuous_hkN_z (n : ℕ) (r : ℝ) : Continuous (hkN n r) := by
  unfold hkN
  exact continuous_finsetProd _ fun i _ => (continuous_hk1_x r).comp (continuous_apply i)

lemma integrable_exp_neg_div_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => Real.exp (-(x ^ 2 / b))) volume := by
  have heq : (fun x : ℝ => Real.exp (-(x ^ 2 / b))) = fun x : ℝ => Real.exp (-(1 / b) * x ^ 2) := by
    funext x; congr 1; ring
  rw [heq]
  exact integrable_exp_neg_mul_sq (by positivity)

lemma integrable_hk1 {r : ℝ} (hr : 0 < r) : Integrable (hk1 r) volume := by
  unfold hk1
  exact (integrable_exp_neg_div_sq (by positivity : 0 < 2 * r)).const_mul _

lemma integral_hk1_eq_one {r : ℝ} (hr : 0 < r) : ∫ x : ℝ, hk1 r x = 1 := by
  unfold hk1
  rw [integral_const_mul]
  have heq : (fun x : ℝ => Real.exp (-(x ^ 2 / (2 * r)))) =
      fun x : ℝ => Real.exp (-(1 / (2 * r)) * x ^ 2) := by
    funext x; congr 1; ring
  rw [heq, integral_gaussian (1 / (2 * r))]
  have hdiv : Real.pi / (1 / (2 * r)) = 2 * Real.pi * r := by field_simp
  rw [hdiv]
  have hpos : 0 < Real.sqrt (2 * Real.pi * r) := Real.sqrt_pos.mpr (by positivity)
  exact inv_mul_cancel₀ hpos.ne'

lemma integrable_hk1_dx {r : ℝ} (hr : 0 < r) : Integrable (hk1_dx r) volume := by
  have hdom : Integrable (fun x : ℝ =>
      r⁻¹ * (Real.sqrt (2 * Real.pi * r))⁻¹ * (1 + 4 * r) * Real.exp (-(1 / (4 * r)) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * r))).const_mul _
  refine hdom.mono' (continuous_hk1_dx_x r).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  unfold hk1_dx hk1
  rw [abs_mul, abs_neg, abs_div, abs_of_pos hr, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_of_pos (Real.exp_pos _)]
  have h1 := abs_mul_exp_neg_mul_sq_le (a := 1 / (2 * r)) (by positivity) x
  have h2 : 1 + 2 / (1 / (2 * r)) = 1 + 4 * r := by field_simp [hr.ne']; ring
  have h3 : (1 / (2 * r)) / 2 = 1 / (4 * r) := by ring
  have h4 : -(x ^ 2 / (2 * r)) = -(1 / (2 * r)) * x ^ 2 := by ring
  rw [h2, h3] at h1
  rw [h4]
  have hcoeff : 0 ≤ r⁻¹ * (Real.sqrt (2 * Real.pi * r))⁻¹ := by positivity
  calc |x| / r * ((Real.sqrt (2 * Real.pi * r))⁻¹ * Real.exp (-(1 / (2 * r)) * x ^ 2))
      = (r⁻¹ * (Real.sqrt (2 * Real.pi * r))⁻¹) * (|x| * Real.exp (-(1 / (2 * r)) * x ^ 2)) := by
        ring
    _ ≤ (r⁻¹ * (Real.sqrt (2 * Real.pi * r))⁻¹) * ((1 + 4 * r) * Real.exp (-(1 / (4 * r)) * x ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 hcoeff
    _ = r⁻¹ * (Real.sqrt (2 * Real.pi * r))⁻¹ * (1 + 4 * r) * Real.exp (-(1 / (4 * r)) * x ^ 2) := by
        ring

lemma integrable_hk1_dxx {r : ℝ} (hr : 0 < r) : Integrable (hk1_dxx r) volume := by
  have hdom : Integrable (fun x : ℝ =>
      (r ^ 2)⁻¹ * (Real.sqrt (2 * Real.pi * r))⁻¹ * (5 * r) * Real.exp (-(1 / (4 * r)) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * r))).const_mul _
  refine hdom.mono' (continuous_hk1_dxx_x r).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  unfold hk1_dxx hk1
  rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hr), abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_of_pos (Real.exp_pos _)]
  have htri : |x ^ 2 - r| ≤ x ^ 2 + r := by
    calc |x ^ 2 - r| ≤ |x ^ 2| + |r| := abs_sub _ _
      _ = x ^ 2 + r := by rw [abs_of_nonneg (sq_nonneg _), abs_of_pos hr]
  have h1 := sq_mul_exp_neg_mul_sq_le (a := 1 / (2 * r)) (by positivity) x
  have h2 : 2 / (1 / (2 * r)) = 4 * r := by field_simp [hr.ne']; ring
  have h3 : (1 / (2 * r)) / 2 = 1 / (4 * r) := by ring
  have h4 : -(x ^ 2 / (2 * r)) = -(1 / (2 * r)) * x ^ 2 := by ring
  rw [h2, h3] at h1
  rw [h4]
  have hexp_le : Real.exp (-(1 / (2 * r)) * x ^ 2) ≤ Real.exp (-(1 / (4 * r)) * x ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hdiv : 1 / (4 * r) ≤ 1 / (2 * r) := by
      rw [one_div_le_one_div (by positivity) (by positivity)]; linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv (sq_nonneg x)
    linarith
  have hsum : (x ^ 2 + r) * Real.exp (-(1 / (2 * r)) * x ^ 2) ≤
      (5 * r) * Real.exp (-(1 / (4 * r)) * x ^ 2) := by
    calc (x ^ 2 + r) * Real.exp (-(1 / (2 * r)) * x ^ 2)
        = x ^ 2 * Real.exp (-(1 / (2 * r)) * x ^ 2) + r * Real.exp (-(1 / (2 * r)) * x ^ 2) := by ring
      _ ≤ (4 * r) * Real.exp (-(1 / (4 * r)) * x ^ 2) + r * Real.exp (-(1 / (4 * r)) * x ^ 2) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left hexp_le hr.le)
      _ = (5 * r) * Real.exp (-(1 / (4 * r)) * x ^ 2) := by ring
  have hcoeff : 0 ≤ (r ^ 2)⁻¹ * (Real.sqrt (2 * Real.pi * r))⁻¹ := by positivity
  calc |x ^ 2 - r| / r ^ 2 * ((Real.sqrt (2 * Real.pi * r))⁻¹ * Real.exp (-(1 / (2 * r)) * x ^ 2))
      = ((r ^ 2)⁻¹ * (Real.sqrt (2 * Real.pi * r))⁻¹) *
          (|x ^ 2 - r| * Real.exp (-(1 / (2 * r)) * x ^ 2)) := by ring
    _ ≤ ((r ^ 2)⁻¹ * (Real.sqrt (2 * Real.pi * r))⁻¹) *
          ((x ^ 2 + r) * Real.exp (-(1 / (2 * r)) * x ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le) hcoeff
    _ ≤ ((r ^ 2)⁻¹ * (Real.sqrt (2 * Real.pi * r))⁻¹) *
          ((5 * r) * Real.exp (-(1 / (4 * r)) * x ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum hcoeff
    _ = (r ^ 2)⁻¹ * (Real.sqrt (2 * Real.pi * r))⁻¹ * (5 * r) * Real.exp (-(1 / (4 * r)) * x ^ 2) := by
        ring

lemma integrable_fin_prod {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hmeas : ∀ i, Measurable (f i)) (hint : ∀ i, Integrable (f i) volume) :
    Integrable (fun z : Fin n → ℝ => ∏ i : Fin n, f i (z i)) volume := by
  refine ⟨(Finset.measurable_prod _ fun i _ => (hmeas i).comp (measurable_pi_apply i)).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have hnorm : ∀ z : Fin n → ℝ, ‖∏ i : Fin n, f i (z i)‖ₑ = ∏ i : Fin n, ‖f i (z i)‖ₑ := by
    intro z
    simp only [Real.enorm_eq_ofReal_abs, Finset.abs_prod,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _)]
  simp_rw [hnorm]
  have hvol : (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) := rfl
  rw [hvol, lintegral_fin_nat_prod_eq_prod (fun i => (hmeas i).enorm)]
  exact ENNReal.prod_lt_top (fun i _ => (hint i).2)

lemma integrable_hkN (n : ℕ) {r : ℝ} (hr : 0 < r) : Integrable (hkN n r) volume :=
  integrable_fin_prod (fun _ => (continuous_hk1_x r).measurable) (fun _ => integrable_hk1 hr)

lemma integral_hkN_eq_one (n : ℕ) {r : ℝ} (hr : 0 < r) : ∫ z : Fin n → ℝ, hkN n r z = 1 := by
  unfold hkN
  rw [integral_fintype_prod_volume_eq_pow, integral_hk1_eq_one hr, one_pow]

lemma hasDerivAt_hk1_x {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (hk1 r) (hk1_dx r x) x := by
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 / (2 * r))) (-(x / r)) x :=
    ((hsq.div_const (2 * r)).neg).congr_deriv (by field_simp [hr.ne'])
  have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi * r))⁻¹
  exact h2.congr_deriv (by unfold hk1_dx hk1; ring)

lemma hasDerivAt_hk1_dx_x {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (hk1_dx r) (hk1_dxx r x) x := by
  have h1 : HasDerivAt (fun t : ℝ => -(t / r)) (-(1 / r)) x :=
    ((hasDerivAt_id x).div_const r).neg
  have h2 := h1.mul (hasDerivAt_hk1_x hr x)
  exact h2.congr_deriv (by unfold hk1_dx hk1_dxx; field_simp [hr.ne']; ring)

lemma hasDerivAt_hk1_r {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (fun t : ℝ => hk1 t x) ((1 / 2) * hk1_dxx r x) r := by
  have h2r : 0 < 2 * r := by positivity
  have h2pir : 0 < 2 * Real.pi * r := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * r) := Real.sqrt_pos.mpr h2pir
  have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) r := by
    simpa using (hasDerivAt_id r).const_mul (2 * Real.pi)
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (2 * Real.pi * t))
      (2 * Real.pi / (2 * Real.sqrt (2 * Real.pi * r))) r :=
    hlin.sqrt h2pir.ne'
  have hinv : HasDerivAt (fun t : ℝ => (Real.sqrt (2 * Real.pi * t))⁻¹)
      (-(2 * Real.pi / (2 * Real.sqrt (2 * Real.pi * r))) / (Real.sqrt (2 * Real.pi * r)) ^ 2) r :=
    hsqrt.inv hsqrt_pos.ne'
  have hlin2 : HasDerivAt (fun t : ℝ => 2 * t) 2 r := by
    simpa using (hasDerivAt_id r).const_mul (2 : ℝ)
  have harg : HasDerivAt (fun t : ℝ => -(x ^ 2 / (2 * t)))
      (x ^ 2 / (2 * r ^ 2)) r :=
    (((hasDerivAt_const r (x ^ 2)).div hlin2 h2r.ne').neg).congr_deriv
      (by field_simp [hr.ne']; ring)
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(x ^ 2 / (2 * t))))
      (Real.exp (-(x ^ 2 / (2 * r))) * (x ^ 2 / (2 * r ^ 2))) r :=
    harg.exp
  have hmul : HasDerivAt (fun t : ℝ => hk1 t x)
      (-(2 * Real.pi / (2 * Real.sqrt (2 * Real.pi * r))) / (Real.sqrt (2 * Real.pi * r)) ^ 2 *
          Real.exp (-(x ^ 2 / (2 * r))) +
        (Real.sqrt (2 * Real.pi * r))⁻¹ *
          (Real.exp (-(x ^ 2 / (2 * r))) * (x ^ 2 / (2 * r ^ 2)))) r := hinv.mul hexp
  refine hmul.congr_deriv ?_
  unfold hk1_dxx hk1
  rw [Real.sq_sqrt h2pir.le]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hr.ne', hsqrt_pos.ne', hpi_ne]
  ring

lemma hasDerivAt_hkN_r (n : ℕ) {r : ℝ} (hr : 0 < r) (z : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => hkN n t z)
      ((1 / 2) * ∑ i : Fin n, hk1_dxx r (z i) * ∏ j ∈ Finset.univ.erase i, hk1 r (z j)) r := by
  have h := HasDerivAt.finsetProd (u := Finset.univ)
    (f := fun (i : Fin n) (t : ℝ) => hk1 t (z i))
    (f' := fun i : Fin n => (1 / 2) * hk1_dxx r (z i))
    (x := r) (fun i _ => hasDerivAt_hk1_r hr (z i))
  have h' : HasDerivAt (fun t : ℝ => hkN n t z)
      (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, hk1 r (z j)) • ((1 / 2) * hk1_dxx r (z i))) r :=
    h.congr_of_eventuallyEq (Eventually.of_forall fun t => by unfold hkN; simp [Finset.prod_apply])
  refine h'.congr_deriv ?_
  simp only [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Uniform bound on `hk1` and `|hk1_dxx|` for `r ∈ Ioo (r₀ / 2) (2 * r₀)`. -/
lemma hk1_loc_bound {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r ∈ Set.Ioo (r₀ / 2) (2 * r₀)) (x : ℝ) :
    hk1 r x ≤ (Real.sqrt (Real.pi * r₀))⁻¹ * Real.exp (-(1 / (8 * r₀)) * x ^ 2) := by
  unfold hk1
  have hr_lo : r₀ / 2 < r := hr.1
  have hr_hi : r < 2 * r₀ := hr.2
  have hr_pos : 0 < r := by linarith
  have h1 : (Real.sqrt (2 * Real.pi * r))⁻¹ ≤ (Real.sqrt (Real.pi * r₀))⁻¹ := by
    apply inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
    apply Real.sqrt_le_sqrt
    nlinarith [Real.pi_pos]
  have h2 : Real.exp (-(x ^ 2 / (2 * r))) ≤ Real.exp (-(1 / (8 * r₀)) * x ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hdiv : 1 / (8 * r₀) ≤ 1 / (2 * r) := by
      rw [one_div_le_one_div (by positivity) (by positivity)]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv (sq_nonneg x)
    linarith [show -(x ^ 2 / (2 * r)) = -(1 / (2 * r)) * x ^ 2 by ring]
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)

lemma hk1_dxx_loc_bound {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r ∈ Set.Ioo (r₀ / 2) (2 * r₀)) (x : ℝ) :
    |hk1_dxx r x| ≤
      (40 / r₀) * (Real.sqrt (Real.pi * r₀))⁻¹ * Real.exp (-(1 / (8 * r₀)) * x ^ 2) := by
  have hr_lo : r₀ / 2 < r := hr.1
  have hr_hi : r < 2 * r₀ := hr.2
  have hr_pos : 0 < r := by linarith
  unfold hk1_dxx
  rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hr_pos), abs_of_nonneg (hk1_nonneg r x)]
  have htri : |x ^ 2 - r| ≤ x ^ 2 + 2 * r₀ := by
    calc |x ^ 2 - r| ≤ |x ^ 2| + |r| := abs_sub _ _
      _ = x ^ 2 + r := by rw [abs_of_nonneg (sq_nonneg _), abs_of_pos hr_pos]
      _ ≤ x ^ 2 + 2 * r₀ := by linarith
  have hinv_r : (r ^ 2)⁻¹ ≤ 4 / r₀ ^ 2 := by
    have hsq : r₀ ^ 2 / 4 ≤ r ^ 2 := by nlinarith
    have hpos : 0 < r₀ ^ 2 / 4 := by positivity
    calc (r ^ 2)⁻¹ ≤ (r₀ ^ 2 / 4)⁻¹ := inv_anti₀ hpos hsq
      _ = 4 / r₀ ^ 2 := by field_simp
  have hhk : hk1 r x ≤ (Real.sqrt (Real.pi * r₀))⁻¹ * Real.exp (-(1 / (4 * r₀)) * x ^ 2) := by
    unfold hk1
    have h1 : (Real.sqrt (2 * Real.pi * r))⁻¹ ≤ (Real.sqrt (Real.pi * r₀))⁻¹ := by
      apply inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
      apply Real.sqrt_le_sqrt
      nlinarith [Real.pi_pos]
    have h2 : Real.exp (-(x ^ 2 / (2 * r))) ≤ Real.exp (-(1 / (4 * r₀)) * x ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hdiv : 1 / (4 * r₀) ≤ 1 / (2 * r) := by
        rw [one_div_le_one_div (by positivity) (by positivity)]
        linarith
      have hmul := mul_le_mul_of_nonneg_right hdiv (sq_nonneg x)
      linarith [show -(x ^ 2 / (2 * r)) = -(1 / (2 * r)) * x ^ 2 by ring]
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
  have hsq_exp := sq_mul_exp_neg_mul_sq_le (a := 1 / (4 * r₀)) (by positivity) x
  have h2 : 2 / (1 / (4 * r₀)) = 8 * r₀ := by field_simp [hr₀.ne']; ring
  have h3 : (1 / (4 * r₀)) / 2 = 1 / (8 * r₀) := by ring
  rw [h2, h3] at hsq_exp
  have hexp_le : Real.exp (-(1 / (4 * r₀)) * x ^ 2) ≤ Real.exp (-(1 / (8 * r₀)) * x ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hdiv : 1 / (8 * r₀) ≤ 1 / (4 * r₀) := by
      rw [one_div_le_one_div (by positivity) (by positivity)]; linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv (sq_nonneg x)
    linarith
  have hsum : (x ^ 2 + 2 * r₀) * Real.exp (-(1 / (4 * r₀)) * x ^ 2) ≤
      (10 * r₀) * Real.exp (-(1 / (8 * r₀)) * x ^ 2) := by
    calc (x ^ 2 + 2 * r₀) * Real.exp (-(1 / (4 * r₀)) * x ^ 2)
        = x ^ 2 * Real.exp (-(1 / (4 * r₀)) * x ^ 2) +
            2 * r₀ * Real.exp (-(1 / (4 * r₀)) * x ^ 2) := by ring
      _ ≤ (8 * r₀) * Real.exp (-(1 / (8 * r₀)) * x ^ 2) +
            2 * r₀ * Real.exp (-(1 / (8 * r₀)) * x ^ 2) :=
          add_le_add hsq_exp (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      _ = (10 * r₀) * Real.exp (-(1 / (8 * r₀)) * x ^ 2) := by ring
  have hcoeff_nn : 0 ≤ (4 / r₀ ^ 2) * (Real.sqrt (Real.pi * r₀))⁻¹ :=
    mul_nonneg (by positivity) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  calc |x ^ 2 - r| / r ^ 2 * hk1 r x
      = (r ^ 2)⁻¹ * (|x ^ 2 - r| * hk1 r x) := by ring
    _ ≤ (4 / r₀ ^ 2) * ((x ^ 2 + 2 * r₀) * ((Real.sqrt (Real.pi * r₀))⁻¹ *
          Real.exp (-(1 / (4 * r₀)) * x ^ 2))) := by
        refine mul_le_mul hinv_r ?_ (mul_nonneg (abs_nonneg _) (hk1_nonneg r x)) (by positivity)
        exact mul_le_mul htri hhk (hk1_nonneg r x) (by positivity)
    _ = (4 / r₀ ^ 2) * (Real.sqrt (Real.pi * r₀))⁻¹ *
          ((x ^ 2 + 2 * r₀) * Real.exp (-(1 / (4 * r₀)) * x ^ 2)) := by ring
    _ ≤ (4 / r₀ ^ 2) * (Real.sqrt (Real.pi * r₀))⁻¹ *
          ((10 * r₀) * Real.exp (-(1 / (8 * r₀)) * x ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum hcoeff_nn
    _ = (40 / r₀) * (Real.sqrt (Real.pi * r₀))⁻¹ * Real.exp (-(1 / (8 * r₀)) * x ^ 2) := by
        field_simp [hr₀.ne']; ring

/-- Coordinate derivatives via `fderiv`. -/
noncomputable def dtDeriv {n : ℕ} (φ : (Fin n → ℝ) × ℝ → ℝ) (p : (Fin n → ℝ) × ℝ) : ℝ :=
  fderiv ℝ φ p (0, 1)

noncomputable def dxDeriv {n : ℕ} (i : Fin n) (φ : (Fin n → ℝ) × ℝ → ℝ)
    (p : (Fin n → ℝ) × ℝ) : ℝ :=
  fderiv ℝ φ p (Pi.single i 1, 0)

noncomputable def dx2Deriv {n : ℕ} (i : Fin n) (φ : (Fin n → ℝ) × ℝ → ℝ)
    (p : (Fin n → ℝ) × ℝ) : ℝ :=
  dxDeriv i (dxDeriv i φ) p

noncomputable def heatAdj {n : ℕ} (φ : (Fin n → ℝ) × ℝ → ℝ) (p : (Fin n → ℝ) × ℝ) : ℝ :=
  -dtDeriv φ p + (1 / 2) * ∑ i : Fin n, dx2Deriv i φ p

/-- Lightweight bundle of compactly supported continuous coordinate derivatives up to order 2
in space and order 1 in time. -/
structure HasHeatDerivs {n : ℕ} (φ : (Fin n → ℝ) × ℝ → ℝ) where
  dt : (Fin n → ℝ) × ℝ → ℝ
  dx : Fin n → (Fin n → ℝ) × ℝ → ℝ
  dxx : Fin n → (Fin n → ℝ) × ℝ → ℝ
  cont : Continuous φ
  supp : HasCompactSupport φ
  dt_cont : Continuous dt
  dt_supp : HasCompactSupport dt
  dx_cont : ∀ i, Continuous (dx i)
  dx_supp : ∀ i, HasCompactSupport (dx i)
  dxx_cont : ∀ i, Continuous (dxx i)
  dxx_supp : ∀ i, HasCompactSupport (dxx i)
  hasDeriv_t : ∀ p, HasDerivAt (fun s => φ (p.1, s)) (dt p) p.2
  hasDeriv_x : ∀ i p, HasDerivAt (fun x => φ (Function.update p.1 i x, p.2)) (dx i p) (p.1 i)
  hasDeriv_xx : ∀ i p, HasDerivAt (fun x => dx i (Function.update p.1 i x, p.2)) (dxx i p) (p.1 i)

noncomputable def HasHeatDerivs.adj {n : ℕ} {φ : (Fin n → ℝ) × ℝ → ℝ}
    (h : HasHeatDerivs φ) (p : (Fin n → ℝ) × ℝ) : ℝ :=
  -h.dt p + (1 / 2) * ∑ i : Fin n, h.dxx i p

lemma HasHeatDerivs.adj_cont {n : ℕ} {φ : (Fin n → ℝ) × ℝ → ℝ} (h : HasHeatDerivs φ) :
    Continuous h.adj :=
  h.dt_cont.neg.add (continuous_const.mul (continuous_finsetSum _ fun i _ => h.dxx_cont i))

lemma HasHeatDerivs.adj_supp {n : ℕ} {φ : (Fin n → ℝ) × ℝ → ℝ} (h : HasHeatDerivs φ) :
    HasCompactSupport h.adj := by
  have hsum : HasCompactSupport (fun p : (Fin n → ℝ) × ℝ => ∑ i : Fin n, h.dxx i p) := by
    have hgen : ∀ s : Finset (Fin n), HasCompactSupport (fun p => ∑ i ∈ s, h.dxx i p) := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        change HasCompactSupport (0 : (Fin n → ℝ) × ℝ → ℝ)
        exact HasCompactSupport.zero
      | cons a s ha ih =>
        have heq : (fun p => ∑ i ∈ Finset.cons a s ha, h.dxx i p) =
            fun p => h.dxx a p + ∑ i ∈ s, h.dxx i p := by
          funext p; exact Finset.sum_cons ha
        rw [heq]
        exact (h.dxx_supp a).add ih
    exact hgen Finset.univ
  have hmul : HasCompactSupport (fun p : (Fin n → ℝ) × ℝ => (1 / 2) * ∑ i : Fin n, h.dxx i p) :=
    hsum.mul_left
  exact h.dt_supp.neg.add hmul

lemma hasDerivAt_dtDeriv {n : ℕ} {φ : (Fin n → ℝ) × ℝ → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (p : (Fin n → ℝ) × ℝ) :
    HasDerivAt (fun s => φ (p.1, s)) (dtDeriv φ p) p.2 := by
  have hf : HasFDerivAt φ (fderiv ℝ φ p) p :=
    (hφ.differentiable (by simp) p).hasFDerivAt
  have hg : HasDerivAt (fun s : ℝ => (p.1, s)) ((0 : Fin n → ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact hf.comp_hasDerivAt p.2 hg

lemma hasDerivAt_dxDeriv {n : ℕ} {φ : (Fin n → ℝ) × ℝ → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (i : Fin n) (p : (Fin n → ℝ) × ℝ) :
    HasDerivAt (fun x => φ (Function.update p.1 i x, p.2)) (dxDeriv i φ p) (p.1 i) := by
  have hf : HasFDerivAt φ (fderiv ℝ φ p) (Function.update p.1 i (p.1 i), p.2) := by
    rw [Function.update_eq_self]
    exact (hφ.differentiable (by simp) p).hasFDerivAt
  have hg : HasDerivAt (fun x : ℝ => (Function.update p.1 i x, p.2))
      (Pi.single i (1 : ℝ), (0 : ℝ)) (p.1 i) :=
    (hasDerivAt_update p.1 i (p.1 i)).prodMk (hasDerivAt_const (p.1 i) p.2)
  exact hf.comp_hasDerivAt (p.1 i) hg

lemma contDiff_fderiv_apply {n : ℕ} {φ : (Fin n → ℝ) × ℝ → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (v : (Fin n → ℝ) × ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun p => fderiv ℝ φ p v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp
    (hφ.fderiv_right (m := (↑(⊤ : ℕ∞) : WithTop ℕ∞))
      (by rw [← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe]; exact le_top))

noncomputable def hasHeatDerivs_of_contDiff {n : ℕ} {φ : (Fin n → ℝ) × ℝ → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ) (hsupp : HasCompactSupport φ) : HasHeatDerivs φ where
  dt := dtDeriv φ
  dx := fun i => dxDeriv i φ
  dxx := fun i => dx2Deriv i φ
  cont := hφ.continuous
  supp := hsupp
  dt_cont := (contDiff_fderiv_apply hφ (0, 1)).continuous
  dt_supp := hsupp.fderiv_apply ℝ (0, 1)
  dx_cont := fun i => (contDiff_fderiv_apply hφ (Pi.single i 1, 0)).continuous
  dx_supp := fun i => hsupp.fderiv_apply ℝ (Pi.single i 1, 0)
  dxx_cont := fun i =>
    (contDiff_fderiv_apply (contDiff_fderiv_apply hφ (Pi.single i 1, 0)) (Pi.single i 1, 0)).continuous
  dxx_supp := fun i => (hsupp.fderiv_apply ℝ (Pi.single i 1, 0)).fderiv_apply ℝ (Pi.single i 1, 0)
  hasDeriv_t := hasDerivAt_dtDeriv hφ
  hasDeriv_x := hasDerivAt_dxDeriv hφ
  hasDeriv_xx := fun i => hasDerivAt_dxDeriv (contDiff_fderiv_apply hφ (Pi.single i 1, 0)) i

/-- Product of a compactly supported `HasHeatDerivs` cutoff `χ` with a `C^{2,1}` function `ψ`. -/
noncomputable def hasHeatDerivs_mul_left {n : ℕ} {χ ψ : (Fin n → ℝ) × ℝ → ℝ}
    (hχ : HasHeatDerivs χ)
    (ψ_t : (Fin n → ℝ) × ℝ → ℝ) (ψ_x ψ_xx : Fin n → (Fin n → ℝ) × ℝ → ℝ)
    (hψ_cont : Continuous ψ) (hψt_cont : Continuous ψ_t)
    (hψx_cont : ∀ i, Continuous (ψ_x i)) (hψxx_cont : ∀ i, Continuous (ψ_xx i))
    (hψ_t : ∀ p, HasDerivAt (fun s => ψ (p.1, s)) (ψ_t p) p.2)
    (hψ_x : ∀ i p, HasDerivAt (fun x => ψ (Function.update p.1 i x, p.2)) (ψ_x i p) (p.1 i))
    (hψ_xx : ∀ i p, HasDerivAt (fun x => ψ_x i (Function.update p.1 i x, p.2)) (ψ_xx i p) (p.1 i)) :
    HasHeatDerivs (fun p => χ p * ψ p) where
  dt := fun p => hχ.dt p * ψ p + χ p * ψ_t p
  dx := fun i p => hχ.dx i p * ψ p + χ p * ψ_x i p
  dxx := fun i p => hχ.dxx i p * ψ p + 2 * (hχ.dx i p * ψ_x i p) + χ p * ψ_xx i p
  cont := hχ.cont.mul hψ_cont
  supp := hχ.supp.mul_right
  dt_cont := (hχ.dt_cont.mul hψ_cont).add (hχ.cont.mul hψt_cont)
  dt_supp := (hχ.dt_supp.mul_right).add (hχ.supp.mul_right)
  dx_cont := fun i => ((hχ.dx_cont i).mul hψ_cont).add (hχ.cont.mul (hψx_cont i))
  dx_supp := fun i => ((hχ.dx_supp i).mul_right).add (hχ.supp.mul_right)
  dxx_cont := fun i =>
    (((hχ.dxx_cont i).mul hψ_cont).add
      (continuous_const.mul ((hχ.dx_cont i).mul (hψx_cont i)))).add
      (hχ.cont.mul (hψxx_cont i))
  dxx_supp := fun i =>
    (((hχ.dxx_supp i).mul_right).add
      (((hχ.dx_supp i).mul_right).mul_left)).add
      (hχ.supp.mul_right)
  hasDeriv_t := fun p => (hχ.hasDeriv_t p).mul (hψ_t p)
  hasDeriv_x := fun i p => by
    have h := (hχ.hasDeriv_x i p).mul (hψ_x i p)
    exact h.congr_deriv (by simp [Function.update_eq_self])
  hasDeriv_xx := fun i p => by
    have h1 := (hχ.hasDeriv_xx i p).mul (hψ_x i p)
    have h2 := (hχ.hasDeriv_x i p).mul (hψ_xx i p)
    have h12 : HasDerivAt (fun x =>
        hχ.dx i (Function.update p.1 i x, p.2) * ψ (Function.update p.1 i x, p.2) +
        χ (Function.update p.1 i x, p.2) * ψ_x i (Function.update p.1 i x, p.2)) _ (p.1 i) :=
      ((hχ.hasDeriv_xx i p).mul (hψ_x i p)).add ((hχ.hasDeriv_x i p).mul (hψ_xx i p))
    exact h12.congr_deriv (by simp only [Function.update_eq_self]; ring)

lemma hasHeatDerivs_mul_left_adj {n : ℕ} {χ ψ : (Fin n → ℝ) × ℝ → ℝ}
    (hχ : HasHeatDerivs χ)
    (ψ_t : (Fin n → ℝ) × ℝ → ℝ) (ψ_x ψ_xx : Fin n → (Fin n → ℝ) × ℝ → ℝ)
    (hψ_cont : Continuous ψ) (hψt_cont : Continuous ψ_t)
    (hψx_cont : ∀ i, Continuous (ψ_x i)) (hψxx_cont : ∀ i, Continuous (ψ_xx i))
    (hψ_t : ∀ p, HasDerivAt (fun s => ψ (p.1, s)) (ψ_t p) p.2)
    (hψ_x : ∀ i p, HasDerivAt (fun x => ψ (Function.update p.1 i x, p.2)) (ψ_x i p) (p.1 i))
    (hψ_xx : ∀ i p, HasDerivAt (fun x => ψ_x i (Function.update p.1 i x, p.2)) (ψ_xx i p) (p.1 i))
    (p : (Fin n → ℝ) × ℝ) :
    (hasHeatDerivs_mul_left hχ ψ_t ψ_x ψ_xx hψ_cont hψt_cont hψx_cont hψxx_cont
      hψ_t hψ_x hψ_xx).adj p =
      χ p * (-ψ_t p + (1 / 2) * ∑ i : Fin n, ψ_xx i p) +
        hχ.adj p * ψ p + ∑ i : Fin n, hχ.dx i p * ψ_x i p := by
  simp only [HasHeatDerivs.adj, hasHeatDerivs_mul_left]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Adjoint heat semigroup `P_r φ (y, s) = ∫ z, hkN n r z * φ (y - z, s - r) dz`. -/
noncomputable def heatSemigroup {n : ℕ} (r : ℝ) (φ : (Fin n → ℝ) × ℝ → ℝ)
    (p : (Fin n → ℝ) × ℝ) : ℝ :=
  ∫ z : Fin n → ℝ, hkN n r z * φ (p.1 - z, p.2 - r) ∂volume

lemma heatSemigroup_bound {n : ℕ} {r C : ℝ} (hr : 0 < r)
    {φ : (Fin n → ℝ) × ℝ → ℝ} (hφ : Continuous φ) (hb : ∀ p, |φ p| ≤ C)
    (p : (Fin n → ℝ) × ℝ) :
    |heatSemigroup r φ p| ≤ C := by
  unfold heatSemigroup
  have hint : Integrable (fun z : Fin n → ℝ => hkN n r z * φ (p.1 - z, p.2 - r)) volume := by
    refine ((integrable_hkN n hr).const_mul C).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact ((continuous_hkN_z n r).mul
        (hφ.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkN_nonneg n r z), mul_comm C]
      exact mul_le_mul_of_nonneg_left (hb _) (hkN_nonneg n r z)
  calc |∫ z : Fin n → ℝ, hkN n r z * φ (p.1 - z, p.2 - r) ∂volume|
      ≤ ∫ z : Fin n → ℝ, |hkN n r z * φ (p.1 - z, p.2 - r)| ∂volume := abs_integral_le_integral_abs
    _ ≤ ∫ z : Fin n → ℝ, C * hkN n r z ∂volume := by
        refine integral_mono hint.abs ((integrable_hkN n hr).const_mul C) fun z => ?_
        rw [abs_mul, abs_of_nonneg (hkN_nonneg n r z), mul_comm C]
        exact mul_le_mul_of_nonneg_left (hb _) (hkN_nonneg n r z)
    _ = C := by rw [integral_const_mul, integral_hkN_eq_one n hr, mul_one]

lemma continuous_heatSemigroup {n : ℕ} {r : ℝ} (hr : 0 < r)
    {φ : (Fin n → ℝ) × ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    Continuous (heatSemigroup r φ) := by
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hφ
  refine continuous_of_dominated (bound := fun z : Fin n → ℝ => max C 0 * hkN n r z) ?_ ?_ ?_ ?_
  · intro p
    exact ((continuous_hkN_z n r).mul
      (hφ.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable
  · intro p
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkN_nonneg n r z), mul_comm (max C 0)]
    refine mul_le_mul_of_nonneg_left ?_ (hkN_nonneg n r z)
    exact (Real.norm_eq_abs _ ▸ hC _).trans (le_max_left _ _)
  · exact (integrable_hkN n hr).const_mul (max C 0)
  · refine ae_of_all _ fun z => ?_
    exact continuous_const.mul
      (hφ.comp ((continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const)))

lemma continuousOn_heatSemigroup_rp {n : ℕ}
    {φ : (Fin n → ℝ) × ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    ContinuousOn (fun rp : ℝ × ((Fin n → ℝ) × ℝ) => heatSemigroup rp.1 φ rp.2)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  intro ⟨r₀, p₀⟩ ⟨hr₀, _⟩
  have hr₀_pos : 0 < r₀ := hr₀
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hφ
  let M0 : ℝ := max C 0
  let A : ℝ := (Real.sqrt (Real.pi * r₀))⁻¹
  let bound : (Fin n → ℝ) → ℝ := fun z =>
    M0 * A ^ n * ∏ i : Fin n, Real.exp (-(1 / (8 * r₀)) * (z i) ^ 2)
  have hbound_int : Integrable bound volume :=
    (integrable_fin_prod (fun _ => by fun_prop)
      (fun _ => integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (8 * r₀)))).const_mul (M0 * A ^ n)
  have hcAt : ContinuousAt (fun rp : ℝ × ((Fin n → ℝ) × ℝ) => heatSemigroup rp.1 φ rp.2) (r₀, p₀) := by
    refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall fun rp => ?_
      exact ((continuous_hkN_z n rp.1).mul
        (hφ.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable
    · filter_upwards [prod_mem_nhds (Ioo_mem_nhds (by linarith : r₀ / 2 < r₀)
          (by linarith : r₀ < 2 * r₀)) Filter.univ_mem] with rp hrp
      refine ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkN_nonneg n rp.1 z)]
      have hhk : hkN n rp.1 z ≤
          A ^ n * ∏ i : Fin n, Real.exp (-(1 / (8 * r₀)) * (z i) ^ 2) := by
        unfold hkN
        calc ∏ i : Fin n, hk1 rp.1 (z i)
            ≤ ∏ i : Fin n, (A * Real.exp (-(1 / (8 * r₀)) * (z i) ^ 2)) :=
              Finset.prod_le_prod (fun i _ => hk1_nonneg rp.1 (z i))
                fun i _ => hk1_loc_bound hr₀_pos hrp.1 (z i)
          _ = A ^ n * ∏ i : Fin n, Real.exp (-(1 / (8 * r₀)) * (z i) ^ 2) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc hkN n rp.1 z * |φ (rp.2.1 - z, rp.2.2 - rp.1)|
          ≤ (A ^ n * ∏ i : Fin n, Real.exp (-(1 / (8 * r₀)) * (z i) ^ 2)) * M0 :=
            mul_le_mul hhk ((Real.norm_eq_abs _ ▸ hC _).trans (le_max_left _ _))
              (abs_nonneg _) (by positivity)
        _ = bound z := by simp only [bound]; ring
    · refine ae_of_all _ fun z => ?_
      have h1 : ContinuousAt (fun rp : ℝ × ((Fin n → ℝ) × ℝ) => hkN n rp.1 z) (r₀, p₀) :=
        ContinuousAt.comp (g := fun t => hkN n t z) (f := Prod.fst)
          (hasDerivAt_hkN_r n hr₀_pos z).continuousAt continuous_fst.continuousAt
      have h2 : ContinuousAt (fun rp : ℝ × ((Fin n → ℝ) × ℝ) => φ (rp.2.1 - z, rp.2.2 - rp.1)) (r₀, p₀) :=
        (hφ.comp (((continuous_fst.comp continuous_snd).sub continuous_const).prodMk
          ((continuous_snd.comp continuous_snd).sub continuous_fst))).continuousAt
      exact h1.mul h2
  exact hcAt.continuousWithinAt

lemma continuousAt_heatSemigroup_r {n : ℕ}
    {φ : (Fin n → ℝ) × ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (p : (Fin n → ℝ) × ℝ) :
    ContinuousAt (fun r => heatSemigroup r φ p) r₀ := by
  have h1 : ContinuousAt (fun rp : ℝ × ((Fin n → ℝ) × ℝ) => heatSemigroup rp.1 φ rp.2) (r₀, p) :=
    (continuousOn_heatSemigroup_rp hφ hsupp).continuousAt
      (prod_mem_nhds (isOpen_Ioi.mem_nhds hr₀) Filter.univ_mem)
  exact ContinuousAt.comp (f := fun r : ℝ => (r, p)) h1 (continuousAt_id.prodMk continuousAt_const)

lemma integrable_prod_hkN_mul {n : ℕ} {r : ℝ} (hr : 0 < r)
    {φ : (Fin n → ℝ) × ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    Integrable (fun zp : (Fin n → ℝ) × ((Fin n → ℝ) × ℝ) =>
        hkN n r zp.1 * φ (zp.2.1 - zp.1, zp.2.2 - r)) (volume.prod volume) := by
  have hcont : Continuous (fun zp : (Fin n → ℝ) × ((Fin n → ℝ) × ℝ) =>
      hkN n r zp.1 * φ (zp.2.1 - zp.1, zp.2.2 - r)) :=
    ((continuous_hkN_z n r).comp continuous_fst).mul
      (hφ.comp (((continuous_fst.comp continuous_snd).sub continuous_fst).prodMk
        ((continuous_snd.comp continuous_snd).sub continuous_const)))
  rw [integrable_prod_iff hcont.aestronglyMeasurable]
  have hφ_int : Integrable φ volume := hφ.integrable_of_hasCompactSupport hsupp
  constructor
  · refine ae_of_all _ fun z => ?_
    exact (integrable_comp_sub_right_st hφ_int (z, r)).const_mul (hkN n r z)
  · have heq : (fun z : Fin n → ℝ => ∫ p : (Fin n → ℝ) × ℝ, ‖hkN n r z * φ (p.1 - z, p.2 - r)‖) =
        fun z : Fin n → ℝ => hkN n r z * ∫ p : (Fin n → ℝ) × ℝ, ‖φ p‖ := by
      funext z
      have h1 : ∀ p : (Fin n → ℝ) × ℝ,
          ‖hkN n r z * φ (p.1 - z, p.2 - r)‖ = hkN n r z * ‖φ (p - (z, r))‖ := fun p => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hkN_nonneg n r z)]; rfl
      simp_rw [h1, integral_const_mul]
      rw [integral_sub_right_st (fun p : (Fin n → ℝ) × ℝ => ‖φ p‖) (z, r)]
    rw [heq]
    exact (integrable_hkN n hr).mul_const _

lemma integrable_heatSemigroup {n : ℕ} {r : ℝ} (hr : 0 < r)
    {φ : (Fin n → ℝ) × ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    Integrable (heatSemigroup r φ) volume := by
  have hprod := (integrable_prod_hkN_mul hr hφ hsupp).swap
  have hdom : Integrable (fun p : (Fin n → ℝ) × ℝ =>
      ∫ z : Fin n → ℝ, ‖hkN n r z * φ (p.1 - z, p.2 - r)‖) volume :=
    (integrable_prod_iff hprod.aestronglyMeasurable).mp hprod |>.2
  refine hdom.mono' (continuous_heatSemigroup hr hφ hsupp).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  exact norm_integral_le_integral_norm _

lemma integral_abs_heatSemigroup_le {n : ℕ} {r : ℝ} (hr : 0 < r)
    {φ : (Fin n → ℝ) × ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    ∫ p : (Fin n → ℝ) × ℝ, |heatSemigroup r φ p| ≤ ∫ p : (Fin n → ℝ) × ℝ, |φ p| := by
  have hprod := integrable_prod_hkN_mul hr hφ hsupp
  have hprod_norm : Integrable (fun zp : (Fin n → ℝ) × ((Fin n → ℝ) × ℝ) =>
      hkN n r zp.1 * |φ (zp.2.1 - zp.1, zp.2.2 - r)|) (volume.prod volume) := by
    convert hprod.norm using 1
    funext zp
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hkN_nonneg n r zp.1), Real.norm_eq_abs]
  have hdom : Integrable (fun p : (Fin n → ℝ) × ℝ =>
      ∫ z : Fin n → ℝ, hkN n r z * |φ (p.1 - z, p.2 - r)|) volume := by
    have hsw := (integrable_prod_iff hprod_norm.swap.aestronglyMeasurable).mp hprod_norm.swap |>.2
    convert hsw using 1
    funext p; congr 1; funext z
    dsimp only [Function.comp, Prod.swap]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hkN_nonneg n r z) (abs_nonneg _))]
  calc ∫ p : (Fin n → ℝ) × ℝ, |heatSemigroup r φ p|
      ≤ ∫ p : (Fin n → ℝ) × ℝ, ∫ z : Fin n → ℝ, hkN n r z * |φ (p.1 - z, p.2 - r)| := by
        refine integral_mono (integrable_heatSemigroup hr hφ hsupp).abs hdom fun p => ?_
        calc |heatSemigroup r φ p|
            ≤ ∫ z : Fin n → ℝ, |hkN n r z * φ (p.1 - z, p.2 - r)| := abs_integral_le_integral_abs
          _ = ∫ z : Fin n → ℝ, hkN n r z * |φ (p.1 - z, p.2 - r)| := by
              congr 1; funext z
              rw [abs_mul, abs_of_nonneg (hkN_nonneg n r z)]
    _ = ∫ z : Fin n → ℝ, ∫ p : (Fin n → ℝ) × ℝ, hkN n r z * |φ (p.1 - z, p.2 - r)| :=
        (integral_integral_swap hprod_norm).symm
    _ = ∫ z : Fin n → ℝ, hkN n r z * ∫ p : (Fin n → ℝ) × ℝ, |φ p| := by
        congr 1; funext z
        rw [integral_const_mul]
        congr 1
        exact integral_sub_right_st (fun p : (Fin n → ℝ) × ℝ => |φ p|) (z, r)
    _ = ∫ p : (Fin n → ℝ) × ℝ, |φ p| := by
        rw [integral_mul_const, integral_hkN_eq_one n hr, one_mul]

lemma integral_mul_heatSemigroup {n : ℕ} {r M : ℝ} (hr : 0 < r) (_hM : 0 ≤ M)
    {u φ : (Fin n → ℝ) × ℝ → ℝ} (hu_meas : Measurable u) (hu_bound : ∀ p, |u p| ≤ M)
    (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    ∫ p : (Fin n → ℝ) × ℝ, u p * heatSemigroup r φ p =
      ∫ p : (Fin n → ℝ) × ℝ, φ p * (∫ z : Fin n → ℝ, hkN n r z * u (p.1 + z, p.2 + r)) := by
  have hbase := integrable_prod_hkN_mul hr hφ hsupp
  have hf_meas : Measurable (fun zp : (Fin n → ℝ) × ((Fin n → ℝ) × ℝ) =>
      u zp.2 * (hkN n r zp.1 * φ (zp.2.1 - zp.1, zp.2.2 - r))) :=
    (hu_meas.comp measurable_snd).mul
      (((continuous_hkN_z n r).measurable.comp measurable_fst).mul
        (hφ.measurable.comp (((measurable_fst.comp measurable_snd).sub measurable_fst).prodMk
          ((measurable_snd.comp measurable_snd).sub measurable_const))))
  have hf_int : Integrable (fun zp : (Fin n → ℝ) × ((Fin n → ℝ) × ℝ) =>
      u zp.2 * (hkN n r zp.1 * φ (zp.2.1 - zp.1, zp.2.2 - r))) (volume.prod volume) := by
    refine (hbase.norm.const_mul M).mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun zp => ?_)
    rw [norm_mul, Real.norm_eq_abs (u zp.2)]
    exact mul_le_mul_of_nonneg_right (hu_bound zp.2) (norm_nonneg _)
  have h1 : ∫ p : (Fin n → ℝ) × ℝ, u p * heatSemigroup r φ p =
      ∫ p : (Fin n → ℝ) × ℝ, ∫ z : Fin n → ℝ, u p * (hkN n r z * φ (p.1 - z, p.2 - r)) := by
    congr 1; funext p; unfold heatSemigroup; exact (integral_const_mul _ _).symm
  rw [h1, ← integral_integral_swap hf_int]
  have hshift : ∀ z : Fin n → ℝ,
      ∫ p : (Fin n → ℝ) × ℝ, u p * (hkN n r z * φ (p.1 - z, p.2 - r)) =
      ∫ p : (Fin n → ℝ) × ℝ, φ p * (hkN n r z * u (p.1 + z, p.2 + r)) := by
    intro z
    rw [← integral_add_right_st
      (fun p : (Fin n → ℝ) × ℝ => u p * (hkN n r z * φ (p.1 - z, p.2 - r))) (z, r)]
    congr 1; funext p
    change u (p.1 + z, p.2 + r) * (hkN n r z * φ ((p.1 + z) - z, (p.2 + r) - r)) = _
    rw [add_sub_cancel_right, add_sub_cancel_right]
    ring
  simp_rw [hshift]
  have hg_meas : Measurable (fun zp : (Fin n → ℝ) × ((Fin n → ℝ) × ℝ) =>
      φ zp.2 * (hkN n r zp.1 * u (zp.2.1 + zp.1, zp.2.2 + r))) :=
    (hφ.measurable.comp measurable_snd).mul
      (((continuous_hkN_z n r).measurable.comp measurable_fst).mul
        (hu_meas.comp (((measurable_fst.comp measurable_snd).add measurable_fst).prodMk
          ((measurable_snd.comp measurable_snd).add measurable_const))))
  have hg_dom : Integrable (fun zp : (Fin n → ℝ) × ((Fin n → ℝ) × ℝ) =>
      M * (hkN n r zp.1 * |φ zp.2|)) (volume.prod volume) := by
    have hφ_int : Integrable φ volume := hφ.integrable_of_hasCompactSupport hsupp
    have h1 := (integrable_hkN n hr).mul_prod hφ_int.abs
    simpa [mul_assoc] using h1.const_mul M
  have hg_int : Integrable (fun zp : (Fin n → ℝ) × ((Fin n → ℝ) × ℝ) =>
      φ zp.2 * (hkN n r zp.1 * u (zp.2.1 + zp.1, zp.2.2 + r))) (volume.prod volume) := by
    refine hg_dom.mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun zp => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hkN_nonneg n r zp.1)]
    calc |φ zp.2| * (hkN n r zp.1 * |u (zp.2.1 + zp.1, zp.2.2 + r)|)
        ≤ |φ zp.2| * (hkN n r zp.1 * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu_bound _) (hkN_nonneg n r zp.1)) (abs_nonneg _)
      _ = M * (hkN n r zp.1 * |φ zp.2|) := by ring
  rw [integral_integral_swap hg_int]
  congr 1; funext p
  exact integral_const_mul _ _

/-- `hkN n r (√r • w) = (√r ^ n)⁻¹ * hkN n 1 w` for `r > 0`. -/
lemma hkN_smul_sqrt (n : ℕ) {r : ℝ} (hr : 0 < r) (w : Fin n → ℝ) :
    hkN n r (Real.sqrt r • w) = (Real.sqrt r ^ n)⁻¹ * hkN n 1 w := by
  unfold hkN hk1
  have h1 : ∀ i : Fin n,
      (Real.sqrt (2 * Real.pi * r))⁻¹ * Real.exp (-((Real.sqrt r * w i) ^ 2 / (2 * r))) =
      (Real.sqrt r)⁻¹ * ((Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-(w i ^ 2 / (2 * 1)))) := by
    intro i
    have hsq : (Real.sqrt r * w i) ^ 2 / (2 * r) = w i ^ 2 / (2 * 1) := by
      rw [mul_pow, Real.sq_sqrt hr.le]
      field_simp [hr.ne']
    have hrt : Real.sqrt (2 * Real.pi * r) = Real.sqrt (2 * Real.pi * 1) * Real.sqrt r := by
      rw [mul_one, Real.sqrt_mul (by positivity)]
    rw [hsq, hrt, mul_inv]
    ring
  simp_rw [Pi.smul_apply, smul_eq_mul, h1, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, inv_pow]

/-- Scaling change of variables `∫ z, hkN n r z * g z = ∫ w, hkN n 1 w * g (√r • w)`. -/
lemma integral_hkN_mul_eq_unit (n : ℕ) {r : ℝ} (hr : 0 < r) (g : (Fin n → ℝ) → ℝ) :
    ∫ z : Fin n → ℝ, hkN n r z * g z =
      ∫ w : Fin n → ℝ, hkN n 1 w * g (Real.sqrt r • w) := by
  have hrt : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hsc := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin n → ℝ)))
    (fun z => hkN n r z * g z) (Real.sqrt r) (hR := hrt.le)
  have hfr : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  rw [hfr, smul_eq_mul] at hsc
  have hpow : Real.sqrt r ^ n ≠ 0 := (pow_pos hrt n).ne'
  have h2 : ∫ z : Fin n → ℝ, hkN n r z * g z =
      Real.sqrt r ^ n * ∫ w : Fin n → ℝ, hkN n r (Real.sqrt r • w) * g (Real.sqrt r • w) := by
    rw [hsc, ← mul_assoc, mul_inv_cancel₀ hpow, one_mul]
  rw [h2, ← integral_const_mul]
  congr 1; funext w
  rw [hkN_smul_sqrt n hr w]
  field_simp [hpow]

lemma tendsto_integral_abs_sub_comp_sub {n : ℕ}
    {φ : (Fin n → ℝ) × ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    Tendsto (fun v : (Fin n → ℝ) × ℝ => ∫ p : (Fin n → ℝ) × ℝ, |φ (p - v) - φ p|)
      (𝓝 (0 : (Fin n → ℝ) × ℝ)) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hφ
  let C0 : ℝ := max C 0
  have hK_bdd : Bornology.IsBounded (tsupport φ) := hsupp.isCompact.isBounded
  obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : (Fin n → ℝ) × ℝ)
  let B : Set ((Fin n → ℝ) × ℝ) := Metric.closedBall 0 (max R 0 + 1)
  have hB_compact : IsCompact B := isCompact_closedBall _ _
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hdom : Integrable (B.indicator fun _ : (Fin n → ℝ) × ℝ => 2 * C0) volume := by
    rw [integrable_indicator_iff hB_meas]
    exact integrableOn_const (by exact (hB_compact.measure_lt_top (μ := volume)).ne)
  have h0 : ∫ p : (Fin n → ℝ) × ℝ, (0 : ℝ) = 0 := by simp
  rw [← h0]
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := B.indicator fun _ : (Fin n → ℝ) × ℝ => 2 * C0) ?_ ?_ hdom ?_
  · refine Eventually.of_forall fun v => ?_
    exact ((hφ.comp (continuous_id.sub continuous_const)).sub hφ).abs.aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds (0 : (Fin n → ℝ) × ℝ) zero_lt_one] with v hv
    refine ae_of_all _ fun p => ?_
    have hv_le : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
    rw [Real.norm_eq_abs, abs_abs]
    by_cases hpB : p ∈ B
    · rw [Set.indicator_of_mem hpB]
      calc |φ (p - v) - φ p| ≤ |φ (p - v)| + |φ p| := abs_sub _ _
        _ ≤ C0 + C0 := add_le_add ((Real.norm_eq_abs _ ▸ hC _).trans (le_max_left _ _))
            ((Real.norm_eq_abs _ ▸ hC _).trans (le_max_left _ _))
        _ = 2 * C0 := by ring
    · rw [Set.indicator_of_notMem hpB]
      have hp_gt : max R 0 + 1 < ‖p‖ := by
        simpa [B, Metric.mem_closedBall, dist_zero_right, not_le] using hpB
      have hp_not : p ∉ tsupport φ := by
        intro hm
        have h1 : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hm
        linarith [le_max_left R 0]
      have hpv_not : p - v ∉ tsupport φ := by
        intro hm
        have h1 : ‖p - v‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hm
        have h2 : ‖p‖ ≤ ‖p - v‖ + ‖v‖ := by
          simpa [sub_add_cancel] using norm_add_le (p - v) v
        linarith [le_max_left R 0]
      rw [image_eq_zero_of_notMem_tsupport hpv_not, image_eq_zero_of_notMem_tsupport hp_not]
      simp
  · refine ae_of_all _ fun p => ?_
    have hc : Continuous (fun v : (Fin n → ℝ) × ℝ => |φ (p - v) - φ p|) :=
      ((hφ.comp (continuous_const.sub continuous_id)).sub continuous_const).abs
    simpa using hc.tendsto 0

lemma heatSemigroup_tendsto_L1 {n : ℕ}
    {φ : (Fin n → ℝ) × ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    Tendsto (fun r : ℝ => ∫ p : (Fin n → ℝ) × ℝ, |heatSemigroup r φ p - φ p|)
      (𝓝[>] 0) (𝓝 0) := by
  let G : ℝ → ℝ := fun r =>
    ∫ w : Fin n → ℝ, hkN n 1 w *
      ∫ p : (Fin n → ℝ) × ℝ, |φ (p - (Real.sqrt r • w, r)) - φ p|
  have hG_tendsto : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have hφ_int_base : Integrable φ volume := hφ.integrable_of_hasCompactSupport hsupp
    have hφ_int : Integrable (fun p : (Fin n → ℝ) × ℝ => |φ p|) volume := hφ_int_base.abs
    have hdom : Integrable (fun w : Fin n → ℝ => hkN n 1 w * (2 * ∫ p : (Fin n → ℝ) × ℝ, |φ p|)) volume :=
      (integrable_hkN n zero_lt_one).mul_const _
    have h0 : ∫ w : Fin n → ℝ, (0 : ℝ) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun w => hkN n 1 w * (2 * ∫ p : (Fin n → ℝ) × ℝ, |φ p|)) ?_ ?_ hdom ?_
    · refine Eventually.of_forall fun r => ?_
      have htr : Continuous (fun v : (Fin n → ℝ) × ℝ =>
          ∫ p : (Fin n → ℝ) × ℝ, |φ (p - v) - φ p|) := by
        rw [continuous_iff_continuousAt]
        intro v₀
        rw [Metric.continuousAt_iff]
        intro ε hε
        have ht := Metric.tendsto_nhds.mp (tendsto_integral_abs_sub_comp_sub hφ hsupp) ε hε
        rw [Metric.eventually_nhds_iff] at ht
        obtain ⟨δ, hδ, hball⟩ := ht
        refine ⟨δ, hδ, fun v hv => ?_⟩
        have hsub_dist : dist (v - v₀) 0 < δ := by simpa [dist_eq_norm] using hv
        have hsmall : ∫ p : (Fin n → ℝ) × ℝ, |φ (p - (v - v₀)) - φ p| < ε := by
          have := hball hsub_dist
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at this
          exact this
        have hint_v : Integrable (fun p : (Fin n → ℝ) × ℝ => |φ (p - v) - φ p|) volume :=
          ((integrable_comp_sub_right_st hφ_int_base v).sub hφ_int_base).abs
        have hint_v0 : Integrable (fun p : (Fin n → ℝ) × ℝ => |φ (p - v₀) - φ p|) volume :=
          ((integrable_comp_sub_right_st hφ_int_base v₀).sub hφ_int_base).abs
        have hint_d : Integrable (fun p : (Fin n → ℝ) × ℝ => |φ (p - v) - φ (p - v₀)|) volume :=
          ((integrable_comp_sub_right_st hφ_int_base v).sub
            (integrable_comp_sub_right_st hφ_int_base v₀)).abs
        have hdiff_eq : ∫ p : (Fin n → ℝ) × ℝ, |φ (p - v) - φ (p - v₀)| =
            ∫ p : (Fin n → ℝ) × ℝ, |φ (p - (v - v₀)) - φ p| := by
          rw [← integral_add_right_st (fun p : (Fin n → ℝ) × ℝ => |φ (p - v) - φ (p - v₀)|) v₀]
          congr 1; funext p
          congr 1
          have h1 : p + v₀ - v = p - (v - v₀) := by abel
          have h2 : p + v₀ - v₀ = p := add_sub_cancel_right p v₀
          rw [h1, h2]
        rw [Real.dist_eq]
        calc |(∫ p, |φ (p - v) - φ p|) - (∫ p, |φ (p - v₀) - φ p|)|
            = |∫ p, (|φ (p - v) - φ p| - |φ (p - v₀) - φ p|)| := by
              rw [integral_sub hint_v hint_v0]
          _ ≤ ∫ p, |(|φ (p - v) - φ p| - |φ (p - v₀) - φ p|)| := abs_integral_le_integral_abs
          _ ≤ ∫ p, |φ (p - v) - φ (p - v₀)| := by
              refine integral_mono (hint_v.sub hint_v0).abs hint_d fun p => ?_
              have h := abs_abs_sub_abs_le_abs_sub (φ (p - v) - φ p) (φ (p - v₀) - φ p)
              simpa [sub_sub_sub_cancel_right] using h
          _ = ∫ p, |φ (p - (v - v₀)) - φ p| := hdiff_eq
          _ < ε := hsmall
      have hc : Continuous (fun w : Fin n → ℝ =>
          ∫ p : (Fin n → ℝ) × ℝ, |φ (p - (Real.sqrt r • w, r)) - φ p|) := by
        have hmap : Continuous (fun w : Fin n → ℝ => (Real.sqrt r • w, r)) :=
          ((continuous_const (y := Real.sqrt r)).smul
            (continuous_id : Continuous fun w : Fin n → ℝ => w)).prodMk continuous_const
        exact htr.comp hmap
      exact ((continuous_hkN_z n 1).mul hc).aestronglyMeasurable
    · refine Eventually.of_forall fun r => ae_of_all _ fun w => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkN_nonneg n 1 w),
        abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (hkN_nonneg n 1 w)
      have hint_sub : Integrable (fun p : (Fin n → ℝ) × ℝ => |φ (p - (Real.sqrt r • w, r))|) volume :=
        integrable_comp_sub_right_st hφ_int (Real.sqrt r • w, r)
      calc ∫ p : (Fin n → ℝ) × ℝ, |φ (p - (Real.sqrt r • w, r)) - φ p|
          ≤ ∫ p : (Fin n → ℝ) × ℝ, (|φ (p - (Real.sqrt r • w, r))| + |φ p|) := by
            refine integral_mono
              ((integrable_comp_sub_right_st hφ_int_base _).sub hφ_int_base).abs
              (hint_sub.add hφ_int) fun p => abs_sub _ _
        _ = (∫ p, |φ (p - (Real.sqrt r • w, r))|) + ∫ p, |φ p| := integral_add hint_sub hφ_int
        _ = 2 * ∫ p, |φ p| := by
            rw [integral_sub_right_st (fun p : (Fin n → ℝ) × ℝ => |φ p|)]; ring
    · refine ae_of_all _ fun w => ?_
      have harg : Tendsto (fun r : ℝ => (Real.sqrt r • w, r)) (𝓝[>] 0) (𝓝 (0 : (Fin n → ℝ) × ℝ)) := by
        have h1 : Tendsto (fun r : ℝ => Real.sqrt r • w) (𝓝[>] 0) (𝓝 (0 : Fin n → ℝ)) := by
          have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) :=
            (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds |> fun h => by simpa using h
          simpa using hrt.smul_const w
        have h2 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        exact h1.prodMk_nhds h2
      have ht := (tendsto_integral_abs_sub_comp_sub hφ hsupp).comp harg
      simpa using ht.const_mul (hkN n 1 w)
  refine squeeze_zero' ?_ ?_ hG_tendsto
  · exact Eventually.of_forall fun r => integral_nonneg fun _ => abs_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hprod_diff : Integrable (fun zp : (Fin n → ℝ) × ((Fin n → ℝ) × ℝ) =>
        hkN n r zp.1 * |φ (zp.2 - (zp.1, r)) - φ zp.2|) (volume.prod volume) := by
      have h1 := integrable_prod_hkN_mul hr hφ hsupp
      have hφ_int : Integrable φ volume := hφ.integrable_of_hasCompactSupport hsupp
      have h2 := (integrable_hkN n hr).mul_prod hφ_int
      convert (h1.sub h2).norm using 1
      funext zp
      symm
      change ‖hkN n r zp.1 * φ (zp.2.1 - zp.1, zp.2.2 - r) - hkN n r zp.1 * φ zp.2‖ = _
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hkN_nonneg n r zp.1), Real.norm_eq_abs]
      rfl
    have hdom_p : Integrable (fun p : (Fin n → ℝ) × ℝ =>
        ∫ z : Fin n → ℝ, hkN n r z * |φ (p - (z, r)) - φ p|) volume := by
      have hsw := (integrable_prod_iff hprod_diff.swap.aestronglyMeasurable).mp hprod_diff.swap |>.2
      convert hsw using 1
      funext p; congr 1; funext z
      dsimp only [Function.comp, Prod.swap]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hkN_nonneg n r z) (abs_nonneg _))]
    calc ∫ p : (Fin n → ℝ) × ℝ, |heatSemigroup r φ p - φ p|
        ≤ ∫ p : (Fin n → ℝ) × ℝ, ∫ z : Fin n → ℝ, hkN n r z * |φ (p - (z, r)) - φ p| := by
          refine integral_mono
            ((integrable_heatSemigroup hr hφ hsupp).sub
              (hφ.integrable_of_hasCompactSupport hsupp)).abs hdom_p fun p => ?_
          have hsub_eq : heatSemigroup r φ p - φ p =
              ∫ z : Fin n → ℝ, hkN n r z * (φ (p - (z, r)) - φ p) := by
            unfold heatSemigroup
            have h1 : Integrable (fun z : Fin n → ℝ => hkN n r z * φ (p.1 - z, p.2 - r)) volume := by
              obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hφ
              refine ((integrable_hkN n hr).const_mul (max C 0)).mono' ?_ (ae_of_all _ fun z => ?_)
              · exact ((continuous_hkN_z n r).mul
                  (hφ.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable
              · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkN_nonneg n r z), mul_comm (max C 0)]
                exact mul_le_mul_of_nonneg_left
                  ((Real.norm_eq_abs _ ▸ hC _).trans (le_max_left _ _)) (hkN_nonneg n r z)
            have h2 : Integrable (fun z : Fin n → ℝ => hkN n r z * φ p) volume :=
              (integrable_hkN n hr).mul_const (φ p)
            have hconst : ∫ z : Fin n → ℝ, hkN n r z * φ p = φ p := by
              rw [integral_mul_const, integral_hkN_eq_one n hr, one_mul]
            have hsub : (∫ z : Fin n → ℝ, hkN n r z * φ (p.1 - z, p.2 - r)) -
                ∫ z : Fin n → ℝ, hkN n r z * φ p =
                ∫ z : Fin n → ℝ, hkN n r z * (φ (p - (z, r)) - φ p) := by
              rw [← integral_sub h1 h2]
              congr 1; funext z; change _ = hkN n r z * (φ (p.1 - z, p.2 - r) - φ p); ring
            rw [← hsub, hconst]
          rw [hsub_eq]
          calc |∫ z : Fin n → ℝ, hkN n r z * (φ (p - (z, r)) - φ p)|
              ≤ ∫ z : Fin n → ℝ, |hkN n r z * (φ (p - (z, r)) - φ p)| := abs_integral_le_integral_abs
            _ = ∫ z : Fin n → ℝ, hkN n r z * |φ (p - (z, r)) - φ p| := by
                congr 1; funext z; rw [abs_mul, abs_of_nonneg (hkN_nonneg n r z)]
      _ = ∫ z : Fin n → ℝ, ∫ p : (Fin n → ℝ) × ℝ, hkN n r z * |φ (p - (z, r)) - φ p| :=
          (integral_integral_swap hprod_diff).symm
      _ = ∫ z : Fin n → ℝ, hkN n r z * ∫ p : (Fin n → ℝ) × ℝ, |φ (p - (z, r)) - φ p| := by
          congr 1; funext z; exact integral_const_mul _ _
      _ = G r := integral_hkN_mul_eq_unit n hr _

lemma heatSemigroup_tendsto_pointwise {n : ℕ}
    {φ : (Fin n → ℝ) × ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (p : (Fin n → ℝ) × ℝ) :
    Tendsto (fun r : ℝ => heatSemigroup r φ p) (𝓝[>] 0) (𝓝 (φ p)) := by
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hφ
  let C0 : ℝ := max C 0
  have hdom : Integrable (fun w : Fin n → ℝ => hkN n 1 w * C0) volume :=
    (integrable_hkN n zero_lt_one).mul_const C0
  have heq : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      heatSemigroup r φ p = ∫ w : Fin n → ℝ, hkN n 1 w * φ (p.1 - Real.sqrt r • w, p.2 - r) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact integral_hkN_mul_eq_unit n hr (fun z => φ (p.1 - z, p.2 - r))
  rw [tendsto_congr' heq]
  have hlim : ∫ w : Fin n → ℝ, hkN n 1 w * φ p = φ p := by
    rw [integral_mul_const, integral_hkN_eq_one n zero_lt_one, one_mul]
  rw [← hlim]
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun w => hkN n 1 w * C0) ?_ ?_ hdom ?_
  · refine Eventually.of_forall fun r => ?_
    have hmap : Continuous (fun w : Fin n → ℝ => (p.1 - Real.sqrt r • w, p.2 - r)) :=
      (continuous_const.sub ((continuous_const (y := Real.sqrt r)).smul
        (continuous_id : Continuous fun w : Fin n → ℝ => w))).prodMk continuous_const
    exact ((continuous_hkN_z n 1).mul (hφ.comp hmap)).aestronglyMeasurable
  · refine Eventually.of_forall fun r => ae_of_all _ fun w => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkN_nonneg n 1 w)]
    exact mul_le_mul_of_nonneg_left
      ((Real.norm_eq_abs _ ▸ hC _).trans (le_max_left _ _)) (hkN_nonneg n 1 w)
  · refine ae_of_all _ fun w => ?_
    have harg : Tendsto (fun r : ℝ => (p.1 - Real.sqrt r • w, p.2 - r)) (𝓝[>] 0) (𝓝 p) := by
      have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
        simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
      have h1 : Tendsto (fun r : ℝ => p.1 - Real.sqrt r • w) (𝓝[>] 0) (𝓝 p.1) := by
        simpa using (tendsto_const_nhds (x := p.1)).sub (hrt.smul_const w)
      have h2 : Tendsto (fun r : ℝ => p.2 - r) (𝓝[>] 0) (𝓝 p.2) := by
        simpa using (tendsto_const_nhds (x := p.2)).sub
          ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds)
      exact h1.prodMk_nhds h2
    exact ((hφ.tendsto p).comp harg).const_mul (hkN n 1 w)

/-- 1D integration by parts step for coordinate `i` of `Fin (m + 1)`. -/
lemma integral_hk1_dx_ibp {m : ℕ} {r : ℝ} (hr : 0 < r) (i : Fin (m + 1))
    {g g_x : (Fin (m + 1) → ℝ) × ℝ → ℝ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    (hgx_cont : Continuous g_x) (hgx_supp : HasCompactSupport g_x)
    (hderiv : ∀ p, HasDerivAt (fun x => g (Function.update p.1 i x, p.2)) (g_x p) (p.1 i))
    (p : (Fin (m + 1) → ℝ) × ℝ) :
    ∫ z : Fin (m + 1) → ℝ, hkN (m + 1) r z * g_x (p.1 - z, p.2 - r) =
      ∫ z : Fin (m + 1) → ℝ, (hk1_dx r (z i) * ∏ j ∈ Finset.univ.erase i, hk1 r (z j)) *
        g (p.1 - z, p.2 - r) := by
  let mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) i).symm
  change ∫ z : Fin (m + 1) → ℝ, hkN (m + 1) r z * g_x (p.1 - z, p.2 - r)
      ∂(Measure.pi fun _ : Fin (m + 1) => (volume : Measure ℝ)) =
    ∫ z : Fin (m + 1) → ℝ, (hk1_dx r (z i) * ∏ j ∈ Finset.univ.erase i, hk1 r (z j)) *
      g (p.1 - z, p.2 - r) ∂(Measure.pi fun _ : Fin (m + 1) => (volume : Measure ℝ))
  rw [← mp.integral_comp', ← mp.integral_comp']
  have heq1 : (fun a : ℝ × (Fin m → ℝ) =>
      hkN (m + 1) r ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm a) *
        g_x (p.1 - (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm a, p.2 - r)) =
      fun a => (∏ k : Fin m, hk1 r (a.2 k)) *
        (hk1 r a.1 * g_x (p.1 - Fin.insertNth i a.1 a.2, p.2 - r)) := by
    funext ⟨x, z'⟩
    change hkN (m + 1) r (Fin.insertNth i x z') * g_x (p.1 - Fin.insertNth i x z', p.2 - r) = _
    unfold hkN
    rw [Fin.prod_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    ring
  have heq2 : (fun a : ℝ × (Fin m → ℝ) =>
      (hk1_dx r (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm a) i) *
        ∏ j ∈ Finset.univ.erase i,
          hk1 r (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm a) j)) *
        g (p.1 - (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm a, p.2 - r)) =
      fun a => (∏ k : Fin m, hk1 r (a.2 k)) *
        (hk1_dx r a.1 * g (p.1 - Fin.insertNth i a.1 a.2, p.2 - r)) := by
    funext ⟨x, z'⟩
    change (hk1_dx r (Fin.insertNth (α := fun _ => ℝ) i x z' i) *
        ∏ j ∈ Finset.univ.erase i, hk1 r (Fin.insertNth (α := fun _ => ℝ) i x z' j)) *
        g (p.1 - Fin.insertNth (α := fun _ => ℝ) i x z', p.2 - r) = _
    rw [Fin.insertNth_apply_same]
    have hprod : ∏ j ∈ Finset.univ.erase i, hk1 r (Fin.insertNth (α := fun _ => ℝ) i x z' j) =
        ∏ k : Fin m, hk1 r (z' k) := by
      have h1 := Fin.prod_univ_succAbove
        (fun j : Fin (m + 1) => hk1 r (Fin.insertNth (α := fun _ => ℝ) i x z' j)) i
      have h2 := Finset.mul_prod_erase Finset.univ
        (fun j : Fin (m + 1) => hk1 r (Fin.insertNth (α := fun _ => ℝ) i x z' j)) (Finset.mem_univ i)
      have hpos : hk1 r (Fin.insertNth (α := fun _ => ℝ) i x z' i) ≠ 0 := (hk1_pos hr _).ne'
      have h3 : ∏ j ∈ Finset.univ.erase i, hk1 r (Fin.insertNth (α := fun _ => ℝ) i x z' j) =
          ∏ k : Fin m, hk1 r (Fin.insertNth (α := fun _ => ℝ) i x z' (i.succAbove k)) :=
        mul_left_cancel₀ hpos (h2.trans h1)
      rw [h3]
      refine Finset.prod_congr rfl fun k _ => by rw [Fin.insertNth_apply_succAbove]
    rw [hprod]; ring
  rw [heq1, heq2]
  obtain ⟨Cg, hCg⟩ := hg_supp.exists_bound_of_continuous hg_cont
  obtain ⟨Cgx, hCgx⟩ := hgx_supp.exists_bound_of_continuous hgx_cont
  have hprod_int : Integrable (fun z' : Fin m → ℝ => ∏ k : Fin m, hk1 r (z' k)) volume :=
    integrable_hkN m hr
  have hc_ins : Continuous (fun a : ℝ × (Fin m → ℝ) => Fin.insertNth (α := fun _ => ℝ) i a.1 a.2) :=
    continuous_pi fun j => by
      refine Fin.succAboveCases (α := fun j => Continuous (fun a : ℝ × (Fin m → ℝ) =>
          Fin.insertNth (α := fun _ => ℝ) i a.1 a.2 j)) i ?_ ?_ j
      · simp only [Fin.insertNth_apply_same]; exact continuous_fst
      · intro k; simp only [Fin.insertNth_apply_succAbove]; exact (continuous_apply k).comp continuous_snd
  have hint1 : Integrable (fun a : ℝ × (Fin m → ℝ) =>
      (∏ k : Fin m, hk1 r (a.2 k)) *
        (hk1 r a.1 * g_x (p.1 - Fin.insertNth i a.1 a.2, p.2 - r))) (volume.prod volume) := by
    have hdom : Integrable (fun a : ℝ × (Fin m → ℝ) =>
        (hk1 r a.1 * max Cgx 0) * ∏ k : Fin m, hk1 r (a.2 k)) (volume.prod volume) :=
      ((integrable_hk1 hr).mul_const (max Cgx 0)).mul_prod hprod_int
    refine hdom.mono'
      (((continuous_hkN_z m r).comp continuous_snd).mul
        (((continuous_hk1_x r).comp continuous_fst).mul
          (hgx_cont.comp ((continuous_const.sub hc_ins).prodMk continuous_const)))).aestronglyMeasurable
      (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun k _ => hk1_nonneg r (a.2 k)),
      abs_of_nonneg (hk1_nonneg r a.1)]
    have hb : |g_x (p.1 - Fin.insertNth i a.1 a.2, p.2 - r)| ≤ max Cgx 0 :=
      (Real.norm_eq_abs _ ▸ hCgx _).trans (le_max_left _ _)
    calc (∏ k : Fin m, hk1 r (a.2 k)) * (hk1 r a.1 * |g_x (p.1 - Fin.insertNth i a.1 a.2, p.2 - r)|)
        ≤ (∏ k : Fin m, hk1 r (a.2 k)) * (hk1 r a.1 * max Cgx 0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (hk1_nonneg r a.1)) (hkN_nonneg m r a.2)
      _ = (hk1 r a.1 * max Cgx 0) * ∏ k : Fin m, hk1 r (a.2 k) := by ring
  have hint2 : Integrable (fun a : ℝ × (Fin m → ℝ) =>
      (∏ k : Fin m, hk1 r (a.2 k)) *
        (hk1_dx r a.1 * g (p.1 - Fin.insertNth i a.1 a.2, p.2 - r))) (volume.prod volume) := by
    have hdom : Integrable (fun a : ℝ × (Fin m → ℝ) =>
        (|hk1_dx r a.1| * max Cg 0) * ∏ k : Fin m, hk1 r (a.2 k)) (volume.prod volume) :=
      ((integrable_hk1_dx hr).abs.mul_const (max Cg 0)).mul_prod hprod_int
    refine hdom.mono'
      (((continuous_hkN_z m r).comp continuous_snd).mul
        (((continuous_hk1_dx_x r).comp continuous_fst).mul
          (hg_cont.comp ((continuous_const.sub hc_ins).prodMk continuous_const)))).aestronglyMeasurable
      (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun k _ => hk1_nonneg r (a.2 k))]
    have hb : |g (p.1 - Fin.insertNth i a.1 a.2, p.2 - r)| ≤ max Cg 0 :=
      (Real.norm_eq_abs _ ▸ hCg _).trans (le_max_left _ _)
    calc (∏ k : Fin m, hk1 r (a.2 k)) * (|hk1_dx r a.1| * |g (p.1 - Fin.insertNth i a.1 a.2, p.2 - r)|)
        ≤ (∏ k : Fin m, hk1 r (a.2 k)) * (|hk1_dx r a.1| * max Cg 0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) (hkN_nonneg m r a.2)
      _ = (|hk1_dx r a.1| * max Cg 0) * ∏ k : Fin m, hk1 r (a.2 k) := by ring
  rw [show (volume : Measure ℝ).prod (Measure.pi fun _ : Fin m => (volume : Measure ℝ)) = volume.prod volume from rfl]
  rw [integral_prod_symm _ hint1, integral_prod_symm _ hint2]
  congr 1; funext z'
  dsimp only
  rw [integral_const_mul, integral_const_mul]
  congr 1
  let u : ℝ → ℝ := fun x => g (p.1 - Fin.insertNth i x z', p.2 - r)
  let u' : ℝ → ℝ := fun x => -g_x (p.1 - Fin.insertNth i x z', p.2 - r)
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (u' x) x := by
    intro x
    have hupd : ∀ t : ℝ, p.1 - Fin.insertNth (α := fun _ => ℝ) i t z' =
        Function.update (p.1 - Fin.insertNth (α := fun _ => ℝ) i x z') i (p.1 i - t) := by
      intro t; ext j
      refine Fin.succAboveCases (α := fun j => (p.1 - Fin.insertNth (α := fun _ => ℝ) i t z') j =
          Function.update (p.1 - Fin.insertNth (α := fun _ => ℝ) i x z') i (p.1 i - t) j) i ?_ ?_ j
      · simp
      · intro k; simp [Fin.succAbove_ne]
    have h1 := hderiv (p.1 - Fin.insertNth (α := fun _ => ℝ) i x z', p.2 - r)
    have h2 : HasDerivAt (fun t : ℝ => p.1 i - t) (-1) x :=
      ((hasDerivAt_const x (p.1 i)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hpt : (p.1 - Fin.insertNth (α := fun _ => ℝ) i x z') i = p.1 i - x := by simp
    change HasDerivAt _ _ ((p.1 - Fin.insertNth (α := fun _ => ℝ) i x z') i) at h1
    rw [hpt] at h1
    have h3 := h1.comp x h2
    have h3' : HasDerivAt u (g_x (p.1 - Fin.insertNth (α := fun _ => ℝ) i x z', p.2 - r) * (-1)) x :=
      h3.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp only [u, Function.comp_apply, hupd t])
    exact h3'.congr_deriv (by simp only [u']; ring)
  have hc_x : Continuous (fun x : ℝ => Fin.insertNth (α := fun _ => ℝ) i x z') :=
    continuous_pi fun j => by
      refine Fin.succAboveCases (α := fun j => Continuous (fun x : ℝ => Fin.insertNth (α := fun _ => ℝ) i x z' j)) i ?_ ?_ j
      · simp only [Fin.insertNth_apply_same]; exact continuous_id
      · intro k; simp only [Fin.insertNth_apply_succAbove]; exact continuous_const
  have hu_cont : Continuous u := hg_cont.comp ((continuous_const.sub hc_x).prodMk continuous_const)
  have hu'_cont : Continuous u' := (hgx_cont.comp ((continuous_const.sub hc_x).prodMk continuous_const)).neg
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := u) (u' := u') (v := hk1 r) (v' := hk1_dx r)
    (fun x _ => hu_deriv x) (fun x _ => hasDerivAt_hk1_x hr x)
    (by
      refine ((integrable_hk1_dx hr).abs.const_mul (max Cg 0)).mono'
        (hu_cont.mul (continuous_hk1_dx_x r)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _ ▸ hCg _).trans (le_max_left _ _)) (abs_nonneg _))
    (by
      refine ((integrable_hk1 hr).const_mul (max Cgx 0)).mono'
        (hu'_cont.mul (continuous_hk1_x r)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk1_nonneg r x)]
      have hb : |u' x| ≤ max Cgx 0 := by
        simp only [u', abs_neg]; exact (Real.norm_eq_abs _ ▸ hCgx _).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right hb (hk1_nonneg r x))
    (by
      refine ((integrable_hk1 hr).const_mul (max Cg 0)).mono'
        (hu_cont.mul (continuous_hk1_x r)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk1_nonneg r x)]
      exact mul_le_mul_of_nonneg_right
        ((Real.norm_eq_abs _ ▸ hCg _).trans (le_max_left _ _)) (hk1_nonneg r x))
  have hlhs : ∫ x : ℝ, hk1 r x * g_x (p.1 - Fin.insertNth i x z', p.2 - r) =
      -∫ x : ℝ, u' x * hk1 r x := by
    rw [← integral_neg]; congr 1; funext x; simp only [u']; ring
  have hrhs : ∫ x : ℝ, hk1_dx r x * g (p.1 - Fin.insertNth i x z', p.2 - r) =
      ∫ x : ℝ, u x * hk1_dx r x := by
    congr 1; funext x; simp only [u]; ring
  rw [hlhs, hrhs, hibp]

/-- Second 1D integration by parts step for `hk1_dxx` vs `hk1_dx`. -/
lemma integral_hk1_dxx_ibp {m : ℕ} {r : ℝ} (hr : 0 < r) (i : Fin (m + 1))
    {g g_x : (Fin (m + 1) → ℝ) × ℝ → ℝ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    (hgx_cont : Continuous g_x) (hgx_supp : HasCompactSupport g_x)
    (hderiv : ∀ p, HasDerivAt (fun x => g (Function.update p.1 i x, p.2)) (g_x p) (p.1 i))
    (p : (Fin (m + 1) → ℝ) × ℝ) :
    ∫ z : Fin (m + 1) → ℝ, (hk1_dxx r (z i) * ∏ j ∈ Finset.univ.erase i, hk1 r (z j)) *
        g (p.1 - z, p.2 - r) =
      ∫ z : Fin (m + 1) → ℝ, (hk1_dx r (z i) * ∏ j ∈ Finset.univ.erase i, hk1 r (z j)) *
        g_x (p.1 - z, p.2 - r) := by
  let mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) i).symm
  change ∫ z : Fin (m + 1) → ℝ, (hk1_dxx r (z i) * ∏ j ∈ Finset.univ.erase i, hk1 r (z j)) *
      g (p.1 - z, p.2 - r) ∂(Measure.pi fun _ : Fin (m + 1) => (volume : Measure ℝ)) =
    ∫ z : Fin (m + 1) → ℝ, (hk1_dx r (z i) * ∏ j ∈ Finset.univ.erase i, hk1 r (z j)) *
      g_x (p.1 - z, p.2 - r) ∂(Measure.pi fun _ : Fin (m + 1) => (volume : Measure ℝ))
  rw [← mp.integral_comp', ← mp.integral_comp']
  have heq1 : (fun a : ℝ × (Fin m → ℝ) =>
      (hk1_dxx r (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm a) i) *
        ∏ j ∈ Finset.univ.erase i,
          hk1 r (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm a) j)) *
        g (p.1 - (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm a, p.2 - r)) =
      fun a => (∏ k : Fin m, hk1 r (a.2 k)) *
        (hk1_dxx r a.1 * g (p.1 - Fin.insertNth i a.1 a.2, p.2 - r)) := by
    funext ⟨x, z'⟩
    change (hk1_dxx r (Fin.insertNth (α := fun _ => ℝ) i x z' i) *
        ∏ j ∈ Finset.univ.erase i, hk1 r (Fin.insertNth (α := fun _ => ℝ) i x z' j)) *
        g (p.1 - Fin.insertNth (α := fun _ => ℝ) i x z', p.2 - r) = _
    rw [Fin.insertNth_apply_same]
    have hprod : ∏ j ∈ Finset.univ.erase i, hk1 r (Fin.insertNth (α := fun _ => ℝ) i x z' j) =
        ∏ k : Fin m, hk1 r (z' k) := by
      have h1 := Fin.prod_univ_succAbove
        (fun j : Fin (m + 1) => hk1 r (Fin.insertNth (α := fun _ => ℝ) i x z' j)) i
      have h2 := Finset.mul_prod_erase Finset.univ
        (fun j : Fin (m + 1) => hk1 r (Fin.insertNth (α := fun _ => ℝ) i x z' j)) (Finset.mem_univ i)
      have hpos : hk1 r (Fin.insertNth (α := fun _ => ℝ) i x z' i) ≠ 0 := (hk1_pos hr _).ne'
      have h3 : ∏ j ∈ Finset.univ.erase i, hk1 r (Fin.insertNth (α := fun _ => ℝ) i x z' j) =
          ∏ k : Fin m, hk1 r (Fin.insertNth (α := fun _ => ℝ) i x z' (i.succAbove k)) :=
        mul_left_cancel₀ hpos (h2.trans h1)
      rw [h3]
      refine Finset.prod_congr rfl fun k _ => by rw [Fin.insertNth_apply_succAbove]
    rw [hprod]; ring
  have heq2 : (fun a : ℝ × (Fin m → ℝ) =>
      (hk1_dx r (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm a) i) *
        ∏ j ∈ Finset.univ.erase i,
          hk1 r (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm a) j)) *
        g_x (p.1 - (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm a, p.2 - r)) =
      fun a => (∏ k : Fin m, hk1 r (a.2 k)) *
        (hk1_dx r a.1 * g_x (p.1 - Fin.insertNth i a.1 a.2, p.2 - r)) := by
    funext ⟨x, z'⟩
    change (hk1_dx r (Fin.insertNth (α := fun _ => ℝ) i x z' i) *
        ∏ j ∈ Finset.univ.erase i, hk1 r (Fin.insertNth (α := fun _ => ℝ) i x z' j)) *
        g_x (p.1 - Fin.insertNth (α := fun _ => ℝ) i x z', p.2 - r) = _
    rw [Fin.insertNth_apply_same]
    have hprod : ∏ j ∈ Finset.univ.erase i, hk1 r (Fin.insertNth (α := fun _ => ℝ) i x z' j) =
        ∏ k : Fin m, hk1 r (z' k) := by
      have h1 := Fin.prod_univ_succAbove
        (fun j : Fin (m + 1) => hk1 r (Fin.insertNth (α := fun _ => ℝ) i x z' j)) i
      have h2 := Finset.mul_prod_erase Finset.univ
        (fun j : Fin (m + 1) => hk1 r (Fin.insertNth (α := fun _ => ℝ) i x z' j)) (Finset.mem_univ i)
      have hpos : hk1 r (Fin.insertNth (α := fun _ => ℝ) i x z' i) ≠ 0 := (hk1_pos hr _).ne'
      have h3 : ∏ j ∈ Finset.univ.erase i, hk1 r (Fin.insertNth (α := fun _ => ℝ) i x z' j) =
          ∏ k : Fin m, hk1 r (Fin.insertNth (α := fun _ => ℝ) i x z' (i.succAbove k)) :=
        mul_left_cancel₀ hpos (h2.trans h1)
      rw [h3]
      refine Finset.prod_congr rfl fun k _ => by rw [Fin.insertNth_apply_succAbove]
    rw [hprod]; ring
  rw [heq1, heq2]
  obtain ⟨Cg, hCg⟩ := hg_supp.exists_bound_of_continuous hg_cont
  obtain ⟨Cgx, hCgx⟩ := hgx_supp.exists_bound_of_continuous hgx_cont
  have hprod_int : Integrable (fun z' : Fin m → ℝ => ∏ k : Fin m, hk1 r (z' k)) volume :=
    integrable_hkN m hr
  have hc_ins : Continuous (fun a : ℝ × (Fin m → ℝ) => Fin.insertNth (α := fun _ => ℝ) i a.1 a.2) :=
    continuous_pi fun j => by
      refine Fin.succAboveCases (α := fun j => Continuous (fun a : ℝ × (Fin m → ℝ) =>
          Fin.insertNth (α := fun _ => ℝ) i a.1 a.2 j)) i ?_ ?_ j
      · simp only [Fin.insertNth_apply_same]; exact continuous_fst
      · intro k; simp only [Fin.insertNth_apply_succAbove]; exact (continuous_apply k).comp continuous_snd
  have hint1 : Integrable (fun a : ℝ × (Fin m → ℝ) =>
      (∏ k : Fin m, hk1 r (a.2 k)) *
        (hk1_dxx r a.1 * g (p.1 - Fin.insertNth i a.1 a.2, p.2 - r))) (volume.prod volume) := by
    have hdom : Integrable (fun a : ℝ × (Fin m → ℝ) =>
        (|hk1_dxx r a.1| * max Cg 0) * ∏ k : Fin m, hk1 r (a.2 k)) (volume.prod volume) :=
      ((integrable_hk1_dxx hr).abs.mul_const (max Cg 0)).mul_prod hprod_int
    refine hdom.mono'
      (((continuous_hkN_z m r).comp continuous_snd).mul
        (((continuous_hk1_dxx_x r).comp continuous_fst).mul
          (hg_cont.comp ((continuous_const.sub hc_ins).prodMk continuous_const)))).aestronglyMeasurable
      (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun k _ => hk1_nonneg r (a.2 k))]
    have hb : |g (p.1 - Fin.insertNth i a.1 a.2, p.2 - r)| ≤ max Cg 0 :=
      (Real.norm_eq_abs _ ▸ hCg _).trans (le_max_left _ _)
    calc (∏ k : Fin m, hk1 r (a.2 k)) * (|hk1_dxx r a.1| * |g (p.1 - Fin.insertNth i a.1 a.2, p.2 - r)|)
        ≤ (∏ k : Fin m, hk1 r (a.2 k)) * (|hk1_dxx r a.1| * max Cg 0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) (hkN_nonneg m r a.2)
      _ = (|hk1_dxx r a.1| * max Cg 0) * ∏ k : Fin m, hk1 r (a.2 k) := by ring
  have hint2 : Integrable (fun a : ℝ × (Fin m → ℝ) =>
      (∏ k : Fin m, hk1 r (a.2 k)) *
        (hk1_dx r a.1 * g_x (p.1 - Fin.insertNth i a.1 a.2, p.2 - r))) (volume.prod volume) := by
    have hdom : Integrable (fun a : ℝ × (Fin m → ℝ) =>
        (|hk1_dx r a.1| * max Cgx 0) * ∏ k : Fin m, hk1 r (a.2 k)) (volume.prod volume) :=
      ((integrable_hk1_dx hr).abs.mul_const (max Cgx 0)).mul_prod hprod_int
    refine hdom.mono'
      (((continuous_hkN_z m r).comp continuous_snd).mul
        (((continuous_hk1_dx_x r).comp continuous_fst).mul
          (hgx_cont.comp ((continuous_const.sub hc_ins).prodMk continuous_const)))).aestronglyMeasurable
      (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun k _ => hk1_nonneg r (a.2 k))]
    have hb : |g_x (p.1 - Fin.insertNth i a.1 a.2, p.2 - r)| ≤ max Cgx 0 :=
      (Real.norm_eq_abs _ ▸ hCgx _).trans (le_max_left _ _)
    calc (∏ k : Fin m, hk1 r (a.2 k)) * (|hk1_dx r a.1| * |g_x (p.1 - Fin.insertNth i a.1 a.2, p.2 - r)|)
        ≤ (∏ k : Fin m, hk1 r (a.2 k)) * (|hk1_dx r a.1| * max Cgx 0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) (hkN_nonneg m r a.2)
      _ = (|hk1_dx r a.1| * max Cgx 0) * ∏ k : Fin m, hk1 r (a.2 k) := by ring
  rw [show (volume : Measure ℝ).prod (Measure.pi fun _ : Fin m => (volume : Measure ℝ)) = volume.prod volume from rfl]
  rw [integral_prod_symm _ hint1, integral_prod_symm _ hint2]
  congr 1; funext z'
  dsimp only
  rw [integral_const_mul, integral_const_mul]
  congr 1
  let u : ℝ → ℝ := fun x => g (p.1 - Fin.insertNth i x z', p.2 - r)
  let u' : ℝ → ℝ := fun x => -g_x (p.1 - Fin.insertNth i x z', p.2 - r)
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (u' x) x := by
    intro x
    have hupd : ∀ t : ℝ, p.1 - Fin.insertNth (α := fun _ => ℝ) i t z' =
        Function.update (p.1 - Fin.insertNth (α := fun _ => ℝ) i x z') i (p.1 i - t) := by
      intro t; ext j
      refine Fin.succAboveCases (α := fun j => (p.1 - Fin.insertNth (α := fun _ => ℝ) i t z') j =
          Function.update (p.1 - Fin.insertNth (α := fun _ => ℝ) i x z') i (p.1 i - t) j) i ?_ ?_ j
      · simp
      · intro k; simp [Fin.succAbove_ne]
    have h1 := hderiv (p.1 - Fin.insertNth (α := fun _ => ℝ) i x z', p.2 - r)
    have h2 : HasDerivAt (fun t : ℝ => p.1 i - t) (-1) x :=
      ((hasDerivAt_const x (p.1 i)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hpt : (p.1 - Fin.insertNth (α := fun _ => ℝ) i x z') i = p.1 i - x := by simp
    change HasDerivAt _ _ ((p.1 - Fin.insertNth (α := fun _ => ℝ) i x z') i) at h1
    rw [hpt] at h1
    have h3 := h1.comp x h2
    have h3' : HasDerivAt u (g_x (p.1 - Fin.insertNth (α := fun _ => ℝ) i x z', p.2 - r) * (-1)) x :=
      h3.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp only [u, Function.comp_apply, hupd t])
    exact h3'.congr_deriv (by simp only [u']; ring)
  have hc_x : Continuous (fun x : ℝ => Fin.insertNth (α := fun _ => ℝ) i x z') :=
    continuous_pi fun j => by
      refine Fin.succAboveCases (α := fun j => Continuous (fun x : ℝ => Fin.insertNth (α := fun _ => ℝ) i x z' j)) i ?_ ?_ j
      · simp only [Fin.insertNth_apply_same]; exact continuous_id
      · intro k; simp only [Fin.insertNth_apply_succAbove]; exact continuous_const
  have hu_cont : Continuous u := hg_cont.comp ((continuous_const.sub hc_x).prodMk continuous_const)
  have hu'_cont : Continuous u' := (hgx_cont.comp ((continuous_const.sub hc_x).prodMk continuous_const)).neg
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := u) (u' := u') (v := hk1_dx r) (v' := hk1_dxx r)
    (fun x _ => hu_deriv x) (fun x _ => hasDerivAt_hk1_dx_x hr x)
    (by
      refine ((integrable_hk1_dxx hr).abs.const_mul (max Cg 0)).mono'
        (hu_cont.mul (continuous_hk1_dxx_x r)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _ ▸ hCg _).trans (le_max_left _ _)) (abs_nonneg _))
    (by
      refine ((integrable_hk1_dx hr).abs.const_mul (max Cgx 0)).mono'
        (hu'_cont.mul (continuous_hk1_dx_x r)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      have hb : |u' x| ≤ max Cgx 0 := by
        simp only [u', abs_neg]; exact (Real.norm_eq_abs _ ▸ hCgx _).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right hb (abs_nonneg _))
    (by
      refine ((integrable_hk1_dx hr).abs.const_mul (max Cg 0)).mono'
        (hu_cont.mul (continuous_hk1_dx_x r)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        ((Real.norm_eq_abs _ ▸ hCg _).trans (le_max_left _ _)) (abs_nonneg _))
  have hlhs : ∫ x : ℝ, hk1_dxx r x * g (p.1 - Fin.insertNth i x z', p.2 - r) =
      ∫ x : ℝ, u x * hk1_dxx r x := by
    congr 1; funext x; simp only [u]; ring
  have hrhs : ∫ x : ℝ, hk1_dx r x * g_x (p.1 - Fin.insertNth i x z', p.2 - r) =
      -∫ x : ℝ, u' x * hk1_dx r x := by
    rw [← integral_neg]; congr 1; funext x; simp only [u']; ring
  rw [hlhs, hrhs, hibp]

/-- Time derivative of the heat semigroup `∂_r (P_r φ) = P_r (heatAdj φ)`. -/
lemma hasDerivAt_heatSemigroup {m : ℕ} {φ : (Fin (m + 1) → ℝ) × ℝ → ℝ}
    (hφ : HasHeatDerivs φ) {r₀ : ℝ} (hr₀ : 0 < r₀) (p : (Fin (m + 1) → ℝ) × ℝ) :
    HasDerivAt (fun r => heatSemigroup r φ p) (heatSemigroup r₀ hφ.adj p) r₀ := by
  obtain ⟨C0, hC0⟩ := hφ.supp.exists_bound_of_continuous hφ.cont
  obtain ⟨C1, hC1⟩ := hφ.dt_supp.exists_bound_of_continuous hφ.dt_cont
  let M0 : ℝ := max C0 0
  let M1 : ℝ := max C1 0
  let F : ℝ → (Fin (m + 1) → ℝ) → ℝ := fun r z => hkN (m + 1) r z * φ (p.1 - z, p.2 - r)
  let F' : ℝ → (Fin (m + 1) → ℝ) → ℝ := fun r z =>
    ((1 / 2) * ∑ i : Fin (m + 1), hk1_dxx r (z i) * ∏ j ∈ Finset.univ.erase i, hk1 r (z j)) *
      φ (p.1 - z, p.2 - r) +
    hkN (m + 1) r z * (-hφ.dt (p.1 - z, p.2 - r))
  let s : Set ℝ := Set.Ioo (r₀ / 2) (2 * r₀)
  have hs : s ∈ 𝓝 r₀ := Ioo_mem_nhds (by linarith) (by linarith)
  let A : ℝ := (Real.sqrt (Real.pi * r₀))⁻¹
  let B_const : ℝ := ((1 / 2) * ((m + 1 : ℕ) : ℝ) * (40 / r₀) * M0 + M1) * A ^ (m + 1)
  let bound : (Fin (m + 1) → ℝ) → ℝ := fun z =>
    B_const * ∏ i : Fin (m + 1), Real.exp (-(1 / (8 * r₀)) * (z i) ^ 2)
  have hbound_int : Integrable bound volume :=
    (integrable_fin_prod (fun _ => by fun_prop)
      (fun _ => integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (8 * r₀)))).const_mul B_const
  have hdiff_pt : ∀ z : Fin (m + 1) → ℝ, ∀ r ∈ s, HasDerivAt (F · z) (F' r z) r := by
    intro z r hr
    have hr_pos : 0 < r := by linarith [hr.1]
    have h1 := hasDerivAt_hkN_r (m + 1) hr_pos z
    have h2 : HasDerivAt (fun t : ℝ => φ (p.1 - z, p.2 - t)) (-hφ.dt (p.1 - z, p.2 - r)) r := by
      have ha := hφ.hasDeriv_t (p.1 - z, p.2 - r)
      have hb : HasDerivAt (fun t : ℝ => p.2 - t) (-1) r :=
        ((hasDerivAt_const r p.2).sub (hasDerivAt_id r)).congr_deriv (by ring)
      have hcomp : HasDerivAt _ (hφ.dt (p.1 - z, p.2 - r) * (-1)) r := ha.comp r hb
      exact hcomp.congr_deriv (by ring)
    exact h1.mul h2
  have hF'_bound : ∀ z : Fin (m + 1) → ℝ, ∀ r ∈ s, ‖F' r z‖ ≤ bound z := by
    intro z r hr
    rw [Real.norm_eq_abs]
    have hterm1 : ∀ i : Fin (m + 1),
        |hk1_dxx r (z i) * ∏ j ∈ Finset.univ.erase i, hk1 r (z j)| ≤
        (40 / r₀) * A ^ (m + 1) * ∏ j : Fin (m + 1), Real.exp (-(1 / (8 * r₀)) * (z j) ^ 2) := by
      intro i
      rw [abs_mul, Finset.abs_prod]
      have h1 := hk1_dxx_loc_bound hr₀ hr (z i)
      have h2 : ∏ j ∈ Finset.univ.erase i, |hk1 r (z j)| ≤
          ∏ j ∈ Finset.univ.erase i, (A * Real.exp (-(1 / (8 * r₀)) * (z j) ^ 2)) := by
        refine Finset.prod_le_prod (fun j _ => abs_nonneg _) fun j _ => ?_
        rw [abs_of_nonneg (hk1_nonneg r (z j))]
        exact hk1_loc_bound hr₀ hr (z j)
      have hprod_split :
          (A * Real.exp (-(1 / (8 * r₀)) * (z i) ^ 2)) *
            ∏ j ∈ Finset.univ.erase i, (A * Real.exp (-(1 / (8 * r₀)) * (z j) ^ 2)) =
          A ^ (m + 1) * ∏ j : Fin (m + 1), Real.exp (-(1 / (8 * r₀)) * (z j) ^ 2) := by
        rw [Finset.mul_prod_erase Finset.univ (fun j => A * Real.exp (-(1 / (8 * r₀)) * (z j) ^ 2))
          (Finset.mem_univ i), Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc |hk1_dxx r (z i)| * ∏ j ∈ Finset.univ.erase i, |hk1 r (z j)|
          ≤ ((40 / r₀) * A * Real.exp (-(1 / (8 * r₀)) * (z i) ^ 2)) *
              ∏ j ∈ Finset.univ.erase i, (A * Real.exp (-(1 / (8 * r₀)) * (z j) ^ 2)) :=
            mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ = (40 / r₀) * ((A * Real.exp (-(1 / (8 * r₀)) * (z i) ^ 2)) *
              ∏ j ∈ Finset.univ.erase i, (A * Real.exp (-(1 / (8 * r₀)) * (z j) ^ 2))) := by ring
        _ = (40 / r₀) * A ^ (m + 1) * ∏ j : Fin (m + 1), Real.exp (-(1 / (8 * r₀)) * (z j) ^ 2) := by
            rw [hprod_split]; ring
    have hhkN : hkN (m + 1) r z ≤
        A ^ (m + 1) * ∏ j : Fin (m + 1), Real.exp (-(1 / (8 * r₀)) * (z j) ^ 2) := by
      unfold hkN
      calc ∏ j : Fin (m + 1), hk1 r (z j)
          ≤ ∏ j : Fin (m + 1), (A * Real.exp (-(1 / (8 * r₀)) * (z j) ^ 2)) :=
            Finset.prod_le_prod (fun j _ => hk1_nonneg r (z j)) fun j _ => hk1_loc_bound hr₀ hr (z j)
        _ = A ^ (m + 1) * ∏ j : Fin (m + 1), Real.exp (-(1 / (8 * r₀)) * (z j) ^ 2) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hb0 : |φ (p.1 - z, p.2 - r)| ≤ M0 := (Real.norm_eq_abs _ ▸ hC0 _).trans (le_max_left _ _)
    have hb1 : |hφ.dt (p.1 - z, p.2 - r)| ≤ M1 := (Real.norm_eq_abs _ ▸ hC1 _).trans (le_max_left _ _)
    have hsum : |∑ i : Fin (m + 1), hk1_dxx r (z i) * ∏ j ∈ Finset.univ.erase i, hk1 r (z j)| ≤
        ((m + 1 : ℕ) : ℝ) * ((40 / r₀) * A ^ (m + 1) *
          ∏ j : Fin (m + 1), Real.exp (-(1 / (8 * r₀)) * (z j) ^ 2)) := by
      calc |∑ i : Fin (m + 1), hk1_dxx r (z i) * ∏ j ∈ Finset.univ.erase i, hk1 r (z j)|
          ≤ ∑ i : Fin (m + 1), |hk1_dxx r (z i) * ∏ j ∈ Finset.univ.erase i, hk1 r (z j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (m + 1), ((40 / r₀) * A ^ (m + 1) *
              ∏ j : Fin (m + 1), Real.exp (-(1 / (8 * r₀)) * (z j) ^ 2)) :=
            Finset.sum_le_sum fun i _ => hterm1 i
        _ = _ := by simp
    calc |F' r z|
        ≤ |((1 / 2) * ∑ i : Fin (m + 1), hk1_dxx r (z i) * ∏ j ∈ Finset.univ.erase i, hk1 r (z j)) *
              φ (p.1 - z, p.2 - r)| +
            |hkN (m + 1) r z * (-hφ.dt (p.1 - z, p.2 - r))| := abs_add_le _ _
      _ ≤ (1 / 2) * (((m + 1 : ℕ) : ℝ) * ((40 / r₀) * A ^ (m + 1) *
              ∏ j : Fin (m + 1), Real.exp (-(1 / (8 * r₀)) * (z j) ^ 2))) * M0 +
            (A ^ (m + 1) * ∏ j : Fin (m + 1), Real.exp (-(1 / (8 * r₀)) * (z j) ^ 2)) * M1 := by
          refine add_le_add ?_ ?_
          · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hsum (by positivity)) hb0 (abs_nonneg _) (by positivity)
          · rw [abs_mul, abs_neg, abs_of_nonneg (hkN_nonneg (m + 1) r z)]
            exact mul_le_mul hhkN hb1 (abs_nonneg _) (by positivity)
      _ = bound z := by simp only [bound, B_const]; ring
  have hF_meas : ∀ᶠ r in 𝓝 r₀, AEStronglyMeasurable (F r) volume := by
    refine Eventually.of_forall fun r => ?_
    exact ((continuous_hkN_z (m + 1) r).mul
      (hφ.cont.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable
  have hF_int : Integrable (F r₀) volume := by
    refine ((integrable_hkN (m + 1) hr₀).const_mul M0).mono'
      ((continuous_hkN_z (m + 1) r₀).mul
        (hφ.cont.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkN_nonneg (m + 1) r₀ z), mul_comm M0]
    exact mul_le_mul_of_nonneg_left
      ((Real.norm_eq_abs _ ▸ hC0 _).trans (le_max_left _ _)) (hkN_nonneg (m + 1) r₀ z)
  have hF'_meas : AEStronglyMeasurable (F' r₀) volume := by
    have hc1 : Continuous (fun z : Fin (m + 1) → ℝ =>
        (1 / 2) * ∑ i : Fin (m + 1), hk1_dxx r₀ (z i) * ∏ j ∈ Finset.univ.erase i, hk1 r₀ (z j)) :=
      continuous_const.mul (continuous_finsetSum _ fun i _ =>
        ((continuous_hk1_dxx_x r₀).comp (continuous_apply i)).mul
          (continuous_finsetProd _ fun j _ => (continuous_hk1_x r₀).comp (continuous_apply j)))
    exact ((hc1.mul (hφ.cont.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).add
      ((continuous_hkN_z (m + 1) r₀).mul
        ((hφ.dt_cont.comp ((continuous_const.sub continuous_id).prodMk continuous_const)).neg))).aestronglyMeasurable
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    (ae_of_all _ hF'_bound) hbound_int (ae_of_all _ hdiff_pt)).2
  have heval : ∫ z : Fin (m + 1) → ℝ, F' r₀ z = heatSemigroup r₀ hφ.adj p := by
    have hint_t : Integrable (fun z : Fin (m + 1) → ℝ =>
        hkN (m + 1) r₀ z * (-hφ.dt (p.1 - z, p.2 - r₀))) volume := by
      refine ((integrable_hkN (m + 1) hr₀).const_mul M1).mono' ?_ (ae_of_all _ fun z => ?_)
      · exact ((continuous_hkN_z (m + 1) r₀).mul
          ((hφ.dt_cont.comp ((continuous_const.sub continuous_id).prodMk continuous_const)).neg)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (hkN_nonneg (m + 1) r₀ z), mul_comm M1]
        exact mul_le_mul_of_nonneg_left
          ((Real.norm_eq_abs _ ▸ hC1 _).trans (le_max_left _ _)) (hkN_nonneg (m + 1) r₀ z)
    have hint_i : ∀ i : Fin (m + 1), Integrable (fun z : Fin (m + 1) → ℝ =>
        (hk1_dxx r₀ (z i) * ∏ j ∈ Finset.univ.erase i, hk1 r₀ (z j)) * φ (p.1 - z, p.2 - r₀)) volume := by
      intro i
      let g_i : Fin (m + 1) → ℝ → ℝ := fun j x => if j = i then |hk1_dxx r₀ x| else hk1 r₀ x
      have hg_int : Integrable (fun z : Fin (m + 1) → ℝ => ∏ j : Fin (m + 1), g_i j (z j)) volume :=
        integrable_fin_prod
          (fun j => by by_cases hji : j = i <;> simp [g_i, hji] <;>
            [exact (continuous_hk1_dxx_x r₀).abs.measurable; exact (continuous_hk1_x r₀).measurable])
          (fun j => by by_cases hji : j = i <;> simp [g_i, hji] <;>
            [exact (integrable_hk1_dxx hr₀).abs; exact integrable_hk1 hr₀])
      refine (hg_int.const_mul M0).mono' ?_ (ae_of_all _ fun z => ?_)
      · exact ((((continuous_hk1_dxx_x r₀).comp (continuous_apply i)).mul
          (continuous_finsetProd _ fun j _ => (continuous_hk1_x r₀).comp (continuous_apply j))).mul
          (hφ.cont.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod]
        have hprod_eq : |hk1_dxx r₀ (z i)| * ∏ j ∈ Finset.univ.erase i, |hk1 r₀ (z j)| =
            ∏ j : Fin (m + 1), g_i j (z j) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          congr 1
          · simp [g_i]
          · refine Finset.prod_congr rfl fun j hj => ?_
            have hne : j ≠ i := Finset.ne_of_mem_erase hj
            simp [g_i, hne, abs_of_nonneg (hk1_nonneg r₀ (z j))]
        rw [hprod_eq, mul_comm M0]
        exact mul_le_mul_of_nonneg_left
          ((Real.norm_eq_abs _ ▸ hC0 _).trans (le_max_left _ _))
          (Finset.prod_nonneg fun j _ => by by_cases hji : j = i <;> simp [g_i, hji, hk1_nonneg])
    have hF'_split : ∀ z : Fin (m + 1) → ℝ, F' r₀ z =
        (1 / 2) * (∑ i : Fin (m + 1),
          (hk1_dxx r₀ (z i) * ∏ j ∈ Finset.univ.erase i, hk1 r₀ (z j)) * φ (p.1 - z, p.2 - r₀)) +
        hkN (m + 1) r₀ z * (-hφ.dt (p.1 - z, p.2 - r₀)) := by
      intro z; simp only [F', Finset.sum_mul, mul_assoc]
    simp_rw [hF'_split]
    rw [integral_add ((integrable_finsetSum _ fun i _ => hint_i i).const_mul (1 / 2)) hint_t,
      integral_const_mul, integral_finsetSum _ fun i _ => hint_i i]
    have hibp_twice : ∀ i : Fin (m + 1),
        ∫ z : Fin (m + 1) → ℝ,
          (hk1_dxx r₀ (z i) * ∏ j ∈ Finset.univ.erase i, hk1 r₀ (z j)) * φ (p.1 - z, p.2 - r₀) =
        ∫ z : Fin (m + 1) → ℝ, hkN (m + 1) r₀ z * hφ.dxx i (p.1 - z, p.2 - r₀) := by
      intro i
      rw [integral_hk1_dxx_ibp hr₀ i hφ.cont hφ.supp (hφ.dx_cont i) (hφ.dx_supp i) (hφ.hasDeriv_x i) p]
      exact (integral_hk1_dx_ibp hr₀ i (hφ.dx_cont i) (hφ.dx_supp i) (hφ.dxx_cont i) (hφ.dxx_supp i)
        (hφ.hasDeriv_xx i) p).symm
    simp_rw [hibp_twice]
    have hint_dxx : ∀ i : Fin (m + 1), Integrable (fun z : Fin (m + 1) → ℝ =>
        hkN (m + 1) r₀ z * hφ.dxx i (p.1 - z, p.2 - r₀)) volume := by
      intro i
      obtain ⟨C2, hC2⟩ := (hφ.dxx_supp i).exists_bound_of_continuous (hφ.dxx_cont i)
      refine ((integrable_hkN (m + 1) hr₀).const_mul (max C2 0)).mono' ?_ (ae_of_all _ fun z => ?_)
      · exact ((continuous_hkN_z (m + 1) r₀).mul
          ((hφ.dxx_cont i).comp ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkN_nonneg (m + 1) r₀ z), mul_comm (max C2 0)]
        exact mul_le_mul_of_nonneg_left
          ((Real.norm_eq_abs _ ▸ hC2 _).trans (le_max_left _ _)) (hkN_nonneg (m + 1) r₀ z)
    rw [← integral_finsetSum _ fun i _ => hint_dxx i, ← integral_const_mul,
      ← integral_add ((integrable_finsetSum _ fun i _ => hint_dxx i).const_mul (1 / 2)) hint_t]
    unfold heatSemigroup HasHeatDerivs.adj
    congr 1; funext z
    rw [← Finset.mul_sum]; ring
  rw [← heval]
  exact hmain

/-- Fundamental theorem of calculus for `heatSemigroup` from `0` to `h > 0`. -/
lemma heatSemigroup_sub_eq_integral {m : ℕ} {φ : (Fin (m + 1) → ℝ) × ℝ → ℝ}
    (hφ : HasHeatDerivs φ) {h : ℝ} (hh : 0 < h) (p : (Fin (m + 1) → ℝ) × ℝ) :
    heatSemigroup h φ p - φ p = ∫ r in (0 : ℝ)..h, heatSemigroup r hφ.adj p := by
  obtain ⟨Ca, hCa⟩ := hφ.adj_supp.exists_bound_of_continuous hφ.adj_cont
  let Ma : ℝ := max Ca 0
  have hint : IntervalIntegrable (fun r => heatSemigroup r hφ.adj p) volume 0 h := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hh.le]
    have hcont_Ioo : ContinuousOn (fun r => heatSemigroup r hφ.adj p) (Set.Ioo 0 h) :=
      fun r hr => (continuousAt_heatSemigroup_r hφ.adj_cont hφ.adj_supp hr.1 p).continuousWithinAt
    have hmeas : AEStronglyMeasurable (fun r => heatSemigroup r hφ.adj p) (volume.restrict (Set.Ioo 0 h)) :=
      hcont_Ioo.aestronglyMeasurable measurableSet_Ioo
    refine (integrableOn_const (by exact measure_Ioo_lt_top.ne : volume (Set.Ioo 0 h) ≠ ⊤) (C := Ma)).mono'
      hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs]
    exact heatSemigroup_bound hr.1 hφ.adj_cont
      (fun q => (Real.norm_eq_abs _ ▸ hCa q).trans (le_max_left _ _)) p
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hh
    (f := fun r => heatSemigroup r φ p) (f' := fun r => heatSemigroup r hφ.adj p)
    (fun r hr => hasDerivAt_heatSemigroup hφ hr.1 p)
    hint
    (heatSemigroup_tendsto_pointwise hφ.cont hφ.supp p)
    ((continuousAt_heatSemigroup_r hφ.cont hφ.supp hh p).tendsto.mono_left nhdsWithin_le_nhds)
  exact hftc.symm

/-- Measurability of `p ↦ ∫ z, gaussProdPDF n h z * u (p.1 + z, p.2 + h)` for bounded measurable `u`. -/
lemma measurable_gaussProdPDF_conv {n : ℕ} {h : ℝ≥0} (hh : h ≠ 0) {M : ℝ}
    {u : (Fin n → ℝ) × ℝ → ℝ} (hu_meas : Measurable u) (hu_bound : ∀ p, |u p| ≤ M) :
    Measurable (fun p : (Fin n → ℝ) × ℝ =>
      ∫ z : Fin n → ℝ, gaussProdPDF n h z * u (p.1 + z, p.2 + (h : ℝ))) := by
  let ν : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => gaussianReal 0 h
  have : IsProbabilityMeasure ν := inferInstance
  have heq : (fun p : (Fin n → ℝ) × ℝ =>
      ∫ z : Fin n → ℝ, gaussProdPDF n h z * u (p.1 + z, p.2 + (h : ℝ))) =
      fun p => (∫⁻ z, ENNReal.ofReal (u (p.1 + z, p.2 + (h : ℝ)) + M) ∂ν).toReal - M := by
    funext p
    rw [← integral_pi_gaussianReal hh]
    have hm_z : Measurable (fun z : Fin n → ℝ => u (p.1 + z, p.2 + (h : ℝ))) :=
      hu_meas.comp ((measurable_const.add measurable_id).prodMk measurable_const)
    have hint_z : Integrable (fun z => u (p.1 + z, p.2 + (h : ℝ))) ν :=
      Integrable.of_bound hm_z.aestronglyMeasurable M
        (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hu_bound _)
    have hnn : ∀ z, 0 ≤ u (p.1 + z, p.2 + (h : ℝ)) + M := fun z => by
      linarith [(abs_le.mp (hu_bound (p.1 + z, p.2 + (h : ℝ)))).1]
    have hl := (integral_eq_lintegral_of_nonneg_ae (μ := ν) (ae_of_all ν hnn)
      (hm_z.add measurable_const).aestronglyMeasurable).symm
    rw [hl, integral_add hint_z (integrable_const M), integral_const]
    simp [measureReal_def]
    rfl
  rw [heq]
  have hm_pos : Measurable (fun pz : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) =>
      ENNReal.ofReal (u (pz.1.1 + pz.2, pz.1.2 + (h : ℝ)) + M)) :=
    ENNReal.measurable_ofReal.comp
      ((hu_meas.comp (((measurable_fst.comp measurable_fst).add measurable_snd).prodMk
        ((measurable_snd.comp measurable_fst).add measurable_const))).add measurable_const)
  exact (ENNReal.measurable_toReal.comp (hm_pos.lintegral_prod_right')).sub measurable_const

/-- Weak backward heat equation: `∫ coordF * hφ.adj = 0` for every test function `φ`
with `HasHeatDerivs φ` and `tsupport φ ⊆ {p | coordStNorm p < η}`. -/
lemma weak_backward_heat_eq {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (m + 1))} (hW : IsStdBrownian W P)
    {η M : ℝ} (_hη : 0 < η) (hM : 0 ≤ M)
    {ft : EuclideanSpace ℝ (Fin (m + 1)) × ℝ → ℝ} (hft : Continuous ft)
    (hbound : ∀ p, |ft p| ≤ M)
    {φ : (Fin (m + 1) → ℝ) × ℝ → ℝ} (hφ : HasHeatDerivs φ)
    (htsupp : tsupport φ ⊆ {p : (Fin (m + 1) → ℝ) × ℝ | coordStNorm p < η}) :
    ∫ p : (Fin (m + 1) → ℝ) × ℝ, coordF P W η M ft p * hφ.adj p = 0 := by
  let u : (Fin (m + 1) → ℝ) × ℝ → ℝ := coordF P W η M ft
  have hu_meas : Measurable u := measurable_coordF hW hM hft hbound
  have hu_bound : ∀ p, |u p| ≤ M := coordF_bound hM hbound
  by_cases hempty : (tsupport φ).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hφ0 : ∀ p, φ p = 0 := fun p => image_eq_zero_of_notMem_tsupport (by simp [hempty])
    have hdt0 : ∀ p, hφ.dt p = 0 := fun p => by
      have h1 := (hφ.hasDeriv_t p).congr_of_eventuallyEq
        (Eventually.of_forall fun s => (hφ0 (p.1, s)).symm)
      exact h1.unique (hasDerivAt_const p.2 (0 : ℝ))
    have hdx0 : ∀ i p, hφ.dx i p = 0 := fun i p => by
      have h1 := (hφ.hasDeriv_x i p).congr_of_eventuallyEq
        (Eventually.of_forall fun x => (hφ0 (Function.update p.1 i x, p.2)).symm)
      exact h1.unique (hasDerivAt_const (p.1 i) (0 : ℝ))
    have hdxx0 : ∀ i p, hφ.dxx i p = 0 := fun i p => by
      have h1 := (hφ.hasDeriv_xx i p).congr_of_eventuallyEq
        (Eventually.of_forall fun x => (hdx0 i (Function.update p.1 i x, p.2)).symm)
      exact h1.unique (hasDerivAt_const (p.1 i) (0 : ℝ))
    have hadj0 : ∀ p, hφ.adj p = 0 := fun p => by
      unfold HasHeatDerivs.adj; simp [hdt0, hdxx0]
    simp [hadj0]
  have hcont_st : Continuous (coordStNorm (n := m + 1)) :=
    continuous_stNorm.comp (((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.continuous.comp
      continuous_fst).prodMk continuous_snd)
  obtain ⟨pmax, hpmax_mem, hpmax_le⟩ := hφ.supp.isCompact.exists_isMaxOn hempty hcont_st.continuousOn
  have hpmax_lt : coordStNorm pmax < η := htsupp hpmax_mem
  let δ : ℝ := (η - coordStNorm pmax) / 3
  have hδ : 0 < δ := by positivity
  have hmargin : ∀ p ∈ tsupport φ, coordStNorm p + δ + δ < η := by
    intro p hp
    have hle : coordStNorm p ≤ coordStNorm pmax := hpmax_le hp
    dsimp only [δ]; linarith
  suffices hzero : ∀ ε : ℝ, 0 < ε → |∫ p : (Fin (m + 1) → ℝ) × ℝ, u p * hφ.adj p| ≤ ε by
    by_contra hne
    have hpos : 0 < |∫ p : (Fin (m + 1) → ℝ) × ℝ, u p * hφ.adj p| := abs_pos.mpr hne
    linarith [hzero (|∫ p, u p * hφ.adj p| / 2) (by positivity)]
  intro ε hε
  let L : ℝ := ∫ p : (Fin (m + 1) → ℝ) × ℝ, u p * hφ.adj p
  let C_wm : ℝ := 2 * M * (((m + 1 : ℕ) : ℝ) * (512 / (δ / (((m + 1 : ℕ) : ℝ) + 1)) ^ 4))
  have hC_wm_nn : 0 ≤ C_wm := by positivity
  let Iφ : ℝ := ∫ p : (Fin (m + 1) → ℝ) × ℝ, |φ p|
  have hIφ_nn : 0 ≤ Iφ := integral_nonneg fun _ => abs_nonneg _
  have htL1 := heatSemigroup_tendsto_L1 hφ.adj_cont hφ.adj_supp
  rw [Metric.tendsto_nhdsWithin_nhds] at htL1
  obtain ⟨r₁, hr₁, hsmall_L1⟩ := htL1 (ε / (2 * (M + 1))) (by positivity)
  let h : ℝ := min (min (δ / 2) (r₁ / 2)) (ε / (2 * (Iφ * C_wm + 1)))
  have hh : 0 < h := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hh_lt_δ : h < δ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hh_lt_r₁ : h < r₁ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hh_small : Iφ * C_wm * h ≤ ε / 2 := by
    have hle : h ≤ ε / (2 * (Iφ * C_wm + 1)) := min_le_right _ _
    calc Iφ * C_wm * h ≤ Iφ * C_wm * (ε / (2 * (Iφ * C_wm + 1))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ (Iφ * C_wm + 1) * (ε / (2 * (Iφ * C_wm + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [show Iφ * C_wm + 1 ≠ 0 by positivity]
  let h_nn : ℝ≥0 := ⟨h, hh.le⟩
  have hh_nn_ne : h_nn ≠ 0 := NNReal.coe_ne_zero.mp hh.ne'
  have hh_nn_coe : (h_nn : ℝ) = h := rfl
  -- Step 1: Bound `|∫ p, u p * (heatSemigroup h φ p - φ p)| ≤ Iφ * C_wm * h^2`
  have hstep1 : |∫ p : (Fin (m + 1) → ℝ) × ℝ, u p * (heatSemigroup h φ p - φ p)| ≤
      Iφ * C_wm * h ^ 2 := by
    have hint1 : Integrable (fun p : (Fin (m + 1) → ℝ) × ℝ => u p * heatSemigroup h φ p) volume := by
      refine ((integrable_heatSemigroup hh hφ.cont hφ.supp).norm.const_mul M).mono'
        (hu_meas.aestronglyMeasurable.mul (continuous_heatSemigroup hh hφ.cont hφ.supp).aestronglyMeasurable)
        (ae_of_all _ fun p => ?_)
      rw [norm_mul, Real.norm_eq_abs (u p)]
      exact mul_le_mul_of_nonneg_right (hu_bound p) (norm_nonneg _)
    have hint2 : Integrable (fun p : (Fin (m + 1) → ℝ) × ℝ => u p * φ p) volume := by
      refine ((hφ.cont.integrable_of_hasCompactSupport hφ.supp).norm.const_mul M).mono'
        (hu_meas.aestronglyMeasurable.mul hφ.cont.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
      rw [norm_mul, Real.norm_eq_abs (u p)]
      exact mul_le_mul_of_nonneg_right (hu_bound p) (norm_nonneg _)
    have hm_g : Measurable (fun p : (Fin (m + 1) → ℝ) × ℝ =>
        ∫ z : Fin (m + 1) → ℝ, gaussProdPDF (m + 1) h_nn z * u (p.1 + z, p.2 + h)) :=
      measurable_gaussProdPDF_conv hh_nn_ne hu_meas hu_bound
    have hdiff_int : ∫ p : (Fin (m + 1) → ℝ) × ℝ, u p * (heatSemigroup h φ p - φ p) =
        ∫ p : (Fin (m + 1) → ℝ) × ℝ,
          φ p * ((∫ z : Fin (m + 1) → ℝ, gaussProdPDF (m + 1) h_nn z * u (p.1 + z, p.2 + h)) - u p) := by
      have hsub : (fun p : (Fin (m + 1) → ℝ) × ℝ => u p * (heatSemigroup h φ p - φ p)) =
          fun p => u p * heatSemigroup h φ p - u p * φ p := by funext p; ring
      rw [hsub, integral_sub hint1 hint2,
        integral_mul_heatSemigroup hh hM hu_meas hu_bound hφ.cont hφ.supp]
      have hgauss : ∀ p : (Fin (m + 1) → ℝ) × ℝ,
          ∫ z : Fin (m + 1) → ℝ, hkN (m + 1) h z * u (p.1 + z, p.2 + h) =
          ∫ z : Fin (m + 1) → ℝ, gaussProdPDF (m + 1) h_nn z * u (p.1 + z, p.2 + h) := by
        intro p; congr 1; funext z
        rw [← hh_nn_coe, hkN_eq_gaussProdPDF]
      simp_rw [hgauss]
      have hint_g : Integrable (fun p : (Fin (m + 1) → ℝ) × ℝ =>
          φ p * ∫ z : Fin (m + 1) → ℝ, gaussProdPDF (m + 1) h_nn z * u (p.1 + z, p.2 + h)) volume := by
        refine ((hφ.cont.integrable_of_hasCompactSupport hφ.supp).abs.const_mul M).mono'
          (hφ.cont.aestronglyMeasurable.mul hm_g.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul, mul_comm M]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← integral_pi_gaussianReal hh_nn_ne]
        calc |∫ z, u (p.1 + z, p.2 + h) ∂(Measure.pi fun _ : Fin (m + 1) => gaussianReal 0 h_nn)|
            ≤ ∫ z, |u (p.1 + z, p.2 + h)| ∂(Measure.pi fun _ : Fin (m + 1) => gaussianReal 0 h_nn) :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _z, M ∂(Measure.pi fun _ : Fin (m + 1) => gaussianReal 0 h_nn) := by
              have hm_z : Measurable (fun z : Fin (m + 1) → ℝ => u (p.1 + z, p.2 + h)) :=
                hu_meas.comp ((measurable_const.add measurable_id).prodMk measurable_const)
              refine integral_mono
                (Integrable.of_bound hm_z.aestronglyMeasurable M
                  (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hu_bound _)).abs
                (integrable_const M) fun z => hu_bound _
          _ = M := by simp
      have hint_u : Integrable (fun p : (Fin (m + 1) → ℝ) × ℝ => φ p * u p) volume := by
        simpa [mul_comm] using hint2
      rw [show (∫ p, u p * φ p) = ∫ p, φ p * u p by congr 1; funext p; ring,
        ← integral_sub hint_g hint_u]
      congr 1; funext p; ring
    rw [hdiff_int]
    have hdom : Integrable (fun p : (Fin (m + 1) → ℝ) × ℝ => |φ p| * (C_wm * h ^ 2)) volume :=
      (hφ.cont.integrable_of_hasCompactSupport hφ.supp).abs.mul_const _
    have hpt_bound : ∀ p : (Fin (m + 1) → ℝ) × ℝ,
        |φ p * ((∫ z : Fin (m + 1) → ℝ, gaussProdPDF (m + 1) h_nn z * u (p.1 + z, p.2 + h)) - u p)| ≤
        |φ p| * (C_wm * h ^ 2) := by
      intro p
      rw [abs_mul]
      by_cases hp : p ∈ tsupport φ
      · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_sub_comm]
        have hp_in : coordStNorm p + δ + (h_nn : ℝ) < η := by
          rw [hh_nn_coe]; linarith [hmargin p hp, hh_lt_δ]
        have hwm := coordF_weak_markov_bound hW (η := η) hM hft hbound (h := h_nn) hh hδ hp_in
        calc |u p - ∫ z : Fin (m + 1) → ℝ, gaussProdPDF (m + 1) h_nn z * u (p.1 + z, p.2 + h)|
            ≤ 2 * M * (((m + 1 : ℕ) : ℝ) * (512 * h ^ 2 / (δ / (((m + 1 : ℕ) : ℝ) + 1)) ^ 4)) := hwm
          _ = C_wm * h ^ 2 := by simp only [C_wm]; ring
      · rw [image_eq_zero_of_notMem_tsupport hp]; simp
    have hintegrand_int : Integrable (fun p : (Fin (m + 1) → ℝ) × ℝ =>
        φ p * ((∫ z : Fin (m + 1) → ℝ, gaussProdPDF (m + 1) h_nn z * u (p.1 + z, p.2 + h)) - u p)) volume :=
      hdom.mono' (hφ.cont.aestronglyMeasurable.mul (hm_g.sub hu_meas).aestronglyMeasurable)
        (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hpt_bound p)
    calc |∫ p : (Fin (m + 1) → ℝ) × ℝ,
            φ p * ((∫ z : Fin (m + 1) → ℝ, gaussProdPDF (m + 1) h_nn z * u (p.1 + z, p.2 + h)) - u p)|
        ≤ ∫ p : (Fin (m + 1) → ℝ) × ℝ,
            |φ p * ((∫ z : Fin (m + 1) → ℝ, gaussProdPDF (m + 1) h_nn z * u (p.1 + z, p.2 + h)) - u p)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ p : (Fin (m + 1) → ℝ) × ℝ, |φ p| * (C_wm * h ^ 2) :=
          integral_mono hintegrand_int.abs hdom hpt_bound
      _ = Iφ * C_wm * h ^ 2 := by rw [integral_mul_const]; ring
  -- Joint measurability of `(r, p) ↦ u p * heatSemigroup r hφ.adj p` on `Ioc 0 h × univ`
  have hmeas_j_Ioc : AEStronglyMeasurable
      (Function.uncurry fun r (p : (Fin (m + 1) → ℝ) × ℝ) => u p * heatSemigroup r hφ.adj p)
      ((volume.restrict (Set.Ioc 0 h)).prod volume) := by
    have hm1 : AEStronglyMeasurable (fun rp : ℝ × ((Fin (m + 1) → ℝ) × ℝ) => u rp.2)
        ((volume.restrict (Set.Ioc 0 h)).prod volume) :=
      (hu_meas.comp measurable_snd).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun rp : ℝ × ((Fin (m + 1) → ℝ) × ℝ) =>
        heatSemigroup rp.1 hφ.adj rp.2)
        ((volume.restrict (Set.Ioc 0 h)).prod volume) := by
      have hprod_eq : (volume.restrict (Set.Ioc 0 h)).prod (volume : Measure ((Fin (m + 1) → ℝ) × ℝ)) =
          (volume.prod volume).restrict (Set.Ioc 0 h ×ˢ Set.univ) :=
        Measure.restrict_prod_eq_prod_univ (Set.Ioc 0 h)
      rw [hprod_eq]
      exact ((continuousOn_heatSemigroup_rp hφ.adj_cont hφ.adj_supp).mono
        (Set.prod_mono_left fun r hr => hr.1)).aestronglyMeasurable
        (measurableSet_Ioc.prod MeasurableSet.univ)
    exact hm1.mul hm2
  -- Step 2: Swap `∫ p` and `∫ r in 0..h` in `∫ p, u p * (heatSemigroup h φ p - φ p)`
  have hstep2 : ∫ p : (Fin (m + 1) → ℝ) × ℝ, u p * (heatSemigroup h φ p - φ p) =
      ∫ r in (0 : ℝ)..h, ∫ p : (Fin (m + 1) → ℝ) × ℝ, u p * heatSemigroup r hφ.adj p := by
    have hrew : (fun p : (Fin (m + 1) → ℝ) × ℝ => u p * (heatSemigroup h φ p - φ p)) =
        fun p => ∫ r in (0 : ℝ)..h, u p * heatSemigroup r hφ.adj p := by
      funext p
      rw [heatSemigroup_sub_eq_integral hφ hh p, intervalIntegral.integral_const_mul]
    rw [hrew]
    have hmeas_j : AEStronglyMeasurable
        (Function.uncurry fun r (p : (Fin (m + 1) → ℝ) × ℝ) => u p * heatSemigroup r hφ.adj p)
        ((volume.restrict (Set.uIoc 0 h)).prod volume) := by
      rw [Set.uIoc_of_le hh.le]; exact hmeas_j_Ioc
    have hjoint_int : Integrable (Function.uncurry fun r p => u p * heatSemigroup r hφ.adj p)
        ((volume.restrict (Set.uIoc 0 h)).prod volume) := by
      rw [integrable_prod_iff hmeas_j]
      constructor
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
        have hr_pos : 0 < r := (Set.uIoc_of_le hh.le ▸ hr).1
        refine ((integrable_heatSemigroup hr_pos hφ.adj_cont hφ.adj_supp).norm.const_mul M).mono'
          (hu_meas.aestronglyMeasurable.mul
            (continuous_heatSemigroup hr_pos hφ.adj_cont hφ.adj_supp).aestronglyMeasurable)
          (ae_of_all _ fun p => ?_)
        dsimp only [Function.uncurry]
        rw [norm_mul, Real.norm_eq_abs (u p)]
        exact mul_le_mul_of_nonneg_right (hu_bound p) (norm_nonneg _)
      · have hconst_int : Integrable (fun _ : ℝ => M * ∫ p : (Fin (m + 1) → ℝ) × ℝ, |hφ.adj p|)
            (volume.restrict (Set.uIoc 0 h)) :=
          integrableOn_const (by exact measure_Ioc_lt_top.ne : volume (Set.uIoc 0 h) ≠ ⊤)
        refine hconst_int.mono' hmeas_j.norm.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
        have hr_pos : 0 < r := (Set.uIoc_of_le hh.le ▸ hr).1
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        calc ∫ p : (Fin (m + 1) → ℝ) × ℝ, ‖u p * heatSemigroup r hφ.adj p‖
            ≤ ∫ p : (Fin (m + 1) → ℝ) × ℝ, M * |heatSemigroup r hφ.adj p| := by
              refine integral_mono ?_ ((integrable_heatSemigroup hr_pos hφ.adj_cont hφ.adj_supp).abs.const_mul M)
                fun p => ?_
              · refine ((integrable_heatSemigroup hr_pos hφ.adj_cont hφ.adj_supp).norm.const_mul M).mono'
                  (hu_meas.aestronglyMeasurable.mul
                    (continuous_heatSemigroup hr_pos hφ.adj_cont hφ.adj_supp).aestronglyMeasurable).norm
                  (ae_of_all _ fun p => ?_)
                rw [norm_norm, norm_mul, Real.norm_eq_abs (u p)]
                exact mul_le_mul_of_nonneg_right (hu_bound p) (norm_nonneg _)
              · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_right (hu_bound p) (abs_nonneg _)
          _ = M * ∫ p : (Fin (m + 1) → ℝ) × ℝ, |heatSemigroup r hφ.adj p| := integral_const_mul _ _
          _ ≤ M * ∫ p : (Fin (m + 1) → ℝ) × ℝ, |hφ.adj p| :=
              mul_le_mul_of_nonneg_left (integral_abs_heatSemigroup_le hr_pos hφ.adj_cont hφ.adj_supp) hM
    exact (MeasureTheory.intervalIntegral_integral_swap hjoint_int).symm
  -- Step 3: Bound `|h * L| ≤ h * ε`
  have hA_diff : ∀ r ∈ Set.Ioc 0 h,
      |(∫ p : (Fin (m + 1) → ℝ) × ℝ, u p * heatSemigroup r hφ.adj p) - L| ≤ ε / 2 := by
    intro r hr
    have hr_pos : 0 < r := hr.1
    have hr_dist : dist r 0 < r₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]; linarith [hr.2, hh_lt_r₁]
    have hL1_lt : ∫ p : (Fin (m + 1) → ℝ) × ℝ, |heatSemigroup r hφ.adj p - hφ.adj p| <
        ε / (2 * (M + 1)) := by
      have := hsmall_L1 hr_pos hr_dist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at this
      exact this
    have hint_a : Integrable (fun p : (Fin (m + 1) → ℝ) × ℝ => u p * heatSemigroup r hφ.adj p) volume := by
      refine ((integrable_heatSemigroup hr_pos hφ.adj_cont hφ.adj_supp).norm.const_mul M).mono'
        (hu_meas.aestronglyMeasurable.mul
          (continuous_heatSemigroup hr_pos hφ.adj_cont hφ.adj_supp).aestronglyMeasurable)
        (ae_of_all _ fun p => ?_)
      rw [norm_mul, Real.norm_eq_abs (u p)]
      exact mul_le_mul_of_nonneg_right (hu_bound p) (norm_nonneg _)
    have hint_b : Integrable (fun p : (Fin (m + 1) → ℝ) × ℝ => u p * hφ.adj p) volume := by
      refine ((hφ.adj_cont.integrable_of_hasCompactSupport hφ.adj_supp).norm.const_mul M).mono'
        (hu_meas.aestronglyMeasurable.mul hφ.adj_cont.aestronglyMeasurable)
        (ae_of_all _ fun p => ?_)
      rw [norm_mul, Real.norm_eq_abs (u p)]
      exact mul_le_mul_of_nonneg_right (hu_bound p) (norm_nonneg _)
    calc |(∫ p, u p * heatSemigroup r hφ.adj p) - L|
        = |∫ p, u p * (heatSemigroup r hφ.adj p - hφ.adj p)| := by
          dsimp only [L]; rw [← integral_sub hint_a hint_b]
          congr 1; congr 1; funext p; ring
      _ ≤ ∫ p, |u p * (heatSemigroup r hφ.adj p - hφ.adj p)| := abs_integral_le_integral_abs
      _ ≤ ∫ p, M * |heatSemigroup r hφ.adj p - hφ.adj p| := by
          have hint_sub : Integrable (fun p => u p * (heatSemigroup r hφ.adj p - hφ.adj p)) volume := by
            have heq : (fun p => u p * (heatSemigroup r hφ.adj p - hφ.adj p)) =
                fun p => u p * heatSemigroup r hφ.adj p - u p * hφ.adj p := by funext p; ring
            rw [heq]; exact hint_a.sub hint_b
          refine integral_mono hint_sub.abs
            (((integrable_heatSemigroup hr_pos hφ.adj_cont hφ.adj_supp).sub
              (hφ.adj_cont.integrable_of_hasCompactSupport hφ.adj_supp)).abs.const_mul M)
            fun p => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hu_bound p) (abs_nonneg _)
      _ = M * ∫ p, |heatSemigroup r hφ.adj p - hφ.adj p| := integral_const_mul _ _
      _ ≤ (M + 1) * (ε / (2 * (M + 1))) := by
          refine mul_le_mul (by linarith) hL1_lt.le (integral_nonneg fun _ => abs_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp [show M + 1 ≠ 0 by positivity]
  have hm_A : AEStronglyMeasurable (fun r => ∫ p, u p * heatSemigroup r hφ.adj p)
      (volume.restrict (Set.Ioc 0 h)) := hmeas_j_Ioc.integral_prod_right'
  have hL_bound : |h * L| ≤ h * ε := by
    have hsub_eq : h * L =
        (∫ r in (0 : ℝ)..h, (L - ∫ p, u p * heatSemigroup r hφ.adj p)) +
        (∫ r in (0 : ℝ)..h, ∫ p, u p * heatSemigroup r hφ.adj p) := by
      have hint_A : IntervalIntegrable (fun r => ∫ p, u p * heatSemigroup r hφ.adj p) volume 0 h := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le]
        have hbound_A : ∀ r ∈ Set.Ioc 0 h,
            ‖∫ p, u p * heatSemigroup r hφ.adj p‖ ≤ |L| + ε / 2 := fun r hr => by
          rw [Real.norm_eq_abs]
          have h1 := hA_diff r hr
          calc |∫ p, u p * heatSemigroup r hφ.adj p|
              = |((∫ p, u p * heatSemigroup r hφ.adj p) - L) + L| := by ring_nf
            _ ≤ |(∫ p, u p * heatSemigroup r hφ.adj p) - L| + |L| := abs_add_le _ _
            _ ≤ ε / 2 + |L| := by linarith
            _ = |L| + ε / 2 := by ring
        exact (integrableOn_const (by exact measure_Ioc_lt_top.ne : volume (Set.Ioc 0 h) ≠ ⊤)
          (C := |L| + ε / 2)).mono' hm_A (ae_restrict_of_forall_mem measurableSet_Ioc hbound_A)
      rw [← intervalIntegral.integral_add (intervalIntegrable_const.sub hint_A) hint_A]
      simp [sub_add_cancel, intervalIntegral.integral_const, smul_eq_mul]
    rw [hsub_eq]
    have h1 : |∫ r in (0 : ℝ)..h, (L - ∫ p, u p * heatSemigroup r hφ.adj p)| ≤ h * (ε / 2) := by
      rw [intervalIntegral.integral_of_le hh.le]
      calc |∫ r in Set.Ioc 0 h, (L - ∫ p, u p * heatSemigroup r hφ.adj p)|
          ≤ ∫ r in Set.Ioc 0 h, |L - ∫ p, u p * heatSemigroup r hφ.adj p| := abs_integral_le_integral_abs
        _ ≤ ∫ _r in Set.Ioc 0 h, (ε / 2) := by
            refine setIntegral_mono_on ?_ (integrableOn_const (by exact measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun r hr => by rw [abs_sub_comm]; exact hA_diff r hr
            refine (integrableOn_const (by exact measure_Ioc_lt_top.ne : volume (Set.Ioc 0 h) ≠ ⊤)
              (C := ε / 2)).mono' ?_ ?_
            · exact (aestronglyMeasurable_const.sub hm_A).norm
            · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
              rw [Real.norm_eq_abs, abs_abs, abs_sub_comm]; exact hA_diff r hr
        _ = h * (ε / 2) := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le hh.le, sub_zero, smul_eq_mul]
    have h2 : |∫ r in (0 : ℝ)..h, ∫ p, u p * heatSemigroup r hφ.adj p| ≤ h * (ε / 2) := by
      rw [← hstep2]
      calc |∫ p, u p * (heatSemigroup h φ p - φ p)|
          ≤ Iφ * C_wm * h ^ 2 := hstep1
        _ = h * (Iφ * C_wm * h) := by ring
        _ ≤ h * (ε / 2) := mul_le_mul_of_nonneg_left hh_small hh.le
    calc |(∫ r in (0 : ℝ)..h, (L - ∫ p, u p * heatSemigroup r hφ.adj p)) +
            (∫ r in (0 : ℝ)..h, ∫ p, u p * heatSemigroup r hφ.adj p)|
        ≤ |∫ r in (0 : ℝ)..h, (L - ∫ p, u p * heatSemigroup r hφ.adj p)| +
            |∫ r in (0 : ℝ)..h, ∫ p, u p * heatSemigroup r hφ.adj p| := abs_add_le _ _
      _ ≤ h * (ε / 2) + h * (ε / 2) := add_le_add h1 h2
      _ = h * ε := by ring
  rw [abs_mul, abs_of_pos hh] at hL_bound
  exact le_of_mul_le_mul_left hL_bound hh


/-! ### Section 4: Causal parametrix, differentiability of `paramG`, and a.e. equality on `B_in` -/

def sumSq {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (w i) ^ 2

lemma sumSq_nonneg {n : ℕ} (w : Fin n → ℝ) : 0 ≤ sumSq w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma continuous_sumSq (n : ℕ) : Continuous (sumSq (n := n)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2

lemma hkN_eq_pow_exp (n : ℕ) (τ : ℝ) (w : Fin n → ℝ) :
    hkN n τ w = (Real.sqrt (2 * Real.pi * τ))⁻¹ ^ n * Real.exp (-(sumSq w / (2 * τ))) := by
  unfold hkN hk1 sumSq
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 2
  rw [Finset.sum_neg_distrib, ← Finset.sum_div]

lemma inv_sqrt_pow_le (n : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    (Real.sqrt (2 * Real.pi * τ))⁻¹ ^ n ≤ (Real.sqrt (2 * Real.pi))⁻¹ ^ n * (1 + τ⁻¹ ^ n) := by
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), mul_inv, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases h1 : 1 ≤ τ
  · have hsq : 1 ≤ Real.sqrt τ := by simpa using Real.sqrt_le_sqrt h1
    have hinv : (Real.sqrt τ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq
    have hpow : (Real.sqrt τ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by positivity) hinv
    linarith [pow_nonneg (inv_nonneg.mpr hτ.le) n]
  · push Not at h1
    have hsq : τ ≤ Real.sqrt τ := by
      have hle : τ ^ 2 ≤ τ := by nlinarith
      calc τ = Real.sqrt (τ ^ 2) := (Real.sqrt_sq hτ.le).symm
        _ ≤ Real.sqrt τ := Real.sqrt_le_sqrt hle
    have hinv : (Real.sqrt τ)⁻¹ ≤ τ⁻¹ := inv_anti₀ hτ hsq
    have hpow : (Real.sqrt τ)⁻¹ ^ n ≤ τ⁻¹ ^ n := pow_le_pow_left₀ (by positivity) hinv n
    linarith

noncomputable def hkBound (n k : ℕ) (c : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ n *
    (((k.factorial : ℝ) / (c / 2) ^ k) + (((k + n).factorial : ℝ) / (c / 2) ^ (k + n)))

lemma hkBound_nonneg (n k : ℕ) {c : ℝ} (hc : 0 < c) : 0 ≤ hkBound n k c := by
  unfold hkBound
  positivity

lemma inv_pow_mul_hkN_le (n k : ℕ) {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    {w : Fin n → ℝ} (hw : c ≤ sumSq w) :
    τ⁻¹ ^ k * hkN n τ w ≤ hkBound n k c := by
  rw [hkN_eq_pow_exp]
  have hexp : Real.exp (-(sumSq w / (2 * τ))) ≤ Real.exp (-((c / 2) / τ)) := by
    apply Real.exp_le_exp.mpr
    have hdiv : (c / 2) / τ ≤ sumSq w / (2 * τ) := by
      rw [show (c / 2) / τ = c / (2 * τ) by ring]
      exact div_le_div_of_nonneg_right hw (by positivity)
    linarith
  have h1 := inv_sqrt_pow_le n hτ
  have hb1 := inv_pow_mul_exp_neg_div_le k (by positivity : 0 < c / 2) hτ
  have hb2 := inv_pow_mul_exp_neg_div_le (k + n) (by positivity : 0 < c / 2) hτ
  calc τ⁻¹ ^ k * ((Real.sqrt (2 * Real.pi * τ))⁻¹ ^ n * Real.exp (-(sumSq w / (2 * τ))))
      ≤ τ⁻¹ ^ k * (((Real.sqrt (2 * Real.pi))⁻¹ ^ n * (1 + τ⁻¹ ^ n)) * Real.exp (-((c / 2) / τ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)
    _ = (Real.sqrt (2 * Real.pi))⁻¹ ^ n *
          (τ⁻¹ ^ k * Real.exp (-((c / 2) / τ)) + τ⁻¹ ^ (k + n) * Real.exp (-((c / 2) / τ))) := by
        rw [pow_add]; ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ ^ n *
          (((k.factorial : ℝ) / (c / 2) ^ k) + (((k + n).factorial : ℝ) / (c / 2) ^ (k + n))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (by positivity)
    _ = hkBound n k c := rfl

lemma hk1_dx_mul_prod_eq {n : ℕ} (i : Fin n) (r : ℝ) (z : Fin n → ℝ) :
    hk1_dx r (z i) * ∏ j ∈ Finset.univ.erase i, hk1 r (z j) = -(z i / r) * hkN n r z := by
  unfold hk1_dx hkN
  rw [mul_assoc, Finset.mul_prod_erase Finset.univ (fun j => hk1 r (z j)) (Finset.mem_univ i)]

/-- Causal fundamental solution `K0` and its spatial derivatives `Ki`, plus `a`-truncated versions. -/
noncomputable def K0 (n : ℕ) (v : (Fin n → ℝ) × ℝ) : ℝ :=
  if 0 < v.2 then hkN n v.2 v.1 else 0

noncomputable def Ki (n : ℕ) (i : Fin n) (v : (Fin n → ℝ) × ℝ) : ℝ :=
  if 0 < v.2 then -(v.1 i / v.2) * hkN n v.2 v.1 else 0

noncomputable def K0_a (n : ℕ) (a : ℝ) (v : (Fin n → ℝ) × ℝ) : ℝ :=
  if a < v.2 then hkN n v.2 v.1 else 0

noncomputable def Ki_a (n : ℕ) (a : ℝ) (i : Fin n) (v : (Fin n → ℝ) × ℝ) : ℝ :=
  if a < v.2 then -(v.1 i / v.2) * hkN n v.2 v.1 else 0

noncomputable def K0_fderiv (n : ℕ) (v : (Fin n → ℝ) × ℝ) :
    ((Fin n → ℝ) × ℝ) →L[ℝ] ℝ :=
  if 0 < v.2 then
    (∑ j : Fin n, (-(v.1 j / v.2) * hkN n v.2 v.1) •
      ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ))) +
    (((sumSq v.1 - (n : ℝ) * v.2) / (2 * v.2 ^ 2)) * hkN n v.2 v.1) •
      ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ
  else 0

noncomputable def Ki_fderiv (n : ℕ) (i : Fin n) (v : (Fin n → ℝ) × ℝ) :
    ((Fin n → ℝ) × ℝ) →L[ℝ] ℝ :=
  if 0 < v.2 then
    (-(v.1 i / v.2)) • K0_fderiv n v +
    (hkN n v.2 v.1) •
      ((-(1 / v.2)) • ((ContinuousLinearMap.proj (R := ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ)) +
        (v.1 i / v.2 ^ 2) • ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ)
  else 0

lemma measurable_hkN_prod (n : ℕ) :
    Measurable (fun v : (Fin n → ℝ) × ℝ => hkN n v.2 v.1) := by
  have heq : (fun v : (Fin n → ℝ) × ℝ => hkN n v.2 v.1) =
      fun v => (Real.sqrt (2 * Real.pi * v.2))⁻¹ ^ n * Real.exp (-(sumSq v.1 / (2 * v.2))) := by
    funext v; exact hkN_eq_pow_exp n v.2 v.1
  rw [heq]
  have hm1 : Measurable (fun v : (Fin n → ℝ) × ℝ => (Real.sqrt (2 * Real.pi * v.2))⁻¹ ^ n) :=
    ((Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_snd)).inv).pow_const n
  have hm2 : Measurable (fun v : (Fin n → ℝ) × ℝ => Real.exp (-(sumSq v.1 / (2 * v.2)))) :=
    Real.continuous_exp.measurable.comp
      ((((continuous_sumSq n).measurable.comp measurable_fst).div (measurable_const.mul measurable_snd)).neg)
  exact hm1.mul hm2

lemma measurable_K0_a (n : ℕ) (a : ℝ) : Measurable (K0_a n a) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (measurable_hkN_prod n) measurable_const

lemma measurable_K0 (n : ℕ) : Measurable (K0 n) :=
  measurable_K0_a n 0

lemma measurable_Ki_a (n : ℕ) (a : ℝ) (i : Fin n) : Measurable (Ki_a n a i) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (((((measurable_pi_apply i).comp measurable_fst).div measurable_snd).neg).mul
      (measurable_hkN_prod n))
    measurable_const

lemma measurable_Ki (n : ℕ) (i : Fin n) : Measurable (Ki n i) :=
  measurable_Ki_a n 0 i

lemma measurable_smul_const_clm {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : α → ℝ} (hf : Measurable f) (L : E →L[ℝ] F) :
    Measurable (fun x => f x • L) :=
  ((continuous_id.smul continuous_const).measurable).comp hf

lemma measurable_K0_fderiv (n : ℕ) : Measurable (K0_fderiv n) := by
  unfold K0_fderiv
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  have h1 : Measurable (fun v : (Fin n → ℝ) × ℝ =>
      ∑ j : Fin n, (-(v.1 j / v.2) * hkN n v.2 v.1) •
        ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ))) :=
    Finset.measurable_sum _ fun j _ =>
      measurable_smul_const_clm
        (((((measurable_pi_apply j).comp measurable_fst).div measurable_snd).neg).mul
          (measurable_hkN_prod n)) _
  have h2 : Measurable (fun v : (Fin n → ℝ) × ℝ =>
      (((sumSq v.1 - (n : ℝ) * v.2) / (2 * v.2 ^ 2)) * hkN n v.2 v.1) •
        ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ) :=
    measurable_smul_const_clm
      ((((((continuous_sumSq n).measurable.comp measurable_fst).sub
        (measurable_const.mul measurable_snd)).div
        (measurable_const.mul (measurable_snd.pow_const 2)))).mul (measurable_hkN_prod n)) _
  exact h1.add h2

lemma measurable_Ki_fderiv (n : ℕ) (i : Fin n) : Measurable (Ki_fderiv n i) := by
  unfold Ki_fderiv
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  have hm_c : Measurable (fun v : (Fin n → ℝ) × ℝ => -(v.1 i / v.2)) :=
    (((measurable_pi_apply i).comp measurable_fst).div measurable_snd).neg
  have h1 : Measurable (fun v : (Fin n → ℝ) × ℝ => (-(v.1 i / v.2)) • K0_fderiv n v) :=
    continuous_smul.measurable.comp (hm_c.prodMk (measurable_K0_fderiv n))
  have hm_a : Measurable (fun v : (Fin n → ℝ) × ℝ => -(1 / v.2)) :=
    (measurable_const.div measurable_snd).neg
  have hm_b : Measurable (fun v : (Fin n → ℝ) × ℝ => v.1 i / v.2 ^ 2) :=
    ((measurable_pi_apply i).comp measurable_fst).div (measurable_snd.pow_const 2)
  have h2_in : Measurable (fun v : (Fin n → ℝ) × ℝ =>
      (-(1 / v.2)) • ((ContinuousLinearMap.proj (R := ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ)) +
        (v.1 i / v.2 ^ 2) • ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ) :=
    (measurable_smul_const_clm hm_a _).add (measurable_smul_const_clm hm_b _)
  have h2 : Measurable (fun v : (Fin n → ℝ) × ℝ =>
      hkN n v.2 v.1 • ((-(1 / v.2)) • ((ContinuousLinearMap.proj (R := ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ)) +
        (v.1 i / v.2 ^ 2) • ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ)) :=
    continuous_smul.measurable.comp ((measurable_hkN_prod n).prodMk h2_in)
  exact h1.add h2

/-- Quadratic vanishing around `v` implies Fréchet derivative `0` at `v`. -/
lemma hasFDerivAt_zero_of_le_mul_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {v : E} (hfv : f v = 0) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᶠ w in 𝓝 v, ‖f w‖ ≤ C * ‖w - v‖ ^ 2) :
    HasFDerivAt f (0 : E →L[ℝ] ℝ) v := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [hfv, sub_zero, zero_apply]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  rw [Metric.eventually_nhds_iff] at hbound
  obtain ⟨ρ, hρ, hρ_bound⟩ := hbound
  rw [Metric.eventually_nhds_iff]
  refine ⟨min ρ (ε / (C + 1)), lt_min hρ (by positivity), fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  have hh_lt_ρ : dist (v + h) v < ρ := by
    rw [dist_eq_norm, add_sub_cancel_left]; exact lt_of_lt_of_le hh (min_le_left _ _)
  have hh_lt_ε : ‖h‖ < ε / (C + 1) := lt_of_lt_of_le hh (min_le_right _ _)
  have hb := hρ_bound hh_lt_ρ
  rw [add_sub_cancel_left] at hb
  calc ‖f (v + h)‖ ≤ C * ‖h‖ ^ 2 := hb
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ (C * (ε / (C + 1))) * ‖h‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh_lt_ε.le hC) (norm_nonneg h)
    _ ≤ ((C + 1) * (ε / (C + 1))) * ‖h‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (norm_nonneg h)
    _ = ε * ‖h‖ := by field_simp [show C + 1 ≠ 0 by positivity]

/-- Fréchet derivative of `w ↦ hkN (m + 1) w.2 w.1` at any point `v` with `0 < v.2`. -/
lemma hasFDerivAt_hkN_pos (m : ℕ) {v : (Fin (m + 1) → ℝ) × ℝ} (hv : 0 < v.2) :
    HasFDerivAt (fun w : (Fin (m + 1) → ℝ) × ℝ => hkN (m + 1) w.2 w.1)
      (K0_fderiv (m + 1) v) v := by
  have h2piv : 0 < 2 * Real.pi * v.2 := by positivity
  have hs_pos : 0 < Real.sqrt (2 * Real.pi * v.2) := Real.sqrt_pos.mpr h2piv
  have h2v : 0 < 2 * v.2 := by positivity
  have hg1_1d : HasDerivAt (fun τ : ℝ => (Real.sqrt (2 * Real.pi * τ))⁻¹ ^ (m + 1))
      (-(((m + 1 : ℕ) : ℝ) / (2 * v.2)) * (Real.sqrt (2 * Real.pi * v.2))⁻¹ ^ (m + 1)) v.2 := by
    have hlin : HasDerivAt (fun τ : ℝ => 2 * Real.pi * τ) (2 * Real.pi) v.2 := by
      simpa using (hasDerivAt_id v.2).const_mul (2 * Real.pi)
    have hsqrt : HasDerivAt (fun τ : ℝ => Real.sqrt (2 * Real.pi * τ))
        (2 * Real.pi / (2 * Real.sqrt (2 * Real.pi * v.2))) v.2 :=
      hlin.sqrt h2piv.ne'
    have hinv : HasDerivAt (fun τ : ℝ => (Real.sqrt (2 * Real.pi * τ))⁻¹)
        (-(1 / (2 * v.2)) * (Real.sqrt (2 * Real.pi * v.2))⁻¹) v.2 := by
      refine (hsqrt.inv hs_pos.ne').congr_deriv ?_
      rw [Real.sq_sqrt h2piv.le]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hv.ne', hs_pos.ne', hpi_ne]
    refine (hinv.pow (m + 1)).congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]
    ring
  have hf1 : HasFDerivAt (fun w : (Fin (m + 1) → ℝ) × ℝ => (Real.sqrt (2 * Real.pi * w.2))⁻¹ ^ (m + 1))
      ((-(((m + 1 : ℕ) : ℝ) / (2 * v.2)) * (Real.sqrt (2 * Real.pi * v.2))⁻¹ ^ (m + 1)) •
        ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℝ) ℝ) v :=
    hg1_1d.comp_hasFDerivAt v hasFDerivAt_snd
  have hsum : HasFDerivAt (fun w : (Fin (m + 1) → ℝ) × ℝ => sumSq w.1)
      (∑ j : Fin (m + 1), (2 * v.1 j) •
        ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ (Fin (m + 1) → ℝ) ℝ))) v := by
    unfold sumSq
    refine HasFDerivAt.fun_sum fun j _ => ?_
    have hproj : HasFDerivAt (fun w : (Fin (m + 1) → ℝ) × ℝ => w.1 j)
        ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ (Fin (m + 1) → ℝ) ℝ)) v :=
      ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ (Fin (m + 1) → ℝ) ℝ)).hasFDerivAt
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * v.1 j) (v.1 j) := by
      simpa using hasDerivAt_pow 2 (v.1 j)
    exact hsq.comp_hasFDerivAt v hproj
  have hden : HasFDerivAt (fun w : (Fin (m + 1) → ℝ) × ℝ => 2 * w.2)
      ((2 : ℝ) • ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℝ) ℝ) v :=
    hasFDerivAt_snd.const_mul 2
  have hinv_den : HasFDerivAt (fun w : (Fin (m + 1) → ℝ) × ℝ => (2 * w.2)⁻¹)
      ((-1 / (2 * v.2 ^ 2)) • ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℝ) ℝ) v := by
    refine ((hasDerivAt_inv h2v.ne').comp_hasFDerivAt v hden).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun h => ?_
    simp only [smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
    field_simp [hv.ne']
  have hdiv : HasFDerivAt (fun w : (Fin (m + 1) → ℝ) × ℝ => -(sumSq w.1 / (2 * w.2)))
      (-(sumSq v.1 • ((-1 / (2 * v.2 ^ 2)) • ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℝ) ℝ) +
        (2 * v.2)⁻¹ • ∑ j : Fin (m + 1), (2 * v.1 j) •
          ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ (Fin (m + 1) → ℝ) ℝ)))) v :=
    (hsum.mul hinv_den).neg.congr_of_eventuallyEq
      (Eventually.of_forall fun w => by simp [div_eq_mul_inv])
  have hf2 := (Real.hasDerivAt_exp _).comp_hasFDerivAt v hdiv
  have hmul : HasFDerivAt (fun w : (Fin (m + 1) → ℝ) × ℝ => hkN (m + 1) w.2 w.1) _ v :=
    (hf1.mul hf2).congr_of_eventuallyEq
      (Eventually.of_forall fun w => by simp [hkN_eq_pow_exp])
  refine hmul.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun h => ?_
  simp only [K0_fderiv, if_pos hv, add_apply, smul_apply, neg_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply,
    smul_eq_mul, hkN_eq_pow_exp (m + 1) v.2 v.1]
  have hsum_eq :
      (Real.sqrt (2 * Real.pi * v.2))⁻¹ ^ (m + 1) *
        (Real.exp (-(sumSq v.1 / (2 * v.2))) *
          -((2 * v.2)⁻¹ * ∑ j : Fin (m + 1), 2 * v.1 j * h.1 j)) =
      ∑ j : Fin (m + 1),
        -(v.1 j / v.2) *
          ((Real.sqrt (2 * Real.pi * v.2))⁻¹ ^ (m + 1) * Real.exp (-(sumSq v.1 / (2 * v.2)))) *
          h.1 j := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hv.ne']
  have h1 :
      (Real.sqrt (2 * Real.pi * v.2))⁻¹ ^ (m + 1) *
        (Real.exp (-(sumSq v.1 / (2 * v.2))) *
          -(sumSq v.1 * (-1 / (2 * v.2 ^ 2) * h.2) +
            (2 * v.2)⁻¹ * ∑ j : Fin (m + 1), 2 * v.1 j * h.1 j)) =
      (Real.sqrt (2 * Real.pi * v.2))⁻¹ ^ (m + 1) *
        (Real.exp (-(sumSq v.1 / (2 * v.2))) *
          -((2 * v.2)⁻¹ * ∑ j : Fin (m + 1), 2 * v.1 j * h.1 j)) +
      (Real.sqrt (2 * Real.pi * v.2))⁻¹ ^ (m + 1) * Real.exp (-(sumSq v.1 / (2 * v.2))) *
        (sumSq v.1 * (1 / (2 * v.2 ^ 2)) * h.2) := by ring
  rw [h1, hsum_eq]
  generalize (∑ j : Fin (m + 1),
    -(v.1 j / v.2) *
      ((Real.sqrt (2 * Real.pi * v.2))⁻¹ ^ (m + 1) * Real.exp (-(sumSq v.1 / (2 * v.2)))) *
      h.1 j) = S_val
  field_simp [hv.ne']
  ring

lemma hasFDerivAt_K0 {m : ℕ} {v : (Fin (m + 1) → ℝ) × ℝ} (hv : v.2 ≠ 0 ∨ 0 < sumSq v.1) :
    HasFDerivAt (K0 (m + 1)) (K0_fderiv (m + 1) v) v := by
  rcases lt_trichotomy (0 : ℝ) v.2 with hpos | hzero | hneg
  · have hev : K0 (m + 1) =ᶠ[𝓝 v] fun w => hkN (m + 1) w.2 w.1 := by
      have hopen : IsOpen {w : (Fin (m + 1) → ℝ) × ℝ | 0 < w.2} :=
        isOpen_lt continuous_const continuous_snd
      filter_upwards [hopen.mem_nhds hpos] with w hw
      simp [K0, hw]
    exact (hasFDerivAt_hkN_pos m hpos).congr_of_eventuallyEq hev
  · have hsum_pos : 0 < sumSq v.1 := hv.resolve_left (by simp [← hzero])
    have hK0v : K0 (m + 1) v = 0 := by simp [K0, ← hzero]
    have hDK0v : K0_fderiv (m + 1) v = 0 := by simp [K0_fderiv, ← hzero]
    rw [hDK0v]
    refine hasFDerivAt_zero_of_le_mul_sq hK0v (hkBound_nonneg (m + 1) 2 (by positivity : 0 < sumSq v.1 / 2)) ?_
    have hopen : IsOpen {w : (Fin (m + 1) → ℝ) × ℝ | sumSq v.1 / 2 < sumSq w.1} :=
      isOpen_lt continuous_const ((continuous_sumSq (m + 1)).comp continuous_fst)
    filter_upwards [hopen.mem_nhds (by linarith : sumSq v.1 / 2 < sumSq v.1)] with w hw
    rw [Real.norm_eq_abs]
    unfold K0
    split_ifs with hw2
    · rw [abs_of_nonneg (hkN_nonneg (m + 1) w.2 w.1)]
      have hb := inv_pow_mul_hkN_le (m + 1) 2 (by positivity : 0 < sumSq v.1 / 2) hw2 hw.le
      have hle_norm : w.2 ≤ ‖w - v‖ := by
        calc w.2 = |w.2 - v.2| := by rw [← hzero, sub_zero, abs_of_pos hw2]
          _ = ‖(w - v).2‖ := by rw [Real.norm_eq_abs]; rfl
          _ ≤ ‖w - v‖ := norm_snd_le (w - v)
      calc hkN (m + 1) w.2 w.1 = w.2 ^ 2 * (w.2⁻¹ ^ 2 * hkN (m + 1) w.2 w.1) := by
            rw [inv_pow]; field_simp [hw2.ne']
        _ ≤ w.2 ^ 2 * hkBound (m + 1) 2 (sumSq v.1 / 2) :=
            mul_le_mul_of_nonneg_left hb (sq_nonneg _)
        _ ≤ ‖w - v‖ ^ 2 * hkBound (m + 1) 2 (sumSq v.1 / 2) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hw2.le hle_norm 2)
              (hkBound_nonneg (m + 1) 2 (by positivity))
        _ = hkBound (m + 1) 2 (sumSq v.1 / 2) * ‖w - v‖ ^ 2 := by ring
    · simp; exact mul_nonneg (hkBound_nonneg (m + 1) 2 (by positivity)) (sq_nonneg _)
  · have hopen : IsOpen {w : (Fin (m + 1) → ℝ) × ℝ | w.2 < 0} :=
      isOpen_lt continuous_snd continuous_const
    have hev : K0 (m + 1) =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hneg] with w hw
      simp [K0, not_lt.mpr hw.le]
    have hDK0v : K0_fderiv (m + 1) v = 0 := by simp [K0_fderiv, not_lt.mpr hneg.le]
    rw [hDK0v]
    exact (hasFDerivAt_const (0 : ℝ) v).congr_of_eventuallyEq hev

lemma hasFDerivAt_Ki {m : ℕ} (i : Fin (m + 1)) {v : (Fin (m + 1) → ℝ) × ℝ}
    (hv : v.2 ≠ 0 ∨ 0 < sumSq v.1) :
    HasFDerivAt (Ki (m + 1) i) (Ki_fderiv (m + 1) i v) v := by
  rcases lt_trichotomy (0 : ℝ) v.2 with hpos | hzero | hneg
  · have hopen : IsOpen {w : (Fin (m + 1) → ℝ) × ℝ | 0 < w.2} :=
      isOpen_lt continuous_const continuous_snd
    have hev : Ki (m + 1) i =ᶠ[𝓝 v] fun w => -(w.1 i / w.2) * hkN (m + 1) w.2 w.1 := by
      filter_upwards [hopen.mem_nhds hpos] with w hw
      simp [Ki, hw]
    have hproj : HasFDerivAt (fun w : (Fin (m + 1) → ℝ) × ℝ => w.1 i)
        ((ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.fst ℝ (Fin (m + 1) → ℝ) ℝ)) v :=
      ((ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.fst ℝ (Fin (m + 1) → ℝ) ℝ)).hasFDerivAt
    have hinv_snd : HasFDerivAt (fun w : (Fin (m + 1) → ℝ) × ℝ => w.2⁻¹)
        ((-(v.2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℝ) ℝ) v :=
      (hasDerivAt_inv hpos.ne').comp_hasFDerivAt v hasFDerivAt_snd
    have hq : HasFDerivAt (fun w : (Fin (m + 1) → ℝ) × ℝ => -(w.1 i / w.2))
        ((-(1 / v.2)) • ((ContinuousLinearMap.proj (R := ℝ) i).comp
            (ContinuousLinearMap.fst ℝ (Fin (m + 1) → ℝ) ℝ)) +
          (v.1 i / v.2 ^ 2) • ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℝ) ℝ) v := by
      have hm : HasFDerivAt (fun w : (Fin (m + 1) → ℝ) × ℝ => -(w.1 i / w.2)) _ v :=
        (hproj.mul hinv_snd).neg.congr_of_eventuallyEq
          (Eventually.of_forall fun w => by simp [div_eq_mul_inv])
      refine hm.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun h => ?_
      simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      field_simp [hpos.ne']
      ring
    have hmul := hq.mul (hasFDerivAt_hkN_pos m hpos)
    refine (hmul.congr_of_eventuallyEq hev).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun h => ?_
    simp [Ki_fderiv, if_pos hpos, add_comm]
  · have hsum_pos : 0 < sumSq v.1 := hv.resolve_left (by simp [← hzero])
    have hKiv : Ki (m + 1) i v = 0 := by simp [Ki, ← hzero]
    have hDKiv : Ki_fderiv (m + 1) i v = 0 := by simp [Ki_fderiv, ← hzero]
    rw [hDKiv]
    let C : ℝ := (|v.1 i| + 1) * hkBound (m + 1) 3 (sumSq v.1 / 2)
    have hC : 0 ≤ C := mul_nonneg (by positivity) (hkBound_nonneg (m + 1) 3 (by positivity))
    refine hasFDerivAt_zero_of_le_mul_sq hKiv hC ?_
    have hopen1 : IsOpen {w : (Fin (m + 1) → ℝ) × ℝ | sumSq v.1 / 2 < sumSq w.1} :=
      isOpen_lt continuous_const ((continuous_sumSq (m + 1)).comp continuous_fst)
    have hmem1 : {w : (Fin (m + 1) → ℝ) × ℝ | sumSq v.1 / 2 < sumSq w.1} ∈ 𝓝 v :=
      hopen1.mem_nhds (by linarith : sumSq v.1 / 2 < sumSq v.1)
    have hmem2 : Metric.ball v 1 ∈ 𝓝 v := Metric.ball_mem_nhds v zero_lt_one
    filter_upwards [Filter.inter_mem hmem1 hmem2] with w ⟨hw_sum, hw_ball⟩
    rw [Real.norm_eq_abs]
    unfold Ki
    split_ifs with hw2
    · rw [abs_mul, abs_neg, abs_div, abs_of_pos hw2, abs_of_nonneg (hkN_nonneg (m + 1) w.2 w.1)]
      have hwi : |w.1 i| ≤ |v.1 i| + 1 := by
        have hdiff : |w.1 i - v.1 i| < 1 := by
          calc |w.1 i - v.1 i| = ‖(w - v).1 i‖ := by rw [Real.norm_eq_abs]; rfl
            _ ≤ ‖(w - v).1‖ := norm_le_pi_norm (w - v).1 i
            _ ≤ ‖w - v‖ := norm_fst_le (w - v)
            _ = dist w v := (dist_eq_norm w v).symm
            _ < 1 := Metric.mem_ball.mp hw_ball
        have := abs_sub_abs_le_abs_sub (w.1 i) (v.1 i)
        linarith
      have hb := inv_pow_mul_hkN_le (m + 1) 3 (by positivity : 0 < sumSq v.1 / 2) hw2 hw_sum.le
      have hle_norm : w.2 ≤ ‖w - v‖ := by
        calc w.2 = |w.2 - v.2| := by rw [← hzero, sub_zero, abs_of_pos hw2]
          _ = ‖(w - v).2‖ := by rw [Real.norm_eq_abs]; rfl
          _ ≤ ‖w - v‖ := norm_snd_le (w - v)
      calc |w.1 i| / w.2 * hkN (m + 1) w.2 w.1
          = |w.1 i| * w.2 ^ 2 * (w.2⁻¹ ^ 3 * hkN (m + 1) w.2 w.1) := by
            rw [inv_pow]; field_simp [hw2.ne']
        _ ≤ (|v.1 i| + 1) * ‖w - v‖ ^ 2 * hkBound (m + 1) 3 (sumSq v.1 / 2) := by
            refine mul_le_mul
              (mul_le_mul hwi (pow_le_pow_left₀ hw2.le hle_norm 2) (sq_nonneg _) (by positivity))
              hb (mul_nonneg (by positivity) (hkN_nonneg _ _ _)) (by positivity)
        _ = C * ‖w - v‖ ^ 2 := by simp only [C]; ring
    · simp; exact mul_nonneg hC (sq_nonneg _)
  · have hopen : IsOpen {w : (Fin (m + 1) → ℝ) × ℝ | w.2 < 0} :=
      isOpen_lt continuous_snd continuous_const
    have hev : Ki (m + 1) i =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hneg] with w hw
      simp [Ki, not_lt.mpr hw.le]
    have hDKiv : Ki_fderiv (m + 1) i v = 0 := by simp [Ki_fderiv, not_lt.mpr hneg.le]
    rw [hDKiv]
    exact (hasFDerivAt_const (0 : ℝ) v).congr_of_eventuallyEq hev

/-- Unified off-origin bound on `τ⁻¹ ^ k * hkN (m + 1) τ w` across both temporal and spatial separation. -/
noncomputable def sepBound (m k : ℕ) (δ₀ : ℝ) : ℝ :=
  max (hkBound (m + 1) k (δ₀ ^ 2 / 4))
    ((2 / δ₀) ^ k * (Real.sqrt (Real.pi * δ₀))⁻¹ ^ (m + 1))

lemma sepBound_nonneg (m k : ℕ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) : 0 ≤ sepBound m k δ₀ := by
  unfold sepBound
  exact le_trans (hkBound_nonneg (m + 1) k (by positivity)) (le_max_left _ _)

lemma hkN_inv_pow_sep_bound (m k : ℕ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {v : (Fin (m + 1) → ℝ) × ℝ} (hv2 : 0 < v.2)
    (hsep : δ₀ / 2 ≤ |v.2| ∨ δ₀ ^ 2 / 4 ≤ sumSq v.1) :
    v.2⁻¹ ^ k * hkN (m + 1) v.2 v.1 ≤ sepBound m k δ₀ := by
  rcases hsep with ht | hx
  · rw [abs_of_pos hv2] at ht
    have hinv : v.2⁻¹ ≤ 2 / δ₀ := by
      calc v.2⁻¹ ≤ (δ₀ / 2)⁻¹ := inv_anti₀ (by positivity) ht
        _ = 2 / δ₀ := by field_simp [hδ₀.ne']
    have hpow : v.2⁻¹ ^ k ≤ (2 / δ₀) ^ k := pow_le_pow_left₀ (by positivity) hinv k
    have hsqrt_le : (Real.sqrt (2 * Real.pi * v.2))⁻¹ ≤ (Real.sqrt (Real.pi * δ₀))⁻¹ := by
      apply inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
      apply Real.sqrt_le_sqrt
      nlinarith [Real.pi_pos]
    have hexp_le : Real.exp (-(sumSq v.1 / (2 * v.2))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ sumSq v.1 / (2 * v.2) := div_nonneg (sumSq_nonneg v.1) (by positivity)
      linarith
    have hhk : hkN (m + 1) v.2 v.1 ≤ (Real.sqrt (Real.pi * δ₀))⁻¹ ^ (m + 1) := by
      rw [hkN_eq_pow_exp]
      calc (Real.sqrt (2 * Real.pi * v.2))⁻¹ ^ (m + 1) * Real.exp (-(sumSq v.1 / (2 * v.2)))
          ≤ (Real.sqrt (Real.pi * δ₀))⁻¹ ^ (m + 1) * 1 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hsqrt_le (m + 1)) hexp_le
              (Real.exp_pos _).le (by positivity)
        _ = (Real.sqrt (Real.pi * δ₀))⁻¹ ^ (m + 1) := mul_one _
    calc v.2⁻¹ ^ k * hkN (m + 1) v.2 v.1
        ≤ (2 / δ₀) ^ k * (Real.sqrt (Real.pi * δ₀))⁻¹ ^ (m + 1) :=
          mul_le_mul hpow hhk (hkN_nonneg _ _ _) (by positivity)
      _ ≤ sepBound m k δ₀ := le_max_right _ _
  · exact (inv_pow_mul_hkN_le (m + 1) k (by positivity : 0 < δ₀ ^ 2 / 4) hv2 hx).trans
      (le_max_left _ _)

lemma K0_sep_bound (m : ℕ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {v : (Fin (m + 1) → ℝ) × ℝ}
    (hsep : δ₀ / 2 ≤ |v.2| ∨ δ₀ ^ 2 / 4 ≤ sumSq v.1) :
    |K0 (m + 1) v| ≤ sepBound m 0 δ₀ := by
  unfold K0
  split_ifs with hv2
  · rw [abs_of_nonneg (hkN_nonneg _ _ _)]
    simpa using hkN_inv_pow_sep_bound m 0 hδ₀ hv2 hsep
  · simpa using sepBound_nonneg m 0 hδ₀

lemma K0_a_le_K0 (n : ℕ) {a : ℝ} (ha : 0 < a) (v : (Fin n → ℝ) × ℝ) :
    |K0_a n a v| ≤ |K0 n v| := by
  unfold K0_a K0
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; linarith
  · simp
  · exact le_rfl

lemma Ki_sep_bound (m : ℕ) (i : Fin (m + 1)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {v : (Fin (m + 1) → ℝ) × ℝ} (hv1 : ∀ j, |v.1 j| ≤ 3 * δ₀)
    (hsep : δ₀ / 2 ≤ |v.2| ∨ δ₀ ^ 2 / 4 ≤ sumSq v.1) :
    |Ki (m + 1) i v| ≤ 3 * δ₀ * sepBound m 1 δ₀ := by
  unfold Ki
  split_ifs with hv2
  · rw [abs_mul, abs_neg, abs_div, abs_of_pos hv2, abs_of_nonneg (hkN_nonneg _ _ _)]
    have hb := hkN_inv_pow_sep_bound m 1 hδ₀ hv2 hsep
    simp only [pow_one] at hb
    calc |v.1 i| / v.2 * hkN (m + 1) v.2 v.1
        = |v.1 i| * (v.2⁻¹ * hkN (m + 1) v.2 v.1) := by rw [div_eq_mul_inv, mul_assoc]
      _ ≤ (3 * δ₀) * sepBound m 1 δ₀ :=
          mul_le_mul (hv1 i) hb (mul_nonneg (inv_nonneg.mpr hv2.le) (hkN_nonneg _ _ _)) (by positivity)
  · simp; exact mul_nonneg (by positivity) (sepBound_nonneg m 1 hδ₀)

lemma Ki_a_le_Ki (n : ℕ) {a : ℝ} (ha : 0 < a) (i : Fin n) (v : (Fin n → ℝ) × ℝ) :
    |Ki_a n a i v| ≤ |Ki n i v| := by
  unfold Ki_a Ki
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; linarith
  · simp; exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  · exact le_rfl

lemma K0_fderiv_sep_bound (m : ℕ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {v : (Fin (m + 1) → ℝ) × ℝ} (hv1 : ∀ j, |v.1 j| ≤ 3 * δ₀)
    (hsep : δ₀ / 2 ≤ |v.2| ∨ δ₀ ^ 2 / 4 ≤ sumSq v.1) :
    ‖K0_fderiv (m + 1) v‖ ≤
      ((m + 1 : ℕ) : ℝ) * (3 * δ₀ * sepBound m 1 δ₀) +
        (((m + 1 : ℕ) : ℝ) * (3 * δ₀) ^ 2 / 2 * sepBound m 2 δ₀ +
          ((m + 1 : ℕ) : ℝ) / 2 * sepBound m 1 δ₀) := by
  have hB_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) * (3 * δ₀ * sepBound m 1 δ₀) +
      (((m + 1 : ℕ) : ℝ) * (3 * δ₀) ^ 2 / 2 * sepBound m 2 δ₀ +
        ((m + 1 : ℕ) : ℝ) / 2 * sepBound m 1 δ₀) := by
    have h1 := sepBound_nonneg m 1 hδ₀
    have h2 := sepBound_nonneg m 2 hδ₀
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hB_nn fun h => ?_
  unfold K0_fderiv
  split_ifs with hv2
  · rw [Real.norm_eq_abs]
    simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    have hb1 : v.2⁻¹ * hkN (m + 1) v.2 v.1 ≤ sepBound m 1 δ₀ := by
      simpa using hkN_inv_pow_sep_bound m 1 hδ₀ hv2 hsep
    have hb2 : v.2⁻¹ ^ 2 * hkN (m + 1) v.2 v.1 ≤ sepBound m 2 δ₀ :=
      hkN_inv_pow_sep_bound m 2 hδ₀ hv2 hsep
    have hsum_sq : sumSq v.1 ≤ ((m + 1 : ℕ) : ℝ) * (3 * δ₀) ^ 2 := by
      unfold sumSq
      calc ∑ j : Fin (m + 1), (v.1 j) ^ 2
          ≤ ∑ _j : Fin (m + 1), (3 * δ₀) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hv1 j) 2
        _ = ((m + 1 : ℕ) : ℝ) * (3 * δ₀) ^ 2 := by simp
    have hterm1 : |∑ j : Fin (m + 1), -(v.1 j / v.2) * hkN (m + 1) v.2 v.1 * h.1 j| ≤
        ((m + 1 : ℕ) : ℝ) * (3 * δ₀ * sepBound m 1 δ₀) * ‖h‖ := by
      calc |∑ j : Fin (m + 1), -(v.1 j / v.2) * hkN (m + 1) v.2 v.1 * h.1 j|
          ≤ ∑ j : Fin (m + 1), |-(v.1 j / v.2) * hkN (m + 1) v.2 v.1 * h.1 j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin (m + 1), (3 * δ₀ * sepBound m 1 δ₀) * ‖h‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos hv2,
              abs_of_nonneg (hkN_nonneg _ _ _)]
            have hhj : |h.1 j| ≤ ‖h‖ := by
              calc |h.1 j| = ‖h.1 j‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖h.1‖ := norm_le_pi_norm h.1 j
                _ ≤ ‖h‖ := norm_fst_le h
            have hc : |v.1 j| / v.2 * hkN (m + 1) v.2 v.1 ≤ 3 * δ₀ * sepBound m 1 δ₀ := by
              rw [div_eq_mul_inv, mul_assoc]
              exact mul_le_mul (hv1 j) hb1 (mul_nonneg (inv_nonneg.mpr hv2.le) (hkN_nonneg _ _ _)) (by positivity)
            exact mul_le_mul hc hhj (abs_nonneg _) (mul_nonneg (by positivity) (sepBound_nonneg m 1 hδ₀))
        _ = ((m + 1 : ℕ) : ℝ) * (3 * δ₀ * sepBound m 1 δ₀) * ‖h‖ := by simp [mul_assoc]
    have hterm2 : |((sumSq v.1 - ((m + 1 : ℕ) : ℝ) * v.2) / (2 * v.2 ^ 2)) *
          hkN (m + 1) v.2 v.1 * h.2| ≤
        (((m + 1 : ℕ) : ℝ) * (3 * δ₀) ^ 2 / 2 * sepBound m 2 δ₀ +
          ((m + 1 : ℕ) : ℝ) / 2 * sepBound m 1 δ₀) * ‖h‖ := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * v.2 ^ 2),
        abs_of_nonneg (hkN_nonneg _ _ _)]
      have htri : |sumSq v.1 - ((m + 1 : ℕ) : ℝ) * v.2| ≤
          sumSq v.1 + ((m + 1 : ℕ) : ℝ) * v.2 := by
        calc |sumSq v.1 - ((m + 1 : ℕ) : ℝ) * v.2|
            ≤ |sumSq v.1| + |((m + 1 : ℕ) : ℝ) * v.2| := abs_sub _ _
          _ = sumSq v.1 + ((m + 1 : ℕ) : ℝ) * v.2 := by
              rw [abs_of_nonneg (sumSq_nonneg _), abs_of_nonneg (by positivity)]
      have hcoef : |sumSq v.1 - ((m + 1 : ℕ) : ℝ) * v.2| / (2 * v.2 ^ 2) * hkN (m + 1) v.2 v.1 ≤
          ((m + 1 : ℕ) : ℝ) * (3 * δ₀) ^ 2 / 2 * sepBound m 2 δ₀ +
            ((m + 1 : ℕ) : ℝ) / 2 * sepBound m 1 δ₀ := by
        calc |sumSq v.1 - ((m + 1 : ℕ) : ℝ) * v.2| / (2 * v.2 ^ 2) * hkN (m + 1) v.2 v.1
            ≤ (sumSq v.1 + ((m + 1 : ℕ) : ℝ) * v.2) / (2 * v.2 ^ 2) * hkN (m + 1) v.2 v.1 :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right htri (by positivity)) (hkN_nonneg _ _ _)
          _ = (sumSq v.1 / 2) * (v.2⁻¹ ^ 2 * hkN (m + 1) v.2 v.1) +
              (((m + 1 : ℕ) : ℝ) / 2) * (v.2⁻¹ * hkN (m + 1) v.2 v.1) := by
              rw [inv_pow]; field_simp [hv2.ne']
          _ ≤ (((m + 1 : ℕ) : ℝ) * (3 * δ₀) ^ 2 / 2) * sepBound m 2 δ₀ +
              (((m + 1 : ℕ) : ℝ) / 2) * sepBound m 1 δ₀ :=
              add_le_add
                (mul_le_mul (div_le_div_of_nonneg_right hsum_sq (by norm_num)) hb2
                  (mul_nonneg (by positivity) (hkN_nonneg _ _ _)) (by positivity))
                (mul_le_mul_of_nonneg_left hb1 (by positivity))
      have hh2 : |h.2| ≤ ‖h‖ := by
        rw [← Real.norm_eq_abs]; exact norm_snd_le h
      exact mul_le_mul hcoef hh2 (abs_nonneg _)
        (add_nonneg (mul_nonneg (by positivity) (sepBound_nonneg m 2 hδ₀))
          (mul_nonneg (by positivity) (sepBound_nonneg m 1 hδ₀)))
    calc |(∑ j : Fin (m + 1), -(v.1 j / v.2) * hkN (m + 1) v.2 v.1 * h.1 j) +
            ((sumSq v.1 - ((m + 1 : ℕ) : ℝ) * v.2) / (2 * v.2 ^ 2)) * hkN (m + 1) v.2 v.1 * h.2|
        ≤ |∑ j : Fin (m + 1), -(v.1 j / v.2) * hkN (m + 1) v.2 v.1 * h.1 j| +
            |((sumSq v.1 - ((m + 1 : ℕ) : ℝ) * v.2) / (2 * v.2 ^ 2)) * hkN (m + 1) v.2 v.1 * h.2| :=
          abs_add_le _ _
      _ ≤ _ := by linarith [hterm1, hterm2]
  · simp only [zero_apply, norm_zero]
    exact mul_nonneg hB_nn (norm_nonneg h)

lemma Ki_fderiv_sep_bound (m : ℕ) (i : Fin (m + 1)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {v : (Fin (m + 1) → ℝ) × ℝ} (hv1 : ∀ j, |v.1 j| ≤ 3 * δ₀)
    (hsep : δ₀ / 2 ≤ |v.2| ∨ δ₀ ^ 2 / 4 ≤ sumSq v.1) :
    ‖Ki_fderiv (m + 1) i v‖ ≤
      (3 * δ₀) * (((m + 1 : ℕ) : ℝ) * (3 * δ₀ * sepBound m 2 δ₀) +
        (((m + 1 : ℕ) : ℝ) * (3 * δ₀) ^ 2 / 2 * sepBound m 3 δ₀ +
          ((m + 1 : ℕ) : ℝ) / 2 * sepBound m 2 δ₀)) +
        (sepBound m 1 δ₀ + 3 * δ₀ * sepBound m 2 δ₀) := by
  have hB_nn : 0 ≤ (3 * δ₀) * (((m + 1 : ℕ) : ℝ) * (3 * δ₀ * sepBound m 2 δ₀) +
        (((m + 1 : ℕ) : ℝ) * (3 * δ₀) ^ 2 / 2 * sepBound m 3 δ₀ +
          ((m + 1 : ℕ) : ℝ) / 2 * sepBound m 2 δ₀)) +
        (sepBound m 1 δ₀ + 3 * δ₀ * sepBound m 2 δ₀) := by
    have h1 := sepBound_nonneg m 1 hδ₀
    have h2 := sepBound_nonneg m 2 hδ₀
    have h3 := sepBound_nonneg m 3 hδ₀
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hB_nn fun h => ?_
  unfold Ki_fderiv
  split_ifs with hv2
  · rw [Real.norm_eq_abs]
    simp only [K0_fderiv, if_pos hv2, add_apply, sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    have hb1 : v.2⁻¹ * hkN (m + 1) v.2 v.1 ≤ sepBound m 1 δ₀ := by
      simpa using hkN_inv_pow_sep_bound m 1 hδ₀ hv2 hsep
    have hb2 : v.2⁻¹ ^ 2 * hkN (m + 1) v.2 v.1 ≤ sepBound m 2 δ₀ :=
      hkN_inv_pow_sep_bound m 2 hδ₀ hv2 hsep
    have hb3 : v.2⁻¹ ^ 3 * hkN (m + 1) v.2 v.1 ≤ sepBound m 3 δ₀ :=
      hkN_inv_pow_sep_bound m 3 hδ₀ hv2 hsep
    have hsum_sq : sumSq v.1 ≤ ((m + 1 : ℕ) : ℝ) * (3 * δ₀) ^ 2 := by
      unfold sumSq
      calc ∑ j : Fin (m + 1), (v.1 j) ^ 2
          ≤ ∑ _j : Fin (m + 1), (3 * δ₀) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hv1 j) 2
        _ = ((m + 1 : ℕ) : ℝ) * (3 * δ₀) ^ 2 := by simp
    have hh2 : |h.2| ≤ ‖h‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le h
    have hhi : |h.1 i| ≤ ‖h‖ := by
      calc |h.1 i| = ‖h.1 i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖h.1‖ := norm_le_pi_norm h.1 i
        _ ≤ ‖h‖ := norm_fst_le h
    have hpart1a : |-(v.1 i / v.2) *
          ∑ j : Fin (m + 1), -(v.1 j / v.2) * hkN (m + 1) v.2 v.1 * h.1 j| ≤
        (3 * δ₀) * (((m + 1 : ℕ) : ℝ) * (3 * δ₀ * sepBound m 2 δ₀)) * ‖h‖ := by
      rw [abs_mul, abs_neg, abs_div, abs_of_pos hv2]
      calc |v.1 i| / v.2 * |∑ j : Fin (m + 1), -(v.1 j / v.2) * hkN (m + 1) v.2 v.1 * h.1 j|
          ≤ |v.1 i| / v.2 * ∑ j : Fin (m + 1), |-(v.1 j / v.2) * hkN (m + 1) v.2 v.1 * h.1 j| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = ∑ j : Fin (m + 1), |v.1 i| * (|v.1 j| * (v.2⁻¹ ^ 2 * hkN (m + 1) v.2 v.1)) * |h.1 j| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos hv2,
              abs_of_nonneg (hkN_nonneg _ _ _), inv_pow]
            field_simp [hv2.ne']
        _ ≤ ∑ _j : Fin (m + 1), (3 * δ₀) * ((3 * δ₀) * sepBound m 2 δ₀) * ‖h‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hhj : |h.1 j| ≤ ‖h‖ := by
              calc |h.1 j| = ‖h.1 j‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖h.1‖ := norm_le_pi_norm h.1 j
                _ ≤ ‖h‖ := norm_fst_le h
            have hhk2_nn : 0 ≤ v.2⁻¹ ^ 2 * hkN (m + 1) v.2 v.1 :=
              mul_nonneg (by positivity) (hkN_nonneg _ _ _)
            refine mul_le_mul
              (mul_le_mul (hv1 i) (mul_le_mul (hv1 j) hb2 hhk2_nn (by positivity))
                (mul_nonneg (abs_nonneg _) hhk2_nn) (by positivity))
              hhj (abs_nonneg _)
              (mul_nonneg (by positivity) (mul_nonneg (by positivity) (sepBound_nonneg m 2 hδ₀)))
        _ = (3 * δ₀) * (((m + 1 : ℕ) : ℝ) * (3 * δ₀ * sepBound m 2 δ₀)) * ‖h‖ := by simp; ring
    have hpart1b : |-(v.1 i / v.2) *
          (((sumSq v.1 - ((m + 1 : ℕ) : ℝ) * v.2) / (2 * v.2 ^ 2)) * hkN (m + 1) v.2 v.1 * h.2)| ≤
        (3 * δ₀) * ((((m + 1 : ℕ) : ℝ) * (3 * δ₀) ^ 2 / 2 * sepBound m 3 δ₀ +
          ((m + 1 : ℕ) : ℝ) / 2 * sepBound m 2 δ₀)) * ‖h‖ := by
      rw [abs_mul, abs_neg, abs_div, abs_of_pos hv2, abs_mul, abs_mul, abs_div,
        abs_of_pos (by positivity : 0 < 2 * v.2 ^ 2), abs_of_nonneg (hkN_nonneg _ _ _)]
      have htri : |sumSq v.1 - ((m + 1 : ℕ) : ℝ) * v.2| ≤
          sumSq v.1 + ((m + 1 : ℕ) : ℝ) * v.2 := by
        calc |sumSq v.1 - ((m + 1 : ℕ) : ℝ) * v.2|
            ≤ |sumSq v.1| + |((m + 1 : ℕ) : ℝ) * v.2| := abs_sub _ _
          _ = sumSq v.1 + ((m + 1 : ℕ) : ℝ) * v.2 := by
              rw [abs_of_nonneg (sumSq_nonneg _), abs_of_nonneg (by positivity)]
      have hinner : v.2⁻¹ * (|sumSq v.1 - ((m + 1 : ℕ) : ℝ) * v.2| / (2 * v.2 ^ 2) * hkN (m + 1) v.2 v.1) ≤
          ((m + 1 : ℕ) : ℝ) * (3 * δ₀) ^ 2 / 2 * sepBound m 3 δ₀ +
            ((m + 1 : ℕ) : ℝ) / 2 * sepBound m 2 δ₀ := by
        calc v.2⁻¹ * (|sumSq v.1 - ((m + 1 : ℕ) : ℝ) * v.2| / (2 * v.2 ^ 2) * hkN (m + 1) v.2 v.1)
            ≤ v.2⁻¹ * ((sumSq v.1 + ((m + 1 : ℕ) : ℝ) * v.2) / (2 * v.2 ^ 2) * hkN (m + 1) v.2 v.1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right htri (by positivity))
                  (hkN_nonneg _ _ _)) (by positivity)
          _ = (sumSq v.1 / 2) * (v.2⁻¹ ^ 3 * hkN (m + 1) v.2 v.1) +
              (((m + 1 : ℕ) : ℝ) / 2) * (v.2⁻¹ ^ 2 * hkN (m + 1) v.2 v.1) := by
              rw [inv_pow, inv_pow]; field_simp [hv2.ne']
          _ ≤ (((m + 1 : ℕ) : ℝ) * (3 * δ₀) ^ 2 / 2) * sepBound m 3 δ₀ +
              (((m + 1 : ℕ) : ℝ) / 2) * sepBound m 2 δ₀ :=
              add_le_add
                (mul_le_mul (div_le_div_of_nonneg_right hsum_sq (by norm_num)) hb3
                  (mul_nonneg (by positivity) (hkN_nonneg _ _ _)) (by positivity))
                (mul_le_mul_of_nonneg_left hb2 (by positivity))
      calc |v.1 i| / v.2 * (|sumSq v.1 - ((m + 1 : ℕ) : ℝ) * v.2| / (2 * v.2 ^ 2) * hkN (m + 1) v.2 v.1 * |h.2|)
          = |v.1 i| * (v.2⁻¹ * (|sumSq v.1 - ((m + 1 : ℕ) : ℝ) * v.2| / (2 * v.2 ^ 2) * hkN (m + 1) v.2 v.1)) * |h.2| := by
            rw [div_eq_mul_inv]; ring
        _ ≤ (3 * δ₀) * (((m + 1 : ℕ) : ℝ) * (3 * δ₀) ^ 2 / 2 * sepBound m 3 δ₀ +
              ((m + 1 : ℕ) : ℝ) / 2 * sepBound m 2 δ₀) * ‖h‖ :=
            mul_le_mul
              (mul_le_mul (hv1 i) hinner
                (mul_nonneg (inv_nonneg.mpr hv2.le) (mul_nonneg (by positivity) (hkN_nonneg _ _ _)))
                (by positivity))
              hh2 (abs_nonneg _)
              (mul_nonneg (by positivity)
                (add_nonneg (mul_nonneg (by positivity) (sepBound_nonneg m 3 hδ₀))
                  (mul_nonneg (by positivity) (sepBound_nonneg m 2 hδ₀))))
    have hpart2 : |hkN (m + 1) v.2 v.1 * (-(1 / v.2) * h.1 i + v.1 i / v.2 ^ 2 * h.2)| ≤
        (sepBound m 1 δ₀ + 3 * δ₀ * sepBound m 2 δ₀) * ‖h‖ := by
      rw [abs_mul, abs_of_nonneg (hkN_nonneg _ _ _)]
      calc hkN (m + 1) v.2 v.1 * |-(1 / v.2) * h.1 i + v.1 i / v.2 ^ 2 * h.2|
          ≤ hkN (m + 1) v.2 v.1 * (|-(1 / v.2) * h.1 i| + |v.1 i / v.2 ^ 2 * h.2|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (hkN_nonneg _ _ _)
        _ = (v.2⁻¹ * hkN (m + 1) v.2 v.1) * |h.1 i| +
            |v.1 i| * (v.2⁻¹ ^ 2 * hkN (m + 1) v.2 v.1) * |h.2| := by
            rw [abs_mul, abs_neg, one_div, abs_inv, abs_of_pos hv2, abs_mul, abs_div,
              abs_of_pos (sq_pos_of_pos hv2), inv_pow]
            field_simp [hv2.ne']
        _ ≤ sepBound m 1 δ₀ * ‖h‖ + (3 * δ₀ * sepBound m 2 δ₀) * ‖h‖ :=
            add_le_add
              (mul_le_mul hb1 hhi (abs_nonneg _) (sepBound_nonneg m 1 hδ₀))
              (mul_le_mul (mul_le_mul (hv1 i) hb2 (mul_nonneg (by positivity) (hkN_nonneg _ _ _)) (by positivity)) hh2
                (abs_nonneg _) (mul_nonneg (by positivity) (sepBound_nonneg m 2 hδ₀)))
        _ = (sepBound m 1 δ₀ + 3 * δ₀ * sepBound m 2 δ₀) * ‖h‖ := by ring
    have hsplit :
        -(v.1 i / v.2) *
          ((∑ j : Fin (m + 1), -(v.1 j / v.2) * hkN (m + 1) v.2 v.1 * h.1 j) +
            ((sumSq v.1 - ((m + 1 : ℕ) : ℝ) * v.2) / (2 * v.2 ^ 2)) * hkN (m + 1) v.2 v.1 * h.2) +
          hkN (m + 1) v.2 v.1 * (-(1 / v.2) * h.1 i + v.1 i / v.2 ^ 2 * h.2) =
        (-(v.1 i / v.2) * ∑ j : Fin (m + 1), -(v.1 j / v.2) * hkN (m + 1) v.2 v.1 * h.1 j) +
        (-(v.1 i / v.2) * (((sumSq v.1 - ((m + 1 : ℕ) : ℝ) * v.2) / (2 * v.2 ^ 2)) *
          hkN (m + 1) v.2 v.1 * h.2)) +
        (hkN (m + 1) v.2 v.1 * (-(1 / v.2) * h.1 i + v.1 i / v.2 ^ 2 * h.2)) := by ring
    rw [hsplit]
    have htri1 := abs_add_le
      ((-(v.1 i / v.2) * ∑ j : Fin (m + 1), -(v.1 j / v.2) * hkN (m + 1) v.2 v.1 * h.1 j) +
        (-(v.1 i / v.2) * (((sumSq v.1 - ((m + 1 : ℕ) : ℝ) * v.2) / (2 * v.2 ^ 2)) *
          hkN (m + 1) v.2 v.1 * h.2)))
      (hkN (m + 1) v.2 v.1 * (-(1 / v.2) * h.1 i + v.1 i / v.2 ^ 2 * h.2))
    have htri2 := abs_add_le
      (-(v.1 i / v.2) * ∑ j : Fin (m + 1), -(v.1 j / v.2) * hkN (m + 1) v.2 v.1 * h.1 j)
      (-(v.1 i / v.2) * (((sumSq v.1 - ((m + 1 : ℕ) : ℝ) * v.2) / (2 * v.2 ^ 2)) *
        hkN (m + 1) v.2 v.1 * h.2))
    linarith [htri1, htri2, hpart1a, hpart1b, hpart2]
  · simp only [zero_apply, norm_zero]
    exact mul_nonneg hB_nn (norm_nonneg h)

/-- Cutoff radius `δ₀ = η / (4 * (m + 2))` and smooth product bump `χ` on `(Fin (m + 1) → ℝ) × ℝ`. -/
noncomputable def cutoffRadius (m : ℕ) (η : ℝ) : ℝ :=
  η / (4 * ((m : ℝ) + 2))

lemma cutoffRadius_pos (m : ℕ) {η : ℝ} (hη : 0 < η) : 0 < cutoffRadius m η := by
  unfold cutoffRadius; positivity

noncomputable def bump1D (m : ℕ) (η : ℝ) (hη : 0 < η) : ContDiffBump (0 : ℝ) :=
  ⟨cutoffRadius m η, 2 * cutoffRadius m η, cutoffRadius_pos m hη,
    by linarith [cutoffRadius_pos m hη]⟩

noncomputable def cutoffChi (m : ℕ) (η : ℝ) (hη : 0 < η) (p : (Fin (m + 1) → ℝ) × ℝ) : ℝ :=
  (∏ i : Fin (m + 1), bump1D m η hη (p.1 i)) * bump1D m η hη p.2

lemma contDiff_cutoffChi (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (cutoffChi m η hη) := by
  unfold cutoffChi
  have hgen : ∀ s : Finset (Fin (m + 1)), ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : (Fin (m + 1) → ℝ) × ℝ => ∏ i ∈ s, bump1D m η hη (p.1 i)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using (contDiff_const : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : (Fin (m + 1) → ℝ) × ℝ => (1 : ℝ)))
    | cons a s ha ih =>
      have heq : (fun p : (Fin (m + 1) → ℝ) × ℝ => ∏ i ∈ Finset.cons a s ha, bump1D m η hη (p.1 i)) =
          fun p => bump1D m η hη (p.1 a) * ∏ i ∈ s, bump1D m η hη (p.1 i) := by
        funext p; exact Finset.prod_cons ha
      rw [heq]
      exact ((bump1D m η hη).contDiff.comp ((contDiff_apply ℝ ℝ a).comp contDiff_fst)).mul ih
  have h2 : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : (Fin (m + 1) → ℝ) × ℝ => bump1D m η hη p.2) :=
    (bump1D m η hη).contDiff.comp contDiff_snd
  exact (hgen Finset.univ).mul h2

lemma support_cutoffChi_subset (m : ℕ) {η : ℝ} (hη : 0 < η) :
    Function.support (cutoffChi m η hη) ⊆
      Metric.closedBall (0 : (Fin (m + 1) → ℝ) × ℝ) (2 * cutoffRadius m η) := by
  intro p hp
  rw [Function.mem_support] at hp
  rw [Metric.mem_closedBall, dist_zero_right]
  have hδ := cutoffRadius_pos m hη
  rw [Prod.norm_def, max_le_iff]
  constructor
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    by_contra hgt
    push Not at hgt
    have hz : bump1D m η hη (p.1 i) = 0 := by
      apply (bump1D m η hη).zero_of_le_dist
      simpa [bump1D, Real.dist_eq, Real.norm_eq_abs] using hgt.le
    have hprod : ∏ j : Fin (m + 1), bump1D m η hη (p.1 j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    exact hp (by simp [cutoffChi, hprod])
  · by_contra hgt
    push Not at hgt
    have hz : bump1D m η hη p.2 = 0 := by
      apply (bump1D m η hη).zero_of_le_dist
      simpa [bump1D, Real.dist_eq, Real.norm_eq_abs] using hgt.le
    exact hp (by simp [cutoffChi, hz])

lemma tsupport_cutoffChi_subset (m : ℕ) {η : ℝ} (hη : 0 < η) :
    tsupport (cutoffChi m η hη) ⊆
      Metric.closedBall (0 : (Fin (m + 1) → ℝ) × ℝ) (2 * cutoffRadius m η) :=
  closure_minimal (support_cutoffChi_subset m hη) Metric.isClosed_closedBall

lemma hasCompactSupport_cutoffChi (m : ℕ) {η : ℝ} (hη : 0 < η) :
    HasCompactSupport (cutoffChi m η hη) :=
  (isCompact_closedBall (0 : (Fin (m + 1) → ℝ) × ℝ) (2 * cutoffRadius m η)).of_isClosed_subset
    (isClosed_tsupport (cutoffChi m η hη)) (tsupport_cutoffChi_subset m hη)

lemma closedBall_two_cutoffRadius_subset_U (m : ℕ) {η : ℝ} (hη : 0 < η) :
    Metric.closedBall (0 : (Fin (m + 1) → ℝ) × ℝ) (2 * cutoffRadius m η) ⊆
      {p : (Fin (m + 1) → ℝ) × ℝ | coordStNorm p < η} := by
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hp
  have hδ := cutoffRadius_pos m hη
  have h1 : ∀ i : Fin (m + 1), |p.1 i| ≤ 2 * cutoffRadius m η := fun i => by
    have := (pi_norm_le_iff_of_nonneg (by positivity)).mp hp.1 i
    simpa [Real.norm_eq_abs] using this
  have h2 : |p.2| ≤ 2 * cutoffRadius m η := by simpa [Real.norm_eq_abs] using hp.2
  show coordStNorm p < η
  unfold coordStNorm stNorm toEucl
  dsimp only
  have hnorm_sq : ‖(WithLp.toLp 2 p.1 : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 = ∑ i : Fin (m + 1), (p.1 i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => by simp
  rw [hnorm_sq]
  have hsum_le : ∑ i : Fin (m + 1), (p.1 i) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * (2 * cutoffRadius m η) ^ 2 := by
    calc ∑ i : Fin (m + 1), (p.1 i) ^ 2
        ≤ ∑ _i : Fin (m + 1), (2 * cutoffRadius m η) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h1 i) 2
      _ = ((m + 1 : ℕ) : ℝ) * (2 * cutoffRadius m η) ^ 2 := by simp
  have hp2_sq : p.2 ^ 2 ≤ (2 * cutoffRadius m η) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have htot : (∑ i : Fin (m + 1), (p.1 i) ^ 2) + p.2 ^ 2 ≤ (η / 2) ^ 2 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hcomb : ((m + 1 : ℕ) : ℝ) * (2 * cutoffRadius m η) ^ 2 + (2 * cutoffRadius m η) ^ 2 =
        ((m : ℝ) + 2) * (2 * cutoffRadius m η) ^ 2 := by push_cast; ring
    have hsq_eq : ((m : ℝ) + 2) ^ 2 * (2 * cutoffRadius m η) ^ 2 = (η / 2) ^ 2 := by
      unfold cutoffRadius
      have hne : (m : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hne]; ring
    calc (∑ i : Fin (m + 1), (p.1 i) ^ 2) + p.2 ^ 2
        ≤ ((m + 1 : ℕ) : ℝ) * (2 * cutoffRadius m η) ^ 2 + (2 * cutoffRadius m η) ^ 2 :=
          add_le_add hsum_le hp2_sq
      _ = ((m : ℝ) + 2) * (2 * cutoffRadius m η) ^ 2 := hcomb
      _ ≤ ((m : ℝ) + 2) ^ 2 * (2 * cutoffRadius m η) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          nlinarith
      _ = (η / 2) ^ 2 := hsq_eq
  calc Real.sqrt ((∑ i : Fin (m + 1), (p.1 i) ^ 2) + p.2 ^ 2)
      ≤ Real.sqrt ((η / 2) ^ 2) := Real.sqrt_le_sqrt htot
    _ = η / 2 := Real.sqrt_sq (by positivity)
    _ < η := by linarith

lemma cutoffChi_eq_one_on_ball (m : ℕ) {η : ℝ} (hη : 0 < η)
    {p : (Fin (m + 1) → ℝ) × ℝ}
    (hp : p ∈ Metric.closedBall (0 : (Fin (m + 1) → ℝ) × ℝ) (cutoffRadius m η)) :
    cutoffChi m η hη p = 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hp
  have hδ := cutoffRadius_pos m hη
  unfold cutoffChi
  have h1 : ∀ i : Fin (m + 1), bump1D m η hη (p.1 i) = 1 := fun i => by
    apply (bump1D m η hη).one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hδ.le).mp hp.1 i
  have h2 : bump1D m η hη p.2 = 1 := by
    apply (bump1D m η hη).one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hp.2
  simp [h1, h2]

noncomputable def cutoffChi_hasHeatDerivs (m : ℕ) (η : ℝ) (hη : 0 < η) :
    HasHeatDerivs (cutoffChi m η hη) :=
  hasHeatDerivs_of_contDiff (contDiff_cutoffChi m hη) (hasCompactSupport_cutoffChi m hη)

lemma cutoffChi_derivs_eq_zero_off_annulus (m : ℕ) {η : ℝ} (hη : 0 < η)
    {q : (Fin (m + 1) → ℝ) × ℝ}
    (hq : q ∉ Metric.closedBall (0 : (Fin (m + 1) → ℝ) × ℝ) (2 * cutoffRadius m η) \
        Metric.ball (0 : (Fin (m + 1) → ℝ) × ℝ) (cutoffRadius m η)) :
    (cutoffChi_hasHeatDerivs m η hη).adj q = 0 ∧
      ∀ i : Fin (m + 1), (cutoffChi_hasHeatDerivs m η hη).dx i q = 0 := by
  by_cases hball : q ∈ Metric.ball (0 : (Fin (m + 1) → ℝ) × ℝ) (cutoffRadius m η)
  · have hev : cutoffChi m η hη =ᶠ[𝓝 q] fun _ => (1 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hball] with p hp
      exact cutoffChi_eq_one_on_ball m hη (Metric.ball_subset_closedBall hp)
    have hfd : fderiv ℝ (cutoffChi m η hη) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [hev.eventuallyEq_nhds] with p hp
      rw [hp.fderiv_eq, fderiv_const_apply]
    have hdt0 : dtDeriv (cutoffChi m η hη) q = 0 := by
      unfold dtDeriv; rw [hfd.self_of_nhds]; rfl
    have hdx_ev : ∀ i, dxDeriv i (cutoffChi m η hη) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := fun i => by
      filter_upwards [hfd] with p hp
      unfold dxDeriv; rw [hp]; rfl
    have hdx0 : ∀ i, dxDeriv i (cutoffChi m η hη) q = 0 := fun i => (hdx_ev i).self_of_nhds
    have hdxx0 : ∀ i, dx2Deriv i (cutoffChi m η hη) q = 0 := fun i => by
      change fderiv ℝ (dxDeriv i (cutoffChi m η hη)) q (Pi.single i 1, 0) = 0
      rw [(hdx_ev i).fderiv_eq, fderiv_const_apply]; rfl
    constructor
    · change -dtDeriv (cutoffChi m η hη) q + (1 / 2) * ∑ i, dx2Deriv i (cutoffChi m η hη) q = 0
      simp [hdt0, hdxx0]
    · exact hdx0
  · have hout : q ∉ Metric.closedBall (0 : (Fin (m + 1) → ℝ) × ℝ) (2 * cutoffRadius m η) := by
      intro hmem; exact hq ⟨hmem, hball⟩
    have hopen : IsOpen (Metric.closedBall (0 : (Fin (m + 1) → ℝ) × ℝ) (2 * cutoffRadius m η))ᶜ :=
      Metric.isClosed_closedBall.isOpen_compl
    have hev : cutoffChi m η hη =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hout] with p hp
      exact image_eq_zero_of_notMem_tsupport fun hmem => hp (tsupport_cutoffChi_subset m hη hmem)
    have hfd : fderiv ℝ (cutoffChi m η hη) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [hev.eventuallyEq_nhds] with p hp
      rw [hp.fderiv_eq, fderiv_const_apply]
    have hdt0 : dtDeriv (cutoffChi m η hη) q = 0 := by
      unfold dtDeriv; rw [hfd.self_of_nhds]; rfl
    have hdx_ev : ∀ i, dxDeriv i (cutoffChi m η hη) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := fun i => by
      filter_upwards [hfd] with p hp
      unfold dxDeriv; rw [hp]; rfl
    have hdx0 : ∀ i, dxDeriv i (cutoffChi m η hη) q = 0 := fun i => (hdx_ev i).self_of_nhds
    have hdxx0 : ∀ i, dx2Deriv i (cutoffChi m η hη) q = 0 := fun i => by
      change fderiv ℝ (dxDeriv i (cutoffChi m η hη)) q (Pi.single i 1, 0) = 0
      rw [(hdx_ev i).fderiv_eq, fderiv_const_apply]; rfl
    constructor
    · change -dtDeriv (cutoffChi m η hη) q + (1 / 2) * ∑ i, dx2Deriv i (cutoffChi m η hη) q = 0
      simp [hdt0, hdxx0]
    · exact hdx0

/-- Geometric separation between the cutoff annulus and the inner ball `B_in = ball 0 (δ₀ / 2)`. -/
lemma annulus_inner_sep {m : ℕ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {q p : (Fin (m + 1) → ℝ) × ℝ}
    (hq : q ∈ Metric.closedBall (0 : (Fin (m + 1) → ℝ) × ℝ) (2 * δ₀) \
        Metric.ball (0 : (Fin (m + 1) → ℝ) × ℝ) δ₀)
    (hp : p ∈ Metric.ball (0 : (Fin (m + 1) → ℝ) × ℝ) (δ₀ / 2)) :
    (∀ j : Fin (m + 1), |(q - p).1 j| ≤ 3 * δ₀) ∧
      |(q - p).2| ≤ 3 * δ₀ ∧
      (δ₀ / 2 ≤ |(q - p).2| ∨ δ₀ ^ 2 / 4 ≤ sumSq (q - p).1) := by
  have hq_le : ‖q‖ ≤ 2 * δ₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hq.1
  have hq_ge : δ₀ ≤ ‖q‖ := by
    have hnot : ¬ ‖q‖ < δ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hq.2
    exact not_lt.mp hnot
  have hp_lt : ‖p‖ < δ₀ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hp
  have hq1 : ∀ j, |q.1 j| ≤ 2 * δ₀ := fun j => by
    calc |q.1 j| = ‖q.1 j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖q.1‖ := norm_le_pi_norm q.1 j
      _ ≤ ‖q‖ := norm_fst_le q
      _ ≤ 2 * δ₀ := hq_le
  have hq2 : |q.2| ≤ 2 * δ₀ := by
    calc |q.2| = ‖q.2‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖q‖ := norm_snd_le q
      _ ≤ 2 * δ₀ := hq_le
  have hp1 : ∀ j, |p.1 j| < δ₀ / 2 := fun j => by
    calc |p.1 j| = ‖p.1 j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖p.1‖ := norm_le_pi_norm p.1 j
      _ ≤ ‖p‖ := norm_fst_le p
      _ < δ₀ / 2 := hp_lt
  have hp2 : |p.2| < δ₀ / 2 := by
    calc |p.2| = ‖p.2‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖p‖ := norm_snd_le p
      _ < δ₀ / 2 := hp_lt
  refine ⟨fun j => ?_, ?_, ?_⟩
  · change |q.1 j - p.1 j| ≤ 3 * δ₀
    calc |q.1 j - p.1 j| ≤ |q.1 j| + |p.1 j| := abs_sub _ _
      _ ≤ 2 * δ₀ + δ₀ / 2 := by linarith [hq1 j, hp1 j]
      _ ≤ 3 * δ₀ := by linarith
  · change |q.2 - p.2| ≤ 3 * δ₀
    calc |q.2 - p.2| ≤ |q.2| + |p.2| := abs_sub _ _
      _ ≤ 2 * δ₀ + δ₀ / 2 := by linarith [hq2, hp2]
      _ ≤ 3 * δ₀ := by linarith
  · rw [Prod.norm_def, le_max_iff] at hq_ge
    rcases hq_ge with hq1_ge | hq2_ge
    · right
      have hex : ∃ j : Fin (m + 1), δ₀ ≤ |q.1 j| := by
        by_contra hall
        push Not at hall
        have hlt : ‖q.1‖ < δ₀ := (pi_norm_lt_iff hδ₀).mpr fun j => by
          simpa [Real.norm_eq_abs] using hall j
        linarith
      obtain ⟨j, hj⟩ := hex
      have hdiff : δ₀ / 2 ≤ |q.1 j - p.1 j| := by
        have := abs_sub_abs_le_abs_sub (q.1 j) (p.1 j)
        linarith [hp1 j]
      have hsq : δ₀ ^ 2 / 4 ≤ (q.1 j - p.1 j) ^ 2 := by
        calc δ₀ ^ 2 / 4 = (δ₀ / 2) ^ 2 := by ring
          _ ≤ |q.1 j - p.1 j| ^ 2 := pow_le_pow_left₀ (by positivity) hdiff 2
          _ = (q.1 j - p.1 j) ^ 2 := sq_abs _
      have hle : ((q - p).1 j) ^ 2 ≤ sumSq (q - p).1 :=
        Finset.single_le_sum (fun k _ => sq_nonneg ((q - p).1 k)) (Finset.mem_univ j)
      exact hsq.trans hle
    · left
      change δ₀ / 2 ≤ |q.2 - p.2|
      rw [Real.norm_eq_abs] at hq2_ge
      have := abs_sub_abs_le_abs_sub q.2 p.2
      linarith

/-- Smooth parametrix representation `G(p)` on `B_in = ball 0 (δ₀ / 2)`. -/
noncomputable def paramG {m : ℕ} (η : ℝ) (hη : 0 < η) (u : (Fin (m + 1) → ℝ) × ℝ → ℝ)
    (p : (Fin (m + 1) → ℝ) × ℝ) : ℝ :=
  let hχ := cutoffChi_hasHeatDerivs m η hη
  ∫ q : (Fin (m + 1) → ℝ) × ℝ,
    u q * (hχ.adj q * K0 (m + 1) (q - p) + ∑ i : Fin (m + 1), hχ.dx i q * Ki (m + 1) i (q - p))

/-- `paramG η hη u` is Fréchet differentiable at every point of `Metric.ball 0 (δ₀ / 2)`. -/
lemma differentiableAt_paramG {m : ℕ} {η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M)
    {u : (Fin (m + 1) → ℝ) × ℝ → ℝ} (hu_meas : Measurable u) (hu_bound : ∀ q, |u q| ≤ M)
    {p₀ : (Fin (m + 1) → ℝ) × ℝ}
    (hp₀ : p₀ ∈ Metric.ball (0 : (Fin (m + 1) → ℝ) × ℝ) (cutoffRadius m η / 2)) :
    DifferentiableAt ℝ (paramG η hη u) p₀ := by
  let δ₀ : ℝ := cutoffRadius m η
  have hδ₀ : 0 < δ₀ := cutoffRadius_pos m hη
  let hχ := cutoffChi_hasHeatDerivs m η hη
  let A : Set ((Fin (m + 1) → ℝ) × ℝ) :=
    Metric.closedBall (0 : (Fin (m + 1) → ℝ) × ℝ) (2 * δ₀) \
      Metric.ball (0 : (Fin (m + 1) → ℝ) × ℝ) δ₀
  let s : Set ((Fin (m + 1) → ℝ) × ℝ) := Metric.ball (0 : (Fin (m + 1) → ℝ) × ℝ) (δ₀ / 2)
  have hs : s ∈ 𝓝 p₀ := Metric.isOpen_ball.mem_nhds hp₀
  let F : ((Fin (m + 1) → ℝ) × ℝ) → ((Fin (m + 1) → ℝ) × ℝ) → ℝ := fun p q =>
    u q * (hχ.adj q * K0 (m + 1) (q - p) + ∑ i : Fin (m + 1), hχ.dx i q * Ki (m + 1) i (q - p))
  let F' : ((Fin (m + 1) → ℝ) × ℝ) → ((Fin (m + 1) → ℝ) × ℝ) → (((Fin (m + 1) → ℝ) × ℝ) →L[ℝ] ℝ) :=
    fun p q =>
      u q • (hχ.adj q • (-K0_fderiv (m + 1) (q - p)) +
        ∑ i : Fin (m + 1), hχ.dx i q • (-Ki_fderiv (m + 1) i (q - p)))
  let C_DK0 : ℝ := ((m + 1 : ℕ) : ℝ) * (3 * δ₀ * sepBound m 1 δ₀) +
    (((m + 1 : ℕ) : ℝ) * (3 * δ₀) ^ 2 / 2 * sepBound m 2 δ₀ +
      ((m + 1 : ℕ) : ℝ) / 2 * sepBound m 1 δ₀)
  let C_DKi : ℝ := (3 * δ₀) * (((m + 1 : ℕ) : ℝ) * (3 * δ₀ * sepBound m 2 δ₀) +
      (((m + 1 : ℕ) : ℝ) * (3 * δ₀) ^ 2 / 2 * sepBound m 3 δ₀ +
        ((m + 1 : ℕ) : ℝ) / 2 * sepBound m 2 δ₀)) +
      (sepBound m 1 δ₀ + 3 * δ₀ * sepBound m 2 δ₀)
  let bound : ((Fin (m + 1) → ℝ) × ℝ) → ℝ := fun q =>
    M * (|hχ.adj q| * C_DK0 + ∑ i : Fin (m + 1), |hχ.dx i q| * C_DKi)
  have hF_meas : ∀ p, AEStronglyMeasurable (F p) volume := fun p => by
    have hm_sub : Measurable (fun q : (Fin (m + 1) → ℝ) × ℝ => q - p) :=
      (continuous_id.sub continuous_const).measurable
    refine (hu_meas.mul ?_).aestronglyMeasurable
    exact (hχ.adj_cont.measurable.mul ((measurable_K0 (m + 1)).comp hm_sub)).add
      (Finset.measurable_sum _ fun i _ =>
        (hχ.dx_cont i).measurable.mul ((measurable_Ki (m + 1) i).comp hm_sub))
  have hF'_meas : AEStronglyMeasurable (F' p₀) volume := by
    have hm_sub : Measurable (fun q : (Fin (m + 1) → ℝ) × ℝ => q - p₀) :=
      (continuous_id.sub continuous_const).measurable
    have h1 : Measurable (fun q => hχ.adj q • (-K0_fderiv (m + 1) (q - p₀))) :=
      continuous_smul.measurable.comp
        (hχ.adj_cont.measurable.prodMk (((measurable_K0_fderiv (m + 1)).comp hm_sub).neg))
    have h2 : Measurable (fun q => ∑ i : Fin (m + 1), hχ.dx i q • (-Ki_fderiv (m + 1) i (q - p₀))) :=
      Finset.measurable_sum _ fun i _ =>
        continuous_smul.measurable.comp
          ((hχ.dx_cont i).measurable.prodMk (((measurable_Ki_fderiv (m + 1) i).comp hm_sub).neg))
    exact (continuous_smul.measurable.comp (hu_meas.prodMk (h1.add h2))).aestronglyMeasurable
  have hbound_int : Integrable bound volume := by
    have h1 : Integrable (fun q => |hχ.adj q| * C_DK0) volume :=
      (hχ.adj_cont.integrable_of_hasCompactSupport hχ.adj_supp).abs.mul_const C_DK0
    have h2 : Integrable (fun q => ∑ i : Fin (m + 1), |hχ.dx i q| * C_DKi) volume :=
      integrable_finsetSum _ fun i _ =>
        ((hχ.dx_cont i).integrable_of_hasCompactSupport (hχ.dx_supp i)).abs.mul_const C_DKi
    exact (h1.add h2).const_mul M
  have hF_int : Integrable (F p₀) volume := by
    let b0 : ((Fin (m + 1) → ℝ) × ℝ) → ℝ := fun q =>
      M * (|hχ.adj q| * sepBound m 0 δ₀ + ∑ i : Fin (m + 1), |hχ.dx i q| * (3 * δ₀ * sepBound m 1 δ₀))
    have hb0_int : Integrable b0 volume := by
      have h1 : Integrable (fun q => |hχ.adj q| * sepBound m 0 δ₀) volume :=
        (hχ.adj_cont.integrable_of_hasCompactSupport hχ.adj_supp).abs.mul_const _
      have h2 : Integrable (fun q => ∑ i : Fin (m + 1), |hχ.dx i q| * (3 * δ₀ * sepBound m 1 δ₀)) volume :=
        integrable_finsetSum _ fun i _ =>
          ((hχ.dx_cont i).integrable_of_hasCompactSupport (hχ.dx_supp i)).abs.mul_const _
      exact (h1.add h2).const_mul M
    refine hb0_int.mono' (hF_meas p₀) (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs]
    by_cases hqA : q ∈ A
    · obtain ⟨hv1, _, hsep⟩ := annulus_inner_sep hδ₀ hqA hp₀
      dsimp only [F, b0]
      rw [abs_mul]
      refine mul_le_mul (hu_bound q) ?_ (abs_nonneg _) hM
      calc |hχ.adj q * K0 (m + 1) (q - p₀) + ∑ i, hχ.dx i q * Ki (m + 1) i (q - p₀)|
          ≤ |hχ.adj q * K0 (m + 1) (q - p₀)| + |∑ i, hχ.dx i q * Ki (m + 1) i (q - p₀)| :=
            abs_add_le _ _
        _ ≤ |hχ.adj q| * sepBound m 0 δ₀ + ∑ i, |hχ.dx i q| * (3 * δ₀ * sepBound m 1 δ₀) := by
            refine add_le_add ?_ ?_
            · rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (K0_sep_bound m hδ₀ hsep) (abs_nonneg _)
            · calc |∑ i, hχ.dx i q * Ki (m + 1) i (q - p₀)|
                  ≤ ∑ i, |hχ.dx i q * Ki (m + 1) i (q - p₀)| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ i, |hχ.dx i q| * (3 * δ₀ * sepBound m 1 δ₀) := by
                    refine Finset.sum_le_sum fun i _ => ?_
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_left (Ki_sep_bound m i hδ₀ hv1 hsep) (abs_nonneg _)
    · obtain ⟨hadj0, hdx0⟩ := cutoffChi_derivs_eq_zero_off_annulus m hη hqA
      simp [F, b0, hχ, hadj0, hdx0]
  have h_bound : ∀ᵐ q ∂volume, ∀ p ∈ s, ‖F' p q‖ ≤ bound q := by
    refine ae_of_all _ fun q p hp => ?_
    by_cases hqA : q ∈ A
    · obtain ⟨hv1, _, hsep⟩ := annulus_inner_sep hδ₀ hqA hp
      dsimp only [F', bound]
      calc ‖u q • (hχ.adj q • (-K0_fderiv (m + 1) (q - p)) +
              ∑ i, hχ.dx i q • (-Ki_fderiv (m + 1) i (q - p)))‖
          = |u q| * ‖hχ.adj q • (-K0_fderiv (m + 1) (q - p)) +
              ∑ i, hχ.dx i q • (-Ki_fderiv (m + 1) i (q - p))‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ M * (|hχ.adj q| * C_DK0 + ∑ i, |hχ.dx i q| * C_DKi) := by
            refine mul_le_mul (hu_bound q) ?_ (norm_nonneg _) hM
            calc ‖hχ.adj q • (-K0_fderiv (m + 1) (q - p)) +
                    ∑ i, hχ.dx i q • (-Ki_fderiv (m + 1) i (q - p))‖
                ≤ ‖hχ.adj q • (-K0_fderiv (m + 1) (q - p))‖ +
                    ‖∑ i, hχ.dx i q • (-Ki_fderiv (m + 1) i (q - p))‖ := norm_add_le _ _
              _ ≤ |hχ.adj q| * C_DK0 + ∑ i, |hχ.dx i q| * C_DKi := by
                  refine add_le_add ?_ ?_
                  · rw [norm_smul, Real.norm_eq_abs, norm_neg]
                    exact mul_le_mul_of_nonneg_left (K0_fderiv_sep_bound m hδ₀ hv1 hsep) (abs_nonneg _)
                  · calc ‖∑ i, hχ.dx i q • (-Ki_fderiv (m + 1) i (q - p))‖
                        ≤ ∑ i, ‖hχ.dx i q • (-Ki_fderiv (m + 1) i (q - p))‖ := norm_sum_le _ _
                      _ ≤ ∑ i, |hχ.dx i q| * C_DKi := by
                          refine Finset.sum_le_sum fun i _ => ?_
                          rw [norm_smul, Real.norm_eq_abs, norm_neg]
                          exact mul_le_mul_of_nonneg_left (Ki_fderiv_sep_bound m i hδ₀ hv1 hsep) (abs_nonneg _)
    · obtain ⟨hadj0, hdx0⟩ := cutoffChi_derivs_eq_zero_off_annulus m hη hqA
      simp [F', bound, hχ, hadj0, hdx0]
  have h_diff : ∀ᵐ q ∂volume, ∀ p ∈ s, HasFDerivAt (fun p => F p q) (F' p q) p := by
    refine ae_of_all _ fun q p hp => ?_
    by_cases hqA : q ∈ A
    · obtain ⟨_, _, hsep⟩ := annulus_inner_sep hδ₀ hqA hp
      have hnz : (q - p).2 ≠ 0 ∨ 0 < sumSq (q - p).1 := by
        rcases hsep with ht | hx
        · left; intro hz; rw [hz, abs_zero] at ht; linarith
        · right; linarith [sq_pos_of_pos hδ₀]
      have hsub : HasFDerivAt (fun p' : (Fin (m + 1) → ℝ) × ℝ => q - p')
          (-ContinuousLinearMap.id ℝ ((Fin (m + 1) → ℝ) × ℝ)) p :=
        ((hasFDerivAt_const q p).sub (hasFDerivAt_id p)).congr_fderiv (by simp)
      have hK0 : HasFDerivAt (fun p' => K0 (m + 1) (q - p')) (-K0_fderiv (m + 1) (q - p)) p := by
        refine ((hasFDerivAt_K0 hnz).comp p hsub).congr_fderiv ?_
        exact ContinuousLinearMap.ext fun h => by simp
      have hKi : ∀ i : Fin (m + 1),
          HasFDerivAt (fun p' => Ki (m + 1) i (q - p')) (-Ki_fderiv (m + 1) i (q - p)) p := fun i => by
        refine ((hasFDerivAt_Ki i hnz).comp p hsub).congr_fderiv ?_
        exact ContinuousLinearMap.ext fun h => by simp
      have hsum : HasFDerivAt (fun p' => ∑ i : Fin (m + 1), hχ.dx i q * Ki (m + 1) i (q - p'))
          (∑ i : Fin (m + 1), hχ.dx i q • (-Ki_fderiv (m + 1) i (q - p))) p :=
        HasFDerivAt.fun_sum fun i _ => (hKi i).const_mul (hχ.dx i q)
      exact (((hK0.const_mul (hχ.adj q)).add hsum).const_mul (u q))
    · obtain ⟨hadj0, hdx0⟩ := cutoffChi_derivs_eq_zero_off_annulus m hη hqA
      have hF0 : (fun p' => F p' q) = fun _ => (0 : ℝ) := by
        funext p'; simp [F, hχ, hadj0, hdx0]
      have hF'0 : F' p q = 0 := by simp [F', hχ, hadj0, hdx0]
      rw [hF0, hF'0]
      exact hasFDerivAt_const (0 : ℝ) p
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le hs
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff
  exact hfd.differentiableAt

/-! #### Differentiability and kernel rewriting of the mollified parametrix `ψ_a` -/

lemma heatSemigroup_hasDerivAt_t {n : ℕ} {r : ℝ} (hr : 0 < r)
    {g g_t : (Fin n → ℝ) × ℝ → ℝ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    (hgt_cont : Continuous g_t) (hgt_supp : HasCompactSupport g_t)
    (hderiv : ∀ p, HasDerivAt (fun s => g (p.1, s)) (g_t p) p.2)
    (q : (Fin n → ℝ) × ℝ) :
    HasDerivAt (fun s => heatSemigroup r g (q.1, s)) (heatSemigroup r g_t q) q.2 := by
  obtain ⟨Cg, hCg⟩ := hg_supp.exists_bound_of_continuous hg_cont
  obtain ⟨Ct, hCt⟩ := hgt_supp.exists_bound_of_continuous hgt_cont
  let M : ℝ := max Ct 0
  let F : ℝ → (Fin n → ℝ) → ℝ := fun s z => hkN n r z * g (q.1 - z, s - r)
  let F' : ℝ → (Fin n → ℝ) → ℝ := fun s z => hkN n r z * g_t (q.1 - z, s - r)
  have hF_meas : ∀ s, AEStronglyMeasurable (F s) volume := fun s =>
    ((continuous_hkN_z n r).mul
      (hg_cont.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' q.2) volume :=
    ((continuous_hkN_z n r).mul
      (hgt_cont.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable
  have hbound_int : Integrable (fun z : Fin n → ℝ => hkN n r z * M) volume :=
    (integrable_hkN n hr).mul_const M
  have hF_int : Integrable (F q.2) volume := by
    refine ((integrable_hkN n hr).mul_const (max Cg 0)).mono' (hF_meas q.2) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkN_nonneg n r z)]
    exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸ hCg _).trans (le_max_left _ _))
      (hkN_nonneg n r z)
  have h_bound : ∀ᵐ z ∂volume, ∀ s ∈ (Set.univ : Set ℝ), ‖F' s z‖ ≤ hkN n r z * M := by
    refine ae_of_all _ fun z s _ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkN_nonneg n r z)]
    exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸ hCt _).trans (le_max_left _ _))
      (hkN_nonneg n r z)
  have h_diff : ∀ᵐ z ∂volume, ∀ s ∈ (Set.univ : Set ℝ), HasDerivAt (F · z) (F' s z) s := by
    refine ae_of_all _ fun z s _ => ?_
    have ha := hderiv (q.1 - z, s - r)
    have hb : HasDerivAt (fun t : ℝ => t - r) 1 s :=
      ((hasDerivAt_id s).sub (hasDerivAt_const s r)).congr_deriv (by ring)
    have hcomp : HasDerivAt _ (g_t (q.1 - z, s - r) * 1) s := ha.comp s hb
    exact (hcomp.congr_deriv (by ring)).const_mul (hkN n r z)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff).2

lemma heatSemigroup_hasDerivAt_x {n : ℕ} {r : ℝ} (hr : 0 < r) (i : Fin n)
    {g g_x : (Fin n → ℝ) × ℝ → ℝ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    (hgx_cont : Continuous g_x) (hgx_supp : HasCompactSupport g_x)
    (hderiv : ∀ p, HasDerivAt (fun x => g (Function.update p.1 i x, p.2)) (g_x p) (p.1 i))
    (q : (Fin n → ℝ) × ℝ) :
    HasDerivAt (fun x => heatSemigroup r g (Function.update q.1 i x, q.2))
      (heatSemigroup r g_x q) (q.1 i) := by
  obtain ⟨Cg, hCg⟩ := hg_supp.exists_bound_of_continuous hg_cont
  obtain ⟨Cx, hCx⟩ := hgx_supp.exists_bound_of_continuous hgx_cont
  let M : ℝ := max Cx 0
  let F : ℝ → (Fin n → ℝ) → ℝ := fun x z => hkN n r z * g (Function.update q.1 i x - z, q.2 - r)
  let F' : ℝ → (Fin n → ℝ) → ℝ := fun x z => hkN n r z * g_x (Function.update q.1 i x - z, q.2 - r)
  have hF_meas : ∀ x, AEStronglyMeasurable (F x) volume := fun x =>
    ((continuous_hkN_z n r).mul
      (hg_cont.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' (q.1 i)) volume := by
    have heq : F' (q.1 i) = fun z => hkN n r z * g_x (q.1 - z, q.2 - r) := by
      funext z; simp [F', Function.update_eq_self]
    rw [heq]
    exact ((continuous_hkN_z n r).mul
      (hgx_cont.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable
  have hbound_int : Integrable (fun z : Fin n → ℝ => hkN n r z * M) volume :=
    (integrable_hkN n hr).mul_const M
  have hF_int : Integrable (F (q.1 i)) volume := by
    refine ((integrable_hkN n hr).mul_const (max Cg 0)).mono' (hF_meas (q.1 i)) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkN_nonneg n r z)]
    exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸ hCg _).trans (le_max_left _ _))
      (hkN_nonneg n r z)
  have h_bound : ∀ᵐ z ∂volume, ∀ x ∈ (Set.univ : Set ℝ), ‖F' x z‖ ≤ hkN n r z * M := by
    refine ae_of_all _ fun z x _ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkN_nonneg n r z)]
    exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸ hCx _).trans (le_max_left _ _))
      (hkN_nonneg n r z)
  have h_diff : ∀ᵐ z ∂volume, ∀ x ∈ (Set.univ : Set ℝ), HasDerivAt (F · z) (F' x z) x := by
    refine ae_of_all _ fun z x _ => ?_
    have hupd : ∀ t : ℝ, Function.update q.1 i t - z =
        Function.update (Function.update q.1 i x - z) i (t - z i) := by
      intro t; ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    have ha := hderiv (Function.update q.1 i x - z, q.2 - r)
    have hpt : (Function.update q.1 i x - z, q.2 - r).1 i = x - z i := by simp
    rw [hpt] at ha
    have hb : HasDerivAt (fun t : ℝ => t - z i) 1 x :=
      ((hasDerivAt_id x).sub (hasDerivAt_const x (z i))).congr_deriv (by ring)
    have hcomp : HasDerivAt _ (g_x (Function.update q.1 i x - z, q.2 - r) * 1) x := ha.comp x hb
    have hcomp' : HasDerivAt (fun t => g (Function.update q.1 i t - z, q.2 - r))
        (g_x (Function.update q.1 i x - z, q.2 - r)) x :=
      (hcomp.congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp [Function.comp_apply, hupd t])).congr_deriv (by ring)
    exact hcomp'.const_mul (hkN n r z)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff).2
  have hrhs : ∫ z : Fin n → ℝ, F' (q.1 i) z = heatSemigroup r g_x q := by
    unfold heatSemigroup; congr 1; funext z; simp [F', Function.update_eq_self]
  rw [hrhs] at hres
  exact hres

lemma continuous_intervalIntegral_heatSemigroup {n : ℕ} {a T : ℝ} (ha : 0 < a) (haT : a ≤ T)
    {g : (Fin n → ℝ) × ℝ → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Continuous (fun q : (Fin n → ℝ) × ℝ => ∫ r in a..T, heatSemigroup r g q) := by
  simp_rw [intervalIntegral.integral_of_le haT]
  obtain ⟨Cg, hCg⟩ := hg_supp.exists_bound_of_continuous hg_cont
  let M : ℝ := max Cg 0
  have hgb : ∀ p, |g p| ≤ M := fun p => (Real.norm_eq_abs _ ▸ hCg p).trans (le_max_left _ _)
  refine continuous_of_dominated (bound := fun _ : ℝ => M) ?_ ?_ ?_ ?_
  · intro q
    have hc : ContinuousOn (fun r => heatSemigroup r g q) (Set.Ioc a T) := fun r hr =>
      (continuousAt_heatSemigroup_r hg_cont hg_supp (lt_trans ha hr.1) q).continuousWithinAt
    exact hc.aestronglyMeasurable measurableSet_Ioc
  · intro q
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs]
    exact heatSemigroup_bound (lt_trans ha hr.1) hg_cont hgb q
  · exact integrableOn_const (by exact measure_Ioc_lt_top.ne : volume (Set.Ioc a T) ≠ ⊤)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact continuous_heatSemigroup (lt_trans ha hr.1) hg_cont hg_supp

lemma hasDerivAt_intervalIntegral_heatSemigroup_t {n : ℕ} {a T : ℝ} (ha : 0 < a) (haT : a ≤ T)
    {g g_t : (Fin n → ℝ) × ℝ → ℝ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    (hgt_cont : Continuous g_t) (hgt_supp : HasCompactSupport g_t)
    (hderiv : ∀ p, HasDerivAt (fun s => g (p.1, s)) (g_t p) p.2)
    (q : (Fin n → ℝ) × ℝ) :
    HasDerivAt (fun s => ∫ r in a..T, heatSemigroup r g (q.1, s))
      (∫ r in a..T, heatSemigroup r g_t q) q.2 := by
  obtain ⟨Cg, hCg⟩ := hg_supp.exists_bound_of_continuous hg_cont
  obtain ⟨Ct, hCt⟩ := hgt_supp.exists_bound_of_continuous hgt_cont
  let Mg : ℝ := max Cg 0
  let Mt : ℝ := max Ct 0
  have hgb : ∀ p, |g p| ≤ Mg := fun p => (Real.norm_eq_abs _ ▸ hCg p).trans (le_max_left _ _)
  have hgtb : ∀ p, |g_t p| ≤ Mt := fun p => (Real.norm_eq_abs _ ▸ hCt p).trans (le_max_left _ _)
  have hF_meas : ∀ s, AEStronglyMeasurable (fun r => heatSemigroup r g (q.1, s))
      (volume.restrict (Set.uIoc a T)) := fun s => by
    rw [Set.uIoc_of_le haT]
    have hc : ContinuousOn (fun r => heatSemigroup r g (q.1, s)) (Set.Ioc a T) := fun r hr =>
      (continuousAt_heatSemigroup_r hg_cont hg_supp (lt_trans ha hr.1) (q.1, s)).continuousWithinAt
    exact hc.aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (fun r => heatSemigroup r g q) volume a T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le haT]
    refine (integrableOn_const (by exact measure_Ioc_lt_top.ne : volume (Set.Ioc a T) ≠ ⊤)
      (C := Mg)).mono' (Set.uIoc_of_le haT ▸ hF_meas q.2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs]; exact heatSemigroup_bound (lt_trans ha hr.1) hg_cont hgb q
  have hF'_meas : AEStronglyMeasurable (fun r => heatSemigroup r g_t q)
      (volume.restrict (Set.uIoc a T)) := by
    rw [Set.uIoc_of_le haT]
    have hc : ContinuousOn (fun r => heatSemigroup r g_t q) (Set.Ioc a T) := fun r hr =>
      (continuousAt_heatSemigroup_r hgt_cont hgt_supp (lt_trans ha hr.1) q).continuousWithinAt
    exact hc.aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ r ∂volume, r ∈ Set.uIoc a T → ∀ s ∈ (Set.univ : Set ℝ),
      ‖heatSemigroup r g_t (q.1, s)‖ ≤ Mt := by
    refine ae_of_all _ fun r hr s _ => ?_
    have hr_pos : 0 < r := lt_trans ha (Set.uIoc_of_le haT ▸ hr).1
    rw [Real.norm_eq_abs]; exact heatSemigroup_bound hr_pos hgt_cont hgtb (q.1, s)
  have h_diff : ∀ᵐ r ∂volume, r ∈ Set.uIoc a T → ∀ s ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun s' => heatSemigroup r g (q.1, s')) (heatSemigroup r g_t (q.1, s)) s := by
    refine ae_of_all _ fun r hr s _ => ?_
    have hr_pos : 0 < r := lt_trans ha (Set.uIoc_of_le haT ▸ hr).1
    exact heatSemigroup_hasDerivAt_t hr_pos hg_cont hg_supp hgt_cont hgt_supp hderiv (q.1, s)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2

lemma hasDerivAt_intervalIntegral_heatSemigroup_x {n : ℕ} {a T : ℝ} (ha : 0 < a) (haT : a ≤ T)
    (i : Fin n) {g g_x : (Fin n → ℝ) × ℝ → ℝ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    (hgx_cont : Continuous g_x) (hgx_supp : HasCompactSupport g_x)
    (hderiv : ∀ p, HasDerivAt (fun x => g (Function.update p.1 i x, p.2)) (g_x p) (p.1 i))
    (q : (Fin n → ℝ) × ℝ) :
    HasDerivAt (fun x => ∫ r in a..T, heatSemigroup r g (Function.update q.1 i x, q.2))
      (∫ r in a..T, heatSemigroup r g_x q) (q.1 i) := by
  obtain ⟨Cg, hCg⟩ := hg_supp.exists_bound_of_continuous hg_cont
  obtain ⟨Cx, hCx⟩ := hgx_supp.exists_bound_of_continuous hgx_cont
  let Mg : ℝ := max Cg 0
  let Mx : ℝ := max Cx 0
  have hgb : ∀ p, |g p| ≤ Mg := fun p => (Real.norm_eq_abs _ ▸ hCg p).trans (le_max_left _ _)
  have hgxb : ∀ p, |g_x p| ≤ Mx := fun p => (Real.norm_eq_abs _ ▸ hCx p).trans (le_max_left _ _)
  have hF_meas : ∀ x, AEStronglyMeasurable (fun r => heatSemigroup r g (Function.update q.1 i x, q.2))
      (volume.restrict (Set.uIoc a T)) := fun x => by
    rw [Set.uIoc_of_le haT]
    have hc : ContinuousOn (fun r => heatSemigroup r g (Function.update q.1 i x, q.2)) (Set.Ioc a T) :=
      fun r hr =>
        (continuousAt_heatSemigroup_r hg_cont hg_supp (lt_trans ha hr.1) _).continuousWithinAt
    exact hc.aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (fun r => heatSemigroup r g (Function.update q.1 i (q.1 i), q.2))
      volume a T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le haT]
    refine (integrableOn_const (by exact measure_Ioc_lt_top.ne : volume (Set.Ioc a T) ≠ ⊤)
      (C := Mg)).mono' (Set.uIoc_of_le haT ▸ hF_meas (q.1 i)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs]; exact heatSemigroup_bound (lt_trans ha hr.1) hg_cont hgb _
  have hF'_meas : AEStronglyMeasurable
      (fun r => heatSemigroup r g_x (Function.update q.1 i (q.1 i), q.2))
      (volume.restrict (Set.uIoc a T)) := by
    rw [Set.uIoc_of_le haT, Function.update_eq_self]
    have hc : ContinuousOn (fun r => heatSemigroup r g_x q) (Set.Ioc a T) := fun r hr =>
      (continuousAt_heatSemigroup_r hgx_cont hgx_supp (lt_trans ha hr.1) q).continuousWithinAt
    exact hc.aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ r ∂volume, r ∈ Set.uIoc a T → ∀ x ∈ (Set.univ : Set ℝ),
      ‖heatSemigroup r g_x (Function.update q.1 i x, q.2)‖ ≤ Mx := by
    refine ae_of_all _ fun r hr x _ => ?_
    have hr_pos : 0 < r := lt_trans ha (Set.uIoc_of_le haT ▸ hr).1
    rw [Real.norm_eq_abs]; exact heatSemigroup_bound hr_pos hgx_cont hgxb _
  have h_diff : ∀ᵐ r ∂volume, r ∈ Set.uIoc a T → ∀ x ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun x' => heatSemigroup r g (Function.update q.1 i x', q.2))
        (heatSemigroup r g_x (Function.update q.1 i x, q.2)) x := by
    refine ae_of_all _ fun r hr x _ => ?_
    have hr_pos : 0 < r := lt_trans ha (Set.uIoc_of_le haT ▸ hr).1
    have h1 := heatSemigroup_hasDerivAt_x hr_pos i hg_cont hg_supp hgx_cont hgx_supp hderiv
      (Function.update q.1 i x, q.2)
    have hpt : (Function.update q.1 i x, q.2).1 i = x := by simp
    rw [hpt] at h1
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun x' => ?_)
    simp
  have hres := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  simpa [Function.update_eq_self] using hres

lemma integral_abs_hk1_dx_le {r a T : ℝ} (ha : 0 < a) (hr : r ∈ Set.Ioc a T) :
    ∫ x : ℝ, |hk1_dx r x| ≤
      a⁻¹ * (Real.sqrt (2 * Real.pi * a))⁻¹ * (1 + 4 * T) * Real.sqrt (4 * Real.pi * T) := by
  have hr_pos : 0 < r := lt_trans ha hr.1
  have hdom : Integrable (fun x : ℝ =>
      r⁻¹ * (Real.sqrt (2 * Real.pi * r))⁻¹ * (1 + 4 * r) * Real.exp (-(1 / (4 * r)) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * r))).const_mul _
  have hpt : ∀ x : ℝ, |hk1_dx r x| ≤
      r⁻¹ * (Real.sqrt (2 * Real.pi * r))⁻¹ * (1 + 4 * r) * Real.exp (-(1 / (4 * r)) * x ^ 2) := by
    intro x
    unfold hk1_dx hk1
    rw [abs_mul, abs_neg, abs_div, abs_of_pos hr_pos, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_of_pos (Real.exp_pos _)]
    have h1 := abs_mul_exp_neg_mul_sq_le (a := 1 / (2 * r)) (by positivity) x
    have h2 : 1 + 2 / (1 / (2 * r)) = 1 + 4 * r := by field_simp [hr_pos.ne']; ring
    have h3 : (1 / (2 * r)) / 2 = 1 / (4 * r) := by ring
    have h4 : -(x ^ 2 / (2 * r)) = -(1 / (2 * r)) * x ^ 2 := by ring
    rw [h2, h3] at h1; rw [h4]
    calc |x| / r * ((Real.sqrt (2 * Real.pi * r))⁻¹ * Real.exp (-(1 / (2 * r)) * x ^ 2))
        = (r⁻¹ * (Real.sqrt (2 * Real.pi * r))⁻¹) * (|x| * Real.exp (-(1 / (2 * r)) * x ^ 2)) := by ring
      _ ≤ (r⁻¹ * (Real.sqrt (2 * Real.pi * r))⁻¹) * ((1 + 4 * r) * Real.exp (-(1 / (4 * r)) * x ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = r⁻¹ * (Real.sqrt (2 * Real.pi * r))⁻¹ * (1 + 4 * r) * Real.exp (-(1 / (4 * r)) * x ^ 2) := by ring
  have hint_eq : ∫ x : ℝ, Real.exp (-(1 / (4 * r)) * x ^ 2) = Real.sqrt (4 * Real.pi * r) := by
    rw [integral_gaussian (1 / (4 * r))]
    congr 1; field_simp
  calc ∫ x : ℝ, |hk1_dx r x|
      ≤ ∫ x : ℝ, r⁻¹ * (Real.sqrt (2 * Real.pi * r))⁻¹ * (1 + 4 * r) *
          Real.exp (-(1 / (4 * r)) * x ^ 2) :=
        integral_mono (integrable_hk1_dx hr_pos).abs hdom hpt
    _ = r⁻¹ * (Real.sqrt (2 * Real.pi * r))⁻¹ * (1 + 4 * r) * Real.sqrt (4 * Real.pi * r) := by
        rw [integral_const_mul, hint_eq]
    _ ≤ a⁻¹ * (Real.sqrt (2 * Real.pi * a))⁻¹ * (1 + 4 * T) * Real.sqrt (4 * Real.pi * T) := by
        have h1 : r⁻¹ ≤ a⁻¹ := inv_anti₀ ha hr.1.le
        have h2 : (Real.sqrt (2 * Real.pi * r))⁻¹ ≤ (Real.sqrt (2 * Real.pi * a))⁻¹ := by
          apply inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
          apply Real.sqrt_le_sqrt
          nlinarith [Real.pi_pos, hr.1]
        have h3 : 1 + 4 * r ≤ 1 + 4 * T := by linarith [hr.2]
        have h4 : Real.sqrt (4 * Real.pi * r) ≤ Real.sqrt (4 * Real.pi * T) := by
          apply Real.sqrt_le_sqrt; nlinarith [Real.pi_pos, hr.2]
        have hT_pos : 0 < T := lt_of_lt_of_le hr_pos hr.2
        exact mul_le_mul
          (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity))
          h4 (by positivity) (by positivity)

/-- Rewrite `ψ_a q = ∫ r in a..(5*δ₀), P_r ρ q` as `∫ p, K0_a a (q - p) * ρ p` for `q ∈ closedBall 0 (2*δ₀)`. -/
lemma intervalIntegral_heatSemigroup_eq_K0 {m : ℕ} {δ₀ a : ℝ} (hδ₀ : 0 < δ₀) (ha : 0 < a)
    (haT : a ≤ 5 * δ₀) {ρ : (Fin (m + 1) → ℝ) × ℝ → ℝ}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_tsupp : tsupport ρ ⊆ Metric.ball (0 : (Fin (m + 1) → ℝ) × ℝ) (δ₀ / 2))
    {q : (Fin (m + 1) → ℝ) × ℝ}
    (hq : q ∈ Metric.closedBall (0 : (Fin (m + 1) → ℝ) × ℝ) (2 * δ₀)) :
    ∫ r in a..(5 * δ₀), heatSemigroup r ρ q =
      ∫ p : (Fin (m + 1) → ℝ) × ℝ, K0_a (m + 1) a (q - p) * ρ p := by
  let T : ℝ := 5 * δ₀
  rw [intervalIntegral.integral_of_le haT]
  obtain ⟨Cρ, hCρ⟩ := hρ_supp.exists_bound_of_continuous hρ_cont
  let Mρ : ℝ := max Cρ 0
  have hρb : ∀ p, |ρ p| ≤ Mρ := fun p => (Real.norm_eq_abs _ ▸ hCρ p).trans (le_max_left _ _)
  let F : ((Fin (m + 1) → ℝ) × ℝ) → ℝ := fun v =>
    (if v.2 ∈ Set.Ioc a T then hkN (m + 1) v.2 v.1 else 0) * ρ (q - v)
  have hF_meas : Measurable F :=
    (Measurable.ite (measurableSet_Ioc.preimage measurable_snd)
      (measurable_hkN_prod (m + 1)) measurable_const).mul
      (hρ_cont.measurable.comp ((continuous_const.sub continuous_id).measurable))
  have hF_int : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
    constructor
    · refine ae_of_all _ fun r => ?_
      by_cases hr : r ∈ Set.Ioc a T
      · have hr_pos : 0 < r := lt_trans ha hr.1
        refine ((integrable_hkN (m + 1) hr_pos).mul_const Mρ).mono'
          ((hF_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
          (ae_of_all _ fun z => ?_)
        simp only [F, if_pos hr, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkN_nonneg _ _ _)]
        exact mul_le_mul_of_nonneg_left (hρb _) (hkN_nonneg _ _ _)
      · have h0 : (fun z : Fin (m + 1) → ℝ => F (z, r)) = 0 := by
          funext z; dsimp only [F]; rw [if_neg hr, zero_mul]; rfl
        rw [h0]; exact integrable_zero _ _ _
    · have hdom_r : Integrable ((Set.Ioc a T).indicator (fun _ : ℝ => Mρ)) volume :=
        (integrableOn_const (by exact measure_Ioc_lt_top.ne : volume (Set.Ioc a T) ≠ ⊤)
          (C := Mρ)).integrable_indicator measurableSet_Ioc
      have hF_norm_m : AEStronglyMeasurable (fun rv : ℝ × (Fin (m + 1) → ℝ) => ‖F (rv.2, rv.1)‖)
          (volume.prod volume) :=
        (hF_meas.comp measurable_swap).norm.aestronglyMeasurable
      refine hdom_r.mono' hF_norm_m.integral_prod_right' (ae_of_all _ fun r => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      by_cases hr : r ∈ Set.Ioc a T
      · have hr_pos : 0 < r := lt_trans ha hr.1
        rw [Set.indicator_of_mem hr]
        calc ∫ z : Fin (m + 1) → ℝ, ‖F (z, r)‖
            ≤ ∫ z : Fin (m + 1) → ℝ, hkN (m + 1) r z * Mρ := by
              refine integral_mono ?_ ((integrable_hkN (m + 1) hr_pos).mul_const Mρ) fun z => ?_
              · refine ((integrable_hkN (m + 1) hr_pos).mul_const Mρ).mono'
                  (hF_meas.comp (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable
                  (ae_of_all _ fun z => ?_)
                rw [norm_norm, Real.norm_eq_abs]
                dsimp only [F]; rw [if_pos hr, abs_mul, abs_of_nonneg (hkN_nonneg _ _ _)]
                exact mul_le_mul_of_nonneg_left (hρb _) (hkN_nonneg _ _ _)
              · rw [Real.norm_eq_abs]
                dsimp only [F]; rw [if_pos hr, abs_mul, abs_of_nonneg (hkN_nonneg _ _ _)]
                exact mul_le_mul_of_nonneg_left (hρb _) (hkN_nonneg _ _ _)
          _ = Mρ := by rw [integral_mul_const, integral_hkN_eq_one (m + 1) hr_pos, one_mul]
      · rw [Set.indicator_of_notMem hr]
        have h0 : (fun z : Fin (m + 1) → ℝ => ‖F (z, r)‖) = fun _ => 0 := by
          funext z; dsimp only [F]; rw [if_neg hr, zero_mul, norm_zero]
        rw [h0, integral_zero]
  have h1 : ∫ r in Set.Ioc a T, heatSemigroup r ρ q = ∫ r : ℝ, ∫ z : Fin (m + 1) → ℝ, F (z, r) := by
    rw [← integral_indicator measurableSet_Ioc]
    congr 1; funext r
    by_cases hr : r ∈ Set.Ioc a T
    · simp only [Set.indicator_of_mem hr, F, if_pos hr, heatSemigroup]; rfl
    · rw [Set.indicator_of_notMem hr]
      have h0 : (fun z : Fin (m + 1) → ℝ => F (z, r)) = fun _ => 0 := by
        funext z; dsimp only [F]; rw [if_neg hr, zero_mul]
      rw [h0, integral_zero]
  rw [h1, ← integral_prod_symm F hF_int]
  change ∫ v : (Fin (m + 1) → ℝ) × ℝ, F v = _
  rw [← integral_sub_left_st F q]
  congr 1; funext p
  have hsub : q - (q - p) = p := sub_sub_cancel q p
  dsimp only [F]
  rw [hsub]
  by_cases hp : p ∈ tsupport ρ
  · have hp_ball := hρ_tsupp hp
    have hq2 : |q.2| ≤ 2 * δ₀ := by
      have hq_le : ‖q‖ ≤ 2 * δ₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hq
      calc |q.2| = ‖q.2‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖q‖ := norm_snd_le q
        _ ≤ 2 * δ₀ := hq_le
    have hp2 : |p.2| < δ₀ / 2 := by
      have hp_lt : ‖p‖ < δ₀ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hp_ball
      calc |p.2| = ‖p.2‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖p‖ := norm_snd_le p
        _ < δ₀ / 2 := hp_lt
    have hleT : (q - p).2 ≤ T := by
      change q.2 - p.2 ≤ 5 * δ₀
      linarith [(abs_le.mp hq2).2, (abs_lt.mp hp2).1]
    unfold K0_a
    by_cases ha_lt : a < (q - p).2
    · rw [if_pos ⟨ha_lt, hleT⟩, if_pos ha_lt]
    · rw [if_neg (fun h => ha_lt h.1), if_neg ha_lt]
  · rw [image_eq_zero_of_notMem_tsupport hp]; simp

/-- Rewrite `ψ_a_x i q = ∫ r in a..(5*δ₀), P_r (∂_{x_i} ρ) q` as `∫ p, Ki_a a i (q - p) * ρ p`. -/
lemma intervalIntegral_heatSemigroup_dx_eq_Ki {m : ℕ} {δ₀ a : ℝ} (hδ₀ : 0 < δ₀) (ha : 0 < a)
    (haT : a ≤ 5 * δ₀) (i : Fin (m + 1)) {ρ : (Fin (m + 1) → ℝ) × ℝ → ℝ}
    (hρ : HasHeatDerivs ρ)
    (hρ_tsupp : tsupport ρ ⊆ Metric.ball (0 : (Fin (m + 1) → ℝ) × ℝ) (δ₀ / 2))
    {q : (Fin (m + 1) → ℝ) × ℝ}
    (hq : q ∈ Metric.closedBall (0 : (Fin (m + 1) → ℝ) × ℝ) (2 * δ₀)) :
    ∫ r in a..(5 * δ₀), heatSemigroup r (hρ.dx i) q =
      ∫ p : (Fin (m + 1) → ℝ) × ℝ, Ki_a (m + 1) a i (q - p) * ρ p := by
  let T : ℝ := 5 * δ₀
  rw [intervalIntegral.integral_of_le haT]
  obtain ⟨Cρ, hCρ⟩ := hρ.supp.exists_bound_of_continuous hρ.cont
  let Mρ : ℝ := max Cρ 0
  have hρb : ∀ p, |ρ p| ≤ Mρ := fun p => (Real.norm_eq_abs _ ▸ hCρ p).trans (le_max_left _ _)
  let F : ((Fin (m + 1) → ℝ) × ℝ) → ℝ := fun v =>
    (if v.2 ∈ Set.Ioc a T then -(v.1 i / v.2) * hkN (m + 1) v.2 v.1 else 0) * ρ (q - v)
  have hF_meas : Measurable F :=
    (Measurable.ite (measurableSet_Ioc.preimage measurable_snd)
      (((((measurable_pi_apply i).comp measurable_fst).div measurable_snd).neg).mul
        (measurable_hkN_prod (m + 1))) measurable_const).mul
      (hρ.cont.measurable.comp ((continuous_const.sub continuous_id).measurable))
  have hint_slice : ∀ r ∈ Set.Ioc a T,
      Integrable (fun z : Fin (m + 1) → ℝ => |-(z i / r) * hkN (m + 1) r z|) volume ∧
      ∫ z : Fin (m + 1) → ℝ, |-(z i / r) * hkN (m + 1) r z| ≤
        a⁻¹ * (Real.sqrt (2 * Real.pi * a))⁻¹ * (1 + 4 * T) * Real.sqrt (4 * Real.pi * T) := by
    intro r hr
    have hr_pos : 0 < r := lt_trans ha hr.1
    have hprod_eq : ∀ z : Fin (m + 1) → ℝ,
        |-(z i / r) * hkN (m + 1) r z| =
          ∏ j : Fin (m + 1), (if j = i then |hk1_dx r (z j)| else hk1 r (z j)) := by
      intro z
      rw [← hk1_dx_mul_prod_eq i r z, abs_mul,
        abs_of_nonneg (Finset.prod_nonneg fun j _ => hk1_nonneg r (z j))]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j => if j = i then |hk1_dx r (z j)| else hk1 r (z j)) (Finset.mem_univ i)]
      simp only [ite_true]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [if_neg (Finset.ne_of_mem_erase hj)]
    simp_rw [hprod_eq]
    let f : Fin (m + 1) → ℝ → ℝ := fun j x => if j = i then |hk1_dx r x| else hk1 r x
    have hint_prod : Integrable (fun z : Fin (m + 1) → ℝ => ∏ j : Fin (m + 1), f j (z j)) volume := by
      refine integrable_fin_prod (f := f) (fun j => ?_) (fun j => ?_)
      · dsimp only [f]; split_ifs
        · exact (continuous_hk1_dx_x r).abs.measurable
        · exact (continuous_hk1_x r).measurable
      · dsimp only [f]; split_ifs
        · exact (integrable_hk1_dx hr_pos).abs
        · exact integrable_hk1 hr_pos
    refine ⟨hint_prod, ?_⟩
    have hvol : (volume : Measure (Fin (m + 1) → ℝ)) = Measure.pi (fun _ => (volume : Measure ℝ)) := rfl
    change (∫ z : Fin (m + 1) → ℝ, ∏ j : Fin (m + 1), f j (z j) ∂volume) ≤ _
    rw [hvol, integral_fintype_prod_eq_prod]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi_eq : (∫ x : ℝ, f i x) = ∫ x : ℝ, |hk1_dx r x| := by
      congr 1; funext x; simp [f]
    have herase : ∏ j ∈ Finset.univ.erase i, ∫ x : ℝ, f j x = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      have hj_eq : (∫ x : ℝ, f j x) = ∫ x : ℝ, hk1 r x := by
        congr 1; funext x; simp [f, hne]
      rw [hj_eq]; exact integral_hk1_eq_one hr_pos
    rw [hi_eq, herase, mul_one]
    exact integral_abs_hk1_dx_le ha hr
  let B_dx : ℝ := a⁻¹ * (Real.sqrt (2 * Real.pi * a))⁻¹ * (1 + 4 * T) * Real.sqrt (4 * Real.pi * T)
  have hF_int : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
    constructor
    · refine ae_of_all _ fun r => ?_
      by_cases hr : r ∈ Set.Ioc a T
      · refine ((hint_slice r hr).1.mul_const Mρ).mono'
          ((hF_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
          (ae_of_all _ fun z => ?_)
        rw [Real.norm_eq_abs]; dsimp only [F]; rw [if_pos hr, abs_mul]
        exact mul_le_mul_of_nonneg_left (hρb _) (abs_nonneg _)
      · have h0 : (fun z : Fin (m + 1) → ℝ => F (z, r)) = 0 := by
          funext z; dsimp only [F]; rw [if_neg hr, zero_mul]; rfl
        rw [h0]; exact integrable_zero _ _ _
    · have hdom_r : Integrable ((Set.Ioc a T).indicator (fun _ : ℝ => B_dx * Mρ)) volume :=
        (integrableOn_const (by exact measure_Ioc_lt_top.ne : volume (Set.Ioc a T) ≠ ⊤)
          (C := B_dx * Mρ)).integrable_indicator measurableSet_Ioc
      have hF_norm_m : AEStronglyMeasurable (fun rv : ℝ × (Fin (m + 1) → ℝ) => ‖F (rv.2, rv.1)‖)
          (volume.prod volume) :=
        (hF_meas.comp measurable_swap).norm.aestronglyMeasurable
      refine hdom_r.mono' hF_norm_m.integral_prod_right' (ae_of_all _ fun r => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      by_cases hr : r ∈ Set.Ioc a T
      · rw [Set.indicator_of_mem hr]
        calc ∫ z : Fin (m + 1) → ℝ, ‖F (z, r)‖
            ≤ ∫ z : Fin (m + 1) → ℝ, |-(z i / r) * hkN (m + 1) r z| * Mρ := by
              refine integral_mono ?_ ((hint_slice r hr).1.mul_const Mρ) fun z => ?_
              · refine ((hint_slice r hr).1.mul_const Mρ).mono'
                  (hF_meas.comp (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable
                  (ae_of_all _ fun z => ?_)
                rw [norm_norm, Real.norm_eq_abs]; dsimp only [F]; rw [if_pos hr, abs_mul]
                exact mul_le_mul_of_nonneg_left (hρb _) (abs_nonneg _)
              · rw [Real.norm_eq_abs]; dsimp only [F]; rw [if_pos hr, abs_mul]
                exact mul_le_mul_of_nonneg_left (hρb _) (abs_nonneg _)
          _ = (∫ z : Fin (m + 1) → ℝ, |-(z i / r) * hkN (m + 1) r z|) * Mρ := integral_mul_const _ _
          _ ≤ B_dx * Mρ := mul_le_mul_of_nonneg_right (hint_slice r hr).2 (by positivity)
      · rw [Set.indicator_of_notMem hr]
        have h0 : (fun z : Fin (m + 1) → ℝ => ‖F (z, r)‖) = fun _ => 0 := by
          funext z; dsimp only [F]; rw [if_neg hr, zero_mul, norm_zero]
        rw [h0, integral_zero]
  have h1 : ∫ r in Set.Ioc a T, heatSemigroup r (hρ.dx i) q =
      ∫ r : ℝ, ∫ z : Fin (m + 1) → ℝ, F (z, r) := by
    rw [← integral_indicator measurableSet_Ioc]
    congr 1; funext r
    by_cases hr : r ∈ Set.Ioc a T
    · simp only [Set.indicator_of_mem hr, F, if_pos hr]
      have hr_pos : 0 < r := lt_trans ha hr.1
      unfold heatSemigroup
      rw [integral_hk1_dx_ibp hr_pos i hρ.cont hρ.supp (hρ.dx_cont i) (hρ.dx_supp i)
        (hρ.hasDeriv_x i) q]
      congr 1; funext z; rw [hk1_dx_mul_prod_eq]; rfl
    · rw [Set.indicator_of_notMem hr]
      have h0 : (fun z : Fin (m + 1) → ℝ => F (z, r)) = fun _ => 0 := by
        funext z; dsimp only [F]; rw [if_neg hr, zero_mul]
      rw [h0, integral_zero]
  rw [h1, ← integral_prod_symm F hF_int]
  change ∫ v : (Fin (m + 1) → ℝ) × ℝ, F v = _
  rw [← integral_sub_left_st F q]
  congr 1; funext p
  have hsub : q - (q - p) = p := sub_sub_cancel q p
  dsimp only [F]
  rw [hsub]
  by_cases hp : p ∈ tsupport ρ
  · have hp_ball := hρ_tsupp hp
    have hq2 : |q.2| ≤ 2 * δ₀ := by
      have hq_le : ‖q‖ ≤ 2 * δ₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hq
      calc |q.2| = ‖q.2‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖q‖ := norm_snd_le q
        _ ≤ 2 * δ₀ := hq_le
    have hp2 : |p.2| < δ₀ / 2 := by
      have hp_lt : ‖p‖ < δ₀ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hp_ball
      calc |p.2| = ‖p.2‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖p‖ := norm_snd_le p
        _ < δ₀ / 2 := hp_lt
    have hleT : (q - p).2 ≤ T := by
      change q.2 - p.2 ≤ 5 * δ₀
      linarith [(abs_le.mp hq2).2, (abs_lt.mp hp2).1]
    unfold Ki_a
    by_cases ha_lt : a < (q - p).2
    · rw [if_pos ⟨ha_lt, hleT⟩, if_pos ha_lt]
    · rw [if_neg (fun h => ha_lt h.1), if_neg ha_lt]
  · rw [image_eq_zero_of_notMem_tsupport hp]; simp

/-- Distributional parametrix identity: `coordF = paramG` a.e. on `Metric.ball 0 (δ₀ / 2)`. -/
lemma coordF_ae_eq_paramG {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (m + 1))} (hW : IsStdBrownian W P)
    {η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M)
    {ft : EuclideanSpace ℝ (Fin (m + 1)) × ℝ → ℝ} (hft : Continuous ft)
    (hbound : ∀ p, |ft p| ≤ M) :
    ∀ᵐ p ∂(volume : Measure ((Fin (m + 1) → ℝ) × ℝ)),
      p ∈ Metric.ball (0 : (Fin (m + 1) → ℝ) × ℝ) (cutoffRadius m η / 2) →
      coordF P W η M ft p = paramG η hη (coordF P W η M ft) p := by
  let δ₀ : ℝ := cutoffRadius m η
  have hδ₀ : 0 < δ₀ := cutoffRadius_pos m hη
  let T : ℝ := 5 * δ₀
  let u : (Fin (m + 1) → ℝ) × ℝ → ℝ := coordF P W η M ft
  let G : (Fin (m + 1) → ℝ) × ℝ → ℝ := paramG η hη u
  have hu_meas : Measurable u := measurable_coordF hW hM hft hbound
  have hu_bound : ∀ p, |u p| ≤ M := coordF_bound hM hbound
  let hχ := cutoffChi_hasHeatDerivs m η hη
  let B_in : Set ((Fin (m + 1) → ℝ) × ℝ) := Metric.ball (0 : (Fin (m + 1) → ℝ) × ℝ) (δ₀ / 2)
  let A : Set ((Fin (m + 1) → ℝ) × ℝ) :=
    Metric.closedBall (0 : (Fin (m + 1) → ℝ) × ℝ) (2 * δ₀) \
      Metric.ball (0 : (Fin (m + 1) → ℝ) × ℝ) δ₀
  have hG_contOn : ContinuousOn G B_in := fun p hp =>
    (differentiableAt_paramG hη hM hu_meas hu_bound hp).continuousAt.continuousWithinAt
  have hloc_u : LocallyIntegrableOn u B_in volume := by
    have hloc : LocallyIntegrable u volume := by
      rw [locallyIntegrable_iff]
      intro K hK
      refine (integrableOn_const hK.measure_lt_top.ne (C := M)).mono'
        hu_meas.aestronglyMeasurable (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hu_bound p)
    exact hloc.locallyIntegrableOn B_in
  have hloc_G : LocallyIntegrableOn G B_in volume :=
    hG_contOn.locallyIntegrableOn Metric.isOpen_ball.measurableSet
  suffices hae0 : ∀ᵐ p ∂(volume : Measure ((Fin (m + 1) → ℝ) × ℝ)), p ∈ B_in → u p - G p = 0 by
    filter_upwards [hae0] with p hp hp_in
    exact sub_eq_zero.mp (hp hp_in)
  refine Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc_u.sub hloc_G) ?_
  intro ρ hρ_smooth hρ_supp hρ_tsupp
  let hρ := hasHeatDerivs_of_contDiff hρ_smooth hρ_supp
  -- Define joint kernel `H_a(q, p)` and its `a = 0` limit `H_0(q, p)`
  let H_a : ℝ → (((Fin (m + 1) → ℝ) × ℝ) × ((Fin (m + 1) → ℝ) × ℝ)) → ℝ := fun a qp =>
    u qp.1 * (hχ.adj qp.1 * K0_a (m + 1) a (qp.1 - qp.2) +
      ∑ i : Fin (m + 1), hχ.dx i qp.1 * Ki_a (m + 1) a i (qp.1 - qp.2)) * ρ qp.2
  let H_0 : (((Fin (m + 1) → ℝ) × ℝ) × ((Fin (m + 1) → ℝ) × ℝ)) → ℝ := fun qp =>
    u qp.1 * (hχ.adj qp.1 * K0 (m + 1) (qp.1 - qp.2) +
      ∑ i : Fin (m + 1), hχ.dx i qp.1 * Ki (m + 1) i (qp.1 - qp.2)) * ρ qp.2
  let dom_q : ((Fin (m + 1) → ℝ) × ℝ) → ℝ := fun q =>
    M * (|hχ.adj q| * sepBound m 0 δ₀ + ∑ i : Fin (m + 1), |hχ.dx i q| * (3 * δ₀ * sepBound m 1 δ₀))
  have hdom_q_int : Integrable dom_q volume := by
    have h1 : Integrable (fun q => |hχ.adj q| * sepBound m 0 δ₀) volume :=
      (hχ.adj_cont.integrable_of_hasCompactSupport hχ.adj_supp).abs.mul_const _
    have h2 : Integrable (fun q => ∑ i : Fin (m + 1), |hχ.dx i q| * (3 * δ₀ * sepBound m 1 δ₀)) volume :=
      integrable_finsetSum _ fun i _ =>
        ((hχ.dx_cont i).integrable_of_hasCompactSupport (hχ.dx_supp i)).abs.mul_const _
    exact (h1.add h2).const_mul M
  have hρ_int : Integrable ρ volume := hρ.cont.integrable_of_hasCompactSupport hρ.supp
  let dom_qp : (((Fin (m + 1) → ℝ) × ℝ) × ((Fin (m + 1) → ℝ) × ℝ)) → ℝ := fun qp =>
    dom_q qp.1 * |ρ qp.2|
  have hdom_qp_int : Integrable dom_qp (volume.prod volume) := hdom_q_int.mul_prod hρ_int.abs
  have hH0_meas : Measurable H_0 := by
    have hm_sub : Measurable (fun qp : ((Fin (m + 1) → ℝ) × ℝ) × ((Fin (m + 1) → ℝ) × ℝ) => qp.1 - qp.2) :=
      (continuous_fst.sub continuous_snd).measurable
    exact ((hu_meas.comp measurable_fst).mul
      (((hχ.adj_cont.measurable.comp measurable_fst).mul ((measurable_K0 (m + 1)).comp hm_sub)).add
        (Finset.measurable_sum _ fun i _ =>
          ((hχ.dx_cont i).measurable.comp measurable_fst).mul
            ((measurable_Ki (m + 1) i).comp hm_sub)))).mul (hρ.cont.measurable.comp measurable_snd)
  have hHa_meas : ∀ a : ℝ, Measurable (H_a a) := fun a => by
    have hm_sub : Measurable (fun qp : ((Fin (m + 1) → ℝ) × ℝ) × ((Fin (m + 1) → ℝ) × ℝ) => qp.1 - qp.2) :=
      (continuous_fst.sub continuous_snd).measurable
    exact ((hu_meas.comp measurable_fst).mul
      (((hχ.adj_cont.measurable.comp measurable_fst).mul ((measurable_K0_a (m + 1) a).comp hm_sub)).add
        (Finset.measurable_sum _ fun i _ =>
          ((hχ.dx_cont i).measurable.comp measurable_fst).mul
            ((measurable_Ki_a (m + 1) a i).comp hm_sub)))).mul (hρ.cont.measurable.comp measurable_snd)
  have hH0_bound : ∀ qp, ‖H_0 qp‖ ≤ dom_qp qp := by
    intro ⟨q, p⟩
    rw [Real.norm_eq_abs]
    by_cases hqA : q ∈ A
    · by_cases hp : p ∈ tsupport ρ
      · obtain ⟨hv1, _, hsep⟩ := annulus_inner_sep hδ₀ hqA (hρ_tsupp hp)
        dsimp only [H_0, dom_qp, dom_q]
        rw [abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        refine mul_le_mul (hu_bound q) ?_ (abs_nonneg _) hM
        calc |hχ.adj q * K0 (m + 1) (q - p) + ∑ i, hχ.dx i q * Ki (m + 1) i (q - p)|
            ≤ |hχ.adj q * K0 (m + 1) (q - p)| + |∑ i, hχ.dx i q * Ki (m + 1) i (q - p)| :=
              abs_add_le _ _
          _ ≤ |hχ.adj q| * sepBound m 0 δ₀ + ∑ i, |hχ.dx i q| * (3 * δ₀ * sepBound m 1 δ₀) := by
              refine add_le_add ?_ ?_
              · rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (K0_sep_bound m hδ₀ hsep) (abs_nonneg _)
              · calc |∑ i, hχ.dx i q * Ki (m + 1) i (q - p)|
                    ≤ ∑ i, |hχ.dx i q * Ki (m + 1) i (q - p)| := Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ i, |hχ.dx i q| * (3 * δ₀ * sepBound m 1 δ₀) := by
                      refine Finset.sum_le_sum fun i _ => ?_
                      rw [abs_mul]
                      exact mul_le_mul_of_nonneg_left (Ki_sep_bound m i hδ₀ hv1 hsep) (abs_nonneg _)
      · dsimp only [H_0, dom_qp]; rw [show ρ p = 0 from image_eq_zero_of_notMem_tsupport hp]; simp
    · obtain ⟨hadj0, hdx0⟩ := cutoffChi_derivs_eq_zero_off_annulus m hη hqA
      simp [H_0, dom_qp, dom_q, hχ, hadj0, hdx0]
  have hHa_bound : ∀ a : ℝ, 0 < a → ∀ qp, ‖H_a a qp‖ ≤ dom_qp qp := by
    intro a ha ⟨q, p⟩
    rw [Real.norm_eq_abs]
    by_cases hqA : q ∈ A
    · by_cases hp : p ∈ tsupport ρ
      · obtain ⟨hv1, _, hsep⟩ := annulus_inner_sep hδ₀ hqA (hρ_tsupp hp)
        dsimp only [H_a, dom_qp, dom_q]
        rw [abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        refine mul_le_mul (hu_bound q) ?_ (abs_nonneg _) hM
        calc |hχ.adj q * K0_a (m + 1) a (q - p) + ∑ i, hχ.dx i q * Ki_a (m + 1) a i (q - p)|
            ≤ |hχ.adj q * K0_a (m + 1) a (q - p)| + |∑ i, hχ.dx i q * Ki_a (m + 1) a i (q - p)| :=
              abs_add_le _ _
          _ ≤ |hχ.adj q| * sepBound m 0 δ₀ + ∑ i, |hχ.dx i q| * (3 * δ₀ * sepBound m 1 δ₀) := by
              refine add_le_add ?_ ?_
              · rw [abs_mul]
                exact mul_le_mul_of_nonneg_left
                  ((K0_a_le_K0 (m + 1) ha (q - p)).trans (K0_sep_bound m hδ₀ hsep)) (abs_nonneg _)
              · calc |∑ i, hχ.dx i q * Ki_a (m + 1) a i (q - p)|
                    ≤ ∑ i, |hχ.dx i q * Ki_a (m + 1) a i (q - p)| := Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ i, |hχ.dx i q| * (3 * δ₀ * sepBound m 1 δ₀) := by
                      refine Finset.sum_le_sum fun i _ => ?_
                      rw [abs_mul]
                      exact mul_le_mul_of_nonneg_left
                        ((Ki_a_le_Ki (m + 1) ha i (q - p)).trans (Ki_sep_bound m i hδ₀ hv1 hsep))
                        (abs_nonneg _)
      · dsimp only [H_a, dom_qp]; rw [show ρ p = 0 from image_eq_zero_of_notMem_tsupport hp]; simp
    · obtain ⟨hadj0, hdx0⟩ := cutoffChi_derivs_eq_zero_off_annulus m hη hqA
      simp [H_a, dom_qp, dom_q, hχ, hadj0, hdx0]
  have hH0_int : Integrable H_0 (volume.prod volume) :=
    hdom_qp_int.mono' hH0_meas.aestronglyMeasurable (ae_of_all _ hH0_bound)
  -- For every `a ∈ Ioo 0 δ₀`, prove the exact identity `∫ q, u q * (χ q * P_a ρ q) = ∫ qp, H_a a qp`
  have hident : ∀ a : ℝ, a ∈ Set.Ioo 0 δ₀ →
      ∫ q : (Fin (m + 1) → ℝ) × ℝ, u q * (cutoffChi m η hη q * heatSemigroup a ρ q) =
      ∫ qp, H_a a qp ∂(volume.prod volume) := by
    intro a ⟨ha_pos, ha_lt⟩
    have haT : a ≤ T := by dsimp only [T]; linarith
    let ψ : (Fin (m + 1) → ℝ) × ℝ → ℝ := fun q => ∫ r in a..T, heatSemigroup r ρ q
    let ψ_t : (Fin (m + 1) → ℝ) × ℝ → ℝ := fun q => ∫ r in a..T, heatSemigroup r hρ.dt q
    let ψ_x : Fin (m + 1) → (Fin (m + 1) → ℝ) × ℝ → ℝ := fun i q =>
      ∫ r in a..T, heatSemigroup r (hρ.dx i) q
    let ψ_xx : Fin (m + 1) → (Fin (m + 1) → ℝ) × ℝ → ℝ := fun i q =>
      ∫ r in a..T, heatSemigroup r (hρ.dxx i) q
    let hφ := hasHeatDerivs_mul_left hχ ψ_t ψ_x ψ_xx
      (continuous_intervalIntegral_heatSemigroup ha_pos haT hρ.cont hρ.supp)
      (continuous_intervalIntegral_heatSemigroup ha_pos haT hρ.dt_cont hρ.dt_supp)
      (fun i => continuous_intervalIntegral_heatSemigroup ha_pos haT (hρ.dx_cont i) (hρ.dx_supp i))
      (fun i => continuous_intervalIntegral_heatSemigroup ha_pos haT (hρ.dxx_cont i) (hρ.dxx_supp i))
      (fun q => hasDerivAt_intervalIntegral_heatSemigroup_t ha_pos haT hρ.cont hρ.supp
        hρ.dt_cont hρ.dt_supp hρ.hasDeriv_t q)
      (fun i q => hasDerivAt_intervalIntegral_heatSemigroup_x ha_pos haT i hρ.cont hρ.supp
        (hρ.dx_cont i) (hρ.dx_supp i) (hρ.hasDeriv_x i) q)
      (fun i q => hasDerivAt_intervalIntegral_heatSemigroup_x ha_pos haT i
        (hρ.dx_cont i) (hρ.dx_supp i) (hρ.dxx_cont i) (hρ.dxx_supp i) (hρ.hasDeriv_xx i) q)
    have htsupp_φ : tsupport (fun q => cutoffChi m η hη q * ψ q) ⊆
        {p : (Fin (m + 1) → ℝ) × ℝ | coordStNorm p < η} :=
      (tsupport_mul_subset_left).trans
        ((tsupport_cutoffChi_subset m hη).trans (closedBall_two_cutoffRadius_subset_U m hη))
    have hweak := weak_backward_heat_eq hW hη hM hft hbound hφ htsupp_φ
    -- FTC: `-ψ_t q + (1/2) * ∑ i, ψ_xx i q = heatSemigroup T ρ q - heatSemigroup a ρ q`
    have hftc : ∀ q : (Fin (m + 1) → ℝ) × ℝ,
        -ψ_t q + (1 / 2) * ∑ i : Fin (m + 1), ψ_xx i q =
          heatSemigroup T ρ q - heatSemigroup a ρ q := by
      intro q
      have hint_g : ∀ {g : (Fin (m + 1) → ℝ) × ℝ → ℝ},
          Continuous g → HasCompactSupport g →
          IntervalIntegrable (fun r => heatSemigroup r g q) volume a T := by
        intro g hg hgs
        obtain ⟨Cg, hCg⟩ := hgs.exists_bound_of_continuous hg
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le haT]
        have hc : ContinuousOn (fun r => heatSemigroup r g q) (Set.Ioc a T) := fun r hr =>
          (continuousAt_heatSemigroup_r hg hgs (lt_trans ha_pos hr.1) q).continuousWithinAt
        refine (integrableOn_const (by exact measure_Ioc_lt_top.ne : volume (Set.Ioc a T) ≠ ⊤)
          (C := max Cg 0)).mono' (hc.aestronglyMeasurable measurableSet_Ioc) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [Real.norm_eq_abs]
        exact heatSemigroup_bound (lt_trans ha_pos hr.1) hg
          (fun p => (Real.norm_eq_abs _ ▸ hCg p).trans (le_max_left _ _)) q
      have hlin : -ψ_t q + (1 / 2) * ∑ i : Fin (m + 1), ψ_xx i q =
          ∫ r in a..T, heatSemigroup r hρ.adj q := by
        dsimp only [ψ_t, ψ_xx]
        have hneg_int : IntervalIntegrable (fun r => -heatSemigroup r hρ.dt q) volume a T :=
          (hint_g hρ.dt_cont hρ.dt_supp).neg
        have hsum_int : IntervalIntegrable (fun r => (1 / 2) * ∑ i : Fin (m + 1), heatSemigroup r (hρ.dxx i) q)
            volume a T := by
          simpa only [Finset.sum_apply] using
            (IntervalIntegrable.sum _ fun i _ => hint_g (hρ.dxx_cont i) (hρ.dxx_supp i)).const_mul (1 / 2)
        rw [← intervalIntegral.integral_neg,
          ← intervalIntegral.integral_finsetSum (fun i _ => hint_g (hρ.dxx_cont i) (hρ.dxx_supp i)),
          ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add hneg_int hsum_int]
        refine intervalIntegral.integral_congr fun r hr => ?_
        have hr_pos : 0 < r := lt_of_lt_of_le ha_pos (Set.uIcc_of_le haT ▸ hr).1
        unfold heatSemigroup HasHeatDerivs.adj
        have hint_z : ∀ {g : (Fin (m + 1) → ℝ) × ℝ → ℝ},
            Continuous g → HasCompactSupport g →
            Integrable (fun z : Fin (m + 1) → ℝ => hkN (m + 1) r z * g (q.1 - z, q.2 - r)) volume :=
          fun hg hgs => by
            obtain ⟨Cg, hCg⟩ := hgs.exists_bound_of_continuous hg
            refine ((integrable_hkN (m + 1) hr_pos).mul_const (max Cg 0)).mono'
              (((continuous_hkN_z (m + 1) r).mul
                (hg.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable)
              (ae_of_all _ fun z => ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkN_nonneg _ _ _)]
            exact mul_le_mul_of_nonneg_left
              ((Real.norm_eq_abs _ ▸ hCg _).trans (le_max_left _ _)) (hkN_nonneg _ _ _)
        have hz_neg : Integrable (fun z : Fin (m + 1) → ℝ =>
            -(hkN (m + 1) r z * hρ.dt (q.1 - z, q.2 - r))) volume :=
          (hint_z hρ.dt_cont hρ.dt_supp).neg
        rw [← integral_neg,
          ← integral_finsetSum _ (fun i _ => hint_z (hρ.dxx_cont i) (hρ.dxx_supp i)),
          ← integral_const_mul,
          ← integral_add hz_neg
            ((integrable_finsetSum _ fun i _ => hint_z (hρ.dxx_cont i) (hρ.dxx_supp i)).const_mul _)]
        congr 1; funext z
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      rw [hlin]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr => hasDerivAt_heatSemigroup hρ (lt_of_lt_of_le ha_pos (Set.uIcc_of_le haT ▸ hr).1) q)
        (hint_g hρ.adj_cont hρ.adj_supp)
    -- At `r = T = 5 * δ₀`, `heatSemigroup T ρ q = 0` for all `q ∈ closedBall 0 (2 * δ₀)`
    have hT0 : ∀ q ∈ Metric.closedBall (0 : (Fin (m + 1) → ℝ) × ℝ) (2 * δ₀),
        heatSemigroup T ρ q = 0 := by
      intro q hq
      have hq2 : |q.2| ≤ 2 * δ₀ := by
        have hq_le : ‖q‖ ≤ 2 * δ₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hq
        calc |q.2| = ‖q.2‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖q‖ := norm_snd_le q
          _ ≤ 2 * δ₀ := hq_le
      unfold heatSemigroup
      have hzero : ∀ z : Fin (m + 1) → ℝ, ρ (q.1 - z, q.2 - T) = 0 := fun z => by
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        have hp_lt : ‖(q.1 - z, q.2 - T)‖ < δ₀ / 2 := by
          simpa [Metric.mem_ball, dist_zero_right] using hρ_tsupp hmem
        have h2 : |q.2 - T| < δ₀ / 2 := by
          calc |q.2 - T| = ‖(q.1 - z, q.2 - T).2‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖(q.1 - z, q.2 - T)‖ := norm_snd_le _
            _ < δ₀ / 2 := hp_lt
        have hq_upper : q.2 ≤ 2 * δ₀ := (abs_le.mp hq2).2
        have hneg : q.2 - T ≤ -3 * δ₀ := by dsimp only [T]; linarith
        linarith [(abs_lt.mp h2).1]
      simp [hzero]
    -- Pointwise identity for `u q * hφ.adj q`
    have hpt_adj : ∀ q : (Fin (m + 1) → ℝ) × ℝ,
        u q * hφ.adj q =
          -(u q * (cutoffChi m η hη q * heatSemigroup a ρ q)) +
            ∫ p : (Fin (m + 1) → ℝ) × ℝ, H_a a (q, p) := by
      intro q
      rw [hasHeatDerivs_mul_left_adj, hftc q]
      by_cases hq_cb : q ∈ Metric.closedBall (0 : (Fin (m + 1) → ℝ) × ℝ) (2 * δ₀)
      · rw [hT0 q hq_cb, zero_sub]
        have hψ_eq : ψ q = ∫ p, K0_a (m + 1) a (q - p) * ρ p :=
          intervalIntegral_heatSemigroup_eq_K0 hδ₀ ha_pos haT hρ.cont hρ.supp hρ_tsupp hq_cb
        have hψx_eq : ∀ i : Fin (m + 1), ψ_x i q = ∫ p, Ki_a (m + 1) a i (q - p) * ρ p := fun i =>
          intervalIntegral_heatSemigroup_dx_eq_Ki hδ₀ ha_pos haT i hρ hρ_tsupp hq_cb
        have hrest : u q * (hχ.adj q * ψ q + ∑ i : Fin (m + 1), hχ.dx i q * ψ_x i q) =
            ∫ p : (Fin (m + 1) → ℝ) × ℝ, H_a a (q, p) := by
          by_cases hqA : q ∈ A
          · have hsub_meas : Measurable (fun p : (Fin (m + 1) → ℝ) × ℝ => q - p) :=
              (continuous_const.sub continuous_id).measurable
            have hint_K0 : Integrable (fun p => u q * (hχ.adj q * K0_a (m + 1) a (q - p)) * ρ p) volume := by
              refine (hρ_int.abs.const_mul (|u q| * (|hχ.adj q| * sepBound m 0 δ₀))).mono' ?_
                (ae_of_all _ fun p => ?_)
              · exact ((measurable_const.mul (measurable_const.mul
                  ((measurable_K0_a (m + 1) a).comp hsub_meas))).mul hρ.cont.measurable).aestronglyMeasurable
              · rw [Real.norm_eq_abs]
                by_cases hp : p ∈ tsupport ρ
                · obtain ⟨_, _, hsep⟩ := annulus_inner_sep hδ₀ hqA (hρ_tsupp hp)
                  rw [abs_mul, abs_mul, abs_mul]
                  have hk := (K0_a_le_K0 (m + 1) ha_pos (q - p)).trans (K0_sep_bound m hδ₀ hsep)
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left hk (abs_nonneg _)) (abs_nonneg _))
                    (abs_nonneg _)
                · rw [image_eq_zero_of_notMem_tsupport hp]; simp
            have hint_Ki : ∀ i : Fin (m + 1),
                Integrable (fun p => u q * (hχ.dx i q * Ki_a (m + 1) a i (q - p)) * ρ p) volume :=
              fun i => by
                refine (hρ_int.abs.const_mul (|u q| * (|hχ.dx i q| * (3 * δ₀ * sepBound m 1 δ₀)))).mono' ?_
                  (ae_of_all _ fun p => ?_)
                · exact ((measurable_const.mul (measurable_const.mul
                    ((measurable_Ki_a (m + 1) a i).comp hsub_meas))).mul hρ.cont.measurable).aestronglyMeasurable
                · rw [Real.norm_eq_abs]
                  by_cases hp : p ∈ tsupport ρ
                  · obtain ⟨hv1, _, hsep⟩ := annulus_inner_sep hδ₀ hqA (hρ_tsupp hp)
                    rw [abs_mul, abs_mul, abs_mul]
                    have hk := (Ki_a_le_Ki (m + 1) ha_pos i (q - p)).trans
                      (Ki_sep_bound m i hδ₀ hv1 hsep)
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left hk (abs_nonneg _)) (abs_nonneg _))
                      (abs_nonneg _)
                  · rw [image_eq_zero_of_notMem_tsupport hp]; simp
            rw [hψ_eq]
            simp_rw [hψx_eq, mul_add, Finset.mul_sum, ← integral_const_mul]
            rw [← integral_finsetSum _ (fun i _ => by
                simpa [mul_assoc] using hint_Ki i),
              ← integral_add (by simpa [mul_assoc] using hint_K0)
                (integrable_finsetSum _ fun i _ => by simpa [mul_assoc] using hint_Ki i)]
            congr 1; funext p
            dsimp only [H_a]
            rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun i _ => by ring
          · obtain ⟨hadj0, hdx0⟩ := cutoffChi_derivs_eq_zero_off_annulus m hη hqA
            simp [H_a, hχ, hadj0, hdx0]
        rw [← hrest]; ring
      · have hχ0 : cutoffChi m η hη q = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem => hq_cb (tsupport_cutoffChi_subset m hη hmem)
        have hqA : q ∉ A := fun h => hq_cb h.1
        obtain ⟨hadj0, hdx0⟩ := cutoffChi_derivs_eq_zero_off_annulus m hη hqA
        simp [H_a, hχ, hχ0, hadj0, hdx0]
    have hHa_int : Integrable (H_a a) (volume.prod volume) :=
      hdom_qp_int.mono' (hHa_meas a).aestronglyMeasurable (ae_of_all _ (hHa_bound a ha_pos))
    have hint_lhs : Integrable (fun q : (Fin (m + 1) → ℝ) × ℝ =>
        u q * (cutoffChi m η hη q * heatSemigroup a ρ q)) volume := by
      obtain ⟨Cχ, hCχ⟩ := hχ.supp.exists_bound_of_continuous hχ.cont
      refine ((integrable_heatSemigroup ha_pos hρ.cont hρ.supp).abs.const_mul
        (M * max Cχ 0)).mono'
        (hu_meas.aestronglyMeasurable.mul
          (hχ.cont.aestronglyMeasurable.mul
            (continuous_heatSemigroup ha_pos hρ.cont hρ.supp).aestronglyMeasurable))
        (ae_of_all _ fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |u q| * (|cutoffChi m η hη q| * |heatSemigroup a ρ q|)
          ≤ M * (max Cχ 0 * |heatSemigroup a ρ q|) :=
            mul_le_mul (hu_bound q)
              (mul_le_mul_of_nonneg_right
                ((Real.norm_eq_abs _ ▸ hCχ q).trans (le_max_left _ _)) (abs_nonneg _))
              (by positivity) hM
        _ = M * max Cχ 0 * |heatSemigroup a ρ q| := by ring
    have hint_rhs : Integrable (fun q : (Fin (m + 1) → ℝ) × ℝ =>
        ∫ p : (Fin (m + 1) → ℝ) × ℝ, H_a a (q, p)) volume :=
      hHa_int.integral_prod_left
    have hsum0 : -(∫ q, u q * (cutoffChi m η hη q * heatSemigroup a ρ q)) +
        ∫ q, ∫ p, H_a a (q, p) = 0 := by
      have hint_lhs_neg : Integrable (fun q => -(u q * (cutoffChi m η hη q * heatSemigroup a ρ q))) volume :=
        hint_lhs.neg
      rw [← integral_neg, ← integral_add hint_lhs_neg hint_rhs]
      have hweak' : ∫ q, u q * hφ.adj q = 0 := hweak
      simpa [hpt_adj] using hweak'
    have heq1 : ∫ q, u q * (cutoffChi m η hη q * heatSemigroup a ρ q) =
        ∫ q, ∫ p, H_a a (q, p) := by linarith
    rw [heq1, ← integral_prod (H_a a) hHa_int]
  -- Limit of LHS as `a → 0⁺`: `∫ q, ρ q * u q`
  have hlhs_tendsto : Tendsto (fun a : ℝ =>
      ∫ q : (Fin (m + 1) → ℝ) × ℝ, u q * (cutoffChi m η hη q * heatSemigroup a ρ q))
      (𝓝[>] 0) (𝓝 (∫ q : (Fin (m + 1) → ℝ) × ℝ, ρ q * u q)) := by
    obtain ⟨Cχ, hCχ⟩ := hχ.supp.exists_bound_of_continuous hχ.cont
    let Mχ : ℝ := max Cχ 0
    have hχρ : ∀ q, u q * (cutoffChi m η hη q * ρ q) = ρ q * u q := fun q => by
      by_cases hq : q ∈ tsupport ρ
      · have hq_b : q ∈ Metric.closedBall (0 : (Fin (m + 1) → ℝ) × ℝ) δ₀ := by
          have := Metric.ball_subset_closedBall (hρ_tsupp hq)
          exact Metric.closedBall_subset_closedBall (by linarith) this
        rw [cutoffChi_eq_one_on_ball m hη hq_b]; ring
      · rw [image_eq_zero_of_notMem_tsupport hq]; ring
    have ht0 : Tendsto (fun a : ℝ =>
        M * Mχ * ∫ q : (Fin (m + 1) → ℝ) × ℝ, |heatSemigroup a ρ q - ρ q|)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (heatSemigroup_tendsto_L1 hρ.cont hρ.supp).const_mul (M * Mχ)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht0
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    rw [Real.norm_eq_abs]
    have hint1 : Integrable (fun q => u q * (cutoffChi m η hη q * heatSemigroup a ρ q)) volume := by
      refine ((integrable_heatSemigroup ha hρ.cont hρ.supp).abs.const_mul (M * Mχ)).mono'
        (hu_meas.aestronglyMeasurable.mul
          (hχ.cont.aestronglyMeasurable.mul
            (continuous_heatSemigroup ha hρ.cont hρ.supp).aestronglyMeasurable))
        (ae_of_all _ fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |u q| * (|cutoffChi m η hη q| * |heatSemigroup a ρ q|)
          ≤ M * (Mχ * |heatSemigroup a ρ q|) :=
            mul_le_mul (hu_bound q)
              (mul_le_mul_of_nonneg_right
                ((Real.norm_eq_abs _ ▸ hCχ q).trans (le_max_left _ _)) (abs_nonneg _))
              (by positivity) hM
        _ = M * Mχ * |heatSemigroup a ρ q| := by ring
    have hint2 : Integrable (fun q => ρ q * u q) volume := by
      refine (hρ_int.abs.const_mul M).mono'
        (hρ.cont.aestronglyMeasurable.mul hu_meas.aestronglyMeasurable) (ae_of_all _ fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hu_bound q) (abs_nonneg _)
    rw [← integral_sub hint1 hint2]
    have hsub_eq : (fun q => u q * (cutoffChi m η hη q * heatSemigroup a ρ q) - ρ q * u q) =
        fun q => u q * (cutoffChi m η hη q * (heatSemigroup a ρ q - ρ q)) := by
      funext q; rw [← hχρ q]; ring
    rw [hsub_eq]
    have hint_diff : Integrable (fun q => u q * (cutoffChi m η hη q * (heatSemigroup a ρ q - ρ q))) volume := by
      rw [← hsub_eq]; exact hint1.sub hint2
    calc |∫ q, u q * (cutoffChi m η hη q * (heatSemigroup a ρ q - ρ q))|
        ≤ ∫ q, |u q * (cutoffChi m η hη q * (heatSemigroup a ρ q - ρ q))| := abs_integral_le_integral_abs
      _ ≤ ∫ q, M * Mχ * |heatSemigroup a ρ q - ρ q| := by
          refine integral_mono hint_diff.abs
            (((integrable_heatSemigroup ha hρ.cont hρ.supp).sub hρ_int).abs.const_mul (M * Mχ))
            fun q => ?_
          rw [abs_mul, abs_mul]
          calc |u q| * (|cutoffChi m η hη q| * |heatSemigroup a ρ q - ρ q|)
              ≤ M * (Mχ * |heatSemigroup a ρ q - ρ q|) :=
                mul_le_mul (hu_bound q)
                  (mul_le_mul_of_nonneg_right
                    ((Real.norm_eq_abs _ ▸ hCχ q).trans (le_max_left _ _)) (abs_nonneg _))
                  (by positivity) hM
            _ = M * Mχ * |heatSemigroup a ρ q - ρ q| := by ring
      _ = M * Mχ * ∫ q, |heatSemigroup a ρ q - ρ q| := integral_const_mul _ _
  -- Limit of RHS as `a → 0⁺`: `∫ qp, H_0 qp = ∫ p, ρ p * G p`
  have hrhs_tendsto : Tendsto (fun a : ℝ => ∫ qp, H_a a qp ∂(volume.prod volume))
      (𝓝[>] 0) (𝓝 (∫ qp, H_0 qp ∂(volume.prod volume))) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := dom_qp) ?_ ?_ hdom_qp_int ?_
    · exact Eventually.of_forall fun a => (hHa_meas a).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      exact ae_of_all _ (hHa_bound a ha)
    · refine ae_of_all _ fun ⟨q, p⟩ => ?_
      have hK0_t : Tendsto (fun a => K0_a (m + 1) a (q - p)) (𝓝[>] 0) (𝓝 (K0 (m + 1) (q - p))) := by
        by_cases hpos : 0 < (q - p).2
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hpos] with a ⟨_, ha_lt⟩
          unfold K0_a K0; rw [if_pos hpos, if_pos ha_lt]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
          have hnot : ¬ a < (q - p).2 := by linarith
          unfold K0_a K0; rw [if_neg hpos, if_neg hnot]
      have hKi_t : ∀ i : Fin (m + 1),
          Tendsto (fun a => Ki_a (m + 1) a i (q - p)) (𝓝[>] 0) (𝓝 (Ki (m + 1) i (q - p))) := fun i => by
        by_cases hpos : 0 < (q - p).2
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hpos] with a ⟨_, ha_lt⟩
          unfold Ki_a Ki; rw [if_pos hpos, if_pos ha_lt]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
          have hnot : ¬ a < (q - p).2 := by linarith
          unfold Ki_a Ki; rw [if_neg hpos, if_neg hnot]
      have hsum_t : Tendsto (fun a => ∑ i : Fin (m + 1), hχ.dx i q * Ki_a (m + 1) a i (q - p))
          (𝓝[>] 0) (𝓝 (∑ i : Fin (m + 1), hχ.dx i q * Ki (m + 1) i (q - p))) :=
        tendsto_finsetSum _ fun i _ => (hKi_t i).const_mul (hχ.dx i q)
      exact ((((hK0_t.const_mul (hχ.adj q)).add hsum_t).const_mul (u q)).mul_const (ρ p))
  have heq_lim : ∫ p : (Fin (m + 1) → ℝ) × ℝ, ρ p * u p = ∫ qp, H_0 qp ∂(volume.prod volume) := by
    have hev : (fun a : ℝ => ∫ q, u q * (cutoffChi m η hη q * heatSemigroup a ρ q)) =ᶠ[𝓝[>] 0]
        fun a => ∫ qp, H_a a qp ∂(volume.prod volume) := by
      filter_upwards [Ioo_mem_nhdsGT hδ₀] with a ha
      exact hident a ha
    exact tendsto_nhds_unique (hlhs_tendsto.congr' hev) hrhs_tendsto
  have hG_eq : ∫ qp, H_0 qp ∂(volume.prod volume) = ∫ p : (Fin (m + 1) → ℝ) × ℝ, ρ p * G p := by
    rw [integral_prod_symm H_0 hH0_int]
    congr 1; funext p
    dsimp only [H_0, G, paramG]
    rw [integral_mul_const, mul_comm]
  have hint_ρu : Integrable (fun p : (Fin (m + 1) → ℝ) × ℝ => ρ p * u p) volume := by
    refine (hρ_int.abs.const_mul M).mono'
      (hρ.cont.aestronglyMeasurable.mul hu_meas.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hu_bound p) (abs_nonneg _)
  have hint_ρG : Integrable (fun p : (Fin (m + 1) → ℝ) × ℝ => ρ p * G p) volume := by
    have hsw := hH0_int.integral_prod_right
    have heq_fn : (fun p : (Fin (m + 1) → ℝ) × ℝ => ∫ q, H_0 (q, p)) = fun p => ρ p * G p := by
      funext p; dsimp only [H_0, G, paramG]; rw [integral_mul_const, mul_comm]
    rw [← heq_fn]; exact hsw
  have hsub_eq : (fun p : (Fin (m + 1) → ℝ) × ℝ => ρ p • (u p - G p)) =
      fun p => ρ p * u p - ρ p * G p := by
    funext p; simp [smul_eq_mul, mul_sub]
  rw [hsub_eq, integral_sub hint_ρu hint_ρG, heq_lim, hG_eq, sub_self]


/-! ### Section 5: Upgrade from a.e. equality to pointwise equality and final theorem -/

lemma coordF_eq_paramG_on_ball {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (m + 1))} (hW : IsStdBrownian W P)
    {η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M)
    {ft : EuclideanSpace ℝ (Fin (m + 1)) × ℝ → ℝ} (hft : Continuous ft)
    (hbound : ∀ p, |ft p| ≤ M)
    {p₀ : (Fin (m + 1) → ℝ) × ℝ}
    (hp₀ : p₀ ∈ Metric.ball (0 : (Fin (m + 1) → ℝ) × ℝ) (cutoffRadius m η / 4)) :
    coordF P W η M ft p₀ = paramG η hη (coordF P W η M ft) p₀ := by
  let δ₀ : ℝ := cutoffRadius m η
  have hδ₀ : 0 < δ₀ := cutoffRadius_pos m hη
  let u : (Fin (m + 1) → ℝ) × ℝ → ℝ := coordF P W η M ft
  let G : (Fin (m + 1) → ℝ) × ℝ → ℝ := paramG η hη u
  have hu_meas : Measurable u := measurable_coordF hW hM hft hbound
  have hu_bound : ∀ p, |u p| ≤ M := coordF_bound hM hbound
  let B_in : Set ((Fin (m + 1) → ℝ) × ℝ) := Metric.ball (0 : (Fin (m + 1) → ℝ) × ℝ) (δ₀ / 2)
  have hp₀_in : p₀ ∈ B_in := Metric.ball_subset_ball (by linarith) hp₀
  have hp₀_st : coordStNorm p₀ < η := by
    have hcb : p₀ ∈ Metric.closedBall (0 : (Fin (m + 1) → ℝ) × ℝ) (2 * δ₀) :=
      Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hp₀)
    exact closedBall_two_cutoffRadius_subset_U m hη hcb
  let δ_m : ℝ := (η - coordStNorm p₀) / 3
  have hδm : 0 < δ_m := by positivity
  -- Fubini on the a.e. equality `u = G` on `B_in` shifted by `p₀`
  have hae0 := coordF_ae_eq_paramG hW hη hM hft hbound
  have hae_shift : ∀ᵐ v ∂((volume : Measure (Fin (m + 1) → ℝ)).prod (volume : Measure ℝ)),
      v + p₀ ∈ B_in → u (v + p₀) = G (v + p₀) :=
    (measurePreserving_add_right_st p₀).quasiMeasurePreserving.ae hae0
  have hae_swap : ∀ᵐ hz ∂((volume : Measure ℝ).prod (volume : Measure (Fin (m + 1) → ℝ))),
      (p₀.1 + hz.2, p₀.2 + hz.1) ∈ B_in → u (p₀.1 + hz.2, p₀.2 + hz.1) = G (p₀.1 + hz.2, p₀.2 + hz.1) := by
    have hsw := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Fin (m + 1) → ℝ)))).quasiMeasurePreserving.ae hae_shift
    filter_upwards [hsw] with ⟨h, z⟩ hhz
    have heq : (z, h) + p₀ = (p₀.1 + z, p₀.2 + h) := by
      ext i <;> [exact add_comm (z i) (p₀.1 i); exact add_comm h p₀.2]
    simpa [Prod.swap, heq] using hhz
  have hae_h : ∀ᵐ h ∂(volume : Measure ℝ),
      ∀ᵐ z ∂(volume : Measure (Fin (m + 1) → ℝ)),
        (p₀.1 + z, p₀.2 + h) ∈ B_in → u (p₀.1 + z, p₀.2 + h) = G (p₀.1 + z, p₀.2 + h) :=
    Measure.ae_ae_of_ae_prod hae_swap
  suffices hclose : ∀ ε : ℝ, 0 < ε → |u p₀ - G p₀| ≤ ε by
    by_contra hne
    have hpos : 0 < |u p₀ - G p₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
    linarith [hclose (|u p₀ - G p₀| / 2) (by positivity)]
  intro ε hε
  have hG_cont : ContinuousAt G p₀ :=
    (differentiableAt_paramG hη hM hu_meas hu_bound hp₀_in).continuousAt
  obtain ⟨ρ₁, hρ₁, hG_ball⟩ := Metric.continuousAt_iff.mp hG_cont (ε / 2) (by positivity)
  let ρ : ℝ := min ρ₁ (δ₀ / 4)
  have hρ : 0 < ρ := lt_min hρ₁ (by positivity)
  let C1 : ℝ := 2 * M * (((m + 1 : ℕ) : ℝ) * (512 / (δ_m / (((m + 1 : ℕ) : ℝ) + 1)) ^ 4))
  let C2 : ℝ := (M + |G p₀|) * (((m + 1 : ℕ) : ℝ) * (16 / ρ ^ 4))
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  let r : ℝ := min (min (ρ / 2) (δ_m / 2)) (min 1 (ε / (4 * (C1 + C2 + 1))))
  have hr : 0 < r := lt_min (lt_min (by positivity) (by positivity)) (lt_min zero_lt_one (by positivity))
  have hr_lt_ρ : r < ρ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hr_lt_δm : r < δ_m := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hr_le_one : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_le_eps : r ≤ ε / (4 * (C1 + C2 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hpos_vol : volume (Set.Ioo (0 : ℝ) r) ≠ 0 := by
    rw [Real.volume_Ioo]
    simp [ENNReal.ofReal_eq_zero, hr]
  have hex : ∃ h ∈ Set.Ioo (0 : ℝ) r,
      ∀ᵐ z ∂(volume : Measure (Fin (m + 1) → ℝ)),
        (p₀.1 + z, p₀.2 + h) ∈ B_in → u (p₀.1 + z, p₀.2 + h) = G (p₀.1 + z, p₀.2 + h) := by
    by_contra hnone
    have hsub : Set.Ioo (0 : ℝ) r ⊆ {h : ℝ | ¬ ∀ᵐ z ∂(volume : Measure (Fin (m + 1) → ℝ)),
        (p₀.1 + z, p₀.2 + h) ∈ B_in → u (p₀.1 + z, p₀.2 + h) = G (p₀.1 + z, p₀.2 + h)} :=
      fun h hh hgood => hnone ⟨h, hh, hgood⟩
    exact hpos_vol (measure_mono_null hsub hae_h)
  obtain ⟨h, ⟨hh_pos, hh_lt_r⟩, hae_z⟩ := hex
  have hh_sq_le : h ^ 2 ≤ r := by nlinarith [hr_le_one]
  let h_nn : ℝ≥0 := ⟨h, hh_pos.le⟩
  have hh_coe : (h_nn : ℝ) = h := rfl
  -- Part 1: Weak Markov bound at `(p₀, h)`
  have hp₀_wm : coordStNorm p₀ + δ_m + (h_nn : ℝ) < η := by
    rw [hh_coe]; dsimp only [δ_m] at hr_lt_δm ⊢; linarith [hp₀_st, hh_lt_r, hr_lt_δm]
  have hpart1 : |u p₀ - ∫ z : Fin (m + 1) → ℝ, gaussProdPDF (m + 1) h_nn z * u (p₀.1 + z, p₀.2 + h)| ≤
      ε / 4 := by
    have hwm := coordF_weak_markov_bound hW (η := η) hM hft hbound (h := h_nn) hh_pos hδm hp₀_wm
    calc |u p₀ - ∫ z : Fin (m + 1) → ℝ, gaussProdPDF (m + 1) h_nn z * u (p₀.1 + z, p₀.2 + h)|
        ≤ 2 * M * (((m + 1 : ℕ) : ℝ) * (512 * h ^ 2 / (δ_m / (((m + 1 : ℕ) : ℝ) + 1)) ^ 4)) := hwm
      _ = C1 * h ^ 2 := by simp only [C1]; ring
      _ ≤ C1 * r := mul_le_mul_of_nonneg_left hh_sq_le hC1
      _ ≤ (C1 + C2 + 1) * (ε / (4 * (C1 + C2 + 1))) :=
          mul_le_mul (by linarith) hr_le_eps hr.le (by positivity)
      _ = ε / 4 := by field_simp [show C1 + C2 + 1 ≠ 0 by positivity]
  -- Part 2: Compare Gaussian average of `u` with `G p₀`
  let S_out : Set (Fin (m + 1) → ℝ) := {z | ∃ i : Fin (m + 1), ρ ≤ |z i|}
  have hS_meas : MeasurableSet S_out := by
    have heq : S_out = ⋃ i : Fin (m + 1), {z : Fin (m + 1) → ℝ | ρ ≤ |z i|} := by ext z; simp [S_out]
    rw [heq]
    exact MeasurableSet.iUnion fun i =>
      measurableSet_le measurable_const ((measurable_pi_apply i).abs)
  have hgauss_eq : ∀ z : Fin (m + 1) → ℝ, gaussProdPDF (m + 1) h_nn z = hkN (m + 1) h z := fun z =>
    (hkN_eq_gaussProdPDF (m + 1) h_nn z).symm
  have hgauss_nn : ∀ z : Fin (m + 1) → ℝ, 0 ≤ gaussProdPDF (m + 1) h_nn z := fun z => by
    rw [hgauss_eq]; exact hkN_nonneg (m + 1) h z
  have hgauss_int : Integrable (gaussProdPDF (m + 1) h_nn) volume := by
    have heq : gaussProdPDF (m + 1) h_nn = hkN (m + 1) h := funext hgauss_eq
    rw [heq]; exact integrable_hkN (m + 1) hh_pos
  have hgauss_one : ∫ z : Fin (m + 1) → ℝ, gaussProdPDF (m + 1) h_nn z = 1 := by
    simp_rw [hgauss_eq]; exact integral_hkN_eq_one (m + 1) hh_pos
  have hint_gu : Integrable (fun z : Fin (m + 1) → ℝ =>
      gaussProdPDF (m + 1) h_nn z * u (p₀.1 + z, p₀.2 + h)) volume := by
    refine (hgauss_int.mul_const M).mono' ?_ (ae_of_all _ fun z => ?_)
    · have hm1 : Measurable (gaussProdPDF (m + 1) h_nn) := by
        have heq : gaussProdPDF (m + 1) h_nn = hkN (m + 1) h := funext hgauss_eq
        rw [heq]; exact (continuous_hkN_z (m + 1) h).measurable
      have hm2 : Measurable (fun z : Fin (m + 1) → ℝ => u (p₀.1 + z, p₀.2 + h)) :=
        hu_meas.comp ((measurable_const.add measurable_id).prodMk measurable_const)
      exact (hm1.mul hm2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hgauss_nn z)]
      exact mul_le_mul_of_nonneg_left (hu_bound _) (hgauss_nn z)
  have hint_gG : Integrable (fun z : Fin (m + 1) → ℝ => gaussProdPDF (m + 1) h_nn z * G p₀) volume :=
    hgauss_int.mul_const (G p₀)
  have hpart2 : |(∫ z : Fin (m + 1) → ℝ, gaussProdPDF (m + 1) h_nn z * u (p₀.1 + z, p₀.2 + h)) - G p₀| ≤
      ε / 2 + ε / 4 := by
    have hGp0 : G p₀ = ∫ z : Fin (m + 1) → ℝ, gaussProdPDF (m + 1) h_nn z * G p₀ := by
      rw [integral_mul_const, hgauss_one, one_mul]
    rw [hGp0, ← integral_sub hint_gu hint_gG]
    have hsub_eq : (fun z : Fin (m + 1) → ℝ =>
        gaussProdPDF (m + 1) h_nn z * u (p₀.1 + z, p₀.2 + h) - gaussProdPDF (m + 1) h_nn z * G p₀) =
        fun z => gaussProdPDF (m + 1) h_nn z * (u (p₀.1 + z, p₀.2 + h) - G p₀) := by
      funext z; ring
    rw [hsub_eq]
    have hint_diff : Integrable (fun z : Fin (m + 1) → ℝ =>
        gaussProdPDF (m + 1) h_nn z * (u (p₀.1 + z, p₀.2 + h) - G p₀)) volume := by
      rw [← hsub_eq]; exact hint_gu.sub hint_gG
    have hint_dom : Integrable (fun z : Fin (m + 1) → ℝ =>
        gaussProdPDF (m + 1) h_nn z * (ε / 2) +
          S_out.indicator (fun z => gaussProdPDF (m + 1) h_nn z * (M + |G p₀|)) z) volume :=
      (hgauss_int.mul_const (ε / 2)).add
        ((hgauss_int.mul_const (M + |G p₀|)).indicator hS_meas)
    have hae_le : ∀ᵐ z ∂(volume : Measure (Fin (m + 1) → ℝ)),
        |gaussProdPDF (m + 1) h_nn z * (u (p₀.1 + z, p₀.2 + h) - G p₀)| ≤
          gaussProdPDF (m + 1) h_nn z * (ε / 2) +
            S_out.indicator (fun z => gaussProdPDF (m + 1) h_nn z * (M + |G p₀|)) z := by
      filter_upwards [hae_z] with z hz
      rw [abs_mul, abs_of_nonneg (hgauss_nn z)]
      by_cases hzS : z ∈ S_out
      · rw [Set.indicator_of_mem hzS]
        have hub : |u (p₀.1 + z, p₀.2 + h) - G p₀| ≤ M + |G p₀| := by
          calc |u (p₀.1 + z, p₀.2 + h) - G p₀|
              ≤ |u (p₀.1 + z, p₀.2 + h)| + |G p₀| := abs_sub _ _
            _ ≤ M + |G p₀| := add_le_add (hu_bound _) le_rfl
        have hnn1 : 0 ≤ gaussProdPDF (m + 1) h_nn z * (ε / 2) :=
          mul_nonneg (hgauss_nn z) (by positivity)
        have hle2 : gaussProdPDF (m + 1) h_nn z * |u (p₀.1 + z, p₀.2 + h) - G p₀| ≤
            gaussProdPDF (m + 1) h_nn z * (M + |G p₀|) :=
          mul_le_mul_of_nonneg_left hub (hgauss_nn z)
        linarith
      · rw [Set.indicator_of_notMem hzS, add_zero]
        have hzi : ∀ i : Fin (m + 1), |z i| < ρ := by
          intro i; by_contra hge; push Not at hge; exact hzS ⟨i, hge⟩
        have hdist : dist (p₀.1 + z, p₀.2 + h) p₀ < ρ := by
          rw [dist_eq_norm]
          have hsub_pt : (p₀.1 + z, p₀.2 + h) - p₀ = (z, h) := by
            ext i <;> [exact add_sub_cancel_left (p₀.1 i) (z i); exact add_sub_cancel_left p₀.2 h]
          rw [hsub_pt, Prod.norm_def, max_lt_iff]
          constructor
          · exact (pi_norm_lt_iff hρ).mpr fun i => by simpa [Real.norm_eq_abs] using hzi i
          · rw [Real.norm_eq_abs, abs_of_pos hh_pos]; exact lt_trans hh_lt_r hr_lt_ρ
        have hmem_Bin : (p₀.1 + z, p₀.2 + h) ∈ B_in := by
          rw [Metric.mem_ball]
          have hp₀_norm : dist p₀ 0 < δ₀ / 4 := Metric.mem_ball.mp hp₀
          have hρ_le : ρ ≤ δ₀ / 4 := min_le_right _ _
          calc dist (p₀.1 + z, p₀.2 + h) 0
              ≤ dist (p₀.1 + z, p₀.2 + h) p₀ + dist p₀ 0 := dist_triangle _ _ _
            _ < ρ + δ₀ / 4 := add_lt_add hdist hp₀_norm
            _ ≤ δ₀ / 2 := by linarith
        rw [hz hmem_Bin]
        have hG_lt : |G (p₀.1 + z, p₀.2 + h) - G p₀| < ε / 2 := by
          have := hG_ball (lt_of_lt_of_le hdist (min_le_left _ _))
          simpa [Real.dist_eq] using this
        exact mul_le_mul_of_nonneg_left hG_lt.le (hgauss_nn z)
    calc |∫ z : Fin (m + 1) → ℝ, gaussProdPDF (m + 1) h_nn z * (u (p₀.1 + z, p₀.2 + h) - G p₀)|
        ≤ ∫ z : Fin (m + 1) → ℝ, |gaussProdPDF (m + 1) h_nn z * (u (p₀.1 + z, p₀.2 + h) - G p₀)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z : Fin (m + 1) → ℝ,
            (gaussProdPDF (m + 1) h_nn z * (ε / 2) +
              S_out.indicator (fun z => gaussProdPDF (m + 1) h_nn z * (M + |G p₀|)) z) :=
          integral_mono_ae hint_diff.abs hint_dom hae_le
      _ = (∫ z : Fin (m + 1) → ℝ, gaussProdPDF (m + 1) h_nn z * (ε / 2)) +
            ∫ z : Fin (m + 1) → ℝ,
              S_out.indicator (fun z => gaussProdPDF (m + 1) h_nn z * (M + |G p₀|)) z :=
          integral_add (hgauss_int.mul_const (ε / 2))
            ((hgauss_int.mul_const (M + |G p₀|)).indicator hS_meas)
      _ = ε / 2 + (M + |G p₀|) * ∫ z in S_out, gaussProdPDF (m + 1) h_nn z ∂volume := by
          rw [integral_mul_const, hgauss_one, one_mul, integral_indicator hS_meas,
            integral_mul_const, mul_comm (M + |G p₀|)]
      _ ≤ ε / 2 + (M + |G p₀|) * (((m + 1 : ℕ) : ℝ) * (16 * h ^ 2 / ρ ^ 4)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (gaussProdPDF_tail_bound (m + 1) (h := h_nn) hh_pos hρ) (by positivity))
      _ = ε / 2 + C2 * h ^ 2 := by simp only [C2]; ring
      _ ≤ ε / 2 + C2 * r := add_le_add le_rfl (mul_le_mul_of_nonneg_left hh_sq_le hC2)
      _ ≤ ε / 2 + (C1 + C2 + 1) * (ε / (4 * (C1 + C2 + 1))) :=
          add_le_add le_rfl (mul_le_mul (by linarith) hr_le_eps hr.le (by positivity))
      _ = ε / 2 + ε / 4 := by field_simp [show C1 + C2 + 1 ≠ 0 by positivity]
  calc |u p₀ - G p₀|
      = |(u p₀ - ∫ z, gaussProdPDF (m + 1) h_nn z * u (p₀.1 + z, p₀.2 + h)) +
          ((∫ z, gaussProdPDF (m + 1) h_nn z * u (p₀.1 + z, p₀.2 + h)) - G p₀)| := by ring_nf
    _ ≤ |u p₀ - ∫ z, gaussProdPDF (m + 1) h_nn z * u (p₀.1 + z, p₀.2 + h)| +
          |(∫ z, gaussProdPDF (m + 1) h_nn z * u (p₀.1 + z, p₀.2 + h)) - G p₀| := abs_add_le _ _
    _ ≤ ε / 4 + (ε / 2 + ε / 4) := add_le_add hpart1 hpart2
    _ = ε := by ring

lemma differentiableAt_F_origin_succ {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (m + 1))} (hW : IsStdBrownian W P)
    {η : ℝ} (hη : 0 < η)
    {f : EuclideanSpace ℝ (Fin (m + 1)) × ℝ → ℝ}
    (hf : ContinuousOn f {p | stNorm p = η}) :
    DifferentiableAt ℝ (F P W 0 0 η f) (0, 0) := by
  obtain ⟨ft, M, hft, hM, hbound, hext⟩ := exists_cont_bounded_ext hη hf
  let δ₀ : ℝ := cutoffRadius m η
  have hδ₀ : 0 < δ₀ := cutoffRadius_pos m hη
  have hG_diff : DifferentiableAt ℝ (paramG η hη (coordF P W η M ft)) (0, 0) :=
    differentiableAt_paramG hη hM (measurable_coordF hW hM hft hbound)
      (coordF_bound hM hbound) (Metric.mem_ball_self (by positivity))
  have hcoord_ev : coordF P W η M ft =ᶠ[𝓝 ((0 : Fin (m + 1) → ℝ), (0 : ℝ))]
      paramG η hη (coordF P W η M ft) := by
    filter_upwards [Metric.ball_mem_nhds (0 : (Fin (m + 1) → ℝ) × ℝ) (by positivity : 0 < δ₀ / 4)]
      with p hp
    exact coordF_eq_paramG_on_ball hW hη hM hft hbound hp
  have hcoord_diff : DifferentiableAt ℝ (coordF P W η M ft) (0, 0) :=
    hG_diff.congr_of_eventuallyEq hcoord_ev
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)
  let L : (EuclideanSpace ℝ (Fin (m + 1)) × ℝ) →L[ℝ] ((Fin (m + 1) → ℝ) × ℝ) :=
    (e.toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ)).prod
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ)
  have hL0 : L (0, 0) = (0, 0) := map_zero L
  have hcomp_diff : DifferentiableAt ℝ (fun p => coordF P W η M ft (L p)) (0, 0) :=
    DifferentiableAt.comp (g := coordF P W η M ft) (f := L) (0, 0)
      (by rw [hL0]; exact hcoord_diff) L.differentiableAt
  have hF_ev : F P W 0 0 η f =ᶠ[𝓝 ((0 : EuclideanSpace ℝ (Fin (m + 1))), (0 : ℝ))]
      fun p => coordF P W η M ft (L p) := by
    have hopen : IsOpen {p : EuclideanSpace ℝ (Fin (m + 1)) × ℝ | stNorm p < η} :=
      isOpen_lt continuous_stNorm continuous_const
    have h0_mem : ((0 : EuclideanSpace ℝ (Fin (m + 1))), (0 : ℝ)) ∈
        {p : EuclideanSpace ℝ (Fin (m + 1)) × ℝ | stNorm p < η} := by
      show stNorm (0, 0) < η
      unfold stNorm
      simpa using hη
    filter_upwards [hopen.mem_nhds h0_mem] with p hp
    have hto : toEucl (L p).1 = p.1 := rfl
    have hst : coordStNorm (L p) < η := by
      unfold coordStNorm; rw [hto]; exact hp
    have heq := coordF_eq_F_on_U hW hη hft hbound hext hst
    rw [hto] at heq
    exact heq.symm
  exact hcomp_diff.congr_of_eventuallyEq hF_ev

lemma differentiableAt_F_main (n : ℕ) (xbar : EuclideanSpace ℝ (Fin n)) (tbar η : ℝ)
    (hη : 0 < η) (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (hf : ContinuousOn f
      {p : EuclideanSpace ℝ (Fin n) × ℝ |
        Real.sqrt (‖p.1 - xbar‖ ^ 2 + (p.2 - tbar) ^ 2) = η})
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (hW : IsStdBrownian W P) :
    DifferentiableAt ℝ (F P W xbar tbar η f) (xbar, tbar) := by
  let f0 : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q => f (q.1 + xbar, q.2 + tbar)
  have hf0 : ContinuousOn f0 {q : EuclideanSpace ℝ (Fin n) × ℝ | stNorm q = η} := by
    have hmap : Continuous (fun q : EuclideanSpace ℝ (Fin n) × ℝ => (q.1 + xbar, q.2 + tbar)) :=
      (continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)
    refine hf.comp hmap.continuousOn fun q hq => ?_
    change Real.sqrt (‖(q.1 + xbar) - xbar‖ ^ 2 + ((q.2 + tbar) - tbar) ^ 2) = η
    rw [add_sub_cancel_right, add_sub_cancel_right]
    exact hq
  have hdiff0 : DifferentiableAt ℝ (F P W 0 0 η f0) (0, 0) := by
    cases n with
    | zero => exact differentiableAt_zero_case P W η hη f0
    | succ m => exact differentiableAt_F_origin_succ hW hη hf0
  have hshift_eq : F P W xbar tbar η f =
      fun p => F P W 0 0 η f0 (p.1 - xbar, p.2 - tbar) := by
    funext p; exact F_shift_origin P W xbar tbar η f p
  rw [hshift_eq]
  have hsub_diff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ => (p.1 - xbar, p.2 - tbar)) (xbar, tbar) :=
    (differentiableAt_fst.sub (differentiableAt_const xbar)).prodMk
      (differentiableAt_snd.sub (differentiableAt_const tbar))
  have hsub_val : ((xbar, tbar).1 - xbar, (xbar, tbar).2 - tbar) =
      ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) := by simp
  exact DifferentiableAt.comp (g := F P W 0 0 η f0)
    (f := fun p : EuclideanSpace ℝ (Fin n) × ℝ => (p.1 - xbar, p.2 - tbar))
    (xbar, tbar) (by rw [hsub_val]; exact hdiff0) hsub_diff

end OMA_mo_111088_Proof

theorem OMA.solution : type_of% @OMA.S_mo_111088.main :=
  fun n xbar tbar η hη f hf _Ω _ P _ W hW =>
    OMA_mo_111088_Proof.differentiableAt_F_main n xbar tbar η hη f hf P W hW
