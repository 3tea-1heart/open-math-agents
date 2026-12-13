import OMAReductions.R_InscribedSquare_inscribed_rectangle_problem_R1
import Mathlib

/-!
# A finite distortion test for prescribed rectangles

Positive area gives all aspect ratios directly by translation continuity.
For a null trace the two inputs are parametric polynomial approximation
and a metric inequality for regular polynomial loops. At each accuracy the
inequality uses only finitely many scales of a two-sided continuity modulus.
It asks for upper bounds on three sides and lower bounds on two diagonals,
without any vector equations. The sum of the five limiting slacks is the
negative squared norm of the difference of the diagonal endpoint sums, so all five are forced to vanish.
-/

namespace OMA.R_InscribedSquare_inscribed_rectangle_problem_R1_H2_R2

open Filter MeasureTheory Set Topology InscribedSquare
open scoped EuclideanGeometry ENNReal Pointwise

private noncomputable def stepSize (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)

private lemma step_pos (i : ℕ) : 0 < stepSize i := by
  unfold stepSize
  positivity

private lemma finite_control {γ : Circle → ℝ²} (hγ : IsEmbedding γ)
    {f : ℕ → Circle → ℝ²} (hf : TendstoUniformly f γ atTop) :
    ∃ m : ℕ → ℕ, ∀ N : ℕ, ∀ᶠ n in atTop, ∀ i ≤ N, ∀ x y : Circle,
      (dist x y ≤ stepSize (m i) → dist (f n x) (f n y) ≤ stepSize i) ∧
      (dist (f n x) (f n y) ≤ stepSize (m i) → dist x y ≤ stepSize i) := by
  let e := hγ.toHomeomorph
  let : CompactSpace (range γ) := isCompact_iff_compactSpace.mp
    (isCompact_range hγ.continuous)
  have fw : UniformContinuous γ := uniformContinuousOn_univ.mp
    (isCompact_univ.uniformContinuousOn_of_continuous hγ.continuous.continuousOn)
  have bw : UniformContinuous e.symm := uniformContinuousOn_univ.mp
    (isCompact_univ.uniformContinuousOn_of_continuous e.symm.continuous.continuousOn)
  have single (i : ℕ) : ∃ j : ℕ, ∀ᶠ n in atTop, ∀ x y : Circle,
      (dist x y ≤ stepSize j → dist (f n x) (f n y) ≤ stepSize i) ∧
      (dist (f n x) (f n y) ≤ stepSize j → dist x y ≤ stepSize i) := by
    have hi := step_pos i
    obtain ⟨a, ha, h₁⟩ := Metric.uniformContinuous_iff.mp fw _ (half_pos hi)
    obtain ⟨b, hb, h₂⟩ := Metric.uniformContinuous_iff.mp bw _ hi
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (lt_min ha (half_pos hb))
    change stepSize j < _ at hj
    refine ⟨j, ?_⟩
    filter_upwards [Metric.tendstoUniformly_iff.mp hf (min (stepSize i) b / 4)
      (by positivity)] with n hn
    intro x y
    have hx := hn x
    have hy := hn y
    constructor
    · intro h
      have he := h₁ (h.trans_lt (lt_min_iff.mp hj).1)
      rw [dist_comm] at hx hy
      linarith [dist_triangle4_right (f n x) (f n y) (γ x) (γ y), min_le_left (stepSize i) b]
    · intro h
      have he : dist (e x) (e y) < b := by
        change dist (γ x) (γ y) < b
        linarith [dist_triangle4_right (γ x) (γ y) (f n x) (f n y),
          min_le_right (stepSize i) b, (lt_min_iff.mp hj).2]
      simpa using (h₂ he).le
  choose m hm using single
  refine ⟨m, fun N => ?_⟩
  exact (eventually_all_finite (finite_Iic N)).mpr fun i _ => hm i

private lemma rigidity (a b c d : ℝ²) (r : ℝ) (hr : 0 < r)
    (h : 0 < dist b c ^ 2)
    (h₁ : dist a b ^ 2 ≤ r^2 * dist b c ^ 2)
    (h₂ : dist c d ^ 2 ≤ r^2 * dist b c ^ 2)
    (h₃ : dist d a ^ 2 ≤ dist b c ^ 2)
    (h₄ : (1 + r^2) * dist b c ^ 2 ≤ dist a c ^ 2)
    (h₅ : (1 + r^2) * dist b c ^ 2 ≤ dist b d ^ 2) :
    IsRectangle a b c d r := by
  have defect : dist (a + c) (b + d) ^ 2 + dist a c ^ 2 + dist b d ^ 2 =
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs, PiLp.add_apply]
    ring
  have nn := sq_nonneg (dist (a + c) (b + d))
  have hm : dist (a + c) (b + d) ^ 2 = 0 := by linarith
  have hd : dist a c ^ 2 = dist b d ^ 2 := by linarith
  have hs : dist a b ^ 2 = (r * dist b c) ^ 2 := by rw [mul_pow]; linarith
  have hs' := (sq_eq_sq₀ dist_nonneg (mul_nonneg hr.le dist_nonneg)).mp hs
  have hbc : 0 < dist b c := by nlinarith [dist_nonneg (x := b) (y := c)]
  refine ⟨dist_eq_zero.mp (sq_eq_zero_iff.mp hm), (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hd,
    dist_pos.mp (hs'.symm ▸ mul_pos hr hbc), dist_pos.mp hbc, (div_eq_iff hbc.ne').mpr hs'⟩

/-- A point outside the three translation losses supplies all four corners. -/
private lemma overlap {K : Set ℝ²} (hc : IsCompact K) (hp : 0 < volume K)
    (u v : ℝ²) : ∃ h : ℝ, 0 < h ∧ ∃ a ∈ K,
      a - h • u ∈ K ∧ a - h • u - h • v ∈ K ∧ a - h • v ∈ K := by
  let t := (volume K).toReal / 4
  have hM := ENNReal.toReal_pos hp.ne' hc.measure_lt_top.ne
  have ht : 0 < t := by unfold t; positivity
  let ε := ENNReal.ofReal t
  have hε : ε ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  have budget : ε + ε + ε < volume K := by
    unfold ε
    rw [← ENNReal.ofReal_add ht.le ht.le, ← ENNReal.ofReal_add (by positivity) ht.le]
    exact (ENNReal.ofReal_lt_ofReal_iff hM |>.mpr (by unfold t; linarith)).trans_le
      (ENNReal.ofReal_toReal hc.measure_lt_top.ne).le
  have small (w : ℝ²) : ∀ᶠ h : ℝ in 𝓝[>] 0, volume (K \ ((h • w) +ᵥ K)) < ε := by
    have hh : Tendsto (fun h : ℝ => -(h • w)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun h : ℝ => -(h • w)) := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) (hcont.tendsto 0)
    filter_upwards [hh.eventually
      (eventually_nhds_zero_measure_vadd_sdiff_lt (μ := volume) hc hc.isClosed hε)] with h hh'
    rw [← measure_vadd (μ := volume) (-(h • w)) (K \ ((h • w) +ᵥ K)),
      Set.vadd_set_sdiff, neg_vadd_vadd]
    exact hh'
  obtain ⟨h, hh, hu, hv, huv⟩ := ((show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from
    self_mem_nhdsWithin).and ((small u).and ((small v).and (small (u + v))))).exists
  let A (w : ℝ²) := K \ ((h • w) +ᵥ K)
  have miss : ¬ K ⊆ (A u ∪ A v) ∪ A (u + v) := by
    intro hsub
    have bound : volume ((A u ∪ A v) ∪ A (u + v)) ≤ ε + ε + ε :=
      (measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add hu.le hv.le)) huv.le)
    exact budget.not_ge ((measure_mono hsub).trans bound)
  obtain ⟨a, ha, ha'⟩ := Set.not_subset.mp miss
  have sub (w : ℝ²) (hnot : a ∉ A w) : a - h • w ∈ K := by
    have mem : a ∈ (h • w) +ᵥ K := by
      by_contra hbad
      exact hnot ⟨ha, hbad⟩
    obtain ⟨b, hb, rfl⟩ := mem
    simpa [vadd_eq_add] using hb
  refine ⟨h, hh, a, ha, sub u (fun H => ha' (.inl (.inl H))), ?_,
    sub v (fun H => ha' (.inl (.inr H)))⟩
  rw [sub_sub]
  simpa only [smul_add] using sub (u + v) (fun H => ha' (.inr H))

private lemma fat_trace {γ : Circle → ℝ²} (hc : Continuous γ)
    (hp : 0 < volume (range γ)) {r : ℝ} (hr : 0 < r) :
    ∃ a b c d : Circle, IsRectangle (γ a) (γ b) (γ c) (γ d) r := by
  obtain ⟨h, hh, p, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hcc⟩, ⟨d, hd⟩⟩ :=
    overlap (isCompact_range hc) hp !₂[r, 0] !₂[(0 : ℝ), 1]
  refine ⟨a, b, c, d, ?_⟩
  rw [ha, hb, hcc, hd]
  apply rigidity _ _ _ _ _ hr
  all_goals
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    norm_num
    <;> nlinarith [sq_pos_of_pos hh]

/-- Uniform approximation of a null Jordan trace, with its parametrization,
by rational polynomial loops having a positive lower chord bound.
The bound may tend to zero along the approximating sequence. -/
def H1 : Prop :=
  ∀ γ : Circle → ℝ², IsEmbedding γ → γ 1 = 0 → dist (γ 1) (γ (-1)) = 1 →
    volume (range γ) = 0 →
    ∃ P : ℕ → Fin 2 → MvPolynomial (Fin 2) ℚ,
      let f (n : ℕ) (z : Circle) : ℝ² := WithLp.toLp 2 (fun i : Fin 2 =>
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![(z : ℂ).re, (z : ℂ).im] (P n i))
      TendstoUniformly f γ atTop ∧
        ∀ n, ∃ c : ℝ, 0 < c ∧ ∀ x y : Circle, c * dist x y ≤ dist (f n x) (f n y)

/-- For a fixed modulus and bounded rational ratios, the short side must
stay above a common threshold. The number of scales tested may depend
on the tolerance. For fixed indices and polynomial this is a system of
real algebraic inequalities on unit circles. -/
def H2 : Prop :=
  ∀ (m : ℕ → ℕ) (B : ℚ), 1 ≤ B →
    ∃ K : ℕ, ∀ k : ℕ, ∃ N : ℕ, ∀ P : Fin 2 → MvPolynomial (Fin 2) ℚ,
      let f (z : Circle) : ℝ² := WithLp.toLp 2 (fun i : Fin 2 =>
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![(z : ℂ).re, (z : ℂ).im] (P i))
      let u (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
      (∃ c : ℝ, 0 < c ∧ ∀ x y : Circle, c * dist x y ≤ dist (f x) (f y)) →
      (∀ i ≤ N, ∀ x y : Circle,
        (dist x y ≤ u (m i) → dist (f x) (f y) ≤ u i) ∧
        (dist (f x) (f y) ≤ u (m i) → dist x y ≤ u i)) →
      ∀ q : ℚ, 1 ≤ q → q ≤ B →
        ∃ t : Fin 4 → Circle,
          let D (i j : Fin 4) := dist (f (t i)) (f (t j)) ^ 2
          u K ≤ D 1 2 ∧
          D 0 1 ≤ (q : ℝ)^2 * D 1 2 + u k ∧
          D 2 3 ≤ (q : ℝ)^2 * D 1 2 + u k ∧
          D 3 0 ≤ D 1 2 + u k ∧
          (1 + (q : ℝ)^2) * D 1 2 ≤ D 0 2 + u k ∧
          (1 + (q : ℝ)^2) * D 1 2 ≤ D 1 3 + u k

theorem main : H1 → H2 → OMA.R_InscribedSquare_inscribed_rectangle_problem_R1.H2 := by
  intro approx test γ hγ hzero hone r hr
  have hr' : 0 < r := lt_of_lt_of_le zero_lt_one hr
  rcases eq_or_ne (volume (range γ)) 0 with null | pos
  · obtain ⟨P, hlim, hreg⟩ := approx γ hγ hzero hone null
    let f (n : ℕ) (z : Circle) : ℝ² := WithLp.toLp 2 (fun i : Fin 2 =>
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![(z : ℂ).re, (z : ℂ).im] (P n i))
    change TendstoUniformly f γ atTop at hlim
    obtain ⟨m, hm⟩ := finite_control hγ hlim
    obtain ⟨q, hdecr, hgt, hq⟩ := Real.exists_seq_rat_strictAnti_tendsto r
    have hlow (k : ℕ) : 1 ≤ q k := by exact_mod_cast hr.trans (hgt k).le
    obtain ⟨K, hK⟩ := test m (q 0) (hlow 0)
    have sample (k : ℕ) : ∃ n : ℕ, k ≤ n ∧ ∃ t : Fin 4 → Circle,
        let D (i j : Fin 4) := dist (f n (t i)) (f n (t j)) ^ 2
        stepSize K ≤ D 1 2 ∧
        D 0 1 ≤ (q k : ℝ)^2 * D 1 2 + stepSize k ∧
        D 2 3 ≤ (q k : ℝ)^2 * D 1 2 + stepSize k ∧
        D 3 0 ≤ D 1 2 + stepSize k ∧
        (1 + (q k : ℝ)^2) * D 1 2 ≤ D 0 2 + stepSize k ∧
        (1 + (q k : ℝ)^2) * D 1 2 ≤ D 1 3 + stepSize k := by
      obtain ⟨N, hN⟩ := hK k
      obtain ⟨n, hn, ctrl⟩ := ((eventually_ge_atTop k).and (hm N)).exists
      exact ⟨n, hn, hN (P n) (hreg n) ctrl (q k) (hlow k) (hdecr.antitone (Nat.zero_le k))⟩
    choose n hn t ht using sample
    obtain ⟨s, φ, hφ, hs⟩ := CompactSpace.tendsto_subseq t
    have hn' : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
    have hunif : TendstoUniformly (fun k => f (n (φ k))) γ atTop :=
      fun U hU => (hn'.comp hφ.tendsto_atTop).eventually (hlim U hU)
    have hv (i : Fin 4) :
        Tendsto (fun k => f (n (φ k)) (t (φ k) i)) atTop (𝓝 (γ (s i))) :=
      hunif.tendsto_comp hγ.continuous.continuousAt (tendsto_pi_nhds.mp hs i)
    have D (i j : Fin 4) := ((hv i).dist (hv j)).pow 2
    have er : Tendsto (fun k => stepSize (φ k)) atTop (𝓝 0) :=
      (show Tendsto stepSize atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).comp
        hφ.tendsto_atTop
    have ratio := (hq.comp hφ.tendsto_atTop).pow 2
    have side := ratio.mul (D 1 2)
    have diag := ((tendsto_const_nhds (x := (1 : ℝ))).add ratio).mul (D 1 2)
    refine ⟨s 0, s 1, s 2, s 3, rigidity _ _ _ _ _ hr' ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (step_pos K).trans_le (ge_of_tendsto' (D 1 2) fun k => (ht (φ k)).1)
    · simpa only [add_zero] using
        le_of_tendsto_of_tendsto' (D 0 1) (side.add er) (fun k => (ht (φ k)).2.1)
    · simpa only [add_zero] using
        le_of_tendsto_of_tendsto' (D 2 3) (side.add er) (fun k => (ht (φ k)).2.2.1)
    · simpa only [add_zero] using
        le_of_tendsto_of_tendsto' (D 3 0) ((D 1 2).add er) (fun k => (ht (φ k)).2.2.2.1)
    · simpa only [add_zero] using
        le_of_tendsto_of_tendsto' diag ((D 0 2).add er) (fun k => (ht (φ k)).2.2.2.2.1)
    · simpa only [add_zero] using
        le_of_tendsto_of_tendsto' diag ((D 1 3).add er) (fun k => (ht (φ k)).2.2.2.2.2)
  · exact fat_trace hγ.continuous (pos_iff_ne_zero.mpr pos) hr'

end OMA.R_InscribedSquare_inscribed_rectangle_problem_R1_H2_R2
