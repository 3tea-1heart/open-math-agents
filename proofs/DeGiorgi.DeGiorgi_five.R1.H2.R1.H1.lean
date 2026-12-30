import OMAReductions.R_DeGiorgi_DeGiorgi_five_R1_H2_R1

/-
# Alberti-Ambrosio-Cabre calibration proof for `DeGiorgi.DeGiorgi_five.R1.H2.R1.H1`

Any bounded `C^2` solution `u` of `Delta u + u - u^3 = 0` on `R^5` with positive first partial
derivative and limits `+-1` along the first coordinate direction minimizes the Allen-Cahn energy
on every ball against compactly supported `C^1` perturbations.
-/

-- Step DeGiorgi.DeGiorgi_five.R1.H2.R1.H1: hypothesis H1 of reduction DeGiorgi.DeGiorgi_five.R1.H2.R1
-- Credit: @csjune

namespace DeGiorgiAAC

open Filter Topology InnerProductSpace MeasureTheory Set

private abbrev E5 := EuclideanSpace ℝ (Fin 5)

private noncomputable def eb (i : Fin 5) : E5 := EuclideanSpace.single i (1 : ℝ)

private lemma eb_eq_basisFun (i : Fin 5) : eb i = EuclideanSpace.basisFun (Fin 5) ℝ i := by
  ext j
  simp [eb, EuclideanSpace.basisFun_apply]

private lemma norm_eb (i : Fin 5) : ‖eb i‖ = 1 := by
  simp [eb]

private lemma norm_sq_clm_eq_sum (L : E5 →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = ∑ i : Fin 5, (L (eb i)) ^ 2 := by
  let v : E5 := (InnerProductSpace.toDual ℝ E5).symm L
  have hnorm : ‖L‖ = ‖v‖ :=
    ((InnerProductSpace.toDual ℝ E5).symm.norm_map L).symm
  rw [hnorm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv : v.ofLp i = L (eb i) := by
    have h1 : inner ℝ v (eb i) = L (eb i) := by
      change (InnerProductSpace.toDual ℝ E5 v) (eb i) = L (eb i)
      simp [v]
    rw [← h1, eb, EuclideanSpace.inner_single_right]
    simp
  rw [hv, Real.norm_eq_abs, sq_abs]

private lemma laplacian_eq_sum_fderiv2 (u : E5 → ℝ) (x : E5) :
    (Laplacian.laplacian u) x = ∑ i : Fin 5, fderiv ℝ (fderiv ℝ u) x (eb i) (eb i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin 5) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, ← eb_eq_basisFun i]
  simp

private lemma u_mem_Ioo {u : E5 → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E5,
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atBot (𝓝 (-1)))
    (x : E5) : u x ∈ Ioo (-1 : ℝ) 1 := by
  have hmono := OMA.R_DeGiorgi_DeGiorgi_five_R1.strictMono_line hu hpos x
  have h01 : u x < u (x + (1 : ℝ) • eb 0) := by
    simpa [eb] using hmono (show (0 : ℝ) < 1 by norm_num)
  have h1le : u (x + (1 : ℝ) • eb 0) ≤ 1 := by
    refine ge_of_tendsto (hlim x).1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact hmono.monotone ht
  have hm10 : u (x + (-1 : ℝ) • eb 0) < u x := by
    simpa [eb] using hmono (show (-1 : ℝ) < 0 by norm_num)
  have hlem1 : -1 ≤ u (x + (-1 : ℝ) • eb 0) := by
    refine le_of_tendsto (hlim x).2 ?_
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with t ht
    exact hmono.monotone ht
  exact ⟨lt_of_le_of_lt hlem1 hm10, lt_of_lt_of_le h01 h1le⟩

private lemma exists_unique_shift {u : E5 → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E5,
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atBot (𝓝 (-1)))
    (x : E5) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    ∃! t : ℝ, u (x + t • eb 0) = y := by
  have hmono := OMA.R_DeGiorgi_DeGiorgi_five_R1.strictMono_line hu hpos x
  have hcont : Continuous (fun t : ℝ => u (x + t • eb 0)) :=
    hu.regular.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have ha : ∃ a : ℝ, u (x + a • eb 0) < y :=
    ((hlim x).2.eventually (Iio_mem_nhds hy.1)).exists
  have hb : ∃ b : ℝ, y < u (x + b • eb 0) :=
    ((hlim x).1.eventually (Ioi_mem_nhds hy.2)).exists
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have hab : a ≤ b := by
    by_contra hba
    have : u (x + b • eb 0) < u (x + a • eb 0) := hmono (lt_of_not_ge hba)
    linarith
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨t, ht, fun t' ht' => hmono.injective (ht'.trans ht.symm)⟩

private noncomputable def shift (u : E5 → ℝ) (x : E5) (y : ℝ) : ℝ :=
  @dite _ (∃ t : ℝ, u (x + t • eb 0) = y) (Classical.propDecidable _)
    (fun h => h.choose) (fun _ => 0)

private lemma shift_spec {u : E5 → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E5,
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atBot (𝓝 (-1)))
    (x : E5) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    u (x + shift u x y • eb 0) = y := by
  have hex : ∃ t : ℝ, u (x + t • eb 0) = y := (exists_unique_shift hu hpos hlim x hy).exists
  unfold shift
  rw [dif_pos hex]
  exact hex.choose_spec

private lemma shift_eq_of_eq {u : E5 → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E5,
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atBot (𝓝 (-1)))
    (x : E5) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) {t : ℝ} (ht : u (x + t • eb 0) = y) :
    shift u x y = t := by
  have hmono := OMA.R_DeGiorgi_DeGiorgi_five_R1.strictMono_line hu hpos x
  exact hmono.injective ((shift_spec hu hpos hlim x hy).trans ht.symm)

private lemma shift_self {u : E5 → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E5,
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atBot (𝓝 (-1)))
    (x : E5) : shift u x (u x) = 0 := by
  apply shift_eq_of_eq hu hpos hlim x (u_mem_Ioo hu hpos hlim x)
  simp

private lemma continuousOn_shift {u : E5 → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E5,
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atBot (𝓝 (-1))) :
    ContinuousOn (fun p : E5 × ℝ => shift u p.1 p.2) (Set.univ ×ˢ Ioo (-1 : ℝ) 1) := by
  intro p hp
  have hopen : IsOpen (Set.univ ×ˢ Ioo (-1 : ℝ) 1 : Set (E5 × ℝ)) :=
    isOpen_univ.prod isOpen_Ioo
  rw [continuousWithinAt_iff_continuousAt (hopen.mem_nhds hp), Metric.continuousAt_iff]
  intro ε hε
  set s₀ := shift u p.1 p.2
  have hmono := OMA.R_DeGiorgi_DeGiorgi_five_R1.strictMono_line hu hpos p.1
  have hsp : u (p.1 + s₀ • eb 0) = p.2 := shift_spec hu hpos hlim p.1 hp.2
  have hlt1 : u (p.1 + (s₀ - ε / 2) • eb 0) < p.2 := by
    rw [← hsp]
    exact hmono (by linarith)
  have hlt2 : p.2 < u (p.1 + (s₀ + ε / 2) • eb 0) := by
    rw [← hsp]
    exact hmono (by linarith)
  have hcont1 : ContinuousAt (fun q : E5 × ℝ => q.2 - u (q.1 + (s₀ - ε / 2) • eb 0)) p :=
    continuousAt_snd.sub
      (hu.regular.continuous.continuousAt.comp (continuousAt_fst.add continuousAt_const))
  have hcont2 : ContinuousAt (fun q : E5 × ℝ => u (q.1 + (s₀ + ε / 2) • eb 0) - q.2) p :=
    (hu.regular.continuous.continuousAt.comp (continuousAt_fst.add continuousAt_const)).sub
      continuousAt_snd
  have hev1 : ∀ᶠ q in 𝓝 p, 0 < q.2 - u (q.1 + (s₀ - ε / 2) • eb 0) :=
    hcont1.eventually (Ioi_mem_nhds (by linarith))
  have hev2 : ∀ᶠ q in 𝓝 p, 0 < u (q.1 + (s₀ + ε / 2) • eb 0) - q.2 :=
    hcont2.eventually (Ioi_mem_nhds (by linarith))
  have hev3 : ∀ᶠ q in 𝓝 p, q ∈ (Set.univ ×ˢ Ioo (-1 : ℝ) 1 : Set (E5 × ℝ)) :=
    hopen.mem_nhds hp
  have hall := hev1.and (hev2.and hev3)
  rw [Metric.eventually_nhds_iff] at hall
  obtain ⟨δ, hδ, hball⟩ := hall
  refine ⟨δ, hδ, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hball hq
  have hmq := OMA.R_DeGiorgi_DeGiorgi_five_R1.strictMono_line hu hpos q.1
  have hsq : u (q.1 + shift u q.1 q.2 • eb 0) = q.2 := shift_spec hu hpos hlim q.1 h3.2
  have hgt : s₀ - ε / 2 < shift u q.1 q.2 := by
    by_contra hle
    have hle' : u (q.1 + shift u q.1 q.2 • eb 0) ≤ u (q.1 + (s₀ - ε / 2) • eb 0) :=
      hmq.monotone (le_of_not_gt hle)
    rw [hsq] at hle'
    linarith
  have hlt : shift u q.1 q.2 < s₀ + ε / 2 := by
    by_contra hle
    have hle' : u (q.1 + (s₀ + ε / 2) • eb 0) ≤ u (q.1 + shift u q.1 q.2 • eb 0) :=
      hmq.monotone (le_of_not_gt hle)
    rw [hsq] at hle'
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma fderiv_u_eb0_pos {u : E5 → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) (z : E5) :
    0 < fderiv ℝ u z (eb 0) := by
  have hd : DifferentiableAt ℝ u z := hu.regular.differentiable (by norm_num) z
  simpa only [eb, hd.lineDeriv_eq_fderiv] using hpos z

private lemma hasDerivAt_shift_dir {u : E5 → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E5,
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atBot (𝓝 (-1)))
    (x : E5) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (i : Fin 5) :
    HasDerivAt (fun t : ℝ => shift u (x + t • eb i) y)
      (-(fderiv ℝ u (x + shift u x y • eb 0) (eb i) /
         fderiv ℝ u (x + shift u x y • eb 0) (eb 0))) 0 := by
  set z₀ : E5 := x + shift u x y • eb 0
  set L : E5 →L[ℝ] ℝ := fderiv ℝ u z₀
  set a₀ : ℝ := L (eb 0)
  set ai : ℝ := L (eb i)
  have ha₀ : 0 < a₀ := fderiv_u_eb0_pos hu hpos z₀
  set g : ℝ → ℝ := fun t => shift u (x + t • eb i) y
  have hg0 : g 0 = shift u x y := by simp [g]
  have hgcont : ContinuousAt g 0 := by
    have hcont := continuousOn_shift hu hpos hlim (x, y) ⟨mem_univ _, hy⟩
    have hopen : IsOpen (Set.univ ×ˢ Ioo (-1 : ℝ) 1 : Set (E5 × ℝ)) :=
      isOpen_univ.prod isOpen_Ioo
    have hca : ContinuousAt (fun p : E5 × ℝ => shift u p.1 p.2) (x + (0 : ℝ) • eb i, y) := by
      simpa using (continuousWithinAt_iff_continuousAt (hopen.mem_nhds ⟨mem_univ _, hy⟩)).mp hcont
    have hpath : ContinuousAt (fun t : ℝ => (x + t • eb i, y)) 0 :=
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).prodMk continuousAt_const
    exact ContinuousAt.comp (f := fun t : ℝ => (x + t • eb i, y))
      (g := fun p : E5 × ℝ => shift u p.1 p.2) hca hpath
  set δ : ℝ → E5 := fun t => t • eb i + (g t - g 0) • eb 0
  have hδ0 : δ 0 = 0 := by simp [δ]
  have hδcont : ContinuousAt δ 0 :=
    (continuousAt_id.smul continuousAt_const).add
      ((hgcont.sub continuousAt_const).smul continuousAt_const)
  have hδtend : Tendsto δ (𝓝 0) (𝓝 0) := by
    rw [← hδ0]
    exact hδcont.tendsto
  have huδ (t : ℝ) : u (z₀ + δ t) = u z₀ := by
    have h1 : z₀ + δ t = (x + t • eb i) + g t • eb 0 := by
      simp only [z₀, δ, g, hg0]
      module
    rw [h1, shift_spec hu hpos hlim (x + t • eb i) hy, shift_spec hu hpos hlim x hy]
  have hfd : HasFDerivAt u L z₀ := (hu.regular.differentiable (by norm_num) z₀).hasFDerivAt
  have hlo : (fun v : E5 => u (z₀ + v) - u z₀ - L v) =o[𝓝 0] id :=
    hasFDerivAt_iff_isLittleO_nhds_zero.mp hfd
  have hloδ : (fun t : ℝ => -(t * ai + (g t - g 0) * a₀)) =o[𝓝 0] δ := by
    have hcomp := hlo.comp_tendsto hδtend
    refine hcomp.congr' (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun _ => rfl)
    simp only [Function.comp_apply, huδ t, sub_self, zero_sub, δ, map_add, map_smul,
      smul_eq_mul, ai, a₀]
  have hnormδ (t : ℝ) : ‖δ t‖ ≤ |t| + |g t - g 0| := by
    calc
      ‖δ t‖ ≤ ‖t • eb i‖ + ‖(g t - g 0) • eb 0‖ := norm_add_le _ _
      _ = |t| + |g t - g 0| := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_eb, norm_eb,
          mul_one, mul_one]
  have hlin : ∀ᶠ t in 𝓝 (0 : ℝ), ‖δ t‖ ≤ (1 + (2 * |ai| + a₀) / a₀) * |t| := by
    have hb := hloδ.bound (show (0 : ℝ) < a₀ / 2 by linarith)
    filter_upwards [hb] with t ht
    rw [Real.norm_eq_abs, abs_neg] at ht
    have h1 : a₀ * |g t - g 0| - |ai| * |t| ≤ |t * ai + (g t - g 0) * a₀| := by
      have htri : |g t - g 0| * a₀ = |(g t - g 0) * a₀| := by
        rw [abs_mul, abs_of_pos ha₀]
      have htri2 : |t| * |ai| = |t * ai| := (abs_mul t ai).symm
      have := abs_sub_abs_le_abs_sub ((g t - g 0) * a₀) (-(t * ai))
      rw [sub_neg_eq_add, abs_neg, add_comm] at this
      linarith
    have h2 : |t * ai + (g t - g 0) * a₀| ≤ (a₀ / 2) * (|t| + |g t - g 0|) :=
      le_trans ht (mul_le_mul_of_nonneg_left (hnormδ t) (by linarith))
    have h3 : (a₀ / 2) * |g t - g 0| ≤ (|ai| + a₀ / 2) * |t| := by linarith
    have h4 : |g t - g 0| ≤ ((2 * |ai| + a₀) / a₀) * |t| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha₀]
      linarith
    have h5 := hnormδ t
    linarith
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set C : ℝ := 1 + (2 * |ai| + a₀) / a₀
  have hC : 0 < C := by
    have : 0 ≤ |ai| := abs_nonneg _
    have : 0 < (2 * |ai| + a₀) / a₀ := div_pos (by linarith) ha₀
    linarith
  have hc' : 0 < c * a₀ / C := div_pos (mul_pos hc ha₀) hC
  filter_upwards [hloδ.bound hc', hlin] with t ht hlt
  rw [Real.norm_eq_abs, abs_neg] at ht
  rw [zero_add, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  have heq : g t - g 0 - t * -(ai / a₀) = (t * ai + (g t - g 0) * a₀) / a₀ := by
    field_simp [ha₀.ne']
    ring
  rw [heq, abs_div, abs_of_pos ha₀, div_le_iff₀ ha₀]
  calc
    |t * ai + (g t - g 0) * a₀| ≤ (c * a₀ / C) * ‖δ t‖ := ht
    _ ≤ (c * a₀ / C) * (C * |t|) := mul_le_mul_of_nonneg_left hlt hc'.le
    _ = c * |t| * a₀ := by field_simp [hC.ne']

private lemma hasDerivAt_shift_y {u : E5 → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E5,
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atBot (𝓝 (-1)))
    (x : E5) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y' : ℝ => shift u x y')
      ((fderiv ℝ u (x + shift u x y • eb 0) (eb 0))⁻¹) y := by
  let f : ℝ → ℝ := fun t => u (x + t • eb 0)
  have hf : HasDerivAt f (fderiv ℝ u (x + shift u x y • eb 0) (eb 0)) (shift u x y) := by
    have h1 := (hu.regular.differentiable (by norm_num) (x + shift u x y • eb 0)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => x + t • eb 0) (eb 0) (shift u x y) := by
      simpa using ((hasDerivAt_id (shift u x y)).smul_const (eb 0)).const_add x
    exact h1.comp_hasDerivAt (shift u x y) h2
  have hca : ContinuousAt (fun y' : ℝ => shift u x y') y := by
    have hcont := continuousOn_shift hu hpos hlim (x, y) ⟨mem_univ _, hy⟩
    have hopen : IsOpen (Set.univ ×ˢ Ioo (-1 : ℝ) 1 : Set (E5 × ℝ)) :=
      isOpen_univ.prod isOpen_Ioo
    have hc := (continuousWithinAt_iff_continuousAt (hopen.mem_nhds ⟨mem_univ _, hy⟩)).mp hcont
    exact hc.comp (continuousAt_const.prodMk continuousAt_id)
  have hne : fderiv ℝ u (x + shift u x y • eb 0) (eb 0) ≠ 0 :=
    (fderiv_u_eb0_pos hu hpos _).ne'
  have hinv : ∀ᶠ y' in 𝓝 y, f (shift u x y') = y' := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with y' hy'
    exact shift_spec hu hpos hlim x hy'
  exact hf.of_local_left_inverse hca hne hinv

private lemma hasDerivAt_integral_upper {f f' : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {t₀ g' : ℝ}
    (hg0 : g t₀ ∈ Ioo (-1 : ℝ) 1)
    (hg : HasDerivAt g g' t₀)
    (hf : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ Ioo (-1 : ℝ) 1))
    (hf' : ContinuousOn (Function.uncurry f') (Set.univ ×ˢ Ioo (-1 : ℝ) 1))
    (hderiv : ∀ t : ℝ, ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun s => f s y) (f' t y) t) :
    HasDerivAt (fun t => ∫ y in (0 : ℝ)..(g t), f t y)
      (f t₀ (g t₀) * g' + ∫ y in (0 : ℝ)..(g t₀), f' t₀ y) t₀ := by
  set z₀ := g t₀
  have huIcc_sub : uIcc (0 : ℝ) z₀ ⊆ Ioo (-1 : ℝ) 1 := by
    intro y hy
    rw [mem_uIcc] at hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [hg0.1], by linarith [hg0.2]⟩
  have hpart1 : HasDerivAt (fun t => ∫ y in (0 : ℝ)..z₀, f t y)
      (∫ y in (0 : ℝ)..z₀, f' t₀ y) t₀ := by
    have hcomp : IsCompact (Icc (t₀ - 1) (t₀ + 1) ×ˢ uIcc (0 : ℝ) z₀) :=
      isCompact_Icc.prod isCompact_uIcc
    have hsub : Icc (t₀ - 1) (t₀ + 1) ×ˢ uIcc (0 : ℝ) z₀ ⊆ Set.univ ×ˢ Ioo (-1 : ℝ) 1 :=
      prod_mono (subset_univ _) huIcc_sub
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn (hf'.mono hsub)
    have hs : Icc (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
    have hmeas_f : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (f t) (volume.restrict (uIoc 0 z₀)) :=
      Eventually.of_forall fun t =>
        ((hf.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy => ⟨mem_univ _, huIcc_sub hy⟩)).mono uIoc_subset_uIcc).aestronglyMeasurable
          measurableSet_uIoc
    have hint_f0 : IntervalIntegrable (f t₀) volume 0 z₀ :=
      (hf.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy => ⟨mem_univ _, huIcc_sub hy⟩)).intervalIntegrable
    have hmeas_f' : AEStronglyMeasurable (f' t₀) (volume.restrict (uIoc 0 z₀)) :=
      ((hf'.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy => ⟨mem_univ _, huIcc_sub hy⟩)).mono uIoc_subset_uIcc).aestronglyMeasurable
        measurableSet_uIoc
    have hbound : ∀ᵐ y ∂volume, y ∈ uIoc 0 z₀ → ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), ‖f' t y‖ ≤ C :=
      Eventually.of_forall fun y hy t ht => hC (t, y) ⟨ht, uIoc_subset_uIcc hy⟩
    have hder : ∀ᵐ y ∂volume, y ∈ uIoc 0 z₀ → ∀ t ∈ Icc (t₀ - 1) (t₀ + 1),
        HasDerivAt (fun s => f s y) (f' t y) t :=
      Eventually.of_forall fun y hy t _ => hderiv t y (huIcc_sub (uIoc_subset_uIcc hy))
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas_f hint_f0
      hmeas_f' hbound intervalIntegrable_const hder).2
  have hpart2a : HasDerivAt (fun t => ∫ y in z₀..(g t), f t₀ y) (f t₀ z₀ * g') t₀ := by
    have hopen : IsOpen (Ioo (-1 : ℝ) 1) := isOpen_Ioo
    have hcf0 : ContinuousOn (f t₀) (Ioo (-1 : ℝ) 1) :=
      hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨mem_univ _, hy⟩)
    have hint0 : IntervalIntegrable (f t₀) volume z₀ z₀ := IntervalIntegrable.refl
    have hsm : StronglyMeasurableAtFilter (f t₀) (𝓝 z₀) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hcf0 z₀ hg0
    have hftc : HasDerivAt (fun z => ∫ y in z₀..z, f t₀ y) (f t₀ z₀) z₀ :=
      intervalIntegral.integral_hasDerivAt_right hint0 hsm (hcf0.continuousAt (hopen.mem_nhds hg0))
    exact hftc.comp t₀ hg
  have hpart2b : HasDerivAt (fun t => ∫ y in z₀..(g t), (f t y - f t₀ y)) 0 t₀ := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    set K : ℝ := |g'| + 1
    have hK : 0 < K := by positivity
    have hopen : IsOpen (Set.univ ×ˢ Ioo (-1 : ℝ) 1 : Set (ℝ × ℝ)) :=
      isOpen_univ.prod isOpen_Ioo
    have hcont_diff : ContinuousAt (fun p : ℝ × ℝ => f p.1 p.2 - f t₀ p.2) (t₀, z₀) := by
      have h1 := (hf (t₀, z₀) ⟨mem_univ _, hg0⟩).continuousAt (hopen.mem_nhds ⟨mem_univ _, hg0⟩)
      have h2 : ContinuousAt (fun p : ℝ × ℝ => Function.uncurry f (t₀, p.2)) (t₀, z₀) :=
        ContinuousAt.comp (f := fun p : ℝ × ℝ => (t₀, p.2)) (g := Function.uncurry f)
          ((hf (t₀, z₀) ⟨mem_univ _, hg0⟩).continuousAt (hopen.mem_nhds ⟨mem_univ _, hg0⟩))
          (continuousAt_const.prodMk continuousAt_snd)
      exact h1.sub h2
    have hsmall := Metric.continuousAt_iff.mp hcont_diff (c / K) (div_pos hc hK)
    obtain ⟨δ, hδ, hδball⟩ := hsmall
    have hg_cont : ContinuousAt g t₀ := hg.continuousAt
    have hev_g_close : ∀ᶠ t in 𝓝 t₀, |g t - z₀| < δ := by
      have h1 := Metric.continuousAt_iff.mp hg_cont δ hδ
      filter_upwards [Metric.ball_mem_nhds t₀ h1.choose_spec.1] with t ht
      simpa [Real.dist_eq] using h1.choose_spec.2 ht
    have hev_t_close : ∀ᶠ t in 𝓝 t₀, |t - t₀| < δ := by
      filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
      simpa [Real.dist_eq] using ht
    have hev_glin : ∀ᶠ t in 𝓝 t₀, |g t - z₀| ≤ K * |t - t₀| := by
      have hlo := (hasDerivAt_iff_isLittleO.mp hg).bound (show (0 : ℝ) < 1 by norm_num)
      filter_upwards [hlo] with t ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, one_mul] at ht
      have htri : |g t - z₀| - |(t - t₀) * g'| ≤ |g t - z₀ - (t - t₀) * g'| :=
        abs_sub_abs_le_abs_sub _ _
      rw [abs_mul] at htri
      linarith
    filter_upwards [hev_g_close, hev_t_close, hev_glin] with t hgc htc hgl
    rw [show (∫ y in z₀..g t₀, (f t₀ y - f t₀ y)) = 0 by simp, sub_zero, smul_zero, sub_zero]
    have hbound : ∀ y ∈ uIoc z₀ (g t), ‖f t y - f t₀ y‖ ≤ c / K := by
      intro y hy
      have hy' := uIoc_subset_uIcc hy
      have hydist : |y - z₀| < δ := by
        rw [mem_uIcc] at hy'
        rw [abs_lt] at hgc ⊢
        rcases hy' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
      have hdist : dist (t, y) (t₀, z₀) < δ := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨htc, hydist⟩
      have hres := hδball hdist
      simp only [sub_self, Real.dist_eq, sub_zero] at hres
      exact hres.le
    calc
      ‖∫ y in z₀..(g t), (f t y - f t₀ y)‖ ≤ (c / K) * |g t - z₀| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ ≤ (c / K) * (K * |t - t₀|) := mul_le_mul_of_nonneg_left hgl (div_pos hc hK).le
      _ = c * ‖t - t₀‖ := by
        rw [Real.norm_eq_abs]
        field_simp [hK.ne']
  have hsum : HasDerivAt
      (fun t => (∫ y in z₀..(g t), f t₀ y) + (∫ y in z₀..(g t), (f t y - f t₀ y)) +
        (∫ y in (0 : ℝ)..z₀, f t y))
      (f t₀ z₀ * g' + 0 + ∫ y in (0 : ℝ)..z₀, f' t₀ y) t₀ :=
    (hpart2a.add hpart2b).add hpart1
  rw [add_zero] at hsum
  refine hsum.congr_of_eventuallyEq ?_
  have hev_mem : ∀ᶠ t in 𝓝 t₀, g t ∈ Ioo (-1 : ℝ) 1 :=
    hg.continuousAt.eventually (isOpen_Ioo.mem_nhds hg0)
  filter_upwards [hev_mem] with t ht
  have hu2 : uIcc z₀ (g t) ⊆ Ioo (-1 : ℝ) 1 := by
    intro y hy
    rw [mem_uIcc] at hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [hg0.1, ht.1], by linarith [hg0.2, ht.2]⟩
  have hint1 : IntervalIntegrable (f t) volume 0 z₀ :=
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => ⟨mem_univ _, huIcc_sub hy⟩)).intervalIntegrable
  have hint2 : IntervalIntegrable (f t) volume z₀ (g t) :=
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => ⟨mem_univ _, hu2 hy⟩)).intervalIntegrable
  have hint2_0 : IntervalIntegrable (f t₀) volume z₀ (g t) :=
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => ⟨mem_univ _, hu2 hy⟩)).intervalIntegrable
  have hsplit : ∫ y in (0 : ℝ)..(g t), f t y =
      (∫ y in (0 : ℝ)..z₀, f t y) + (∫ y in z₀..(g t), f t y) :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hsub_int : (∫ y in z₀..(g t), f t₀ y) + (∫ y in z₀..(g t), (f t y - f t₀ y)) =
      ∫ y in z₀..(g t), f t y := by
    rw [← intervalIntegral.integral_add hint2_0 (hint2.sub hint2_0)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    ring
  rw [hsplit, hsub_int, add_comm]

private lemma continuous_integral_upper {f : E5 → ℝ → ℝ} {g : E5 → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ Ioo (-1 : ℝ) 1))
    (hg : Continuous g) (hg_mem : ∀ x : E5, g x ∈ Ioo (-1 : ℝ) 1) :
    Continuous (fun x : E5 => ∫ y in (0 : ℝ)..(g x), f x y) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  set z₀ := g x₀
  have hz₀ : z₀ ∈ Ioo (-1 : ℝ) 1 := hg_mem x₀
  set η : ℝ := min (1 - z₀) (z₀ + 1) / 2
  have hη : 0 < η := by
    have hmin : 0 < min (1 - z₀) (z₀ + 1) := lt_min (by linarith [hz₀.2]) (by linarith [hz₀.1])
    exact half_pos hmin
  have hKsub : Metric.closedBall x₀ 1 ×ˢ Icc (min 0 (z₀ - η)) (max 0 (z₀ + η)) ⊆
      Set.univ ×ˢ Ioo (-1 : ℝ) 1 := by
    rintro ⟨x, y⟩ ⟨_, hy1, hy2⟩
    refine ⟨mem_univ _, ?_, ?_⟩
    · have : -1 < z₀ - η := by
        have : η ≤ (z₀ + 1) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        linarith [hz₀.1]
      have : min 0 (z₀ - η) > -1 := lt_min (by norm_num) this
      linarith
    · have : z₀ + η < 1 := by
        have : η ≤ (1 - z₀) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        linarith [hz₀.2]
      have : max 0 (z₀ + η) < 1 := max_lt (by norm_num) this
      linarith
  have hcomp : IsCompact (Metric.closedBall x₀ 1 ×ˢ Icc (min 0 (z₀ - η)) (max 0 (z₀ + η))) :=
    (isCompact_closedBall x₀ 1).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (hf.mono hKsub)
  set M' := max M 0 + 1
  have hM' : 0 < M' := by positivity
  have huc := hcomp.uniformContinuousOn_of_continuous (hf.mono hKsub)
  rw [Metric.uniformContinuousOn_iff] at huc
  set Lz := |z₀| + 1
  have hLz : 0 < Lz := by positivity
  obtain ⟨δ₁, hδ₁, hucδ⟩ := huc (ε / (2 * Lz)) (div_pos hε (by positivity))
  have hg_cont := Metric.continuousAt_iff.mp (hg.continuousAt (x := x₀))
    (min η (ε / (2 * M'))) (lt_min hη (div_pos hε (by positivity)))
  obtain ⟨δ₂, hδ₂, hgδ⟩ := hg_cont
  refine ⟨min (min 1 δ₁) δ₂, lt_min (lt_min one_pos hδ₁) hδ₂, fun x hx => ?_⟩
  have hx1 : dist x x₀ ≤ 1 := (lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_left _ _))).le
  have hxδ1 : dist x x₀ < δ₁ := lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_right _ _))
  have hxδ2 : dist x x₀ < δ₂ := lt_of_lt_of_le hx (min_le_right _ _)
  have hgx : |g x - z₀| < min η (ε / (2 * M')) := by
    simpa [Real.dist_eq] using hgδ hxδ2
  have hgxη : |g x - z₀| < η := lt_of_lt_of_le hgx (min_le_left _ _)
  have hgxε : |g x - z₀| < ε / (2 * M') := lt_of_lt_of_le hgx (min_le_right _ _)
  have hI1 : uIcc (0 : ℝ) z₀ ⊆ Icc (min 0 (z₀ - η)) (max 0 (z₀ + η)) := by
    intro y hy
    rw [mem_uIcc] at hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_trans (by linarith) (le_max_right _ _))⟩
    · exact ⟨le_trans (min_le_right _ _) (by linarith), le_trans h2 (le_max_left _ _)⟩
  have hI2 : uIcc z₀ (g x) ⊆ Icc (min 0 (z₀ - η)) (max 0 (z₀ + η)) := by
    intro y hy
    rw [mem_uIcc] at hy
    rw [abs_lt] at hgxη
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨le_trans (min_le_right _ _) (by linarith), le_trans h2 (le_trans (by linarith) (le_max_right _ _))⟩
    · exact ⟨le_trans (min_le_right _ _) (by linarith), le_trans h2 (le_trans (by linarith) (le_max_right _ _))⟩
  have hint_x0 : IntervalIntegrable (f x) volume 0 z₀ :=
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => hKsub ⟨Metric.mem_closedBall.mpr hx1, hI1 hy⟩)).intervalIntegrable
  have hint_00 : IntervalIntegrable (f x₀) volume 0 z₀ :=
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => hKsub ⟨Metric.mem_closedBall_self zero_le_one, hI1 hy⟩)).intervalIntegrable
  have hint_xg : IntervalIntegrable (f x) volume z₀ (g x) :=
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => hKsub ⟨Metric.mem_closedBall.mpr hx1, hI2 hy⟩)).intervalIntegrable
  have hsplit : (∫ y in (0 : ℝ)..(g x), f x y) - (∫ y in (0 : ℝ)..z₀, f x₀ y) =
      (∫ y in (0 : ℝ)..z₀, (f x y - f x₀ y)) + (∫ y in z₀..(g x), f x y) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_x0 hint_xg,
      intervalIntegral.integral_sub hint_x0 hint_00]
    ring
  rw [Real.dist_eq, hsplit]
  have hb1 : ‖∫ y in (0 : ℝ)..z₀, (f x y - f x₀ y)‖ ≤ (ε / (2 * Lz)) * |z₀ - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    have hy' := hI1 (uIoc_subset_uIcc hy)
    have hd : dist (x, y) (x₀, y) < δ₁ := by
      rw [Prod.dist_eq, dist_self, max_lt_iff]
      exact ⟨hxδ1, hδ₁⟩
    have := hucδ (x, y) ⟨Metric.mem_closedBall.mpr hx1, hy'⟩ (x₀, y)
      ⟨Metric.mem_closedBall_self zero_le_one, hy'⟩ hd
    rw [Real.dist_eq] at this
    exact this.le
  have hb1' : |∫ y in (0 : ℝ)..z₀, (f x y - f x₀ y)| < ε / 2 := by
    rw [Real.norm_eq_abs, sub_zero] at hb1
    have hlt : |z₀| < Lz := by linarith
    calc
      |∫ y in (0 : ℝ)..z₀, (f x y - f x₀ y)| ≤ (ε / (2 * Lz)) * |z₀| := hb1
      _ < (ε / (2 * Lz)) * Lz := mul_lt_mul_of_pos_left hlt (div_pos hε (by positivity))
      _ = ε / 2 := by field_simp [hLz.ne']
  have hb2 : |∫ y in z₀..(g x), f x y| < ε / 2 := by
    have hle : ‖∫ y in z₀..(g x), f x y‖ ≤ M' * |g x - z₀| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
      have h1 := hM (x, y) ⟨Metric.mem_closedBall.mpr hx1, hI2 (uIoc_subset_uIcc hy)⟩
      exact le_trans h1 (le_trans (le_max_left _ _) (by linarith))
    rw [Real.norm_eq_abs] at hle
    calc
      |∫ y in z₀..(g x), f x y| ≤ M' * |g x - z₀| := hle
      _ < M' * (ε / (2 * M')) := mul_lt_mul_of_pos_left hgxε hM'
      _ = ε / 2 := by field_simp [hM'.ne']
  calc
    |(∫ y in (0 : ℝ)..z₀, (f x y - f x₀ y)) + (∫ y in z₀..(g x), f x y)|
        ≤ |∫ y in (0 : ℝ)..z₀, (f x y - f x₀ y)| + |∫ y in z₀..(g x), f x y| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hb1' hb2
    _ = ε := by ring

private noncomputable def clamp (a b t : ℝ) : ℝ :=
  if t > a then a + b - b ^ 2 / (b + t - a)
  else if t < -a then -a - b + b ^ 2 / (b - t - a)
  else t

private noncomputable def clampDeriv (a b t : ℝ) : ℝ :=
  if t > a then b ^ 2 / (b + t - a) ^ 2
  else if t < -a then b ^ 2 / (b - t - a) ^ 2
  else 1

private lemma clamp_eq_self {a b t : ℝ} (ht : |t| ≤ a) : clamp a b t = t := by
  have h1 : ¬ t > a := not_lt.mpr (le_trans (le_abs_self t) ht)
  have h2 : ¬ t < -a := not_lt.mpr (by linarith [(abs_le.mp ht).1])
  simp [clamp, h1, h2]

private lemma clamp_abs_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    |clamp a b t| < a + b := by
  unfold clamp
  split_ifs with h1 h2
  · have hpos : 0 < b + t - a := by linarith
    have hqpos : 0 < b ^ 2 / (b + t - a) := div_pos (sq_pos_of_pos hb) hpos
    have hqle : b ^ 2 / (b + t - a) ≤ b := by
      rw [div_le_iff₀ hpos]; nlinarith
    rw [abs_lt]; constructor <;> linarith
  · have hpos : 0 < b - t - a := by linarith
    have hqpos : 0 < b ^ 2 / (b - t - a) := div_pos (sq_pos_of_pos hb) hpos
    have hqle : b ^ 2 / (b - t - a) ≤ b := by
      rw [div_le_iff₀ hpos]; nlinarith
    rw [abs_lt]; constructor <;> linarith
  · push Not at h1 h2
    rw [abs_lt]; constructor <;> linarith

private lemma clamp_abs_ge_of_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {t : ℝ} (ht : a ≤ |t|) :
    a ≤ |clamp a b t| := by
  unfold clamp
  split_ifs with h1 h2
  · have hpos : 0 < b + t - a := by linarith
    have hqle : b ^ 2 / (b + t - a) ≤ b := by rw [div_le_iff₀ hpos]; nlinarith
    exact le_trans (by linarith) (le_abs_self _)
  · have hpos : 0 < b - t - a := by linarith
    have hqle : b ^ 2 / (b - t - a) ≤ b := by rw [div_le_iff₀ hpos]; nlinarith
    rw [abs_of_nonpos (by linarith)]; linarith
  · exact ht

private lemma clampDeriv_bounds {a b : ℝ} (hb : 0 < b) (t : ℝ) :
    0 ≤ clampDeriv a b t ∧ clampDeriv a b t ≤ 1 := by
  unfold clampDeriv
  split_ifs with h1 h2
  · have hpos : 0 < b + t - a := by linarith
    refine ⟨div_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩
    rw [div_le_one (sq_pos_of_pos hpos)]
    nlinarith
  · have hpos : 0 < b - t - a := by linarith
    refine ⟨div_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩
    rw [div_le_one (sq_pos_of_pos hpos)]
    nlinarith
  · exact ⟨by norm_num, le_rfl⟩

private lemma clamp_eq_pos_on' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : ℝ} (hx : a ≤ x) :
    clamp a b x = a + b - b ^ 2 / (b + x - a) := by
  rcases eq_or_lt_of_le hx with rfl | hgt
  · have h1 : ¬ a > a := lt_irrefl _
    have h2 : ¬ a < -a := by linarith
    simp only [clamp, h1, h2, ↓reduceIte]
    have hne : b ≠ 0 := hb.ne'
    field_simp [hne]
    ring
  · simp [clamp, hgt]

private lemma clamp_eq_neg_on {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : ℝ} (hx : x ≤ -a) :
    clamp a b x = -a - b + b ^ 2 / (b - x - a) := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · have h1 : ¬ (-a) > a := by linarith
    have h2 : ¬ (-a) < -a := lt_irrefl _
    simp only [clamp, h1, h2, ↓reduceIte]
    have hne : b ≠ 0 := hb.ne'
    field_simp [hne]
    ring
  · have h1 : ¬ x > a := by linarith
    simp [clamp, h1, hlt]

private lemma clampDeriv_eq_pos_on {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : ℝ} (hx : a ≤ x) :
    clampDeriv a b x = b ^ 2 / (b + x - a) ^ 2 := by
  rcases eq_or_lt_of_le hx with rfl | hgt
  · have h1 : ¬ a > a := lt_irrefl _
    have h2 : ¬ a < -a := by linarith
    simp only [clampDeriv, h1, h2, ↓reduceIte]
    have hne : b ≠ 0 := hb.ne'
    field_simp [hne]
    ring
  · simp [clampDeriv, hgt]

private lemma clampDeriv_eq_neg_on {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : ℝ} (hx : x ≤ -a) :
    clampDeriv a b x = b ^ 2 / (b - x - a) ^ 2 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · have h1 : ¬ (-a) > a := by linarith
    have h2 : ¬ (-a) < -a := lt_irrefl _
    simp only [clampDeriv, h1, h2, ↓reduceIte]
    have hne : b ≠ 0 := hb.ne'
    field_simp [hne]
    ring
  · have h1 : ¬ x > a := by linarith
    simp [clampDeriv, h1, hlt]

private lemma clampDeriv_eq_one_on {a b : ℝ} {x : ℝ} (hx : x ∈ Icc (-a) a) :
    clampDeriv a b x = 1 := by
  have h1 : ¬ x > a := not_lt.mpr hx.2
  have h2 : ¬ x < -a := not_lt.mpr hx.1
  simp [clampDeriv, h1, h2]

private lemma continuous_clampDeriv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (clampDeriv a b) := by
  have hc1 : ContinuousOn (clampDeriv a b) (Ici a) := by
    have h : ContinuousOn (fun x : ℝ => b ^ 2 / (b + x - a) ^ 2) (Ici a) := by
      intro x hx
      refine (ContinuousAt.div continuousAt_const
        (((continuousAt_const.add continuousAt_id).sub continuousAt_const).pow 2) ?_).continuousWithinAt
      have : 0 < b + x - a := by linarith [mem_Ici.mp hx]
      exact pow_ne_zero 2 this.ne'
    exact h.congr fun x hx => clampDeriv_eq_pos_on ha hb hx
  have hc2 : ContinuousOn (clampDeriv a b) (Iic (-a)) := by
    have h : ContinuousOn (fun x : ℝ => b ^ 2 / (b - x - a) ^ 2) (Iic (-a)) := by
      intro x hx
      refine (ContinuousAt.div continuousAt_const
        (((continuousAt_const.sub continuousAt_id).sub continuousAt_const).pow 2) ?_).continuousWithinAt
      have : 0 < b - x - a := by linarith [mem_Iic.mp hx]
      exact pow_ne_zero 2 this.ne'
    exact h.congr fun x hx => clampDeriv_eq_neg_on ha hb hx
  have hc3 : ContinuousOn (clampDeriv a b) (Icc (-a) a) :=
    continuousOn_const.congr fun x hx => clampDeriv_eq_one_on hx
  rw [continuous_iff_continuousAt]
  intro t
  by_cases hgt : a < t
  · exact hc1.continuousAt (Ici_mem_nhds hgt)
  · by_cases hlt : t < -a
    · exact hc2.continuousAt (Iic_mem_nhds hlt)
    · push Not at hgt hlt
      by_cases hta : t = a
      · subst hta
        have hleft : ContinuousWithinAt (clampDeriv t b) (Iic t) t := by
          have hsub : Icc (-t) t ∈ 𝓝[≤] t := Icc_mem_nhdsLE (by linarith)
          exact (hc3 t ⟨by linarith, le_rfl⟩).mono_of_mem_nhdsWithin hsub
        have hright : ContinuousWithinAt (clampDeriv t b) (Ici t) t := hc1 t (mem_Ici.mpr le_rfl)
        have hu := hleft.union hright
        rwa [Iic_union_Ici, continuousWithinAt_univ] at hu
      · by_cases htma : t = -a
        · subst htma
          have hleft : ContinuousWithinAt (clampDeriv a b) (Iic (-a)) (-a) := hc2 (-a) (mem_Iic.mpr le_rfl)
          have hright : ContinuousWithinAt (clampDeriv a b) (Ici (-a)) (-a) := by
            have hsub : Icc (-a) a ∈ 𝓝[≥] (-a) := Icc_mem_nhdsGE (by linarith)
            exact (hc3 (-a) ⟨le_rfl, by linarith⟩).mono_of_mem_nhdsWithin hsub
          have hu := hleft.union hright
          rwa [Iic_union_Ici, continuousWithinAt_univ] at hu
        · exact hc3.continuousAt (Icc_mem_nhds (lt_of_le_of_ne hlt (Ne.symm htma))
            (lt_of_le_of_ne hgt hta))

private lemma hasDerivAt_clamp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    HasDerivAt (clamp a b) (clampDeriv a b t) t := by
  have hd_pos (x : ℝ) (hx : a ≤ x) :
      HasDerivAt (fun y : ℝ => a + b - b ^ 2 / (b + y - a)) (b ^ 2 / (b + x - a) ^ 2) x := by
    have hpos : b + x - a ≠ 0 := by linarith
    have hden : HasDerivAt (fun y : ℝ => b + y - a) 1 x := by
      simpa using ((hasDerivAt_id x).const_add b).sub_const a
    have hq := (hasDerivAt_const x (b ^ 2)).div hden hpos
    have hsub := (hasDerivAt_const x (a + b)).sub hq
    exact hsub.congr_deriv (by ring)
  have hd_neg (x : ℝ) (hx : x ≤ -a) :
      HasDerivAt (fun y : ℝ => -a - b + b ^ 2 / (b - y - a)) (b ^ 2 / (b - x - a) ^ 2) x := by
    have hpos : b - x - a ≠ 0 := by linarith
    have hden : HasDerivAt (fun y : ℝ => b - y - a) (-1) x := by
      simpa using ((hasDerivAt_id x).const_sub b).sub_const a
    have hq := (hasDerivAt_const x (b ^ 2)).div hden hpos
    have hadd := (hasDerivAt_const x (-a - b)).add hq
    exact hadd.congr_deriv (by ring)
  by_cases hgt : a < t
  · rw [clampDeriv_eq_pos_on ha hb hgt.le]
    refine (hd_pos t hgt.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with x hx
    exact clamp_eq_pos_on' ha hb (le_of_lt hx)
  · by_cases hlt : t < -a
    · rw [clampDeriv_eq_neg_on ha hb hlt.le]
      refine (hd_neg t hlt.le).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with x hx
      exact clamp_eq_neg_on ha hb (le_of_lt hx)
    · push Not at hgt hlt
      by_cases hta : t = a
      · subst hta
        rw [clampDeriv_eq_one_on ⟨by linarith, le_rfl⟩]
        have hleft : HasDerivWithinAt (clamp t b) 1 (Iic t) t := by
          refine ((hasDerivAt_id t).hasDerivWithinAt).congr_of_eventuallyEq_of_mem ?_ (mem_Iic.mpr le_rfl)
          filter_upwards [Icc_mem_nhdsLE (show -t < t by linarith)] with x hx
          exact clamp_eq_self (abs_le.mpr hx)
        have hright : HasDerivWithinAt (clamp t b) 1 (Ici t) t := by
          have h1 : b ^ 2 / (b + t - t) ^ 2 = 1 := by field_simp [hb.ne']; ring
          refine ((hd_pos t le_rfl).hasDerivWithinAt.congr (fun x hx => clamp_eq_pos_on' ha hb hx)
            (clamp_eq_pos_on' ha hb le_rfl)).congr_deriv h1
        have hu := hleft.union hright
        rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
      · by_cases htma : t = -a
        · subst htma
          rw [clampDeriv_eq_one_on ⟨le_rfl, by linarith⟩]
          have hleft : HasDerivWithinAt (clamp a b) 1 (Iic (-a)) (-a) := by
            have h1 : b ^ 2 / (b - (-a) - a) ^ 2 = 1 := by field_simp [hb.ne']; ring
            refine ((hd_neg (-a) le_rfl).hasDerivWithinAt.congr
              (fun x hx => clamp_eq_neg_on ha hb hx)
              (clamp_eq_neg_on ha hb le_rfl)).congr_deriv h1
          have hright : HasDerivWithinAt (clamp a b) 1 (Ici (-a)) (-a) := by
            refine ((hasDerivAt_id (-a)).hasDerivWithinAt).congr_of_eventuallyEq_of_mem ?_ (mem_Ici.mpr le_rfl)
            filter_upwards [Icc_mem_nhdsGE (show -a < a by linarith)] with x hx
            exact clamp_eq_self (abs_le.mpr hx)
          have hu := hleft.union hright
          rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
        · rw [clampDeriv_eq_one_on ⟨hlt, hgt⟩]
          refine (hasDerivAt_id t).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne hlt (Ne.symm htma))
            (lt_of_le_of_ne hgt hta)] with x hx
          exact clamp_eq_self (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)

private lemma hasDerivAt_shift_zero {f : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt f d 0) :
    HasDerivAt (fun s : ℝ => f (s - t)) d t := by
  have h1 : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have h2 : HasDerivAt f d (t - t) := by rwa [sub_self]
  exact (HasDerivAt.comp (h := fun s : ℝ => s - t) (h₂ := f) t h2 h1).congr_deriv (mul_one d)

private lemma setIntegral_box_deriv_eq_zero {L : ℝ} (hL : 0 < L) (i : Fin 5)
    (F dF : E5 → ℝ)
    (hdF_cont : Continuous dF)
    (hderiv : ∀ x : E5, HasDerivAt (fun t : ℝ => F (x + t • eb i)) (dF x) 0)
    (hzero : ∀ x : E5, (∀ j : Fin 5, x.ofLp j ∈ Icc (-L) L) → |x.ofLp i| = L → F x = 0) :
    ∫ x in {x : E5 | ∀ j : Fin 5, x.ofLp j ∈ Icc (-L) L}, dF x = 0 := by
  let e1 := (MeasurableEquiv.toLp 2 (Fin 5 → ℝ)).symm
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 => ℝ) i
  let e3 := MeasurableEquiv.prodComm (α := ℝ) (β := Fin 4 → ℝ)
  let e := (e1.trans e2).trans e3
  have he_apply (x : E5) : e x = (i.removeNth x.ofLp, x.ofLp i) := rfl
  have he_symm_apply (y : Fin 4 → ℝ) (t : ℝ) :
      e.symm (y, t) = WithLp.toLp 2 (Fin.insertNth (α := fun _ : Fin 5 => ℝ) i t y) := rfl
  have hmp : MeasurePreserving e volume volume :=
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 5)).trans
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 5 => ℝ) i)).trans
      MeasureTheory.Measure.measurePreserving_swap
  let S1 : Set ℝ := Icc (-L) L
  let S2 : Set (Fin 4 → ℝ) := Set.pi Set.univ (fun _ => Icc (-L) L)
  have hpre : e ⁻¹' (S2 ×ˢ S1) = {x : E5 | ∀ j : Fin 5, x.ofLp j ∈ Icc (-L) L} := by
    ext x
    simp only [mem_preimage, mem_prod, mem_ofPred_eq, S1, S2, mem_univ_pi, he_apply]
    constructor
    · rintro ⟨hrest, hi⟩ j
      by_cases hj : j = i
      · subst hj; exact hi
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simpa [Fin.removeNth_apply] using hrest k
    · intro hx
      exact ⟨fun k => by simpa [Fin.removeNth_apply] using hx (i.succAbove k), hx i⟩
  rw [← hpre]
  let g : (Fin 4 → ℝ) × ℝ → ℝ := fun p => dF (e.symm p)
  have hcomp : (fun x : E5 => dF x) = fun x => g (e x) := by
    funext x; simp [g]
  rw [hcomp, hmp.setIntegral_preimage_emb e.measurableEmbedding g (S2 ×ˢ S1)]
  have hg_cont : Continuous g := by
    have hcont_symm : Continuous e.symm := by
      have h1 : Continuous (fun p : (Fin 4 → ℝ) × ℝ =>
          Fin.insertNth (α := fun _ : Fin 5 => ℝ) i p.2 p.1) :=
        continuous_pi fun j => by
          by_cases hj : j = i
          · subst hj; simpa using continuous_snd
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
            have : (fun p : (Fin 4 → ℝ) × ℝ =>
                Fin.insertNth (α := fun _ : Fin 5 => ℝ) i p.2 p.1 (i.succAbove k)) =
                (fun p : (Fin 4 → ℝ) × ℝ => p.1 k) := by
              funext p; simp
            rw [this]
            exact (continuous_apply k).comp continuous_fst
      have h2 : Continuous (WithLp.toLp 2 : (Fin 5 → ℝ) → E5) :=
        PiLp.continuous_toLp 2 (fun _ : Fin 5 => ℝ)
      exact h2.comp h1
    exact hdF_cont.comp hcont_symm
  have hcompact : IsCompact (S2 ×ˢ S1) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
  have hint : IntegrableOn g (S2 ×ˢ S1) (volume.prod volume) :=
    hg_cont.continuousOn.integrableOn_compact hcompact
  change ∫ p in S2 ×ˢ S1, g p ∂(volume.prod volume) = 0
  rw [MeasureTheory.setIntegral_prod g hint]
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  have hIcc : ∫ t in S1, g (y, t) = ∫ t in (-L)..L, g (y, t) := by
    rw [intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
    simpa [S1] using (MeasureTheory.integral_Icc_eq_integral_Ioc (μ := volume) (f := fun t => g (y, t)))
  rw [hIcc]
  have hshift (t h : ℝ) : e.symm (y, t + h) = e.symm (y, t) + h • eb i := by
    ext j
    simp only [he_symm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eb, PiLp.single_apply]
    by_cases hj : j = i
    · subst hj; simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simp [Fin.succAbove_ne]
  have hFTCd : ∀ t ∈ uIcc (-L) L, HasDerivAt (fun s => F (e.symm (y, s))) (g (y, t)) t := by
    intro t _
    have h1 := hasDerivAt_shift_zero (t := t) (hderiv (e.symm (y, t)))
    have hfun : (fun s : ℝ => F (e.symm (y, s))) = fun s => F (e.symm (y, t) + (s - t) • eb i) := by
      funext s
      have := hshift t (s - t)
      rw [add_sub_cancel] at this
      rw [this]
    rw [hfun]
    exact h1
  have hcont_line : Continuous (fun t => g (y, t)) :=
    hg_cont.comp (continuous_const.prodMk continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFTCd (hcont_line.intervalIntegrable (-L) L)]
  have hmem_box (t : ℝ) (ht : t ∈ Icc (-L) L) : ∀ j : Fin 5, (e.symm (y, t)).ofLp j ∈ Icc (-L) L := by
    intro j
    rw [he_symm_apply]
    change Fin.insertNth (α := fun _ : Fin 5 => ℝ) i t y j ∈ Icc (-L) L
    by_cases hj : j = i
    · subst hj; simpa using ht
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simpa using hy k (mem_univ k)
  have hL1 : F (e.symm (y, L)) = 0 := by
    apply hzero _ (hmem_box L ⟨by linarith, le_rfl⟩)
    rw [he_symm_apply]
    change |Fin.insertNth (α := fun _ : Fin 5 => ℝ) i L y i| = L
    simp [abs_of_pos hL]
  have hL2 : F (e.symm (y, -L)) = 0 := by
    apply hzero _ (hmem_box (-L) ⟨le_rfl, by linarith⟩)
    rw [he_symm_apply]
    change |Fin.insertNth (α := fun _ : Fin 5 => ℝ) i (-L) y i| = L
    simp [abs_of_pos hL]
  rw [hL1, hL2, sub_self]

private lemma fderiv_eq_zero_of_vanish_outside_ball {R : ℝ} (hR : 0 < R)
    {φ : E5 → ℝ} (hφ : ContDiff ℝ 1 φ) (hvan : ∀ x : E5, R ≤ ‖x‖ → φ x = 0)
    {x : E5} (hx : R ≤ ‖x‖) : fderiv ℝ φ x = 0 := by
  have hopen_zero : ∀ y : E5, R < ‖y‖ → fderiv ℝ φ y = 0 := by
    intro y hy
    have hev : ∀ᶠ z in 𝓝 y, φ z = 0 := by
      have hcont : ContinuousAt (fun z : E5 => ‖z‖) y := continuous_norm.continuousAt
      filter_upwards [hcont.eventually (Ioi_mem_nhds hy)] with z hz
      exact hvan z hz.le
    exact (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hev |>.fderiv
  have hcont_fd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have htend : Tendsto (fun t : ℝ => (1 + t) • x) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have h1 : Tendsto (fun t : ℝ => (1 + t) • x) (𝓝 (0 : ℝ)) (𝓝 ((1 + (0 : ℝ)) • x)) :=
      ((continuous_const.add continuous_id).smul continuous_const).continuousAt
    rw [add_zero, one_smul] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hcomp : Tendsto (fun t : ℝ => fderiv ℝ φ ((1 + t) • x)) (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ φ x)) :=
    (hcont_fd.continuousAt).tendsto.comp htend
  have hzero_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), fderiv ℝ φ ((1 + t) • x) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply hopen_zero
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [mem_Ioi.mp ht])]
    have : 0 < ‖x‖ := lt_of_lt_of_le hR hx
    nlinarith [mem_Ioi.mp ht]
  have hcomp0 : Tendsto (fun t : ℝ => fderiv ℝ φ ((1 + t) • x)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero_ev.mono fun _ h => h.symm)
  exact tendsto_nhds_unique hcomp hcomp0

private noncomputable def calP (u : E5 → ℝ) (i : Fin 5) (x : E5) (y : ℝ) : ℝ :=
  fderiv ℝ u (x + shift u x y • eb 0) (eb i)

private noncomputable def calDP (u : E5 → ℝ) (i : Fin 5) (x : E5) (y : ℝ) : ℝ :=
  let z := x + shift u x y • eb 0
  fderiv ℝ (fderiv ℝ u) z (eb i) (eb i) -
    (fderiv ℝ u z (eb i) / fderiv ℝ u z (eb 0)) * fderiv ℝ (fderiv ℝ u) z (eb 0) (eb i)

private lemma continuousOn_calP {u : E5 → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E5,
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atBot (𝓝 (-1)))
    (i : Fin 5) :
    ContinuousOn (Function.uncurry (calP u i)) (Set.univ ×ˢ Ioo (-1 : ℝ) 1) := by
  have hτ_cont : ContinuousOn (fun q : E5 × ℝ => q.1 + shift u q.1 q.2 • eb 0)
      (Set.univ ×ˢ Ioo (-1 : ℝ) 1) :=
    continuousOn_fst.add ((continuousOn_shift hu hpos hlim).smul continuousOn_const)
  have hfu_cont : Continuous (fderiv ℝ u) := hu.regular.continuous_fderiv (by norm_num)
  have heval : Continuous (fun L : E5 →L[ℝ] ℝ => L (eb i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (eb i)).continuous
  exact (heval.comp hfu_cont).comp_continuousOn hτ_cont

private lemma continuousOn_calDP {u : E5 → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E5,
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atBot (𝓝 (-1)))
    (i : Fin 5) :
    ContinuousOn (Function.uncurry (calDP u i)) (Set.univ ×ˢ Ioo (-1 : ℝ) 1) := by
  have hτ_cont : ContinuousOn (fun q : E5 × ℝ => q.1 + shift u q.1 q.2 • eb 0)
      (Set.univ ×ˢ Ioo (-1 : ℝ) 1) :=
    continuousOn_fst.add ((continuousOn_shift hu hpos hlim).smul continuousOn_const)
  have hfu_cont : Continuous (fderiv ℝ u) := hu.regular.continuous_fderiv (by norm_num)
  have hfdu_c1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.regular.fderiv_right (m := (1 : ℕ)) (by norm_num)
  have hf2u_cont : Continuous (fderiv ℝ (fderiv ℝ u)) := hfdu_c1.continuous_fderiv one_ne_zero
  have hterm1 : Continuous (fun z : E5 => fderiv ℝ (fderiv ℝ u) z (eb i) (eb i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (eb i)).continuous.comp
      ((ContinuousLinearMap.apply ℝ (E5 →L[ℝ] ℝ) (eb i)).continuous.comp hf2u_cont)
  have hterm2 : Continuous (fun z : E5 => fderiv ℝ (fderiv ℝ u) z (eb 0) (eb i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (eb i)).continuous.comp
      ((ContinuousLinearMap.apply ℝ (E5 →L[ℝ] ℝ) (eb 0)).continuous.comp hf2u_cont)
  have hnum : Continuous (fun z : E5 => fderiv ℝ u z (eb i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (eb i)).continuous.comp hfu_cont
  have hden : Continuous (fun z : E5 => fderiv ℝ u z (eb 0)) :=
    (ContinuousLinearMap.apply ℝ ℝ (eb 0)).continuous.comp hfu_cont
  have hfull : Continuous (fun z : E5 => fderiv ℝ (fderiv ℝ u) z (eb i) (eb i) -
      (fderiv ℝ u z (eb i) / fderiv ℝ u z (eb 0)) * fderiv ℝ (fderiv ℝ u) z (eb 0) (eb i)) :=
    hterm1.sub ((hnum.div hden fun z => (fderiv_u_eb0_pos hu hpos z).ne').mul hterm2)
  exact hfull.comp_continuousOn hτ_cont

private lemma hasFDerivAt_partial {u : E5 → ℝ} (hu : ContDiff ℝ 2 u) (i : Fin 5) (z : E5) :
    HasFDerivAt (fun w : E5 => fderiv ℝ u w (eb i))
      ((ContinuousLinearMap.apply ℝ ℝ (eb i)).comp (fderiv ℝ (fderiv ℝ u) z)) z := by
  have hfdu_c1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := (1 : ℕ)) (by norm_num)
  have h1 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) z) z :=
    (hfdu_c1.differentiable one_ne_zero z).hasFDerivAt
  have h2 : HasFDerivAt (ContinuousLinearMap.apply ℝ ℝ (eb i))
      (ContinuousLinearMap.apply ℝ ℝ (eb i)) (fderiv ℝ u z) :=
    (ContinuousLinearMap.apply ℝ ℝ (eb i)).hasFDerivAt
  exact h2.comp z h1

private lemma hasDerivAt_calP_dir {u : E5 → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E5,
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atBot (𝓝 (-1)))
    (i : Fin 5) (x : E5) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => calP u i (x + t • eb i) y) (calDP u i x y) 0 := by
  set z := x + shift u x y • eb 0
  have hs := hasDerivAt_shift_dir hu hpos hlim x hy i
  have hτ : HasDerivAt (fun t : ℝ => (x + t • eb i) + shift u (x + t • eb i) y • eb 0)
      (eb i + (-(fderiv ℝ u z (eb i) / fderiv ℝ u z (eb 0))) • eb 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => x + t • eb i) (eb i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eb i)).const_add x
    exact h1.add (hs.smul_const (eb 0))
  have hpart := hasFDerivAt_partial hu.regular i z
  have hz0 : (x + (0 : ℝ) • eb i) + shift u (x + (0 : ℝ) • eb i) y • eb 0 = z := by simp [z]
  rw [← hz0] at hpart
  have hcomp := hpart.comp_hasDerivAt 0 hτ
  refine hcomp.congr_deriv ?_
  rw [hz0]
  simp only [calDP, z, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    map_add, map_smul, smul_eq_mul]
  ring

private lemma cal_ftc_y {u : E5 → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E5,
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atBot (𝓝 (-1)))
    (x : E5) {b : ℝ} (hb : b ∈ Ioo (-1 : ℝ) 1) :
    - ∑ i : Fin 5, (∫ y in (u x)..b, calDP u i x y) =
      (∑ i : Fin 5, (calP u i x b) ^ 2 / 2 - (1 - b ^ 2) ^ 2 / 4) -
      (∑ i : Fin 5, (fderiv ℝ u x (eb i)) ^ 2 / 2 - (1 - (u x) ^ 2) ^ 2 / 4) := by
  let Φ : ℝ → ℝ := fun y => (∑ i : Fin 5, (calP u i x y) ^ 2 / 2) - (1 - y ^ 2) ^ 2 / 4
  have hu_mem : u x ∈ Ioo (-1 : ℝ) 1 := u_mem_Ioo hu hpos hlim x
  have hsub_y : uIcc (u x) b ⊆ Ioo (-1 : ℝ) 1 := by
    intro y hy
    rw [mem_uIcc] at hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [hu_mem.1, hb.1], by linarith [hu_mem.2, hb.2]⟩
  have hΦ_deriv : ∀ y ∈ uIcc (u x) b, HasDerivAt Φ (- ∑ i : Fin 5, calDP u i x y) y := by
    intro y hy
    have hy' := hsub_y hy
    set z := x + shift u x y • eb 0
    have hsy := hasDerivAt_shift_y hu hpos hlim x hy'
    have hτy : HasDerivAt (fun y' : ℝ => x + shift u x y' • eb 0)
        ((fderiv ℝ u z (eb 0))⁻¹ • eb 0) y :=
      (hsy.smul_const (eb 0)).const_add x
    have hpi (i : Fin 5) : HasDerivAt (fun y' : ℝ => (calP u i x y') ^ 2 / 2)
        (calP u i x y * ((fderiv ℝ u z (eb 0))⁻¹ * fderiv ℝ (fderiv ℝ u) z (eb 0) (eb i))) y := by
      have hp_d : HasDerivAt (fun y' : ℝ => calP u i x y')
          ((fderiv ℝ u z (eb 0))⁻¹ * fderiv ℝ (fderiv ℝ u) z (eb 0) (eb i)) y := by
        have hc := (hasFDerivAt_partial hu.regular i z).comp_hasDerivAt y hτy
        exact hc.congr_deriv (by
          simp [z, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
            map_smul, smul_eq_mul])
      exact ((hp_d.pow 2).div_const 2).congr_deriv (by ring)
    have hsum_d : HasDerivAt (fun y' : ℝ => ∑ i : Fin 5, (calP u i x y') ^ 2 / 2)
        (∑ i : Fin 5, calP u i x y * ((fderiv ℝ u z (eb 0))⁻¹ * fderiv ℝ (fderiv ℝ u) z (eb 0) (eb i))) y :=
      HasDerivAt.fun_sum fun i _ => hpi i
    have hW_d : HasDerivAt (fun y' : ℝ => (1 - y' ^ 2) ^ 2 / 4) (-(y - y ^ 3)) y := by
      have h1 : HasDerivAt (fun y' : ℝ => 1 - y' ^ 2) (-(2 * y)) y :=
        ((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id y).pow 2)).congr_deriv (by simp only [id]; ring)
      exact ((h1.pow 2).div_const 4).congr_deriv (by ring)
    refine (hsum_d.sub hW_d).congr_deriv ?_
    have hlap : ∑ i : Fin 5, fderiv ℝ (fderiv ℝ u) z (eb i) (eb i) = (Laplacian.laplacian u) z :=
      (laplacian_eq_sum_fderiv2 u z).symm
    have hsol := hu.solution z
    have huz : u z = y := shift_spec hu hpos hlim x hy'
    rw [huz] at hsol
    simp only [calDP, z, calP, Finset.sum_sub_distrib, div_eq_mul_inv]
    rw [hlap]
    have hcross :
        ∑ i : Fin 5, fderiv ℝ u z (eb i) * (fderiv ℝ u z (eb 0))⁻¹ *
            fderiv ℝ (fderiv ℝ u) z (eb 0) (eb i) =
        ∑ i : Fin 5, fderiv ℝ u z (eb i) *
            ((fderiv ℝ u z (eb 0))⁻¹ * fderiv ℝ (fderiv ℝ u) z (eb 0) (eb i)) :=
      Finset.sum_congr rfl fun i _ => by ring
    linarith [hsol, hcross]
  have hint_dp (i : Fin 5) : IntervalIntegrable (fun y => calDP u i x y) volume (u x) b :=
    ((continuousOn_calDP hu hpos hlim i).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => ⟨mem_univ _, hsub_y hy⟩)).intervalIntegrable
  have hint_neg : IntervalIntegrable (fun y => - ∑ i : Fin 5, calDP u i x y) volume (u x) b :=
    (IntervalIntegrable.sum Finset.univ fun i _ => hint_dp i).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv hint_neg
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_finsetSum fun i _ => hint_dp i] at hftc
  have hpu (i : Fin 5) : calP u i x (u x) = fderiv ℝ u x (eb i) := by
    simp [calP, shift_self hu hpos hlim x]
  simpa [Φ, hpu] using hftc

private lemma cal_flux_hasDerivAt {u w : E5 → ℝ}
    (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E5,
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atBot (𝓝 (-1)))
    (hw_mem : ∀ x : E5, w x ∈ Ioo (-1 : ℝ) 1)
    (hw_diff : ∀ x : E5, DifferentiableAt ℝ w x)
    (i : Fin 5) (x : E5) :
    HasDerivAt
      (fun t : ℝ =>
        (∫ y in (0 : ℝ)..(u (x + t • eb i)), calP u i (x + t • eb i) y) -
        (∫ y in (0 : ℝ)..(w (x + t • eb i)), calP u i (x + t • eb i) y))
      (calP u i x (u x) * fderiv ℝ u x (eb i) + (∫ y in (0 : ℝ)..(u x), calDP u i x y) -
        (calP u i x (w x) * fderiv ℝ w x (eb i) + (∫ y in (0 : ℝ)..(w x), calDP u i x y))) 0 := by
  have hpath_cont : Continuous (fun q : ℝ × ℝ => (x + q.1 • eb i, q.2)) :=
    (continuous_const.add (continuous_fst.smul continuous_const)).prodMk continuous_snd
  have hf_c : ContinuousOn (Function.uncurry (fun (t : ℝ) (y : ℝ) => calP u i (x + t • eb i) y))
      (Set.univ ×ˢ Ioo (-1 : ℝ) 1) := by
    have heq : Function.uncurry (fun (t : ℝ) (y : ℝ) => calP u i (x + t • eb i) y) =
        Function.uncurry (calP u i) ∘ (fun q : ℝ × ℝ => (x + q.1 • eb i, q.2)) := rfl
    rw [heq]
    exact (continuousOn_calP hu hpos hlim i).comp hpath_cont.continuousOn fun q hq => ⟨mem_univ _, hq.2⟩
  have hf'_c : ContinuousOn (Function.uncurry (fun (t : ℝ) (y : ℝ) => calDP u i (x + t • eb i) y))
      (Set.univ ×ˢ Ioo (-1 : ℝ) 1) := by
    have heq : Function.uncurry (fun (t : ℝ) (y : ℝ) => calDP u i (x + t • eb i) y) =
        Function.uncurry (calDP u i) ∘ (fun q : ℝ × ℝ => (x + q.1 • eb i, q.2)) := rfl
    rw [heq]
    exact (continuousOn_calDP hu hpos hlim i).comp hpath_cont.continuousOn fun q hq => ⟨mem_univ _, hq.2⟩
  have hfd_line : ∀ t : ℝ, ∀ y ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun s => calP u i (x + s • eb i) y) (calDP u i (x + t • eb i) y) t := by
    intro t y hy
    have hc := hasDerivAt_shift_zero (t := t) (hasDerivAt_calP_dir hu hpos hlim i (x + t • eb i) hy)
    have hfun : (fun s : ℝ => calP u i (x + s • eb i) y) =
        fun s => calP u i (x + t • eb i + (s - t) • eb i) y := by
      funext s
      have : x + t • eb i + (s - t) • eb i = x + s • eb i := by module
      rw [this]
    rw [hfun]
    exact hc
  have hline : HasDerivAt (fun t : ℝ => x + t • eb i) (eb i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eb i)).const_add x
  have hu_line : HasDerivAt (fun t : ℝ => u (x + t • eb i)) (fderiv ℝ u x (eb i)) 0 := by
    have h1 := (hu.regular.differentiable (by norm_num) x).hasFDerivAt
    have hx0 : x + (0 : ℝ) • eb i = x := by simp
    rw [← hx0] at h1
    exact (h1.comp_hasDerivAt 0 hline).congr_deriv (by rw [hx0])
  have hw_line : HasDerivAt (fun t : ℝ => w (x + t • eb i)) (fderiv ℝ w x (eb i)) 0 := by
    have h1 := (hw_diff x).hasFDerivAt
    have hx0 : x + (0 : ℝ) • eb i = x := by simp
    rw [← hx0] at h1
    exact (h1.comp_hasDerivAt 0 hline).congr_deriv (by rw [hx0])
  have h1 := hasDerivAt_integral_upper (by simpa using u_mem_Ioo hu hpos hlim x)
    hu_line hf_c hf'_c hfd_line
  have h2 := hasDerivAt_integral_upper (by simpa using hw_mem x)
    hw_line hf_c hf'_c hfd_line
  exact (h1.sub h2).congr_deriv (by simp)

private lemma energy_le_add_eps {u φ : E5 → ℝ} {R M ε : ℝ}
    (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E5,
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • eb 0)) atBot (𝓝 (-1)))
    (hR : 0 < R) (hφ : ContDiff ℝ 1 φ) (hvan : ∀ x : E5, R ≤ ‖x‖ → φ x = 0)
    (hM_nonneg : 0 ≤ M)
    (hM_bound : ∀ x : E5, (∀ j : Fin 5, x.ofLp j ∈ Icc (-(R + 1)) (R + 1)) → |u x| ≤ M)
    (hε : 0 < ε) (hεM : ε < 1 - M) :
    ∫ x in Metric.ball (0 : E5) R, (‖fderiv ℝ u x‖ ^ 2 / 2 + (1 - u x ^ 2) ^ 2 / 4) ≤
      (∫ x in Metric.ball (0 : E5) R,
        (‖fderiv ℝ (fun y => u y + φ y) x‖ ^ 2 / 2 + (1 - (u x + φ x) ^ 2) ^ 2 / 4)) +
      ε ^ 2 * (volume (Metric.ball (0 : E5) R)).toReal := by
  set L : ℝ := R + 1
  have hL : 0 < L := by linarith
  let box : Set E5 := {x : E5 | ∀ j : Fin 5, x.ofLp j ∈ Icc (-L) L}
  have hbox_compact : IsCompact box := by
    have h1 : box = (MeasurableEquiv.toLp 2 (Fin 5 → ℝ)) '' Set.pi Set.univ (fun _ => Icc (-L) L) := by
      ext x
      simp only [box, mem_ofPred_eq, mem_image, mem_univ_pi]
      exact ⟨fun hx => ⟨x.ofLp, hx, rfl⟩, fun ⟨y, hy, heq⟩ j => heq ▸ hy j⟩
    rw [h1]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : Fin 5 => ℝ))
  have hball_sub_box : Metric.ball (0 : E5) R ⊆ box := by
    intro x hx j
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hle : |x.ofLp j| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    rw [mem_Icc]
    have habs := abs_le.mp (le_trans hle hx.le)
    constructor <;> linarith
  set a : ℝ := 1 - ε
  set b : ℝ := ε / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := half_pos hε
  have hab1 : a + b < 1 := by dsimp [a, b]; linarith
  let Eu : E5 → ℝ := fun x => ‖fderiv ℝ u x‖ ^ 2 / 2 + (1 - u x ^ 2) ^ 2 / 4
  let Ev : E5 → ℝ := fun x => ‖fderiv ℝ (fun y => u y + φ y) x‖ ^ 2 / 2 + (1 - (u x + φ x) ^ 2) ^ 2 / 4
  let w : E5 → ℝ := fun x => clamp a b (u x + φ x)
  have hw_mem (x : E5) : w x ∈ Ioo (-1 : ℝ) 1 :=
    abs_lt.mp (lt_trans (clamp_abs_lt ha hb (u x + φ x)) hab1)
  have huv_diff : ContDiff ℝ 1 (fun y => u y + φ y) := (hu.regular.of_le (by norm_num)).add hφ
  have hw_fderiv (x : E5) :
      HasFDerivAt w (clampDeriv a b (u x + φ x) • fderiv ℝ (fun y => u y + φ y) x) x := by
    change HasFDerivAt (clamp a b ∘ fun y => u y + φ y) _ x
    exact (hasDerivAt_clamp ha hb (u x + φ x)).comp_hasFDerivAt x
      (huv_diff.differentiable one_ne_zero x).hasFDerivAt
  have hw_fderiv_eq (x : E5) :
      fderiv ℝ w x = clampDeriv a b (u x + φ x) • fderiv ℝ (fun y => u y + φ y) x :=
    (hw_fderiv x).fderiv
  have hw_cont : Continuous w :=
    continuous_iff_continuousAt.mpr fun x => (hw_fderiv x).continuousAt
  have hfu_cont : Continuous (fderiv ℝ u) := hu.regular.continuous_fderiv (by norm_num)
  have hfw_cont : Continuous (fderiv ℝ w) := by
    rw [show fderiv ℝ w = fun x => clampDeriv a b (u x + φ x) • fderiv ℝ (fun y => u y + φ y) x from
      funext hw_fderiv_eq]
    exact ((continuous_clampDeriv ha hb).comp huv_diff.continuous).smul
      (huv_diff.continuous_fderiv one_ne_zero)
  have hEu_cont : Continuous Eu :=
    ((continuous_norm.comp hfu_cont).pow 2 |>.div_const 2).add
      (((continuous_const.sub (hu.regular.continuous.pow 2)).pow 2).div_const 4)
  have hEv_cont : Continuous Ev :=
    ((continuous_norm.comp (huv_diff.continuous_fderiv one_ne_zero)).pow 2 |>.div_const 2).add
      (((continuous_const.sub (huv_diff.continuous.pow 2)).pow 2).div_const 4)
  let Ew : E5 → ℝ := fun x => ‖fderiv ℝ w x‖ ^ 2 / 2 + (1 - w x ^ 2) ^ 2 / 4
  have hEw_cont : Continuous Ew :=
    ((continuous_norm.comp hfw_cont).pow 2 |>.div_const 2).add
      (((continuous_const.sub (hw_cont.pow 2)).pow 2).div_const 4)
  let F : Fin 5 → E5 → ℝ := fun i x =>
    (∫ y in (0 : ℝ)..(u x), calP u i x y) - (∫ y in (0 : ℝ)..(w x), calP u i x y)
  let dF : Fin 5 → E5 → ℝ := fun i x =>
    calP u i x (u x) * fderiv ℝ u x (eb i) + (∫ y in (0 : ℝ)..(u x), calDP u i x y) -
      (calP u i x (w x) * fderiv ℝ w x (eb i) + (∫ y in (0 : ℝ)..(w x), calDP u i x y))
  have hdF_cont (i : Fin 5) : Continuous (dF i) := by
    have hpu_c : Continuous (fun x => calP u i x (u x)) :=
      (continuousOn_calP hu hpos hlim i).comp_continuous (continuous_id.prodMk hu.regular.continuous)
        fun x => ⟨mem_univ _, u_mem_Ioo hu hpos hlim x⟩
    have hpw_c : Continuous (fun x => calP u i x (w x)) :=
      (continuousOn_calP hu hpos hlim i).comp_continuous (continuous_id.prodMk hw_cont)
        fun x => ⟨mem_univ _, hw_mem x⟩
    have hdu_c : Continuous (fun x => fderiv ℝ u x (eb i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (eb i)).continuous.comp hfu_cont
    have hdw_c : Continuous (fun x => fderiv ℝ w x (eb i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (eb i)).continuous.comp hfw_cont
    have hiu_c : Continuous (fun x => ∫ y in (0 : ℝ)..(u x), calDP u i x y) :=
      continuous_integral_upper (continuousOn_calDP hu hpos hlim i) hu.regular.continuous
        (u_mem_Ioo hu hpos hlim)
    have hiw_c : Continuous (fun x => ∫ y in (0 : ℝ)..(w x), calDP u i x y) :=
      continuous_integral_upper (continuousOn_calDP hu hpos hlim i) hw_cont hw_mem
    exact ((hpu_c.mul hdu_c).add hiu_c).sub ((hpw_c.mul hdw_c).add hiw_c)
  have hF_deriv (i : Fin 5) (x : E5) :
      HasDerivAt (fun t : ℝ => F i (x + t • eb i)) (dF i x) 0 :=
    cal_flux_hasDerivAt hu hpos hlim hw_mem (fun y => (hw_fderiv y).differentiableAt) i x
  have hF_zero (i : Fin 5) (x : E5) (hbox : ∀ j : Fin 5, x.ofLp j ∈ Icc (-L) L)
      (hbdry : |x.ofLp i| = L) : F i x = 0 := by
    have hnorm_ge : R ≤ ‖x‖ := by
      have hle : |x.ofLp i| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      linarith
    have hφ0 : φ x = 0 := hvan x hnorm_ge
    have hu_le : |u x| ≤ a := le_trans (hM_bound x hbox) (by linarith)
    have hwx : w x = u x := by simp [w, hφ0, clamp_eq_self hu_le]
    simp [F, hwx]
  have hdiv_zero : ∫ x in box, ∑ i : Fin 5, dF i x = 0 := by
    rw [MeasureTheory.integral_finsetSum _ fun i _ =>
      (hdF_cont i).continuousOn.integrableOn_compact hbox_compact]
    exact Finset.sum_eq_zero fun i _ =>
      setIntegral_box_deriv_eq_zero hL i (F i) (dF i) (hdF_cont i) (hF_deriv i) (hF_zero i)
  have hpointwise (x : E5) : Eu x - Ew x ≤ ∑ i : Fin 5, dF i x := by
    have hsum_dF : ∑ i : Fin 5, dF i x =
        (∑ i : Fin 5, (fderiv ℝ u x (eb i)) ^ 2) -
        (∑ i : Fin 5, calP u i x (w x) * fderiv ℝ w x (eb i)) -
        ∑ i : Fin 5, (∫ y in (u x)..(w x), calDP u i x y) := by
      have hpu (i : Fin 5) : calP u i x (u x) = fderiv ℝ u x (eb i) := by
        simp [calP, shift_self hu hpos hlim x]
      have hint_split (i : Fin 5) :
          (∫ y in (0 : ℝ)..(u x), calDP u i x y) - (∫ y in (0 : ℝ)..(w x), calDP u i x y) =
            - (∫ y in (u x)..(w x), calDP u i x y) := by
        have hu_m := u_mem_Ioo hu hpos hlim x
        have hw_m := hw_mem x
        have hsub1 : uIcc (0 : ℝ) (u x) ⊆ Ioo (-1 : ℝ) 1 := by
          intro y hy; rw [mem_uIcc] at hy
          rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [hu_m.1], by linarith [hu_m.2]⟩
        have hsub2 : uIcc (u x) (w x) ⊆ Ioo (-1 : ℝ) 1 := by
          intro y hy; rw [mem_uIcc] at hy
          rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            exact ⟨by linarith [hu_m.1, hw_m.1], by linarith [hu_m.2, hw_m.2]⟩
        have h1 : IntervalIntegrable (fun y => calDP u i x y) volume 0 (u x) :=
          ((continuousOn_calDP hu hpos hlim i).comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y hy => ⟨mem_univ _, hsub1 hy⟩)).intervalIntegrable
        have h2 : IntervalIntegrable (fun y => calDP u i x y) volume (u x) (w x) :=
          ((continuousOn_calDP hu hpos hlim i).comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y hy => ⟨mem_univ _, hsub2 hy⟩)).intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
        ring
      calc
        ∑ i : Fin 5, dF i x
            = ∑ i : Fin 5, ((fderiv ℝ u x (eb i)) ^ 2 - calP u i x (w x) * fderiv ℝ w x (eb i) -
                (∫ y in (u x)..(w x), calDP u i x y)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              dsimp only [dF]
              rw [hpu i]
              have := hint_split i
              linarith
        _ = (∑ i : Fin 5, (fderiv ℝ u x (eb i)) ^ 2) -
              (∑ i : Fin 5, calP u i x (w x) * fderiv ℝ w x (eb i)) -
              ∑ i : Fin 5, (∫ y in (u x)..(w x), calDP u i x y) := by
              simp only [Finset.sum_sub_distrib]
    have hftc := cal_ftc_y hu hpos hlim x (hw_mem x)
    have hnu := norm_sq_clm_eq_sum (fderiv ℝ u x)
    have hnw := norm_sq_clm_eq_sum (fderiv ℝ w x)
    have hquad : ∑ i : Fin 5, calP u i x (w x) * fderiv ℝ w x (eb i) ≤
        (∑ i : Fin 5, (calP u i x (w x)) ^ 2 / 2) + (∑ i : Fin 5, (fderiv ℝ w x (eb i)) ^ 2 / 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (calP u i x (w x) - fderiv ℝ w x (eb i))]
    have hsum_div (f : Fin 5 → ℝ) : (∑ i : Fin 5, f i) / 2 = ∑ i : Fin 5, f i / 2 :=
      Finset.sum_div _ _ _
    have h2u : ∑ i : Fin 5, (fderiv ℝ u x (eb i)) ^ 2 =
        2 * ∑ i : Fin 5, (fderiv ℝ u x (eb i)) ^ 2 / 2 := by
      rw [← hsum_div]; ring
    dsimp only [Eu, Ew]
    rw [hnu, hnw, hsum_div, hsum_div]
    linarith [hsum_dF, hftc, hquad, h2u]
  have hzero_outside : ∀ x ∈ box \ Metric.ball (0 : E5) R, Eu x - Ew x = 0 := by
    rintro x ⟨hbox, hnb⟩
    have hxge : R ≤ ‖x‖ := by
      simpa [Metric.mem_ball, dist_zero_right] using hnb
    have hφ0 : φ x = 0 := hvan x hxge
    have hfφ0 : fderiv ℝ φ x = 0 := fderiv_eq_zero_of_vanish_outside_ball hR hφ hvan hxge
    have hux_lt : |u x| < a := lt_of_le_of_lt (hM_bound x hbox) (by linarith)
    have hwx : w x = u x := by simp [w, hφ0, clamp_eq_self hux_lt.le]
    have hcd1 : clampDeriv a b (u x + φ x) = 1 := by
      rw [hφ0, add_zero]
      exact clampDeriv_eq_one_on (abs_le.mp hux_lt.le)
    have hfwx : fderiv ℝ w x = fderiv ℝ u x := by
      rw [hw_fderiv_eq x, hcd1, one_smul]
      have hadd : fderiv ℝ (fun y => u y + φ y) x = fderiv ℝ u x + fderiv ℝ φ x :=
        fderiv_add (hu.regular.differentiable (by norm_num) x) (hφ.differentiable one_ne_zero x)
      rw [hadd, hfφ0, add_zero]
    simp [Eu, Ew, hwx, hfwx]
  have hdiff_int_box : IntegrableOn (fun x => Eu x - Ew x) box volume :=
    (hEu_cont.sub hEw_cont).continuousOn.integrableOn_compact hbox_compact
  have hsum_dF_int_box : IntegrableOn (fun x => ∑ i : Fin 5, dF i x) box volume :=
    (continuous_finsetSum _ fun i _ => hdF_cont i).continuousOn.integrableOn_compact hbox_compact
  have hball_eq_box : ∫ x in Metric.ball (0 : E5) R, (Eu x - Ew x) =
      ∫ x in box, (Eu x - Ew x) := by
    have hdecomp : box = Metric.ball (0 : E5) R ∪ (box \ Metric.ball (0 : E5) R) :=
      (union_sdiff_cancel hball_sub_box).symm
    rw [hdecomp, MeasureTheory.setIntegral_union disjoint_sdiff_self_right
      (hbox_compact.measurableSet.diff Metric.isOpen_ball.measurableSet)
      (hdiff_int_box.mono_set hball_sub_box)
      (hdiff_int_box.mono_set sdiff_subset)]
    have hz : ∫ x in box \ Metric.ball (0 : E5) R, (Eu x - Ew x) = 0 :=
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero hzero_outside
    rw [hz, add_zero]
  have hEu_int_ball : IntegrableOn Eu (Metric.ball 0 R) volume :=
    (hEu_cont.continuousOn.integrableOn_compact hbox_compact).mono_set hball_sub_box
  have hEv_int_ball : IntegrableOn Ev (Metric.ball 0 R) volume :=
    (hEv_cont.continuousOn.integrableOn_compact hbox_compact).mono_set hball_sub_box
  have hEw_int_ball : IntegrableOn Ew (Metric.ball 0 R) volume :=
    (hEw_cont.continuousOn.integrableOn_compact hbox_compact).mono_set hball_sub_box
  have hEu_le_Ew : ∫ x in Metric.ball (0 : E5) R, Eu x ≤
      ∫ x in Metric.ball (0 : E5) R, Ew x := by
    have hle : ∫ x in Metric.ball (0 : E5) R, (Eu x - Ew x) ≤ 0 := by
      rw [hball_eq_box, ← hdiv_zero]
      exact MeasureTheory.setIntegral_mono_on hdiff_int_box hsum_dF_int_box
        hbox_compact.measurableSet fun x _ => hpointwise x
    rw [MeasureTheory.integral_sub hEu_int_ball hEw_int_ball] at hle
    linarith
  have hEw_le_Ev (x : E5) : Ew x ≤ Ev x + ε ^ 2 := by
    have hcd := clampDeriv_bounds (a := a) hb (u x + φ x)
    have hgrad : ‖fderiv ℝ w x‖ ^ 2 ≤ ‖fderiv ℝ (fun y => u y + φ y) x‖ ^ 2 := by
      rw [hw_fderiv_eq x, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcd.1]
      have h1 : clampDeriv a b (u x + φ x) * ‖fderiv ℝ (fun y => u y + φ y) x‖ ≤
          1 * ‖fderiv ℝ (fun y => u y + φ y) x‖ :=
        mul_le_mul_of_nonneg_right hcd.2 (norm_nonneg _)
      rw [one_mul] at h1
      have hnn : 0 ≤ clampDeriv a b (u x + φ x) * ‖fderiv ℝ (fun y => u y + φ y) x‖ :=
        mul_nonneg hcd.1 (norm_nonneg _)
      exact sq_le_sq' (by linarith [norm_nonneg (fderiv ℝ (fun y => u y + φ y) x)]) h1
    have hpot : (1 - (w x) ^ 2) ^ 2 / 4 ≤ (1 - (u x + φ x) ^ 2) ^ 2 / 4 + ε ^ 2 := by
      by_cases hle : |u x + φ x| ≤ a
      · rw [show w x = u x + φ x from clamp_eq_self hle]
        nlinarith [sq_nonneg ε]
      · push Not at hle
        have hge := clamp_abs_ge_of_ge ha hb hle.le
        have hlt := clamp_abs_lt ha hb (u x + φ x)
        have hw_sq_ge : a ^ 2 ≤ (w x) ^ 2 := by
          rw [← sq_abs (w x)]
          exact sq_le_sq' (by linarith) hge
        have hw_sq_le : (w x) ^ 2 ≤ 1 := by
          rw [← sq_abs (w x)]
          simpa using sq_le_sq' (by linarith [abs_nonneg (w x)]) (le_of_lt (lt_trans hlt hab1))
        have h1mw : 0 ≤ 1 - (w x) ^ 2 := by linarith
        have h1mw_le : 1 - (w x) ^ 2 ≤ 2 * ε := by
          have : 1 - a ^ 2 = 2 * ε - ε ^ 2 := by dsimp [a]; ring
          nlinarith [sq_nonneg ε]
        have hsq : (1 - (w x) ^ 2) ^ 2 / 4 ≤ ε ^ 2 := by nlinarith
        have hnonneg : 0 ≤ (1 - (u x + φ x) ^ 2) ^ 2 / 4 := by positivity
        linarith
    dsimp only [Ew, Ev]
    linarith
  have hball_fin : volume (Metric.ball (0 : E5) R) < ⊤ := lt_of_le_of_lt (measure_mono hball_sub_box) hbox_compact.measure_lt_top
  have hconst_int : IntegrableOn (fun _ : E5 => ε ^ 2) (Metric.ball 0 R) volume :=
    integrableOn_const hball_fin.ne
  have hle2 : ∫ x in Metric.ball (0 : E5) R, Ew x ≤
      ∫ x in Metric.ball (0 : E5) R, (Ev x + ε ^ 2) :=
    MeasureTheory.setIntegral_mono_on hEw_int_ball (hEv_int_ball.add hconst_int)
      Metric.isOpen_ball.measurableSet fun x _ => hEw_le_Ev x
  rw [MeasureTheory.integral_add hEv_int_ball hconst_int, MeasureTheory.setIntegral_const,
    smul_eq_mul, Measure.real_def, mul_comm] at hle2
  exact le_trans hEu_le_Ew hle2

end DeGiorgiAAC

theorem OMA.solution : OMA.R_DeGiorgi_DeGiorgi_five_R1_H2_R1.H1 := by
  intro u hu hpos hlim R φ hφ hvan
  open DeGiorgiAAC Filter Topology MeasureTheory Set in
  by_cases hR : R ≤ 0
  · have hemp : Metric.ball (0 : E5) R = ∅ := Metric.ball_eq_empty.mpr hR
    simp [hemp]
  push Not at hR
  set L : ℝ := R + 1
  have hL : 0 < L := by linarith
  let box : Set E5 := {x : E5 | ∀ j : Fin 5, x.ofLp j ∈ Icc (-L) L}
  have hbox_compact : IsCompact box := by
    have h1 : box = (MeasurableEquiv.toLp 2 (Fin 5 → ℝ)) '' Set.pi Set.univ (fun _ => Icc (-L) L) := by
      ext x
      simp only [box, mem_ofPred_eq, mem_image, mem_univ_pi]
      exact ⟨fun hx => ⟨x.ofLp, hx, rfl⟩, fun ⟨y, hy, heq⟩ j => heq ▸ hy j⟩
    rw [h1]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : Fin 5 => ℝ))
  have hbox_ne : box.Nonempty := ⟨0, fun j => by simp [hL.le]⟩
  obtain ⟨x_max, _, hx_max⟩ :=
    hbox_compact.exists_isMaxOn hbox_ne (continuous_abs.comp hu.regular.continuous).continuousOn
  set M : ℝ := |u x_max|
  have hM_lt : M < 1 := abs_lt.mpr (u_mem_Ioo hu hpos hlim x_max)
  have hM_nonneg : 0 ≤ M := abs_nonneg _
  have hM_bound : ∀ x : E5, (∀ j : Fin 5, x.ofLp j ∈ Icc (-L) L) → |u x| ≤ M :=
    fun x hx => hx_max hx
  by_contra hgt
  push Not at hgt
  set A := ∫ x in Metric.ball (0 : E5) R, (‖fderiv ℝ u x‖ ^ 2 / 2 + (1 - u x ^ 2) ^ 2 / 4)
  set B := ∫ x in Metric.ball (0 : E5) R,
    (‖fderiv ℝ (fun y => u y + φ y) x‖ ^ 2 / 2 + (1 - (u x + φ x) ^ 2) ^ 2 / 4)
  set V := (volume (Metric.ball (0 : E5) R)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  set ε : ℝ := min ((1 - M) / 2) (Real.sqrt ((A - B) / (2 * (V + 1))))
  have hε_pos : 0 < ε :=
    lt_min (by linarith) (Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith)))
  have hε_lt : ε < 1 - M := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_sq : ε ^ 2 ≤ (A - B) / (2 * (V + 1)) := by
    have h1 : ε ≤ Real.sqrt ((A - B) / (2 * (V + 1))) := min_le_right _ _
    have h2 : ε ^ 2 ≤ (Real.sqrt ((A - B) / (2 * (V + 1)))) ^ 2 :=
      sq_le_sq' (by linarith) h1
    rwa [Real.sq_sqrt (div_nonneg (by linarith) (by linarith))] at h2
  have hbound : A ≤ B + ε ^ 2 * V :=
    energy_le_add_eps hu hpos hlim hR hφ hvan hM_nonneg hM_bound hε_pos hε_lt
  have hsmall : ε ^ 2 * V ≤ (A - B) / 2 := by
    calc
      ε ^ 2 * V ≤ ((A - B) / (2 * (V + 1))) * V := mul_le_mul_of_nonneg_right hε_sq hV
      _ ≤ ((A - B) / (2 * (V + 1))) * (V + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) (by linarith))
      _ = (A - B) / 2 := by field_simp [show V + 1 ≠ 0 by linarith]
  linarith
