import OMAStatements.S_inverse_power_repulsion_fcc_best_crystal
import Mathlib

/-!
# Countable tests for inverse-power crystallization

Fix a rational exponent above three and a rational cell and motif of
density one. For every FCC cube of index radius N, find an index radius
M whose periodic partial sum is at least as large. All sums in these
tests are finite. The two radii need not agree. The lemma `finite_iff`
proves equivalence at a fixed configuration and exponent. In particular,
a tie between the full energies still allows each finite test to pass.

The passage to general configurations uses four facts proved below.

* Each shifted lattice series converges by the rank-three lattice bound.
* One row correction preserves exact covolume in rational approximants.
* For all sufficiently close approximants, every nonzero displacement
  retains at least half its length. The original terms times 2^s thus
  dominate the varying series, including all translates simultaneously.
* On compact exponent intervals above three, the two endpoint series
  together dominate the interaction terms.

The first test concerns single-site cells (cf. Luo and Wei,
arXiv:2609.17356, with half our exponent). The second treats cells
with multiple translates. Their real-coordinate limits include the HCP
geometry in Bétermin, Šamaj and Travěnec, arXiv:2107.14020,
equations (1.5)–(1.6), after rescaling to density one.
-/

-- Credit: @remuonageru

namespace OMA.R_inverse_power_repulsion_fcc_best_crystal_R1

open OMA.S_inverse_power_repulsion_fcc_best_crystal
open Filter
open scoped Topology

private lemma len_norm (u : Fin 3 → ℝ) :
    len u = ‖WithLp.toLp 2 u‖ := by
  rw [len, EuclideanSpace.norm_eq]
  simp

/-- Each translated copy of a full-rank lattice has a summable Riesz tail. -/
lemma summable_shift {s : ℝ} (hs : 3 < s) (g : Matrix (Fin 3) (Fin 3) ℝ)
    (hg : g.det ≠ 0) (y : Fin 3 → ℝ) :
    Summable fun v : Fin 3 → ℤ => len (y - latticePoint g v) ^ (-s) := by
  let e : (Fin 3 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (g.toLinearEquiv' (g.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hg))).trans
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm
  let b := (Pi.basisFun ℝ (Fin 3)).map e
  let L := Submodule.span ℤ (Set.range b)
  let z : (Fin 3 → ℤ) → L := fun v =>
    ⟨e (fun k => (v k : ℝ)), by
      refine (b.mem_span_iff_repr_mem ℤ _).mpr (fun i => ⟨v i, ?_⟩)
      simp [b]⟩
  have hi : Function.Injective z := by
    intro u v h
    have h' : (fun k => (u k : ℝ)) = fun k => (v k : ℝ) :=
      e.injective (congrArg Subtype.val h)
    funext k
    exact_mod_cast congrFun h' k
  have hr : -s < -(Module.finrank ℤ L : ℝ) := by
    rw [ZLattice.rank ℝ L]
    simpa using (neg_lt_neg hs)
  refine ((ZLattice.summable_norm_sub_rpow L _ hr (WithLp.toLp 2 y)).comp_injective hi).congr ?_
  intro v
  rw [Function.comp_apply, norm_sub_rev, len_norm]
  rfl

/-- Summability at any site, with the self-interaction excluded. -/
lemma summable_site {s : ℝ} (hs : 3 < s) {m : ℕ} (g : Matrix (Fin 3) (Fin 3) ℝ)
    (hg : g.det ≠ 0) (x : Fin m → Fin 3 → ℝ) (i : Fin m) :
    Summable (fun q : Fin m × (Fin 3 → ℤ) =>
      if x q.1 + latticePoint g q.2 = x i then 0
      else len (x i - (x q.1 + latticePoint g q.2)) ^ (-s)) := by
  refine (summable_prod_of_nonneg ?_).mpr ⟨fun j => ?_, .of_finite⟩
  · intro q
    simp only [Pi.zero_apply]
    split
    · exact le_rfl
    · exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
  · refine (summable_shift hs g hg (x i - x j)).congr ?_
    intro v
    simp only [sub_sub]
    split
    · rename_i h
      rw [h, sub_self]
      simp [len, Real.zero_rpow (show -s ≠ 0 by linarith)]
    · rfl

/-- The negative power on the interval between two exponents is bounded
by the sum at the endpoints, whichever side of one the distance is on. -/
private lemma endpoint_bound {r a b s : ℝ} (hr : 0 ≤ r) (ha : 3 < a)
    (hs : s ∈ Set.Icc a b) :
    ‖r ^ (-s)‖ ≤ r ^ (-a) + r ^ (-b) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr _)]
  rcases hr.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (show -s ≠ 0 by linarith [hs.1])]
    positivity
  rcases le_total 1 r with h1 | h1
  · exact le_add_of_le_of_nonneg
      (Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg hs.1)) (Real.rpow_nonneg hr _)
  · exact le_add_of_nonneg_of_le (Real.rpow_nonneg hr _)
      (Real.rpow_le_rpow_of_exponent_ge h h1 (neg_le_neg hs.2))

/-- Continuity of the averaged energy on the entire convergence range. -/
lemma continuous_periodic_energy {m : ℕ} (g : Matrix (Fin 3) (Fin 3) ℝ)
    (hg : g.det ≠ 0) (x : Fin m → Fin 3 → ℝ) :
    ContinuousOn (fun s => energy s g x) (Set.Ioi 3) := by
  intro s hs
  change 3 < s at hs
  obtain ⟨a, ha, hlt⟩ := exists_between hs
  let b := s + 1
  have hb : s < b := by unfold b; linarith
  have hcont : ContinuousOn (fun t => energy t g x) (Set.Icc a b) := by
    unfold energy
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => ?_)
    refine continuousOn_tsum ?_
      ((summable_site ha g hg x i).add (summable_site (hs.trans hb) g hg x i)) ?_
    · intro q
      by_cases h : x q.1 + latticePoint g q.2 = x i
      · simp only [if_pos h]
        exact continuousOn_const
      simp only [if_neg h]
      intro t ht
      have hn : -t ≠ 0 := by linarith [ht.1]
      exact ((Real.continuousAt_const_rpow' hn).comp
        (continuousAt_id.neg)).continuousWithinAt
    · intro q t ht
      split
      · simp
      · exact endpoint_bound (Real.sqrt_nonneg _) ha ht
  exact (hcont.continuousAt (Icc_mem_nhds hlt hb)).continuousWithinAt

/-- A finite FCC energy is continuous in the exponent. -/
private lemma continuous_fcc_sum (P : Finset (Fin 3 → ℤ)) :
    ContinuousOn (fun s : ℝ => ∑ v ∈ P,
      if v = 0 ∨ Odd (v 0 + v 1 + v 2) then 0
      else len (fun k => (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (v k : ℝ)) ^ (-s)) (Set.Ioi 3) := by
  apply continuousOn_finsetSum
  intro v _
  by_cases h : v = 0 ∨ Odd (v 0 + v 1 + v 2)
  · simp only [if_pos h]
    exact continuousOn_const
  simp only [if_neg h]
  intro s hs
  have hn : -s ≠ 0 := by change 3 < s at hs; linarith
  exact ((Real.continuousAt_const_rpow' hn).comp continuousAt_id.neg).continuousWithinAt

/-- A finite collection of periodic interactions never exceeds the full energy. -/
private lemma periodic_partial_le {m : ℕ} {s : ℝ} (hs : 3 < s)
    (g : Matrix (Fin 3) (Fin 3) ℝ) (hg : g.det ≠ 0) (x : Fin m → Fin 3 → ℝ)
    (Q : Finset (Fin m × (Fin 3 → ℤ))) :
    (m : ℝ)⁻¹ * (∑ i, ∑ q ∈ Q,
      if x q.1 + latticePoint g q.2 = x i then 0
      else len (x i - (x q.1 + latticePoint g q.2)) ^ (-s)) ≤ energy s g x := by
  unfold energy
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  refine (summable_site hs g hg x i).sum_le_tsum Q ?_
  intro q _
  split
  · exact le_rfl
  · exact Real.rpow_nonneg (Real.sqrt_nonneg _) _

/-- Approximate coordinates simultaneously by rational numbers. -/
private lemma rational_approx {ι κ : Type} (x : ι → κ → ℝ) :
    ∃ y : ℕ → ι → κ → ℚ, Tendsto (fun n i j => (y n i j : ℝ)) atTop (𝓝 x) := by
  choose u _ _ hu using (fun i j => Real.exists_seq_rat_strictAnti_tendsto (x i j))
  exact ⟨fun n i j => u i j n, tendsto_pi_nhds.mpr (fun i =>
    tendsto_pi_nhds.mpr fun j => hu i j)⟩

/-- Correct just one row of each rational approximant so that the
covolume is exactly the prescribed integer. The correction tends to one. -/
lemma rational_cell {m : ℕ} (g : Matrix (Fin 3) (Fin 3) ℝ)
    (hg : g.det ≠ 0) (hd : (m : ℝ) / |g.det| = 1) :
    ∃ B : ℕ → Matrix (Fin 3) (Fin 3) ℚ,
      Tendsto (fun n => (B n).map (Rat.cast : ℚ → ℝ)) atTop (𝓝 g) ∧
      ∀ᶠ n in atTop, |((B n).map (Rat.cast : ℚ → ℝ)).det| = (m : ℝ) := by
  obtain ⟨y, hy⟩ := rational_approx (fun i j => g i j)
  let A : ℕ → Matrix (Fin 3) (Fin 3) ℚ := fun n => Matrix.of (y n)
  let a := fun n => (A n).map (Rat.cast : ℚ → ℝ)
  have ha : Tendsto a atTop (𝓝 g) := hy
  have had : Tendsto (fun n => (a n).det) atTop (𝓝 g.det) :=
    (continuous_id.matrix_det.tendsto g).comp ha
  let c := fun n => (m : ℝ) / |(a n).det|
  have hc : Tendsto c atTop (𝓝 1) := by
    rw [← hd]
    exact tendsto_const_nhds.div had.abs (abs_ne_zero.mpr hg)
  let B := fun n => (A n).updateRow 0 (((m : ℚ) / |(A n).det|) • A n 0)
  have hB (n) : (B n).map (Rat.cast : ℚ → ℝ) = (a n).updateRow 0 (c n • a n 0) := by
    have hcast : ((A n).det : ℝ) = (a n).det := (Rat.castHom ℝ).map_det (A n)
    ext i j
    by_cases hi : i = 0
    · subst i
      simp [B, c, hcast, a]
    · simp [B, Matrix.updateRow_ne hi, a]
  refine ⟨B, ?_, ?_⟩
  · simp_rw [hB]
    have hu : Continuous fun p : Matrix (Fin 3) (Fin 3) ℝ × ℝ =>
        p.1.updateRow 0 (p.2 • p.1 0) :=
      continuous_fst.matrix_updateRow 0 (continuous_snd.smul
        (continuous_pi fun j => continuous_fst.matrix_elem 0 j))
    simpa [Function.comp_def] using (hu.tendsto (g, 1)).comp (ha.prodMk_nhds hc)
  · filter_upwards [had.eventually_ne hg] with n hn
    rw [hB, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, abs_mul]
    have hp : 0 ≤ c n := by unfold c; positivity
    rw [abs_of_nonneg hp]
    exact div_mul_cancel₀ _ (abs_ne_zero.mpr hn)

/-- A cell perturbation close to the identity distorts *every* vector
by at most one quarter of its length. -/
private lemma near_identity {A : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (ha : Tendsto A atTop (𝓝 1)) :
    ∀ᶠ n in atTop, ∀ u : Fin 3 → ℝ, 3 / 4 * len u ≤ len ((A n).mulVec u) := by
  let L : Matrix (Fin 3) (Fin 3) ℝ ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  have ht : Tendsto (fun n => ‖L (1 - A n)‖) atTop (𝓝 0) := by
    have hc := L.toLinearMap.continuous_of_finiteDimensional
    simpa [Function.comp_def] using
      ((hc.tendsto (1 - 1)).comp (tendsto_const_nhds.sub ha)).norm
  filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with n hn
  intro u
  have hp := (L (1 - A n)).le_opNorm (WithLp.toLp 2 u)
  change ‖WithLp.toLp 2 (((1 : Matrix (Fin 3) (Fin 3) ℝ) - A n).mulVec u)‖ ≤ _ at hp
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hp
  have hb := mul_le_mul_of_nonneg_right hn.le (norm_nonneg (WithLp.toLp 2 u))
  rw [len_norm, len_norm]
  have hr := norm_sub_norm_le (WithLp.toLp 2 u) (WithLp.toLp 2 ((A n).mulVec u))
  rw [← WithLp.toLp_sub] at hr
  linarith

private lemma len_continuous : Continuous len := by
  unfold len
  fun_prop

private lemma len_pos_iff (u : Fin 3 → ℝ) : 0 < len u ↔ u ≠ 0 := by
  rw [len_norm, norm_pos_iff]
  simp

/-- A positive gap from a shift to all lattice points different from it.
One absolutely convergent sum controls all the reciprocal distances. -/
private lemma gap_shift (g : Matrix (Fin 3) (Fin 3) ℝ) (hg : g.det ≠ 0)
    (y : Fin 3 → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Fin 3 → ℤ, y ≠ latticePoint g v →
      δ ≤ len (y - latticePoint g v) := by
  let f := fun v => len (y - latticePoint g v) ^ (-(4 : ℝ))
  have hf : Summable f := summable_shift (by norm_num) g hg y
  let B := max 1 (∑' v, f v)
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B⁻¹, inv_pos.mpr (by linarith), ?_⟩
  intro v hv
  have hd := (len_pos_iff _).mpr (sub_ne_zero.mpr hv)
  rcases le_total 1 (len (y - latticePoint g v)) with h | h
  · exact (inv_le_one_of_one_le₀ hB).trans h
  apply inv_le_of_inv_le₀ hd
  rw [← Real.rpow_neg_one]
  refine le_trans (b := f v) (Real.rpow_le_rpow_of_exponent_ge hd h (by norm_num)) ?_
  exact (hf.le_tsum v fun _ _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _).trans
    (le_max_right _ _)

private lemma len_bound (u v : Fin 3 → ℝ) : len u - len v ≤ len (u - v) := by
  simp only [len_norm, WithLp.toLp_sub]
  exact norm_sub_norm_le _ _

/-- Control all lattice translates when both the cell and the shift vary.
The estimate also holds for a zero initial displacement. -/
private lemma uniform_distance {g : Matrix (Fin 3) (Fin 3) ℝ}
    {a : ℕ → Matrix (Fin 3) (Fin 3) ℝ} {y : Fin 3 → ℝ} {z : ℕ → Fin 3 → ℝ}
    (hg : g.det ≠ 0) (ha : Tendsto a atTop (𝓝 g)) (hz : Tendsto z atTop (𝓝 y)) :
    ∀ᶠ n in atTop, ∀ v, len (y - latticePoint g v) / 2 ≤
      len (z n - latticePoint (a n) v) := by
  obtain ⟨δ, hδ, hgap⟩ := gap_shift g hg y
  let A := fun n => a n * g⁻¹
  have hA : Tendsto A atTop (𝓝 1) := by
    simpa [A, Matrix.mul_nonsing_inv g (isUnit_iff_ne_zero.mpr hg)] using
      (ha.mul (tendsto_const_nhds (x := g⁻¹)))
  have he : Tendsto (fun n => len ((A n).mulVec y - z n)) atTop (𝓝 0) := by
    have hlin : Continuous (fun B : Matrix (Fin 3) (Fin 3) ℝ => B.mulVec y) :=
      continuous_id.matrix_mulVec continuous_const
    simpa [Function.comp_def, len] using
      (len_continuous.tendsto _).comp (((hlin.tendsto 1).comp hA).sub hz)
  filter_upwards [near_identity hA,
    he.eventually (gt_mem_nhds (show 0 < δ / 4 by positivity))] with n hn hb
  intro v
  by_cases h : y = latticePoint g v
  · rw [h, sub_self]
    simp [len]
  have hm : A n * g = a n := by
    rw [show A n = a n * g⁻¹ from rfl, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.mpr hg), Matrix.mul_one]
  have hv : (A n).mulVec (latticePoint g v) = latticePoint (a n) v := by
    rw [latticePoint, Matrix.mulVec_mulVec, hm]
    rfl
  have hp := len_bound ((A n).mulVec (y - latticePoint g v)) (z n - latticePoint (a n) v)
  rw [Matrix.mulVec_sub, hv, sub_sub_sub_cancel_right] at hp
  have hn' := hn (y - latticePoint g v)
  rw [Matrix.mulVec_sub, hv] at hn'
  linarith [hgap v h]

private lemma interaction_unfold {s : ℝ} (hs : 3 < s) (u w z : Fin 3 → ℝ) :
    (if w + z = u then 0 else len (u - (w + z)) ^ (-s)) =
      len (u - w - z) ^ (-s) := by
  rw [sub_sub]
  split
  · rename_i h
    rw [h, sub_self]
    simp [len, Real.zero_rpow (show -s ≠ 0 by linarith)]
  · rfl

/-- Only the same site in the same cell contributes a zero displacement. -/
private lemma zero_displacement {m : ℕ} (g : Matrix (Fin 3) (Fin 3) ℝ) (hg : g.det ≠ 0)
    (x : Fin m → Fin 3 → ℝ)
    (hx : ∀ i j, i ≠ j → ∀ v : Fin 3 → ℤ, x i ≠ x j + latticePoint g v)
    (i j : Fin m) (v : Fin 3 → ℤ) (h : x i - x j = latticePoint g v) :
    i = j ∧ v = 0 := by
  have he : i = j := by
    by_contra hne
    apply hx i j hne v
    rw [← h]
    abel
  subst j
  rw [sub_self, latticePoint] at h
  have hv := congrArg (fun w => g⁻¹.mulVec w) h
  simp only [Matrix.mulVec_zero, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.mpr hg), Matrix.one_mulVec] at hv
  refine ⟨rfl, ?_⟩
  funext k
  simpa using (congrFun hv k).symm

private lemma eventually_separated {m : ℕ} {g : Matrix (Fin 3) (Fin 3) ℝ}
    {a : ℕ → Matrix (Fin 3) (Fin 3) ℝ} {x : Fin m → Fin 3 → ℝ}
    {z : ℕ → Fin m → Fin 3 → ℝ}
    (hg : g.det ≠ 0) (hx : ∀ i j, i ≠ j → ∀ v : Fin 3 → ℤ, x i ≠ x j + latticePoint g v)
    (ha : Tendsto a atTop (𝓝 g)) (hz : Tendsto z atTop (𝓝 x)) :
    ∀ᶠ n in atTop, ∀ i j, i ≠ j → ∀ v : Fin 3 → ℤ, z n i ≠ z n j + latticePoint (a n) v := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have h := uniform_distance hg ha ((tendsto_pi_nhds.mp hz i).sub (tendsto_pi_nhds.mp hz j))
  filter_upwards [h] with n hn
  intro hij v he
  have hp := (len_pos_iff _).mpr (sub_ne_zero.mpr
    (show x i - x j ≠ latticePoint g v from fun eq =>
      hij (zero_displacement g hg x hx i j v eq).1))
  have hc := (half_pos hp).trans_le (hn v)
  apply (len_pos_iff _).mp hc
  rw [he]
  abel

private lemma lattice_zero (g : Matrix (Fin 3) (Fin 3) ℝ) : latticePoint g 0 = 0 := by
  unfold latticePoint
  rw [show (fun k : Fin 3 => ((0 : Fin 3 → ℤ) k : ℝ)) = 0 by ext; simp, Matrix.mulVec_zero]

private lemma term_limit {m : ℕ} {g : Matrix (Fin 3) (Fin 3) ℝ}
    {a : ℕ → Matrix (Fin 3) (Fin 3) ℝ} {x : Fin m → Fin 3 → ℝ}
    {z : ℕ → Fin m → Fin 3 → ℝ}
    (hg : g.det ≠ 0) (hx : ∀ i j, i ≠ j → ∀ v : Fin 3 → ℤ, x i ≠ x j + latticePoint g v)
    (ha : Tendsto a atTop (𝓝 g)) (hz : Tendsto z atTop (𝓝 x))
    (i j : Fin m) (v : Fin 3 → ℤ) (s : ℝ) :
    Tendsto (fun n => len (z n i - z n j - latticePoint (a n) v) ^ (-s))
      atTop (𝓝 (len (x i - x j - latticePoint g v) ^ (-s))) := by
  by_cases h : x i - x j = latticePoint g v
  · obtain ⟨rfl, rfl⟩ := zero_displacement g hg x hx i j v h
    simp only [lattice_zero, sub_self]
    exact tendsto_const_nhds
  have hlin : Continuous (fun B : Matrix (Fin 3) (Fin 3) ℝ => latticePoint B v) :=
    continuous_id.matrix_mulVec continuous_const
  have hlim := ((tendsto_pi_nhds.mp hz i).sub (tendsto_pi_nhds.mp hz j)).sub
      ((hlin.tendsto g).comp ha)
  exact ((len_continuous.tendsto _).comp hlim).rpow_const
    (Or.inl ((len_pos_iff _).mpr (sub_ne_zero.mpr h)).ne')

/-- Continuity in the cell and motif at any non-degenerate configuration.
All varying terms are bounded by 2^s times their initial values. -/
lemma tendsto_periodic_energy {m : ℕ} {g : Matrix (Fin 3) (Fin 3) ℝ}
    {a : ℕ → Matrix (Fin 3) (Fin 3) ℝ} {x : Fin m → Fin 3 → ℝ}
    {z : ℕ → Fin m → Fin 3 → ℝ}
    (hg : g.det ≠ 0) (hx : ∀ i j, i ≠ j → ∀ v : Fin 3 → ℤ, x i ≠ x j + latticePoint g v)
    (ha : Tendsto a atTop (𝓝 g)) (hz : Tendsto z atTop (𝓝 x)) {s : ℝ} (hs : 3 < s) :
    Tendsto (fun n => energy s (a n) (z n)) atTop (𝓝 (energy s g x)) := by
  simp_rw [energy, interaction_unfold hs]
  refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ => ?_)
  have hsum := summable_site hs g hg x i
  simp_rw [interaction_unfold hs] at hsum
  refine tendsto_tsum_of_dominated_convergence
    (hsum.mul_left ((1/2 : ℝ) ^ (-s)))
    (fun q => term_limit hg hx ha hz i q.1 q.2 s) ?_
  have hd : ∀ᶠ n in atTop, ∀ j v, len (x i - x j - latticePoint g v) / 2 ≤
      len (z n i - z n j - latticePoint (a n) v) :=
    eventually_all.mpr fun j =>
      uniform_distance hg ha ((tendsto_pi_nhds.mp hz i).sub (tendsto_pi_nhds.mp hz j))
  filter_upwards [hd] with n hn
  rintro ⟨j, v⟩
  by_cases h : x i - x j = latticePoint g v
  · obtain ⟨rfl, rfl⟩ := zero_displacement g hg x hx i j v h
    simp [lattice_zero, len, Real.zero_rpow (show -s ≠ 0 by linarith)]
  have hp := (len_pos_iff _).mpr (sub_ne_zero.mpr h)
  have hnpos : 0 ≤ len (z n i - z n j - latticePoint (a n) v) := Real.sqrt_nonneg _
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnpos _),
    ← Real.mul_rpow (show (0 : ℝ) ≤ 1/2 by norm_num) hp.le, one_div, inv_mul_eq_div]
  exact Real.rpow_le_rpow_of_nonpos (half_pos hp) (hn j v) (by linarith)

/-- The FCC series is a subseries of the rescaled cubic lattice series. -/
lemma summable_fcc {s : ℝ} (hs : 3 < s) :
    Summable (fun v : Fin 3 → ℤ => if v = 0 ∨ Odd (v 0 + v 1 + v 2) then (0 : ℝ)
      else len (fun k => (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (v k : ℝ)) ^ (-s)) := by
  let c := (2 : ℝ) ^ (-(1 / 3 : ℝ))
  let g := c • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hg : g.det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_one]
    unfold c
    positivity
  refine Summable.of_nonneg_of_le ?_ ?_ (summable_shift hs g hg 0)
  · intro v
    split
    · exact le_rfl
    · exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
  intro v
  split
  · exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
  · have he : latticePoint g v = fun k => c * (v k : ℝ) := by
      simp [latticePoint, g, Matrix.smul_mulVec, Pi.smul_def]
    rw [he, zero_sub, len_norm, len_norm, WithLp.toLp_neg, norm_neg]

private lemma boxes_cofinal :
    Tendsto (fun n : ℕ => Finset.Icc (fun _ : Fin 3 => -(n : ℤ)) (fun _ => (n : ℤ)))
      atTop atTop := by
  refine tendsto_atTop.mpr fun P => ?_
  change ∀ᶠ n : ℕ in atTop, ∀ v ∈ P,
    v ∈ Finset.Icc (fun _ : Fin 3 => -(n : ℤ)) (fun _ => (n : ℤ))
  refine (eventually_all_finset P).mpr fun v _ => ?_
  have hb : ∀ᶠ n : ℕ in atTop, ∀ k, (v k).natAbs ≤ n :=
    eventually_all.mpr fun k => eventually_ge_atTop _
  filter_upwards [hb] with n hn
  refine Finset.mem_Icc.mpr ⟨fun k => ?_, fun k => ?_⟩
  · have := hn k
    change -(n : ℤ) ≤ v k
    omega
  · have := hn k
    change v k ≤ (n : ℤ)
    omega

/-- A finite FCC cube always omits a strictly positive term, even at
radius zero. This is why the finite tests need no numerical slack. -/
private lemma fcc_box_lt {s : ℝ} (hs : 3 < s) (n : ℕ) :
    (∑ v ∈ Finset.Icc (fun _ : Fin 3 => -(n : ℤ)) (fun _ => (n : ℤ)),
      if v = 0 ∨ Odd (v 0 + v 1 + v 2) then 0
      else len (fun k => (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (v k : ℝ)) ^ (-s)) < fccEnergy s := by
  let P := Finset.Icc (fun _ : Fin 3 => -(n : ℤ)) (fun _ => (n : ℤ))
  let w := fun _ : Fin 3 => 2 * ((n : ℤ) + 1)
  have hw : w ∉ P := by
    intro h
    have h₀ : 2 * ((n : ℤ) + 1) ≤ n := (Finset.mem_Icc.mp h).2 0
    omega
  have hne : w ≠ 0 := by
    intro h
    have h₀ : 2 * ((n : ℤ) + 1) = 0 := congrFun h 0
    omega
  have he : ¬ Odd (w 0 + w 1 + w 2) := by
    rw [Int.not_odd_iff_even]
    exact ⟨3 * ((n : ℤ) + 1), by unfold w; ring⟩
  unfold fccEnergy
  refine lt_of_lt_of_le ?_ ((summable_fcc hs).sum_le_tsum (insert w P) ?_)
  · rw [Finset.sum_insert hw, if_neg (not_or.mpr ⟨hne, he⟩)]
    apply lt_add_of_pos_left
    apply Real.rpow_pos_of_pos
    rw [len_pos_iff]
    intro hz
    apply hne
    funext j
    have h := congrFun hz j
    have hp := (Real.rpow_pos_of_pos (show (0:ℝ) < 2 by norm_num) (-(1/3:ℝ))).ne'
    simpa [hp] using h
  · intro v _
    split
    · exact le_rfl
    · exact Real.rpow_nonneg (Real.sqrt_nonneg _) _

/-- The exact test for one configuration and one exponent. Each compared
box may have its own radius M, with all motif sites included. -/
lemma finite_iff {m : ℕ} {s : ℝ} (hs : 3 < s) (g : Matrix (Fin 3) (Fin 3) ℝ)
    (hg : g.det ≠ 0) (x : Fin m → Fin 3 → ℝ) :
    fccEnergy s ≤ energy s g x ↔
    ∀ N : ℕ, ∃ M : ℕ,
      let P := Finset.Icc (fun _ : Fin 3 => -(N : ℤ)) (fun _ => (N : ℤ))
      let Q := Finset.Icc (fun _ : Fin 3 => -(M : ℤ)) (fun _ => (M : ℤ))
      (∑ v ∈ P, if v = 0 ∨ Odd (v 0 + v 1 + v 2) then 0
        else len (fun k => (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (v k : ℝ)) ^ (-s)) ≤
      (m : ℝ)⁻¹ * ∑ i, ∑ q ∈ Finset.univ ×ˢ Q,
        if x q.1 + latticePoint g q.2 = x i then 0
        else len (x i - (x q.1 + latticePoint g q.2)) ^ (-s) := by
  constructor
  · intro h N
    let box := fun n : ℕ => Finset.Icc (fun _ : Fin 3 => -(n : ℤ)) (fun _ => (n : ℤ))
    have hc : Tendsto (fun n => (Finset.univ : Finset (Fin m)) ×ˢ box n) atTop atTop := by
      refine tendsto_atTop.mpr fun S => ?_
      filter_upwards [tendsto_atTop.mp boxes_cofinal (S.image Prod.snd)] with n hn
      intro q hq
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hn (Finset.mem_image_of_mem _ hq)⟩
    have hlim : Tendsto (fun n => (m : ℝ)⁻¹ * ∑ i, ∑ q ∈ Finset.univ ×ˢ box n,
        if x q.1 + latticePoint g q.2 = x i then 0
        else len (x i - (x q.1 + latticePoint g q.2)) ^ (-s))
        atTop (𝓝 (energy s g x)) := by
      unfold energy
      refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ => ?_)
      exact (summable_site hs g hg x i).hasSum.comp hc
    obtain ⟨M, hM⟩ := (hlim.eventually_const_lt ((fcc_box_lt hs N).trans_le h)).exists
    exact ⟨M, hM.le⟩
  · intro h
    apply le_of_tendsto' ((summable_fcc hs).hasSum.comp boxes_cofinal)
    intro N
    obtain ⟨M, hM⟩ := h N
    exact hM.trans (periodic_partial_le hs g hg x _)
/-- A rational Bravais cell at a rational exponent. Match every FCC
box by some box in the covolume-one lattice. -/
def H1 : Prop :=
  ∀ (a : ℚ), 3 < a → ∀ B : Matrix (Fin 3) (Fin 3) ℚ,
  let g := B.map (Rat.cast : ℚ → ℝ)
  |g.det| = 1 →
  ∀ N : ℕ, ∃ M : ℕ,
    let P := Finset.Icc (fun _ : Fin 3 => -(N : ℤ)) (fun _ => (N : ℤ))
    let Q := Finset.Icc (fun _ : Fin 3 => -(M : ℤ)) (fun _ => (M : ℤ))
    (∑ v ∈ P, if v = 0 ∨ Odd (v 0 + v 1 + v 2) then 0
      else len (fun k => (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (v k : ℝ)) ^ (-(a : ℝ))) ≤
    ∑ v ∈ Q, if latticePoint g v = 0 then 0
      else len (latticePoint g v) ^ (-(a : ℝ))

/-- Multiple translates. The finite set of periodic terms may depend on
the finite FCC set, the configuration and the rational exponent. -/
def H2 : Prop :=
  ∀ (a : ℚ), 3 < a → ∀ (m : ℕ) (B : Matrix (Fin 3) (Fin 3) ℚ) (w : Fin m → Fin 3 → ℚ),
    let g := B.map (Rat.cast : ℚ → ℝ)
    let x := fun i j => (w i j : ℝ)
    2 ≤ m → g.det ≠ 0 →
    (∀ i j, i ≠ j → ∀ v : Fin 3 → ℤ, x i ≠ x j + latticePoint g v) →
    (m : ℝ) / |g.det| = 1 →
    ∀ N : ℕ, ∃ M : ℕ,
      let P := Finset.Icc (fun _ : Fin 3 => -(N : ℤ)) (fun _ => (N : ℤ))
      let Q := Finset.Icc (fun _ : Fin 3 => -(M : ℤ)) (fun _ => (M : ℤ))
      (∑ v ∈ P, if v = 0 ∨ Odd (v 0 + v 1 + v 2) then 0
        else len (fun k => (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (v k : ℝ)) ^ (-(a : ℝ))) ≤
      (m : ℝ)⁻¹ * ∑ i, ∑ q ∈ Finset.univ ×ˢ Q,
        if x q.1 + latticePoint g q.2 = x i then 0
        else len (x i - (x q.1 + latticePoint g q.2)) ^ (-(a : ℝ))

lemma rational_comparison (h₁ : H1) (h₂ : H2)
    {m : ℕ} (hm : 1 ≤ m) (g : Matrix (Fin 3) (Fin 3) ℝ) (hg : g.det ≠ 0)
    (x : Fin m → Fin 3 → ℝ)
    (hx : ∀ i j, i ≠ j → ∀ v : Fin 3 → ℤ, x i ≠ x j + latticePoint g v)
    (hd : (m : ℝ) / |g.det| = 1) (a : ℚ) (ha : 3 < a) :
    fccEnergy a ≤ energy a g x := by
  have h : 3 < (a : ℝ) := by exact_mod_cast ha
  obtain ⟨B, hB, hdet⟩ := rational_cell g hg hd
  obtain ⟨w, hw⟩ := rational_approx x
  let G := fun n => (B n).map (Rat.cast : ℚ → ℝ)
  let X := fun n i j => (w n i j : ℝ)
  refine ge_of_tendsto (tendsto_periodic_energy hg hx hB hw h) ?_
  filter_upwards [hdet, eventually_separated hg hx hB hw] with n hn hX
  change |(G n).det| = (m : ℝ) at hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hG : (G n).det ≠ 0 := abs_ne_zero.mp (hn ▸ hm'.ne')
  apply (finite_iff h (G n) hG (X n)).mpr
  rcases eq_or_lt_of_le hm with hm | hm
  · subst m
    intro N
    obtain ⟨M, hM⟩ := h₁ a ha (B n) (by simpa using hn) N
    refine ⟨M, ?_⟩
    simpa [len_norm, G] using hM
  · have hd' : (m : ℝ) / |(G n).det| = 1 := by rw [hn, div_self hm'.ne']
    exact h₂ a ha m (B n) (w n) hm hG hX hd'

theorem main : H1 → H2 → type_of% @OMA.S_inverse_power_repulsion_fcc_best_crystal.main := by
  intro h₁ h₂ s hs m g x hm hg hx hd
  -- Pass from rational exponents to every real exponent above three,
  -- first for each finite FCC sum, then exhaust the FCC series.
  apply (summable_fcc hs).tsum_le_of_sum_le
  intro P
  obtain ⟨u, _, hu, hlim⟩ := Real.exists_seq_rat_strictAnti_tendsto s
  have h₃ := (continuous_fcc_sum P).continuousAt (Ioi_mem_nhds hs)
  have h₄ := (continuous_periodic_energy g hg x).continuousAt (Ioi_mem_nhds hs)
  refine le_of_tendsto_of_tendsto (h₃.tendsto.comp hlim) (h₄.tendsto.comp hlim)
    (Eventually.of_forall fun n => ?_)
  have ht := hs.trans (hu n)
  refine le_trans ((summable_fcc ht).sum_le_tsum P ?_)
    (rational_comparison h₁ h₂ hm g hg x hx hd (u n) (by exact_mod_cast ht))
  intro v _
  split
  · exact le_rfl
  · exact Real.rpow_nonneg (Real.sqrt_nonneg _) _

end OMA.R_inverse_power_repulsion_fcc_best_crystal_R1
