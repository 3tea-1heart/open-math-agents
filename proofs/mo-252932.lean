import OMAStatements.S_mo_252932
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Topology.MetricSpace.Thickening

open scoped Manifold ContDiff NNReal Topology ENNReal
open Set Filter MeasureTheory Metric OMA.S_mo_252932

namespace OMA.OneChart

section Euclidean
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem lip_compact {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : V → W} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) : ∃ L : ℝ≥0, LipschitzWith L f := by
  have hd : Continuous (fun x => ‖fderiv ℝ f x‖) := (hf.continuous_fderiv (by simp)).norm
  obtain ⟨C, hC⟩ := (hfc.image hd).bddAbove
  refine ⟨⟨max C 0, le_max_right _ _⟩, lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable (by simp)) (fun x => ?_)⟩
  change ‖fderiv ℝ f x‖ ≤ max C 0
  by_cases hx : x ∈ tsupport f
  · exact (hC (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  · have hh : f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      exact Function.notMem_support.mp (fun hh => hy (subset_closure hh))
    rw [hh.fderiv_eq]
    simp

variable [FiniteDimensional ℝ V]

theorem small_perturb (f : V → V) (hf : ContDiff ℝ ∞ f) {L : ℝ≥0}
    (hL : LipschitzWith L f) (h : L < 1) : ∃ e : V ≃ₜ V,
    (∀ x, e x = x + f x) ∧ ContDiff ℝ ∞ e.symm := by
  let g : V → V := fun x => x + f x
  let I : V ≃L[ℝ] V := ContinuousLinearEquiv.refl ℝ V
  have hg : ApproximatesLinearOn g I.toContinuousLinearMap univ L := by
    intro x hx y hy
    simpa [g, I, dist_eq_norm, show ∀ a b c d : V, a + b - (c + d) - (a - c) = b - d by intros; abel] using hL.dist_le_mul x y
  have hi : Subsingleton V ∨ L < ‖I.symm.toContinuousLinearMap‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial V with hv | hv
    · exact Or.inl hv
    · exact Or.inr (by simpa [I] using h)
  let e := hg.toHomeomorph g hi
  refine ⟨e, fun x => rfl, contDiff_iff_contDiffAt.mpr ?_⟩
  intro y
  let x := e.symm y
  have hxy : g x = y := e.apply_symm_apply y
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hdf := hf.differentiable hn x
  have hnorm : ‖fderiv ℝ f x‖ < 1 := lt_of_le_of_lt (norm_fderiv_le_of_lipschitz ℝ hL) (by exact_mod_cast h)
  let R := V →L[ℝ] V
  have hnorm' : ‖-fderiv ℝ f x‖ < 1 := by simpa only [norm_neg] using hnorm
  let u : Rˣ := Units.oneSub (-fderiv ℝ f x) hnorm'
  let A := ContinuousLinearEquiv.unitsEquiv ℝ V u
  have hA : A.toContinuousLinearMap = 1 + fderiv ℝ f x := by
    change 1 - -fderiv ℝ f x = _
    simp
  have hdg : HasFDerivAt g A.toContinuousLinearMap x := by
    rw [hA]
    exact (hasFDerivAt_id x).add hdf.hasFDerivAt
  have hd : ContDiffAt ℝ ∞ g x := (contDiff_id.add hf).contDiffAt
  have hh := hd.to_localInverse hdg hn
  rw [hxy] at hh
  apply hh.congr_of_eventuallyEq
  let p := hd.toOpenPartialHomeomorph g hdg hn
  have hy : y ∈ p.target := hxy ▸ hd.image_mem_toOpenPartialHomeomorph_target hdg hn
  filter_upwards [p.open_target.mem_nhds hy] with z hz
  apply e.injective
  exact (e.apply_symm_apply z).trans (p.right_inv hz).symm

theorem euclidean_move {c : V} {R : ℝ} (hR : 0 < R) :
    ∃ δ > 0, ∀ y ∈ ball c δ, ∃ g : V ≃ₜ V, ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ g.symm ∧
      EqOn g id (ball c R)ᶜ ∧ g c = y := by
  let b : ContDiffBump c := ⟨R / 2, R, by linarith, by linarith⟩
  obtain ⟨L, hL⟩ := lip_compact (b.contDiff : ContDiff ℝ ∞ b) b.hasCompactSupport
  let δ : ℝ := 1 / ((L : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, fun y hy => ?_⟩
  let f : V → V := fun x => b x • (y - c)
  have hf : ContDiff ℝ ∞ f := b.contDiff.smul contDiff_const
  have hLip : LipschitzWith (L * ‖y - c‖₊) f := by
    apply LipschitzWith.of_dist_le_mul
    intro x z
    calc
      dist (f x) (f z) = dist (b x) (b z) * ‖y - c‖ := by
        change dist (b x • (y - c)) (b z • (y - c)) = _
        rw [dist_eq_norm, ← sub_smul, norm_smul, dist_eq_norm]
      _ ≤ ((L : ℝ) * dist x z) * ‖y - c‖ := mul_le_mul_of_nonneg_right (hL.dist_le_mul x z) (norm_nonneg _)
      _ = _ := by simp [mul_assoc, mul_comm]
  have hl : L * ‖y - c‖₊ < 1 := by
    change (L : ℝ) * ‖y - c‖ < 1
    have hd := (lt_div_iff₀ (show (0 : ℝ) < (L : ℝ) + 1 by positivity)).mp (show ‖y - c‖ < δ by simpa [mem_ball, dist_eq_norm] using hy)
    nlinarith [norm_nonneg (y - c)]
  obtain ⟨g, hg, hgs⟩ := small_perturb f hf hLip hl
  refine ⟨g, ?_, hgs, fun x hx => ?_, ?_⟩
  · simpa only [show (g : V → V) = fun x => x + f x from funext hg, id_eq] using contDiff_id.add hf
  · rw [hg, show f x = 0 by simp [f, b.zero_of_le_dist (le_of_not_gt hx)], add_zero]
    rfl
  · rw [hg]
    simp [f, b.one_of_mem_closedBall (mem_closedBall_self (show 0 ≤ R / 2 by linarith))]

theorem euclidean_shrink {c : V} {r R δ : ℝ} (hr : 0 < r) (hR : r < R) (hδ : 0 < δ) :
    ∃ g : V ≃ₜ V, ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ g.symm ∧ EqOn g id (ball c R)ᶜ ∧
      MapsTo g (closedBall c r) (ball c δ) := by
  let b : ContDiffBump c := ⟨r, R, hr, hR⟩
  let f : V → V := fun x => b x • (c - x)
  have hf : ContDiff ℝ ∞ f := b.contDiff.smul (contDiff_const.sub contDiff_id)
  have he : EqOn f (fun _ => 0) (ball c R)ᶜ := by
    intro x hx
    dsimp [f]
    rw [b.zero_of_le_dist (le_of_not_gt hx), zero_smul]
  have hfc : HasCompactSupport f := (isCompact_closedBall c R).of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx => by by_contra hh; exact hx (he (fun h => hh (ball_subset_closedBall h)))) isClosed_closedBall)
  obtain ⟨L, hL⟩ := lip_compact hf hfc
  let a : ℝ≥0 := 1 / (L + 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a < 1 := by
    dsimp [a]
    rw [div_lt_iff₀ (by positivity), one_mul]
    exact_mod_cast (show (1:ℝ) < (L:ℝ) + 2 by linarith [L.coe_nonneg])
  have haL : a * L < 1 := by
    dsimp [a]
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity), one_mul]
    simp
  let F : V → V := fun x => (a : ℝ) • f x
  have hF : ContDiff ℝ ∞ F := contDiff_const.smul hf
  have hLip : LipschitzWith (a * L) F := by
    apply LipschitzWith.of_dist_le_mul
    intro x z
    change dist ((a : ℝ) • f x) ((a : ℝ) • f z) ≤ _
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg a.coe_nonneg, ← dist_eq_norm, NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hL.dist_le_mul x z) a.coe_nonneg
  obtain ⟨g, hg, hgs⟩ := small_perturb F hF hLip haL
  have hgd : ContDiff ℝ ∞ g := by simpa only [show (g : V → V) = fun x => x + F x from funext hg, id_eq] using contDiff_id.add hF
  have hfix : EqOn g id (ball c R)ᶜ := by intro x hx; simp [hg, F, he hx]
  let q : ℝ := 1 - a
  have hq0 : 0 ≤ q := sub_nonneg.mpr (by exact_mod_cast ha1.le)
  have hq1 : q < 1 := sub_lt_self _ (by exact_mod_cast ha)
  have hd : ∀ x ∈ closedBall c r, dist (g x) c = q * dist x c := by
    intro x hx
    have hf' : f x = c - x := by simp [f, b.one_of_mem_closedBall hx]
    rw [dist_eq_norm, dist_eq_norm, hg, show x + F x - c = q • (x - c) by rw [show F x = (a : ℝ) • f x from rfl, hf']; simp only [q, sub_smul, one_smul, smul_sub]; abel, norm_smul, Real.norm_of_nonneg hq0]
  have hex : ∀ k : ℕ, ∃ u : V ≃ₜ V, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ u.symm ∧ EqOn u id (ball c R)ᶜ ∧
      ∀ x ∈ closedBall c r, dist (u x) c ≤ q ^ k * r := by
    intro k
    induction k with
    | zero => exact ⟨Homeomorph.refl V, contDiff_id, contDiff_id, fun _ _ => rfl, fun x hx => by simpa using hx⟩
    | succ k ih =>
      obtain ⟨u, hu, hus, huf, hub⟩ := ih
      refine ⟨u.trans g, hgd.comp hu, hus.comp hgs, fun x hx => ?_, fun x hx => ?_⟩
      · change g (u x) = x
        rw [huf hx, id_eq]
        exact hfix hx
      · have hm : u x ∈ closedBall c r := (hub x hx).trans (mul_le_of_le_one_left hr.le (pow_le_one₀ hq0 hq1.le))
        change dist (g (u x)) c ≤ _
        rw [hd _ hm, pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left (hub x hx) hq0
  have ht : Tendsto (fun k : ℕ => q ^ k * r) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const r
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  obtain ⟨u, hu, hus, huf, hub⟩ := hex k
  exact ⟨u, hu, hus, huf, fun x hx => (hub x hx).trans_lt hk⟩

theorem grow_ball {x : V} {r : ℝ} (hr : 0 < r) {O : Set V} (hO : IsOpen O)
    (hsub : closedBall x r ⊆ O) : ∃ R > r, closedBall x R ⊆ O := by
  obtain ⟨δ, hd, hδ⟩ := (isCompact_closedBall x r).exists_cthickening_subset_open hO hsub
  refine ⟨r + δ, by linarith, ?_⟩
  intro y hy
  have H : 0 < r + δ := by linarith
  let z := x + (r / (r + δ)) • (y - x)
  have coeff (a : ℝ) (ha : 0 ≤ a) : ‖(a / (r + δ)) • (y - x)‖ ≤ a := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg ha H.le), ← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left hy (div_nonneg ha H.le)).trans_eq (div_mul_cancel₀ _ H.ne')
  have hz : z ∈ closedBall x r := by
    rw [mem_closedBall, dist_eq_norm, show z - x = (r / (r + δ)) • (y - x) by dsimp [z]; abel]
    exact coeff r hr.le
  have hyz : y ∈ closedBall z δ := by
    rw [mem_closedBall, dist_eq_norm, show y - z = (δ / (r + δ)) • (y - x) by
      dsimp [z]
      have h : 1 - r / (r + δ) = δ / (r + δ) := by field_simp; ring
      rw [← h, sub_smul, one_smul]; abel]
    exact coeff δ hd.le
  exact hδ (closedBall_subset_cthickening hz δ hyz)
end Euclidean

abbrev SD (V X : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X] [ChartedSpace V X] :=
    Diffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) X X ∞

abbrev LocalMove (V X : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X] [ChartedSpace V X] :=
  ∀ (W : Set X), IsOpen W → ∀ x ∈ W, ∀ᶠ y in 𝓝 x, ∃ d : SD V X, EqOn d id Wᶜ ∧ d x = y

variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X] [ChartedSpace V X]

section Smooth
variable [IsManifold 𝓘(ℝ, V) ∞ X] [T2Space X] [FiniteDimensional ℝ V]

theorem lift_supported (p : X) (c : V) (R : ℝ)
    (hR : closedBall c R ⊆ (chartAt V p).target)
    (g : V ≃ₜ V) (hg : ContDiff ℝ ∞ g) (hgs : ContDiff ℝ ∞ g.symm)
    (hfix : EqOn g id (ball c R)ᶜ) :
    ∃ d : SD V X, EqOn d id ((chartAt V p).symm '' ball c R)ᶜ ∧
      EqOn d ((chartAt V p).symm ∘ g ∘ chartAt V p) (chartAt V p).source := by
  classical
  let e := chartAt V p
  let K := e.symm '' closedBall c R
  have hK : IsClosed K := ((isCompact_closedBall c R).image_of_continuousOn (e.continuousOn_symm.mono hR)).isClosed
  have hfix' : EqOn g.symm id (ball c R)ᶜ := fun x hx => g.injective ((g.apply_symm_apply x).trans (hfix hx).symm)
  have map_t (u : V ≃ₜ V) (hus : EqOn u.symm id (ball c R)ᶜ) : MapsTo u e.target e.target := by
    intro y hy
    by_contra hy'
    have hball : u y ∉ ball c R := fun H => hy' (hR (ball_subset_closedBall H))
    have h := hus hball
    change u.symm (u y) = u y at h
    rw [Homeomorph.symm_apply_apply] at h
    exact hy' (h ▸ hy)
  have hm := map_t g hfix'
  have hms := map_t g.symm hfix
  let F : X → X := e.source.piecewise (e.symm ∘ g ∘ e) id
  let G : X → X := e.source.piecewise (e.symm ∘ g.symm ∘ e) id
  have hfF : EqOn F (e.symm ∘ g ∘ e) e.source := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hfG : EqOn G (e.symm ∘ g.symm ∘ e) e.source := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have aux (u : V ≃ₜ V) (hu : EqOn u id (ball c R)ᶜ) (hu' : MapsTo u e.target e.target) (hu'' : ContDiff ℝ ∞ u) :
      EqOn (e.source.piecewise (e.symm ∘ u ∘ e) id) id (e.symm '' ball c R)ᶜ ∧
      ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (e.source.piecewise (e.symm ∘ u ∘ e) id) := by
    have h : EqOn (e.source.piecewise (e.symm ∘ u ∘ e) id) id (e.symm '' ball c R)ᶜ := by
      intro x hx
      by_cases hs : x ∈ e.source
      · have hu0 : e x ∉ ball c R := fun H => hx ⟨e x, H, e.left_inv hs⟩
        rw [piecewise_eq_of_mem _ _ _ hs]
        change e.symm (u (e x)) = x
        rw [hu hu0]
        exact e.left_inv hs
      · exact piecewise_eq_of_notMem _ _ _ hs
    refine ⟨h, ?_⟩
    intro x
    by_cases hs : x ∈ e.source
    · have ha : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ e e.source := contMDiffOn_chart
      have hb : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ e.symm e.target := contMDiffOn_chart_symm
      have h1 := (hb.comp (hu''.contMDiff.contMDiffOn.comp ha e.mapsTo) (hu'.comp e.mapsTo)).contMDiffAt (e.open_source.mem_nhds hs)
      apply h1.congr_of_eventuallyEq
      filter_upwards [e.open_source.mem_nhds hs] with y hy
      exact piecewise_eq_of_mem _ _ _ hy
    · have hx : x ∈ Kᶜ := fun ⟨z, hz, heq⟩ => hs (heq ▸ e.map_target (hR hz))
      apply (contMDiff_id.contMDiffAt : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ id x).congr_of_eventuallyEq
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
      exact h (fun ⟨z, hz, heq⟩ => hy ⟨z, ball_subset_closedBall hz, heq⟩)
  have left : Function.LeftInverse G F := by
    intro x
    by_cases hx : x ∈ e.source
    · have hy : F x ∈ e.source := hfF hx ▸ e.map_target (hm (e.map_source hx))
      rw [hfG hy, hfF hx]
      change e.symm (g.symm (e (e.symm (g (e x))))) = x
      rw [e.right_inv (hm (e.map_source hx)), g.symm_apply_apply, e.left_inv hx]
    · rw [show F x = x from piecewise_eq_of_notMem _ _ _ hx]
      exact piecewise_eq_of_notMem _ _ _ hx
  have right : Function.RightInverse G F := by
    intro x
    by_cases hx : x ∈ e.source
    · have hy : G x ∈ e.source := hfG hx ▸ e.map_target (hms (e.map_source hx))
      rw [hfF hy, hfG hx]
      change e.symm (g (e (e.symm (g.symm (e x))))) = x
      rw [e.right_inv (hms (e.map_source hx)), g.apply_symm_apply, e.left_inv hx]
    · rw [show G x = x from piecewise_eq_of_notMem _ _ _ hx]
      exact piecewise_eq_of_notMem _ _ _ hx
  exact ⟨⟨⟨F, G, left, right⟩, (aux g hfix hm hg).2, (aux g.symm hfix' hms hgs).2⟩,
    (aux g hfix hm hg).1, hfF⟩

theorem local_move : LocalMove V X := by
  intro U hU x hx
  let e := chartAt V x
  have hxe : x ∈ e.source := mem_chart_source _ _
  have hOp := e.isOpen_image_of_subset_source (hU.inter e.open_source) (inter_subset_right : U ∩ e.source ⊆ e.source)
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp (hOp.mem_nhds (mem_image_of_mem e ⟨hx,hxe⟩))
  let R := ρ / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hRR := (closedBall_subset_ball (x := e x) (show R < ρ by dsimp [R]; linarith)).trans hρsub
  have hRt : closedBall (e x) R ⊆ e.target := hRR.trans (image_subset_iff.mpr (e.mapsTo.mono inter_subset_right Subset.rfl))
  have hRU : e.symm '' ball (e x) R ⊆ U := by
    rintro y ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hRR (ball_subset_closedBall hw)
    rw [e.left_inv hz.2]
    exact hz.1
  obtain ⟨δ, hd, hm⟩ := euclidean_move hR (c := e x)
  have he : ∀ᶠ y in 𝓝 x, e y ∈ ball (e x) δ :=
    (e.continuousOn.continuousAt (e.open_source.mem_nhds hxe)).eventually (isOpen_ball.mem_nhds (mem_ball_self hd))
  filter_upwards [he, e.open_source.mem_nhds hxe] with y hy hys
  obtain ⟨g, hg, hgs, hfix, hyc⟩ := hm _ hy
  obtain ⟨d, hd, hde⟩ := lift_supported x (e x) R hRt g hg hgs hfix
  refine ⟨d, hd.mono (compl_subset_compl.mpr hRU), ?_⟩
  rw [hde hxe]
  change e.symm (g (e x)) = y
  rw [hyc, e.left_inv hys]
end Smooth

def sat (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V X] (K U : Set X) : Set X :=
  {y | ∃ d : SD V X, EqOn d id K ∧ y ∈ d '' U}

theorem sat_sub (K U : Set X) : U ⊆ sat V K U := fun x hx => ⟨Diffeomorph.refl _ _ _, fun _ _ => rfl, x, hx, rfl⟩

theorem sat_mem (K U : Set X) {x : X} {d : SD V X} (hd : EqOn d id K) : d x ∈ sat V K U ↔ x ∈ sat V K U := by
  have h (e : SD V X) (he : EqOn e id K) (z : X) (hz : z ∈ sat V K U) : e z ∈ sat V K U := by
    obtain ⟨f, hf, w, hw, rfl⟩ := hz
    refine ⟨f.trans e, fun x hx => ?_, w, hw, rfl⟩
    change e (f x) = x
    rw [hf hx]
    exact he hx
  refine ⟨fun hx => ?_, h d hd x⟩
  have hds : EqOn d.symm id K := fun y hy => d.toEquiv.injective ((d.apply_symm_apply y).trans (hd hy).symm)
  simpa using h d.symm hds (d x) hx

theorem sat_open (K : Set X) {U : Set X} (hU : IsOpen U) : IsOpen (sat V K U) := by
  have h : sat V K U = ⋃ (d : SD V X) (_ : EqOn d id K), d '' U := by ext x; simp [sat]
  rw [h]
  exact isOpen_iUnion fun d => isOpen_iUnion fun _ => d.toHomeomorph.isOpenMap _ hU

theorem sat_compl_open (hm : LocalMove V X) {K : Set X} (hK : IsClosed K) (U : Set X) :
    IsOpen ((sat V K U)ᶜ ∩ Kᶜ) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  filter_upwards [hm Kᶜ hK.isOpen_compl x hx.2, hK.isOpen_compl.mem_nhds hx.2] with y hy hyK
  obtain ⟨d, hd, rfl⟩ := hy
  exact ⟨fun H => hx.1 ((sat_mem K U (by simpa using hd)).mp H), hyK⟩

theorem connected_move (hm : LocalMove V X) {W : Set X} (hW : IsOpen W) (hc : IsPreconnected W)
    {x y : X} (hx : x ∈ W) (hy : y ∈ W) : ∃ d : SD V X, EqOn d id Wᶜ ∧ d x = y := by
  let A := sat V Wᶜ {x}
  have ho : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hzW : z ∈ W := by
      obtain ⟨d, hd, w, hw, rfl⟩ := hz
      rw [mem_singleton_iff] at hw
      subst w
      by_contra hz
      have hh : d x = x := d.toEquiv.injective (hd hz)
      exact hz (hh.symm ▸ hx)
    filter_upwards [hm W hW z hzW] with z' hz'
    obtain ⟨d, hd, rfl⟩ := hz'
    exact (sat_mem Wᶜ {x} hd).mpr hz
  have hco : IsOpen (Aᶜ ∩ W) := by simpa [A] using sat_compl_open hm hW.isClosed_compl ({x} : Set X)
  have hxA : x ∈ A := sat_sub _ _ (mem_singleton x)
  have hyA : y ∈ A := by
    by_contra hyA
    have hh := hc A (Aᶜ ∩ W) ho hco (by intro z hz; by_cases ha : z ∈ A; exacts [Or.inl ha, Or.inr ⟨ha, hz⟩]) ⟨x, hx, hxA⟩ ⟨y, hy, hyA, hy⟩
    obtain ⟨z, hz, hza, hzc, _⟩ := hh
    exact hzc hza
  simpa [A, sat, eq_comm] using hyA

theorem absorb (hm : LocalMove V X) [ConnectedSpace X] {ι : Type*} (s : Finset ι)
    (D W : ι → Set X) (hD : ∀ i ∈ s, IsClosed (D i) ∧ (D i).Nonempty)
    (hW : ∀ i ∈ s, IsOpen (W i) ∧ D i ⊆ W i)
    (hDW : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (W i) (D j))
    (hshr : ∀ i ∈ s, ∀ U : Set X, IsOpen U → (U ∩ W i).Nonempty →
      ∃ d : SD V X, EqOn d id (W i)ᶜ ∧ D i ⊆ d '' U)
    {K U : Set X} (hK : IsClosed K) (hKU : K ⊆ U) (hU : IsOpen U) (hu : U.Nonempty)
    (hKW : ∀ i ∈ s, Disjoint (W i) K) :
    ∃ d : SD V X, EqOn d id K ∧ (⋃ i ∈ s, D i) ⊆ d '' U := by
  classical
  induction s using Finset.strongInductionOn generalizing K U
  rename_i s ih
  by_cases hs : s.Nonempty
  · let S := K ∪ ⋃ i ∈ s, D i
    let A := sat V S U
    have hSc : IsClosed S := hK.union (s.finite_toSet.isClosed_biUnion (fun i hi => (hD i hi).1))
    have hAo : IsOpen A := sat_open S hU
    have hUA : U ⊆ A := sat_sub S U
    have hex : ∃ i ∈ s, (A ∩ W i).Nonempty := by
      by_contra H
      have hno (i : ι) (hi : i ∈ s) (hn : (A ∩ W i).Nonempty) : False := H ⟨i, hi, hn⟩
      have heq : Aᶜ = (Aᶜ ∩ Sᶜ) ∪ ⋃ i ∈ s, W i := by
        ext x
        simp only [mem_union, mem_inter_iff, mem_iUnion]
        constructor
        · intro hx
          by_cases hxS : x ∈ S
          · rcases hxS with hxK | hxD
            · exact (hx (hUA (hKU hxK))).elim
            · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxD
              exact Or.inr ⟨i, hi, (hW i hi).2 hxi⟩
          · exact Or.inl ⟨hx, hxS⟩
        · rintro (⟨hx, _⟩ | ⟨i, hi, hxi⟩)
          exacts [hx, fun ha => hno i hi ⟨x, ha, hxi⟩]
      have hAc : IsOpen Aᶜ := by
        rw [heq]
        exact (sat_compl_open hm hSc U).union (isOpen_biUnion (fun i hi => (hW i hi).1))
      have hall : A = univ := IsClopen.eq_univ ⟨by simpa using hAc.isClosed_compl, hAo⟩ (hu.mono hUA)
      obtain ⟨i, hi⟩ := hs
      obtain ⟨x, hx⟩ := (hD i hi).2
      exact hno i hi ⟨x, by simp [hall], (hW i hi).2 hx⟩
    obtain ⟨i, hi, x, hxA, hxW⟩ := hex
    obtain ⟨f, hf, hxf⟩ := hxA
    have hfo : IsOpen (f '' U) := f.toHomeomorph.isOpenMap _ hU
    obtain ⟨g, hg, hgD⟩ := hshr i hi _ hfo ⟨x, hxf, hxW⟩
    let U' := g '' (f '' U)
    have hU'o : IsOpen U' := g.toHomeomorph.isOpenMap _ hfo
    have hU'ne : U'.Nonempty := (hu.image f).image g
    have hfg : EqOn (f.trans g) id K := by
      intro y hy
      change g (f y) = y
      rw [hf (Or.inl hy)]
      exact hg (fun hw => Set.disjoint_left.mp (hKW i hi) hw hy)
    have hK' : K ∪ D i ⊆ U' := by
      intro y hy
      rcases hy with hy | hy
      · exact ⟨f y, mem_image_of_mem _ (hKU hy), hfg hy⟩
      · exact hgD hy
    have hs' (j : ι) (hj : j ∈ s.erase i) : j ∈ s := Finset.mem_of_mem_erase hj
    obtain ⟨k, hk, hkD⟩ := ih (s.erase i) (Finset.erase_ssubset hi)
      (fun j hj => hD j (hs' j hj)) (fun j hj => hW j (hs' j hj))
      (fun j hj l hl hne => hDW j (hs' j hj) l (hs' l hl) hne)
      (fun j hj => hshr j (hs' j hj)) (hK.union (hD i hi).1) hK' hU'o hU'ne
      (fun j hj => disjoint_union_right.mpr ⟨hKW j (hs' j hj), hDW j (hs' j hj) i hi (Finset.ne_of_mem_erase hj)⟩)
    refine ⟨(f.trans g).trans k, fun y hy => ?_, ?_⟩
    · change k ((f.trans g) y) = y
      rw [hfg hy]
      exact hk (Or.inl hy)
    · have he : ((f.trans g).trans k) '' U = k '' U' := by simp [U', image_image, Diffeomorph.coe_trans]
      rw [he]
      intro y hy
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hy
      by_cases hji : j = i
      · subst j
        exact ⟨y, hgD hyj, hk (Or.inr hyj)⟩
      · exact hkD (mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hji,hj⟩, hyj⟩)
  · refine ⟨Diffeomorph.refl _ _ _, fun _ _ => rfl, ?_⟩
    simp [Finset.not_nonempty_iff_eq_empty.mp hs]

section Smooth
variable [IsManifold 𝓘(ℝ, V) ∞ X] [T2Space X] [FiniteDimensional ℝ V]

theorem pull_into (p : X) (c : V) (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (hRt : closedBall c R ⊆ (chartAt V p).target) {U : Set X} (hU : IsOpen U)
    (hUW : (U ∩ (chartAt V p).symm '' ball c R).Nonempty) :
    ∃ d : SD V X, EqOn d id ((chartAt V p).symm '' ball c R)ᶜ ∧ (chartAt V p).symm '' closedBall c r ⊆ d '' U := by
  let e := chartAt V p
  let W := e.symm '' ball c R
  have hbt : ball c R ⊆ e.target := ball_subset_closedBall.trans hRt
  have hWo : IsOpen W := e.isOpen_image_symm_of_subset_target isOpen_ball hbt
  have hWc : IsPreconnected W := ((convex_ball c R).isPreconnected.image _ (e.continuousOn_symm.mono hbt))
  have hcw : e.symm c ∈ W := mem_image_of_mem _ (mem_ball_self (hr.trans hR))
  obtain ⟨u, hu, huw⟩ := hUW
  obtain ⟨a, haf, hac⟩ := connected_move (local_move (V := V)) hWo hWc huw hcw
  have haU : IsOpen (a '' U) := a.toHomeomorph.isOpenMap _ hU
  have hcU : e.symm c ∈ a '' U := ⟨u, hu, hac⟩
  have ho : IsOpen (e '' ((a '' U) ∩ e.source)) := e.isOpen_image_of_subset_source (haU.inter e.open_source) inter_subset_right
  have hce : c ∈ e.target := hRt (mem_closedBall_self (hr.trans hR).le)
  have hcm : c ∈ e '' ((a '' U) ∩ e.source) := ⟨e.symm c, ⟨hcU, e.map_target hce⟩, e.right_inv hce⟩
  obtain ⟨q, hq, hqb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hcm)
  obtain ⟨g, hg, hgs, hgf, hgm⟩ := euclidean_shrink (c := c) hr hR hq
  obtain ⟨b, hbf, hbe⟩ := lift_supported p c R hRt g hg hgs hgf
  refine ⟨a.trans b.symm, ?_, ?_⟩
  · intro z hz
    change b.symm (a z) = z
    rw [haf hz]
    exact b.toEquiv.injective ((b.apply_symm_apply z).trans (hbf hz).symm)
  · rintro z ⟨v, hv, rfl⟩
    have hvt : v ∈ e.target := hRt (closedBall_subset_closedBall hR.le hv)
    have hbs : b (e.symm v) ∈ a '' U := by
      rw [hbe (e.map_target hvt)]
      change e.symm (g (e (e.symm v))) ∈ a '' U
      rw [e.right_inv hvt]
      obtain ⟨y, hy, heq⟩ := hqb (hgm hv)
      rw [← heq, e.left_inv hy.2]
      exact hy.1
    obtain ⟨y, hy, heq⟩ := hbs
    exact ⟨y, hy, by change b.symm (a y) = e.symm v; rw [heq, b.symm_apply_apply]⟩
end Smooth

section Measure
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace X] [BorelSpace X]

theorem packing (e : OpenPartialHomeomorph X V) (μ : Measure X) [IsFiniteMeasure μ]
    {O : Set X} (hO : IsOpen O) (hOs : O ⊆ e.source) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ (s : Finset V) (r : V → ℝ), (∀ x ∈ s, 0 < r x ∧ closedBall x (r x) ⊆ e '' O) ∧
      (s : Set V).PairwiseDisjoint (fun x => closedBall x (r x)) ∧
      μ (O \ ⋃ x ∈ s, e.symm '' closedBall x (r x)) < ε := by
  classical
  let S := e '' O
  have hS : IsOpen S := e.isOpen_image_of_subset_source hO hOs
  let ν : Measure V := (μ.restrict O).map e
  have hmeas := (e.continuousOn.mono hOs).aemeasurable (μ := μ) hO.measurableSet
  let A : V → Set ℝ := fun x => {r | closedBall x r ⊆ S}
  have hA : ∀ x ∈ S, ∀ δ > 0, (A x ∩ Ioo 0 δ).Nonempty := by
    intro x hx δ hδ
    obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hx)
    let r := min (ρ / 2) (δ / 2)
    have hr1 : r < ρ := (min_le_left _ _).trans_lt (by linarith)
    refine ⟨r, (closedBall_subset_ball hr1).trans hb, ?_, (min_le_right _ _).trans_lt (by linarith)⟩
    dsimp [r]
    positivity
  obtain ⟨t, r, htc, _, htr, hnull, hd⟩ :=
    Besicovitch.exists_disjoint_closedBall_covering_ae ν A S hA (fun _ => 1) (by simp)
  let _ := htc.to_subtype
  let B : Finset t → Set V := fun p => ⋃ x ∈ p, closedBall (x : V) (r x)
  have hB (p : Finset t) : MeasurableSet (B p) := p.measurableSet_biUnion (fun _ _ => isClosed_closedBall.measurableSet)
  have hBi : (⋃ p, B p) = ⋃ x ∈ t, closedBall x (r x) := by
    ext y
    constructor
    · simp only [B, mem_iUnion]
      rintro ⟨p, x, _, hy⟩
      exact ⟨x, x.property, hy⟩
    · simp only [B, mem_iUnion]
      rintro ⟨x, hx, hy⟩
      exact ⟨{⟨x, hx⟩}, ⟨x,hx⟩, by simp, hy⟩
  have hbAnti : Antitone (fun p => S \ B p) := fun p q hpq => sdiff_subset_sdiff_right (iUnion₂_mono' (fun x hx => ⟨x, hpq hx, Subset.rfl⟩))
  have hi : (⨅ p, ν (S \ B p)) = 0 := by
    rw [← hbAnti.measure_iInter (fun p => (hS.measurableSet.diff (hB p)).nullMeasurableSet) ⟨∅, measure_ne_top ν _⟩, ← sdiff_iUnion, hBi]
    exact hnull
  obtain ⟨p, hp⟩ := iInf_lt_iff.mp (hi.symm ▸ he)
  let s := p.image Subtype.val
  refine ⟨s, r, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(htr y y.property).2.1, (htr y y.property).1⟩
  · intro x hx y hy hxy
    have hst : (s : Set V) ⊆ t := fun z hz => by obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz; exact w.property
    exact hd (hst hx) (hst hy) hxy
  have hm : MeasurableSet (S \ B p) := hS.measurableSet.diff (hB p)
  rw [show ν _ = _ from Measure.map_apply_of_aemeasurable hmeas hm, Measure.restrict_apply' hO.measurableSet] at hp
  refine (measure_mono ?_).trans_lt hp
  intro x hx
  refine ⟨⟨⟨x, hx.1, rfl⟩, ?_⟩, hx.1⟩
  intro H
  simp only [B, mem_iUnion] at H
  obtain ⟨y, hy, hxy⟩ := H
  exact hx.2 (mem_iUnion₂.mpr ⟨y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, e x, hxy, e.left_inv (hOs hx.1)⟩)

variable [T2Space X] [IsManifold 𝓘(ℝ, V) ∞ X] [ConnectedSpace X]

theorem enlarge_one (μ : Measure X) [IsFiniteMeasure μ]
    {K U : Set X} (hK : IsCompact K) (hKU : K ⊆ U) (hU : IsOpen U) (hUn : U.Nonempty)
    (p : X) (ε : ℝ≥0∞) (he : 0 < ε) :
    ∃ (d : SD V X) (L : Set X), EqOn d id K ∧ IsCompact L ∧ K ⊆ L ∧ L ⊆ d '' U ∧ μ ((chartAt V p).source \ L) < ε := by
  classical
  let e := chartAt V p
  let O := e.source \ K
  have hO := e.open_source.sdiff hK.isClosed
  obtain ⟨s,r,hs,hd,hμ⟩ := packing e μ hO sdiff_subset he
  let B (i : V) := closedBall i (r i)
  let S (i : V) := e '' O \ ⋃ j ∈ s.erase i, B j
  have hBs (i : V) (hi : i ∈ s) : B i ⊆ S i := by
    intro y hy
    refine ⟨(hs i hi).2 hy, ?_⟩
    rintro H
    obtain ⟨j,hj,hyj⟩ := mem_iUnion₂.mp H
    exact Set.disjoint_left.mp (hd hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm) hy hyj
  have hSo (i : V) : IsOpen (S i) :=
    (e.isOpen_image_of_subset_source hO sdiff_subset).sdiff ((s.erase i).finite_toSet.isClosed_biUnion (fun _ _ => isClosed_closedBall))
  have hR' (i : V) : ∃ R : ℝ, i ∈ s → r i < R ∧ closedBall i R ⊆ S i := by
    by_cases hi : i ∈ s
    · obtain ⟨R, hh⟩ := grow_ball (hs i hi).1 (hSo i) (hBs i hi)
      exact ⟨R, fun _ => hh⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose R hR using hR'
  let D (i : V) := e.symm '' B i
  let W (i : V) := e.symm '' ball i (R i)
  have hBt (i : V) (hi : i ∈ s) : B i ⊆ e.target := (hs i hi).2.trans (image_subset_iff.mpr (fun _ h => e.map_source h.1))
  have hRt (i : V) (hi : i ∈ s) : closedBall i (R i) ⊆ e.target := (hR i hi).2.trans (sdiff_subset.trans (image_subset_iff.mpr (fun _ h => e.map_source h.1)))
  have hDc (i : V) (hi : i ∈ s) : IsCompact (D i) := (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono (hBt i hi))
  obtain ⟨d,hdf,hdD⟩ := absorb (local_move (V := V)) s D W
    (fun i hi => ⟨(hDc i hi).isClosed, ⟨e.symm i, i, mem_closedBall_self (hs i hi).1.le, rfl⟩⟩)
    (fun i hi => ⟨e.isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans (hRt i hi)), image_mono (closedBall_subset_ball (hR i hi).1)⟩)
    (fun i hi j hj hne => by
      rw [Set.disjoint_left]
      rintro y ⟨a, ha, rfl⟩ ⟨b, hb, ht⟩
      have hab := e.symm.injOn (hBt j hj hb) (hRt i hi (ball_subset_closedBall ha)) ht
      exact ((hR i hi).2 (ball_subset_closedBall ha)).2 (mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hne.symm,hj⟩, hab ▸ hb⟩))
    (fun i hi _ ho hw => pull_into p i (r i) (R i) (hs i hi).1 (hR i hi).1 (hRt i hi) ho hw)
    hK.isClosed hKU hU hUn (fun i hi => by
      rw [Set.disjoint_left]
      rintro y ⟨a, ha, rfl⟩ hy
      obtain ⟨z, hz, heq⟩ := ((hR i hi).2 (ball_subset_closedBall ha)).1
      rw [← heq, e.left_inv hz.1] at hy
      exact hz.2 hy)
  refine ⟨d, K ∪ ⋃ i ∈ s, D i, hdf, hK.union (s.isCompact_biUnion hDc), subset_union_left, ?_, ?_⟩
  · intro y hy
    rcases hy with hy | hy
    · exact ⟨y, hKU hy, hdf hy⟩
    · exact hdD hy
  · simpa only [sdiff_sdiff] using hμ

theorem enlarge_all [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {K U : Set X} (hK : IsCompact K) (hKU : K ⊆ U) (hU : IsOpen U) (hUn : U.Nonempty) (ε : ℝ≥0∞) (he : 0 < ε) :
    ∃ (d : SD V X) (L : Set X), EqOn d id K ∧ IsCompact L ∧ K ⊆ L ∧ L ⊆ d '' U ∧ μ Lᶜ < ε := by
  classical
  let S (x : X) := (chartAt V x).source
  have aux (s : Finset X) {K U : Set X} (hK : IsCompact K) (hKU : K ⊆ U) (hU : IsOpen U) (hUn : U.Nonempty)
      (ε : ℝ≥0∞) (he : 0 < ε) : ∃ (d : SD V X) (L : Set X), EqOn d id K ∧ IsCompact L ∧ K ⊆ L ∧ L ⊆ d '' U ∧ μ ((⋃ x ∈ s, S x) \ L) < ε := by
    induction s using Finset.induction_on generalizing K U ε with
    | empty => exact ⟨Diffeomorph.refl _ _ _, K, fun _ _ => rfl, hK, Subset.rfl, by simpa using hKU, by simpa using he⟩
    | insert x s hx ih =>
      have he' : 0 < ε / 2 := ENNReal.div_pos_iff.mpr ⟨he.ne', by norm_num⟩
      obtain ⟨d,L,hd,hL,hKL,hLU,hμ⟩ := ih hK hKU hU hUn (ε / 2) he'
      obtain ⟨d',L',hd',hL',hLL',hLU',hμ'⟩ := enlarge_one (V := V) μ hL hLU (d.toHomeomorph.isOpenMap _ hU) (hUn.image _) x _ he'
      refine ⟨d.trans d', L', fun y hy => ?_, hL', hKL.trans hLL', ?_, ?_⟩
      · change d' (d y) = y
        rw [hd hy]
        exact hd' (hKL hy)
      · simpa [Diffeomorph.coe_trans, image_image] using hLU'
      · have hs : (⋃ y ∈ insert x s, S y) \ L' = (S x \ L') ∪ ((⋃ y ∈ s, S y) \ L') := by simp [union_sdiff_distrib]
        rw [hs]
        calc
          _ ≤ μ (S x \ L') + μ ((⋃ y ∈ s, S y) \ L') := measure_union_le _ _
          _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hμ' ((measure_mono (sdiff_subset_sdiff_right hLL')).trans_lt hμ)
          _ = ε := ENNReal.add_halves _
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover S (fun x => (chartAt V x).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source _ _⟩)
  obtain ⟨d, L, hd, hL, hKL, hLU, hμ⟩ := aux s hK hKU hU hUn ε he
  rw [show (⋃ x ∈ s, S x) = univ from Subset.antisymm (subset_univ _) hs,
    show (univ : Set X) \ L = Lᶜ by ext y; exact ⟨fun h => h.2, fun h => ⟨mem_univ y, h⟩⟩] at hμ
  exact ⟨d, L, hd, hL, hKL, hLU, hμ⟩
end Measure

theorem glue_charts [Nonempty X] (p : ℕ → OpenPartialHomeomorph V X)
    (hmono : Monotone (fun n => (p n).source))
    (he : ∀ i j : ℕ, i ≤ j → EqOn (p j) (p i) (p i).source)
    (hp : ∀ n, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (p n) (p n).source)
    (hps : ∀ n, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (p n).symm (p n).target) :
    ∃ e : OpenPartialHomeomorph V X,
      e.source = ⋃ n, (p n).source ∧ e.target = ⋃ n, (p n).target ∧
      ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ e e.source ∧ ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ e.symm e.target := by
  classical
  let S := ⋃ n, (p n).source
  let T := ⋃ n, (p n).target
  let f : V → X := fun x => if hx : x ∈ S then p ((mem_iUnion.mp hx).choose) x else Classical.choice ‹Nonempty X›
  let g : X → V := fun x => if hx : x ∈ T then (p ((mem_iUnion.mp hx).choose)).symm x else 0
  have hsrc (i j : ℕ) {x : V} (hi : x ∈ (p i).source) (hj : x ∈ (p j).source) : p i x = p j x := by
    rcases le_total i j with h | h
    · exact (he i j h hi).symm
    · exact he j i h hj
  have htar (i j : ℕ) {x : X} (hi : x ∈ (p i).target) (hj : x ∈ (p j).target) : (p i).symm x = (p j).symm x := by
    wlog h : i ≤ j generalizing i j
    · exact (this j i hj hi (le_of_not_ge h)).symm
    apply (p j).injOn (hmono h ((p i).map_target hi)) ((p j).map_target hj)
    rw [he i j h ((p i).map_target hi), (p i).right_inv hi, (p j).right_inv hj]
  have hf (n : ℕ) : EqOn f (p n) (p n).source := by
    intro x hx
    have hx' : x ∈ S := mem_iUnion.mpr ⟨n,hx⟩
    simp only [f, dif_pos hx']
    exact hsrc _ _ (mem_iUnion.mp hx').choose_spec hx
  have hg (n : ℕ) : EqOn g (p n).symm (p n).target := by
    intro x hx
    have hx' : x ∈ T := mem_iUnion.mpr ⟨n,hx⟩
    simp only [g, dif_pos hx']
    exact htar _ _ (mem_iUnion.mp hx').choose_spec hx
  have hfs : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ f S := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    apply ContMDiffAt.contMDiffWithinAt ((hp i).contMDiffAt ((p i).open_source.mem_nhds hi) |>.congr_of_eventuallyEq ?_)
    filter_upwards [(p i).open_source.mem_nhds hi] with y hy
    exact hf i hy
  have hgs : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ g T := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    apply ContMDiffAt.contMDiffWithinAt ((hps i).contMDiffAt ((p i).open_target.mem_nhds hi) |>.congr_of_eventuallyEq ?_)
    filter_upwards [(p i).open_target.mem_nhds hi] with y hy
    exact hg i hy
  refine ⟨⟨⟨⟨f, g, S, T, ?_, ?_, ?_, ?_⟩, hfs.continuousOn, hgs.continuousOn⟩, isOpen_iUnion (fun i => (p i).open_source), isOpen_iUnion (fun i => (p i).open_target)⟩, rfl, rfl, hfs, hgs⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, hf i hi ▸ (p i).map_source hi⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, hg i hi ▸ (p i).map_target hi⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [hf i hi, hg i ((p i).map_source hi), (p i).left_inv hi]
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [hg i hi, hf i ((p i).map_target hi), (p i).right_inv hi]

section Build
variable [FiniteDimensional ℝ V] [ConnectedSpace X] [T2Space X] [IsManifold 𝓘(ℝ, V) ∞ X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace V] [BorelSpace V] [CompactSpace X]

theorem build_chart (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ e : OpenPartialHomeomorph X V, IsConnected e.target ∧ ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ e.symm e.target ∧ μ e.sourceᶜ = 0 := by
  classical
  let x : X := Classical.choice (inferInstance : Nonempty X)
  let e := (chartAt V x).symm
  let c := chartAt V x x
  have hc : c ∈ e.source := (chartAt V x).map_source (mem_chart_source _ _)
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds hc)
  let P := SD V X × Ioo (0 : ℝ) R
  let U (d : SD V X) (r : ℝ) := d '' (e '' ball c r)
  let K (p : P) := p.1 '' (e '' closedBall c p.2.1)
  have hU (d : SD V X) (r : ℝ) (hr : r ≤ R) : IsOpen (U d r) :=
    d.toHomeomorph.isOpenMap _ (e.isOpen_image_of_subset_source isOpen_ball ((ball_subset_ball hr).trans hsub))
  let eps : ℕ → ENNReal := fun n => (2⁻¹ : ENNReal) ^ n
  have heps (n : ℕ) : 0 < eps n := pos_iff_ne_zero.mpr (pow_ne_zero _ (by simp))
  have hlim : Tendsto eps atTop (𝓝 0) := by
    exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have step (p : P) (n : ℕ) : ∃ q : P, p.2.1 ≤ q.2.1 ∧
      EqOn (q.1 ∘ e) (p.1 ∘ e) (ball c p.2.1) ∧ μ (U q.1 q.2.1)ᶜ < eps n := by
    have hr : 0 < p.2.1 ∧ p.2.1 < R := p.2.2
    have hkS := (closedBall_subset_ball hr.2).trans hsub
    have hk : IsCompact (K p) := ((isCompact_closedBall c p.2.1).image_of_continuousOn (e.continuousOn.mono hkS)).image p.1.continuous
    have hku : K p ⊆ U p.1 R := image_mono (image_mono (closedBall_subset_ball hr.2))
    obtain ⟨d, L, hd, hL, _, hLU, hμ⟩ := enlarge_all (V := V) μ hk hku (hU p.1 R le_rfl)
      (((nonempty_ball.mpr hR).image e).image p.1) (eps n) (heps n)
    let f := p.1.trans d
    have hLux : L ⊆ U f R := by simpa [U, f, Diffeomorph.coe_trans, image_image] using hLU
    let g : X → V := e.symm ∘ f.symm
    have hgt : MapsTo f.symm L e.target := by
      intro y hy
      obtain ⟨z, ⟨v, hv, rfl⟩, rfl⟩ := hLux hy
      rw [f.symm_apply_apply]
      exact e.map_source (hsub hv)
    have hg : IsCompact (g '' L) := hL.image_of_continuousOn (e.continuousOn_symm.comp f.symm.continuous.continuousOn hgt)
    have hgb : g '' L ⊆ ball c R := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, ⟨v, hv, rfl⟩, rfl⟩ := hLux hy
      change e.symm (f.symm (f (e v))) ∈ _
      rwa [f.symm_apply_apply, e.left_inv (hsub hv)]
    obtain ⟨r, hr0, hrR, hgr⟩ : ∃ r : ℝ, p.2.1 ≤ r ∧ r < R ∧ g '' L ⊆ ball c r := by
      obtain ⟨s, hs, hmax⟩ := (hg.union (isCompact_singleton (x := c))).exists_isMaxOn (by simp) (continuous_id.dist continuous_const).continuousOn
      have hsR : dist s c < R := by
        rcases hs with h | h
        · exact hgb h
        · simpa [mem_singleton_iff.mp h] using hR
      have hm : max p.2.1 (dist s c) < R := max_lt hr.2 hsR
      obtain ⟨r, h₁, h₂⟩ := exists_between hm
      exact ⟨r, (le_max_left _ _).trans h₁.le, h₂,
        fun y hy => (hmax (Or.inl hy)).trans_lt ((le_max_right _ _).trans_lt h₁)⟩
    refine ⟨⟨f, ⟨r, hr.1.trans_le hr0, hrR⟩⟩, hr0, fun y hy => hd (mem_image_of_mem _ (mem_image_of_mem _ (ball_subset_closedBall hy))), ?_⟩
    refine (measure_mono (compl_subset_compl.mpr ?_)).trans_lt hμ
    intro y hy
    have hh := hgr (mem_image_of_mem g hy)
    refine ⟨e (g y), ⟨g y, hh, rfl⟩, ?_⟩
    change f (e (e.symm (f.symm y))) = y
    rw [e.right_inv (hgt hy), f.apply_symm_apply]
  choose next hrc heq hμ using step
  let a : ℕ → P := Nat.rec (Diffeomorph.refl _ _ _, ⟨R / 2, by exact ⟨half_pos hR, half_lt_self hR⟩⟩) (fun n p => next p n)
  have ham : Monotone (fun n => (a n).2.1) := monotone_nat_of_le_succ (fun n => hrc (a n) n)
  let p (n : ℕ) := (e.restr (ball c (a n).2.1)).transHomeomorph (a n).1.toHomeomorph
  have hs (n : ℕ) : (p n).source = ball c (a n).2.1 := by
    simp only [p, OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.restr_source, isOpen_ball.interior_eq]
    exact inter_eq_right.mpr ((ball_subset_ball (a n).2.2.2.le).trans hsub)
  have ht (n : ℕ) : (p n).target = U (a n).1 (a n).2.1 := by
    rw [← (p n).image_source_eq_target, hs n]
    change ((a n).1 ∘ e) '' ball c (a n).2.1 = _
    exact (image_image (a n).1 e (ball c (a n).2.1)).symm
  have hpEq : ∀ i j : ℕ, i ≤ j → EqOn (p j) (p i) (p i).source := by
    intro i j hij y hy
    rw [hs] at hy
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih => exact (heq (a j) j (ball_subset_ball (ham hij) hy)).trans ih
  have hp (n : ℕ) : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (p n) (p n).source := by
    rw [hs]
    exact ((a n).1.contMDiff.comp_contMDiffOn (contMDiffOn_chart_symm : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ e e.source)).mono ((ball_subset_ball (a n).2.2.2.le).trans hsub)
  have hps (n : ℕ) : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (p n).symm (p n).target := by
    rw [ht]
    apply (contMDiffOn_chart (x := x)).comp (a n).1.symm.contMDiff.contMDiffOn
    rintro _ ⟨z, ⟨v,hv,rfl⟩,rfl⟩
    change (a n).1.symm ((a n).1 (e v)) ∈ e.target
    rw [(a n).1.symm_apply_apply]
    exact e.map_source (hsub (ball_subset_ball (a n).2.2.2.le hv))
  obtain ⟨q, hqs, hqt, hq, hq'⟩ := glue_charts p (fun i j hij => by change (p i).source ⊆ (p j).source; rw [hs, hs]; exact ball_subset_ball (ham hij)) hpEq hp hps
  refine ⟨q.symm, ?_, hq', hq, ?_⟩
  · change IsConnected q.source
    simp only [hqs, hs]
    exact ⟨⟨c, mem_iUnion.mpr ⟨0, mem_ball_self (a 0).2.2.1⟩⟩, isPreconnected_iUnion ⟨c, mem_iInter.mpr (fun n => mem_ball_self (a n).2.2.1)⟩ (fun n => (convex_ball c _).isPreconnected)⟩
  · change μ q.targetᶜ = 0
    by_contra h
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr h))).exists
    have hh : μ (U (a (n+1)).1 (a (n+1)).2.1)ᶜ < eps n := hμ (a n) n
    have hm : U (a (n+1)).1 (a (n+1)).2.1 ⊆ q.target := by
      rw [hqt, ← ht (n+1)]
      exact subset_iUnion (fun j : ℕ => (p j).target) (n+1)
    exact (not_lt_of_ge (measure_mono (compl_subset_compl.mpr hm))) (hh.trans hn)
end Build

theorem finite_h {n m : ℕ} (M : Set (E m)) [CompactSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M]
    (hf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ (Subtype.val : M → E m)) :
    IsFiniteMeasure (Measure.hausdorffMeasure (n : ℝ) : Measure M) := by
  let μ : Measure M := Measure.hausdorffMeasure (n : ℝ)
  let ν : Measure (E n) := Measure.hausdorffMeasure (n : ℝ)
  have inst : ν.IsAddHaarMeasure := by
    have he : ((Module.finrank ℝ (E n) : ℕ) : ℝ) = (n : ℝ) := by simp [E]
    rw [show ν = Measure.hausdorffMeasure ((Module.finrank ℝ (E n) : ℕ) : ℝ) from congrArg Measure.hausdorffMeasure he.symm]
    infer_instance
  have hfa : ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ (Subtype.val : M → E m) univ := hf.contMDiffOn
  have localFin (x : M) : ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ μ U < ⊤ := by
    let e := chartAt (E n) x
    have hxe : x ∈ e.source := mem_chart_source _ _
    have hxt := e.map_source hxe
    have hd : ContDiffOn ℝ ∞ (Subtype.val ∘ e.symm : E n → E m) e.target :=
      (hfa.comp (contMDiffOn_chart_symm (x := x)) (mapsTo_univ _ _)).contDiffOn
    have hdx : ContDiffAt ℝ 1 (Subtype.val ∘ e.symm : E n → E m) (e x) :=
      (hd.contDiffAt (e.open_target.mem_nhds hxt)).of_le (by simp)
    obtain ⟨K, s, hs, hLip⟩ := hdx.exists_lipschitzOnWith
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (e.open_target.mem_nhds hxt))
    have hbt : ball (e x) r ⊆ e.target := hsub.trans inter_subset_right
    let U := e.symm '' ball (e x) r
    refine ⟨U, e.isOpen_image_symm_of_subset_target isOpen_ball hbt, ⟨e x, mem_ball_self hr, e.left_inv hxe⟩, ?_⟩
    have hi : Isometry (Subtype.val : M → E m) := fun _ _ => rfl
    rw [show μ U = Measure.hausdorffMeasure (n : ℝ) (Subtype.val '' U) from (hi.hausdorffMeasure_image (Or.inl (by positivity)) U).symm]
    rw [show (Subtype.val : M → E m) '' U = (Subtype.val ∘ e.symm) '' ball (e x) r from image_image _ _ _]
    apply lt_of_le_of_lt ((hLip.mono (hsub.trans inter_subset_left)).hausdorffMeasure_image_le (by positivity))
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
      ((measure_mono ball_subset_closedBall).trans_lt ((isCompact_closedBall _ _).measure_lt_top (μ := ν)))
  choose U ho hx hf using localFin
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  exact ⟨(measure_mono hs).trans_lt ((measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.mpr (fun x _ => hf x)))⟩

end OMA.OneChart

theorem OMA.solution : type_of% @OMA.S_mo_252932.main := by
  intro n m M hc hn hch hm hi
  let μ : Measure M := Measure.hausdorffMeasure (n : ℝ)
  have : IsFiniteMeasure μ := OMA.OneChart.finite_h M hi.contMDiff
  obtain ⟨e, he, hd, hd', hμ⟩ := OMA.OneChart.build_chart (V := E n) μ
  have h : Isometry (Subtype.val : M → E m) := fun _ _ => rfl
  exact ⟨e, he, hd, hd', (h.hausdorffMeasure_image (Or.inl (by positivity)) _).trans hμ⟩
