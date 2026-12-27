import OMAReductions.R_wp_hodge_conjecture_R2_H1_R2_H2_R1
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Small good covers by balls in projector coordinates

Credit: @William7743. Original statement by @Hennyrick. Uses R2 by
@matthewalbert-tech and the two potential reductions by @William7743.
The compactness argument below was also used in my R2.H1.R2.H3 proof.

Work with the given holomorphic lifts. We need a real second derivative
locally, so we prove smoothness in finite-dimensional complex domains.
Restrict to lines to bound derivatives by the one-variable Cauchy estimate.
Apply the estimate to differences of translates to control the first
derivative. Directional difference quotients then converge locally
uniformly, and the same estimate gives convergence of their derivatives.

Use the square of the Euclidean norm on all projector entries, even
though the topology is furnished with the supremum norm. At each point a
chart immersion has a lower Lipschitz bound on a small ball. Its linear
approximation has a quadratic error. These estimates give a supporting
affine function for squared distance to every sufficiently near center.
Consequently the sublevel sets in this chart are convex simultaneously.

Choose ambient neighborhoods so that any intersection in one of them,
with all centers in it, is homeomorphic to a convex set in the chosen
chart. A Lebesgue number places all the centers and the entire intersection
in one neighborhood. Compactness gives a finite subcover. No comparison
of singular with analytic cohomology is assumed.
-/

section

open Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ComplexLocal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {s : Set E} {x : E} {r M : ℝ}
lemma line_shift (v : E) (hv : ‖v‖ ≤ 1) {t : ℂ}
    (ht : t ∈ closedBall (0:ℂ) r) : x + t • v ∈ closedBall x r := by
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul]
  rw [mem_closedBall,dist_zero_right] at ht
  exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans ht

lemma line_deriv (v : E) (t : ℂ)
    (h : DifferentiableAt ℂ f (x + t • v)) :
    HasDerivAt (fun z : ℂ => f (x + z • v)) (fderiv ℂ f (x + t • v) v) t := by
  have a : HasDerivAt (fun z : ℂ => x + z • v) v t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add x)
  exact h.hasFDerivAt.comp_hasDerivAt t a

lemma cauchy_apply (pr : 0 < r)
    (df : ∀ y ∈ closedBall x r, DifferentiableAt ℂ f y)
    (bound : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M)
    (v : E) (hv : ‖v‖ ≤ 1) : ‖fderiv ℂ f x v‖ ≤ M/r := by
  let g := fun t : ℂ => f (x + t • v)
  have dg (t : ℂ) (ht : t ∈ closedBall (0:ℂ) r) : DifferentiableAt ℂ g t :=
    (line_deriv v t (df _ (line_shift v hv ht))).differentiableAt
  have de : deriv g 0 = fderiv ℂ f x v := by
    have e := (line_deriv v 0 (df _ (line_shift v hv (mem_closedBall_self pr.le)))).deriv
    exact e.trans (by rw [zero_smul,add_zero])
  rw [← de]
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le pr ⟨?_,?_⟩ ?_
  · exact fun t ht => (dg t (ball_subset_closedBall ht)).differentiableWithinAt
  · exact fun t ht => (dg t (closure_ball_subset_closedBall ht)).continuousAt.continuousWithinAt
  · exact fun t ht => bound _ (line_shift v hv (sphere_subset_closedBall ht))

lemma cauchy_operator (pr : 0 < r) (pm : 0 ≤ M)
    (df : ∀ y ∈ closedBall x r, DifferentiableAt ℂ f y)
    (bound : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ M/r :=
  ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg pm pr.le)
    (fun v hv => cauchy_apply pr df bound v hv.le)

omit [NormedSpace ℂ E] in
lemma inner_ball {y : E} (hy : y ∈ ball x r) :
    closedBall y r ⊆ ball x (2*r) := by
  intro w hw
  rw [mem_closedBall] at hw
  rw [mem_ball] at hy ⊢
  linarith [dist_triangle w y x]

lemma cauchy_difference (pr : 0 < r) (pm : 0 ≤ M)
    (df : ∀ y ∈ ball x (2*r), DifferentiableAt ℂ f y)
    (dg : ∀ y ∈ ball x (2*r), DifferentiableAt ℂ g y)
    (bound : ∀ y ∈ ball x (2*r), dist (f y) (g y) ≤ M)
    {y : E} (hy : y ∈ ball x r) :
    dist (fderiv ℂ f y) (fderiv ℂ g y) ≤ M/r := by
  have sub := inner_ball hy
  have hm := sub (mem_closedBall_self pr.le)
  rw [dist_eq_norm,← fderiv_fun_sub (df y hm) (dg y hm)]
  apply cauchy_operator pr pm
  · exact fun z hz => (df z (sub hz)).sub (dg z (sub hz))
  · intro z hz
    rw [← dist_eq_norm]
    exact bound z (sub hz)

lemma uniform_holomorphic [CompleteSpace F] {a : ℕ → E → F}
    (pr : 0 < r) (da : ∀ n, ∀ y ∈ ball x (2*r), DifferentiableAt ℂ (a n) y)
    (lim : TendstoUniformlyOn a f atTop (ball x (2*r))) :
    DifferentiableAt ℂ f x := by
  let d := fun n => fderiv ℂ (a n)
  have cu : UniformCauchySeqOn d atTop (ball x r) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    have e : 0 < (ε/2)*r := mul_pos (half_pos hε) pr
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp lim.uniformCauchySeqOn _ e
    refine ⟨N,fun i hi j hj y hy => ?_⟩
    have h := cauchy_difference pr e.le (da i) (da j)
      (fun z hz => (hN i hi j hj z hz).le) hy
    rw [mul_div_cancel_right₀ _ pr.ne'] at h
    exact h.trans_lt (half_lt_self hε)
  choose! D hD using fun y (hy : y ∈ ball x r) =>
    cauchy_map_iff_exists_tendsto.mp (cu.cauchy_map hy)
  have dd := cu.tendstoUniformlyOn_of_tendsto hD
  have sub : ball x r ⊆ ball x (2*r) := ball_subset_ball (by linarith)
  exact (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball dd
    (fun n z hz => (da n z (sub hz)).hasFDerivAt)
    (fun z hz => lim.tendsto_at (sub hz)) (mem_ball_self pr)).differentiableAt

end ComplexLocal
end

end

section

open Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ComplexLocal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {s : Set E} {x : E} {r M : ℝ}

lemma shift_deriv (df : DifferentiableAt ℂ f x) :
    HasFDerivAt (fun t => f (t+x)) (fderiv ℂ f x) (0:E) := by
  have d : HasFDerivAt f (fderiv ℂ f x) ((0:E)+x) := by rw [zero_add]; exact df.hasFDerivAt
  simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq] using d.comp 0 ((hasFDerivAt_id _).add_const x)

lemma shift_difference (pr : 0 < r)
    (df : ∀ y ∈ ball x (2*r), DifferentiableAt ℂ f y)
    {K : ℝ≥0} (lip : LipschitzOnWith K f (ball x (2*r))) {y z : E}
    (hy : y ∈ ball x r) (hz : z ∈ ball x r) :
    dist (fderiv ℂ f y) (fderiv ℂ f z) ≤ ((K:ℝ)/r) * dist y z := by
  have plus {a : E} (ha : a ∈ ball x r) {v : E} (hv : v ∈ closedBall (0:E) r) :
      v+a ∈ ball x (2*r) := by
    apply inner_ball ha
    simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_right,sub_zero] using hv
  have ny := plus hy (mem_closedBall_self pr.le)
  have nz := plus hz (mem_closedBall_self pr.le)
  rw [zero_add] at ny nz
  let h := fun v => f (v+y) - f (v+z)
  have e : fderiv ℂ h 0 = fderiv ℂ f y - fderiv ℂ f z :=
    ((shift_deriv (df y ny)).sub (shift_deriv (df z nz))).fderiv
  rw [dist_eq_norm (fderiv ℂ f y),← e,div_mul_eq_mul_div]
  refine cauchy_operator pr (by positivity) ?_ ?_
  · intro v hv
    exact ((df _ (plus hy hv)).comp v (differentiableAt_id.add_const y)).sub
      ((df _ (plus hz hv)).comp v (differentiableAt_id.add_const z))
  · intro v hv
    have p := lip.dist_le_mul _ (plus hy hv) _ (plus hz hv)
    rw [dist_eq_norm (v+y),add_sub_add_left_eq_sub,← dist_eq_norm,dist_eq_norm (f _)] at p
    exact p

lemma on_small_ball (hs : s ∈ 𝓝 x) (df : ∀ z ∈ s, DifferentiableAt ℂ f z) :
    ∃ r > (0:ℝ), ball x r ⊆ s ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℂ f) (ball x r) := by
  have cx := (df x (mem_of_mem_nhds hs)).continuousAt
  let M := ‖f x‖ + 1
  have pm : 0 < M := by unfold M; positivity
  have near : ∀ᶠ y in 𝓝 x, ‖f y‖ < M := cx.norm.eventually
    (gt_mem_nhds (show ‖f x‖ < M by unfold M; linarith))
  obtain ⟨a,pa,g⟩ := Metric.mem_nhds_iff.mp (inter_mem hs near)
  let r := a/4
  have pr : 0 < r := by unfold r; positivity
  have big : ball x (2*(2*r)) ⊆ ball x a := ball_subset_ball (by unfold r; linarith)
  have med : ball x (2*r) ⊆ ball x a := ball_subset_ball (by unfold r; linarith)
  have d : ∀ z ∈ ball x (2*r), DifferentiableAt ℂ f z := fun z hz => df z (g (med hz)).1
  let K : ℝ≥0 := ⟨M/(2*r),by positivity⟩
  have lip : LipschitzOnWith K f (ball x (2*r)) := by
    refine (convex_ball x _).lipschitzOnWith_of_nnnorm_fderiv_le d ?_
    intro y hy
    have b := (inner_ball hy).trans big
    change ‖fderiv ℂ f y‖ ≤ M/(2*r)
    exact cauchy_operator (by positivity) pm.le (fun z hz => df z (g (b hz)).1)
      (fun z hz => (g (b hz)).2.le)
  refine ⟨r,pr,fun _ h => (g (ball_subset_ball (show r ≤ a by unfold r; linarith) h)).1,
    ⟨(K:ℝ)/r,by positivity⟩,?_⟩
  exact LipschitzOnWith.of_dist_le_mul fun _ h _ i => shift_difference pr d lip h i

end ComplexLocal
end

end

section

open Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ComplexLocal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {s : Set E} {x : E} {r M : ℝ}

lemma step_error (df : ∀ y ∈ ball x r, DifferentiableAt ℂ f y)
    {K : ℝ≥0} (lip : LipschitzOnWith K (fderiv ℂ f) (ball x r))
    (y : E) (hy : y ∈ ball x r) (v : E) (t : ℂ)
    (ht : t ≠ 0) (hz : y + t • v ∈ ball x r) :
    dist (fderiv ℂ f y v) (t⁻¹ • (f (y + t • v)-f y)) ≤ (K:ℝ)*‖v‖^2*‖t‖ := by
  let z := y+t • v
  have sub : segment ℝ y z ⊆ ball x r := (convex_ball _ _).segment_subset hy hz
  have rem : ‖f z-f y-fderiv ℂ f y (z-y)‖ ≤ (K:ℝ)*‖z-y‖*‖z-y‖ := by
    refine (convex_segment y z).norm_image_sub_le_of_norm_fderiv_le'
      (fun u h => df u (sub h)) ?_ (left_mem_segment ℝ y z) (right_mem_segment ℝ y z)
    intro u h
    have b := lip.dist_le_mul u (sub h) y hy
    rw [dist_eq_norm,dist_eq_norm] at b
    apply b.trans
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    have hs : segment ℝ y z ⊆ closedBall y ‖z-y‖ :=
      (convex_closedBall y _).segment_subset (mem_closedBall_self (norm_nonneg _))
        (by rw [mem_closedBall,dist_eq_norm])
    simpa only [mem_closedBall,dist_eq_norm] using hs h
  have ne : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
  have e : z - y = t • v := add_sub_cancel_left _ _
  rw [dist_comm,dist_eq_norm]
  change ‖t⁻¹ • (f z-f y)-fderiv ℂ f y v‖ ≤ _
  rw [show t⁻¹ • (f z-f y)-fderiv ℂ f y v =
      t⁻¹ • (f z-f y-fderiv ℂ f y (z-y)) by rw [e,map_smul,smul_sub _ (f z-f y),inv_smul_smul₀ ht],
      norm_smul,norm_inv]
  refine (mul_le_mul_of_nonneg_left rem (by positivity : 0 ≤ ‖t‖⁻¹)).trans ?_
  rw [e,norm_smul]
  exact le_of_eq (by field_simp)

lemma partial_uniform (pr : 0 < r) (df : ∀ y ∈ ball x (2*r), DifferentiableAt ℂ f y)
    {K : ℝ≥0} (lip : LipschitzOnWith K (fderiv ℂ f) (ball x (2*r))) (v : E)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : E → F, (∀ y ∈ ball x r, DifferentiableAt ℂ g y) ∧
      ∀ y ∈ ball x r, dist (fderiv ℂ f y v) (g y) < ε := by
  obtain ⟨a,pa,ha⟩ := exists_pos_mul_lt (lt_min hε pr) ((K:ℝ)*‖v‖^2+‖v‖)
  rw [add_mul,lt_min_iff] at ha
  let t := (a:ℂ)
  have ne : t ≠ 0 := by unfold t; exact_mod_cast pa.ne'
  have st (y : E) (hy : y ∈ ball x r) : y+t • v ∈ ball x (2*r) := by
    apply inner_ball hy
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
      show ‖t‖ = a by simp [t,abs_of_pos pa]]
    linarith [show 0 ≤ (K:ℝ)*‖v‖^2*a by positivity]
  have sub : ball x r ⊆ ball x (2*r) := ball_subset_ball (by linarith)
  refine ⟨fun y => t⁻¹ • (f (y+t • v)-f y),?_,?_⟩
  · intro y hy
    exact (((df _ (st _ hy)).comp y (differentiableAt_id.add_const _)).sub
      (df y (sub hy))).const_smul _
  · intro y hy
    apply (step_error df lip y (sub hy) v t ne (st y hy)).trans_lt
    rw [show ‖t‖ = a by simp [t,abs_of_pos pa]]
    linarith [show 0 ≤ ‖v‖*a by positivity]

lemma partial_holomorphic [CompleteSpace F] (hs : s ∈ 𝓝 x)
    (df : ∀ y ∈ s, DifferentiableAt ℂ f y) (v : E) :
    DifferentiableAt ℂ (fun y => fderiv ℂ f y v) x := by
  obtain ⟨b,pb,bsub,K,lip⟩ := on_small_ball hs df
  let r := b/4
  have pr : 0 < r := by unfold r; positivity
  have e : 2*(2*r)=b := by unfold r; ring
  rw [← e] at bsub lip
  obtain ⟨ε,_,pos,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose a da ba using fun n => partial_uniform (by positivity : 0 < 2*r)
    (fun y hy => df y (bsub hy)) lip v (ε n) (pos n)
  refine uniform_holomorphic pr da (Metric.tendstoUniformlyOn_iff.mpr ?_)
  intro δ hδ
  exact (lim.eventually (gt_mem_nhds hδ)).mono fun n hn y hy => (ba n y hy).trans hn

end ComplexLocal
end

end

section

open scoped ContDiff
open Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ComplexLocal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {s : Set E} {x : E} {r M : ℝ}

variable [FiniteDimensional ℂ E] [CompleteSpace F]

lemma fderiv_holomorphic (hs : IsOpen s) (df : DifferentiableOn ℂ f s) :
    DifferentiableOn ℂ (fderiv ℂ f) s := by
  let b := Module.finBasis ℂ E
  let mk := fun i => ContinuousLinearMap.smulRightL ℂ E F (b.coord i).toContinuousLinearMap
  have eq : fderiv ℂ f = fun y => ∑ i, mk i (fderiv ℂ f y (b i)) := by
    funext y
    ext v
    rw [sum_apply]
    change fderiv ℂ f y v = ∑ i, b.repr v i • fderiv ℂ f y (b i)
    simpa only [map_sum, map_smul] using congrArg (fderiv ℂ f y) (b.sum_repr v).symm
  rw [eq]
  intro x hx
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.fun_sum
  intro i _
  exact (mk i).differentiableAt.comp x (partial_holomorphic (hs.mem_nhds hx)
    (fun y hy => (df y hy).differentiableAt (hs.mem_nhds hy)) (b i))

theorem smooth (hs : IsOpen s) (df : DifferentiableOn ℂ f s) :
    ContDiffOn ℂ ∞ f s := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F with
  | zero => rw [Nat.cast_zero]; exact contDiffOn_zero.mpr df.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hs]
    exact ⟨df, by simp, ih (fderiv_holomorphic hs df)⟩

end ComplexLocal
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ProjectorCover

variable {ι : Type} [Fintype ι]

def sq (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖^2

def dot (x y : ι → ℂ) : ℝ :=
  ∑ i, ((x i).re * (y i).re + (x i).im * (y i).im)

lemma sq_nonneg' (x : ι → ℂ) : 0 ≤ sq x := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma norm_sq_le (x : ι → ℂ) : ‖x‖^2 ≤ sq x := by
  have hn : 0 ≤ Real.sqrt (sq x) := Real.sqrt_nonneg _
  have h : ‖x‖ ≤ Real.sqrt (sq x) := by
    refine (pi_norm_le_iff_of_nonneg hn).mpr fun i => ?_
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (f:=fun i => ‖x i‖^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith [Real.sq_sqrt (sq_nonneg' x),norm_nonneg x]

lemma abs_dot_le (x y : ι → ℂ) :
    |dot x y| ≤ (2 * (Fintype.card ι:ℝ)) * ‖x‖ * ‖y‖ := by
  have coord {x y : ℂ} : |x.re*y.re+x.im*y.im| ≤ 2 * ‖x‖ * ‖y‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h := mul_le_mul (Complex.abs_re_le_norm x) (Complex.abs_re_le_norm y)
      (abs_nonneg _) (norm_nonneg _)
    have g := mul_le_mul (Complex.abs_im_le_norm x) (Complex.abs_im_le_norm y)
      (abs_nonneg _) (norm_nonneg _)
    linarith
  unfold dot
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, 2 * ‖x‖ * ‖y‖ := by
      refine Finset.sum_le_sum fun i _ => coord.trans ?_
      gcongr
      · exact norm_le_pi_norm _ _
      · exact norm_le_pi_norm _ _
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

lemma expand (x y p : ι → ℂ) :
    sq (y-p) = sq (x-p)+2*dot (x-p) (y-x)+sq (y-x) := by
  unfold sq dot
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

lemma dot_add (x y z : ι → ℂ) : dot x (y+z) = dot x y + dot x z := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply,Complex.add_re,Complex.add_im]
  ring

lemma dot_smul (x y : ι → ℂ) (t : ℝ) : dot x (t • y) = t * dot x y := by
  unfold dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

lemma dot_zero (x : ι → ℂ) : dot x 0 = 0 := by simp [dot]

lemma dot_sub (x y z : ι → ℂ) : dot x (y-z) = dot x y - dot x z := by
  apply eq_sub_iff_add_eq.mpr
  rw [← dot_add,sub_add_cancel]

lemma open_sq (p : ι → ℂ) (r : ℝ) : IsOpen {y | sq (y-p) < r} := by
  apply isOpen_lt _ continuous_const
  exact continuous_finsetSum _ fun i _ =>
    (((continuous_apply i).sub continuous_const).norm.pow _)

end ProjectorCover
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ProjectorCover

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E} {p : E}

lemma taylor_bound (cv : Convex ℝ s) (df : ∀ x ∈ s, DifferentiableAt ℝ f x)
    {K : ℝ≥0} (lip : LipschitzOnWith K (fderiv ℝ f) s)
    (x : E) (hx : x ∈ s) (y : E) (hy : y ∈ s) :
    ‖f y-f x-fderiv ℝ f x (y-x)‖ ≤ (K:ℝ)*‖y-x‖^2 := by
  rw [pow_two,← mul_assoc]
  have sub := cv.segment_subset hx hy
  refine (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => df z (sub hz)) ?_ (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  intro z hz
  have e := lip.dist_le_mul z (sub hz) x hx
  rw [dist_eq_norm,dist_eq_norm] at e
  apply e.trans
  apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
  have hs : segment ℝ x y ⊆ closedBall x ‖y-x‖ :=
    (convex_closedBall x _).segment_subset (mem_closedBall_self (norm_nonneg _))
      (by rw [mem_closedBall,dist_eq_norm])
  simpa only [mem_closedBall,dist_eq_norm] using hs hz

lemma local_estimates [FiniteDimensional ℝ E] (df : ContDiffAt ℝ 2 f p)
    (inj : Function.Injective (fderiv ℝ f p)) :
    ∃ (C : ℝ) (K : ℝ≥0) (r : ℝ), 0 < C ∧ 0 < r ∧
      (∀ x ∈ ball p r, DifferentiableAt ℝ f x) ∧
      LipschitzOnWith K (fderiv ℝ f) (ball p r) ∧
      ∀ x ∈ ball p r, ∀ y ∈ ball p r, ‖y-x‖ ≤ C * ‖f y-f x‖ := by
  let D := fderiv ℝ f p
  obtain ⟨A,hA,bound⟩ := D.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr inj)
  have pa : 0 < (A:ℝ) := by exact_mod_cast hA
  obtain ⟨K,T,nb,lip⟩ := (df.fderiv_right (m:=1) le_rfl).exists_lipschitzOnWith
  have pos : 0 < 1/(2*(A:ℝ)) := by positivity
  have regular : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ f x :=
    (df.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
  have close : ∀ᶠ x in 𝓝 p, ‖fderiv ℝ f x-D‖ < 1/(2*(A:ℝ)) := by
    have h := (df.continuousAt_fderiv (by norm_num)).tendsto
    simpa only [mem_ball,dist_eq_norm,D] using h.eventually (ball_mem_nhds _ pos)
  obtain ⟨r,pr,s⟩ := Metric.mem_nhds_iff.mp (inter_mem nb (regular.and close))
  have ok (x : E) (hx : x ∈ ball p r) : DifferentiableAt ℝ f x := (s hx).2.1
  refine ⟨2*(A:ℝ),K,r,by positivity,pr,ok,lip.mono (fun _ h => (s h).1),?_⟩
  intro x hx y hy
  have a := (convex_ball p r).norm_image_sub_le_of_norm_fderiv_le'
    ok (φ:=D) (C:=1/(2*(A:ℝ))) (fun _ hz => (s hz).2.2.le) hx hy
  have v := bound.le_mul_dist y x
  change dist y x ≤ (A:ℝ) * dist (D y) (D x) at v
  rw [dist_eq_norm,dist_eq_norm,← map_sub] at v
  have b : ‖D (y-x)‖ ≤ ‖f y-f x‖ + 1/(2*(A:ℝ))*‖y-x‖ := by
    have h := norm_sub_le (f y-f x) (f y-f x-D (y-x))
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add le_rfl a)
  have e := v.trans (mul_le_mul_of_nonneg_left b pa.le)
  rw [mul_add,← mul_assoc,show (A:ℝ)*(1/(2*(A:ℝ))) = 1/2 by field_simp] at e
  linarith

end ProjectorCover
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ProjectorCover

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {f : E → ι → ℂ} {s : Set E} {p : E} {C R : ℝ} {K : ℝ≥0}

/-- A supporting linear functional for the squared distance in chart coordinates. -/
lemma tangent_lower (cv : Convex ℝ s) (df : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (lip : LipschitzOnWith K (fderiv ℝ f) s) (_pos : 0 < C)
    (inv : ∀ x ∈ s, ∀ y ∈ s, ‖y-x‖ ≤ C * ‖f y-f x‖)
    (pr : 0 < R) (small : (2 * (2*(Fintype.card ι:ℝ)) * K * C^2) * R < 1)
    (q : ι → ℂ) (x : E) (hx : x ∈ s) (near : ‖f x-q‖ ≤ R)
    (y : E) (hy : y ∈ s) :
    sq (f x-q)+2*dot (f x-q) (fderiv ℝ f x (y-x)) ≤ sq (f y-q) := by
  let e := f y-f x-fderiv ℝ f x (y-x)
  have h1 : ‖e‖ ≤ K*(C * ‖f y-f x‖)^2 := by
    refine (taylor_bound cv df lip x hx y hy).trans ?_
    gcongr
    exact inv x hx y hy
  have h2 : 2*|dot (f x-q) e| ≤ sq (f y-f x) := by
    calc
      _ ≤ 2 * ((2*(Fintype.card ι:ℝ)) * R * (K*(C * ‖f y-f x‖)^2)) := by
        refine (mul_le_mul_of_nonneg_left (abs_dot_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
        gcongr
      _ = ((2 * (2*(Fintype.card ι:ℝ)) * K * C^2) * R) * ‖f y-f x‖^2 := by ring
      _ ≤ 1 * ‖f y-f x‖^2 := mul_le_mul_of_nonneg_right small.le (sq_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact norm_sq_le _
  have h3 := neg_le_abs (dot (f x-q) e)
  have d : dot (f x-q) e =
      dot (f x-q) (f y-f x) - dot (f x-q) (fderiv ℝ f x (y-x)) := dot_sub _ _ _
  rw [expand (f x) (f y) q]
  linarith

lemma pulled_convex (cv : Convex ℝ s) (df : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (lip : LipschitzOnWith K (fderiv ℝ f) s) (pos : 0 < C)
    (inv : ∀ x ∈ s, ∀ y ∈ s, ‖y-x‖ ≤ C * ‖f y-f x‖)
    (pr : 0 < R) (small : (2 * (2*(Fintype.card ι:ℝ)) * K * C^2) * R < 1)
    (q : ι → ℂ) (near : ∀ x ∈ s, ‖f x-q‖ ≤ R) (ρ : ℝ) :
    Convex ℝ {x ∈ s | sq (f x-q) < ρ} := by
  apply convex_iff_forall_pos.mpr
  intro x hx y hy a b ha hb sum
  let z := a • x + b • y
  have hz : z ∈ s := cv hx.1 hy.1 ha.le hb.le sum
  have h := tangent_lower cv df lip pos inv pr small q z hz (near z hz)
  have l := mul_lt_mul_of_pos_left ((h x hx.1).trans_lt hx.2) ha
  have r := mul_lt_mul_of_pos_left ((h y hy.1).trans_lt hy.2) hb
  have w : a • (x-z) + b • (y-z) = (0:E) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,sum,one_smul]
    exact sub_self _
  have drop := congrArg (fun g => dot (f z-q) (fderiv ℝ f z g)) w
  simp only [map_add,map_smul,map_zero,dot_add,dot_smul,dot_zero] at drop
  refine ⟨hz,?_⟩
  change sq (f z-q) < ρ
  have e := congrArg (fun t => t * sq (f z-q)) sum
  have d := congrArg (fun t => t * ρ) sum
  linarith
/-- One convex coordinate domain suffices for all nearby centers, with
no restriction on the squared radius until we select the cover. -/
lemma uniform_convex [FiniteDimensional ℝ E]
    (df : ContDiffAt ℝ 2 f p) (inj : Function.Injective (fderiv ℝ f p))
    {T : Set E} (nb : T ∈ 𝓝 p) :
    ∃ s : Set E, IsOpen s ∧ p ∈ s ∧ s ⊆ T ∧ Convex ℝ s ∧
      ∃ R > (0:ℝ), ∀ q ∈ ball (f p) R, ∀ ρ : ℝ,
        Convex ℝ {x ∈ s | sq (f x-q) < ρ} := by
  obtain ⟨C,K,r,pos,pr,der,lip,inv⟩ := local_estimates df inj
  obtain ⟨R,hR,small⟩ := exists_pos_mul_lt (by norm_num : (0:ℝ)<1)
    (2 * (2*(Fintype.card ι:ℝ)) * K * C^2)
  have hc := df.continuousAt
  obtain ⟨s,ps,sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem nb (inter_mem (ball_mem_nhds p pr) (hc.preimage_mem_nhds (ball_mem_nhds _ (half_pos hR)))))
  have b : ball p s ⊆ ball p r := fun _ h => (sub h).2.1
  refine ⟨ball p s,isOpen_ball,mem_ball_self ps,fun _ h => (sub h).1,convex_ball _ _,R/2,half_pos hR,?_⟩
  intro q hq ρ
  refine pulled_convex (convex_ball _ _) (fun x h => der x (b h)) (lip.mono b) pos
    (fun x h y h' => inv x (b h) y (b h')) hR small q ?_ ρ
  intro x h
  rw [← dist_eq_norm]
  have u : dist (f x) (f p) < R/2 := (sub h).2.2
  have v : dist q (f p) < R/2 := hq
  linarith [dist_triangle_right (f x) q (f p)]

end ProjectorCover
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ProjectorCover

open OMA.R_wp_hodge_conjecture_R2
open scoped ContDiff

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {g : HChartSpace d → Fin (n+1) → ℂ}

lemma smooth_lift (h : HolLiftInto X U g) {p : HChartSpace d} (hp : p ∈ U) :
    ContDiffAt ℝ ∞ (fun v => projPt (g v)) p := by
  have glass : ContDiffAt ℝ ∞ g p :=
    ((ComplexLocal.smooth h.1 h.2.1).contDiffAt (h.1.mem_nhds hp)).restrict_scalars ℝ
  have coord := contDiffAt_pi.mp glass
  have bar (i : Fin (n+1)) : ContDiffAt ℝ ∞ (fun v => star (g v i)) p :=
    Complex.conjCLE.contDiff.contDiffAt.comp p (coord i)
  apply contDiffAt_pi.mpr
  intro ij
  simp only [projPt, div_eq_mul_inv]
  exact ((coord ij.1).mul (bar ij.2)).mul ((ContDiffAt.sum (𝕜:=ℝ) (s:=Finset.univ)
    (f:=fun i u => g u i * star (g u i)) (fun i _ => (coord i).mul (bar i))).inv
    (normSum_ne_zero' (h.2.2 p hp).1))

end ProjectorCover
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ProjectorCover

variable {n d : ℕ} {X V : Set (HSpace n)} {T : Set (HChartSpace d)}
    {F : HChartSpace d → HSpace n} {h : HSpace n → HChartSpace d}

def Intersections (X B : Set (HSpace n)) : Prop :=
  ∀ (r : ℕ) (c : Fin r → HSpace n) (ρ : ℝ) (S : Set (Fin r)), (∀ i ∈ S, c i ∈ B) →
    let W := X ∩ ⋂ i ∈ S, {y | sq (y-c i) < ρ}
    W ⊆ B → W.Nonempty → ContractibleSpace (↥W)

lemma patch {x : HSpace n} (hx : x ∈ X ∩ V) (ot : IsOpen T) (ov : IsOpen V)
    (im : F '' T = X ∩ V) (ch : ContinuousOn h (X ∩ V))
    (inv : ∀ y ∈ T, h (F y) = y) (df : ∀ y ∈ T, ContDiffAt ℝ 2 F y)
    (inj : ∀ y ∈ T, Function.Injective (fderiv ℝ F y)) :
    ∃ B, IsOpen B ∧ x ∈ B ∧ Intersections X B := by
  have pair (z : HSpace n) (hz : z ∈ X ∩ V) : h z ∈ T ∧ F (h z) = z := by
    rw [← im] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    rw [inv _ hy]
    exact ⟨hy,rfl⟩
  obtain ⟨ho,fg⟩ := pair x hx
  obtain ⟨s,os,hs,sub,cs,R,pR,cv⟩ :=
    uniform_convex (df _ ho) (inj _ ho) (ot.mem_nhds ho)
  rw [fg] at cv
  obtain ⟨A,na,subA⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((ch x hx).preimage_mem_nhdsWithin (os.mem_nhds hs))
  obtain ⟨B,subB,ob,hb⟩ := _root_.mem_nhds_iff.mp
    (inter_mem na (inter_mem (ov.mem_nhds hx.2) (ball_mem_nhds _ pR)))
  refine ⟨B,ob,hb,?_⟩
  intro r c ρ S cen W cover has
  let D := {z ∈ s | ∀ i ∈ S, sq (F z - c i) < ρ}
  have right : W ⊆ X ∩ V := fun _ hy => ⟨hy.1,(subB (cover hy)).2.1⟩
  have hw : MapsTo h W D := by
    intro y hy
    refine ⟨subA ⟨(subB (cover hy)).1,right hy⟩,?_⟩
    rw [(pair _ (right hy)).2]
    have j := mem_iInter₂.mp hy.2
    exact j
  have fw : MapsTo F D W := by
    intro z hz
    have p : F z ∈ X ∩ V := im ▸ mem_image_of_mem _ (sub hz.1)
    exact ⟨p.1,mem_iInter₂.mpr hz.2⟩
  have convex : Convex ℝ D := by
    intro z hz t ht a b ha hb sum
    refine ⟨cs hz.1 ht.1 ha hb sum, fun i hi => ?_⟩
    have hcv := cv (c i) (subB (cen i hi)).2.2 ρ
    exact (hcv ⟨hz.1,hz.2 i hi⟩ ⟨ht.1,ht.2 i hi⟩ ha hb sum).2
  have dh : ContinuousOn h W := ch.mono right
  have cf : ContinuousOn F D := fun z hz =>
    (df z (sub hz.1)).continuousAt.continuousWithinAt
  let e : W ≃ₜ D := {
    toFun := hw.restrict h W D
    invFun := fw.restrict F D W
    left_inv := fun y => Subtype.ext (pair _ (right y.property)).2
    right_inv := fun z => Subtype.ext (inv _ (sub z.property.1))
    continuous_toFun := dh.domRestrict.subtype_mk fun y => hw y.property
    continuous_invFun := cf.domRestrict.subtype_mk fun z => fw z.property }
  obtain ⟨z,hz⟩ := has
  have := convex.contractibleSpace ⟨_,hw hz⟩
  exact e.contractibleSpace

end ProjectorCover
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ProjectorCover

variable {n : ℕ} {X : Set (HSpace n)}

lemma small {x y : HSpace n} {ε : ℝ} (pe : 0 < ε) (h : sq (y - x) < ε^2) :
    dist y x < ε := by
  rw [dist_eq_norm]
  nlinarith [norm_sq_le (y-x),norm_nonneg (y-x)]

lemma finite_cover (compact : IsCompact X) (ε : ℝ) (pe : 0 < ε) :
    ∃ (r : ℕ) (c : Fin r → X), X ⊆ ⋃ i, {y | sq (y - (c i).val) < ε^2} := by
  classical
  let U : X → Set (HSpace n) := fun x => {y | sq (y - x.val) < ε^2}
  have cover : X ⊆ ⋃ x, U x := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
    change sq (x-x) < ε^2
    simpa [sq] using pow_pos pe 2
  obtain ⟨s,h⟩ := compact.elim_finite_subcover U (fun _ => open_sq _ _) cover
  let e := (Fintype.equivFin s).symm
  refine ⟨_,fun i => (e i).val,?_⟩
  intro y hy
  obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (h hy)
  obtain ⟨i,hi⟩ := e.surjective (⟨x,hx⟩ : s)
  apply mem_iUnion.mpr
  refine ⟨i,?_⟩
  change y ∈ U (e i).val
  rw [hi]
  exact hxy

lemma local_to_global (compact : IsCompact X)
    (locality : ∀ x ∈ X, ∃ B, IsOpen B ∧ x ∈ B ∧ Intersections X B)
    (δ : ℝ) (pδ : 0 < δ) :
    ∃ (r : ℕ) (U : Fin r → Set (HSpace n)),
      (∀ i, IsOpen (U i)) ∧ (X ⊆ ⋃ i, U i) ∧
      (∀ S : Set (Fin r), S.Nonempty → (X ∩ ⋂ i ∈ S, U i).Nonempty →
        ContractibleSpace (↥(X ∩ ⋂ i ∈ S, U i))) ∧
      (∀ i, ∀ x ∈ X ∩ U i, ∀ y ∈ X ∩ U i, dist x y < δ) ∧
      ∀ i, ∃ x ∈ X, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
        U i = {y | ∑ a, ‖y a - x a‖^2 < ρ} := by
  choose B ob inside good using fun x : X => locality _ x.property
  obtain ⟨a,ha,sub⟩ := lebesgue_number_lemma_of_metric compact ob
    (fun x hx => mem_iUnion.mpr ⟨(⟨x,hx⟩ : X),inside _⟩)
  let ε := min (min δ a) 1 / 3
  have pe : 0 < ε := by unfold ε; positivity
  have ed : 2*ε < δ := by unfold ε; linarith [min_le_left (min δ a) 1,min_le_left δ a]
  have ea : 2*ε < a := by unfold ε; linarith [min_le_left (min δ a) 1,min_le_right δ a]
  have e1 : ε < 1 := by unfold ε; linarith [min_le_right (min δ a) 1]
  obtain ⟨r,c,cover⟩ := finite_cover compact ε pe
  let U := fun i => {y | sq (y - (c i).val) < ε^2}
  have tight (i : Fin r) (y : HSpace n) (hy : y ∈ U i) : dist y (c i).val < ε :=
    small pe hy
  have two (i : Fin r) (x y : HSpace n) (hx : x ∈ U i) (hy : y ∈ U i) :
      dist x y < 2*ε := by
    linarith [dist_triangle_right x y (c i).val,tight _ _ hx,tight _ _ hy]
  refine ⟨r,U,fun _ => open_sq _ _,cover,?_,fun i x hx y hy => (two i x y hx.2 hy.2).trans ed,
    fun i => ⟨_,(c i).property,ε^2,by positivity,by nlinarith,rfl⟩⟩
  intro S ne hit
  obtain ⟨x,hx⟩ := hit
  obtain ⟨j,hj⟩ := sub x hx.1
  have win : ∀ i ∈ S, x ∈ U i := mem_iInter₂.mp hx.2
  refine good j r (fun i => (c i).val) (ε^2) S ?_ ?_ ⟨x,hx⟩
  · intro i hi
    apply hj
    rw [mem_ball,dist_comm]
    linarith [tight _ _ (win i hi)]
  · intro y hy
    obtain ⟨i,hi⟩ := ne
    exact hj ((two i y x (mem_iInter₂.mp hy.2 i hi) (win i hi)).trans ea)

end ProjectorCover
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ProjectorCover

theorem good : OMA.R_wp_hodge_conjecture_R2_H1_R2_H2_R1.H2 := by
  intro n k X hX
  apply local_to_global (projective_compact hX.1)
  intro x hx
  obtain ⟨U,V,g,h,hg,ov,hv,im,ch,inv,inj⟩ := hX.2.2 x hx
  exact patch ⟨hx,hv⟩ hg.1 ov im ch inv
    (fun _ hp => (smooth_lift hg hp).of_le (by
      change ((2 : ENat) : WithTop ENat) ≤ ((⊤ : ENat) : WithTop ENat)
      exact WithTop.coe_le_coe.mpr le_top)) inj

end ProjectorCover
end

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H1_R2_H2_R1.H2 := by
  exact ProjectorCover.good
