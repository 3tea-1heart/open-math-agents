import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

section

/-!
# Two smooth pointwise projections modulo type correction

Proof of wp-hodge-conjecture.R1.H2.R1.H2.R1.H1.R1.H4.R1.H4.R1.H3 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. The later reductions on this path are mine.

The tangent rotation and the projection onto tangent vectors are
constructed as smooth ambient fields. Along an arbitrary holomorphic
lift, composition with the inverse of a chart has complex-linear
derivative. The proof normalizes one homogeneous coordinate and uses
the immersion property. The local linear conditions on the two fields
are convex, so they admit global smooth solutions.

The two-form formula uses the two signs of i in the pure components.
Polarization via three pullbacks gives an actual alternating map.
Precomposing the output with the tangent projection removes all
normal components, as required by the kernel condition. Subtracting
the sum of the two maps leaves a rotation-invariant tangential form.
For a correction by a smooth one-form, take the corresponding component
of that one-form first. The explicit curl formula after pullback shows
that it corrects the projected input. The proof does not differentiate
the original continuous input. In complex dimension one every
two-form restricted to a plot is invariant, so the empty family works.

For the classical type decomposition see J.-P. Demailly, Complex
Analytic and Differential Geometry, chapter I on complex manifolds.
https://people.math.harvard.edu/~demarco/Math274/Demailly_ComplexAnalyticDiffGeom.pdf
For gluing I use Mathlib's smooth convex selection theorem.
https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Geometry/Manifold/PartitionOfUnity.lean
The smooth chart, alternating evaluation and normalized lift arguments
reuse my prior work in this batch, using the earlier projective
coordinate constructions of @AnilAlapati and @matthewalbert-tech.
https://github.com/William7743/open-math-agents/commit/1c227905b31b994b459e57bd2926cc120bb770fc
https://github.com/William7743/open-math-agents/commit/dbfcdfeb3b0277a5e95fd5374894e461799b2d0b
-/

end

section

open OMA.S_wp_hodge_conjecture MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {q : ℕ}
variable {E D B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup B] [NormedSpace ℝ B]

-- Evaluation induction reused from the earlier simplex Stokes verification.
lemma eval_smooth {n : ℕ} {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : WithTop ℕ∞}
    {η : U → E [⋀^Fin n]→L[ℝ] ℂ} {v : U → Fin n → E}
    (hη : ContDiff ℝ r η) (hv : ∀ i, ContDiff ℝ r (fun x => v x i)) :
    ContDiff ℝ r (fun x => η x (v x)) := by
  induction n with
  | zero =>
    have eq : (fun x => η x (v x)) = fun x => η x 0 := by
      funext x
      rw [Subsingleton.elim (v x) 0]
    rw [eq]
    exact (ContinuousAlternatingMap.apply ℝ E ℂ (0 : Fin 0 → E)).contDiff.comp hη
  | succ n ih =>
    let l := (ContinuousAlternatingMap.curryLeftLI
      (𝕜 := ℝ) (E := E) (F := ℂ) (n := n)).toContinuousLinearMap
    have h := ih (v := fun x => Fin.tail (v x))
      ((l.contDiff.comp hη).clm_apply (hv 0)) (fun i => hv i.succ)
    have eq : (fun x => η x (v x)) =
        fun x => (l (η x) (v x 0)) (Fin.tail (v x)) := by
      funext x
      change η x (v x) = η x (Fin.cons (v x 0) (Fin.tail (v x)))
      rw [Fin.cons_self_tail]
    rw [eq]
    exact h

theorem from_evaluations [FiniteDimensional ℝ E] {r : ℕ∞ω} {a : D → E [⋀^Fin q]→L[ℝ] ℂ}
    (s : ∀ v, ContDiff ℝ r (fun x => a x v)) : ContDiff ℝ r a := by
  let I := Fin (Module.finrank ℝ E)
  let b : Module.Basis I ℝ E := Module.finBasis ℝ E
  let L : (E [⋀^Fin q]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin q → I) → ℂ) :=
    LinearMap.pi (fun v => (ContinuousAlternatingMap.apply ℝ E ℂ (fun i => b (v i))).toLinearMap)
  have inj : Function.Injective L := by
    intro u v he
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply b.ext_alternating
    intro w _
    exact congrFun he w
  obtain ⟨G,hG⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have cd : ContDiff ℝ r (fun x => L (a x)) :=
    contDiff_pi.mpr (fun w => s (fun i => b (w i)))
  have eq : a = G.toContinuousLinearMap ∘ (fun x => L (a x)) := by
    funext x
    exact (DFunLike.congr_fun hG (a x)).symm
  rw [eq]
  exact G.toContinuousLinearMap.contDiff.comp cd

def back (f : E → D) (a : AmbientForm D q) : AmbientForm E q :=
  fun x => (a (f x)).compContinuousLinearMap (fderiv ℝ f x)

lemma back_apply (f : E → D) (a : AmbientForm D q) (x : E) (v : Fin q → E) :
    back f a x v = a (f x) (fun i => fderiv ℝ f x (v i)) := rfl

theorem back_smooth [FiniteDimensional ℝ E] {f : E → D} (df : ContDiff ℝ ∞ f)
    {a : AmbientForm D q} (h : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (back f a) := by
  apply from_evaluations
  intro v
  have d : ContDiff ℝ ∞ (fderiv ℝ f) := df.fderiv_right (by simp)
  exact eval_smooth (v := fun x i => fderiv ℝ f x (v i)) (h.comp df)
    (fun i => d.clm_apply contDiff_const)

theorem back_comp {f : E → D} {g : D → B} (a : AmbientForm B q) {x : E}
    (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g (f x)) :
    back (g ∘ f) a x = back f (back g a) x := by
  unfold back
  rw [fderiv_comp x dg df]
  rfl

theorem back_eq {f g : E → D} (a : AmbientForm D q) {x : E} (h : f =ᶠ[𝓝 x] g) :
    back f a x = back g a x := by
  simp only [back,h.self_of_nhds,h.fderiv_eq]


end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture MeasureTheory Set Filter GraphTransfer
open scoped Topology ContDiff
noncomputable section
namespace ScalarDisk

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {P : AmbientForm E 1} {A : AmbientForm E 2} {x : E}

def one (P : AmbientForm E 1) (x : E) : E →L[ℝ] ℂ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm (P x)

theorem one_apply (P : AmbientForm E 1) (x : E) (v : Fin 1 → E) :
    P x v = one P x (v 0) := by
  have e := (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).apply_symm_apply (P x)
  exact (congrArg (fun L : (E [⋀^Fin 1]→L[ℝ] ℂ) => L v) e).symm

theorem one_sm (s : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (one P) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℂ) (0 : Fin 1)).symm.toContinuousLinearEquiv.contDiff.comp s

def D (P : AmbientForm E 1) (x u v : E) :=
  fderiv ℝ (fun y => one P y v) x u

lemma curl (s : ContDiff ℝ ∞ P) (x u v : E) :
    extDeriv P x ![u,v] = D P x u v - D P x v u := by
  rw [extDeriv_apply (s.differentiable (by simp) x),Fin.sum_univ_two]
  have e (i : Fin 2) (y : E) : P y (i.removeNth ![u,v]) = one P y (i.removeNth ![u,v] 0) :=
    one_apply P _ _
  simp only [e]
  have h0 : (0 : Fin 2).removeNth ![u,v] 0 = v := by simp
  have h1 : (1 : Fin 2).removeNth ![u,v] 0 = u := by rfl
  simp [h0,h1,D,sub_eq_add_neg]

end ScalarDisk
end

end

section

/-
The following complex regularity theorem is taken from my proof of
wp-hodge-conjecture.R2.H1.R2.H2.R1.H2 in the same batch.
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

end

section

open Set Filter Function
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture
namespace LocalPotential
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Set E} {x : E} {n d j : ℕ}

/- Smooth extension of any germ given by an open set of smooth points. -/
omit [FiniteDimensional ℝ F] in
lemma smooth_germ {p : E → F} (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ p y) :
    ∃ P : E → F, ContDiff ℝ ∞ P ∧ P =ᶠ[𝓝 x] p := by
  obtain ⟨f,sf,_,df,_,fx⟩ := exists_contDiff_tsupport_subset (n:=⊤)
    (show {y | ContDiffAt ℝ ∞ p y} ∈ 𝓝 x from h)
  let b : ContDiffBump (1:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  have bz : b 0 = 0 := b.zero_of_le_dist (by norm_num [Real.dist_eq,b])
  let P (y : E) := b (f y) • p y
  refine ⟨P,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    by_cases hy : y ∈ tsupport f
    · exact (b.contDiff.contDiffAt.comp y df.contDiffAt).smul (sf hy)
    · apply (contDiffAt_const (c:=(0:F))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      change f z = 0 at hz
      simp [P,hz,bz]
  · have hb : ∀ᶠ y in 𝓝 x, f y ∈ Metric.closedBall 1 b.rIn :=
      df.continuous.continuousAt.preimage_mem_nhds (by rw [fx]; exact Metric.closedBall_mem_nhds _ b.rIn_pos)
    filter_upwards [hb] with y hy
    simp [P,b.one_of_mem_closedBall hy]

/-- A smooth ambient extension of the inverse of an embedded parametrization. -/
lemma inverse_germ {U : Set F} {V : Set E} {p : F → E} {q : E → F} {u : F}
    (op : IsOpen U) (sm : ∀ v ∈ U, ContDiffAt ℝ ∞ p v) (hu : u ∈ U)
    (ov : IsOpen V) (img : p '' U = X ∩ V)
    (cq : ContinuousOn q (X ∩ V)) (left : ∀ v ∈ U, q (p v) = v)
    (reg : Injective (fderiv ℝ p u)) :
    ∃ Q : E → F, ContDiff ℝ ∞ Q ∧ ∀ᶠ y in 𝓝 (p u), y ∈ X → Q y = q y := by
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let P := fderiv ℝ p u
  obtain ⟨l,hl⟩ := P.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr reg)
  let L : E →L[ℝ] F := l.toContinuousLinearMap
  let f := L ∘ p
  have smooth (v) (hv : v ∈ U) : ContDiffAt ℝ ∞ f v :=
    L.contDiff.contDiffAt.comp v (sm v hv)
  have d : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ F) : F →L[ℝ] F) u := by
    have eq : L.comp P = (ContinuousLinearEquiv.refl ℝ F : F →L[ℝ] F) := by
      ext x
      exact DFunLike.congr_fun hl x
    rw [← eq]
    exact L.hasFDerivAt.comp u ((sm _ hu).differentiableAt (by simp)).hasFDerivAt
  let e := (smooth _ hu).toOpenPartialHomeomorph f d (by simp)
  have src : u ∈ e.source := (smooth _ hu).mem_toOpenPartialHomeomorph_source d (by simp)
  have tgt : L (p u) ∈ e.target := e.map_source src
  have inv : ∀ᶠ v in 𝓝 u, (fderiv ℝ f v).IsInvertible := by
    exact ((smooth _ hu).continuousAt_fderiv (by simp)).preimage_mem_nhds
      (ContinuousLinearEquiv.isOpen.mem_nhds ⟨ContinuousLinearEquiv.refl ℝ F,d.fderiv.symm⟩)
  have te : Tendsto (e.symm ∘ L) (𝓝 (p u)) (𝓝 u) := by
    have z : e.symm (L (p u)) = u := e.left_inv src
    conv_rhs => rw [← z]
    exact (e.symm.continuousAt tgt).tendsto.comp L.continuous.continuousAt
  have hu' : p u ∈ X ∩ V := img ▸ mem_image_of_mem p hu
  have within : ∀ᶠ y in 𝓝 (p u), y ∈ X ∩ V → q y ∈ e.source := by
    rw [← eventually_nhdsWithin_iff]
    exact (cq (p u) hu').preimage_mem_nhdsWithin
      (e.open_source.mem_nhds (by rwa [left _ hu]))
  have aux : ∀ᶠ y in 𝓝 (p u), ContDiffAt ℝ ∞ (e.symm ∘ L) y ∧ (y ∈ X → e.symm (L y) = q y) := by
    filter_upwards [te.eventually (inter_mem (op.mem_nhds hu) inv), within,
      L.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds tgt),
      ov.mem_nhds hu'.2] with y hy wy ty vy
    have hv : e.symm (L y) ∈ U := hy.1
    obtain ⟨A,hA⟩ : (fderiv ℝ f (e.symm (L y))).IsInvertible := hy.2
    have di : HasFDerivAt f (A : F →L[ℝ] F) (e.symm (L y)) := by
      rw [hA]
      exact ((smooth _ hv).differentiableAt (by simp)).hasFDerivAt
    have de : ContDiffAt ℝ ∞ e.symm (L y) := e.contDiffAt_symm ty di (smooth _ hv)
    refine ⟨de.comp y L.contDiff.contDiffAt,?_⟩
    · intro xy
      have h := wy ⟨xy,vy⟩
      obtain ⟨v,hv',rfl⟩ := (show y ∈ p '' U by rw [img];exact ⟨xy,vy⟩)
      rw [left _ hv'] at h
      rw [left _ hv']
      exact e.left_inv h
  obtain ⟨Q,sQ,eq⟩ := smooth_germ (aux.mono fun _ h => h.1)
  refine ⟨Q,sQ,?_⟩
  filter_upwards [aux,eq] with y hy ey hx
  exact ey.trans (hy.2 hx)

end
end LocalPotential

end

section

open Set Filter Function
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
namespace LocalPotential
noncomputable section

variable {n d : ℕ} {X : Set (HSpace n)}
  {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}

def plot (g : HChartSpace d → (Fin (n+1) → ℂ)) (x : HChartSpace d) := projPt (g x)

lemma plot_smooth (h : HolLiftInto X U g) (x) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (plot g) x := by
  have glass : ContDiffAt ℝ ∞ g x :=
    ((ComplexLocal.smooth h.1 h.2.1).contDiffAt (h.1.mem_nhds hx)).restrict_scalars ℝ
  have coord := contDiffAt_pi.mp glass
  have bar (i : Fin (n+1)) : ContDiffAt ℝ ∞ (fun v => star (g v i)) x :=
    Complex.conjCLE.contDiff.contDiffAt.comp x (coord i)
  apply contDiffAt_pi.mpr
  intro ij
  simp only [plot,projPt, div_eq_mul_inv]
  exact ((coord ij.1).mul (bar ij.2)).mul ((ContDiffAt.sum (𝕜:=ℝ) (s:=Finset.univ)
    (f:=fun i u => g u i * star (g u i)) (fun i _ => (coord i).mul (bar i))).inv
    (normSum_ne_zero' (h.2.2 x hx).1))

/-- Smooth global functions in both directions, inverse on the local patch.
The forward function agrees there with a holomorphic homogeneous lift. -/
structure Chart (X : Set (HSpace n)) (d : ℕ) where
  U : Set (HChartSpace d)
  V : Set (HSpace n)
  g : HChartSpace d → (Fin (n+1) → ℂ)
  P : HChartSpace d → HSpace n
  Q : HSpace n → HChartSpace d
  sm : ContDiff ℝ ∞ P
  sq : ContDiff ℝ ∞ Q
  hol : HolLiftInto X U g
  op : IsOpen V
  rep : ∀ u ∈ U, P u = plot g u
  into : ∀ u ∈ U, P u ∈ V
  left : ∀ u ∈ U, Q (P u) = u
  right : ∀ y ∈ X ∩ V, Q y ∈ U ∧ P (Q y) = y
  reg : ∀ u ∈ U, Injective (fderiv ℝ (plot g) u)

theorem charts (hx : SmoothProj n d X) (x : HSpace n) (mx : x ∈ X) :
    ∃ C : Chart X d, x ∈ C.V := by
  obtain ⟨U,V,g,q,h,ov,xv,img,cq,left,reg⟩ := hx.2.2 x mx
  change plot g '' U = X ∩ V at img
  obtain ⟨u,hu,ex⟩ := (show x ∈ plot g '' U by rw [img]; exact ⟨mx,xv⟩)
  have qx : q x = u := ex ▸ (show q (plot g u) = u from left _ hu)
  have sp : ∀ᶠ y in 𝓝 u, ContDiffAt ℝ ∞ (plot g) y := by
    filter_upwards [h.1.mem_nhds hu] with y hy
    exact plot_smooth h y hy
  obtain ⟨P,sP,eP⟩ := smooth_germ sp
  obtain ⟨Q,sQ,eQ⟩ := inverse_germ (p:=plot g) h.1 (plot_smooth h) hu ov img cq left (reg _ hu)
  rw [ex] at eQ
  obtain ⟨D,dsub,dop,ud⟩ := _root_.mem_nhds_iff.mp (inter_mem (h.1.mem_nhds hu) eP)
  have qx' : Q x = u := (eQ.self_of_nhds mx).trans qx
  have pre : ∀ᶠ y in 𝓝 x, Q y ∈ D :=
    sQ.continuous.continuousAt.preimage_mem_nhds (dop.mem_nhds (by rwa [qx']))
  obtain ⟨B,bsub,bop,xb⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (ov.mem_nhds xv) (inter_mem eQ pre))
  let W := D ∩ P ⁻¹' B
  have sub : W ⊆ U := fun _ hw => (dsub hw.1).1
  have rep : ∀ v ∈ W, P v = plot g v := fun _ hw => (dsub hw.1).2
  have hw : HolLiftInto X W g := ⟨dop.inter (bop.preimage sP.continuous),h.2.1.mono sub,
    fun _ e => h.2.2 _ (sub e)⟩
  refine ⟨⟨W,B,g,P,Q,sP,sQ,hw,bop,rep,fun _ e => e.2,?_,?_,fun _ e => reg _ (sub e)⟩,xb⟩
  · intro v hv
    have pv : P v ∈ X := (rep v hv).symm ▸ (h.2.2 _ (sub hv)).2
    rw [(bsub hv.2).2.1 pv,rep _ hv]
    exact left _ (sub hv)
  · rintro y ⟨my,by'⟩
    have m : y ∈ X ∩ V := ⟨my,(bsub by').1⟩
    have eq : plot g (q y) = y := by
      rw [← img] at m
      obtain ⟨v,hv,rfl⟩ := m
      rw [show q (plot g v) = v from left _ hv]
    have hD : Q y ∈ D := (bsub by').2.2
    have right : P (Q y) = y := by
      calc
        _ = plot g (Q y) := (dsub hD).2
        _ = y := by rw [(bsub by').2.1 my,eq]
    exact ⟨⟨hD,show P (Q y) ∈ B by rwa [right]⟩,right⟩

end
end LocalPotential

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace ComplexDirection

open OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1

variable {n d : ℕ} {i : Fin (n+1)} {z w : Fin (n+1) → ℂ}

def normalized (i : Fin (n+1)) (v : Fin (n+1) → ℂ) := (v i)⁻¹ • v

lemma normalize_nonzero (hi : z i ≠ 0) : normalized i z ≠ 0 :=
  smul_ne_zero (inv_ne_zero hi) (fun e => hi (congrFun e i))

lemma normalized_proj (hi : z i ≠ 0) : projPt (normalized i z) = projPt z :=
  projPt_smul z (inv_ne_zero hi)

lemma diagonal_ne (hi : z i ≠ 0) : projPt z (i,i) ≠ 0 :=
  div_ne_zero (mul_ne_zero hi (star_ne_zero.mpr hi))
    (normSum_ne_zero' (fun e => hi (congrFun e i)))

lemma same_coord (hi : z i ≠ 0) (e : projPt z = projPt w) : w i ≠ 0 := by
  intro h
  have u := diagonal_ne hi
  rw [e] at u
  exact u (by simp [projPt,h])

lemma normalized_val (hi : z i ≠ 0) (j : Fin (n+1)) :
    normalized i z j = projPt z (j,i) / projPt z (i,i) := by
  have n := normSum_ne_zero' (show z ≠ 0 from fun e => hi (congrFun e i))
  have h := star_ne_zero.mpr hi
  simp only [normalized,Pi.smul_apply,smul_eq_mul,projPt]
  field_simp

lemma normalized_eq (hi : z i ≠ 0) (e : projPt z = projPt w) :
    normalized i z = normalized i w := by
  funext j
  rw [normalized_val hi, normalized_val (same_coord hi e),e]

lemma proj_diff (nz : z ≠ 0) : DifferentiableAt ℝ projPt z := by
  have coord (i : Fin (n+1)) : DifferentiableAt ℝ (fun y : Fin (n+1) → ℂ => y i) z :=
    differentiableAt_pi.mp (differentiableAt_id (𝕜:=ℝ) (x:=z)) i
  have bar (i : Fin (n+1)) : DifferentiableAt ℝ (fun y : Fin (n+1) → ℂ => star (y i)) z :=
    Complex.conjCLE.differentiableAt.comp z (coord i)
  apply differentiableAt_pi.mpr
  intro ij
  simp only [projPt,div_eq_mul_inv]
  exact ((coord ij.1).mul (bar ij.2)).mul ((DifferentiableAt.fun_sum (𝕜:=ℝ)
    (u:=Finset.univ) (A:=fun i (y : Fin (n+1) → ℂ) => y i * star (y i))
    (fun i _ => (coord i).mul (bar i))).inv (normSum_ne_zero' nz))

variable {g : HChartSpace d → Fin (n+1) → ℂ} {p : HChartSpace d}

lemma norm_diff (dg : DifferentiableAt ℂ g p) (hi : g p i ≠ 0) :
    DifferentiableAt ℂ (normalized i ∘ g) p :=
  ((differentiableAt_pi.mp dg i).inv hi).smul dg

lemma norm_immersion (dg : DifferentiableAt ℂ g p) (hi : g p i ≠ 0)
    (inj : Function.Injective (fderiv ℝ (projPt ∘ g) p)) :
    Function.Injective (fderiv ℂ (normalized i ∘ g) p) := by
  have df := norm_diff dg hi
  have near : projPt ∘ g =ᶠ[𝓝 p] projPt ∘ (normalized i ∘ g) := by
    filter_upwards [(differentiableAt_pi.mp dg i).continuousAt.eventually_ne hi] with y hy
    exact (normalized_proj hy).symm
  have eq := (((proj_diff (normalize_nonzero hi)).hasFDerivAt.comp p
    (df.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq near).fderiv
  rw [eq] at inj
  intro x y h
  exact inj (congrArg (fderiv ℝ projPt (normalized i (g p))) h)

lemma diff_lift {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {A : HChartSpace d → Fin (n+1) → ℂ} {B : D → Fin (n+1) → ℂ}
    {f : D → HChartSpace d} {x : D} (cf : ContinuousAt f x)
    (da : DifferentiableAt ℂ A (f x)) (db : DifferentiableAt ℂ B x)
    (inj : Function.Injective (fderiv ℂ A (f x))) (eq : A ∘ f =ᶠ[𝓝 x] B) :
    DifferentiableAt ℂ f x := by
  let L := fderiv ℂ A (f x)
  obtain ⟨s,e⟩ := L.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have l : Function.LeftInverse s.toContinuousLinearMap L := fun u =>
    congrArg (fun T : HChartSpace d →ₗ[ℂ] HChartSpace d => T u) e
  exact (HasFDerivAt.of_comp_of_leftInverse cf da.hasFDerivAt db.hasFDerivAt eq l).differentiableAt

end ComplexDirection
end

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open LocalPotential Set Filter Function
open scoped Topology ContDiff Manifold
noncomputable section
namespace ComplexDirection
variable {n d : ℕ} {X : Set (HSpace n)} {V : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {x : HChartSpace d}

/-- The coordinate change from any holomorphic plot to a chart has
complex-linear differential, even when the plot has deficient rank. -/
theorem transition (C : Chart X d) (h : HolLiftInto X V g) (hx : x ∈ V)
    (hit : plot g x ∈ C.V) : DifferentiableAt ℂ (C.Q ∘ plot g) x := by
  have cp := (plot_smooth h _ hx).continuousAt
  have ct := C.sq.continuous.continuousAt.comp (x:=x) cp
  have ev : ∀ᶠ u in 𝓝 x, u ∈ V ∧ plot g u ∈ X ∩ C.V := by
    filter_upwards [h.1.mem_nhds hx,cp.preimage_mem_nhds (C.op.mem_nhds hit)] with u hu hv
    exact ⟨hu,(h.2.2 _ hu).2,hv⟩
  have eq : ∀ᶠ u in 𝓝 x, projPt (g u) = projPt (C.g ((C.Q ∘ plot g) u)) := by
    filter_upwards [ev] with u hu
    obtain ⟨m,k⟩ := C.right _ hu.2
    change plot g u = plot C.g (C.Q (plot g u))
    rw [← C.rep _ m,k]
  have m := (C.right _ ev.self_of_nhds.2).1
  have dg := (h.2.1 x hx).differentiableAt (h.1.mem_nhds hx)
  have dh := (C.hol.2.1 _ m).differentiableAt (C.hol.1.mem_nhds m)
  obtain ⟨i,hi⟩ : ∃ i, g x i ≠ 0 := by
    by_contra! z
    exact (h.2.2 _ hx).1 (funext z)
  have hj := same_coord hi eq.self_of_nhds
  refine diff_lift ct (norm_diff dh hj) (norm_diff dg hi) (norm_immersion dh hj (C.reg _ m)) ?_
  filter_upwards [eq,(differentiableAt_pi.mp dg i).continuousAt.eventually_ne hi] with u e a
  exact (normalized_eq a e).symm

def rotation (C : Chart X d) (y : HSpace n) : HSpace n →L[ℝ] HSpace n :=
  (fderiv ℝ C.P (C.Q y)).comp (Complex.I • fderiv ℝ C.Q y)

theorem rotation_sm (C : Chart X d) : ContDiff ℝ ∞ (rotation C) :=
  by
    have dq : ContDiff ℝ ∞ (fderiv ℝ C.Q) := C.sq.fderiv_right (by simp)
    have dp : ContDiff ℝ ∞ (fderiv ℝ C.P) := C.sm.fderiv_right (by simp)
    exact (dp.comp C.sq).clm_comp ((contDiff_const (c:=Complex.I)).smul dq)

theorem rotates (C : Chart X d) (h : HolLiftInto X V g) (hx : x ∈ V)
    (hit : plot g x ∈ C.V) (u : HChartSpace d) :
    rotation C (plot g x) (fderiv ℝ (plot g) x u) =
      fderiv ℝ (plot g) x (Complex.I • u) := by
  let f := C.Q ∘ plot g
  have df : DifferentiableAt ℂ f x := transition C h hx hit
  have dp := (plot_smooth h x hx).differentiableAt (by simp)
  have germ : C.P ∘ f =ᶠ[𝓝 x] plot g := by
    filter_upwards [h.1.mem_nhds hx,dp.continuousAt.preimage_mem_nhds (C.op.mem_nhds hit)] with y hy a
    exact (C.right _ ⟨(h.2.2 _ hy).2,a⟩).2
  have ch := (df.hasFDerivAt.restrictScalars ℝ).fderiv
  have p : fderiv ℝ (plot g) x =
      (fderiv ℝ C.P (f x)).comp ((fderiv ℂ f x).restrictScalars ℝ) :=
    ((C.sm.differentiable (by simp) (f x)).hasFDerivAt.comp x
      (df.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq germ.symm |>.fderiv
  have q : fderiv ℝ C.Q (plot g x) (fderiv ℝ (plot g) x u) = fderiv ℂ f x u := by
    have q0 := fderiv_comp x (C.sq.differentiable (by simp) (plot g x)) dp
    exact DFunLike.congr_fun (q0.symm.trans ch) u
  unfold rotation
  rw [ContinuousLinearMap.comp_apply,smul_apply,q]
  conv_rhs => rw [p,ContinuousLinearMap.comp_apply]
  change _ = fderiv ℝ C.P (f x) (fderiv ℂ f x (Complex.I • u))
  rw [(fderiv ℂ f x).map_smul]
  rfl

end ComplexDirection
end

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open LocalPotential Set Filter Function
open scoped Topology ContDiff Manifold
noncomputable section
namespace ComplexDirection
variable {n d : ℕ} {X : Set (HSpace n)} {V : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {x : HChartSpace d}

/-- A smooth ambient operator inducing complex multiplication by i on all plots. -/
def acts (X : Set (HSpace n)) (d : ℕ) (J : HSpace n → HSpace n →L[ℝ] HSpace n) : Prop :=
  ∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ x ∈ V, ∀ v,
    J (plot g x) (fderiv ℝ (plot g) x v) = fderiv ℝ (plot g) x (Complex.I • v)

theorem direction (hx : SmoothProj n d X) :
    ∃ J : HSpace n → HSpace n →L[ℝ] HSpace n, ContDiff ℝ ∞ J ∧ acts X d J := by
  let A := HSpace n
  let F := A →L[ℝ] A
  let t := fun y : A => {L : F |
    ∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ x ∈ V, plot g x = y →
      ∀ v, L (fderiv ℝ (plot g) x v) = fderiv ℝ (plot g) x (Complex.I • v)}
  have cv : ∀ y, Convex ℝ (t y) := by
    intro y
    intro L a M b r s _ _ e V g h x m q v
    simp only [add_apply,smul_apply,a V g h x m q v,b V g h x m q v,← add_smul,e,one_smul]
  have loc : ∀ x : A, ∃ U ∈ 𝓝 x, ∃ J : A → F,
      ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,F) ∞ J U ∧ ∀ y ∈ U, J y ∈ t y := by
    intro x
    by_cases mem : x ∈ X
    · obtain ⟨C,a⟩ := charts hx _ mem
      refine ⟨C.V,C.op.mem_nhds a,rotation C,(rotation_sm C).contDiffOn.contMDiffOn,?_⟩
      rintro _ y V g h p m rfl v
      exact rotates C h m y v
    · exact ⟨Xᶜ,(projective_compact hx.1).isClosed.isOpen_compl.mem_nhds mem,
        fun _ => 0,contMDiffOn_const,fun y hy V g h x m e _ => (hy (e ▸ (h.2.2 x m).2)).elim⟩
  obtain ⟨J,dJ⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,A) cv loc
  exact ⟨J,J.contMDiff.contDiff,fun V g h x m v => dJ _ V g h x m rfl v⟩
end ComplexDirection
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function GraphTransfer
open scoped Topology ContDiff BigOperators
namespace ComplexDirection
noncomputable section
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Two (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E [⋀^Fin 2]→L[ℝ] ℂ

def pull (U : E →L[ℝ] E) : Two E →L[ℂ] Two E where
  toFun b := b.compContinuousLinearMap U
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι:=Fin 2) (F:=ℂ) U).continuous

def extreme (c : ℂ) (U : E →L[ℝ] E) : Two E →L[ℂ] Two E :=
  (4:ℂ)⁻¹ • (ContinuousLinearMap.id ℂ (Two E) +
    c • (pull (ContinuousLinearMap.id ℝ E + U) - ContinuousLinearMap.id ℂ (Two E) - pull U)
    + (c * c) • pull U)

lemma add_pair (b : Two E) (a₁ a₂ b₁ b₂ : E) :
    b ![a₁+a₂,b₁+b₂] =
      b ![a₁,b₁] + b ![a₁,b₂] + b ![a₂,b₁] + b ![a₂,b₂] := by
  let m := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜:=ℝ) (E:=E) (F:=ℂ) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let f := m.comp b.curryLeft
  have e (u v : E) : b ![u,v] = f u v := by
    change b ![u,v] = b (Fin.cons u (fun _ => v))
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [e,map_add,add_apply]
  abel

lemma eval_extreme (c : ℂ) (U : E →L[ℝ] E) (b : Two E) (v w : E) :
    extreme c U b ![v,w] = (4:ℂ)⁻¹ *
      (b ![v,w] + c * b ![U v,w] + c * (b ![v,U w] + c * b ![U v,U w])) := by
  have e (L : E →L[ℝ] E) : pull L b ![v,w] = b ![L v,L w] := by
    change b (L ∘ ![v,w]) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [extreme,add_apply,sub_apply,smul_apply,ContinuousLinearMap.id_apply,
    ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sub_apply,smul_eq_mul,e,add_pair]
  ring

lemma finite_two [FiniteDimensional ℝ E] : FiniteDimensional ℝ (Two E) := by
  let N := Fin (Module.finrank ℝ E)
  let b : Module.Basis N ℝ E := Module.finBasis ℝ E
  let L : Two E →ₗ[ℝ] ((Fin 2 → N) → ℂ) :=
    LinearMap.pi (fun v => (ContinuousAlternatingMap.apply ℝ E ℂ (fun i => b (v i))).toLinearMap)
  have inj : Injective L := by
    intro u v he
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply b.ext_alternating
    intro w _
    exact congrFun he w
  exact FiniteDimensional.of_injective L inj

lemma from_columns {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℝ F] {g : A → F →L[ℂ] F}
    (h : ∀ w, ContDiff ℝ ∞ (fun y => g y w)) : ContDiff ℝ ∞ g := by
  let N := Fin (Module.finrank ℝ F)
  let b : Module.Basis N ℝ F := Module.finBasis ℝ F
  let L : (F →L[ℂ] F) →ₗ[ℝ] (N → F) :=
    LinearMap.pi fun i => ((ContinuousLinearMap.apply ℂ F (b i)).restrictScalars ℝ).toLinearMap
  have inj : Injective L := by
    intro f r e
    have m : (f.restrictScalars ℝ).toLinearMap = (r.restrictScalars ℝ).toLinearMap :=
      b.ext (fun i => congrFun e i)
    exact ContinuousLinearMap.ext (fun w => DFunLike.congr_fun m w)
  obtain ⟨M,m⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have d : ContDiff ℝ ∞ (fun y => L (g y)) := contDiff_pi.mpr fun i => h (b i)
  have e : g = M.toContinuousLinearMap ∘ (fun y => L (g y)) := by
    funext x
    exact (DFunLike.congr_fun m (g x)).symm
  rw [e]
  exact M.toContinuousLinearMap.contDiff.comp d

lemma pull_sm [FiniteDimensional ℝ E] {U : A → E →L[ℝ] E} (h : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (fun y => pull (U y)) := by
  letI : FiniteDimensional ℝ (Two E) := finite_two
  apply from_columns
  intro b
  apply from_evaluations
  intro v
  exact eval_smooth (η:=fun _ : A => b) (v:=fun x => U x ∘ v)
    contDiff_const (fun i => h.clm_apply contDiff_const)

lemma extreme_sm [FiniteDimensional ℝ E] {U : A → E →L[ℝ] E}
    (h : ContDiff ℝ ∞ U) (c : ℂ) : ContDiff ℝ ∞ (fun y => extreme c (U y)) := by
  letI : FiniteDimensional ℝ (Two E) := finite_two
  apply from_columns
  intro b
  apply from_evaluations
  intro v
  have eq : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [eq]
  simp only [eval_extreme]
  have ev (f g : A → E) (a : ContDiff ℝ ∞ f) (d : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ (fun y => b ![f y,g y]) := by
    apply eval_smooth (η:=fun _ => b) (v:=fun y => ![f y,g y]) contDiff_const
    intro i
    fin_cases i
    · exact a
    · exact d
  have u (w : E) : ContDiff ℝ ∞ (fun y => U y w) := h.clm_apply contDiff_const
  exact contDiff_const.mul ((contDiff_const.add (contDiff_const.mul
    (ev _ _ (u _) contDiff_const))).add (contDiff_const.mul
    ((ev _ _ contDiff_const (u _)).add (contDiff_const.mul (ev _ _ (u _) (u _))))))
end
end ComplexDirection

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function
open scoped Topology ContDiff BigOperators
namespace ComplexDirection
noncomputable section

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def bil (b : Two E) : E →L[ℝ] E →L[ℝ] ℂ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E)
    (F:=ℂ) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp b.curryLeft

lemma bil_eq (b : Two E) (v w : E) : bil b v w = b ![v,w] := by
  change b (Fin.cons v (fun _ => w)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

lemma pair_eq (b : Two E) (D : A →L[ℝ] E) (v w : A) :
    b.compContinuousLinearMap D ![v,w] = b ![D v,D w] := by
  change b (D ∘ ![v,w]) = _
  congr 1
  funext i
  fin_cases i <;> rfl

def fixed (b : Two A) : Prop :=
  ∀ v w : A, b ![Complex.I • v,Complex.I • w] = b ![v,w]

lemma neg_i (v : A) : Complex.I • Complex.I • v = -v := by
  rw [← mul_smul,← pow_two,Complex.I_sq,neg_one_smul]

lemma cross {b : Two A} (h : fixed b) (v w : A) :
    b ![Complex.I • v,w] = - b ![v,Complex.I • w] := by
  have a := h v (Complex.I • w)
  rw [neg_i,← bil_eq,map_neg,bil_eq] at a
  rw [← a,neg_neg]

theorem test_iff (b : Two E) (D : A →L[ℝ] E) :
    (∀ a : ℂ, ‖a‖ = 1 → ∀ v : Fin 2 → A,
      b (fun i => D (a • v i)) = (a * star a) * b (fun i => D (v i))) ↔
      fixed (b.compContinuousLinearMap D) := by
  let T := b.compContinuousLinearMap D
  have e (z : ℂ) (v : A) : z • v = z.re • v + z.im • (Complex.I • v) := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
  constructor
  · intro h u w
    have a := h Complex.I Complex.norm_I ![u,w]
    rw [Complex.star_def,Complex.conj_I,mul_neg,← pow_two,Complex.I_sq,neg_neg,one_mul] at a
    have q : ![Complex.I • u,Complex.I • w] =
        fun j => Complex.I • (![u,w] : Fin 2 → A) j := by
      funext j
      fin_cases j <;> rfl
    rw [q]
    exact a
  intro h a _ v
  change T (fun i => a • v i) = (a * star a) * T v
  have r (v : Fin 2 → A) : T v = bil T (v 0) (v 1) := by
    rw [bil_eq]
    congr 1
    funext i
    fin_cases i <;> rfl
  have m := h (v 0) (v 1)
  have n := cross h (v 0) (v 1)
  rw [← bil_eq,← bil_eq] at m n
  change bil T (Complex.I • v 0) (Complex.I • v 1) = bil T (v 0) (v 1) at m
  change bil T (Complex.I • v 0) (v 1) = - bil T (v 0) (Complex.I • v 1) at n
  rw [r,r,e a (v 0),e a (v 1)]
  simp only [map_add,map_smul,add_apply,smul_apply,m,n,Complex.real_smul]
  have z : a * star a = (a.re:ℂ)^2 + (a.im:ℂ)^2 := by
    apply Complex.ext <;> simp [Complex.star_def,pow_two] <;> ring
  rw [z]
  ring

def component (c : ℂ) (b : Two A) (v w : A) :=
  b ![v,w] + c * b ![Complex.I • v,w] +
    c * (b ![v,Complex.I • w] + c * b ![Complex.I • v,Complex.I • w])

lemma pull_formula (U : E →L[ℝ] E) (D : A →L[ℝ] E)
    (a : ∀ v, U (D v) = D (Complex.I • v))
    (c : ℂ) (b : Two E) (u v : A) :
    (extreme c U b).compContinuousLinearMap D ![u,v] =
      (4:ℂ)⁻¹ * component c (b.compContinuousLinearMap D) u v := by
  simp only [pair_eq,component,eval_extreme,a]

lemma component_same (c : ℂ) (q : c^2 = -1) (b f : Two A) (h : fixed (b-f)) (v w : A) :
    component c b v w = component c f v w := by
  have a := h v w
  have d := cross h v w
  simp only [ContinuousAlternatingMap.sub_apply] at a d
  unfold component
  linear_combination c*d - a + (b ![Complex.I • v,Complex.I • w] - f ![Complex.I • v,Complex.I • w])*q

lemma component_ii (c : ℂ) (q : c^2 = -1) (b : Two A) (v w : A) :
    component c b (Complex.I • v) (Complex.I • w) = - component c b v w := by
  simp only [component,neg_i,← bil_eq,map_neg,neg_apply]
  linear_combination (bil b v w + bil b (Complex.I • v) (Complex.I • w)) * q

end
end ComplexDirection

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open LocalPotential Set Filter Function
open scoped Topology ContDiff Manifold
namespace ComplexDirection
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {V : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {x : HChartSpace d}

def direct (C : Chart X d) (y : HSpace n) : HSpace n →L[ℝ] HSpace n :=
  (fderiv ℝ C.P (C.Q y)).comp (fderiv ℝ C.Q y)

lemma direct_sm (C : Chart X d) : ContDiff ℝ ∞ (direct C) := by
  have dq : ContDiff ℝ ∞ (fderiv ℝ C.Q) := C.sq.fderiv_right (by simp)
  have dp : ContDiff ℝ ∞ (fderiv ℝ C.P) := C.sm.fderiv_right (by simp)
  exact (dp.comp C.sq).clm_comp dq

theorem direct_id (C : Chart X d) (h : HolLiftInto X V g) (hx : x ∈ V)
    (hit : plot g x ∈ C.V) (u : HChartSpace d) :
    direct C (plot g x) (fderiv ℝ (plot g) x u) = fderiv ℝ (plot g) x u := by
  have dp := (plot_smooth h x hx).differentiableAt (by simp)
  have germ : C.P ∘ (C.Q ∘ plot g) =ᶠ[𝓝 x] plot g := by
    filter_upwards [h.1.mem_nhds hx,dp.continuousAt.preimage_mem_nhds (C.op.mem_nhds hit)] with y hy a
    exact (C.right _ ⟨(h.2.2 _ hy).2,a⟩).2
  have dq := C.sq.differentiable (by simp) (plot g x)
  have eq := germ.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ (C.sm.differentiable (by simp) _) (dq.comp x dp),fderiv_comp x dq dp] at eq
  exact DFunLike.congr_fun eq u

theorem express (C : Chart X d) {y : HSpace n} (m : y ∈ X) (hit : y ∈ C.V) (u : HSpace n) :
    ∃ t ∈ C.U, plot C.g t = y ∧ ∃ v : HChartSpace d,
      direct C y u = fderiv ℝ (plot C.g) t v := by
  obtain ⟨h,r⟩ := C.right y ⟨m,hit⟩
  refine ⟨C.Q y,h,(C.rep _ h).symm.trans r,fderiv ℝ C.Q y u,?_⟩
  have germ : C.P =ᶠ[𝓝 (C.Q y)] plot C.g := by
    filter_upwards [C.hol.1.mem_nhds h] with z hz
    exact C.rep _ hz
  unfold direct
  rw [germ.fderiv_eq]
  rfl

def tangent (X : Set (HSpace n)) (d : ℕ) (P : HSpace n → HSpace n →L[ℝ] HSpace n) : Prop :=
  (∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ x ∈ V, ∀ v,
    P (plot g x) (fderiv ℝ (plot g) x v) = fderiv ℝ (plot g) x v) ∧
  (∀ y ∈ X, ∀ C : Chart X d, y ∈ C.V → ∀ w, direct C y (P y w) = P y w)

theorem projection (hx : SmoothProj n d X) :
    ∃ P : HSpace n → HSpace n →L[ℝ] HSpace n, ContDiff ℝ ∞ P ∧ tangent X d P := by
  let A := HSpace n
  let F := A →L[ℝ] A
  let t := fun y : A => {L : F |
    (∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ x ∈ V, plot g x = y →
      ∀ v, L (fderiv ℝ (plot g) x v) = fderiv ℝ (plot g) x v) ∧
    (y ∈ X → ∀ C : Chart X d, y ∈ C.V → ∀ w, direct C y (L w) = L w)}
  have cv : ∀ y, Convex ℝ (t y) := by
    intro y L a M b r s _ _ e
    constructor
    · intro V g h x m q v
      simp only [add_apply,smul_apply,a.1 V g h x m q v,b.1 V g h x m q v,← add_smul,e,one_smul]
    · intro m C hy w
      simp only [add_apply,smul_apply,map_add,map_smul,a.2 m C hy w,b.2 m C hy w]
  have loc : ∀ x : A, ∃ U ∈ 𝓝 x, ∃ J : A → F,
      ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,F) ∞ J U ∧ ∀ y ∈ U, J y ∈ t y := by
    intro x
    by_cases mem : x ∈ X
    · obtain ⟨C,a⟩ := charts hx _ mem
      refine ⟨C.V,C.op.mem_nhds a,direct C,(direct_sm C).contDiffOn.contMDiffOn,?_⟩
      intro y hy
      constructor
      · rintro V g h p m rfl v
        exact direct_id C h m hy v
      · intro m B h w
        obtain ⟨z,hz,e,v,eq⟩ := express C m hy w
        rw [eq,← e]
        exact direct_id B C.hol hz (e.symm ▸ h) v
    · refine ⟨Xᶜ,(projective_compact hx.1).isClosed.isOpen_compl.mem_nhds mem,
        fun _ => 0,contMDiffOn_const,?_⟩
      intro y hy
      refine ⟨?_,fun m => (hy m).elim⟩
      rintro V g h p m rfl _
      exact (hy (h.2.2 p m).2).elim
  obtain ⟨P,e⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,A) cv loc
  exact ⟨P,P.contMDiff.contDiff,fun V g h x m v => (e _).1 V g h x m rfl v,
    fun y => (e y).2⟩

end
end ComplexDirection

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ScalarDisk GraphTransfer
open scoped Topology ContDiff BigOperators
namespace ComplexDirection
noncomputable section
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : A} {P Q : AmbientForm A 1} {c : ℂ}

lemma linear_d (s : ContDiff ℝ ∞ P)
    (h : ∀ᶠ y in 𝓝 x, ∀ v, one Q y v =
        (2:ℂ)⁻¹ * (one P y v + c * one P y (Complex.I • v))) (u v : A) :
    D Q x u v = (2:ℂ)⁻¹ * (D P x u v + c * D P x u (Complex.I • v)) := by
  have e (w : A) : ContDiff ℝ ∞ (fun y => one P y w) :=
    (one_sm s).clm_apply contDiff_const
  have p (w : A) := ((e w).differentiable (by simp) x).hasFDerivAt
  have q := ((p v).add ((p (Complex.I • v)).const_smul c)).const_smul ((2:ℂ)⁻¹)
  have g := q.congr_of_eventuallyEq (f₁:=fun y => one Q y v) (h.mono fun y hy => hy v)
  unfold D
  rw [g.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul]

lemma linear_di (s : ContDiff ℝ ∞ P) (u v : A) : D P x u (-v) = - D P x u v := by
  have a : (fun y => one P y (-v)) = -(fun y => one P y v) := by
    funext y
    exact map_neg _ _
  unfold D
  rw [a,fderiv_neg]
  rfl

theorem projected_curl (s : ContDiff ℝ ∞ P) (t : ContDiff ℝ ∞ Q)
    (q : c^2 = -1)
    (h : ∀ᶠ y in 𝓝 x, ∀ v, one Q y v =
        (2:ℂ)⁻¹ * (one P y v + c * one P y (Complex.I • v))) (u v : A) :
    extDeriv Q x ![u,v] - extDeriv Q x ![Complex.I • u,Complex.I • v] =
      (2:ℂ)⁻¹ * component c (extDeriv P x) u v := by
  simp only [component,curl s,curl t,linear_d s h,neg_i,linear_di s]
  linear_combination
    -((2:ℂ)⁻¹ * (D P x (Complex.I • u) (Complex.I • v) -
      D P x (Complex.I • v) (Complex.I • u))) * q

def part (c : ℂ) (J : E → E →L[ℝ] E) (P : AmbientForm E 1) : AmbientForm E 1 :=
  fun y => (2:ℂ)⁻¹ • (P y + c • (P y).compContinuousLinearMap (J y))

lemma part_apply (c : ℂ) (J : E → E →L[ℝ] E) (P : AmbientForm E 1) (y v : E) :
    part c J P y ![v] = (2:ℂ)⁻¹ * (P y ![v] + c * P y ![J y v]) := by
  have e : J y ∘ ![v] = ![J y v] := by funext i; fin_cases i; rfl
  simp only [part,ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,smul_eq_mul,e]

lemma part_sm [FiniteDimensional ℝ E] (c : ℂ) {J : E → E →L[ℝ] E}
    (j : ContDiff ℝ ∞ J) {P : AmbientForm E 1} (s : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (part c J P) := by
  apply from_evaluations
  intro v
  have e : v = ![v 0] := by funext i; fin_cases i; rfl
  rw [e]
  simp only [part_apply]
  exact contDiff_const.mul ((eval_smooth (v:=fun _ => ![v 0]) s (fun _ => contDiff_const)).add
    (contDiff_const.mul (eval_smooth (v:=fun y => ![J y (v 0)]) s (by
      intro i
      fin_cases i
      exact j.clm_apply contDiff_const))))

lemma one_back (f : A → E) (P : AmbientForm E 1) (x v : A) :
    one (back f P) x v = P (f x) ![fderiv ℝ f x v] := by
  have e : (fun i => fderiv ℝ f x ((![v] : Fin 1 → A) i)) = ![fderiv ℝ f x v] := by
    funext i
    fin_cases i
    rfl
  have a := one_apply (back f P) x ![v]
  rw [back_apply,e] at a
  exact a.symm

lemma chart_curl [FiniteDimensional ℂ A] [FiniteDimensional ℝ E]
    {J : E → E →L[ℝ] E} (j : ContDiff ℝ ∞ J)
    {P : AmbientForm E 1} (s : ContDiff ℝ ∞ P)
    {f : A → E} (d : ContDiff ℝ ∞ f) (q : c^2 = -1)
    (r : ∀ᶠ y in 𝓝 x, ∀ v, J (f y) (fderiv ℝ f y v) =
         fderiv ℝ f y (Complex.I • v)) (u v : A) :
    back f (extDeriv (part c J P)) x ![u,v] -
    back f (extDeriv (part c J P)) x ![Complex.I • u,Complex.I • v] =
      (2:ℂ)⁻¹ * component c (back f (extDeriv P) x) u v := by
  have ext (B : AmbientForm E 1) (sm : ContDiff ℝ ∞ B) :
      extDeriv (back f B) x = back f (extDeriv B) x :=
    extDeriv_pullback (sm.differentiable (by simp) _) (contDiff_infty.mp d 2).contDiffAt (by simp)
  rw [← ext _ (part_sm c j s),← ext _ s]
  refine projected_curl (back_smooth d s) (back_smooth d (part_sm c j s)) q ?_ u v
  filter_upwards [r] with y hy
  intro w
  rw [one_back,one_back,one_back,part_apply,hy]
end
end ComplexDirection

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped Topology ContDiff BigOperators
namespace ComplexDirection
noncomputable section

def multiply {Y F : Type} [TopologicalSpace Y] [CompactSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (B : Y → F →L[ℂ] F) (a : Continuous B) :
    C(Y,F) →L[ℂ] C(Y,F) where
  toFun f := ⟨fun y => B y (f y),a.clm_apply f.continuous⟩
  map_add' f g := ContinuousMap.ext fun y => map_add (B y) (f y) (g y)
  map_smul' c f := ContinuousMap.ext fun y => map_smul (B y) c (f y)
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (a.comp continuous_snd).clm_apply continuous_eval

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def extract (c : ℂ) (J P : E →L[ℝ] E) := (pull P).comp (extreme c J)

theorem extract_sm [FiniteDimensional ℝ E] (c : ℂ)
    {J P : E → E →L[ℝ] E} (j : ContDiff ℝ ∞ J) (p : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (fun y => extract c (J y) (P y)) :=
  LocalSmoothing.field_comp (pull_sm p) (extreme_sm j c)

lemma extract_val (c : ℂ) (J P : E →L[ℝ] E) (b : Two E) (u v : E) :
    extract c J P b ![u,v] = extreme c J b ![P u,P v] := by
  change extreme c J b (P ∘ ![u,v]) = _
  congr 1
  funext i
  fin_cases i <;> rfl

lemma extract_tangent {J P : E →L[ℝ] E} {D : A →L[ℝ] E} (j : ∀ w, J (D w) = D (Complex.I • w))
    (p : ∀ w, P (D w) = D w) (c : ℂ) (b : Two E) (u v : A) :
    (extract c J P b).compContinuousLinearMap D ![u,v] =
      (4:ℂ)⁻¹ * component c (b.compContinuousLinearMap D) u v := by
  simp only [pair_eq,extract_val,p,component,eval_extreme,j]

lemma rem_fixed {J P : E →L[ℝ] E} {D : A →L[ℝ] E} (j : ∀ w, J (D w) = D (Complex.I • w))
    (p : ∀ w, P (D w) = D w) (b : Two E) :
    fixed ((b - (extract Complex.I J P b + extract (-Complex.I) J P b)).compContinuousLinearMap D) := by
  have e (u v : A) :
      (b - (extract Complex.I J P b + extract (-Complex.I) J P b)).compContinuousLinearMap D ![u,v] =
        (2:ℂ)⁻¹ * (b ![D u,D v] + b ![D (Complex.I • u),D (Complex.I • v)]) := by
    simp only [pair_eq,ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.add_apply,
      extract_val,p,eval_extreme,j]
    linear_combination -((2:ℂ)⁻¹ * b ![D (Complex.I • u),D (Complex.I • v)]) * Complex.I_sq
  intro u v
  rw [e,e]
  simp only [neg_i,map_neg,← bil_eq,neg_apply,neg_neg]
  ring

lemma line_fixed (b : Two (HChartSpace 1)) : fixed b := by
  let e : HChartSpace 1 := fun _ => 1
  let w := Complex.I • e
  have v (u : HChartSpace 1) : u = (u 0).re • e + (u 0).im • w := by
    have eq : u = u 0 • e := by
      funext i
      fin_cases i
      exact (mul_one _).symm
    conv_lhs => rw [eq,← Complex.re_add_im (u 0)]
    rw [add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
  have d (u : HChartSpace 1) : bil b u u = 0 := by
    rw [bil_eq]
    exact b.map_eq_zero_of_eq ![u,u] (show (![u,u] : Fin 2 → HChartSpace 1) 0 =
      (![u,u] : Fin 2 → HChartSpace 1) 1 by rfl) (by decide)
  have a := d (e+w)
  simp only [map_add,add_apply,d,zero_add,add_zero] at a
  have t : bil b w e = -bil b e w := by linear_combination a
  intro u y
  rw [← bil_eq,← bil_eq,v u,v y]
  have i : Complex.I • w = -e := neg_i e
  simp only [smul_add,smul_comm Complex.I (_:ℝ),show Complex.I • e = w from rfl,i,
    map_add,map_smul,map_neg,smul_apply,add_apply,neg_apply,d,t,Complex.real_smul]
  ring

variable {n d : ℕ} {X : Set (HSpace n)} {J P : HSpace n → HSpace n →L[ℝ] HSpace n}

theorem extract_kill (hx : SmoothProj n d X) (j : acts X d J) (p : tangent X d P)
    (c : ℂ) (y : HSpace n) (hy : y ∈ X) (b : Two (HSpace n))
    (kernel : ∀ V g, HolLiftInto X V g → ∀ u ∈ V, projPt (g u) = y →
      ∀ v w : HChartSpace d, component c (b.compContinuousLinearMap (fderiv ℝ (plot g) u)) v w = 0) :
    extract c (J y) (P y) b = 0 := by
  obtain ⟨C,m⟩ := charts hx _ hy
  have lift (a : HSpace n) : ∃ v, P y a = fderiv ℝ (plot C.g) (C.Q y) v := by
    refine ⟨fderiv ℝ C.Q y (P y a),?_⟩
    have r := (C.right y ⟨hy,m⟩).1
    have germ : C.P =ᶠ[𝓝 (C.Q y)] plot C.g := by
      filter_upwards [C.hol.1.mem_nhds r] with t ht
      exact C.rep _ ht
    rw [← germ.fderiv_eq]
    exact (p.2 y hy C m a).symm
  apply ContinuousAlternatingMap.ext
  intro v
  have ev : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  obtain ⟨u,eu⟩ := lift (v 0)
  obtain ⟨w,ew⟩ := lift (v 1)
  obtain ⟨h,r⟩ := C.right y ⟨hy,m⟩
  have eq : plot C.g (C.Q y) = y := (C.rep _ h).symm.trans r
  have a := j _ _ C.hol _ h
  rw [eq] at a
  have z := pull_formula (J y) _ a c b u w
  rw [pair_eq,kernel _ _ C.hol _ h eq,mul_zero] at z
  rw [ev,extract_val,eu,ew]
  exact z
end
end ComplexDirection

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential GraphTransfer
open scoped Topology ContDiff BigOperators
namespace ComplexDirection
noncomputable section

variable {n d : ℕ} {X : Set (HSpace n)} {V : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {x : HChartSpace d}
  {J P : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 1} {c : ℂ}

theorem plot_curl (j : acts X d J) (sJ : ContDiff ℝ ∞ J)
    (s : ContDiff ℝ ∞ B) (q : c^2 = -1) (h : HolLiftInto X V g) (m : x ∈ V)
    (u v : HChartSpace d) :
    back (plot g) (extDeriv (part c J B)) x ![u,v] -
    back (plot g) (extDeriv (part c J B)) x ![Complex.I • u,Complex.I • v] =
      (2:ℂ)⁻¹ * component c (back (plot g) (extDeriv B) x) u v := by
  have a : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (plot g) y := by
    filter_upwards [h.1.mem_nhds m] with y hy
    exact plot_smooth h _ hy
  obtain ⟨f,df,e⟩ := smooth_germ a
  rw [back_eq _ e.symm,back_eq (extDeriv B) e.symm]
  apply chart_curl sJ s df q _ u v
  filter_upwards [e.eventuallyEq_nhds,h.1.mem_nhds m] with y hy b
  rw [hy.fderiv_eq,hy.self_of_nhds]
  exact j _ _ h _ b

theorem project_compatible (j : acts X d J) (sJ : ContDiff ℝ ∞ J)
    (p : tangent X d P) (s : ContDiff ℝ ∞ B) (q : c^2 = -1) (h : HolLiftInto X V g) (m : x ∈ V)
    (b : Two (HSpace n))
    (a : fixed ((b - extDeriv B (plot g x)).compContinuousLinearMap (fderiv ℝ (plot g) x))) :
    fixed ((extract c (J (plot g x)) (P (plot g x)) b -
      extDeriv (part c J B) (plot g x)).compContinuousLinearMap (fderiv ℝ (plot g) x)) := by
  let D := fderiv ℝ (plot g) x
  let y := plot g x
  let f := b.compContinuousLinearMap D
  let t := back (plot g) (extDeriv B) x
  let w := back (plot g) (extDeriv (part c J B)) x
  have e := extract_tangent (j _ _ h x m) (p.1 _ _ h x m) c b
  have hf : fixed (f-t) := a
  intro u v
  change (extract c (J y) (P y) b).compContinuousLinearMap D ![Complex.I • u,Complex.I • v] -
    w ![Complex.I • u,Complex.I • v] =
    (extract c (J y) (P y) b).compContinuousLinearMap D ![u,v] - w ![u,v]
  have ec (a b' : HChartSpace d) : (extract c (J y) (P y) b).compContinuousLinearMap D ![a,b'] =
       (4:ℂ)⁻¹ * component c f a b' := e a b'
  rw [ec,ec,component_ii _ q,component_same _ q _ _ hf]
  have z : w ![u,v] - w ![Complex.I • u,Complex.I • v] =
      (2:ℂ)⁻¹ * component c t u v := plot_curl j sJ s q h m u v
  linear_combination z

end
end ComplexDirection

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential GraphTransfer
open scoped Topology ContDiff BigOperators
namespace ComplexDirection
noncomputable section

set_option maxHeartbeats 900000 in
theorem splitting : OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro n k X hx A W F cp E I hi
  obtain ⟨J,sJ,j⟩ := direction hx
  obtain ⟨P,sP,p⟩ := projection hx
  let c : Fin 2 → ℂ := ![Complex.I,-Complex.I]
  have sign (i : Fin 2) : c i = Complex.I ∨ c i = -Complex.I := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  let B := fun (i : Fin 2) y => extract (c i) (J y) (P y)
  have sm (i : Fin 2) : ContDiff ℝ ∞ (B i) := extract_sm _ sJ sP
  let M : Fin 2 → E →L[ℂ] E := fun i =>
    multiply (fun y : ↥X => B i y) ((sm i).continuous.comp continuous_subtype_val)
  have inc (i : Fin 2) (w : E) (hw : w ∈ I) : M i w ∈ I := by
    have q : c i ^ 2 = -1 := by
      rcases sign i with e|e <;> rw [e] <;> simp [Complex.I_sq]
    obtain ⟨Q,sQ,g⟩ := (hi _).mp hw
    refine (hi _).mpr ⟨part (c i) J Q,part_sm _ sJ sQ,?_⟩
    intro V f h x m
    let y : ↥X := ⟨plot f x,(h.2.2 x m).2⟩
    let D := fderiv ℝ (plot f) x
    exact (test_iff _ D).mpr (project_compatible j sJ p sQ q h m (w y)
      ((test_iff _ D).mp (g _ _ h x m)))
  have enter (w : E) (e : ∀ (V : Set (HChartSpace (k+1))) f, ∀ h : HolLiftInto X V f,
      ∀ x, ∀ m : x ∈ V, fixed ((w ⟨plot f x,(h.2.2 x m).2⟩).compContinuousLinearMap
        (fderiv ℝ (plot f) x))) : w ∈ I := by
    refine (hi _).mpr ⟨fun _ => 0,contDiff_const,?_⟩
    intro V f h x m
    let y : ↥X := ⟨plot f x,(h.2.2 x m).2⟩
    let D := fderiv ℝ (plot f) x
    have z (u : A) : extDeriv (fun _ : A => (0 : A [⋀^Fin 1]→L[ℝ] ℂ)) u = 0 := by
      apply ContinuousAlternatingMap.ext
      intro t
      simp [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    change ∀ a : ℂ, ‖a‖ = 1 → ∀ v : Fin 2 → HChartSpace (k+1),
      (w y - _) (fun i => D (a • v i)) = (a * star a) * (w y - _) (fun i => D (v i))
    rw [z,sub_zero]
    exact (test_iff _ D).mpr (e _ _ h x m)
  by_cases z : k = 0
  · subst k
    refine ⟨0,Fin.elim0,fun w => enter _ ?_,fun i => Fin.elim0 i⟩
    intro V f h x m
    exact line_fixed _
  refine ⟨2,M,fun w => enter _ ?_,?_⟩
  · intro V f h x m
    rw [Fin.sum_univ_two,add_apply]
    exact rem_fixed (j _ _ h x m) (p.1 _ _ h x m) _
  intro i
  refine ⟨Nat.pos_of_ne_zero z,inc i,B i,sm i,fun _ _ => rfl,c i,sign i,?_⟩
  intro y hy b zero
  apply extract_kill hx j p (c i) y hy b
  intro V f h x m r v w
  simp only [component,pair_eq]
  exact zero _ _ h x m r v w

end
end ComplexDirection

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
  exact ComplexDirection.splitting
