import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

section

/-!
# Pure densities as complementary wedge tests

Proof of wp-hodge-conjecture.R1.H2.R1.H2.R1.H1.R1.H4.R1.H4.R1.H4 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. The later reductions on this path are mine.

Contract a top form twice and wedge a two-form back in. A form of
excess degree vanishes after restriction to a tangent space. Applying
this twice computes the resulting top form. The factor 1/2 in the
wedge formula removes the two orders of the inserted pair. Separately,
the expansion of the test two-form in the ambient dual basis has its
own factor 1/2, from summing over all ordered pairs.

A smooth ambient projection onto the tangent space supplies both
contracting vectors. The kernel assumption removes the resulting
projection on the input of the density. To obtain purity, apply
the inverse rotation to that input. Rotations of norm one have
real determinant one, and the weight of the functional is computed
by restricting to its selected component. Nondegeneracy of the
pairing then gives the transformation law of the complementary
form. This also works on lifts whose derivative is not injective.
Equality on a smooth chain uses its simplex interiors.

The chart and tangent projection arguments are shared with my proof
of sibling H3. The simplex interior argument uses my verification of
R3.H2.R1.H2, with earlier coordinate work by @tharunekam,
@AnilAlapati and @matthewalbert-tech. Further links appear below.
https://github.com/William7743/open-math-agents/commit/013063e58e9bf4e17e662a02f3453ebe5f044e76
https://github.com/William7743/open-math-agents/commit/1c227905b31b994b459e57bd2926cc120bb770fc
For the complex type convention see J.-P. Demailly, Complex Analytic
and Differential Geometry, chapter I.
https://people.math.harvard.edu/~demarco/Math274/Demailly_ComplexAnalyticDiffGeom.pdf
The determinant computation uses Mathlib's restriction of scalars.
https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Norm/Transitivity.lean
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

/-!
Stokes and tangency from @William7743's proof of R3.H2.R1.H2.
Charts and simplex coordinates adapted from @tharunekam. Projector identities
adapted from @AnilAlapati and @matthewalbert-tech.
https://github.com/William7743/open-math-agents/blob/013063e58e9bf4e17e662a02f3453ebe5f044e76/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean
-/
namespace VerifiedStokes

namespace W863SimplexInterior

open OMA.S_wp_hodge_conjecture
open Filter
open scoped Topology BigOperators

abbrev affine {j : ℕ} (t : BarySimplex j) : Param j := fun i => t.val i.succ

theorem affine_mem {j : ℕ} (t : BarySimplex j) :
    affine t ∈ OMA.S_wp_hodge_conjecture.stdSimplex j := by
  refine ⟨fun i => t.property.1 i.succ, ?_⟩
  have total := t.property.2
  rw [Fin.sum_univ_succ] at total
  change (∑ i : Fin j, t.val i.succ) ≤ 1
  linarith [t.property.1 0]

/-- Restore the omitted zeroth barycentric coordinate as one minus the other
coordinates' sum. This also applies to the zero-dimensional simplex. -/
noncomputable def bary {j : ℕ} (u : Param j)
    (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) : BarySimplex j :=
  ⟨Fin.cons (1 - ∑ i, u i) u, fun i => Fin.cases (sub_nonneg.mpr hu.2)
    (fun i => hu.1 i) i, by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      exact sub_add_cancel _ _⟩

theorem affine_bary {j : ℕ} (u : Param j) (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) :
    affine (bary u hu) = u := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ b, u b) u i.succ = u i
  exact Fin.cons_succ (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ b, u b) u i

theorem bary_affine {j : ℕ} (t : BarySimplex j) : bary (affine t) (affine_mem t) = t := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun b => ?_) i
  · change 1 - (∑ b : Fin j, t.val b.succ) = t.val 0
    have total := t.property.2
    rw [Fin.sum_univ_succ] at total
    linarith
  · exact congrFun (affine_bary (affine t) (affine_mem t)) b

theorem extensions_eqOn {j : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex j E)
    (g h : Param j → E) (hg : ∀ t, g (affine t) = s t) (hh : ∀ t, h (affine t) = s t) :
    Set.EqOn g h (OMA.S_wp_hodge_conjecture.stdSimplex j) := by
  intro u hu
  simpa only [affine_bary] using (hg (bary u hu)).trans (hh (bary u hu)).symm

theorem extensions_germ {j : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex j E)
    (g h : Param j → E) (hg : ∀ t, g (affine t) = s t) (hh : ∀ t, h (affine t) = s t)
    {u : Param j} (hu : u ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j)) :
    g =ᶠ[𝓝 u] h :=
  Filter.mem_of_superset (isOpen_interior.mem_nhds hu)
    (fun _ hv => extensions_eqOn s g h hg hh (interior_subset hv))

theorem extension_derivative {j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Simplex j E) (hs : IsSmoothSimplex s) (g : Param j → E)
    (hg : ∀ t, g (affine t) = s t) {u : Param j}
    (hu : u ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j)) :
    simplexExtension s u = g u ∧ fderiv ℝ (simplexExtension s) u = fderiv ℝ g u := by
  have pick (t : BarySimplex j) : simplexExtension s (affine t) = s t := by
    rw [simplexExtension, dif_pos hs]
    exact hs.choose_spec.2 t
  exact ⟨extensions_eqOn s _ _ pick hg (interior_subset hu),
    (extensions_germ s _ _ pick hg hu).fderiv_eq⟩

end W863SimplexInterior

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
open OMA.S_wp_hodge_conjecture
namespace SimplexStokes
noncomputable section
variable {n : ℕ}

def basisVec (i : Fin n) : Param n := Pi.single i (1 : ℝ)

open W863SimplexInterior
theorem closed_domain (n : ℕ) : IsClosed (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  have h : OMA.S_wp_hodge_conjecture.stdSimplex n = (⋂ j : Fin n, {u : Param n | 0 ≤ u j}) ∩
      {u : Param n | ∑ j, u j ≤ 1} := by
    ext u
    simp [OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [h]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const)

abbrev Domain (n : ℕ) := OMA.S_wp_hodge_conjecture.stdSimplex n

lemma convex_domain : Convex ℝ (Domain n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simpa using hab.le)

lemma inside_ae : ∀ᵐ x ∂volume.restrict (Domain n), x ∈ interior (Domain n) := by
  rw [ae_restrict_iff' (closed_domain _).measurableSet]
  have hf : ∀ᵐ x : Param n, x ∉ frontier (Domain n) := by
    rw [ae_iff]
    simpa using (convex_domain (n := n)).addHaar_frontier volume
  exact hf.mono fun x h hx => by
    by_contra hn
    exact h ⟨subset_closure hx,hn⟩

variable {N : ℕ}
lemma period_formula (η : AmbientForm (HSpace N) n) (s : Simplex n (HSpace N))
    (g : Param n → HSpace N) (hg : ContDiff ℝ ∞ g) (he : ∀ t, g (affine t) = s t) :
    simplexPeriod η s = ∫ x in Domain n, η (g x) (fun i => fderiv ℝ g x (basisVec i)) := by
  have hs : IsSmoothSimplex s := ⟨g,contDiff_infty.mp hg,he⟩
  apply integral_congr_ae
  filter_upwards [inside_ae (n := n)] with x hx
  obtain ⟨e,d⟩ := extension_derivative s hs g he hx
  simp only [e,d,basisVec]


end
end SimplexStokes
end VerifiedStokes


open OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open VerifiedStokes.W863SimplexInterior VerifiedStokes.SimplexStokes
open scoped Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {n N q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set (HSpace n)} {c : Chain q (HSpace n)}

lemma germ_in {s : Simplex q (HSpace n)} (hi : ∀ t, s t ∈ K)
    {g : Param q → HSpace n} (eg : ∀ t, g (affine t) = s t)
    {y : Param q} (hy : y ∈ interior (Domain q)) : ∀ᶠ w in 𝓝 y, g w ∈ K := by
  filter_upwards [mem_interior_iff_mem_nhds.mp hy] with w hw
  have e := eg (bary w hw)
  rw [affine_bary] at e
  rw [e]
  exact hi _

theorem period_tangent {a b : AmbientForm (HSpace n) q}
    (hu : ChainIn K c) (hs : IsSmoothChain c)
    (h : ∀ (g : Param q → HSpace n), ContDiff ℝ ∞ g → ∀ x,
      (∀ᶠ w in 𝓝 x, g w ∈ K) → back g a x = back g b x) :
    period a c = period b c := by
  unfold period Finsupp.sum
  apply Finset.sum_congr rfl
  intro s sm
  have ne := Finsupp.mem_support_iff.mp sm
  obtain ⟨g,d,e⟩ := hs s ne
  have dg := contDiff_infty.mpr d
  dsimp only
  rw [period_formula _ _ g dg e,period_formula _ _ g dg e]
  congr 1
  apply integral_congr_ae
  filter_upwards [inside_ae (n:=q)] with y hy
  exact DFunLike.congr_fun (h g dg y (germ_in (hu s ne) e hy)) basisVec


end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open LocalPotential GraphTransfer Set Filter Function
open scoped Topology ContDiff BigOperators
namespace LocalTrace
noncomputable section

variable {n d k q : ℕ} {X : Set (HSpace n)}

lemma dimension (k : ℕ) : Module.finrank ℝ (HChartSpace (k+1)) = 2*k+2 := by
  simp [HChartSpace,Module.finrank_pi_fintype,Complex.finrank_real_complex]
  omega

def frame (C : Chart X d) (x : HSpace n) : HChartSpace d →L[ℝ] HSpace n :=
  fderiv ℝ C.P (C.Q x)

lemma retraction {C : Chart X d} {x : HSpace n} (hx : x ∈ X ∩ C.V)
    (v : HChartSpace d) : fderiv ℝ C.Q x (frame C x v) = v := by
  obtain ⟨hu,eq⟩ := C.right x hx
  have germ : C.Q ∘ C.P =ᶠ[𝓝 (C.Q x)] id := by
    filter_upwards [C.hol.1.mem_nhds hu] with t ht
    exact C.left t ht
  have h := germ.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ (C.sq.differentiable (by simp) _) (C.sm.differentiable (by simp) _),
    eq,fderiv_id] at h
  exact DFunLike.congr_fun h v

lemma through {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {p : T → HSpace n} {x : T} {C : Chart X d}
    (dp : DifferentiableAt ℝ p x) (hx : ∀ᶠ y in 𝓝 x, p y ∈ X)
    (hv : p x ∈ C.V) (v : Fin q → T) :
    ∃ u : Fin q → HChartSpace d, fderiv ℝ p x ∘ v = frame C (p x) ∘ u := by
  have germ : C.P ∘ (C.Q ∘ p) =ᶠ[𝓝 x] p := by
    filter_upwards [hx,dp.continuousAt.preimage_mem_nhds (C.op.mem_nhds hv)] with y hy hvy
    exact (C.right _ ⟨hy,hvy⟩).2
  have dq := (C.sq.differentiable (by simp) _).comp x dp
  have h := germ.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ (C.sm.differentiable (by simp) _) dq] at h
  refine ⟨fderiv ℝ (C.Q ∘ p) x ∘ v,?_⟩
  rw [← h]
  rfl

end
end LocalTrace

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

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection ContinuousAlternatingMap
open scoped Topology ContDiff BigOperators
namespace DensityPair
noncomputable section
variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {m : ℕ}

abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) :=
  E [⋀^Fin m]→L[ℝ] ℂ

def scale (b : Form E m) : ℂ →L[ℝ] Form E m :=
  (ContinuousLinearMap.lsmul ℝ ℂ).flip b

def first (l : E →L[ℝ] ℂ) (b : Form E m) : Form E (m+1) :=
  alternatizeUncurryFin ((scale b).comp l)

lemma first_value (l : E →L[ℝ] ℂ) (b : Form E m) (v : Fin (m+1) → E) :
    first l b v = ∑ i : Fin (m+1), (-1:ℤ)^i.val • (l (v i) * b (i.removeNth v)) := by
  rw [first,alternatizeUncurryFin_apply]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma take_cons (w : E) (v : Fin (m+1) → E) (i : Fin (m+1)) :
    i.succ.removeNth (Fin.cons w v : Fin (m+2) → E) = (Fin.cons w (i.removeNth v) : Fin (m+1) → E) :=
  Fin.cons_comp_succ_succAbove w v i

lemma first_cons (l : E →L[ℝ] ℂ) (b : Form E (m+1)) (w : E) (v : Fin (m+1) → E) :
    first l b (Fin.cons w v) = l w * b v - first l (b.curryLeft w) v := by
  rw [first_value,Fin.sum_univ_succ,first_value]
  simp [Fin.cons_succ,Fin.removeNth_zero,Fin.tail_cons,take_cons,
    pow_succ,sub_eq_add_neg]
  rfl

def tensor (b : Two E) (a : Form E m) : E →L[ℝ] E →L[ℝ] Form E m :=
  (ContinuousLinearMap.compL ℝ E ℂ (Form E m) (scale a)).comp (bil b)

def double (b : Two E) (a : Form E m) : Form E (m+2) :=
  alternatizeUncurryFin (alternatizeUncurryFinCLM ℝ E ℂ ∘L tensor b a)

def product (b : Two E) (a : Form E m) : Form E (m+2) := (2:ℂ)⁻¹ • double b a

lemma skew (b : Two E) (u v : E) : bil b v u = -bil b u v := by
  have d (w : E) : bil b w w = 0 := by
    rw [bil_eq]
    exact b.map_eq_zero_of_eq ![w,w] (show (![w,w] : Fin 2 → E) 0 =
      (![w,w] : Fin 2 → E) 1 by rfl) (by decide)
  have a := d (u+v)
  simp only [map_add,_root_.add_apply,d,zero_add,add_zero] at a
  linear_combination a

lemma triangular (b : Two E) (a : Form E m) (v : Fin (m+2) → E) :
    product b a v = ∑ i : Fin (m+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
      (b ![v i.castSucc,v j.succ] * a (j.removeNth (i.castSucc.removeNth v))) := by
  unfold product double
  rw [ContinuousAlternatingMap.smul_apply,alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_apply,
      Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm]
  congr 1
  have e (u w : E) (t) : tensor b a u w t = bil b u w * a t := rfl
  rw [e,e,skew b (v i.castSucc),bil_eq,smul_eq_mul]
  ring

lemma double_value (b : Two E) (a : Form E m) (v : Fin (m+2) → E) :
    double b a v = ∑ i : Fin (m+2), (-1:ℤ)^i.val •
      first (bil b (v i)) a (i.removeNth v) := by
  rw [double,alternatizeUncurryFin_apply]
  rfl

lemma double_cons (b : Two E) (a : Form E (m+1)) (w : E) (v : Fin (m+2) → E) :
    double b a (Fin.cons w v) =
      first (bil b w) a v + first (bil b w) a v + double b (a.curryLeft w) v := by
  rw [double_value,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.removeNth_zero,Fin.tail_cons,take_cons,
    Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,first_cons]
  rw [double_value,add_assoc (G := ℂ)]
  congr 1
  rw [first_value,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [skew b w,neg_mul,smul_sub,smul_neg]
  abel
end
end DensityPair

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection ContinuousAlternatingMap
open scoped Topology ContDiff BigOperators
namespace DensityPair
noncomputable section
variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] {m : ℕ}

lemma excessive (ht : Module.finrank ℝ T = m+2) (D : T →L[ℝ] E)
    (A : Form E (m+3)) (w : T) (v : Fin (m+2) → T) :
    A (Fin.cons (D w) (D ∘ v)) = 0 := by
  have z : A.compContinuousLinearMap D = 0 := by
    let e := Module.finBasisOfFinrankEq ℝ _ ht
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply e.ext_alternating
    intro i hi
    have h := Fintype.card_le_of_injective i hi
    simp only [Fintype.card_fin] at h
    omega
  have h := DFunLike.congr_fun z (Fin.cons w v)
  have e : D ∘ Fin.cons w v = Fin.cons (D w) (D ∘ v) := by
    funext j
    cases j using Fin.cases <;> simp
  rw [compContinuousLinearMap_apply,e] at h
  exact h

/-- Contract a top form twice, then wedge a two-form back in.
The degree bound is only needed on the source of D. -/
lemma recover (ht : Module.finrank ℝ T = m+2) (D : T →L[ℝ] E)
    (b : Two E) (A : Form E (m+2)) (u w : T) (v : Fin (m+2) → T) :
    product b ((A.curryLeft (D u)).curryLeft (D w)) (D ∘ v) =
      b ![D u,D w] * A (D ∘ v) := by
  have e := excessive ht D (first (bil b (D w)) A) u v
  have h := excessive ht D (double b (A.curryLeft (D u))) w v
  rw [first_cons,skew b (D u),bil_eq] at e
  rw [double_cons] at h
  rw [product,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  linear_combination h / 2 + e

end
end DensityPair

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection ContinuousAlternatingMap
open scoped Topology ContDiff BigOperators
namespace DensityPair
noncomputable section
variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] {m : ℕ}

def minor (f g : E →L[ℝ] ℂ) : Two E :=
  first f (ofSubsingleton ℝ E ℂ (0 : Fin 1) g)

lemma eval_minor (f g : E →L[ℝ] ℂ) (u w : E) :
    minor f g ![u,w] = f u * g w - f w * g u := by
  rw [minor,first_value,Fin.sum_univ_two]
  change (-1:ℤ)^0 • (f u * g w) + (-1:ℤ)^1 • (f w * g u) = _
  simp [sub_eq_add_neg]

lemma cut (f g : E →L[ℝ] ℂ) (u w : E) (A : Form E m) (v : Fin m → E)
    (fw : f w = 0) (fv : ∀ i, f (v i) = 0) (gv : ∀ i, g (v i) = 0) :
    product (minor f g) A (Fin.cons u (Fin.cons w v)) = f u * g w * A v := by
  rw [triangular, Finset.sum_eq_single (0 : Fin (m+1))]
  · rw [Finset.sum_eq_single (0 : Fin (m+1))]
    · simp [Fin.removeNth_zero,Fin.tail_cons,eval_minor,fw]
    · intro j _ h
      cases j using Fin.cases
      · contradiction
      · simp [eval_minor,fv,gv]
    · simp
  · intro i _ ne
    apply Finset.sum_eq_zero
    intro j h
    have ij := (Finset.mem_Ici.mp h)
    cases i using Fin.cases
    · contradiction
    · cases j using Fin.cases
      · simp at ij
      · simp [eval_minor,fv,gv]
  · simp

lemma separation {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] (ht : Module.finrank ℝ T = m+1) (v : Fin m → T) :
    ∃ (w : T) (L : T →L[ℝ] ℂ), L w ≠ 0 ∧ ∀ i, L (v i) = 0 := by
  have hs : Submodule.span ℝ (Set.range v) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun eq => ?_
    have h := finrank_le_of_span_eq_top eq
    rw [ht,Fintype.card_fin] at h
    omega
  obtain ⟨L,ne,hk⟩ := Submodule.exists_le_ker_of_lt_top _ hs
  obtain ⟨w,hw⟩ := DFunLike.ne_iff.mp ne
  refine ⟨w,Complex.ofRealCLM.comp L.toContinuousLinearMap,
    Complex.ofReal_ne_zero.mpr hw,?_⟩
  intro i
  have eq : L (v i) = 0 := LinearMap.mem_ker.mp
    (hk (Submodule.subset_span (Set.mem_range_self i)))
  change (↑(L (v i)) : ℂ) = 0
  rw [eq,Complex.ofReal_zero]

theorem detects (ht : Module.finrank ℝ T = m+2) (D : T →L[ℝ] E) (Q : E →L[ℝ] T)
    (h : ∀ u, Q (D u) = u) (A : Form E m) (v : Fin m → T)
    (z : ∀ (b : Two E) (t : Fin (m+2) → T), product b A (D ∘ t) = 0) :
    A (D ∘ v) = 0 := by
  obtain ⟨w,g,ng,hg⟩ := separation ht (Fin.cons 0 v)
  obtain ⟨u,f,nf,hf⟩ := separation ht (Fin.cons w v)
  have e := z (minor (f.comp Q) (g.comp Q)) (Fin.cons u (Fin.cons w v))
  have c : D ∘ Fin.cons u (Fin.cons w v) = Fin.cons (D u) (Fin.cons (D w) (D ∘ v)) := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases <;> rfl
  rw [c,cut] at e
  · simp only [ContinuousLinearMap.comp_apply,h] at e
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero nf ng)
  · simpa only [ContinuousLinearMap.comp_apply,h,Fin.cons_zero] using hf 0
  · intro i
    simpa only [ContinuousLinearMap.comp_apply,h,Function.comp_apply,Fin.cons_succ] using hf i.succ
  · intro i
    simpa only [ContinuousLinearMap.comp_apply,h,Function.comp_apply,Fin.cons_succ] using hg i.succ
end
end DensityPair

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection
open scoped Topology ContDiff BigOperators
namespace DensityPair
noncomputable section
variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T] {m : ℕ}

lemma real_det (t : ℂ) (ht : ‖t‖ = 1) :
    LinearMap.det ((t • (LinearMap.id : T →ₗ[ℂ] T)).restrictScalars ℝ) = 1 := by
  rw [LinearMap.det_restrictScalars,LinearMap.det_smul,LinearMap.det_id,mul_one,
    map_pow,Algebra.norm_complex_apply,Complex.normSq_eq_norm_sq,ht,one_pow,one_pow]

lemma top_invariant (dim : Module.finrank ℝ T = m) (D : T →L[ℝ] E)
    (A : Form E m) (t : ℂ) (ht : ‖t‖ = 1) (v : Fin m → T) :
    A (fun j => D (t • v j)) = A (D ∘ v) := by
  let e := Module.finBasisOfFinrankEq ℝ _ dim
  let L := (t • (LinearMap.id : T →ₗ[ℂ] T)).restrictScalars ℝ
  have det : LinearMap.det L = 1 := real_det t ht
  have aux (f : T [⋀^Fin m]→ₗ[ℝ] ℝ) : f (L ∘ v) = f v := by
    rw [f.eq_smul_basis_det e]
    simp only [AlternatingMap.smul_apply,Module.Basis.det_comp,det,one_mul]
  let a := (A.compContinuousLinearMap D).toAlternatingMap
  exact Complex.ext (aux (Complex.reCLM.toLinearMap.compAlternatingMap a))
    (aux (Complex.imCLM.toLinearMap.compAlternatingMap a))

end
end DensityPair

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection
open scoped Topology ContDiff BigOperators
namespace DensityPair
noncomputable section
variable {E T J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] {m : ℕ}
  [Fintype J]

omit [FiniteDimensional ℝ E] in
lemma pull_eval (P : E →L[ℝ] E) (b : Two E) (u w : E) :
    pull P b ![u,w] = b ![P u,P w] := by
  change b (P ∘ ![u,w]) = _
  congr 1
  funext i
  fin_cases i <;> rfl

def coord (e : Module.Basis J ℝ E) (i : J) : E →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (e.coord i).toContinuousLinearMap

lemma along (e : Module.Basis J ℝ E) (P : E →L[ℝ] E)
    (b : Two E) (u w : E) :
    ∑ i, ∑ j, b ![P (e i),P (e j)] * (coord e i u * coord e j w) = b ![P u,P w] := by
  have h (i j : J) :
      b ![P (e i),P (e j)] * (coord e i u * coord e j w) =
        bil b (P (e.repr u i • e i)) (P (e.repr w j • e j)) := by
    rw [map_smul,map_smul,map_smul,smul_apply,map_smul,
      bil_eq,Complex.real_smul,Complex.real_smul]
    change _ * ((e.repr u i : ℂ) * (e.repr w j : ℂ)) = _
    ring
  simp_rw [h,← map_sum,e.sum_repr]
  rw [← sum_apply,← map_sum,← map_sum,e.sum_repr,bil_eq]

theorem expansion (e : Module.Basis J ℝ E) (P : E →L[ℝ] E) (b : Two E) :
    (2:ℂ)⁻¹ • ∑ i, ∑ j, b ![P (e i),P (e j)] • minor (coord e i) (coord e j) =
      pull P b := by
  apply ContinuousAlternatingMap.ext
  intro v
  obtain ⟨u,w,h⟩ : ∃ u w, v = ![u,w] := by
    refine ⟨v 0,v 1,?_⟩
    funext i
    fin_cases i <;> rfl
  rw [h]
  simp only [ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.sum_apply,
    smul_eq_mul,eval_minor,mul_sub,Finset.sum_sub_distrib]
  have r : b ![P w,P u] = -b ![P u,P w] := by
    simpa only [bil_eq] using skew b (P u) (P w)
  have t : pull P b ![u,w] = b ![P u,P w] := pull_eval P b u w
  rw [t,along e P b u w,along e P b w u,r]
  ring

def represent (e : Module.Basis J ℝ E) (P : E →L[ℝ] E)
    (B : Two E →L[ℂ] Form E (m+2)) : Form E m :=
  (2:ℂ)⁻¹ • ∑ i, ∑ j,
    ((B (minor (coord e i) (coord e j))).curryLeft (P (e i))).curryLeft (P (e j))

omit [FiniteDimensional ℝ E] in
lemma product_sum (b : Two E) (A : J → Form E m) (v : Fin (m+2) → E) :
    product b (∑ i, A i) v = ∑ i, product b (A i) v := by
  simp only [triangular,ContinuousAlternatingMap.sum_apply,Finset.mul_sum,Finset.smul_sum]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun (i : J) (j : Fin (m+1)) =>
    ∑ a ∈ Finset.Ici j, (-1:ℤ)^(j.val+a.val) •
      (b ![v j.castSucc,v a.succ] * A i (a.removeNth (j.castSucc.removeNth v))))]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

omit [FiniteDimensional ℝ E] in
lemma product_scalar (b : Two E) (A : Form E m) (r : ℂ) (v : Fin (m+2) → E) :
    product b (r • A) v = r * product b A v := by
  rw [triangular,triangular,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ContinuousAlternatingMap.smul_apply,smul_eq_mul, zsmul_eq_mul]
  ring

theorem representation (e : Module.Basis J ℝ E) (P : E →L[ℝ] E)
    (B : Two E →L[ℂ] Form E (m+2)) (ht : Module.finrank ℝ T = m+2) (D : T →L[ℝ] E)
    (hp : ∀ u, ∃ t, P u = D t) (b : Two E) (v : Fin (m+2) → T) :
    product b (represent e P B) (D ∘ v) = B (pull P b) (D ∘ v) := by
  rw [← expansion e P b,represent,product_scalar]
  simp only [map_smul,map_sum,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sum_apply,smul_eq_mul,product_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨u,hu⟩ := hp (e i)
  obtain ⟨w,hw⟩ := hp (e j)
  rw [hu,hw,recover ht]
end
end DensityPair

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection
open scoped Topology ContDiff BigOperators
namespace DensityPair
noncomputable section
variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℂ T]

def rot (J : E →L[ℝ] E) (z : ℂ) : E →L[ℝ] E :=
  z.re • ContinuousLinearMap.id ℝ E + z.im • J

lemma coordinates (t : ℂ) (v : T) : t • v = t.re • v + t.im • Complex.I • v := by
  conv_lhs => rw [← Complex.re_add_im t]
  rw [add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]

lemma moves {J : E →L[ℝ] E} {D : T →L[ℝ] E} (h : ∀ v, J (D v) = D (Complex.I • v))
    (z : ℂ) (v : T) : rot J z (D v) = D (z • v) := by
  rw [coordinates z v]
  simp [rot,h]

def eigen (c t : ℂ) : ℂ := (t.re:ℂ) - c * (t.im:ℂ)

lemma scaled (c : ℂ) (q : c^2 = -1) (b : Two T) (t : ℂ) (u w : T) :
    component c b (t • u) (t • w) = eigen c t ^ 2 * component c b u w := by
  have left (v : T) : component c b (t • u) v = eigen c t * component c b u v := by
    simp only [component,smul_comm Complex.I t]
    simp only [coordinates t,neg_i,← bil_eq,map_add,map_neg,
      map_smul,smul_apply,add_apply,neg_apply,Complex.real_smul,eigen]
    linear_combination (t.im:ℂ) * (bil b (Complex.I • u) v +
      c * bil b (Complex.I • u) (Complex.I • v)) * q
  have right : component c b u (t • w) = eigen c t * component c b u w := by
    simp only [component,smul_comm Complex.I t]
    simp only [coordinates t,neg_i,← bil_eq,map_add,map_neg,
      map_smul,Complex.real_smul,eigen]
    linear_combination (t.im:ℂ) * (bil b u (Complex.I • w) +
      c * bil b (Complex.I • u) (Complex.I • w)) * q
  rw [left,right,pow_two,mul_assoc]

lemma pull_eigen {J : E →L[ℝ] E} {D : T →L[ℝ] E} (h : ∀ v, J (D v) = D (Complex.I • v))
    (c : ℂ) (q : c^2 = -1) (b : Two E) (t : ℂ) (u w : T) :
    component c ((pull (rot J t) b).compContinuousLinearMap D) u w =
    eigen c t ^ 2 * component c (b.compContinuousLinearMap D) u w := by
  rw [← scaled c q]
  have a (x y : E) : pull (rot J t) b ![x,y] = b ![rot J t x,rot J t y] := by
    change b (rot J t ∘ ![x,y]) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [component,pair_eq,a,moves h,smul_comm Complex.I t]

lemma indices {k : ℕ} (hk : 0 < k) (c : ℂ) (hc : c = Complex.I ∨ c = -Complex.I) :
    ∃ a b : ℕ, a+b = 2*k ∧ a ≠ b ∧ ∀ t : ℂ, ‖t‖ = 1 →
      t^a * (star t)^b = eigen c (star t)^2 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have h (t : ℂ) (ht : ‖t‖ = 1) : t^r * (star t)^r = 1 := by
    rw [← mul_pow,Complex.star_def,Complex.mul_conj',ht,Complex.ofReal_one,one_pow,one_pow]
  rcases hc with rfl|rfl
  · refine ⟨r+2,r,by omega,by omega,?_⟩
    intro t ht
    have e : eigen Complex.I (star t) = t := by
      apply Complex.ext <;> simp [eigen]
    rw [e,pow_add,mul_right_comm,h _ ht,one_mul]
  · refine ⟨r,r+2,by omega,by omega,?_⟩
    intro t ht
    have e : eigen (-Complex.I) (star t) = star t := by
      apply Complex.ext <;> simp [eigen]
    rw [e,pow_add,← mul_assoc,h _ ht,one_mul]

end
end DensityPair

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection
open scoped Topology ContDiff BigOperators
namespace DensityPair
noncomputable section
variable {E T I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T] {m : ℕ}

lemma contract_smooth {a : E → Form E (m+1)} {v : E → E}
    (sa : ContDiff ℝ ∞ a) (sv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x => (a x).curryLeft (v x)) := by
  let l := (ContinuousAlternatingMap.curryLeftLI
      (𝕜 := ℝ) (E := E) (F := ℂ) (n := m)).toContinuousLinearMap
  exact (l.contDiff.comp sa).clm_apply sv

lemma represent_sm [FiniteDimensional ℝ E] [Fintype I] (e : Module.Basis I ℝ E)
    {P : E → E →L[ℝ] E} {B : E → Two E →L[ℂ] Form E (m+2)}
    (p : ContDiff ℝ ∞ P) (s : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun x => represent e (P x) (B x)) := by
  let a := fun i j x =>
    ((B x (minor (coord e i) (coord e j))).curryLeft (P x (e i))).curryLeft (P x (e j))
  have h (i j : I) : ContDiff ℝ ∞ (a i j) := by
    exact contract_smooth (contract_smooth
      (LocalSmoothing.field_app s (contDiff_const (c:=minor (coord e i) (coord e j))))
      (p.clm_apply (contDiff_const (c:=e i)))) (p.clm_apply (contDiff_const (c:=e j)))
  have d : ContDiff ℝ ∞ (fun x => ∑ i, ∑ j, a i j x) :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ => h i j
  exact d.const_smul (2:ℂ)⁻¹

lemma product_sub (b : Two E) (A C : Form E m) (v : Fin (m+2) → E) :
    product b (A-C) v = product b A v - product b C v := by
  simp only [triangular,ContinuousAlternatingMap.sub_apply,mul_sub,smul_sub,Finset.sum_sub_distrib]

omit [FiniteDimensional ℂ T] in
lemma product_move {J : E →L[ℝ] E} {D : T →L[ℝ] E}
    (h : ∀ v, J (D v) = D (Complex.I • v)) (t : ℂ) (ht : ‖t‖ = 1)
    (b : Two E) (A : Form E m) (v : Fin (m+2) → T) :
    product b (A.compContinuousLinearMap (rot J t)) (D ∘ v) =
    product (pull (rot J (star t)) b) A (D ∘ (fun j => t • v j)) := by
  have cancel (u : T) : rot J (star t) (D (t • u)) = D u := by
    rw [moves h,← mul_smul,Complex.star_def,Complex.conj_mul',ht,Complex.ofReal_one,one_pow,one_smul]
  rw [triangular,triangular]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pull_eval,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  simp only [Function.comp_apply,cancel]
  have e : rot J t ∘ j.removeNth (i.castSucc.removeNth (D ∘ v)) =
        j.removeNth (i.castSucc.removeNth (D ∘ (fun k => t • v k))) := by
    funext k
    exact moves h t _
  rw [e]

theorem pure (dim : Module.finrank ℝ T = m+2) (D : T →L[ℝ] E) (Q : E →L[ℝ] T)
    (r : ∀ v, Q (D v) = v) (J : E →L[ℝ] E) (h : ∀ v, J (D v) = D (Complex.I • v))
    (B : Two E →L[ℂ] Form E (m+2)) (A : Form E m)
    (rep : ∀ (b : Two E) (v : Fin (m+2) → T), product b A (D ∘ v) = B b (D ∘ v))
    (t : ℂ) (ht : ‖t‖ = 1) (w : ℂ) (hb : ∀ b, B (pull (rot J (star t)) b) = w • B b)
    (v : Fin m → T) : A (fun j => D (t • v j)) = w * A (D ∘ v) := by
  have s : (A.compContinuousLinearMap (rot J t) - w • A) (D ∘ v) = 0 := by
    apply detects dim D Q r
    intro b u
    rw [product_sub,product_move h t ht,product_scalar,rep,rep,hb,
        ContinuousAlternatingMap.smul_apply,smul_eq_mul]
    change w * B b (fun i => D (t • u i)) - _ = 0
    rw [top_invariant dim D _ t ht,sub_self]
  have e : rot J t ∘ (D ∘ v) = fun j => D (t • v j) := funext fun j => moves h t _
  rw [ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    e,ContinuousAlternatingMap.smul_apply,smul_eq_mul] at s
  exact sub_eq_zero.mp s

end
end DensityPair

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection LocalPotential LocalTrace
open scoped Topology ContDiff BigOperators
namespace DensityPair
noncomputable section

variable {n d m : ℕ} {X : Set (HSpace n)} {y : HSpace n}
    {J P : HSpace n → HSpace n →L[ℝ] HSpace n}

def kernel (X : Set (HSpace n)) (d : ℕ) (c : ℂ)
    (B : HSpace n → Two (HSpace n) →L[ℂ] Form (HSpace n) m) : Prop :=
  ∀ y ∈ X, ∀ b : Two (HSpace n), (∀ V g, HolLiftInto X V g → ∀ x ∈ V,
    plot g x = y → ∀ u w : HChartSpace d,
    component c (b.compContinuousLinearMap (fderiv ℝ (plot g) x)) u w = 0) → B y b = 0

variable {c : ℂ} {B : HSpace n → Two (HSpace n) →L[ℂ] Form (HSpace n) m}

lemma space_only (p : tangent X d P) (b : kernel X d c B) (hy : y ∈ X)
    (a : Two (HSpace n)) : B y (pull (P y) a) = B y a := by
  rw [← sub_eq_zero,← map_sub]
  apply b _ hy
  rintro V g h x mx rfl u w
  simp only [component,pair_eq,ContinuousAlternatingMap.sub_apply,pull_eval,p.1 V g h x mx,
    sub_self,mul_zero,add_zero]

lemma weight (j : acts X d J) (q : c^2 = -1) (b : kernel X d c B) (hy : y ∈ X)
    (t : ℂ) (a : Two (HSpace n)) :
    B y (pull (rot (J y) t) a) = (eigen c t)^2 • B y a := by
  rw [← sub_eq_zero,← map_smul,← map_sub]
  apply b _ hy
  rintro V g h x mx rfl u w
  have e := pull_eigen (D:=fderiv ℝ (plot g) x) (j V g h x mx) c q a t u w
  simp only [component,pair_eq] at e
  simp only [component,pair_eq,ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  linear_combination e

lemma frame_action (j : acts X d J) (C : Chart X d) (hy : y ∈ X ∩ C.V)
    (v : HChartSpace d) : J y (frame C y v) = frame C y (Complex.I • v) := by
  obtain ⟨h,r⟩ := C.right y hy
  have eq : plot C.g (C.Q y) = y := (C.rep _ h).symm.trans r
  have germ : C.P =ᶠ[𝓝 (C.Q y)] plot C.g := by
    filter_upwards [C.hol.1.mem_nhds h] with z hz
    exact C.rep _ hz
  have a := j _ _ C.hol _ h v
  rw [eq] at a
  unfold frame
  rw [germ.fderiv_eq]
  exact a

theorem tangential {k : ℕ} {I : Type} [Fintype I] (e : Module.Basis I ℝ (HSpace n))
    {M : HSpace n → Two (HSpace n) →L[ℂ] Form (HSpace n) (2*k+2)}
    (p : tangent X (k+1) P) (b : kernel X (k+1) c M)
    (C : Chart X (k+1)) (hy : y ∈ X ∩ C.V) (a : Two (HSpace n))
    (v : Fin (2*k+2) → HChartSpace (k+1)) :
    product a (represent e (P y) (M y)) (frame C y ∘ v) = M y a (frame C y ∘ v) := by
  have hp (u : HSpace n) : ∃ t, P y u = frame C y t :=
    ⟨fderiv ℝ C.Q y (P y u),(p.2 _ hy.1 C hy.2 u).symm⟩
  rw [representation e (P y) (M y) (dimension k) (frame C y) hp,space_only p b hy.1]

end
end DensityPair

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection LocalPotential LocalTrace GraphTransfer
open scoped Topology ContDiff BigOperators
namespace DensityPair
noncomputable section
variable {n k : ℕ} {X : Set (HSpace n)}
    {J P : HSpace n → HSpace n →L[ℝ] HSpace n}
    {c : ℂ} {B : HSpace n → Two (HSpace n) →L[ℂ] Form (HSpace n) (2*k+2)}

theorem on_lift {I : Type} [Fintype I] (e : Module.Basis I ℝ (HSpace n))
    (hx : SmoothProj n (k+1) X) (j : acts X (k+1) J) (p : tangent X (k+1) P)
    (q : c^2 = -1) (b : kernel X (k+1) c B)
    {V : Set (HChartSpace (k+1))} {g : HChartSpace (k+1) → Fin (n+1) → ℂ}
    (h : HolLiftInto X V g) {x : HChartSpace (k+1)} (m : x ∈ V)
    (t : ℂ) (ht : ‖t‖ = 1) (v : Fin (2*k) → HChartSpace (k+1)) :
    let y := plot g x
    let η := represent e (P y) (B y)
    let D := fderiv ℝ (plot g) x
    η (fun i => D (t • v i)) = (eigen c (star t))^2 * η (D ∘ v) := by
  intro y η D
  have mx : y ∈ X := (h.2.2 _ m).2
  obtain ⟨C,hy⟩ := charts hx y mx
  have z : y ∈ X ∩ C.V := ⟨mx,hy⟩
  have sm := (plot_smooth h x m).differentiableAt (by simp)
  have mem : ∀ᶠ u in 𝓝 x, plot g u ∈ X := by
    filter_upwards [h.1.mem_nhds m] with u hu
    exact (h.2.2 _ hu).2
  obtain ⟨w,hw⟩ := through (C:=C) sm mem hy v
  change D ∘ v = frame C y ∘ w at hw
  have hw' : (fun i => D (t • v i)) = (fun i => frame C y (t • w i)) := by
    funext i
    have e' : D (v i) = frame C y (w i) := congrFun hw i
    rw [← moves (D:=D) (j V g h x m),e',moves (frame_action j C z)]
  rw [hw,hw']
  exact pure (dimension k) (frame C y) (fderiv ℝ C.Q y) (retraction z) (J y)
    (frame_action j C z) (B y) η (tangential e p b C z) t ht _
    (weight j q b mx (star t)) w

set_option maxHeartbeats 900000 in
theorem density : OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H4 := by
  intro n k X hx A W F hk z xz sz B sB l
  obtain ⟨c,hc,h⟩ := l
  have q : c^2 = -1 := by
    rcases hc with rfl|rfl <;> simp [Complex.I_sq]
  have b : kernel X (k+1) c B := by
    intro y hy a g
    apply h y hy a
    intro V f hf x mx r D u w
    have e := g V f hf x mx r u w
    simp only [component,pair_eq] at e
    exact e
  obtain ⟨J,_,j⟩ := direction hx
  obtain ⟨P,sP,p⟩ := projection hx
  let e := Module.finBasis ℝ (HSpace n)
  let η : W (2*k) := fun y => represent e (P y) (B y)
  refine ⟨η,represent_sm e sP sB,?_,?_⟩
  · obtain ⟨a,r,d,ne,w⟩ := indices hk c hc
    refine ⟨a,r,d,ne,?_⟩
    intro V g hg x mx D t ht v
    rw [w t ht]
    exact on_lift e hx j p q b hg mx t ht v
  · intro θ _
    refine ⟨fun x => product (θ x) (η x),fun x v => triangular _ _ _,?_⟩
    apply period_tangent xz sz
    intro f df x m
    obtain ⟨C,hy⟩ := charts hx (f x) m.self_of_nhds
    apply ContinuousAlternatingMap.ext
    intro v
    obtain ⟨u,hu⟩ := through (C:=C) (df.differentiable (by simp) x) m hy v
    change product (θ (f x)) (η (f x)) (fderiv ℝ f x ∘ v) =
      B (f x) (θ (f x)) (fderiv ℝ f x ∘ v)
    rw [hu]
    exact tangential e p b C ⟨m.self_of_nhds,hy⟩ _ u

end
end DensityPair

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H4 := by
  exact DensityPair.density
