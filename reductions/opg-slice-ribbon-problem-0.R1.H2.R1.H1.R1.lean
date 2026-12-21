import OMAReductions.R_opg_slice_ribbon_problem_0_R1_H2_R1

-- Reduction opg-slice-ribbon-problem-0.R1.H2.R1.H1.R1 of step opg-slice-ribbon-problem-0.R1.H2.R1.H1
-- Credit: @para1lel

/-!
The single-maximum step is split into geometry on S³ and scalar separation on
a line. H1 asks for an immersed disk with separated preimage sheets of its
double points, with the interior one straightened onto a diameter. It does
not prescribe a height or a disk in B⁴. H2 asks for a positive smooth profile
p with a Morse condition on F(s)=(1-s²)p(s) and two strict thresholds.

For a point (s,t) of the disk the new squared radius is
  h(s,t) = 1 - c (1-s²-t²)p(s)/(1+C t²).
We choose C large by compactness of the second sheet and c small to keep
h positive. Off the axis its vertical derivative cannot vanish in the disk.
On the axis its Hessian at a critical point is diagonal with entries
-c F''(s) and 2c(p(s)+C F(s)). The endpoint derivative excludes boundary
critical points. Finally, normalization recovers the original immersion
from the lift, while the strict thresholds separate all collisions.
-/
namespace OMA.R_opg_slice_ribbon_problem_0_R1_H2_R1_H1_R1
open Set Metric Filter OMA.S_opg_slice_ribbon_problem_0
open scoped Topology ContDiff

/-- Geometric step. The two preimages of any collision lie on opposite sheets.
The lower sheet has been straightened into the open horizontal diameter. -/
def H1 : Prop :=
  ∀ K : Set (Euclidean 4),
    (¬ ∃ ι : Euclidean 2 →ₗᵢ[ℝ] Euclidean 4, (fun x => ι x) '' BoundaryCircle = K) →
    (∃ f₀ : Euclidean 2 → Euclidean 4, IsSliceDisk f₀ ∧ f₀ '' BoundaryCircle = K ∧
      (∀ x ∈ Metric.ball (0 : Euclidean 2) 1, fderiv ℝ (radialHeight f₀) x = 0 →
        Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight f₀)) x)) ∧
      ∃! x₀ : Euclidean 2, x₀ ∈ Metric.ball (0 : Euclidean 2) 1 ∧
        fderiv ℝ (radialHeight f₀) x₀ = 0 ∧ IsLocalMax (radialHeight f₀) x₀ ∧
        0 < radialHeight f₀ x₀ ∧ radialHeight f₀ x₀ < 1 ∧
        fderiv ℝ (fderiv ℝ (radialHeight f₀)) x₀
            (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
            (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
          fderiv ℝ (fderiv ℝ (radialHeight f₀)) x₀
            (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
            (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) < 0) →
    ∃ (u : Euclidean 2 → Euclidean 4) (A : Set ℝ) (B : Set (Euclidean 2)),
      ContDiff ℝ ∞ u ∧ (∀ x, ‖u x‖ = 1) ∧ u '' BoundaryCircle = K ∧
      (∀ x ∈ UnitDisk, Function.Injective (fderiv ℝ u x)) ∧
      IsCompact A ∧ A ⊆ Ioo (-1) 1 ∧ IsCompact B ∧
      (∀ b ∈ B, b 1 = 0 → b 0 ∉ A) ∧
      ∀ x ∈ UnitDisk, ∀ y ∈ UnitDisk, u x = u y → x ≠ y →
        (x 1 = 0 ∧ x 0 ∈ A ∧ y ∈ B) ∨ (y 1 = 0 ∧ y 0 ∈ A ∧ x ∈ B)

/-- Scalar separation on a line. The profile is Morse in the open interval. -/
def H2 : Prop :=
  ∀ A T : Set ℝ, IsCompact A → A ⊆ Ioo (-1) 1 → IsCompact T → Disjoint A T →
    ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ (∀ s, 0 < p s) ∧
      let F := fun s => (1-s^2)*p s
      (∀ s ∈ A, 1 < F s) ∧ (∀ s ∈ T, F s < 1) ∧
        ∀ s ∈ Ioo (-1 : ℝ) 1, deriv F s = 0 → deriv (deriv F) s ≠ 0


/-- A height separating collisions lifts the immersion to an embedding.
Normalizing the result recovers the immersion, including on tangent vectors. -/
theorem liftDisk {u : Euclidean 2 → Euclidean 4} {h : Euclidean 2 → ℝ}
    (hu : ContDiff ℝ ∞ u) (unit : ∀ x, ‖u x‖ = 1)
    (imm : ∀ x ∈ UnitDisk, Function.Injective (fderiv ℝ u x))
    (hh : ContDiff ℝ ∞ h) (pos : ∀ x, 0 < h x)
    (le : ∀ x ∈ UnitDisk, h x ≤ 1)
    (bd : ∀ x, h x = 1 ↔ x ∈ BoundaryCircle)
    (sep : ∀ x ∈ UnitDisk, ∀ y ∈ UnitDisk, u x = u y → h x = h y → x = y)
    (crit : ∀ x ∈ UnitDisk, fderiv ℝ h x = 0 → x ∈ ball (0 : Euclidean 2) 1 ∧
        Function.Injective (fderiv ℝ (fderiv ℝ h) x) ∧ ¬ IsLocalMax h x) :
    ∃ g : Euclidean 2 → Euclidean 4, IsSliceDisk g ∧
      g '' BoundaryCircle = u '' BoundaryCircle ∧ IsRibbonPosition g := by
  let g := fun x => Real.sqrt (h x) • u x
  have cg : ContDiff ℝ ∞ g := (hh.sqrt fun x => (pos x).ne').smul hu
  have size (x) : ‖g x‖ = Real.sqrt (h x) := by
    simp [g,norm_smul,unit,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have height : radialHeight g = h := by
    ext x
    rw [radialHeight,size,Real.sq_sqrt (pos x).le]
  let π := fun y : Euclidean 4 => ‖y‖⁻¹ • y
  have inv : π ∘ g = u := by
    ext1 x
    change ‖g x‖⁻¹ • g x = _
    rw [size]
    exact inv_smul_smul₀ (Real.sqrt_pos.mpr (pos x)).ne' _
  refine ⟨g,⟨cg,?_,?_⟩,?_,?_⟩
  · intro x hx y hy eq
    exact sep x hx y hy (by rw [← inv, Function.comp_apply,Function.comp_apply,eq])
      (by rw [← height,radialHeight,radialHeight,eq])
  · intro x hx
    rw [size,Real.sqrt_le_one,Real.sqrt_eq_one,height]
    refine ⟨?_,le x hx,bd x,fun hb he => ?_⟩
    · have nz : g x ≠ 0 := norm_ne_zero_iff.mp (by rw [size]; exact (Real.sqrt_pos.mpr (pos x)).ne')
      have diff : DifferentiableAt ℝ π (g x) :=
        ((differentiableAt_id.norm ℝ nz).inv (norm_ne_zero_iff.mpr nz)).smul differentiableAt_id
      intro v w eq
      apply imm x hx
      rw [← inv,fderiv_comp x diff (cg.differentiable (by simp) x)]
      simp only [ContinuousLinearMap.comp_apply,eq]
    · exact sphere_disjoint_ball.le_bot ⟨hb,(crit x hx he).1⟩
  · apply image_congr
    intro x hx
    simp [g,(bd x).mpr hx]
  · unfold IsRibbonPosition
    rw [height]
    exact fun x hx he => (crit x (ball_subset_closedBall hx) he).2

theorem normTwo (x : Euclidean 2) : ‖x‖^2 = (x 0)^2+(x 1)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]

/-- Compactness away from the diameter upgrades separation on the diameter
to separation from the whole second sheet with a single damping constant. -/
theorem damp {p : ℝ → ℝ} (hp : Continuous p) (pp : ∀ s, 0 < p s)
    {B : Set (Euclidean 2)} (hB : IsCompact B)
    (hb : ∀ b ∈ B, b 1 = 0 → (1-(b 0)^2)*p (b 0) < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ b ∈ B, (1-‖b‖^2)*p (b 0)/(1+C*(b 1)^2) < 1 := by
  let F := fun b : Euclidean 2 => (1-(b 0)^2)*p (b 0)
  have cf : Continuous F := by unfold F; fun_prop
  let S := B ∩ {b | 1 ≤ F b}
  have cs : IsCompact S := hB.inter_right (isClosed_le continuous_const cf)
  have nz (b : Euclidean 2) (h : b ∈ S) : b 1 ≠ 0 :=
    fun eq => (hb b h.1 eq).not_ge h.2
  have cr : ContinuousOn (fun b => F b / (b 1)^2) S :=
    cf.continuousOn.div (by fun_prop) fun b h => pow_ne_zero 2 (nz b h)
  obtain ⟨M,hM⟩ := cs.bddAbove_image cr
  refine ⟨max M 1,by positivity,fun b h => ?_⟩
  have ld : 0 < 1+max M 1*(b 1)^2 := by positivity
  apply (div_lt_one ld).mpr
  have le : (1-‖b‖^2)*p (b 0) ≤ F b := by
    unfold F
    rw [normTwo]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (pp _).le
  apply le.trans_lt
  by_cases eq : 1 ≤ F b
  · have mem : b ∈ S := ⟨h,eq⟩
    have hm : F b/(b 1)^2 ≤ M := hM ⟨b,mem,rfl⟩
    have aux := (div_le_iff₀ (sq_pos_of_ne_zero (nz b mem))).mp (hm.trans (le_max_left M 1))
    linarith
  · have aux : 0 ≤ max M 1*(b 1)^2 := by positivity
    linarith

/-- Moving off the diameter strictly increases height at each interior point
of the diameter, regardless of the oscillation of the one-variable profile. -/
theorem vertical {p : ℝ → ℝ} (pp : ∀ s, 0 < p s) {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    {x : Euclidean 2} (hx : x ∈ ball (0 : Euclidean 2) 1) (axis : x 1 = 0) :
    ¬ IsLocalMax (fun y : Euclidean 2 => 1-c*((1-‖y‖^2)*p (y 0)/(1+C*(y 1)^2))) x := by
  let f := fun t : ℝ => x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have cf : Continuous f := by unfold f; fun_prop
  have tend : Tendsto f (𝓝[>] 0) (𝓝 x) := by
    simpa [ContinuousWithinAt,f] using (cf.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
  intro mx
  obtain ⟨t, ht, he⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
    (tend.eventually mx)).exists
  have ht' : 0 < t := ht
  have h0 : f t 0 = x 0 := by simp [f]
  have h1 : f t 1 = t := by simp [f,axis]
  change 1-c*((1-‖f t‖^2)*p (f t 0)/(1+C*(f t 1)^2)) ≤
    1-c*((1-‖x‖^2)*p (x 0)/(1+C*(x 1)^2)) at he
  rw [normTwo,normTwo,h0,h1,axis] at he
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,div_one] at he
  have hnorm : ‖x‖ < 1 := by simpa using hx
  have hsq : (x 0)^2 < 1 := by
    have h : ‖x‖^2 < 1 := by nlinarith [norm_nonneg x]
    rw [normTwo,axis] at h
    simpa using h
  have hf : 0 < (1-(x 0)^2)*p (x 0) := mul_pos (by linarith) (pp _)
  have lt : (1-((x 0)^2+t^2))*p (x 0)/(1+C*t^2) < (1-(x 0)^2)*p (x 0) := by
    apply (div_lt_iff₀ (by positivity : 0 < 1+C*t^2)).mpr
    nlinarith [mul_pos (sq_pos_of_pos ht') (pp (x 0)), mul_pos hf (show 0 < C*t^2 by positivity)]
  linarith [mul_lt_mul_of_pos_left lt hc]

theorem along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Euclidean 2 → E} (hg : Differentiable ℝ g) (x v : Euclidean 2) :
    HasDerivAt (fun t : ℝ => g (x+t • v)) (fderiv ℝ g x v) 0 := by
  have ht := (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id' (0:ℝ)).smul_const v)
  simpa [Function.comp_def] using
    ((hg (x+(0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 ht)

theorem alongCoord {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x v : Euclidean 2) (i : Fin 2) :
    HasDerivAt (fun t : ℝ => f ((x+t • v) i)) (deriv f (x i) * v i) 0 := by
  have ht := (hasDerivAt_const (0:ℝ) (x i)).add ((hasDerivAt_id' (0:ℝ)).mul_const (v i))
  simpa [Function.comp_def] using (hf (x i+0*v i)).hasDerivAt.comp 0 ht

theorem partials {F G d : ℝ → ℝ}
    (cf : ContDiff ℝ ∞ F) (cg : ContDiff ℝ ∞ G) (cd : ContDiff ℝ ∞ d)
    (c : ℝ) (x v : Euclidean 2) :
    fderiv ℝ (fun y : Euclidean 2 => 1-c*(F (y 0)-G (y 0)*d (y 1))) x v =
      -c*(deriv F (x 0)*v 0 - (deriv G (x 0)*v 0*d (x 1)+G (x 0)*(deriv d (x 1)*v 1))) := by
  have af := alongCoord (cf.differentiable (by simp)) x v 0
  have ag := alongCoord (cg.differentiable (by simp)) x v 0
  have ad := alongCoord (cd.differentiable (by simp)) x v 1
  have hh : ContDiff ℝ ∞ (fun y : Euclidean 2 => 1-c*(F (y 0)-G (y 0)*d (y 1))) := by
    fun_prop
  have eq := (along (hh.differentiable (by simp)) x v).unique
    (((af.sub (ag.mul ad)).const_mul c).const_sub 1)
  simpa using eq

set_option maxHeartbeats 900000 in
theorem diagonal {F G d : ℝ → ℝ}
    (cf : ContDiff ℝ ∞ F) (cg : ContDiff ℝ ∞ G) (cd : ContDiff ℝ ∞ d)
    (c : ℝ) (x v w : Euclidean 2) (z : d (x 1) = 0) (z' : deriv d (x 1) = 0) :
    fderiv ℝ (fderiv ℝ (fun y : Euclidean 2 => 1-c*(F (y 0)-G (y 0)*d (y 1)))) x v w =
      -c*(deriv (deriv F) (x 0)*v 0*w 0 - G (x 0)*(deriv (deriv d) (x 1)*v 1*w 1)) := by
  have af := alongCoord ((contDiff_infty_iff_deriv.mp cf).2.differentiable (by simp)) x v 0
  have ag := alongCoord (cg.differentiable (by simp)) x v 0
  have ag' := alongCoord ((contDiff_infty_iff_deriv.mp cg).2.differentiable (by simp)) x v 0
  have ad := alongCoord (cd.differentiable (by simp)) x v 1
  have ad' := alongCoord ((contDiff_infty_iff_deriv.mp cd).2.differentiable (by simp)) x v 1
  have hh : ContDiff ℝ ∞ (fun y : Euclidean 2 => 1-c*(F (y 0)-G (y 0)*d (y 1))) := by
    fun_prop
  have a := (along ((hh.fderiv_right (m:=∞) le_rfl).differentiable (by simp)) x v).clm_apply
    (hasDerivAt_const (0:ℝ) w)
  simp only [partials cf cg cd] at a
  have eq := a.unique (((af.mul_const (w 0)).sub
    (((ag'.mul_const (w 0)).mul ad).add (ag.mul (ad'.mul_const (w 1))))).const_mul (-c))
  simpa [z,z'] using eq

theorem dampDeriv {C : ℝ} (hC : 0 < C) (s : ℝ) :
    deriv (fun t => t^2/(1+C*t^2)) s = 2*s/(1+C*s^2)^2 := by
  have hn : 1+C*s^2 ≠ 0 := by positivity
  have a := (hasDerivAt_id' s).pow 2
  have eq := (a.div ((a.const_mul C).const_add 1) hn).deriv
  simp only [Pi.pow_apply,Nat.cast_ofNat,show 2-1=(1:ℕ) by decide,pow_one,mul_one] at eq
  simp only [Pi.div_def,Pi.pow_def] at eq
  rw [eq]
  ring

theorem dampSecond {C : ℝ} (hC : 0 < C) :
    deriv (deriv (fun t => t^2/(1+C*t^2))) 0 = 2 := by
  rw [show deriv (fun t => t^2/(1+C*t^2)) = fun s => 2*s/(1+C*s^2)^2 from
    funext (dampDeriv hC)]
  have a := hasDerivAt_id' (0:ℝ)
  simpa [Pi.pow_def,Pi.div_def] using ((a.const_mul 2).div
    ((((a.pow 2).const_mul C).const_add 1).pow 2) (by simp)).deriv

theorem endDerivative {p : ℝ → ℝ} (cp : ContDiff ℝ ∞ p) (pp : ∀ s, 0 < p s)
    {s : ℝ} (le : s^2 ≤ 1) (z : deriv (fun t => (1-t^2)*p t) s = 0) :
    s ∈ Ioo (-1 : ℝ) 1 := by
  have eq := ((((hasDerivAt_id' s).pow 2).const_sub 1).mul
    ((cp.differentiable (by simp) s).hasDerivAt)).deriv
  simp only [Pi.mul_def,Pi.pow_def,Nat.cast_ofNat,show 2-1=(1:ℕ) by decide,pow_one,mul_one] at eq
  have ne : s^2 ≠ 1 := by
    intro hs
    rw [eq,hs] at z
    simp [ne_of_gt (pp s)] at z
    nlinarith
  have h := lt_of_le_of_ne le ne
  exact ⟨by nlinarith,by nlinarith⟩
set_option maxHeartbeats 1200000 in
/-- Calculus for a vertically damped extension. At a stationary point the
two diagonal entries of the Hessian are -c F''(s) and 2c(p(s)+C F(s)). -/
theorem calculus :
  ∀ p : ℝ → ℝ, ContDiff ℝ ∞ p → (∀ s, 0 < p s) →
    let F := fun s => (1-s^2)*p s
    (∀ s ∈ Ioo (-1 : ℝ) 1, deriv F s = 0 → deriv (deriv F) s ≠ 0) →
    ∀ C c : ℝ, 0 < C → 0 < c →
      let h := fun x : Euclidean 2 => 1 - c*((1-‖x‖^2)*p (x 0)/(1+C*(x 1)^2))
      ∀ x ∈ UnitDisk, fderiv ℝ h x = 0 → x ∈ ball (0 : Euclidean 2) 1 ∧
        x 1 = 0 ∧ Function.Injective (fderiv ℝ (fderiv ℝ h) x) := by
  intro p cp pp F morse C c hC hc
  let G := fun s => p s+C*F s
  let d := fun t : ℝ => t^2/(1+C*t^2)
  have cf : ContDiff ℝ ∞ F := by unfold F; fun_prop
  have cg : ContDiff ℝ ∞ G := by unfold G; fun_prop
  have den (t : ℝ) : 1+C*t^2 ≠ 0 := by positivity
  have cd : ContDiff ℝ ∞ d := by
    unfold d
    exact ContDiff.div (by fun_prop) (by fun_prop) den
  have form : (fun x : Euclidean 2 => 1-c*((1-‖x‖^2)*p (x 0)/(1+C*(x 1)^2))) =
      fun x => 1-c*(F (x 0) - G (x 0)*d (x 1)) := by
    ext x
    unfold d G F
    rw [normTwo]
    field_simp [den]
    ring
  dsimp only
  rw [form]
  intro x hx st
  have hs : ‖x‖ ≤ 1 := by simpa [UnitDisk] using hx
  have le : (x 0)^2 + (x 1)^2 ≤ 1 := by
    rw [← normTwo]
    nlinarith [norm_nonneg x]
  have le0 : (x 0)^2 ≤ 1 := by nlinarith
  have gp : 0 < G (x 0) :=
    add_pos_of_pos_of_nonneg (pp _) (mul_nonneg hC.le (mul_nonneg (by linarith) (pp _).le))
  have axis : x 1 = 0 := by
    have he := partials cf cg cd c x (EuclideanSpace.single (1:Fin 2) 1)
    rw [st] at he
    have dd : deriv d (x 1) = 2*(x 1)/(1+C*(x 1)^2)^2 := dampDeriv hC _
    simpa [dd,hc.ne',gp.ne',den,div_eq_zero_iff] using he.symm
  have z : d (x 1) = 0 := by simp [d,axis]
  have z' : deriv d (x 1) = 0 := by rw [axis]; exact (dampDeriv hC 0).trans (by simp)
  have first : deriv F (x 0) = 0 := by
    have he := partials cf cg cd c x (EuclideanSpace.single (0:Fin 2) 1)
    rw [st] at he
    simpa [z,hc.ne',eq_comm] using he
  have inside := endDerivative cp pp le0 first
  have nd : deriv (deriv F) (x 0) ≠ 0 := morse _ inside first
  have nd' : deriv (deriv d) (x 1) = 2 := by rw [axis];exact dampSecond hC
  refine ⟨?_,axis,?_⟩
  · rw [mem_ball,dist_zero_right]
    have a : (x 0)^2 < 1 := by nlinarith [inside.1,inside.2]
    have b := normTwo x
    rw [axis] at b
    nlinarith
  · intro v w he
    have pair (i : Fin 2) := congrArg (fun L : Euclidean 2 →L[ℝ] ℝ =>
      L (EuclideanSpace.single i 1)) he
    apply PiLp.ext
    intro i
    fin_cases i
    · have e := pair 0
      dsimp only at e
      rw [diagonal cf cg cd c x v _ z z',diagonal cf cg cd c x w _ z z'] at e
      simpa [nd,hc.ne'] using e
    · have e := pair 1
      dsimp only at e
      rw [diagonal cf cg cd c x v _ z z',diagonal cf cg cd c x w _ z z'] at e
      simpa [nd',gp.ne',hc.ne'] using e

theorem scalePositive {Q : Euclidean 2 → ℝ} (cont : Continuous Q)
    (outside : ∀ x ∉ UnitDisk, Q x ≤ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, 0 < 1-c*Q x := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Euclidean 2) 1).bddAbove_image cont.continuousOn
  let R := max M 0+1
  have hr : 0 < R := by unfold R; positivity
  refine ⟨R⁻¹,by positivity,fun x => ?_⟩
  apply sub_pos.mpr
  rw [inv_mul_lt_iff₀ hr,mul_one]
  by_cases h : x ∈ UnitDisk
  · have hm : Q x ≤ M := hM ⟨x,h,rfl⟩
    unfold R
    linarith [le_max_left M 0]
  · exact (outside x h).trans_lt hr

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_opg_slice_ribbon_problem_0_R1_H2_R1.H1 := by
  intro geom profiles K HK ex
  obtain ⟨u,A,B,cu,un,ub,imm,ka,ai,kb,dis,coll⟩ := geom K HK ex
  let T := (fun b : Euclidean 2 => b 0) '' (B ∩ {b | b 1 = 0})
  have kt : IsCompact T := (kb.inter_right (isClosed_eq (by fun_prop) continuous_const)).image
    (by fun_prop)
  have d : Disjoint A T := by
    rw [Set.disjoint_left]
    rintro _ ha ⟨b,⟨hb,eq⟩,rfl⟩
    exact dis b hb eq ha
  obtain ⟨p,cp,pp,pa,pt,pm⟩ := profiles A T ka ai kt d
  obtain ⟨C,hC,small⟩ := damp cp.continuous pp kb (fun b hb eq => pt _ ⟨b,⟨hb,eq⟩,rfl⟩)
  let Q := fun x : Euclidean 2 => (1-‖x‖^2)*p (x 0)/(1+C*(x 1)^2)
  have den (x : Euclidean 2) : 0 < 1+C*(x 1)^2 := by positivity
  have cq : ContDiff ℝ ∞ Q := by
    unfold Q
    simp_rw [normTwo]
    apply ContDiff.div
    · fun_prop
    · fun_prop
    · exact fun x => (den x).ne'
  have outside (x : Euclidean 2) (hx : x ∉ UnitDisk) : Q x ≤ 0 := by
    have h : 1 < ‖x‖ := by simpa [UnitDisk] using hx
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (pp _).le) (den x).le
  obtain ⟨c,hc,pos⟩ := scalePositive cq.continuous outside
  let h := fun x => 1-c*Q x
  have ch : ContDiff ℝ ∞ h := by unfold h; fun_prop
  have sep {x y : Euclidean 2} (hx : x 1 = 0) (ha : x 0 ∈ A) (hy : y ∈ B) : h x < h y := by
    have big : 1 < Q x := by simpa [Q,normTwo,hx] using pa (x 0) ha
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left ((small y hy).trans big) hc) 1
  rw [← ub]
  apply liftDisk cu un imm ch pos
  · intro x hx
    have hr : ‖x‖ ≤ 1 := by simpa [UnitDisk] using hx
    have nonneg : 0 ≤ Q x := div_nonneg
      (mul_nonneg (by nlinarith [norm_nonneg x]) (pp _).le) (den x).le
    exact sub_le_self _ (mul_nonneg hc.le nonneg)
  · intro x
    simp only [h,Q,sub_eq_self,mul_eq_zero,hc.ne',false_or,div_eq_zero_iff,
      (den x).ne',or_false,(pp (x 0)).ne',sub_eq_zero,BoundaryCircle,mem_sphere,dist_zero_right]
    constructor <;> intro hx <;> nlinarith [norm_nonneg x]
  · intro x hx y hy eq he
    by_contra ne
    rcases coll x hx y hy eq ne with ⟨ax,ay,by'⟩|⟨ay,ax,bx⟩
    · exact (sep ax ay by').ne he
    · exact (sep ay ax bx).ne' he
  · intro x hx he
    obtain ⟨hi,ax,inj⟩ := calculus p cp pp pm C c hC hc x hx he
    exact ⟨hi,inj,vertical pp hC hc hi ax⟩
end OMA.R_opg_slice_ribbon_problem_0_R1_H2_R1_H1_R1
