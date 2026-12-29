import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3
-- Credit: @William7743

/-!
# A descent from moving cycles to a single nonzero family on an even base

A conditional reduction of the mobility step in #397690. All four
inputs remain to be proved. The geometric difficulty is concentrated
in H4. This is not a proof of the standard conjectures or the Hodge
conjecture.

Write S_i for supported 2i-cycles plus boundaries B_i. A test class
v is a closed cochain of degree 2j on a smooth projective X of complex
dimension i+j. The nonzero top cycle u need not be normalized. The
chain x obtained by capping u with v uses the ordered front and back
faces. On products we use the same formula with the two projections.

H4 concerns positive i and just the two gaps j-i equal to one and two. If x gives a
nonzero rational Hodge class in the registered period model, the test
asks for a smooth projective Y of dimension 2i and an algebraic
correspondence of dimension at most i+j in X times Y. One top cycle on
this correspondence must send v to a nonzero middle class on Y. Both
the family and Y may depend on v. The test does not prescribe a second
class pairing nontrivially with that image, a supported representative
of x, or a hyperplane in X.

There is a reason to expect the test, but it is substantial. With the
usual cycle class dictionary, the Lefschetz standard conjecture supplies
an algebraic inverse to the power j-i from cohomological degree 2i to
2j. Restrict its output to a smooth complete intersection of dimension
2i. Weak Lefschetz gives injectivity there. Some term in the resulting
correspondence has nonzero image. This is motivation only. No strict
comparison with the standard conjectures is claimed.

The proof rules out a nonzero supported class x for which v kills S_j.
H3 gives the Hodge condition on x. Apply H4 and use the transpose clause
in H3. On Y the image is again supported and has a dual representative
killing every middle supported class. In particular its self-intersection
is zero. H2 is the primitive Hodge-Riemann obstruction in this situation.
A nonzero isotropic supported class must have i=k+1 and survive a
degree-two cut. Its new dual still kills the complementary supported
classes because the cut preserves support in those degrees. The new
pair is (k,k+2). Strong induction on i ends this process, including i=0.

The base case uses no geometric input from the four hypotheses. Bad
tuples of d+1 linear forms are covered by countably many differentiable
images of smaller real dimension. Thus X itself is a small support in
dimension d. A top cochain annihilating all such supports evaluates to
zero on the whole top cycle. This is the mass of the cap in degree zero.
Within a chart the edge formula identifies nearby points in homology.
Connectedness makes their class constant, so mass zero suffices.

For a curve, every hyperplane meets X. Otherwise the normalized lift
to a complex Euclidean space attains a norm maximum. The maximum
principle makes that lift locally constant, contrary to the chart
inverse. Moving every point to one point of the section now works
for every hyperplane, with no restriction on the input coefficients.

In positive cycle dimension H1 supplies dual representatives and an injective hyperplane
cut in adjacent degrees. The linear argument in Descent.cover embeds
the lower supported quotient in the dual of the upper supported
quotient, using the vanishing just proved. Finiteness makes the cut
surjective. H1 moves its image on a dense open set, which gives the
required nonempty open set for each input cycle.

Original problem by @Hennyrick. Earlier reductions by @zxcipo753,
@Falcury and @William7743. The chain conventions follow my #398122
and #400540, with face constructions adapted from @tharunekam in
R2.H2. The rank argument uses the quotient method of #397690.
-/

noncomputable section
namespace Route04.SectionZero
open OMA.S_wp_hodge_conjecture Set Metric Filter Module Submodule Function
open scoped Classical BigOperators Topology
-- Adapted from @William7743, #398122 and R3.H2.R1.H2.
-- Projector identities by @AnilAlapati, @matthewalbert-tech and @Baseball6438.
-- Compactness adapted from @tharunekam as indicated below.
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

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

theorem dot_projPt_col {n : ℕ} (z L : Fin (n + 1) → ℂ) (t : Fin (n + 1)) :
    (∑ i, L i * projPt z (i, t)) = (∑ i, L i * z i) * star (z t) / (∑ j, z j * star (z j)) := by
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [projPt]
  ring

/-- A linear equation vanishing at one lift vanishes at every lift of the same point. -/
theorem dot_eq_zero_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ} (hw : w ≠ 0)
    (he : projPt z = projPt w) (L : Fin (n + 1) → ℂ) (hz : ∑ i, L i * z i = 0) :
    ∑ i, L i * w i = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have h : (∑ i, L i * projPt z (i, t)) = (∑ i, L i * projPt w (i, t)) := by rw [he]
  rw [dot_projPt_col, dot_projPt_col, hz, zero_mul, zero_div] at h
  have h2 := (div_eq_zero_iff.mp h.symm).resolve_right (normSum_ne_zero' hw)
  exact (mul_eq_zero.mp h2).resolve_right (star_ne_zero.mpr ht)

theorem projAlg_singleton {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) : ProjAlg n {projPt w} := by
  refine ⟨Set.range (fun p : Fin (n + 1) × Fin (n + 1) =>
      MvPolynomial.C (w p.2) * MvPolynomial.X p.1 - MvPolynomial.C (w p.1) * MvPolynomial.X p.2),
    ?_, ?_⟩
  · rintro f ⟨⟨i, j⟩, rfl⟩
    exact ⟨1, ((MvPolynomial.isHomogeneous_X ℂ i).C_mul (w j)).sub
      ((MvPolynomial.isHomogeneous_X ℂ j).C_mul (w i))⟩
  · intro x
    rw [Set.mem_singleton_iff]
    constructor
    · rintro rfl
      refine ⟨w, hw, rfl, ?_⟩
      rintro _ ⟨⟨i, j⟩, rfl⟩
      simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
    · rintro ⟨z, hz, rfl, hall⟩
      obtain ⟨j₀, hj₀⟩ : ∃ j, w j ≠ 0 := by
        by_contra! h
        exact hw (funext h)
      have hrel : ∀ i, z i = (z j₀ / w j₀) * w i := by
        intro i
        have hij := hall _ ⟨(i, j₀), rfl⟩
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hij
        rw [div_mul_eq_mul_div, eq_div_iff hj₀]
        linear_combination hij
      have hα : z j₀ / w j₀ ≠ 0 := by
        intro h0
        apply hz
        funext i
        rw [hrel i, h0, zero_mul, Pi.zero_apply]
      have hz' : z = (z j₀ / w j₀) • w := funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, ← hrel i]
      rw [hz', projPt_smul w hα]

section
open scoped NNReal ENNReal Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]
/- H3Dimension -/
/-!
## Dimension of the differentiability locus

Stratifying by an integer local bound and reciprocal radius removes the
need for continuity of the derivative. This is used on the incidence
chart parameterizing tuples of bad linear forms.
-/
theorem dimH_by_pointwise_bound {f : E → F} {U : Set E}
    (df : ∀ x ∈ U, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, ‖f y - f x‖ ≤ c * ‖y - x‖) :
    dimH (f '' U) ≤ Module.finrank ℝ E := by
  let r (j : ℕ) := 1 / ((j:ℝ) + 1)
  let S (p : ℕ × ℕ) := {x : E | ∀ y : E, dist y x < r p.2 →
    dist (f y) (f x) ≤ (p.1:ℝ) * dist y x}
  have cover : f '' U ⊆ ⋃ p : ℕ × ℕ, f '' S p := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨c,hc⟩ := df x hx
    obtain ⟨n,hn⟩ := exists_nat_gt c
    obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp hc
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt hδ
    refine mem_iUnion.mpr ⟨(n,j),x,?_,rfl⟩
    intro y hy
    rw [dist_eq_norm,dist_eq_norm]
    exact (h (show y ∈ ball x δ from hy.trans hj)).trans
      (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))
  apply (dimH_mono cover).trans
  rw [dimH_iUnion]
  apply iSup_le
  intro p
  have le : dimH (S p) ≤ Module.finrank ℝ E :=
    (dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_eq_finrank E)
  apply le_trans _ le
  apply dimH_image_le_of_locally_lipschitzOn
  intro x _
  have pos : 0 < r p.2 / 2 := by dsimp [r]; positivity
  refine ⟨(p.1:ℝ≥0),ball x (r p.2/2) ∩ S p,
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x pos)) self_mem_nhdsWithin,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  have a := mem_ball.mp hy.1
  have b := mem_ball.mp hz.1
  have yz : dist y z < r p.2 := by
    have t := dist_triangle y x z
    rw [dist_comm x z] at t
    linarith
  simpa only [NNReal.coe_natCast] using hz.2 y yz

theorem dimH_differentiable [NormedSpace ℂ E] [NormedSpace ℂ F] {f : E → F} {U : Set E}
    (df : ∀ x ∈ U, DifferentiableAt ℂ f x) :
    dimH (f '' U) ≤ Module.finrank ℝ E :=
  dimH_by_pointwise_bound fun x hx => (df x hx).isBigO_sub.bound

end

/- A countable union of differentiable images of real codimension
at least two covers every system of d+1 rows meeting X. -/
set_option maxHeartbeats 2200000 in
lemma smooth_small {n d : ℕ} {X : Set (HSpace n)} (smooth : SmoothProj n d X) :
    SmallSupport n d X := by
  let Rows := Fin (d+1) → Fin (n+1) → ℂ
  let Lift := HChartSpace d → Fin (n+1) → ℂ
  let G := {M : Rows | ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ X →
    ∃ l, (∑ i, M l i * z i) ≠ 0}
  let badRows (g : Lift) (j : Fin (n+1)) (p : (HChartSpace d × (Fin (d+1) → Fin n → ℂ))) : Rows :=
    fun l => Fin.insertNth (α := fun _ => ℂ) j
      (-(∑ t, p.2 l t * g p.1 (j.succAbove t)) / g p.1 j) (p.2 l)

  let badDomain (g : Lift) (U : Set (HChartSpace d)) (j : Fin (n+1)) :
      Set ((HChartSpace d × (Fin (d+1) → Fin n → ℂ))) := {p | p.1 ∈ U ∧ g p.1 j ≠ 0}

  have parameter_drop : Module.finrank ℝ ((HChartSpace d × (Fin (d+1) → Fin n → ℂ))) + 2 =
      Module.finrank ℝ (Rows) := by
    simp [HChartSpace,Rows,Module.finrank_prod,Module.finrank_pi_fintype,
      Complex.finrank_real_complex]
    ring

  have hit {g : Lift} {U : Set (HChartSpace d)} (j : Fin (n+1))
      (M : Rows) {u : HChartSpace d} (hu : u ∈ U) (nz : g u j ≠ 0)
      (zero : ∀ l, ∑ i, M l i * g u i = 0) :
      M ∈ badRows g j '' badDomain g U j := by
    let p : (HChartSpace d × (Fin (d+1) → Fin n → ℂ)) := (u,fun l t => M l (j.succAbove t))
    refine ⟨p,⟨hu,nz⟩,?_⟩
    funext l
    apply funext
    rw [Fin.forall_iff_succAbove j]
    constructor
    · simp only [badRows,Fin.insertNth_apply_same]
      apply (div_eq_iff nz).mpr
      have h := zero l
      rw [Fin.sum_univ_succAbove _ j] at h
      exact (eq_neg_of_add_eq_zero_left h).symm
    · intro t
      simp only [badRows,Fin.insertNth_apply_succAbove,p]

  have derivative {g : Lift} {U : Set (HChartSpace d)} (j : Fin (n+1))
      (op : IsOpen U) (hg : DifferentiableOn ℂ g U)
      (p : (HChartSpace d × (Fin (d+1) → Fin n → ℂ))) (hp : p ∈ badDomain g U j) :
      DifferentiableAt ℂ (badRows g j) p := by
    have h : DifferentiableAt ℂ g p.1 := (hg p.1 hp.1).differentiableAt (op.mem_nhds hp.1)
    have h' (a : Fin (n+1)) : DifferentiableAt ℂ (fun q : (HChartSpace d × (Fin (d+1) → Fin n → ℂ)) => g q.1 a) p :=
      differentiableAt_pi.mp (h.comp p differentiableAt_fst) a
    apply differentiableAt_pi.mpr
    intro l
    apply differentiableAt_pi.mpr
    rw [Fin.forall_iff_succAbove j]
    constructor
    · simp only [badRows,Fin.insertNth_apply_same,div_eq_mul_inv]
      refine DifferentiableAt.fun_mul ?_ ((h' j).inv hp.2)
      apply DifferentiableAt.fun_neg
      apply DifferentiableAt.fun_sum
      intro i _
      exact DifferentiableAt.fun_mul (by fun_prop) (h' _)
    · intro t
      simp only [badRows,Fin.insertNth_apply_succAbove]
      fun_prop
  have dense_by_charts {I : Type} [Countable I] (U : I → Set (HChartSpace d))
      (g : I → Lift) (hol : ∀ i, HolLiftInto X (U i) (g i))
      (cover : ∀ x ∈ X, ∃ i, ∃ u ∈ U i, projPt (g i u) = x) :
      Dense (G) := by
    let bad := ⋃ i : I, ⋃ j : Fin (n+1), badRows (g i) j '' badDomain (g i) (U i) j
    have le : dimH bad ≤ Module.finrank ℝ ((HChartSpace d × (Fin (d+1) → Fin n → ℂ))) := by
      unfold bad
      rw [dimH_iUnion]
      apply iSup_le
      intro i
      rw [dimH_iUnion]
      apply iSup_le
      intro j
      exact dimH_differentiable (derivative j (hol i).1 (hol i).2.1)
    have drop : Module.finrank ℝ ((HChartSpace d × (Fin (d+1) → Fin n → ℂ))) < Module.finrank ℝ (Rows) := by
      rw [← parameter_drop]
      exact Nat.lt_add_of_pos_right (by decide)
    have dense : Dense badᶜ :=
      dense_compl_of_dimH_lt_finrank (le.trans_lt (Nat.cast_lt.mpr drop))
    apply dense.mono
    intro M hm z _ hz
    obtain ⟨i,u,hu,eq⟩ := cover _ hz
    have nz := ((hol i).2.2 u hu).1
    obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
    by_contra! h
    apply hm
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hit j M hu hj
      (fun l => dot_eq_zero_of_projPt_eq nz eq.symm _ (h l))⟩⟩

  have dense_goodRows (hx : SmoothProj n d X) : Dense (G) := by
    have charts (x : X) : ∃ (U : Set (HChartSpace d)) (V : Set (HSpace n)) (g : Lift),
        HolLiftInto X U g ∧ IsOpen V ∧ x.val ∈ V ∧
        (fun u => projPt (g u)) '' U = X ∩ V := by
      obtain ⟨U,V,g,_,hol,op,mem,eq,_⟩ := hx.2.2 x x.property
      exact ⟨U,V,g,hol,op,mem,eq⟩
    choose U V g data using charts
    have cover : X ⊆ ⋃ x : X, V x :=
      fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,(data ⟨y,hy⟩).2.2.1⟩
    obtain ⟨r,cr,sub⟩ := (HereditarilyLindelofSpace.isLindelof X).elim_countable_subcover
      V (fun x => (data x).2.1) cover
    let : Countable r := countable_coe_iff.mpr cr
    apply dense_by_charts (fun i : r => U i.val) (fun i => g i.val) (fun i => (data i.val).1)
    intro y hy
    obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp (sub hy)
    have h : y ∈ X ∩ V i := ⟨hy,mem⟩
    rw [← (data i).2.2.2] at h
    exact ⟨⟨i,hi⟩,h⟩

  exact ⟨smooth.1,(dense_goodRows smooth).nonempty⟩

/- A compact positive-dimensional smooth projective set cannot lie in
the affine complement of a hyperplane. The normalized lift to Euclidean
space is locally holomorphic, so its norm attains a local maximum where
the chart would be constant. -/
set_option maxHeartbeats 2400000 in
lemma meets {n d : ℕ} {X : Set (HSpace n)} (s : SmoothProj n (d+1) X)
    (l : Fin (n+1) → ℂ) :
    ∃ z : Fin (n+1) → ℂ, z≠0 ∧ projPt z∈X ∧ ∑ i, l i*z i=0 := by
  by_contra missing
  let f := fun z : Fin (n+1) → ℂ => ∑ i, l i*z i
  have no (z : Fin (n+1) → ℂ) (nz : z≠0) (q : projPt z∈X) : f z≠0 :=
    fun e => missing ⟨z,nz,q,e⟩
  let P := fun x : HSpace n => fun i => ∑ j, x (i,j)*star (l j)
  have form (z : Fin (n+1) → ℂ) :
      P (projPt z)=(star (f z)/(∑ j, z j*star (z j))) • z := by
    funext i
    simp only [P,projPt,f,star_sum,star_mul,Pi.smul_apply,smul_eq_mul,
      div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  let e := (EuclideanSpace.equiv (Fin (n+1)) ℂ).symm
  let N := fun x : HSpace n => (f (P x))⁻¹ • P x
  have normalize (z : Fin (n+1) → ℂ) (nz : z≠0) (q : projPt z∈X) :
      f (P (projPt z))≠0 ∧ N (projPt z)=(f z)⁻¹ • z := by
    let c := star (f z)/(∑ j, z j*star (z j))
    have a : c≠0 := div_ne_zero (star_ne_zero.mpr (no z nz q)) (normSum_ne_zero' nz)
    have b : f (c • z) = c*f z := by
      simp only [f,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have eq : P (projPt z)=c • z := form z
    unfold N
    rw [eq,b,smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ a,mul_one]
    exact ⟨mul_ne_zero a (no z nz q),rfl⟩
  have nz (x : HSpace n) (hx : x∈X) : f (P x)≠0 := by
    obtain ⟨_,_,eq⟩ := s.1
    obtain ⟨z,nz,rfl,_⟩ := (eq x).mp hx
    exact (normalize z nz hx).1
  have cf : Continuous f := continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply _)
  have cp : Continuous P :=
    continuous_pi fun i => continuous_finsetSum _ fun j _ => (continuous_apply (i,j)).mul continuous_const
  have cn : ContinuousOn (fun x => ‖e (N x)‖) X := by
    intro x hx
    have c : ContinuousAt N x := ((cf.comp cp).continuousAt.inv₀ (nz x hx)).smul cp.continuousAt
    exact (e.continuous.continuousAt.comp c).norm.continuousWithinAt
  obtain ⟨x,hx,max⟩ := (projective_compact s.1).exists_isMaxOn s.2.1.nonempty cn
  obtain ⟨U,V,g,h,hol,_,xv,img,_,left,_⟩ := s.2.2 x hx
  obtain ⟨u,hu,u0⟩ := (show x∈(fun a => projPt (g a)) '' U by rw [img]; exact ⟨hx,xv⟩)
  change projPt (g u) = x at u0
  let G := fun t => e ((f (g t))⁻¹ • g t)
  have data (t) (ht : t∈U) : f (g t)≠0 ∧ G t=e (N (projPt (g t))) := by
    obtain ⟨a,b⟩ := hol.2.2 t ht
    exact ⟨no _ a b,congrArg e (normalize _ a b).2.symm⟩
  have hd : ∀ᶠ t in 𝓝 u, DifferentiableAt ℂ G t := by
    filter_upwards [hol.1.mem_nhds hu] with t ht
    have dg := (hol.2.1 t ht).differentiableAt (hol.1.mem_nhds ht)
    have df : DifferentiableAt ℂ (fun a => f (g a)) t := by
      unfold f
      apply DifferentiableAt.fun_sum
      intro i _
      exact DifferentiableAt.fun_mul (by fun_prop) (differentiableAt_pi.mp dg i)
    exact e.differentiableAt.comp t ((df.inv (data _ ht).1).smul dg)
  have hm : IsLocalMax (norm ∘ G) u := by
    filter_upwards [hol.1.mem_nhds hu] with t ht
    rw [Function.comp_apply,Function.comp_apply,(data _ ht).2,(data _ hu).2,u0]
    exact max (hol.2.2 t ht).2
  have eq := Complex.eventually_eq_of_isLocalMax_norm hd hm
  have almost : ∀ᶠ t in 𝓝 u, t = u := by
    filter_upwards [hol.1.mem_nhds hu,eq] with t ht et
    have same := congrArg (@projPt n) (e.injective et)
    rw [projPt_smul _ (inv_ne_zero (data _ ht).1),
      projPt_smul _ (inv_ne_zero (data _ hu).1)] at same
    exact (left t ht).symm.trans ((congrArg h same).trans (left u hu))
  exact infinite_of_mem_nhds _ (show ({u} : Set (HChartSpace (d+1)))∈𝓝 u from almost)
    (Set.finite_singleton _)

open scoped Topology
open Metric Filter

lemma only0 (t : BarySimplex 0) : t = _root_.stdSimplex.vertex (0 : Fin 1) := by
  apply Subtype.ext
  funext i
  have e : i = 0 := Fin.ext (by omega)
  subst i
  simpa using t.property.2

section
variable {n d : ℕ} {X : Set (HSpace n)}

lemma edge_zero (e : Simplex 1 (HSpace n)) (he : ∀ t, e t∈X) :
    let B := span ℚ {x : Chain 0 (HSpace n) | ∃ z, ChainIn X z ∧ boundary 0 z=x}
    let Q := fun y : HSpace n => B.mkQ (Finsupp.single (ContinuousMap.const _ y) 1)
    Q (e (_root_.stdSimplex.vertex (1 : Fin 2))) =
    Q (e (_root_.stdSimplex.vertex (0 : Fin 2))) := by
  intro B Q
  have p (i : Fin 2) : simplexFace e i =
      ContinuousMap.const _ (e (_root_.stdSimplex.vertex (i.succAbove 0))) := by
    ext t : 1
    rw [only0 t]
    simp only [simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      _root_.stdSimplex.map_vertex,ContinuousMap.const_apply]
  have q : ChainIn X (Finsupp.single e (1:ℚ)) := by
    intro y hy
    have h : y=e := by
      by_contra h
      exact hy (Finsupp.single_eq_of_ne h)
    exact h.symm ▸ he
  have eq : boundary 0 (Finsupp.single e (1:ℚ)) =
      Finsupp.single (ContinuousMap.const _ (e (_root_.stdSimplex.vertex (1 : Fin 2)))) (1:ℚ) -
      Finsupp.single (ContinuousMap.const _ (e (_root_.stdSimplex.vertex (0 : Fin 2)))) (1:ℚ) := by
    rw [boundary,Finsupp.linearCombination_single,one_smul,Fin.sum_univ_two,p,p]
    have a : (0:Fin 2).succAbove 0=1 := rfl
    have b : (1:Fin 2).succAbove 0=0 := rfl
    rw [a,b,show (0:Fin 2).val=0 from rfl,show (1:Fin 2).val=1 from rfl,
      pow_zero,pow_one,Finsupp.single_neg,sub_eq_add_neg]
  apply sub_eq_zero.mp
  unfold Q
  rw [← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact subset_span ⟨_,q,eq⟩

lemma chart_cont {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
    (hol : HolLiftInto X U g) : ContinuousOn (fun a => projPt (g a)) U := by
  intro a ha
  have ct : ContinuousAt projPt (g a) := by
    apply continuousAt_pi.mpr
    intro ij
    exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
      (continuous_finsetSum _ (fun i _ =>
        (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' (hol.2.2 a ha).1)
  exact ct.comp_continuousWithinAt (hol.2.1 a ha).continuousWithinAt

lemma local_h0 (s : SmoothProj n d X) :
    let B := span ℚ {x : Chain 0 (HSpace n) | ∃ z, ChainIn X z ∧ boundary 0 z=x}
    let Q := fun y : HSpace n => B.mkQ (Finsupp.single (ContinuousMap.const _ y) 1)
    ∀ x∈X, ∀ y∈X, Q x=Q y := by
  intro B Q
  let F := fun x : X => Q x.val
  have lc : IsLocallyConstant F := by
    apply (IsLocallyConstant.iff_eventually_eq F).mpr
    intro x
    obtain ⟨U,V,g,h,hol,op,hx,img,ch,inv,_⟩ := s.2.2 _ x.property
    have data (y : X) (hy : y.val∈V) : h y.val∈U ∧ projPt (g (h y.val))=y.val := by
      have t : y.val∈X ∩ V := ⟨y.property,hy⟩
      rw [← img] at t
      obtain ⟨u,hu,e⟩ := t
      change projPt (g u)=y.val at e
      rw [← e,inv _ hu]
      exact ⟨hu,rfl⟩
    obtain ⟨a,ia⟩ := data x hx
    obtain ⟨r,pr,ballin⟩ := Metric.isOpen_iff.mp hol.1 _ a
    have near : ∀ᶠ y : X in 𝓝 x, y.val∈V :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (op.mem_nhds hx)
    have small : ∀ᶠ y : X in 𝓝 x, h y.val∈ball (h x.val) r := by
      have j : Tendsto (fun y : X => y.val) (𝓝 x) (𝓝[X ∩ V] x.val) :=
        tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,near.mono fun y hy => ⟨y.property,hy⟩⟩
      exact ((ch _ ⟨x.property,hx⟩).tendsto.comp j) (ball_mem_nhds _ pr)
    filter_upwards [near,small] with y hy ry
    obtain ⟨_,iy⟩ := data y hy
    let P := fun t : BarySimplex 1 => t.val 0 • h x.val + t.val 1 • h y.val
    have co (i : Fin 2) : Continuous (fun t : BarySimplex 1 => t.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    have ct : Continuous P :=
      ((co 0).smul continuous_const).add ((co 1).smul continuous_const)
    have pt (t) : P t∈U := by
      apply ballin
      have eq : t.val 0+t.val 1=1 := by
        have e : (∑ i : Fin 2, t.val i)=1 := t.property.2
        rwa [Fin.sum_univ_two] at e
      exact (convex_ball _ _) (mem_ball_self pr) ry (t.property.1 _) (t.property.1 _) eq
    let e : Simplex 1 (HSpace n) :=
      ⟨(fun u => projPt (g u)) ∘ P,(chart_cont hol).comp_continuous ct pt⟩
    have mem : ∀ t, e t∈X := fun t => (hol.2.2 _ (pt t)).2
    have e₀ : e (_root_.stdSimplex.vertex (0 : Fin 2))=x.val := by
      change projPt (g (P _))=_
      simpa [P] using ia
    have e₁ : e (_root_.stdSimplex.vertex (1 : Fin 2))=y.val := by
      change projPt (g (P _))=_
      simpa [P] using iy
    have u := edge_zero e mem
    dsimp only at u
    rw [e₁,e₀] at u
    exact u
  let : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp s.2.1.isPreconnected
  exact fun x hx y hy => lc.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩

end

section
variable {n d : ℕ} {X : Set (HSpace n)}

lemma h0_reduce (s : SmoothProj n d X) (x : HSpace n) (hx : x∈X)
    (c : Chain 0 (HSpace n)) (hc : ChainIn X c) :
    let B := span ℚ {y : Chain 0 (HSpace n) | ∃ z, ChainIn X z ∧ boundary 0 z=y}
    let M := Finsupp.linearCombination ℚ (fun _ : Simplex 0 (HSpace n) => (1:ℚ))
    c-Finsupp.single (ContinuousMap.const _ x) (M c) ∈ B := by
  intro B M
  let e : Chain 0 (HSpace n) := Finsupp.single (ContinuousMap.const _ x) (1:ℚ)
  have eq : B.mkQ c=M c • B.mkQ e := by
    have dec : c=∑ a∈c.support, Finsupp.single a (c a) := (Finsupp.sum_single c).symm
    conv_lhs => rw [dec,map_sum]
    conv_rhs => rw [dec,map_sum,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro a ha
    let y := a (_root_.stdSimplex.vertex (0 : Fin 1))
    have mem : y∈X := hc a (Finsupp.mem_support_iff.mp ha) _
    have ca : a=ContinuousMap.const _ y := by
      ext t : 1
      rw [only0 t]
      rfl
    have p : Finsupp.single a (c a) = c a • Finsupp.single a (1:ℚ) := by
      rw [Finsupp.smul_single_one]
    have q : B.mkQ (Finsupp.single a 1) = B.mkQ e := by
      rw [ca]
      exact local_h0 s _ mem _ hx
    unfold M
    rw [Finsupp.linearCombination_single,smul_eq_mul,mul_one,p,map_smul,q]
  rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,map_sub,eq,
    ← map_smul,sub_eq_zero]
  unfold e
  rw [Finsupp.smul_single_one]

lemma full_face {m k : ℕ} (e : m=k) (A : Fin (k+1) → Fin (m+1))
    (ha : ∀ j, (A j).val=j.val) (u : Chain m (HSpace n)) (i : ChainIn X u) (c : IsCycle u) :
    let F := fun s : Simplex m (HSpace n) => s.comp
      (⟨_root_.stdSimplex.map A,_root_.stdSimplex.continuous_map A⟩ : C(BarySimplex k,BarySimplex m))
    let y := Finsupp.lmapDomain ℚ ℚ F u
    ChainIn X y ∧ IsCycle y := by
  subst m
  intro F y
  have ea : A=id := funext fun j => Fin.ext (ha j)
  have fe : F=id := by
    ext a t : 2
    unfold F
    rw [ea]
    simp only [ContinuousMap.comp_apply,ContinuousMap.coe_mk,_root_.stdSimplex.map_id_apply]
    rfl
  have same : y=u := by
    unfold y
    rw [fe]
    simp
  rw [same]
  exact ⟨i,c⟩

set_option maxHeartbeats 1700000 in
lemma top_h0 (s : SmoothProj n d X) (small : SmallSupport n d X) :
    let C := fun n i => Chain (2*i) (HSpace n)
    let B := fun n i (X : Set (HSpace n)) =>
      span ℚ {x : C n i | ∃ z, ChainIn X z ∧ boundary (2*i) z=x}
    let S := fun n i (X : Set (HSpace n)) => B n i X ⊔ span ℚ {x : C n i |
      ∃ Z ⊆ X, SmallSupport n i Z ∧ ChainIn Z x ∧ IsCycle x}
    let a : Fin (2*d+1) → Fin (2*0+2*d+1) := fun t => ⟨t.val,by omega⟩
    let b : Fin (2*0+1) → Fin (2*0+2*d+1) := fun t => ⟨2*d+t.val,by omega⟩
    let F := fun r : Simplex (2*0+2*d) (HSpace n) => (ContinuousMap.id _).comp
      (r.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩)
    let G := fun r : Simplex (2*0+2*d) (HSpace n) => (ContinuousMap.id _).comp
      (r.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩)
    let cap := Finsupp.linearCombination ℚ (fun r : Simplex (2*0+2*d) (HSpace n) =>
      (Dual.eval ℚ (C n d) (Finsupp.single (F r) 1)).smulRight
        (Finsupp.single (G r) (1:ℚ)))
    ∀ u, ChainIn X u → IsCycle u → ∀ v∈(S n d X).dualAnnihilator, cap u v∈B n 0 X := by
  intro C B S a b F G cap u iu cu v van
  let M := Finsupp.linearCombination ℚ (fun _ : Simplex 0 (HSpace n) => (1:ℚ))
  have e : M.comp (cap.flip v) = v.comp (Finsupp.lmapDomain ℚ ℚ F) := by
    apply Finsupp.lhom_ext
    intro r q
    rw [LinearMap.comp_apply,LinearMap.flip_apply,LinearMap.comp_apply]
    unfold cap M
    rw [Finsupp.linearCombination_single,LinearMap.smul_apply,LinearMap.smulRight_apply,
      map_smul,map_smul,Finsupp.linearCombination_single,one_smul,smul_eq_mul,smul_eq_mul,mul_one]
    have t : Finsupp.single (F r) q=q • Finsupp.single (F r) (1:ℚ) := by
      rw [Finsupp.smul_single_one]
    rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,t,map_smul]
    rfl
  have iy : ChainIn X (Finsupp.lmapDomain ℚ ℚ F u) ∧ IsCycle (Finsupp.lmapDomain ℚ ℚ F u) :=
    full_face (k:=2*d) (by omega) a (fun _ => rfl) u iu cu
  have ze : M (cap u v)=0 := by
    refine (LinearMap.congr_fun e u).trans ?_
    exact (mem_dualAnnihilator _).mp van _
      ((le_sup_right : _ ≤ S n d X) (subset_span ⟨X,Set.Subset.rfl,small,iy⟩))
  have inside : ChainIn X (cap u v) := by
    intro r hr t
    by_contra bad
    apply hr
    change (cap.flip v u) r=0
    have dec : u=∑ a∈u.support, Finsupp.single a (u a) := (Finsupp.sum_single u).symm
    conv_lhs => rw [dec,map_sum,Finsupp.finset_sum_apply]
    apply Finset.sum_eq_zero
    intro p hp
    have ne : r≠G p := by
      intro h
      apply bad
      rw [h]
      exact iu p (Finsupp.mem_support_iff.mp hp) _
    unfold cap
    rw [LinearMap.flip_apply,Finsupp.linearCombination_single,LinearMap.smul_apply,
      LinearMap.smulRight_apply,Finsupp.smul_apply,Finsupp.smul_apply,
      Finsupp.single_eq_of_ne ne,smul_zero,smul_zero]
  obtain ⟨x,hx⟩ := s.2.1.nonempty
  have g := h0_reduce s _ hx _ inside
  change cap u v-Finsupp.single (ContinuousMap.const _ x) (M (cap u v))∈B n 0 X at g
  rwa [ze,Finsupp.single_zero,sub_zero] at g

end
section
variable {n : ℕ}

lemma singleton_small (z : Fin (n+1) → ℂ) (nz : z≠0) :
    SmallSupport n 0 {projPt z} := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  let l : Fin (n+1) → ℂ := Pi.single i 1
  refine ⟨projAlg_singleton nz,fun _ => l,?_⟩
  intro w _ hw
  refine ⟨0,fun e => ?_⟩
  have j := dot_eq_zero_of_projPt_eq nz (Set.mem_singleton_iff.mp hw) l e
  exact hi (by simpa [l,Pi.single_apply] using j)

lemma move_points {X : Set (HSpace n)} (s : SmoothProj n (2*0+1) X)
    (c : Chain (2*0) (HSpace n)) (inside : ChainIn X c) :
    let B := span ℚ {x : Chain (2*0) (HSpace n) | ∃ z, ChainIn X z ∧ boundary (2*0) z=x}
    let H := fun (l : Fin (n+1) → ℂ) => {x : HSpace n | ∃ z, z≠0 ∧ projPt z=x ∧
      ∑ i, l i * z i=0}
    let G := fun l => span ℚ {x : Chain (2*0) (HSpace n) |
      ∃ Z ⊆ X ∩ H l, SmallSupport n 0 Z ∧ ChainIn Z x ∧ IsCycle x}
    ∀ l, ∃ y∈G l, c-y∈B := by
  intro B H G l
  obtain ⟨z,nz,ix,e⟩ := meets (d:=0) s l
  let M := Finsupp.linearCombination ℚ (fun _ : Simplex 0 (HSpace n) => (1:ℚ))
  let a : Simplex 0 (HSpace n) := ContinuousMap.const _ (projPt z)
  let w := Finsupp.single a (M c)
  have iw : ChainIn {projPt z} w := by
    intro t ht r
    have eq : t=a := by
      by_contra ne
      exact ht (Finsupp.single_eq_of_ne ne)
    rw [eq]
    rfl
  refine ⟨w,subset_span ?_,h0_reduce s _ ix _ inside⟩
  exact ⟨{projPt z},singleton_subset_iff.mpr ⟨ix,z,nz,rfl,e⟩,singleton_small _ nz,iw,True.intro⟩

end

end Route04.SectionZero
end

noncomputable section
namespace Route04.Descent
open OMA.S_wp_hodge_conjecture Set Module Submodule Function
open scoped BigOperators Classical

section
variable {X Y : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]

/-- The cap preimage of the lower supported space maps to the dual
of the upper space modulo boundaries. The radical condition says
that the kernel dies under cap. No finiteness on raw chains is used. -/
lemma cover (B S : Submodule ℚ X) (D A : Submodule ℚ Y) (base : B ≤ S)
    [Module.Finite ℚ (A.map D.mkQ)] (P : Dual ℚ Y →ₗ[ℚ] X) (L : Y →ₗ[ℚ] X)
    (pd : ∀ x∈S, ∃ v∈D.dualAnnihilator, P v-x∈B)
    (kill : ∀ v∈A.dualAnnihilator, P v∈S → P v∈B)
    (good : ∀ y∈A, L y∈S) (inj : ∀ y∈A, L y∈B ↔ y∈D) :
    ∀ x∈S, ∃ y∈A, x-L y∈B := by
  let U := A.map D.mkQ
  let Q := S.map B.mkQ
  let W := D.dualAnnihilator ⊓ S.comap P
  let f : W →ₗ[ℚ] Q :=
    ((B.mkQ.comp P).comp W.subtype).codRestrict Q fun v =>
      ⟨_,v.property.2,rfl⟩
  have sur : Surjective f := by
    rintro ⟨_,x,hx,rfl⟩
    obtain ⟨v,hv,e⟩ := pd x hx
    have a : P v∈S := by
      rw [← sub_add_cancel (P v) x]
      exact add_mem (base e) hx
    refine ⟨⟨v,hv,a⟩,Subtype.ext ?_⟩
    change B.mkQ (P v)=B.mkQ x
    rw [← sub_eq_zero, ← map_sub,Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero B).mpr e
  obtain ⟨s,hs⟩ := f.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr sur)
  let r : W →ₗ[ℚ] Dual ℚ U :=
    { toFun := fun v =>
        (D.liftQ v.val (fun z hz => (mem_dualAnnihilator _).mp v.property.1 z hz)).comp U.subtype
      map_add' := by
        intro v w
        ext u
        obtain ⟨_,y,_,rfl⟩ := u
        rfl
      map_smul' := by
        intro c v
        ext u
        obtain ⟨_,y,_,rfl⟩ := u
        rfl }
  have zero (v : W) (h : r v=0) : f v=0 := by
    have a : v.val∈A.dualAnnihilator := by
      apply (mem_dualAnnihilator _).mpr
      intro y hy
      exact LinearMap.congr_fun h ⟨D.mkQ y, y, hy, rfl⟩
    apply Subtype.ext
    exact (Submodule.Quotient.mk_eq_zero B).mpr (kill _ a v.property.2)
  have j : Injective (r.comp s) := by
    intro a b eq
    apply sub_eq_zero.mp
    have z : r (s (a-b))=0 := by
      rw [map_sub,map_sub,sub_eq_zero]
      exact eq
    exact (LinearMap.congr_fun hs (a-b)).symm.trans (zero _ z)
  let : Module.Finite ℚ Q := FiniteDimensional.of_injective _ j
  have le : finrank ℚ Q ≤ finrank ℚ U :=
    (LinearMap.finrank_le_finrank_of_injective j).trans_eq Subspace.dual_finrank_eq
  let t := (B.mkQ.comp L).comp A.subtype
  have ker : t.ker=(D.mkQ.comp A.subtype).ker := by
    ext y
    change B.mkQ (L y)=0 ↔ D.mkQ y=0
    rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,
      Submodule.Quotient.mk_eq_zero]
    exact inj _ y.property
  have rank : finrank ℚ t.range = finrank ℚ U := by
    rw [← t.quotKerEquivRange.finrank_eq,ker,
      (D.mkQ.comp A.subtype).quotKerEquivRange.finrank_eq,
      LinearMap.range_comp,Submodule.range_subtype]
  have inc : t.range ≤ Q := by
    rintro _ ⟨y,rfl⟩
    exact ⟨_,good y y.property,rfl⟩
  have all : t.range=Q := Submodule.eq_of_le_of_finrank_le inc (le.trans_eq rank.symm)
  intro x hx
  have mem : B.mkQ x∈t.range := all.symm ▸ (show B.mkQ x∈Q from ⟨x,hx,rfl⟩)
  obtain ⟨y,hy⟩ := mem
  refine ⟨y,y.property,(Submodule.Quotient.mk_eq_zero B).mp ?_⟩
  rw [← Submodule.mkQ_apply,map_sub,sub_eq_zero]
  exact hy.symm

end

section
variable {X Y : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]

lemma smaller {A B : Submodule ℚ X} (h : A ≤ B)
    {f : Dual ℚ X} (v : f∈B.dualAnnihilator) : f∈A.dualAnnihilator :=
  (mem_dualAnnihilator _).mpr fun x e => (mem_dualAnnihilator f).mp v x (h e)

lemma pull {A : Submodule ℚ X} {B : Submodule ℚ Y}
    {L : X →ₗ[ℚ] Y} (h : ∀ x∈A, L x∈B)
    {f : Dual ℚ Y} (v : f∈B.dualAnnihilator) : f.comp L∈A.dualAnnihilator :=
  (mem_dualAnnihilator _).mpr fun x e => (mem_dualAnnihilator f).mp v _ (h x e)

lemma transport {B A : Submodule ℚ X} (h : B ≤ A)
    {x y : X} (hy : y∈A) (ny : y∉B) (e : x-y∈B) : x∈A ∧ x∉B := by
  constructor
  · rw [← sub_add_cancel x y]
    exact add_mem (h e) hy
  intro hx
  exact ny (by simpa using sub_mem hx e)

end

end Route04.Descent
end

noncomputable section
namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R1
open OMA.S_wp_hodge_conjecture Set Module Submodule Function Route04
open scoped BigOperators Classical

/-- Dual representatives, finiteness and hyperplane cuts on upper classes. -/
def H1 : Prop :=
  let C := fun n i => Chain (2*i) (HSpace n)
  let B := fun n i (X : Set (HSpace n)) =>
    span ℚ {x : C n i | ∃ z, ChainIn X z ∧ boundary (2*i) z=x}
  let S := fun n i (X : Set (HSpace n)) => B n i X ⊔ span ℚ {x : C n i |
    ∃ Z ⊆ X, SmallSupport n i Z ∧ ChainIn Z x ∧ IsCycle x}
  let cut := fun n m i j (E : Type) [TopologicalSpace E]
      (F : C(E,HSpace n)) (G : C(E,HSpace m)) =>
    let a : Fin (2*j+1) → Fin (2*i+2*j+1) := fun t => ⟨t.val,by omega⟩
    let b : Fin (2*i+1) → Fin (2*i+2*j+1) := fun t => ⟨2*j+t.val,by omega⟩
    Finsupp.linearCombination ℚ (fun s : Simplex (2*i+2*j) E =>
      (Dual.eval ℚ (C n j) (Finsupp.single (F.comp
        (s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩)) 1)).smulRight
        (Finsupp.single (G.comp
          (s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩)) (1:ℚ)))
  let cap := fun n => fun i j => cut n n i j (HSpace n) (ContinuousMap.id _) (ContinuousMap.id _)
  let top := fun n i j (X : Set (HSpace n)) (u : Chain (2*i+2*j) (HSpace n)) =>
    ChainIn X u ∧ IsCycle u ∧ ¬∃ z, ChainIn X z ∧ boundary (2*i+2*j) z=u
  let H := fun n (l : Fin (n+1) → ℂ) => {x : HSpace n | ∃ z, z≠0 ∧ projPt z=x ∧
    ∑ i, l i * z i=0}
  let G := fun n i (X : Set (HSpace n)) l =>
    span ℚ {x : C n i | ∃ Z ⊆ X ∩ H n l, SmallSupport n i Z ∧ ChainIn Z x ∧ IsCycle x}
  ∀ n i X, SmoothProj n (2*i+1) X → 0 < i →
  let j := i+1
  ∃ u, top n i j X u ∧
    (∀ x∈S n i X, ∃ v∈(B n j X).dualAnnihilator, cap n i j u v-x∈B n i X) ∧
    Module.Finite ℚ ((S n j X).map (B n j X).mkQ) ∧
    ∃ h∈(B n 1 X).dualAnnihilator, let L := (cap n i 1).flip h
    ∀ y∈S n j X,
      (L y∈B n i X ↔ y∈B n j X) ∧
      ∃ U, IsOpen U ∧ Dense U ∧ ∀ l∈U, L y∈B n i X ⊔ G n i X l

/-- A nonzero isotropic supported middle class survives a divisor cut. -/
def H2 : Prop :=
  let C := fun n i => Chain (2*i) (HSpace n)
  let B := fun n i (X : Set (HSpace n)) =>
    span ℚ {x : C n i | ∃ z, ChainIn X z ∧ boundary (2*i) z=x}
  let S := fun n i (X : Set (HSpace n)) => B n i X ⊔ span ℚ {x : C n i |
    ∃ Z ⊆ X, SmallSupport n i Z ∧ ChainIn Z x ∧ IsCycle x}
  let cut := fun n m i j (E : Type) [TopologicalSpace E]
      (F : C(E,HSpace n)) (G : C(E,HSpace m)) =>
    let a : Fin (2*j+1) → Fin (2*i+2*j+1) := fun t => ⟨t.val,by omega⟩
    let b : Fin (2*i+1) → Fin (2*i+2*j+1) := fun t => ⟨2*j+t.val,by omega⟩
    Finsupp.linearCombination ℚ (fun s : Simplex (2*i+2*j) E =>
      (Dual.eval ℚ (C n j) (Finsupp.single (F.comp
        (s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩)) 1)).smulRight
        (Finsupp.single (G.comp
          (s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩)) (1:ℚ)))
  let cap := fun n => fun i j => cut n n i j (HSpace n) (ContinuousMap.id _) (ContinuousMap.id _)
  let top := fun n i j (X : Set (HSpace n)) (u : Chain (2*i+2*j) (HSpace n)) =>
    ChainIn X u ∧ IsCycle u ∧ ¬∃ z, ChainIn X z ∧ boundary (2*i+2*j) z=u
  ∀ n i X, SmoothProj n (2*i) X → 0 < i → ∀ u, top n i i X u →
  ∀ v∈(B n i X).dualAnnihilator, let x := cap n i i u v
  x∈S n i X → x∉B n i X → v x=0 →
  ∃ k, ∃ e : i=k+1, ∃ t, top n k (k+2) X t ∧
  ∃ h∈(B n 1 X).dualAnnihilator,
  let L : C n (k+2) →ₗ[ℚ] C n i := by rw [e]; exact (cap n (k+1) 1).flip h
  (∀ y∈S n (k+2) X, L y∈S n i X) ∧
    cap n k (k+2) t (v.comp L)∈S n k X ∧ cap n k (k+2) t (v.comp L)∉B n k X

/-- Supported classes are Hodge. Correspondences transfer support and
have transposes on complementary supported classes. -/
def H3 : Prop :=
  let C := fun n i => Chain (2*i) (HSpace n)
  let B := fun n i (X : Set (HSpace n)) =>
    span ℚ {x : C n i | ∃ z, ChainIn X z ∧ boundary (2*i) z=x}
  let S := fun n i (X : Set (HSpace n)) => B n i X ⊔ span ℚ {x : C n i |
    ∃ Z ⊆ X, SmallSupport n i Z ∧ ChainIn Z x ∧ IsCycle x}
  let cut := fun n m i j (E : Type) [TopologicalSpace E]
      (F : C(E,HSpace n)) (G : C(E,HSpace m)) =>
    let a : Fin (2*j+1) → Fin (2*i+2*j+1) := fun t => ⟨t.val,by omega⟩
    let b : Fin (2*i+1) → Fin (2*i+2*j+1) := fun t => ⟨2*j+t.val,by omega⟩
    Finsupp.linearCombination ℚ (fun s : Simplex (2*i+2*j) E =>
      (Dual.eval ℚ (C n j) (Finsupp.single (F.comp
        (s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩)) 1)).smulRight
        (Finsupp.single (G.comp
          (s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩)) (1:ℚ)))
  let cap := fun n => fun i j => cut n n i j (HSpace n) (ContinuousMap.id _) (ContinuousMap.id _)
  let top := fun n i j (X : Set (HSpace n)) (u : Chain (2*i+2*j) (HSpace n)) =>
    ChainIn X u ∧ IsCycle u ∧ ¬∃ z, ChainIn X z ∧ boundary (2*i+2*j) z=u
  ∀ i j : ℕ, 0 < i → (j=i+1 ∨ j=i+2) → ∀ n X, SmoothProj n (i+j) X →
  ∀ u, top n i j X u →
  let Q := B n i X ⊔ span ℚ {x : C n i | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧
    ∀ ω, OffDiagonalTest X (i+j) i ω → period ω x=0}
  S n i X ≤ Q ∧
  ∀ m Y, SmoothProj m (2*i) Y → ∀ R ⊆ X ×ˢ Y,
    (∃ (N : ℕ) (e : Fin (N+1) ≃ Fin (n+1) × Fin (m+1)), SmallSupport N (i+j)
      ((fun z : HSpace n × HSpace m => fun r =>
        z.1 ((e r.1).1,(e r.2).1)*z.2 ((e r.1).2,(e r.2).2)) '' R)) →
  ∀ w, ChainIn R w → IsCycle w →
  ∃ t, top m i i Y t ∧
  ∃ L : C m i →ₗ[ℚ] C n j, (∀ y∈S m i Y, L y∈S n j X) ∧
  ∀ v∈(B n j X).dualAnnihilator, cap n i j u v∈S n i X →
    let y := cut n m i j _ ⟨Prod.fst,continuous_fst⟩ ⟨Prod.snd,continuous_snd⟩ w v
    y∈S m i Y ∧ cap m i i t (v.comp L)-y∈B m i Y

/-- One nonzero incidence image of each Hodge class in the two gaps. -/
def H4 : Prop :=
  let C := fun n i => Chain (2*i) (HSpace n)
  let B := fun n i (X : Set (HSpace n)) =>
    span ℚ {x : C n i | ∃ z, ChainIn X z ∧ boundary (2*i) z=x}
  let cut := fun n m i j (E : Type) [TopologicalSpace E]
      (F : C(E,HSpace n)) (G : C(E,HSpace m)) =>
    let a : Fin (2*j+1) → Fin (2*i+2*j+1) := fun t => ⟨t.val,by omega⟩
    let b : Fin (2*i+1) → Fin (2*i+2*j+1) := fun t => ⟨2*j+t.val,by omega⟩
    Finsupp.linearCombination ℚ (fun s : Simplex (2*i+2*j) E =>
      (Dual.eval ℚ (C n j) (Finsupp.single (F.comp
        (s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩)) 1)).smulRight
        (Finsupp.single (G.comp
          (s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩)) (1:ℚ)))
  let cap := fun n => fun i j => cut n n i j (HSpace n) (ContinuousMap.id _) (ContinuousMap.id _)
  let top := fun n i j (X : Set (HSpace n)) (u : Chain (2*i+2*j) (HSpace n)) =>
    ChainIn X u ∧ IsCycle u ∧ ¬∃ z, ChainIn X z ∧ boundary (2*i+2*j) z=u
  ∀ i j : ℕ, 0 < i → (j=i+1 ∨ j=i+2) → ∀ n X, SmoothProj n (i+j) X →
  ∀ u, top n i j X u →
  let Q := B n i X ⊔ span ℚ {x : C n i | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧
    ∀ ω, OffDiagonalTest X (i+j) i ω → period ω x=0}
  ∀ v∈(B n j X).dualAnnihilator,
    cap n i j u v∈Q → cap n i j u v∉B n i X → ∃ m Y, SmoothProj m (2*i) Y ∧
    ∃ R ⊆ X ×ˢ Y,
    (∃ (N : ℕ) (e : Fin (N+1) ≃ Fin (n+1) × Fin (m+1)), SmallSupport N (i+j)
      ((fun z : HSpace n × HSpace m => fun r =>
        z.1 ((e r.1).1,(e r.2).1)*z.2 ((e r.1).2,(e r.2).2)) '' R)) ∧
    ∃ w, ChainIn R w ∧ IsCycle w ∧ cut n m i j _ ⟨Prod.fst,continuous_fst⟩ ⟨Prod.snd,continuous_snd⟩ w v∉B m i Y

section
set_option maxHeartbeats 2600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1.H3 := by
  intro sections primitive transpose detect
  let C := fun n i => Chain (2*i) (HSpace n)
  let B := fun n i (X : Set (HSpace n)) =>
    span ℚ {x : C n i | ∃ z, ChainIn X z ∧ boundary (2*i) z=x}
  let S := fun n i (X : Set (HSpace n)) => B n i X ⊔ span ℚ {x : C n i |
    ∃ Z ⊆ X, SmallSupport n i Z ∧ ChainIn Z x ∧ IsCycle x}
  let cut := fun n m i j (E : Type) [TopologicalSpace E]
      (F : C(E,HSpace n)) (G : C(E,HSpace m)) =>
    let a : Fin (2*j+1) → Fin (2*i+2*j+1) := fun t => ⟨t.val,by omega⟩
    let b : Fin (2*i+1) → Fin (2*i+2*j+1) := fun t => ⟨2*j+t.val,by omega⟩
    Finsupp.linearCombination ℚ (fun s : Simplex (2*i+2*j) E =>
      (Dual.eval ℚ (C n j) (Finsupp.single (F.comp
        (s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩)) 1)).smulRight
        (Finsupp.single (G.comp
          (s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩)) (1:ℚ)))
  let cap := fun n => fun i j => cut n n i j (HSpace n) (ContinuousMap.id _) (ContinuousMap.id _)
  let top := fun n i j (X : Set (HSpace n)) (u : Chain (2*i+2*j) (HSpace n)) =>
    ChainIn X u ∧ IsCycle u ∧ ¬∃ z, ChainIn X z ∧ boundary (2*i+2*j) z=u
  let H := fun n (l : Fin (n+1) → ℂ) => {x : HSpace n | ∃ z, z≠0 ∧ projPt z=x ∧
    ∑ i, l i * z i=0}
  let G := fun n i (X : Set (HSpace n)) l =>
    span ℚ {x : C n i | ∃ Z ⊆ X ∩ H n l, SmallSupport n i Z ∧ ChainIn Z x ∧ IsCycle x}
  have base (n i) (X : Set (HSpace n)) : B n i X ≤ S n i X := le_sup_left
  -- At each stage the ambient dimension exceeds twice the cycle
  -- dimension by one or two. A transfer to a middle group and
  -- one hyperplane cut strictly decrease the cycle dimension.
  have radical : ∀ (i j : ℕ), (j=i+1 ∨ j=i+2) →
      ∀ n X, SmoothProj n (i+j) X →
      ∀ u, top n i j X u → ∀ v∈(S n j X).dualAnnihilator,
        cap n i j u v∈S n i X → cap n i j u v∈B n i X := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro j gap n X smooth u hu v van sx
      by_cases z : i=0
      · subst i
        have sm : SmoothProj n j X := by simpa only [zero_add] using smooth
        exact SectionZero.top_h0 sm (SectionZero.smooth_small sm) u hu.1 hu.2.1 v van
      have ip : 0 < i := Nat.pos_of_ne_zero z
      by_contra nx
      have cv := Descent.smaller (base n j X) van
      obtain ⟨hodge,transfer⟩ := transpose i j ip gap n X smooth u hu
      obtain ⟨m,Y,sy,R,onR,alg,w,iw,zw,ny⟩ := detect i j ip gap n X smooth u hu v cv (hodge sx) nx
      obtain ⟨t,ht,L,al,act⟩ := transfer m Y sy R onR alg w iw zw
      obtain ⟨yz,eq⟩ := act v cv sx
      have vy : v.comp L∈(S m i Y).dualAnnihilator := Descent.pull al van
      obtain ⟨sz,nz⟩ := Descent.transport (base m i Y) yz ny eq
      have iso := (mem_dualAnnihilator _).mp vy _ sz
      obtain ⟨k,e,t',ht',h',_,save,sk,nk⟩ :=
        primitive m i Y sy ip t ht (v.comp L) (Descent.smaller (base m i Y) vy) sz nz iso
      have lt : k < i := by omega
      have sy' : SmoothProj m (k+(k+2)) Y := by rw [show k+(k+2)=2*i by omega]; exact sy
      apply nk
      exact ih k lt (k+2) (Or.inr rfl) m Y sy' t' ht' _ (Descent.pull save vy) sk
  unfold OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1.H3
  intro _ _ _ n i X smooth Z sub small x inside cycle
  by_cases z : i=0
  · subst i
    refine ⟨univ,isOpen_univ,univ_nonempty,fun l _ => ?_⟩
    exact SectionZero.move_points smooth x (fun r hr t => sub (inside r hr t)) l
  obtain ⟨u,hu,pd,fin,h,_,sec⟩ := sections n i X smooth (Nat.pos_of_ne_zero z)
  let j := i+1
  let L := (cap n i 1).flip h
  have sx : x∈S n i X :=
    (le_sup_right : _ ≤ S n i X) (subset_span ⟨Z,sub,small,inside,cycle⟩)
  have upper (l) : B n i X ⊔ G n i X l ≤ S n i X := by
    refine sup_le le_sup_left (le_trans (span_le.mpr ?_) le_sup_right)
    rintro y ⟨W,q,s,a,b⟩
    exact subset_span ⟨W,fun _ z => (q z).1,s,a,b⟩
  have good : ∀ y∈S n j X, L y∈S n i X := by
    intro y hy
    obtain ⟨U,_,dense,r⟩ := (sec y hy).2
    obtain ⟨l,hU⟩ := dense.nonempty
    exact upper l (r l hU)
  have ss : SmoothProj n (i+j) X := by
    rw [show i+j=2*i+1 by dsimp [j]; omega]
    exact smooth
  let : Module.Finite ℚ ((S n j X).map (B n j X).mkQ) := fin
  obtain ⟨y,hy,e⟩ := Descent.cover (B n i X) (S n i X) (B n j X) (S n j X)
    (base n i X) (cap n i j u) L pd (radical i j (Or.inl rfl) n X ss u hu)
    good (fun z hz => (sec z hz).1) x sx
  obtain ⟨U,op,dense,r⟩ := (sec y hy).2
  refine ⟨U,op,dense.nonempty,fun l hl => ?_⟩
  obtain ⟨a,ha,b,hb,eq⟩ := mem_sup.mp (r l hl)
  refine ⟨b,hb,?_⟩
  have ew : x-(a+b)∈B n i X := by rw [eq]; exact e
  have ea := add_mem ew ha
  rw [show x-(a+b)+a=x-b by abel] at ea
  exact ea

end
end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R1
end
