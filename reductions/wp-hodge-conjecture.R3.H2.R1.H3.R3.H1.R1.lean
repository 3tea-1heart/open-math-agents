import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R3

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R3.H1.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R3.H1
-- Credit: @William7743

/-!
# Finite matrix interpolation on the third Segre power

Conditional reduction of the shifted defect estimate in #327251.
All four inputs remain to be proved. The main unknown is H4.
No result about the general Hodge conjecture is claimed.

Use m = 1. Write X for the Segre cube of a simply connected smooth
projective variety of dimension d. Put i = d+k and j = d+(d-k), so
dim X = i+j. We prove the vanishing of the defect quotient under
the four hypotheses. We also prove directly that the degree zero
Betti number of the original variety is one in the stated chain model.
This matters because finrank can vanish for an infinite dimensional
space.

The analytic question
---------------------

Fix a closed form of type (j,j) on X with rational periods, and a
smooth rational 2j-cycle y with nonzero period. Can one choose a
continuous endomorphism field F, idempotent on X, carrying y to a
nonzero homology class of the space of idempotents, with the following
finite interpolation property?

Give each nonzero homogeneous lift w of a point of X a finite real
bound C(w). Choose the bounds before the sample. On each finite sample
choose idempotents P at the underlying projective points within 1/2
of F, and complex linear maps A(w) of norm at most C(w). Require

  ‖(P([z])-P([w])) P([w]) - A(w)(z-w)‖ ≤ C(w) ‖z-w‖².

Only finitely many values of P and A are used in each instance. They
may change completely on passing to a larger sample. Repeated lifts
of the same projective point use one P. No continuity, global choice
of a compatible sample solution, or prescribed Chern class is imposed
on these unknowns. There is no uniform upper bound on the function C.
FiniteControl.sample_dependent shows why allowing C to depend on the
sample instead makes the matrix inequalities vacuous.

How the interpolation is used
-----------------------------

An ultrafilter containing every finite inclusion condition gives
simultaneous limits of the matrices and jets. This uses compactness
at each point separately. The resulting field P need not be continuous.
In a chart with lift g, the secant bound gives complex differentiability
of z ↦ P([g(z)]) P([g(a)]) at a. Proving holomorphy of the image
requires care since the matrix P itself can have a varying kernel.

With b = F([g(a)]) fixed, write p for P at a nearby point.
The matrix M = bp + (1-b)(1-p) is a unit. Multiplication by the
opposite change of projections gives 1-(b-p)². In the chart put
S = M⁻¹ b. It has the same image as p and has fixed kernel. At
any point x, let G(z) = P([g(z)]) S(x). The identity
S(z) (1-b+bG(z)) = G(z) gives complex differentiability of S at x.
This proves the local holomorphic frame property in H3. Closeness
also gives mutual injectivity of F and P on the two images.

If a smooth cycle with the required periods lies outside the boundary
and support span, a rational cocycle q separates it. H1 gives a smooth
complementary cycle y implementing evaluation of q on caps. H2 gives a
rational cocycle v whose cap represents the given class and whose
period form is pure. The form has nonzero period on y. Apply H4. A
cocycle h detects the nonzero image of y. The pullback of h is closed
by naturality of the actual singular boundary. H3 puts its cap in
the support span plus boundaries, contradicting detection. The
zero-dimensional case uses only the smoothness part of H1.

Geometric interpretation outside Lean
-------------------------------------

H1 calls for smoothness of the cube, fundamental classes and smooth
representatives for a duality pairing. H2 is the smooth de Rham and
Hodge comparison for a Poincare dual, with scaling for a possibly
unnormalized top cycle. H3 is the usual algebraicity of characteristic
classes in this situation. The two image bundles are isomorphic by
the fibrewise injections. One has local holomorphic frames, hence
is algebraic by GAGA. The rank component of the space of idempotents
retracts to a Grassmannian, whose rational cohomology is generated
by Chern classes. These facts motivate the hypotheses and are not
invoked as formal results.

H4 has no small-support condition, but may carry all the difficulty.
Indeed, in the classical dictionary, algebraicity would provide a
bundle with a degree j Chern character component detected by y,
using locally free resolutions and the leading Chern character of
a structure sheaf. Twist sufficiently negatively to embed the bundle
in a trivial bundle. The pairing is polynomial in the twist, nonzero
at zero, so one may keep it nonzero. For the orthogonal projector
onto a holomorphic subbundle, the indicated secant has complex linear
first derivative in the lifted coordinates and a quadratic remainder
at each fixed nonzero lift. This only motivates H4. No strict weakening
of the Hodge conjecture is asserted.

Original problem by @Hennyrick. Earlier reductions by @zxcipo753,
@Falcury and @William7743. The degree zero calculations adapt my
#401028, using the projector and face estimates credited below.
-/

noncomputable section
namespace Route04.Specialization
open OMA.S_wp_hodge_conjecture Set Metric Filter Module Submodule Function
open scoped Classical BigOperators Topology

-- Adapted from @William7743, #401028. Projector norm estimates use
-- arguments by @AnilAlapati, @matthewalbert-tech and @Baseball6438.
-- The face formula follows the calculation of @tharunekam in R2.H2.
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


lemma mass_zero (z : Chain 1 (HSpace n)) :
    let M := Finsupp.linearCombination ℚ (fun _ : Simplex 0 (HSpace n) => (1:ℚ))
    M (boundary 0 z) = 0 := by
  intro M
  have dec : z=∑ a∈z.support, Finsupp.single a (z a) := (Finsupp.sum_single z).symm
  rw [dec,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro a _
  simp [M,boundary,Finsupp.linearCombination_single,Fin.sum_univ_two]

lemma rank_zero (s : SmoothProj n d X) :
    let B := span ℚ {x : Chain 0 (HSpace n) | ∃ z, ChainIn X z ∧ boundary 0 z=x}
    let Z := span ℚ {x : Chain 0 (HSpace n) | ChainIn X x ∧ IsCycle x}
    finrank ℚ (Z.map B.mkQ) = 1 := by
  intro B Z
  obtain ⟨x,hx⟩ := s.2.1.nonempty
  let a : Simplex 0 (HSpace n) := ContinuousMap.const _ x
  let e := Finsupp.single a (1:ℚ)
  let M := Finsupp.linearCombination ℚ (fun _ : Simplex 0 (HSpace n) => (1:ℚ))
  have killed : B ≤ M.ker := by
    apply span_le.mpr
    rintro _ ⟨z,_,rfl⟩
    exact mass_zero z
  have nonzero : B.mkQ e ≠ 0 := by
    intro he
    rw [mkQ_apply,Submodule.Quotient.mk_eq_zero] at he
    have zer : M e=0 := killed he
    simp [M,e,Finsupp.linearCombination_single] at zer
  have eq : Z.map B.mkQ = ℚ ∙ B.mkQ e := by
    apply le_antisymm
    · apply (Submodule.map_span_le _ _ _).mpr
      intro c h
      have h' : c-M c • e ∈ B := by
        rw [show M c • e = Finsupp.single a (M c) by unfold e; rw [Finsupp.smul_single_one]]
        exact h0_reduce s _ hx _ h.1
      have heq : B.mkQ c=M c • B.mkQ e := by
        rw [← map_smul,← sub_eq_zero,← map_sub,mkQ_apply,Submodule.Quotient.mk_eq_zero]
        exact h'
      exact mem_span_singleton.mpr ⟨M c,heq.symm⟩
    · apply (span_singleton_le_iff_mem _ _).mpr
      refine ⟨e,subset_span ?_,rfl⟩
      refine ⟨?_,True.intro⟩
      intro t ht r
      have : t=a := by
        by_contra h
        exact ht (Finsupp.single_eq_of_ne h)
      rw [this]
      exact hx
  rw [eq,finrank_span_singleton nonzero]

lemma betti_pos (s : SmoothProj n d X) :
    0 < ∑ i ∈ Finset.range (2*d+1),
      let B := span ℚ {c : Chain i (HSpace n) | ∃ z, ChainIn X z ∧ boundary i z = c}
      finrank ℚ ((span ℚ {c : Chain i (HSpace n) | ChainIn X c ∧ IsCycle c}).map B.mkQ) := by
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
  exact lt_of_lt_of_eq Nat.zero_lt_one (rank_zero s).symm
end
end Route04.Specialization
end

noncomputable section
namespace Route04.FiniteControl
open Set Finset Module
open scoped Classical

variable {W V E : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedRing E] [NormedAlgebra ℂ E]

lemma sample_dependent (X : Set V) (p : W → V) (F : V → E)
    (hf : ∀ x∈X, F x*F x=F x) (T : Finset W) :
    ∃ C : W → ℝ, ∃ P : V → E, ∃ A : W → W →L[ℂ] E,
      ∀ w∈T, w≠0 → p w∈X →
      P (p w)*P (p w)=P (p w) ∧ ‖P (p w)-F (p w)‖ ≤ 1/2 ∧ ‖A w‖ ≤ C w ∧
      ∀ z∈T, z≠0 → p z∈X →
      ‖(P (p z)-P (p w))*P (p w) - A w (z-w)‖ ≤ C w*‖z-w‖^2 := by
  let q := fun w z => ‖(F (p z)-F (p w))*F (p w)‖ / ‖z-w‖^2
  have nonneg (w z) : 0 ≤ q w z := div_nonneg (norm_nonneg _) (sq_nonneg _)
  refine ⟨fun w => ∑ z∈T, q w z,F,fun _ => 0,?_⟩
  intro w _ _ hw
  refine ⟨hf _ hw,by simp,?_,?_⟩
  · rw [norm_zero]
    exact sum_nonneg fun z _ => nonneg w z
  intro z hz _ _
  by_cases eq : z=w
  · subst z
    simp
  simp only [zero_apply,sub_zero]
  have pos := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr eq))
  exact (div_le_iff₀ pos).mp (single_le_sum (f:=q w) (fun t _ => nonneg w t) hz)

end Route04.FiniteControl
end

noncomputable section
namespace Route04.Secant
open OMA.S_wp_hodge_conjecture Set Metric Filter Module Submodule Function
open scoped Classical BigOperators Topology NNReal

section
variable {V E : Type} [NormedRing E] [NormedAlgebra ℂ E] [FiniteDimensional ℂ E]

lemma sample_limit {ι G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [FiniteDimensional ℂ G] (u : Ultrafilter ι) (f : ι → G) {C : ℝ}
    (hb : ∀ᶠ t in (u:Filter ι), ‖f t‖ ≤ C) : ∃ z : G, Tendsto f u (𝓝 z) := by
  let : ProperSpace G := FiniteDimensional.proper ℂ G
  have ha : closedBall (0:G) C ∈ Ultrafilter.map f u := by
    apply Ultrafilter.mem_map.mpr
    apply hb.mono
    intro t ht
    rw [mem_closedBall,dist_zero_right]
    exact ht
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0:G) C).ultrafilter_le_nhds' _ ha
  exact ⟨z,hz⟩

set_option maxHeartbeats 2600000 in
lemma finite_secant {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] (X : Set V) (p : W → V)
    (cover : ∀ x∈X, ∃ w, w≠0 ∧ p w=x) (F : V → E) (C : W → ℝ)
    (hs : ∀ T : Finset W, ∃ P : V → E, ∃ A : W → W →L[ℂ] E,
      ∀ w∈T, w≠0 → p w∈X →
      P (p w)*P (p w)=P (p w) ∧ ‖P (p w)-F (p w)‖ ≤ 1/2 ∧ ‖A w‖ ≤ C w ∧
      ∀ z∈T, z≠0 → p z∈X →
      ‖(P (p z)-P (p w))*P (p w) - A w (z-w)‖ ≤ C w*‖z-w‖^2) :
    ∃ P : V → E, ∃ A : W → W →L[ℂ] E,
      (∀ x∈X, P x*P x=P x ∧ ‖P x-F x‖ ≤ 1/2) ∧
      ∀ w, w≠0 → p w∈X → ∀ z, z≠0 → p z∈X →
      ‖(P (p z)-P (p w))*P (p w) - A w (z-w)‖ ≤ C w*‖z-w‖^2 := by
  choose B D h using hs
  let U := Ultrafilter.of (atTop : Filter (Finset W))
  let u : Filter (Finset W) := U
  have : NeBot u := inferInstanceAs (NeBot (U:Filter (Finset W)))
  have seen (w : W) : ∀ᶠ T in u, w∈T := by
    apply Eventually.filter_mono (Ultrafilter.of_le (atTop:Filter (Finset W)))
    exact (eventually_ge_atTop ({w} : Finset W)).mono fun _ ht => ht (by simp)
  have near (x : V) (hx : x∈X) :
      ∀ᶠ T in u, B T x*B T x=B T x ∧ ‖B T x-F x‖≤1/2 := by
    obtain ⟨w,nw,rfl⟩ := cover x hx
    exact (seen w).mono fun T wt => ⟨(h T w wt nw hx).1,(h T w wt nw hx).2.1⟩
  have lp (x : V) : ∃ v, x∈X → Tendsto (fun T => B T x) u (𝓝 v) := by
    by_cases hx : x∈X
    · have bound : ∀ᶠ T in u, ‖B T x‖ ≤ 1/2 + ‖F x‖ := by
        filter_upwards [near x hx] with T ht
        exact (norm_le_norm_sub_add (B T x) (F x)).trans (add_le_add_left ht.2 _)
      obtain ⟨v,hv⟩ := sample_limit U (fun T => B T x) bound
      exact ⟨v,fun _ => hv⟩
    · exact ⟨0,fun a => (hx a).elim⟩
  have la (w : W) : ∃ v, w≠0 → p w∈X → Tendsto (fun T => D T w) u (𝓝 v) := by
    by_cases hw : w≠0 ∧ p w∈X
    · have bound : ∀ᶠ T in u, ‖D T w‖ ≤ C w :=
        (seen w).mono fun T wt => (h T w wt hw.1 hw.2).2.2.1
      obtain ⟨v,hv⟩ := sample_limit U (fun T => D T w) bound
      exact ⟨v,fun _ _ => hv⟩
    · exact ⟨0,fun ne hx => (hw ⟨ne,hx⟩).elim⟩
  choose P hp using lp
  choose A ha using la
  refine ⟨P,A,?_,?_⟩
  · intro x hx
    have px := hp x hx
    refine ⟨tendsto_nhds_unique (px.mul px) (px.congr' ?_),?_⟩
    · exact (near x hx).mono fun T ht => ht.1.symm
    · exact le_of_tendsto ((px.sub tendsto_const_nhds).norm) ((near x hx).mono fun T ht => ht.2)
  · intro w nw hw z nz hz
    have app : Tendsto (fun T => D T w (z-w)) u (𝓝 (A w (z-w))) :=
      ((ContinuousLinearMap.apply ℂ E (z-w)).continuous.tendsto _).comp (ha w nw hw)
    have pz := hp (p z) hz
    have pw := hp (p w) hw
    apply le_of_tendsto ((((pz.sub pw).mul pw).sub app).norm)
    filter_upwards [seen w,seen z] with T wt zt
    exact (h T w wt nw hw).2.2.2 z zt nz hz
end

section
open Asymptotics
variable {V W E : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedRing E] [NormedAlgebra ℂ E]

lemma secant_differentiable {g : V → W} {a : V} (hg : DifferentiableAt ℂ g a)
    (P : V → E) (A : W →L[ℂ] E) (c : ℝ)
    (jet : ∀ᶠ z in 𝓝 a, ‖(P z-P a)*P a - A (g z-g a)‖ ≤ c*‖g z-g a‖^2) :
    DifferentiableAt ℂ (fun z => P z * P a) a := by
  let R := fun z => (P z-P a)*P a - A (g z-g a)
  have ho : R =O[𝓝 a] fun z => ‖g z-g a‖^2 := by
    apply isBigO_iff.mpr
    refine ⟨c,jet.mono fun z hz => ?_⟩
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have sub : Tendsto (fun z => g z-g a) (𝓝 a) (𝓝 0) := by
    simpa using (hg.continuousAt.tendsto.sub (tendsto_const_nhds (x:=g a)))
  have hl : R =o[𝓝 a] fun z => z-a :=
    (ho.trans_isLittleO ((isLittleO_norm_pow_id one_lt_two).comp_tendsto sub)).trans_isBigO
      hg.isBigO_sub
  have r0 : R a = 0 := by simp [R]
  have dr : HasFDerivAt R (0:V →L[ℂ] E) a := by
    rw [hasFDerivAt_iff_isLittleO]
    simpa only [r0,zero_apply,sub_zero] using hl
  have da : DifferentiableAt ℂ (fun z => A (g z-g a)) a :=
    A.differentiableAt.comp a (hg.sub_const _)
  have all := (dr.differentiableAt.add da).add_const (P a*P a)
  apply all.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro z
  simp [R,sub_mul]

omit [NormedAlgebra ℂ E] in
lemma normalize {a b : E} (ha : a*a=a) (hb : b*b=b)
    (unit : IsUnit (a*b+(1-a)*(1-b))) :
    let S := Ring.inverse (a*b+(1-a)*(1-b))*a
    S*a=S ∧ S*b=b ∧ b*S=S ∧ a*S=a := by
  let m := a*b+(1-a)*(1-b)
  intro S
  have mb : m*b=a*b := by
    dsimp only [m]
    rw [add_mul,mul_assoc,hb,mul_assoc,sub_mul 1 b b,one_mul,hb,sub_self,mul_zero,add_zero]
  have am : a*m=a*b := by
    dsimp only [m]
    rw [mul_add,← mul_assoc,ha,← mul_assoc,mul_sub a 1 a,mul_one,ha,sub_self,zero_mul,add_zero]
  have sm : m*S=a := by
    change m*(Ring.inverse m*a)=a
    rw [← mul_assoc,Ring.mul_inverse_cancel _ unit,one_mul]
  have bs : b*S=S := by
    have u : m*(b*S)=m*S := by
      rw [← mul_assoc,mb,← am,mul_assoc,sm,ha]
    have v := congrArg (fun x => Ring.inverse m*x) u
    have mi : Ring.inverse m*m=1 := Ring.inverse_mul_cancel m unit
    simpa only [← mul_assoc,mi,one_mul] using v
  refine ⟨?_,?_,bs,?_⟩
  · change Ring.inverse m*a*a=_
    rw [mul_assoc,ha]
  · change Ring.inverse m*a*b=b
    rw [mul_assoc,← mb,← mul_assoc,Ring.inverse_mul_cancel _ unit,one_mul]
  · calc
      a*S = a*(b*S) := by rw [bs]
      _ = a := by rw [← mul_assoc,← am,mul_assoc,sm,ha]

variable [CompleteSpace E]

omit [NormedAlgebra ℂ E] in
lemma perturb_left {a b : E} (ha : a*a=a) (hb : b*b=b) (near : ‖a-b‖<1) :
    IsUnit ((a*b+(1-a)*(1-b))*(b*a+(1-b)*(1-a))) := by
  let m := a*b+(1-a)*(1-b)
  have d : (1-a)*(1-a)=1-a := by rw [mul_sub,mul_one,sub_mul,one_mul,ha,sub_self,sub_zero]
  have mb : m*b=a*b := by
    dsimp only [m]
    rw [add_mul,mul_assoc,hb,mul_assoc,sub_mul 1 b b,one_mul,hb,sub_self,mul_zero,add_zero]
  have mc : m*(1-b)=(1-a)*(1-b) := by
    rw [mul_sub,mul_one,mb]
    change a*b+(1-a)*(1-b)-a*b=_
    abel
  have eq : m*(b*a+(1-b)*(1-a)) = 1-(a-b)*(a-b) := by
    rw [mul_add,← mul_assoc,mb,← mul_assoc m,mc]
    calc
      _ = a*b*a+((1-a)*(1-a)-(1-a)*b*(1-a)) := by
        rw [mul_sub (1-a) 1 b,mul_one,sub_mul]
      _ = _ := by
        rw [d]
        simp only [sub_mul,mul_sub,one_mul,mul_one,ha,hb]
        abel
  change IsUnit (m*(b*a+(1-b)*(1-a)))
  rw [eq]
  have sq : ‖(a-b)*(a-b)‖ < 1 := lt_of_le_of_lt (norm_mul_le _ _)
    (by nlinarith [norm_nonneg (a-b)])
  exact (Units.oneSub _ sq).isUnit

omit [NormedAlgebra ℂ E] in
lemma perturb {a b : E} (ha : a*a=a) (hb : b*b=b) (near : ‖a-b‖<1) :
    IsUnit (a*b+(1-a)*(1-b)) := by
  let M := a*b+(1-a)*(1-b)
  let N := b*a+(1-b)*(1-a)
  have mn : IsUnit (M*N) := perturb_left ha hb near
  have nm : IsUnit (N*M) := perturb_left hb ha (by rwa [norm_sub_rev])
  have l : (Ring.inverse (N*M)*N)*M=1 := by rw [mul_assoc,Ring.inverse_mul_cancel _ nm]
  have r : M*(N*Ring.inverse (M*N))=1 := by rw [← mul_assoc,Ring.mul_inverse_cancel _ mn]
  have eq : N*Ring.inverse (M*N)=Ring.inverse (N*M)*N := by
    calc
      _ = (Ring.inverse (N*M)*N)*M*(N*Ring.inverse (M*N)) := by rw [l,one_mul]
      _ = _ := by rw [mul_assoc,r,mul_one]
  exact ⟨⟨M,N*Ring.inverse (M*N),r,by rw [eq,l]⟩,rfl⟩


set_option maxHeartbeats 1400000 in
lemma frames {U : Set V} (op : IsOpen U) (P : V → E)
    (F : V → E) (hf : ContinuousOn F U)
    (ifx : ∀ x∈U, F x*F x=F x) (near : ∀ x∈U, ‖P x-F x‖ ≤ 1/2)
    (hidem : ∀ x∈U, P x*P x=P x)
    (sec : ∀ x∈U, DifferentiableAt ℂ (fun z => P z * P x) x) (a : V) (ha : a∈U) :
    ∃ W, IsOpen W ∧ a∈W ∧ W ⊆ U ∧ ∃ S : V → E, DifferentiableOn ℂ S W ∧
      ∀ x∈W, P x*S x=S x ∧ S x*P x=P x := by
  let b := F a
  have ib : b*b=b := ifx a ha
  let M := fun x => b*P x+(1-b)*(1-P x)
  let S := fun x => Ring.inverse (M x)*b
  have mem : {x | IsUnit (M x)} ∈ 𝓝 a := by
    have close : ∀ᶠ z in 𝓝 a, ‖F z-b‖<1/2 := by
      simpa only [dist_eq_norm,b] using
        (Metric.tendsto_nhds.mp ((hf a ha).continuousAt (op.mem_nhds ha)).tendsto (1/2) (by norm_num))
    filter_upwards [op.mem_nhds ha,close] with x hx h
    apply perturb ib (hidem x hx)
    rw [norm_sub_rev]
    have e := norm_sub_le_norm_sub_add_norm_sub (P x) (F x) b
    linarith [near x hx]
  obtain ⟨W,sub,wo,aw⟩ := _root_.mem_nhds_iff.mp (inter_mem (op.mem_nhds ha) mem)
  have wu : W ⊆ U := fun _ h => (sub h).1
  have data (x : V) (hx : x∈W) :
      S x*b=S x ∧ S x*P x=P x ∧ P x*S x=S x ∧ b*S x=b :=
    normalize ib (hidem x (wu hx)) (sub hx).2
  refine ⟨W,wo,aw,wu,S,?_,fun x hx => ⟨(data x hx).2.2.1,(data x hx).2.1⟩⟩
  intro x hx
  let G := fun z => P z*S x
  let T := fun z => 1-b+b*G z
  have tx : T x=1 := by
    dsimp only [T,G]
    rw [(data x hx).2.2.1,(data x hx).2.2.2,sub_add_cancel]
  have dg : DifferentiableAt ℂ G x := by
    have f := (sec x (wu hx)).mul_const (S x)
    apply f.congr_of_eventuallyEq
    exact Eventually.of_forall (fun z => by simp only [G,mul_assoc,(data x hx).2.2.1])
  have dt : DifferentiableAt ℂ T x := (dg.const_mul b).const_add (1-b)
  have unit : IsUnit (T x) := tx.symm ▸ isUnit_one
  have ok : ∀ᶠ z in 𝓝 x, IsUnit (T z) := dt.continuousAt (Units.isOpen.mem_nhds unit)
  have dinv : DifferentiableAt ℂ (fun z => Ring.inverse (T z)) x :=
    (differentiableAt_inverse unit).comp x dt
  apply DifferentiableAt.differentiableWithinAt
  apply (dg.mul dinv).congr_of_eventuallyEq
  filter_upwards [wo.mem_nhds hx,ok] with z hz uz
  have eq : S z*T z=G z := by
    dsimp only [T,G]
    rw [mul_add,mul_sub,mul_one,(data z hz).1,sub_self,zero_add,
        ← mul_assoc,(data z hz).1,← mul_assoc,(data z hz).2.1]
  change S z=G z*Ring.inverse (T z)
  rw [← eq,mul_assoc,Ring.mul_inverse_cancel _ uz,mul_one]
end

end Route04.Secant
end

noncomputable section
namespace Route04.Secant
open OMA.S_wp_hodge_conjecture Set Metric Filter Module Submodule Function
open scoped Classical BigOperators Topology

lemma separate {V : Type} [AddCommGroup V] [Module ℚ V] (B : Submodule ℚ V) {x : V}
    (h : x∉B) : ∃ q : Dual ℚ V, B ≤ q.ker ∧ q x≠0 := by
  have nz : B.mkQ x≠0 := by rwa [Ne,mkQ_apply,Submodule.Quotient.mk_eq_zero]
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℚ nz
  refine ⟨f.comp B.mkQ,?_,hf⟩
  intro a ha
  change f (B.mkQ a)=0
  rw [mkQ_apply, (Submodule.Quotient.mk_eq_zero B).mpr ha,map_zero]

section
variable {E V : Type} [TopologicalSpace E] [TopologicalSpace V] {k : ℕ}

lemma detect (X : Set E) {c : Chain k E}
    (nonzero : ¬∃ b, ChainIn X b ∧ boundary k b=c) :
    ∃ h : Dual ℚ (Chain k E), (∀ b, ChainIn X b → h (boundary k b)=0) ∧ h c≠0 := by
  let A : Submodule ℚ (Chain (k+1) E) :=
    { carrier := {z | ChainIn X z}
      add_mem' := by
        intro a b ha hb t ht
        by_cases h : a t=0
        · exact hb t (by simpa [h] using ht)
        · exact ha t h
      zero_mem' := by intro t ht; exact (ht rfl).elim
      smul_mem' := by
        intro r a ha t ht
        exact ha t (fun e => ht (by simp [e])) }
  have bad : c∉A.map (boundary k) := nonzero
  obtain ⟨h,hk,hn⟩ := separate _ bad
  exact ⟨h,fun b hb => hk (show boundary k b∈A.map (boundary k) from ⟨b,hb,rfl⟩),hn⟩

lemma push_boundary (F : C(V,E)) (z : Chain (k+1) V) :
    Finsupp.lmapDomain ℚ ℚ (fun s : Simplex k V => F.comp s) (boundary k z) =
    boundary k (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (k+1) V => F.comp s) z) := by
  have dec : z=∑ a∈z.support, Finsupp.single a (z a) := (Finsupp.sum_single z).symm
  rw [dec,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  conv_rhs => rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
  simp only [boundary,Finsupp.linearCombination_single,map_smul,map_sum]
  simp only [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
  rfl

lemma push_inside {X : Set V} {Y : Set E} (F : C(V,E)) (hf : MapsTo F X Y)
    (z : Chain k V) (hz : ChainIn X z) :
    ChainIn Y (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex k V => F.comp s) z) := by
  rw [Finsupp.lmapDomain_apply]
  intro t ht w
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr ht))
  exact hf (hz s (Finsupp.mem_support_iff.mp hs) w)

lemma closed_pull {X : Set V} {Y : Set E} (F : C(V,E)) (hf : MapsTo F X Y)
    (h : Dual ℚ (Chain k E)) (closed : ∀ b, ChainIn Y b → h (boundary k b)=0) :
    span ℚ {x : Chain k V | ∃ b, ChainIn X b ∧ boundary k b=x} ≤
      (h.comp (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex k V => F.comp s))).ker := by
  apply span_le.mpr
  rintro _ ⟨b,ib,rfl⟩
  change h (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex k V => F.comp s) (boundary k b))=0
  rw [push_boundary]
  exact closed _ (push_inside F hf _ ib)
end

section
variable {L : Type} [NormedAddCommGroup L] [NormedSpace ℂ L]

lemma transverse {P F : L →L[ℂ] L} (close : ‖P-F‖<1)
    (x : L) (hx : P x=x) (hz : F x=0) : x=0 := by
  by_contra bad
  have h := (P-F).le_opNorm x
  simp only [sub_apply,hx,hz,sub_zero] at h
  exact (not_lt.mpr h) (by simpa using mul_lt_mul_of_pos_right close (norm_pos_iff.mpr bad))
end

open Route04.Specialization
section
variable {n d : ℕ} {X : Set (HSpace n)}

lemma holomorphic {E : Type} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]
    (F : C(HSpace n,E)) (P : HSpace n → E)
    (fi : ∀ x∈X, F x * F x=F x) (p : ∀ x∈X, P x*P x=P x ∧ ‖P x-F x‖≤1/2)
    {A : (Fin (n+1) → ℂ) → (Fin (n+1) → ℂ) →L[ℂ] E} {C : (Fin (n+1) → ℂ) → ℝ}
    (jet : ∀ w, w≠0 → projPt w∈X → ∀ z, z≠0 → projPt z∈X →
      ‖(P (projPt z)-P (projPt w))*P (projPt w) - A w (z-w)‖ ≤ C w*‖z-w‖^2)
    (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)) (hg : HolLiftInto X U g)
    (a : HChartSpace d) (ha : a∈U) :
    ∃ W, IsOpen W ∧ a∈W ∧ W ⊆ U ∧ ∃ S : HChartSpace d → E,
      DifferentiableOn ℂ S W ∧ ∀ z∈W,
      let q := P (projPt (g z))
      q*S z=S z ∧ S z*q=q := by
  let k := fun x => projPt (g x)
  have inside (x) (hx : x∈U) : k x∈X := (hg.2.2 x hx).2
  refine frames hg.1 (P ∘ k) (F ∘ k) (F.continuous.comp_continuousOn (chart_cont hg))
    (fun x hx => fi _ (inside x hx)) (fun x hx => (p _ (inside x hx)).2)
    (fun x hx => (p _ (inside x hx)).1) ?_ a ha
  intro x hx
  apply secant_differentiable ((hg.2.1 x hx).differentiableAt (hg.1.mem_nhds hx))
    (P ∘ k) (A (g x)) (C (g x))
  filter_upwards [hg.1.mem_nhds hx] with z hz
  exact jet _ (hg.2.2 x hx).1 (inside x hx) _ (hg.2.2 z hz).1 (inside z hz)

lemma dim_zero (s : SmoothProj n 0 X) : SmallSupport n 0 X := by
  have lc : IsLocallyConstant (fun x : X => x.val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    obtain ⟨U,V,g,h,_,op,hx,img,_⟩ := s.2.2 _ x.property
    obtain ⟨a,_,ea⟩ := (show x.val∈(fun u => projPt (g u)) '' U by
      rw [img]; exact ⟨x.property,hx⟩)
    filter_upwards [((op.preimage (continuous_subtype_val (p:=fun x => x∈X))).mem_nhds hx)] with y hy
    obtain ⟨b,_,eb⟩ := (show y.val∈(fun u => projPt (g u)) '' U by
      rw [img]; exact ⟨y.property,hy⟩)
    have eq : b=a := Subsingleton.elim _ _
    subst b
    exact eb.symm.trans ea
  let : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp s.2.1.isPreconnected
  obtain ⟨x,hx⟩ := s.2.1.nonempty
  obtain ⟨_,_,un⟩ := s.1
  obtain ⟨w,nw,ew,_⟩ := (un x).mp hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nw
  have nn : x (j,j) ≠ 0 := by
    rw [← ew]
    exact div_ne_zero (mul_ne_zero hj (star_ne_zero.mpr hj)) (normSum_ne_zero' nw)
  refine ⟨s.1,fun _ => Pi.single j 1,?_⟩
  intro z _ hz
  refine ⟨0,fun e => nn ?_⟩
  have z0 : z j = 0 := by simpa [Pi.single_apply] using e
  have eq : x=projPt z := lc.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨_,hz⟩
  rw [eq]
  simp [projPt,z0]

end
end Route04.Secant
end

noncomputable section
namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1
open OMA.S_wp_hodge_conjecture Set Module Submodule Function
open scoped Classical BigOperators

set_option maxHeartbeats 1500000 in
/-- Smoothness on the third power and the duality pairing on actual chains. -/
def H1 : Prop :=
  ∀ n d (Z : Set (HSpace n)), SmoothProj n d Z → SimplyConnectedSpace (↥Z) → ∀ k, k≤d →
  let i := d+k
  let j := d+(d-k)
  let N := (n+1)^3-1
  let e : Fin (N+1) ≃ (Fin 3 → Fin (n+1)) := Fintype.equivOfCardEq
    (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow 3 (n+1) (by omega))])
  let V := HSpace N
  let X := {y : V | ∃ x : Fin 3 → HSpace n, (∀ t, x t∈Z) ∧
    ∀ a b, y (a,b)=∏ t, x t (e a t,e b t)}
  let C := fun k => Chain (2*k) V
  let B := fun k => span ℚ {x : C k | ∃ z, ChainIn X z ∧ boundary (2*k) z=x}
  SmoothProj N (i+j) X ∧
  ∃ u : Chain (2*i+2*j) V, ChainIn X u ∧ IsCycle u ∧
    (¬∃ z, ChainIn X z ∧ boundary (2*i+2*j) z=u) ∧
  let a : Fin (2*j+1) → Fin (2*i+2*j+1) := fun t => ⟨t.val,by omega⟩
  let b : Fin (2*i+1) → Fin (2*i+2*j+1) := fun t => ⟨2*j+t.val,by omega⟩
  let cap := fun v : Dual ℚ (C j) => Finsupp.linearCombination ℚ
    (fun s : Simplex (2*i+2*j) V => Finsupp.single
      (s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩)
      (v (Finsupp.single (s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩) 1))) u
  ∀ q : Dual ℚ (C i), B i ≤ q.ker →
    ∃ y : C j, ChainIn X y ∧ IsSmoothChain y ∧ IsCycle y ∧
    ∀ v : Dual ℚ (C j), B j ≤ v.ker → q (cap v)=v y

set_option maxHeartbeats 1500000 in
/-- Poincare duals of diagonal cycles have rational pure period representatives. -/
def H2 : Prop :=
  ∀ n i j (X : Set (HSpace n)), SmoothProj n (i+j) X → 0 < i → 0 < j →
  let V := HSpace n
  let C := fun k => Chain (2*k) V
  let B := fun k => span ℚ {x : C k | ∃ z, ChainIn X z ∧ boundary (2*k) z=x}
  ∀ u : Chain (2*i+2*j) V, ChainIn X u → IsCycle u →
    (¬∃ z, ChainIn X z ∧ boundary (2*i+2*j) z=u) →
  let a : Fin (2*j+1) → Fin (2*i+2*j+1) := fun t => ⟨t.val,by omega⟩
  let b : Fin (2*i+1) → Fin (2*i+2*j+1) := fun t => ⟨2*j+t.val,by omega⟩
  let cap := fun v : Dual ℚ (C j) => Finsupp.linearCombination ℚ
    (fun s : Simplex (2*i+2*j) V => Finsupp.single
      (s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩)
      (v (Finsupp.single (s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩) 1))) u
  ∀ c : C i, ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω, OffDiagonalTest X (i+j) i ω → period ω c=0) →
  ∃ v : Dual ℚ (C j), B j ≤ v.ker ∧ cap v-c∈B i ∧
  ∃ η : AmbientForm V (2*j),
    (∀ r : ℕ, ContDiff ℝ r η) ∧
    (∀ U g, HolLiftInto X (d:=i+j) U g → ∀ x∈U,
      let a := fun t => projPt (g t)
      let D := fderiv ℝ a x
      (∀ v, extDeriv η (a x) (D ∘ v)=0) ∧ ∀ z : ℂ, ‖z‖=1 → ∀ v,
        η (a x) (fun t => D (z • v t))=z^j*star z^j*η (a x) (D ∘ v)) ∧
    ∀ z : C j, ChainIn X z → IsSmoothChain z → IsCycle z → (v z:ℂ)=period η z

set_option maxHeartbeats 1500000 in
/-- Pullback from a projector space with a holomorphic image bundle. -/
def H3 : Prop :=
  ∀ n i j (X : Set (HSpace n)), SmoothProj n (i+j) X → 0 < i → 0 < j →
  let V := HSpace n
  let C := fun k => Chain (2*k) V
  let B := fun k => span ℚ {x : C k | ∃ z, ChainIn X z ∧ boundary (2*k) z=x}
  ∀ u : Chain (2*i+2*j) V, ChainIn X u → IsCycle u →
    (¬∃ z, ChainIn X z ∧ boundary (2*i+2*j) z=u) →
  let a : Fin (2*j+1) → Fin (2*i+2*j+1) := fun t => ⟨t.val,by omega⟩
  let b : Fin (2*i+1) → Fin (2*i+2*j+1) := fun t => ⟨2*j+t.val,by omega⟩
  let cap := fun v : Dual ℚ (C j) => Finsupp.linearCombination ℚ
    (fun s : Simplex (2*i+2*j) V => Finsupp.single
      (s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩)
      (v (Finsupp.single (s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩) 1))) u
  ∀ r : ℕ,
  let L := Fin (r+1) → ℂ
  let E := L →L[ℂ] L
  ∀ (P : V → E) (F : C(V,E)),
    (∀ x∈X, F x * F x=F x ∧ P x * P x=P x ∧
      (∀ a, P x a=a → F x a=0 → a=0) ∧ ∀ a, F x a=a → P x a=0 → a=0) →
    (∀ U g, HolLiftInto X (d:=i+j) U g → ∀ a∈U,
      ∃ W, IsOpen W ∧ a∈W ∧ W ⊆ U ∧ ∃ S : HChartSpace (i+j) → E,
      DifferentiableOn ℂ S W ∧ ∀ z∈W,
        let p := P (projPt (g z))
        p * S z=S z ∧ S z * p=p) →
  ∀ h : Dual ℚ (Chain (2*j) E),
    (∀ b, ChainIn {p : E | p*p=p} b → h (boundary (2*j) b)=0) →
    cap (h.comp (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (2*j) V => F.comp s)))∈
      B i ⊔ span ℚ {x : C i | ∃ Z ⊆ X, SmallSupport n i Z ∧ ChainIn Z x ∧ IsCycle x}

set_option maxHeartbeats 1500000 in
/-- Finite interpolation of complex linear first jets for a detecting topological class. -/
def H4 : Prop :=
  ∀ n d (Z : Set (HSpace n)), SmoothProj n d Z → SimplyConnectedSpace (↥Z) → 0 < d → ∀ k, k≤d →
  let i := d+k
  let j := d+(d-k)
  let N := (n+1)^3-1
  let e : Fin (N+1) ≃ (Fin 3 → Fin (n+1)) := Fintype.equivOfCardEq
    (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow 3 (n+1) (by omega))])
  let V := HSpace N
  let X := {y : V | ∃ x : Fin 3 → HSpace n, (∀ t, x t∈Z) ∧
    ∀ a b, y (a,b)=∏ t, x t (e a t,e b t)}
  ∀ η : AmbientForm V (2*j),
    ((∀ r : ℕ, ContDiff ℝ r η) ∧
    (∀ U g, HolLiftInto X (d:=i+j) U g → ∀ x∈U,
      let a := fun t => projPt (g t)
      let D := fderiv ℝ a x
      (∀ v, extDeriv η (a x) (D ∘ v)=0) ∧ ∀ z : ℂ, ‖z‖=1 → ∀ v,
        η (a x) (fun t => D (z • v t))=z^j*star z^j*η (a x) (D ∘ v))) →
    (∀ z : Chain (2*j) V, ChainIn X z → IsSmoothChain z → IsCycle z →
      ∃ q : ℚ, (q:ℂ)=period η z) →
  ∀ y : Chain (2*j) V, ChainIn X y → IsSmoothChain y → IsCycle y → period η y ≠ 0 →
  ∃ r : ℕ,
  let W := Fin (N+1) → ℂ
  let L := Fin (r+1) → ℂ
  let E := L →L[ℂ] L
  ∃ F : C(V,E), (∀ x∈X, F x * F x=F x) ∧
    (¬∃ b, ChainIn {p : E | p*p=p} b ∧ boundary (2*j) b=
      Finsupp.mapDomain (fun s : Simplex (2*j) V => F.comp s) y) ∧
    ∃ C : W → ℝ,
    ∀ T : Finset W, ∃ P : V → E, ∃ A : W → W →L[ℂ] E,
      ∀ w∈T, w≠0 → projPt w∈X →
      P (projPt w)*P (projPt w)=P (projPt w) ∧ ‖P (projPt w)-F (projPt w)‖ ≤ 1/2 ∧
      ‖A w‖ ≤ C w ∧ ∀ z∈T, z≠0 → projPt z∈X →
      ‖(P (projPt z)-P (projPt w))*P (projPt w) - A w (z-w)‖ ≤ C w*‖z-w‖^2

open Route04.Specialization Route04.Secant

set_option maxHeartbeats 4600000 in
set_option maxRecDepth 5100 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3.H1 := by
  intro dual forms chow finiteTest n d Z hz pc k hk betti data power
  have bp : 0<betti := betti_pos hz
  let i := d+k
  let j := d+(d-k)
  let N := (n+1)^3-1
  let e : Fin (N+1) ≃ (Fin 3 → Fin (n+1)) := Fintype.equivOfCardEq
    (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow 3 (n+1) (by omega))])
  let V := HSpace N
  let X := {y : V | ∃ x : Fin 3 → HSpace n, (∀ t, x t∈Z) ∧
    ∀ a b, y (a,b)=∏ t, x t (e a t,e b t)}
  let C := fun k => Chain (2*k) V
  let B := fun k => span ℚ {x : C k | ∃ z, ChainIn X z ∧ boundary (2*k) z=x}
  let S := span ℚ {x : C i | ∃ U ⊆ X, SmallSupport N i U ∧ ChainIn U x ∧ IsCycle x}
  let D := B i ⊔ S
  let W := span ℚ {c : C i | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
    ∀ ω, OffDiagonalTest X (d+d+d) i ω → period ω c=0}
  have xd : i+j=d+d+d := by dsimp only [i,j]; omega
  obtain ⟨sx,u,iu,zu,nu,dual'⟩ := dual n d Z hz pc k hk
  let a : Fin (2*j+1) → Fin (2*i+2*j+1) := fun t => ⟨t.val,by omega⟩
  let b : Fin (2*i+1) → Fin (2*i+2*j+1) := fun t => ⟨2*j+t.val,by omega⟩
  let cap := fun v : Dual ℚ (C j) => Finsupp.linearCombination ℚ
    (fun s : Simplex (2*i+2*j) V => Finsupp.single
      (s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩)
      (v (Finsupp.single (s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩) 1))) u
  have pd : ∀ q : Dual ℚ (C i), B i ≤ q.ker →
      ∃ y : C j, ChainIn X y ∧ IsSmoothChain y ∧ IsCycle y ∧
      ∀ v : Dual ℚ (C j), B j ≤ v.ker → q (cap v)=v y := dual'
  have h : W ≤ D := by
    apply span_le.mpr
    rintro c ⟨ic,sc,zc,hc⟩
    change c∈D
    by_cases zero : d=0
    · have iz : i=0 := by dsimp only [i]; omega
      have small : SmallSupport N i X := by
        rw [iz]
        have a : i+j=0 := by omega
        exact dim_zero (X:=X) (by rw [← a]; exact sx)
      exact (show S ≤ D from le_sup_right) (subset_span ⟨X,Subset.rfl,small,ic,zc⟩)
    have pos : 0 < d := Nat.pos_of_ne_zero zero
    have pi : 0 < i := by dsimp only [i]; omega
    have pj : 0 < j := by dsimp only [j]; omega
    by_contra bad
    obtain ⟨q,qD,qc⟩ := separate D bad
    have qb : B i ≤ q.ker := le_trans le_sup_left qD
    obtain ⟨y,iy,sy,zy,dualY⟩ := pd q qb
    have hodge : ∀ ω, OffDiagonalTest X (i+j) i ω → period ω c=0 := by
      rw [xd]
      exact hc
    obtain ⟨v,bv,cv,η,smooth,typeη,evη⟩ :=
      forms N i j X sx pi pj u iu zu nu c ic sc zc hodge
    have pval : q (cap v)=q c := by
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact qb cv
    have ne : period η y≠0 := by
      rw [← evη y iy sy zy,← dualY v bv,pval]
      exact_mod_cast qc
    obtain ⟨r,F,fi,nf,K,fs⟩ := finiteTest n d Z hz pc pos k hk η ⟨smooth,typeη⟩
      (fun z a b e => ⟨v z,evη z a b e⟩) y iy sy zy ne
    let L := Fin (r+1) → ℂ
    let E := L →L[ℂ] L
    let G := {p : E | p*p=p}
    let ϕ := Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (2*j) V => F.comp s)
    have onto (x : V) (hx : x∈X) : ∃ w, w≠0 ∧ projPt w=x := by
      obtain ⟨_,_,desc⟩ := sx.1
      obtain ⟨w,nw,eq,_⟩ := (desc x).mp hx
      exact ⟨w,nw,eq⟩
    obtain ⟨P,A,close,jets⟩ := finite_secant X projPt onto F K fs
    obtain ⟨h,closed,hn⟩ := detect G (c:=ϕ y) nf
    have maps : MapsTo F X G := fun x hx => fi x hx
    have pul : B j ≤ (h.comp ϕ).ker := closed_pull F maps h closed
    have cut : cap (h.comp ϕ)∈D := by
      refine chow N i j X sx pi pj u iu zu nu r P F ?_ (holomorphic F P fi close jets) h closed
      intro x hx
      have a : ‖P x-F x‖ < 1 := lt_of_le_of_lt (close x hx).2 (by norm_num)
      exact ⟨fi x hx,(close x hx).1,transverse a,transverse (by rwa [norm_sub_rev])⟩
    have killed : q (cap (h.comp ϕ))=0 := qD cut
    exact hn ((dualY (h.comp ϕ) pul).symm.trans killed)
  have vanish : W.map D.mkQ = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_bot,mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact h hx
  refine ⟨1,by decide,?_⟩
  let test := fun l : ℕ =>
    let T := data N (l+l+d) (l+k) X
    finrank ℚ (T.1.map T.2.2.mkQ) * Nat.multichoose (betti*betti) 1 < betti^(2*1)
  change test (1*d)
  rw [Nat.one_mul]
  change finrank ℚ (W.map D.mkQ) * Nat.multichoose (betti*betti) 1 < betti^(2*1)
  rw [vanish,finrank_bot,zero_mul]
  exact pow_pos bp _
end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1
end
