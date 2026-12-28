import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Detecting a supported diagonal class on one of the smooth sources

Credit: @William7743. Statement: @Hennyrick. R2: @matthewalbert-tech.
Parent R2.H3.R2: @William7743. This uses the parent chain lemmas.
The regular-map argument uses projector and local extension tools
adapted from @tharunekam, credited inline. The form calculations and
linear interpolation adapt my R2.H3.R2.H3 reduction.
-- Source: https://github.com/William7743/open-math-agents/blob/f85f6d4bbb2b25847bb2bacf4db7552fdaa99b79/reductions/wp-hodge-conjecture.R2.H3.R2.H3.R1.lean
The smooth evaluation and simplex arguments adapt my earlier proof:
-- Source: https://github.com/William7743/open-math-agents/blob/dcc287501b45b563c545a2dc9842f6598fe52458/proofs/wp-hodge-conjecture.R1.H3.R2.H4.lean
Simplex coordinates and the two domain lemmas follow @tharunekam,
including the earlier observation by AscentSB cited there.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e096ab827687dff226d1204b8c3923a6eaf1fa3/proofs/wp-hodge-conjecture.R2.H2.lean#L5029-L5134 (via LTS Wiki)

H1 concerns the ordinary restriction kernel of a prescribed, possibly
singular support Y. Classically, one resolves its components, pads to
dimension h by projective spaces and chooses finitely many smooth
homology generators. Use Deligne, Theorie de Hodge III, 8.2.7-8.2.8
for the comparison of restriction kernels for classes coming from X.
H2 and H3 are the two pointwise separation properties of the rational
Tate pairing on smooth varieties. For polarizability see Voisin,
Hodge structures and the topology of algebraic varieties, sections
1.4 and 2.2. These are motivations, not formal inputs from a library.
https://translations.thosgood.net/hodge-theory/hodge-theory-iii/8.2-separated-algebraic-spaces.html
https://cmsa.fas.harvard.edu/media/Voisin_HSTAVharvardrevision.pdf

In Lean we recover a finite system on the diagonal part of the image
of Y in X, even though the given evaluations are ordinary and only
specify a kernel. Interpolate on that part before choosing a source.
The original cochain need not be pure. A map given by homogeneous
tuples on the source need only be continuous off it. We construct
a globally smooth extension, prove complex linearity on lifted
tangent vectors and verify that the actual chain images agree.
A source cycle with nonzero ordinary period then gives a diagonal
one by H3. Its push is again diagonal and supported, so interpolation
returns a nonzero value of the original cochain.

All three premises remain hypotheses. There is no assertion here
about finding a prescribed support from a Hodge type condition.
-/

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open OMA.R_wp_hodge_conjecture_R2_H3_R2 Set Filter MeasureTheory
open scoped BigOperators Topology ContDiff
noncomputable section
namespace OMA.R_wp_hodge_conjecture_R2_H3_R2_H2_R1

/-- A finite list of ordinary evaluations suffices to test the kernel
of restriction from X to Y. It is fixed before the cochain is given.
No type or period condition is imposed on any witness. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ k h : ℕ, k+2 ≤ h → h < d → h ≤ 2*k →
    ∀ Y, Y ⊆ X → SmallSupport n h Y →
    ∃ (r : ℕ) (A : Fin r → Chain (2*k) (HSpace n)),
      (∀ i, (∃ (m : ℕ) (Z : Set (HSpace m)) (F : C(HSpace m,HSpace n)),
        SmoothProj m h Z ∧ MapsTo F Z Y ∧
        (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Z →
        ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
          (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
          ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Z →
            (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
            projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w)) ∧
        ∃ t : Chain (2*k) (HSpace m), ChainIn Z t ∧ IsSmoothChain t ∧ IsCycle t ∧
          A i = Finsupp.mapDomain (fun s : Simplex (2*k) (HSpace m) => F.comp s) t)) ∧
      ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
        (∀ b, ChainIn X b → L (boundary (2*k) b) = 0) →
        (∀ i, L (A i) = 0) → ∀ a, ChainIn Y a → IsCycle a → L a = 0

/-- Separation on a single smooth ambient variety. Only one
nonbounding diagonal cycle is specified. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ k : ℕ, 2 ≤ k → k+3 ≤ d →
    ∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
    (∀ η, OffDiagonalTest X d k η → period η u = 0) →
    (¬ ∃ b, ChainIn X b ∧ boundary (2*k) b = u) →
    ∃ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, ((∀ b, ChainIn X b → L (boundary (2*k) b) = 0) ∧
    ∃ α : AmbientForm (HSpace n) (2*k), (∀ l : ℕ, ContDiff ℝ l α) ∧
    (∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ y ∈ V,
      let f := fun t => projPt (g t)
      let D := fderiv ℝ f y
      (∀ v : Fin (2*k+1) → HChartSpace d, extDeriv α (f y) (fun j => D (v j)) = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace d,
        α (f y) (fun j => D (z • v j)) =
          (z ^ k * (star z) ^ k) * α (f y) (fun j => D (v j))) ∧
    ∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
      (L u : ℂ) = period α u) ∧ L u ≠ 0

/-- Separation in the other direction on a single smooth source.
This includes the middle dimension. There is no map or support. -/
def H3 : Prop :=
  ∀ (n h : ℕ) (X : Set (HSpace n)), SmoothProj n h X →
    ∀ k : ℕ, k+2 ≤ h → h ≤ 2*k →
    ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, ((∀ b, ChainIn X b → L (boundary (2*k) b) = 0) ∧
    ∃ α : AmbientForm (HSpace n) (2*k), (∀ l : ℕ, ContDiff ℝ l α) ∧
    (∀ (V : Set (HChartSpace h)) g, HolLiftInto X V g → ∀ y ∈ V,
      let f := fun t => projPt (g t)
      let D := fderiv ℝ f y
      (∀ v : Fin (2*k+1) → HChartSpace h, extDeriv α (f y) (fun j => D (v j)) = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace h,
        α (f y) (fun j => D (z • v j)) =
          (z ^ k * (star z) ^ k) * α (f y) (fun j => D (v j))) ∧
    ∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
      (L u : ℂ) = period α u) →
    (∃ t : Chain (2*k) (HSpace n), ChainIn X t ∧ IsSmoothChain t ∧ IsCycle t ∧ L t ≠ 0) →
    ∃ u : Chain (2*k) (HSpace n), ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u ∧
      (∀ η, OffDiagonalTest X h k η → period η u = 0) ∧ L u ≠ 0

/-- Projectors, column representatives, compactness and local gluing.
Adapted from @tharunekam, with projector identities as in R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e096ab827687dff226d1204b8c3923a6eaf1fa3/proofs/wp-hodge-conjecture.R2.H2.lean#L3740-L3779 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e096ab827687dff226d1204b8c3923a6eaf1fa3/proofs/wp-hodge-conjecture.R2.H2.lean#L4444-L4457 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e096ab827687dff226d1204b8c3923a6eaf1fa3/proofs/wp-hodge-conjecture.R2.H2.lean#L4494-L4553 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e096ab827687dff226d1204b8c3923a6eaf1fa3/proofs/wp-hodge-conjecture.R2.H2.lean#L5199-L5235 (via LTS Wiki)
-/
theorem contDiffAt_projPt {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) (r : ℕ∞ω) :
    ContDiffAt ℝ r (projPt (n := n)) z := by
  apply contDiffAt_pi.mpr
  intro ij
  change ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ =>
    w ij.1 * star (w ij.2) / (∑ i, w i * star (w i))) z
  have coord (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => w i) z := by
    fun_prop
  have conj (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => star (w i)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z (coord i)
  have den : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => ∑ i, w i * star (w i)) z :=
    ContDiffAt.sum fun i _ => (coord i).mul (conj i)
  simpa only [div_eq_mul_inv] using
    ((coord ij.1).mul (conj ij.2)).mul (den.fun_inv (normSum_ne_zero' hz))

section
open scoped Manifold
variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem extend_closed {C : Set A} (closed : IsClosed C) (f : C → E)
    (loc : ∀ x : C, ∃ U ∈ 𝓝 (x : A), ∃ g : A → E,
      ContDiffOn ℝ ∞ g U ∧ ∀ y : C, (y : A) ∈ U → g y = f y) :
    ∃ g : A → E, ContDiff ℝ ∞ g ∧ ∀ x : C, g x = f x := by
  classical
  let T (x : A) : Set E := if h : x ∈ C then {f ⟨x, h⟩} else univ
  have convex (x : A) : Convex ℝ (T x) := by
    by_cases hx : x ∈ C
    · simpa only [T, dif_pos hx] using convex_singleton (f ⟨x, hx⟩)
    · simpa only [T, dif_neg hx] using (convex_univ : Convex ℝ (univ : Set E))
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    𝓘(ℝ, A) (n := ⊤) convex (by
      intro x
      by_cases hx : x ∈ C
      · obtain ⟨U, hU, h, hd, he⟩ := loc ⟨x, hx⟩
        refine ⟨U, hU, h, hd.contMDiffOn, ?_⟩
        intro y hy
        by_cases hC : y ∈ C
        · simpa only [T, dif_pos hC, mem_singleton_iff] using he ⟨y, hC⟩ hy
        · simp only [T, dif_neg hC, mem_univ]
      · refine ⟨Cᶜ, closed.isOpen_compl.mem_nhds hx, fun _ => (0 : E), contMDiffOn_const, ?_⟩
        intro y hy
        simp only [T, dif_neg (show y ∉ C from hy), mem_univ])
  refine ⟨g, g.contMDiff.contDiff, fun x => ?_⟩
  simpa only [T, dif_pos x.property, mem_singleton_iff] using hg x.val

end

-- Scaling computation taken from @tharunekam as in our R2.H3.R2.H1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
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
section
open Metric
variable {m n h : ℕ} {Z : Set (HSpace m)} {F : C(HSpace m,HSpace n)}

lemma polynomial (P : MvPolynomial (Fin (m+1)) ℂ) :
    ContDiff ℂ ∞ (fun z : Fin (m+1) → ℂ => MvPolynomial.eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact hp.mul (contDiff_apply ℂ ℂ i)

lemma tuple (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ) :
    ContDiff ℂ ∞ (fun z : Fin (m+1) → ℂ => fun i => MvPolynomial.eval z (P i)) :=
  contDiff_pi.mpr fun i => polynomial (P i)

lemma closed_projective (hz : ProjAlg m Z) : IsClosed Z := by
  obtain ⟨S,hom,desc⟩ := hz
  let K := ⋂ p : S, {z : Fin (m+1) → ℂ | MvPolynomial.eval z p.val = 0}
  have ck : IsClosed K := isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere (0 : Fin (m+1) → ℂ) 1 ∩ K) = Z := by
    ext x
    constructor
    · rintro ⟨z,⟨hs,h⟩,rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hs
      exact (desc _).mpr ⟨z,fun he => by simp [he] at norm_one,rfl,
        fun p hp => mem_iInter.mp h ⟨p,hp⟩⟩
    · intro hx
      obtain ⟨z,nz,ex,zero⟩ := (desc _).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr nz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hn)
      refine ⟨a • z,⟨?_,?_⟩,(projPt_smul z ha).trans ex⟩
      · rw [mem_sphere,dist_zero_right,norm_smul]
        simp only [a,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hn]
      · apply mem_iInter.mpr
        intro p
        obtain ⟨e,he⟩ := hom p p.property
        change MvPolynomial.eval (a • z) p.val = 0
        rw [eval_smul he,zero _ p.property,mul_zero]
  rw [← image]
  apply IsCompact.isClosed
  apply ((isCompact_sphere (0 : Fin (m+1) → ℂ) 1).inter_right ck).image_of_continuousOn
  intro z hz
  have hn : ‖z‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at hn
  exact (contDiffAt_projPt nz 1).continuousAt.continuousWithinAt

lemma column {x : HSpace m} (hz : ProjAlg m Z) (hx : x ∈ Z)
    (i : Fin (m+1)) (hi : x (i,i) ≠ 0) :
    projPt (fun j => x (j,i)) = x := by
  obtain ⟨_,_,e⟩ := hz
  obtain ⟨z,nz,rfl,_⟩ := (e x).mp hx
  have ni : z i ≠ 0 := by
    intro h
    exact hi (by simp [projPt,h])
  let a := star (z i) / (∑ t, z t * star (z t))
  have na : a ≠ 0 := div_ne_zero (star_ne_zero.mpr ni) (normSum_ne_zero' nz)
  have eq : (fun j => projPt z (j,i)) = a • z := by
    funext j
    simp only [a,Pi.smul_apply,smul_eq_mul,projPt,div_eq_mul_inv]
    ring
  rw [eq,projPt_smul z na]

lemma ambient (hz : SmoothProj m h Z) (regular : (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Z →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
        ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Z →
          (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
          projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w))) :
    ∃ G : C(HSpace m,HSpace n), ContDiff ℝ ∞ G ∧ EqOn G F Z := by
  have loc (x : Z) : ∃ U ∈ 𝓝 (x : HSpace m), ∃ g : HSpace m → HSpace n,
      ContDiffOn ℝ ∞ g U ∧ ∀ y : Z, (y : HSpace m) ∈ U → g y = F y := by
    obtain ⟨_,_,desc⟩ := hz.1
    obtain ⟨z,nz,ez,_⟩ := (desc x).mp x.property
    obtain ⟨i,ni⟩ : ∃ i, z i ≠ 0 := by
      by_contra! bad
      exact nz (funext bad)
    have hi : x.val (i,i) ≠ 0 := by
      rw [← ez]
      exact div_ne_zero (mul_ne_zero ni (star_ne_zero.mpr ni)) (normSum_ne_zero' nz)
    let c (u : HSpace m) := fun j => u (j,i)
    have dc : ContDiff ℝ ∞ c := contDiff_pi.mpr fun j => contDiff_apply ℝ ℂ (j,i)
    have eqx : projPt (c x) = x := column hz.1 x.property i hi
    obtain ⟨_,P,_,hx,hP⟩ := regular (c x) (fun e => hi (congrFun e i))
      (by rw [eqx]; exact x.property)
    let v (u : HSpace m) := fun j => MvPolynomial.eval (c u) (P j)
    have dv : ContDiff ℝ ∞ v := ((tuple P).restrict_scalars ℝ).comp dc
    let U := {u : HSpace m | u (i,i) ≠ 0 ∧ v u ≠ 0}
    have nbr : U ∈ 𝓝 (x : HSpace m) :=
      inter_mem ((continuous_apply (i,i)).continuousAt.eventually_ne hi)
        (dv.continuous.continuousAt.eventually_ne hx)
    refine ⟨U,nbr,fun u => projPt (v u),?_,?_⟩
    · intro u hu
      exact ((contDiffAt_projPt hu.2 ∞).comp u dv.contDiffAt).contDiffWithinAt
    · intro y hy
      have eq : projPt (c y) = y := column hz.1 y.property i hy.1
      exact (hP (c y) (fun e => hy.1 (congrFun e i)) (eq.symm ▸ y.property) hy.2).trans (congrArg F eq)
  obtain ⟨g,dg,eg⟩ := extend_closed (closed_projective hz.1) (fun x : Z => F x) loc
  exact ⟨⟨g,dg.continuous⟩,dg,fun y hy => eg ⟨y,hy⟩⟩

end

section
variable {n d : ℕ} {i : Fin (n+1)} {z w : Fin (n+1) → ℂ}

lemma normalize_nonzero (hi : z i ≠ 0) : (fun v : Fin (n+1) → ℂ => (v i)⁻¹ • v) z ≠ 0 :=
  smul_ne_zero (inv_ne_zero hi) (fun e => hi (congrFun e i))

lemma normalized_proj (hi : z i ≠ 0) : projPt ((fun v : Fin (n+1) → ℂ => (v i)⁻¹ • v) z) = projPt z :=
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
    (fun v : Fin (n+1) → ℂ => (v i)⁻¹ • v) z j = projPt z (j,i) / projPt z (i,i) := by
  have n := normSum_ne_zero' (show z ≠ 0 from fun e => hi (congrFun e i))
  have h := star_ne_zero.mpr hi
  simp only [Pi.smul_apply,smul_eq_mul,projPt]
  field_simp

lemma normalized_eq (hi : z i ≠ 0) (e : projPt z = projPt w) :
    (fun v : Fin (n+1) → ℂ => (v i)⁻¹ • v) z = (fun v : Fin (n+1) → ℂ => (v i)⁻¹ • v) w := by
  funext j
  rw [normalized_val hi, normalized_val (same_coord hi e),e]

lemma proj_diff (nz : z ≠ 0) : DifferentiableAt ℝ projPt z :=
  (contDiffAt_projPt nz 1).differentiableAt (by simp)

variable {g : HChartSpace d → Fin (n+1) → ℂ} {p : HChartSpace d}

lemma norm_diff (dg : DifferentiableAt ℂ g p) (hi : g p i ≠ 0) :
    DifferentiableAt ℂ ((fun v : Fin (n+1) → ℂ => (v i)⁻¹ • v) ∘ g) p :=
  ((differentiableAt_pi.mp dg i).inv hi).smul dg

lemma norm_immersion (dg : DifferentiableAt ℂ g p) (hi : g p i ≠ 0)
    (inj : Function.Injective (fderiv ℝ (projPt ∘ g) p)) :
    Function.Injective (fderiv ℂ ((fun v : Fin (n+1) → ℂ => (v i)⁻¹ • v) ∘ g) p) := by
  have df := norm_diff dg hi
  have near : projPt ∘ g =ᶠ[𝓝 p] projPt ∘ ((fun v : Fin (n+1) → ℂ => (v i)⁻¹ • v) ∘ g) := by
    filter_upwards [(differentiableAt_pi.mp dg i).continuousAt.eventually_ne hi] with y hy
    exact (normalized_proj hy).symm
  have eq := (((proj_diff (normalize_nonzero hi)).hasFDerivAt.comp p
    (df.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq near).fderiv
  rw [eq] at inj
  intro x y h
  exact inj (congrArg (fderiv ℝ projPt ((fun v : Fin (n+1) → ℂ => (v i)⁻¹ • v) (g p))) h)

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
end

section
variable {m n d h r : ℕ} {X : Set (HSpace n)} {Z : Set (HSpace m)}
  {F : C(HSpace m,HSpace n)}

/-- Normalize a local homogeneous tuple and compare it with the
normalized lift of the target chart. The latter is immersive, so its
continuous transition map is complex differentiable. -/
lemma tangent (hx : SmoothProj n d X) (maps : MapsTo F Z X)
    (regular : (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Z →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
        ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Z →
          (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
          projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w))) (df : ContDiff ℝ ∞ F) :
    (∀ (V : Set (HChartSpace h)) g, HolLiftInto Z V g → ∀ y ∈ V,
      ∃ (W : Set (HChartSpace d)), ∃ p u, HolLiftInto X W p ∧ u ∈ W ∧ F (projPt (g y)) = projPt (p u) ∧
        ∀ v : HChartSpace h, ∃ w : HChartSpace d, ∀ z : ℂ,
          fderiv ℝ F (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
            fderiv ℝ (fun t => projPt (p t)) u (z • w)) := by
  intro V g hg y hy
  let a : HChartSpace h → HSpace m := projPt ∘ g
  let b : HChartSpace h → HSpace n := F ∘ a
  have zy := hg.2.2 y hy
  have dg := (hg.2.1 y hy).differentiableAt (hg.1.mem_nhds hy)
  have da : DifferentiableAt ℝ a y :=
    (proj_diff zy.1).comp y (dg.restrictScalars ℝ)
  have db : DifferentiableAt ℝ b y :=
    (df.differentiable (by simp) _).comp y da
  obtain ⟨_,P,_,nP,hP⟩ := regular (g y) zy.1 zy.2
  let B := (fun z : Fin (m+1) → ℂ => fun i => MvPolynomial.eval z (P i)) ∘ g
  have dB : DifferentiableAt ℂ B y := ((tuple P).differentiable (by simp) _).comp y dg
  obtain ⟨W,D,p,l,hp,od,bd,im,cl,r,iw⟩ := hx.2.2 (b y) (maps zy.2)
  have pair (x : HSpace n) (hx : x ∈ X ∩ D) : l x ∈ W ∧ projPt (p (l x)) = x := by
    rw [← im] at hx
    obtain ⟨a,ha,rfl⟩ := hx
    rw [r a ha]
    exact ⟨ha,rfl⟩
  have hw : b y ∈ X ∩ D := ⟨maps zy.2,bd⟩
  let u := l ∘ b
  have nbh : ∀ᶠ t in 𝓝 y, b t ∈ X ∩ D ∧ projPt (B t) = b t := by
    filter_upwards [hg.1.mem_nhds hy, db.continuousAt.preimage_mem_nhds (od.mem_nhds bd),
      dB.continuousAt.eventually_ne nP] with t ht ht' hn
    have e := hg.2.2 t ht
    exact ⟨⟨maps e.2,ht'⟩,hP _ e.1 e.2 hn⟩
  have cu : ContinuousAt u y := by
    have tend : Tendsto b (𝓝 y) (𝓝[X ∩ D] (b y)) :=
      tendsto_nhdsWithin_iff.mpr ⟨db.continuousAt.tendsto,nbh.mono fun _ h => h.1⟩
    exact Tendsto.comp (cl _ hw) tend
  have hu : u y ∈ W := (pair _ hw).1
  have e : b =ᶠ[𝓝 y] (projPt ∘ p) ∘ u := by
    filter_upwards [nbh] with t ht
    exact (pair _ ht.1).2.symm
  obtain ⟨i,hi⟩ : ∃ i, B y i ≠ 0 := by
    by_contra! he
    exact nP (funext he)
  have hj := same_coord hi (nbh.self_of_nhds.2.trans e.self_of_nhds)
  have dp := (hp.2.1 _ hu).differentiableAt (hp.1.mem_nhds hu)
  have inj := iw _ hu
  have du : DifferentiableAt ℂ u y := by
    refine diff_lift cu (norm_diff dp hj) (norm_diff dB hi) (norm_immersion dp hj inj) ?_
    filter_upwards [nbh,e,(differentiableAt_pi.mp dB i).continuousAt.eventually_ne hi]
      with t ht et it
    exact (normalized_eq it (ht.2.trans et)).symm
  refine ⟨W,p,u y,hp,hu,e.self_of_nhds,?_⟩
  intro v
  refine ⟨fderiv ℂ u y v,fun z => ?_⟩
  have left := ((df.differentiable (by simp) (a y)).hasFDerivAt.comp y da.hasFDerivAt)
  have right := ((proj_diff (hp.2.2 _ hu).1).comp (u y) (dp.restrictScalars ℝ)).hasFDerivAt
  have eq := left.unique ((right.comp y (du.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq e)
  change _ = fderiv ℝ (projPt ∘ p) (u y) (z • fderiv ℂ u y v)
  rw [← map_smul]
  exact DFunLike.congr_fun eq (z • v)


lemma change_model {G : C(HSpace m,HSpace n)} (equal : EqOn G F Z)
    (regular : (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Z →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
        ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Z →
          (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
          projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w))) : (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Z →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
        ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Z →
          (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
          projPt (fun i => MvPolynomial.eval w (P i)) = G (projPt w)) := by
  intro z nz hz
  obtain ⟨e,P,hom,v,eq⟩ := regular z nz hz
  exact ⟨e,P,hom,v,fun t a b c => (eq t a b c).trans (equal b).symm⟩

lemma push_equal {G : C(HSpace m,HSpace n)} (equal : EqOn G F Z)
    {u : Chain r (HSpace m)} (hu : ChainIn Z u) :
    Finsupp.mapDomain (fun s : Simplex r (HSpace m) => G.comp s) u =
    Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) u := by
  apply Finsupp.mapDomain_congr
  intro s hs
  exact ContinuousMap.ext fun t => equal (hu _ (Finsupp.mem_support_iff.mp hs) t)

end

section

variable {q : ℕ}
variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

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

theorem back_smooth [FiniteDimensional ℝ E] {f : E → D} (df : ContDiff ℝ ∞ f)
    {a : AmbientForm D q} (h : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (fun x => (a (f x)).compContinuousLinearMap (fderiv ℝ f x)) := by
  apply from_evaluations
  intro v
  have d : ContDiff ℝ ∞ (fderiv ℝ f) := df.fderiv_right (by simp)
  exact eval_smooth (v := fun x i => fderiv ℝ f x (v i)) (h.comp df)
    (fun i => d.clm_apply contDiff_const)


end

section

theorem closed_domain (n : ℕ) : IsClosed (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  have h : OMA.S_wp_hodge_conjecture.stdSimplex n = (⋂ j : Fin n, {u : Param n | 0 ≤ u j}) ∩
      {u : Param n | ∑ j, u j ≤ 1} := by
    ext u
    simp [OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [h]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const)

theorem compact_domain (n : ℕ) : IsCompact (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  apply (show IsCompact (Icc (0 : Param n) 1) from isCompact_Icc).of_isClosed_subset (closed_domain n)
  intro u hu
  refine ⟨hu.1, fun j => ?_⟩
  exact (Finset.single_le_sum (fun i _ => hu.1 i) (Finset.mem_univ j)).trans hu.2


variable {n : ℕ}

lemma convex_domain : Convex ℝ (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simpa using hab.le)

lemma inside_ae : ∀ᵐ x ∂volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex n), x ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  rw [ae_restrict_iff' (closed_domain _).measurableSet]
  have hf : ∀ᵐ x : Param n, x ∉ frontier (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
    rw [ae_iff]
    simpa using (convex_domain (n := n)).addHaar_frontier volume
  exact hf.mono fun x h hx => by
    by_contra hn
    exact h ⟨subset_closure hx,hn⟩


lemma period_formula {N : ℕ} (η : AmbientForm (HSpace N) n) (s : Simplex n (HSpace N))
    (g : Param n → HSpace N) (hg : ContDiff ℝ ∞ g)
    (he : ∀ t : BarySimplex n, g (fun i => t.val i.succ) = s t) :
    simplexPeriod η s = ∫ x in OMA.S_wp_hodge_conjecture.stdSimplex n,
      η (g x) (fun i => fderiv ℝ g x (Pi.single i (1:ℝ))) := by
  have hs : IsSmoothSimplex s := ⟨g,contDiff_infty.mp hg,he⟩
  have same : EqOn (simplexExtension s) g (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
    intro u hu
    let t : BarySimplex n :=
      ⟨Fin.cons (1 - ∑ i, u i) u, fun i => Fin.cases (sub_nonneg.mpr hu.2)
        (fun i => hu.1 i) i, by
          simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          exact sub_add_cancel _ _⟩
    have e : (fun i => t.val i.succ) = u := by
      funext i
      exact Fin.cons_succ (α := fun _ : Fin (n+1) => ℝ) (1 - ∑ b, u b) u i
    rw [simplexExtension, dif_pos hs]
    simpa only [e] using (hs.choose_spec.2 t).trans (he t).symm
  apply integral_congr_ae
  filter_upwards [inside_ae (n := n)] with x hx
  have germ : simplexExtension s =ᶠ[𝓝 x] g :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hx) fun _ h => same (interior_subset h)
  simp only [germ.eq_of_nhds,germ.fderiv_eq]

end

section
variable {n N q : ℕ} {c : Chain q (HSpace n)}

lemma smooth_push {F : C(HSpace n,HSpace N)} (d : ContDiff ℝ ∞ F)
    (hs : IsSmoothChain c) :
    IsSmoothChain (Finsupp.mapDomain (fun s : Simplex q (HSpace n) => F.comp s) c) := by
  classical
  intro s h
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr h))
  obtain ⟨g,dg,e⟩ := hs u (Finsupp.mem_support_iff.mp hu)
  exact ⟨F ∘ g,contDiff_infty.mp (d.comp (contDiff_infty.mpr dg)),fun t => congrArg F (e t)⟩

theorem simplex_push {F : C(HSpace n,HSpace N)} (d : ContDiff ℝ ∞ F)
    {s : Simplex q (HSpace n)} (hs : IsSmoothSimplex s) (a : AmbientForm (HSpace N) q) :
    simplexPeriod a (F.comp s) = simplexPeriod (fun x => (a (F x)).compContinuousLinearMap (fderiv ℝ F x)) s := by
  obtain ⟨g,h,e⟩ := hs
  have dg := contDiff_infty.mpr h
  rw [period_formula a (F.comp s) (F ∘ g) (d.comp dg) (fun t => congrArg F (e t)),
    period_formula _ _ _ dg e]
  apply integral_congr_ae
  filter_upwards with t
  rw [fderiv_comp _ (d.differentiable (by simp) _) (dg.differentiable (by simp) _)]
  rfl

theorem period_push {F : C(HSpace n,HSpace N)} (d : ContDiff ℝ ∞ F)
    (hs : IsSmoothChain c) (a : AmbientForm (HSpace N) q) :
    period a (Finsupp.mapDomain (fun s : Simplex q (HSpace n) => F.comp s) c) =
      period (fun x => (a (F x)).compContinuousLinearMap (fderiv ℝ F x)) c := by
  unfold period
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul])]
  unfold Finsupp.sum
  apply Finset.sum_congr rfl
  intro s m
  dsimp only
  rw [simplex_push d (hs s (Finsupp.mem_support_iff.mp m))]

end

section
variable {m n h d k : ℕ} {X : Set (HSpace n)} {Z : Set (HSpace m)}
  {F : C(HSpace m,HSpace n)}

lemma pull_type (df : ContDiff ℝ ∞ F)
    (tangent : (∀ (V : Set (HChartSpace h)) g, HolLiftInto Z V g → ∀ y ∈ V,
      ∃ (W : Set (HChartSpace d)), ∃ p u, HolLiftInto X W p ∧ u ∈ W ∧ F (projPt (g y)) = projPt (p u) ∧
        ∀ v : HChartSpace h, ∃ w : HChartSpace d, ∀ z : ℂ,
          fderiv ℝ F (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
            fderiv ℝ (fun t => projPt (p t)) u (z • w)))
    {p q : ℕ} {α : AmbientForm (HSpace n) (2*k)}
    (ds : ContDiff ℝ ∞ α) (pure : (∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ y ∈ V,
      let f := fun t => projPt (g t)
      let D := fderiv ℝ f y
      (∀ v : Fin (2*k+1) → HChartSpace d, extDeriv α (f y) (fun j => D (v j)) = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace d,
        α (f y) (fun j => D (z • v j)) =
          (z ^ p * (star z) ^ q) * α (f y) (fun j => D (v j)))) :
    (∀ (V : Set (HChartSpace h)) g, HolLiftInto Z V g → ∀ y ∈ V,
      let f := fun t => projPt (g t)
      let D := fderiv ℝ f y
      (∀ v : Fin (2*k+1) → HChartSpace h, extDeriv (fun x => (α (F x)).compContinuousLinearMap (fderiv ℝ F x)) (f y) (fun j => D (v j)) = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace h,
        (fun x => (α (F x)).compContinuousLinearMap (fderiv ℝ F x)) (f y) (fun j => D (z • v j)) =
          (z ^ p * (star z) ^ q) * (fun x => (α (F x)).compContinuousLinearMap (fderiv ℝ F x)) (f y) (fun j => D (v j))) := by
  intro V g hg y hy
  obtain ⟨W,l,u,hl,hu,e,all⟩ := tangent V g hg y hy
  obtain ⟨closed,weight⟩ := pure W l hl u hu
  choose w hw using all
  have base (v) : fderiv ℝ F (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y v) =
      fderiv ℝ (fun t => projPt (l t)) u (w v) := by
    simpa only [one_smul] using hw v 1
  constructor
  · intro v
    rw [extDeriv_pullback (ds.differentiable (by simp) _) df.contDiffAt (by simp; decide)]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,Function.comp_def,base,e]
    exact closed (fun i => w (v i))
  · intro z norm v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,Function.comp_def,hw,base,e]
    exact weight z norm (fun i => w (v i))

lemma pull_off (df : ContDiff ℝ ∞ F)
    (tangent : (∀ (V : Set (HChartSpace h)) g, HolLiftInto Z V g → ∀ y ∈ V,
      ∃ (W : Set (HChartSpace d)), ∃ p u, HolLiftInto X W p ∧ u ∈ W ∧ F (projPt (g y)) = projPt (p u) ∧
        ∀ v : HChartSpace h, ∃ w : HChartSpace d, ∀ z : ℂ,
          fderiv ℝ F (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
            fderiv ℝ (fun t => projPt (p t)) u (z • w)))
    {α : AmbientForm (HSpace n) (2*k)} (ht : OffDiagonalTest X d k α) :
    OffDiagonalTest Z h k (fun x => (α (F x)).compContinuousLinearMap (fderiv ℝ F x)) := by
  obtain ⟨c,p,q,total,ne,pure⟩ := ht
  have ds := contDiff_infty.mpr c
  exact ⟨contDiff_infty.mp (back_smooth df ds),p,q,total,ne,pull_type df tangent ds pure⟩

end

section
variable {n q : ℕ}

lemma integrable_simplex {α : AmbientForm (HSpace n) q}
    (d : ContDiff ℝ ∞ α) (s : Simplex q (HSpace n)) :
    IntegrableOn (fun x => α (simplexExtension s x)
      (fun i => fderiv ℝ (simplexExtension s) x (Pi.single i (1:ℝ))))
      (OMA.S_wp_hodge_conjecture.stdSimplex q) := by
  have dg : ContDiff ℝ ∞ (simplexExtension s) := by
    unfold simplexExtension
    split_ifs with hs
    · exact contDiff_infty.mpr hs.choose_spec.1
    · exact contDiff_const
  have h := back_smooth dg d
  exact ((ContinuousAlternatingMap.apply ℝ (Param q) ℂ
    (fun i => Pi.single i (1:ℝ))).continuous.comp h.continuous).continuousOn.integrableOn_compact
      (compact_domain q)

lemma period_add {α β : AmbientForm (HSpace n) q}
    (a : ContDiff ℝ ∞ α) (b : ContDiff ℝ ∞ β) (c : Chain q (HSpace n)) :
    period (α + β) c = period α c + period β c := by
  have eq (s : Simplex q (HSpace n)) :
      simplexPeriod (α + β) s = simplexPeriod α s + simplexPeriod β s := by
    exact integral_add (integrable_simplex a s) (integrable_simplex b s)
  simp only [period,Finsupp.sum,eq,mul_add,Finset.sum_add_distrib]

lemma period_scale (r : ℚ) (α : AmbientForm (HSpace n) q) (c : Chain q (HSpace n)) :
    period ((r:ℝ) • α) c = (r:ℂ) * period α c := by
  have eq (s : Simplex q (HSpace n)) :
      simplexPeriod ((r:ℝ) • α) s = (r:ℂ) * simplexPeriod α s := by
    unfold simplexPeriod
    simp only [Pi.smul_apply,ContinuousAlternatingMap.smul_apply,Complex.real_smul,Complex.ofReal_ratCast]
    exact integral_const_mul _ _
  simp only [period,Finsupp.sum,eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  exact mul_left_comm _ _ _

lemma period_zero (c : Chain q (HSpace n)) :
    period (0 : AmbientForm (HSpace n) q) c = 0 := by
  simp [period,Finsupp.sum,simplexPeriod]

end

lemma rational_submodule {n d k : ℕ} (X : Set (HSpace n)) :
    ∃ W : Submodule ℚ (Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ),
      ∀ L, L ∈ W ↔ ((∀ b, ChainIn X b → L (boundary (2*k) b) = 0) ∧
    ∃ α : AmbientForm (HSpace n) (2*k), (∀ l : ℕ, ContDiff ℝ l α) ∧
    (∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ y ∈ V,
      let f := fun t => projPt (g t)
      let D := fderiv ℝ f y
      (∀ v : Fin (2*k+1) → HChartSpace d, extDeriv α (f y) (fun j => D (v j)) = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace d,
        α (f y) (fun j => D (z • v j)) =
          (z ^ k * (star z) ^ k) * α (f y) (fun j => D (v j))) ∧
    ∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
      (L u : ℂ) = period α u) := by
  let B := {L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ | ((∀ b, ChainIn X b → L (boundary (2*k) b) = 0) ∧
    ∃ α : AmbientForm (HSpace n) (2*k), (∀ l : ℕ, ContDiff ℝ l α) ∧
    (∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ y ∈ V,
      let f := fun t => projPt (g t)
      let D := fderiv ℝ f y
      (∀ v : Fin (2*k+1) → HChartSpace d, extDeriv α (f y) (fun j => D (v j)) = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace d,
        α (f y) (fun j => D (z • v j)) =
          (z ^ k * (star z) ^ k) * α (f y) (fun j => D (v j))) ∧
    ∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
      (L u : ℂ) = period α u)}
  have zero : 0 ∈ B := by
    refine ⟨fun _ _ => rfl,0,fun _ => contDiff_const,?_,?_⟩
    · intro V g hg y hy
      constructor
      · intro v
        have e := extDeriv_smul (0:ℝ) (0 : AmbientForm (HSpace n) (2*k)) (x:=projPt (g y))
        simp only [zero_smul] at e
        rw [e]
        rfl
      · intro z _ v
        simp
    · intro u _ _ _
      simp [period_zero]
  have add : ∀ {L M}, L ∈ B → M ∈ B → L + M ∈ B := by
    rintro L M ⟨cl,α,a,t,r⟩ ⟨cm,β,b,s,q⟩
    refine ⟨fun f hf => by rw [LinearMap.add_apply,cl f hf,cm f hf,zero_add],
      α+β,fun l => (a l).add (b l),?_,?_⟩
    · intro V g hg y hy
      obtain ⟨ct,wt⟩ := t V g hg y hy
      obtain ⟨cs,ws⟩ := s V g hg y hy
      constructor
      · intro v
        rw [extDeriv_add ((a 1).differentiable one_ne_zero _)
          ((b 1).differentiable one_ne_zero _)]
        exact (congrArg₂ (· + ·) (ct v) (cs v)).trans (zero_add _)
      · intro z hz v
        simp only [Pi.add_apply,ContinuousAlternatingMap.add_apply,wt z hz v,ws z hz v,mul_add]
    · intro u hu su zu
      rw [LinearMap.add_apply,Rat.cast_add,r u hu su zu,q u hu su zu,
        period_add (contDiff_infty.mpr a) (contDiff_infty.mpr b)]
  have scale : ∀ (r : ℚ) {L}, L ∈ B → r • L ∈ B := by
    rintro r L ⟨cl,α,a,t,e⟩
    refine ⟨fun f hf => by rw [LinearMap.smul_apply,cl f hf,smul_zero],
      (r:ℝ) • α,fun l => (a l).const_smul (r:ℝ),?_,?_⟩
    · intro V g hg y hy
      obtain ⟨ct,wt⟩ := t V g hg y hy
      constructor
      · intro v
        rw [extDeriv_smul]
        exact (congrArg ((r:ℝ) • ·) (ct v)).trans (smul_zero _)
      · intro z hz v
        simp only [Pi.smul_apply,ContinuousAlternatingMap.smul_apply,wt z hz v,
          Complex.real_smul]
        exact mul_left_comm _ _ _
    · intro u hu su zu
      rw [LinearMap.smul_apply,smul_eq_mul,Rat.cast_mul,e u hu su zu,period_scale]
  exact ⟨{carrier := B,zero_mem' := zero,add_mem' := add,smul_mem' := scale},fun _ => Iff.rfl⟩


/-- Convert pointwise rational separation into one rational functional
agreeing with the given functional on the whole finite space. -/
lemma interpolate {C : Type} [AddCommGroup C] [Module ℚ C]
    (V : Submodule ℚ C) [FiniteDimensional ℚ V]
    (W : Submodule ℚ (C →ₗ[ℚ] ℚ)) (L : C →ₗ[ℚ] ℚ)
    (separate : ∀ x ∈ V, L x ≠ 0 → ∃ M ∈ W, M x ≠ 0) :
    ∃ M ∈ W, ∀ x ∈ V, L x = M x := by
  let R : (C →ₗ[ℚ] ℚ) →ₗ[ℚ] Module.Dual ℚ V :=
    { toFun := fun f => f.comp V.subtype
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  suffices hit : R L ∈ W.map R by
    obtain ⟨M,m,e⟩ := hit
    exact ⟨M,m,fun x hx => (DFunLike.congr_fun e (⟨x,hx⟩ : V)).symm⟩
  by_contra bad
  obtain ⟨f,ne,kill⟩ := Submodule.exists_le_ker_of_notMem bad
  obtain ⟨x,rfl⟩ := (Module.evalEquiv ℚ V).surjective f
  obtain ⟨M,m,nz⟩ := separate x x.property ne
  exact nz (kill ⟨M,m,rfl⟩)

lemma finite_section {C V : Type} [AddCommGroup C] [Module ℚ C]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (D B : Submodule ℚ C) (T : V →ₗ[ℚ] C)
    (rep : ∀ u ∈ D, ∃ v, u - T v ∈ B) :
    ∃ W : Submodule ℚ C, FiniteDimensional ℚ W ∧ W ≤ D ∧
      ∀ u ∈ D, ∃ w ∈ W, u - w ∈ B := by
  let A := B.mkQ.comp D.subtype
  let S := B.mkQ.comp T
  have sub : LinearMap.range A ≤ LinearMap.range S := by
    rintro _ ⟨d,rfl⟩
    obtain ⟨v,hv⟩ := rep d d.property
    have eq : B.mkQ (d.val - T v) = 0 := (Submodule.Quotient.mk_eq_zero B).mpr hv
    rw [map_sub,sub_eq_zero] at eq
    exact ⟨v,eq.symm⟩
  have fd : FiniteDimensional ℚ (LinearMap.range A) :=
    .of_injective (Submodule.inclusion sub) (Submodule.inclusion_injective sub)
  obtain ⟨f,hf⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  let R := D.subtype.comp f
  refine ⟨LinearMap.range R, inferInstance,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact (f x).property
  · intro u hu
    let y := A.rangeRestrict (⟨u,hu⟩ : D)
    refine ⟨R y,⟨y,rfl⟩,?_⟩
    apply (Submodule.Quotient.mk_eq_zero B).mp
    change B.mkQ (u - R y) = 0
    rw [map_sub,sub_eq_zero]
    have e : A.rangeRestrict (f y) = y := DFunLike.congr_fun hf y
    exact (congrArg Subtype.val e).symm

lemma diagonal_space {n d k : ℕ} (X : Set (HSpace n)) :
    ∃ D : Submodule ℚ (Chain (2*k) (HSpace n)), ∀ u, u ∈ D ↔
      ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u ∧
      ∀ η, OffDiagonalTest X d k η → period η u = 0 := by
  let R := {u : Chain (2*k) (HSpace n) | ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u ∧
    ∀ η, OffDiagonalTest X d k η → period η u = 0}
  let P := fun (η : AmbientForm (HSpace n) (2*k)) =>
    Finsupp.linearCombination ℚ (simplexPeriod η)
  have val (η) (c) : period η c = P η c := by
    simp only [P,Finsupp.linearCombination_apply,period,Rat.smul_def]
  have zero : 0 ∈ R := by
    exact ⟨chainIn_zero' _,fun _ h => False.elim (h rfl),isCycle_zero',
      fun η _ => by rw [val,map_zero]⟩
  have add : ∀ {u v}, u ∈ R → v ∈ R → u + v ∈ R := by
    rintro u v ⟨a,b,c,e⟩ ⟨f,g,h,i⟩
    refine ⟨chainIn_add a f,?_,add_cycles c h,?_⟩
    · intro s hs
      by_cases x : u s = 0
      · apply g s
        intro y
        exact hs (by rw [Finsupp.add_apply,x,y,add_zero])
      exact b s x
    · intro η ho
      rw [val,map_add,← val,← val,e η ho,i η ho,zero_add]
  have scale : ∀ (q : ℚ) {u}, u ∈ R → q • u ∈ R := by
    rintro q u ⟨a,b,c,e⟩
    refine ⟨scale_in q a,?_,scale_cycle q c,?_⟩
    · intro s hs
      exact b s (fun z => hs (by rw [Finsupp.smul_apply,z,smul_zero]))
    · intro η ho
      rw [val,map_smul,← val,e η ho,smul_zero]
  exact ⟨{carrier := R,zero_mem' := zero,add_mem' := add,smul_mem' := scale},fun _ => Iff.rfl⟩

/-- Select finite diagonal representatives in the subspace of
homology carried on Y. The list A consists only of ordinary evaluations. -/
lemma finite_supported {n d k r : ℕ} {X Y : Set (HSpace n)}
    (A : Fin r → Chain (2*k) (HSpace n))
    (test : ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
        (∀ b, ChainIn X b → L (boundary (2*k) b) = 0) →
        (∀ i, L (A i) = 0) → ∀ a, ChainIn Y a → IsCycle a → L a = 0) :
    ∃ V : Submodule ℚ (Chain (2*k) (HSpace n)), FiniteDimensional ℚ V ∧
      (∀ v ∈ V, ChainIn X v ∧ IsSmoothChain v ∧ IsCycle v ∧
        ∀ η, OffDiagonalTest X d k η → period η v = 0) ∧
      ∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
      (∀ η, OffDiagonalTest X d k η → period η u = 0) →
      (∃ a, ChainIn Y a ∧ IsCycle a ∧ ∃ b, ChainIn X b ∧ boundary (2*k) b = u-a) →
        ∃ v ∈ V, ∃ b, ChainIn X b ∧ boundary (2*k) b = u - v := by
  let T := Finsupp.linearCombination ℚ A
  let B : Submodule ℚ (Chain (2*k) (HSpace n)) :=
    { carrier := {v | ∃ b, ChainIn X b ∧ boundary (2*k) b = v}
      zero_mem' := ⟨0,chainIn_zero' _,map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
        exact ⟨a+b,chainIn_add ha hb,map_add _ _ _⟩
      smul_mem' := by
        rintro q _ ⟨a,ha,rfl⟩
        exact ⟨q • a,scale_in q ha,map_smul _ _ _⟩ }
  let U := B ⊔ LinearMap.range T
  have inU (a) (ha : ChainIn Y a) (za : IsCycle a) : a ∈ U := by
    by_contra miss
    obtain ⟨M,nz,kill⟩ := Submodule.exists_le_ker_of_notMem miss
    apply nz
    apply test M _ _ a ha za
    · intro b hb
      exact kill (Submodule.mem_sup_left (show boundary (2*k) b ∈ B from ⟨b,hb,rfl⟩))
    · intro i
      have e : A i ∈ LinearMap.range T :=
        ⟨Finsupp.single i (1:ℚ),by simp [T]⟩
      exact kill (Submodule.mem_sup_right e)
  obtain ⟨D,desc⟩ := diagonal_space (d:=d) (k:=k) X
  have rep (u) (hu : u ∈ D ⊓ U) : ∃ v, u-T v ∈ B := by
    obtain ⟨x,hx,_,⟨v,rfl⟩,eq⟩ := Submodule.mem_sup.mp hu.2
    exact ⟨v,by rwa [← eq,add_sub_cancel_right]⟩
  obtain ⟨V,fd,sub,sectionRep⟩ := finite_section (D ⊓ U) B T rep
  refine ⟨V,fd,fun v hv => (desc v).mp (sub hv).1,?_⟩
  rintro u h s z p ⟨a,ha,za,b,hb,eb⟩
  have e : u-a ∈ B := ⟨b,hb,eb⟩
  have uh := U.add_mem (Submodule.mem_sup_left e) (inU a ha za)
  rw [sub_add_cancel] at uh
  exact sectionRep u ⟨(desc u).mpr ⟨h,s,z,p⟩,uh⟩

/-- Interpolate only on diagonal classes carried by Y. The pure
cochain must agree with L even on the as yet unknown output cycle. -/
lemma agree (dual : H2)
    {n d k r : ℕ} {X Y : Set (HSpace n)} (hX : SmoothProj n d X)
    (lo : 2 ≤ k) (hi : k+3 ≤ d)
    (A : Fin r → Chain (2*k) (HSpace n))
    (test : ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
        (∀ b, ChainIn X b → L (boundary (2*k) b) = 0) →
        (∀ i, L (A i) = 0) → ∀ a, ChainIn Y a → IsCycle a → L a = 0)
    (L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ) (closed : ∀ b, ChainIn X b → L (boundary (2*k) b) = 0) :
    ∃ M : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, ((∀ b, ChainIn X b → M (boundary (2*k) b) = 0) ∧
    ∃ α : AmbientForm (HSpace n) (2*k), (∀ l : ℕ, ContDiff ℝ l α) ∧
    (∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ y ∈ V,
      let f := fun t => projPt (g t)
      let D := fderiv ℝ f y
      (∀ v : Fin (2*k+1) → HChartSpace d, extDeriv α (f y) (fun j => D (v j)) = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace d,
        α (f y) (fun j => D (z • v j)) =
          (z ^ k * (star z) ^ k) * α (f y) (fun j => D (v j))) ∧
    ∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
      (M u : ℂ) = period α u) ∧
      ∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
        (∀ η, OffDiagonalTest X d k η → period η u = 0) →
        (∃ a, ChainIn Y a ∧ IsCycle a ∧ ∃ b, ChainIn X b ∧ boundary (2*k) b = u-a) →
          L u = M u := by
  obtain ⟨V,fd,inV,rep⟩ := finite_supported (d:=d) A test
  let _ : FiniteDimensional ℚ V := fd
  obtain ⟨W,desc⟩ := rational_submodule (d:=d) (k:=k) X
  have sep (x) (hx : x ∈ V) (ne : L x ≠ 0) : ∃ M ∈ W, M x ≠ 0 := by
    obtain ⟨inside,smooth,cyc,diag⟩ := inV x hx
    have nb : ¬ ∃ b, ChainIn X b ∧ boundary (2*k) b = x := by
      rintro ⟨b,hb,rfl⟩
      exact ne (closed b hb)
    obtain ⟨M,hM,nz⟩ := dual n d X hX k lo hi x inside smooth cyc diag nb
    exact ⟨M,(desc M).mpr hM,nz⟩
  obtain ⟨M,hM,ag⟩ := interpolate V W L sep
  have p := (desc M).mp hM
  refine ⟨M,p,?_⟩
  intro u hu su zu pu yu
  obtain ⟨v,hv,b,hb,eb⟩ := rep u hu su zu pu yu
  have a := closed b hb
  have c := p.1 b hb
  rw [eb,map_sub,sub_eq_zero] at a c
  exact a.trans ((ag v hv).trans c.symm)

/-- Start with the prescribed support, test a single pure cochain on
its finite ordinary list, then recover a diagonal cycle on one source. -/
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R2_H3_R2.H2 := by
  rintro ordinary dual reverse n d X hX k j lo mid hi c hc sc zc pc Y sub dim rep L closed nz
  obtain ⟨r,A,realize,test⟩ := ordinary n d X hX k (j+1) (by omega) mid hi Y sub dim
  obtain ⟨M,⟨closedM,α,sα,tα,rα⟩,ag⟩ := agree dual hX (by omega) (by omega) A test L closed
  have found : ∃ i, M (A i) ≠ 0 := by
    by_contra! miss
    apply nz
    rw [ag c hc sc zc pc rep]
    obtain ⟨a,ha,za,b,hb,eb⟩ := rep
    have eq := closedM b hb
    rw [eb,map_sub,test M closedM miss a ha za,sub_zero] at eq
    exact eq
  obtain ⟨i,non⟩ := found
  obtain ⟨m,Z,F₀,hZ,maps,reg,t,ht,st,zt,et⟩ := realize i
  obtain ⟨F,df,ef⟩ := ambient hZ reg
  have mapsG : MapsTo F Z Y := by
    intro x hx
    rw [ef hx]
    exact maps hx
  have tg := tangent (h:=j+1) hX (mapsG.mono_right sub) (change_model ef reg) df
  have ds := contDiff_infty.mpr sα
  let T := Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (2*k) (HSpace m) => F.comp s)
  let N := M.comp T
  have inX {r : ℕ} (v : Chain r (HSpace m)) (hv : ChainIn Z v) :
      ChainIn X (Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) v) :=
    chainIn_mono (mapsG.image_subset.trans sub) (push_in F hv)
  have closedN (b) (hb : ChainIn Z b) : N (boundary (2*k) b) = 0 := by
    change M (Finsupp.mapDomain (fun s : Simplex (2*k) (HSpace m) => F.comp s)
      (boundary (2*k) b)) = 0
    rw [← push_boundary]
    exact closedM _ (inX b hb)
  have valN (v : Chain (2*k) (HSpace m)) (hv : ChainIn Z v)
      (sv : IsSmoothChain v) (zv : IsCycle v) :
      (N v : ℂ) = period (fun x => (α (F x)).compContinuousLinearMap (fderiv ℝ F x)) v :=
    (rα _ (inX v hv) (smooth_push df sv) (push_cycle F zv)).trans (period_push df sv α)
  have ne : N t ≠ 0 := by
    rw [et,← push_equal ef ht] at non
    exact non
  obtain ⟨w,hw,sw,zw,pw,nw⟩ := reverse m (j+1) Z hZ k (by omega) hi N
    ⟨closedN,_,contDiff_infty.mp (back_smooth df ds),pull_type df tg ds tα,valN⟩
    ⟨t,ht,st,zt,ne⟩
  have diag : ∀ η, OffDiagonalTest X d k η → period η (T w) = 0 := by
    intro η hη
    exact (period_push df sw η).trans (pw _ (pull_off df tg hη))
  refine ⟨m,Z,F₀,hZ,maps,reg,w,hw,sw,zw,pw,?_⟩
  rw [← push_equal ef hw]
  change L (T w) ≠ 0
  have supp : ChainIn Y (T w) := chainIn_mono mapsG.image_subset (push_in F hw)
  rw [ag (T w) (inX w hw) (smooth_push df sw) (push_cycle F zw) diag
    ⟨T w,supp,push_cycle F zw,0,chainIn_zero' _,by rw [map_zero,sub_self]⟩]
  exact nw

end OMA.R_wp_hodge_conjecture_R2_H3_R2_H2_R1
end
