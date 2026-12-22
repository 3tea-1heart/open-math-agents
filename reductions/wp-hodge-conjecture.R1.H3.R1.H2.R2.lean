import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Upper-range support via finite rounded samples

Credit: @William7743. Original statement by @Hennyrick. R1 by @AnilAlapati.
The parent R1.H3.R1 is by @jimmyvosika.

This is a conditional reduction. H1 is open. The degree parameter is fixed
before all scales, finite nets, rounding maps, cycles and rational tests.
At each scale one subset of a prescribed net must work simultaneously for
every diagonal class. It need only make finitely many complex Gram
determinants small. The second test, in the rational ordered tuple complex
of the net, is a finite system of linear conditions for each rounded chain.
H2 is a relative topological comparison on projective pairs.

Choose nets at arbitrarily fine scales and pass to one common ultrafilter.
Continuity transfers all sampled determinant inequalities to exact
equalities on the cluster set, including tuples with repeated entries.
The determinants are Gram determinants of ordered tensor powers.
Linearisation gives dependence of homogeneous evaluations, so an explicit
interpolation grid bounds the dimension of the homogeneous closure in X.
The uniform neighbourhood in H2 rules out any class missed by that closure.

Unlike my R1.H3.R1.H2.R1, this uses no individual polynomial weights
and no tuple filling data. The affine primitive reduction used exact
pointwise rank and unrestricted sample points. I reuse its interpolation
and compactness arguments.
-- Source: https://github.com/William7743/open-math-agents/blob/0ddf39169638c177791f3f4c29ea09d959610076/reductions/wp-hodge-conjecture.R1.H3.R2.H1.R1.lean
Compactness adapts work of @tharunekam.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546
Related background on ordered cochains appears at https://arxiv.org/abs/2112.14181.
-/

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators ComplexConjugate
namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2
/-- One bounded tensor degree and a simultaneous test on arbitrarily fine finite nets. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ k : ℕ, d ≤ 2*k → k+2 ≤ d →
    ∃ D : ℕ, 0 < D ∧
      let I := Fin (k+1) → Fin (D+1)
      ∀ r : ℝ, 0 < r → ∃ η : ℝ, 0 < η ∧ η ≤ r/4 ∧
      ∀ T : Finset (HSpace n), (∀ x ∈ T, x ∈ X) →
      ∀ h : HSpace n → HSpace n, (∀ x ∈ X, h x ∈ T ∧ dist (h x) x < η) →
      ∃ S : Finset (HSpace n), S ⊆ T ∧
        (∀ x : I → HSpace n, (∀ i, x i ∈ S) → ∀ j : I → Fin (n+1),
          ‖Matrix.det (Matrix.of fun a b : I =>
            (∑ l, star (x a (l,j a)) * x b (l,j b)) ^ ((k+1)*D))‖ < r) ∧
        ∀ f : (Fin (2*k+1) → HSpace n) → ℚ,
        (∀ v : Fin (2*k+2) → HSpace n, (∀ i, v i ∈ T) →
          (∀ i j, dist (v i) (v j) < r) →
          ∑ i : Fin (2*k+2), (-1:ℚ)^i.val * f (v ∘ i.succAbove) = 0) →
        (∀ v : Fin (2*k+1) → HSpace n, (∀ i, v i ∈ S) →
          (∀ i j, dist (v i) (v j) < r) → f v = 0) →
        ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
          (∀ ω, OffDiagonalTest X d k ω → period ω c = 0) →
          ∀ u, ChainIn X u → IsCycle u →
            (∃ b, ChainIn X b ∧ boundary (2*k) b = c-u) →
            (∀ s, u s ≠ 0 → ∀ a b, dist (s a) (s b) < r/4) →
            (∑ s ∈ u.support, u s * f (fun i => h (s (_root_.stdSimplex.vertex i)))) = 0

/-- A relative ordered cocycle on short tuples detects failure of carriage despite rounding. -/
def H2 : Prop :=
  ∀ (n p : ℕ) (X Y : Set (HSpace n)), ProjAlg n X → Y ⊆ X → ProjAlg n Y →
    ∀ c : Chain p (HSpace n), ChainIn X c → IsCycle c →
      (¬ ∃ a : Chain p (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b, ChainIn X b ∧ boundary p b = c-a) →
      ∃ U, IsOpen U ∧ Y ⊆ U ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ r : ℝ, 0 < r → r < ρ →
      ∀ h : HSpace n → HSpace n, (∀ x ∈ X, h x ∈ X ∧ dist (h x) x < r/4) →
      ∃ f : (Fin (p+1) → HSpace n) → ℚ,
        (∀ v : Fin (p+2) → HSpace n, (∀ i, v i ∈ X) →
          (∀ i j, dist (v i) (v j) < r) →
          ∑ i : Fin (p+2), (-1:ℚ)^i.val * f (v ∘ i.succAbove) = 0) ∧
        (∀ v : Fin (p+1) → HSpace n, (∀ i, v i ∈ X ∩ U) →
          (∀ i j, dist (v i) (v j) < r) → f v = 0) ∧
        ∃ u, ChainIn X u ∧ IsCycle u ∧ (∃ b, ChainIn X b ∧ boundary p b = c-u) ∧
          (∀ s, u s ≠ 0 → ∀ a b, dist (s a) (s b) < r/4) ∧
          (∑ s ∈ u.support, u s * f (fun i => h (s (_root_.stdSimplex.vertex i)))) ≠ 0

namespace PairCompact
open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators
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

end PairCompact

/-- Use a common ultrafilter for the points in every finite tuple.
An empty family of limiting points is allowed. -/
lemma clustered {I E : Type} [Fintype I] [MetricSpace E] {X : Set E}
    (hx : IsCompact X) (S : ℝ → Finset E)
    (sub : ∀ r, 0 < r → ∀ x ∈ S r, x ∈ X) :
    ∃ K : Set E, K ⊆ X ∧
      (∀ U, IsOpen U → K ⊆ U → ∀ ρ : ℝ, 0 < ρ →
        ∃ r : ℝ, 0 < r ∧ r < ρ ∧ ∀ x ∈ S r, x ∈ U) ∧
      ∀ F : (I → E) → ℂ, Continuous F →
        (∀ r : ℝ, 0 < r → ∀ v : I → E, (∀ i, v i ∈ S r) → ‖F v‖ < r) →
        ∀ v : I → E, (∀ i, v i ∈ K) → F v = 0 := by
  classical
  let u := Ultrafilter.of (𝓝[>] (0:ℝ))
  let L : Filter ℝ := ↑u
  have le : L ≤ 𝓝[>] (0:ℝ) := Ultrafilter.of_le _
  have pos : ∀ᶠ r in L, 0 < r := le self_mem_nhdsWithin
  have tiny (a : ℝ) (h : 0 < a) : ∀ᶠ r in L, r < a :=
    (le.trans nhdsWithin_le_nhds) (gt_mem_nhds h)
  let K := {x | x ∈ X ∧ ∀ a : ℝ, 0 < a → ∀ᶠ r in L, ∃ y ∈ S r, dist y x < a}
  refine ⟨K,fun _ h => h.1,?_,?_⟩
  · intro U op contains ρ hρ
    have drop (x : E) : ∃ a : ℝ, 0 < a ∧
        (x ∈ X \ U → ∀ᶠ r in L, ∀ y ∈ S r, a ≤ dist y x) := by
      by_cases h : x ∈ X \ U
      · have out : x ∉ K := fun hk => h.2 (contains hk)
        have no : ¬ (∀ a : ℝ, 0 < a → ∀ᶠ r in L, ∃ y ∈ S r, dist y x < a) :=
          fun e => out ⟨h.1,e⟩
        rw [not_forall] at no
        obtain ⟨a,ha⟩ := no
        obtain ⟨pa,neg⟩ := Classical.not_imp.mp ha
        refine ⟨a,pa,fun _ => ?_⟩
        have h' : ¬ ∃ᶠ r in L, ∃ y ∈ S r, dist y x < a :=
          fun fre => neg (Ultrafilter.frequently_iff_eventually.mp fre)
        filter_upwards [not_frequently.mp h'] with r hr y hy
        exact le_of_not_gt (fun lt => hr ⟨y,hy,lt⟩)
      exact ⟨1,one_pos,fun e => False.elim (h e)⟩
    choose a ha avoid using drop
    obtain ⟨T,tx,cov⟩ := (hx.diff op).elim_nhds_subcover
      (fun x => Metric.ball x (a x)) (fun x _ => Metric.ball_mem_nhds x (ha x))
    have all : ∀ᶠ r in L, ∀ x ∈ T, ∀ y ∈ S r, a x ≤ dist y x :=
      (eventually_all_finite T.finite_toSet).mpr (fun x h => avoid x (tx x h))
    obtain ⟨r,hr,small,ok⟩ := (pos.and ((tiny ρ hρ).and all)).exists
    refine ⟨r,hr,small,?_⟩
    intro y hy
    by_contra no
    obtain ⟨x,hx',near⟩ := Set.mem_iUnion₂.mp (cov ⟨sub r hr y hy,no⟩)
    exact (not_lt_of_ge (ok x hx' y hy)) (Metric.mem_ball.mp near)
  intro F cf test v hv
  by_contra e
  have hp := norm_pos_iff.mpr e
  have hopen := isOpen_lt (continuous_const (y:=‖F v‖/2)) cf.norm
  obtain ⟨a,pa,ball⟩ := Metric.mem_nhds_iff.mp
    (hopen.mem_nhds (show v ∈ {w | ‖F v‖/2 < ‖F w‖} from half_lt_self hp))
  have near : ∀ᶠ r in L, ∀ i, ∃ y ∈ S r, dist y (v i) < a :=
    eventually_all.mpr (fun i => (hv i).2 a pa)
  obtain ⟨r,hr,small,ok⟩ := (pos.and ((tiny _ (half_pos hp)).and near)).exists
  choose w hw close using ok
  have h : ‖F v‖/2 < ‖F w‖ := ball (Metric.mem_ball.mpr ((dist_pi_lt_iff pa).mpr close))
  exact (lt_irrefl _) (h.trans ((test r hr w hw).trans small))

open MvPolynomial

/-- Every homogeneous evaluation is a linear functional of the
ordered degree-t tensor. Each exponent contributes that many slots. -/
lemma tensor_read {σ : Type} [Fintype σ] {t : ℕ}
    (p : MvPolynomial σ ℂ) (hp : p.IsHomogeneous t) :
    ∃ L : EuclideanSpace ℂ (Fin t → σ) →ₗ[ℂ] ℂ,
      ∀ z : σ → ℂ,
        L (WithLp.toLp 2 fun w : Fin t → σ => ∏ l, z (w l)) = eval z p := by
  classical
  have word (d : ↥p.support) : ∃ w : Fin t → σ, ∀ z : σ → ℂ,
      ∏ l, z (w l) = ∏ i ∈ d.val.support, z i ^ d.val i := by
    let A := Σ i : ↥d.val.support, Fin (d.val i)
    have size : Fintype.card A = t := by
      unfold A
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      exact (Finset.sum_attach d.val.support d.val).trans (hp.degree_eq_sum_deg_support d.property).symm
    let e := (Fintype.equivFinOfCardEq size).symm
    refine ⟨fun i => (e i).1.val,?_⟩
    intro z
    calc
      _ = ∏ a : A, z a.1.val := e.prod_comp (fun a : A => z a.1.val)
      _ = ∏ i : ↥d.val.support, z i.val ^ d.val i := by
        rw [Fintype.prod_sigma]
        simp
      _ = ∏ i ∈ d.val.support, z i ^ d.val i := Finset.prod_attach d.val.support (fun i => z i ^ d.val i)
  choose w eq using word
  let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin t → σ => ℂ)).toLinearEquiv.toLinearMap
  let q (d : ↥p.support) := (LinearMap.proj (w d)).comp e
  refine ⟨∑ d : ↥p.support, coeff d.val p • q d,?_⟩
  intro z
  rw [LinearMap.sum_apply,eval_eq,← Finset.sum_attach p.support]
  apply Finset.sum_congr rfl
  intro d _
  rw [LinearMap.smul_apply,smul_eq_mul]
  exact congrArg (fun y => coeff d.val p * y) (eq d z)

/-- The determinant can be computed without ever listing tensor
coordinates in the finite test. -/
lemma gram_formula {σ I : Type} [Fintype σ] (t : ℕ) (z : I → σ → ℂ) :
    Matrix.gram ℂ (fun i => (WithLp.toLp 2 fun w : Fin t → σ =>
      ∏ l, z i (w l) : EuclideanSpace ℂ (Fin t → σ))) =
      Matrix.of fun i j => (∑ l, star (z i l) * z j l)^t := by
  classical
  ext i j
  rw [Matrix.gram_apply,EuclideanSpace.inner_eq_star_dotProduct,Matrix.of_apply]
  have E := Fintype.prod_sum (fun (_ : Fin t) (a : σ) => star (z i a) * z j a)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at E
  rw [E]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro w _
  change (∏ l, z j (w l)) * star (∏ l, z i (w l)) = _
  rw [Finset.prod_mul_distrib,star_prod,mul_comm]

lemma gram_dependence {σ I B : Type} [Fintype σ] [Fintype I] [DecidableEq I]
    (t : ℕ) (z : B → σ → ℂ)
    (van : ∀ b : I → B, Matrix.det (Matrix.of fun i j =>
      (∑ l, star (z (b i) l) * z (b j) l)^t) = 0)
    (p : I → MvPolynomial σ ℂ) (hp : ∀ i, (p i).IsHomogeneous t) :
    ∃ a : I → ℂ, ‖a‖ = 1 ∧ ∀ b, ∑ i, a i * eval (z b) (p i) = 0 := by
  classical
  let V := EuclideanSpace ℂ (Fin t → σ)
  let A : B → V := fun b => WithLp.toLp 2 fun w : Fin t → σ => ∏ l, z b (w l)
  obtain ⟨S,sub,_,span,ind⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℂ (range A)
  have small : Fintype.card ↥S < Fintype.card I := by
    by_contra! le
    let u := ((Fintype.equivFin I).toEmbedding.trans (Fin.castLEEmb le)).trans
      (Fintype.equivFin ↥S).symm.toEmbedding
    have pick (i : I) : ∃ b, A b = (u i).val := sub (u i).property
    choose b hb using pick
    have good : LinearIndependent ℂ (fun i => A (b i)) := by
      simp only [hb]
      exact ind.comp u u.injective
    apply Matrix.det_gram_ne_zero_iff_linearIndependent.mpr good
    exact (congrArg Matrix.det (gram_formula t (fun i => z (b i)))).trans (van b)
  choose L hL using fun i => tensor_read (p i) (hp i)
  let cols (i : I) (s : ↥S) := L i s.val
  have bad : ¬LinearIndependent ℂ cols := by
    intro good
    have bound := good.fintype_card_le_finrank
    rw [Module.finrank_pi] at bound
    exact (not_lt_of_ge bound) small
  obtain ⟨a,eq,i,hi⟩ := Fintype.not_linearIndependent_iff.mp bad
  have ne : a ≠ 0 := fun e => hi (congrFun e i)
  let F := ∑ i, a i • L i
  have zero : Submodule.span ℂ (range A) ≤ LinearMap.ker F := by
    rw [← span,Submodule.span_le]
    intro v hv
    have h := congrFun eq (⟨v,hv⟩ : ↥S)
    change F v = 0
    simpa only [F,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,
      Pi.zero_apply,cols] using h
  refine ⟨(↑‖a‖ : ℂ)⁻¹ • a,norm_smul_inv_norm ne,?_⟩
  intro b
  have h : F (A b) = 0 := zero (Submodule.subset_span (mem_range_self b))
  simp only [F,LinearMap.sum_apply,LinearMap.smul_apply,A,hL,smul_eq_mul] at h
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,h,mul_zero]

open MvPolynomial

/-- A rectangular interpolation grid removes one row of any system
avoiding Y. The grid has (D+1)^(k+1) points and uses homogeneous
polynomials of degree (k+1)D, regardless of the number of excess rows. -/
lemma fewer_rows {n k m D : ℕ} {Y : Set (HSpace n)} (lt : k < m)
    (dep : ∀ p : (Fin (k+1) → Fin (D+1)) → MvPolynomial (Fin (n+1)) ℂ,
      (∀ e, (p e).IsHomogeneous ((k+1)*D)) →
      ∃ a : (Fin (k+1) → Fin (D+1)) → ℂ, ‖a‖ = 1 ∧
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
        ∑ e, a e * eval z (p e) = 0)
    (B : Fin (m+1) → Fin (n+1) → ℂ)
    (hb : ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
      ∃ i, (∑ j, B i j * z j) ≠ 0) :
    ∃ A : Fin m → Fin (n+1) → ℂ,
      ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
      ∃ i, (∑ j, A i j * z j) ≠ 0 := by
  classical
  let u := Fin.castLEEmb (show k+1 ≤ m from lt)
  let G (i : Fin (k+1)) (t : Fin (D+1)) : MvPolynomial (Fin (n+1)) ℂ :=
    ∑ j, C (B (u i).succ j - (t.val : ℂ) * B 0 j) * X j
  let P (e : Fin (k+1) → Fin (D+1)) :=
    ∏ i : Fin (k+1), ∏ t ∈ Finset.univ.erase (e i), G i t
  have hom (e) : (P e).IsHomogeneous ((k+1)*D) := by
    have hg (i t) : (G i t).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)
    have row (i) : (∏ t ∈ Finset.univ.erase (e i), G i t).IsHomogeneous D := by
      have h := IsHomogeneous.prod (Finset.univ.erase (e i)) (G i) (fun _ => 1)
        (fun t _ => hg i t)
      simpa [Finset.card_erase_of_mem (Finset.mem_univ (e i))] using h
    have h := IsHomogeneous.prod Finset.univ
      (fun i => ∏ t ∈ Finset.univ.erase (e i), G i t) (fun _ => D) (fun i _ => row i)
    simpa [P] using h
  obtain ⟨a,unitA,rel⟩ := dep P hom
  obtain ⟨e,ae⟩ : ∃ e, a e ≠ 0 := by
    by_contra! h
    have ha : a = 0 := funext h
    simp [ha] at unitA
  let b : Fin m → Fin (D+1) := Function.extend u e (fun _ => 0)
  have bu (i) : b (u i) = e i := u.injective.extend_apply _ _ _
  let A (i : Fin m) (j : Fin (n+1)) := B i.succ j - ((b i).val : ℂ) * B 0 j
  refine ⟨A,?_⟩
  intro z hz zy
  by_contra! vanish
  let v (i) := ∑ j, B i j * z j
  have eq (i : Fin m) : v i.succ = ((b i).val : ℂ) * v 0 := by
    have h := vanish i
    simp only [A,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum] at h
    exact sub_eq_zero.mp h
  have vn : v 0 ≠ 0 := by
    intro h
    obtain ⟨i,hi⟩ := hb z hz zy
    change v i ≠ 0 at hi
    refine hi ?_
    cases i using Fin.cases with
    | zero => exact h
    | succ j => rw [eq,h,mul_zero]
  have gev (i t) : eval z (G i t) =
      (((e i).val : ℂ) - (t.val : ℂ)) * v 0 := by
    simp only [G,map_sum,map_mul,eval_C,eval_X,sub_mul,mul_assoc,
      Finset.sum_sub_distrib,← Finset.mul_sum]
    change v (u i).succ - (t.val : ℂ) * v 0 = _
    rw [eq,bu]
  have diag : eval z (P e) ≠ 0 := by
    simp only [P,map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro t ht
    rw [gev]
    refine mul_ne_zero (sub_ne_zero.mpr ?_) vn
    exact fun h => (Finset.mem_erase.mp ht).1
      (Fin.ext (Nat.cast_injective (R:=ℂ) h.symm))
  have off (a' : Fin (k+1) → Fin (D+1)) (ne : a' ≠ e) : eval z (P a') = 0 := by
    obtain ⟨i,hi⟩ : ∃ i, e i ≠ a' i := Function.ne_iff.mp (Ne.symm ne)
    simp only [P,map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩)
    rw [gev,sub_self,zero_mul]
  have hrel := rel z hz zy
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ e)
    (fun a' _ ne => by rw [off a' ne,mul_zero])] at hrel
  exact mul_ne_zero ae diag hrel

open MvPolynomial

lemma exact_rows {n k D : ℕ} {Y : Set (HSpace n)}
    (alg : ProjAlg n Y)
    (dep : ∀ p : (Fin (k+1) → Fin (D+1)) → MvPolynomial (Fin (n+1)) ℂ,
      (∀ e, (p e).IsHomogeneous ((k+1)*D)) →
      ∃ a : (Fin (k+1) → Fin (D+1)) → ℂ, ‖a‖ = 1 ∧
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
        ∑ e, a e * eval z (p e) = 0) : SmallSupport n k Y := by
  classical
  let Good (m : ℕ) := ∃ B : Fin m → Fin (n+1) → ℂ,
    ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
      ∃ i, (∑ j, B i j * z j) ≠ 0
  have init : Good (n+1) := by
    refine ⟨fun i j => if i = j then 1 else 0,?_⟩
    intro z ne _
    obtain ⟨i,h⟩ := Function.ne_iff.mp ne
    exact ⟨i,by simpa using h⟩
  have down (m) (h : Good m) : Good (k+1) := by
    induction m with
    | zero =>
      obtain ⟨A,h⟩ := h
      exact ⟨0,fun z ne zy => False.elim (Fin.elim0 (h z ne zy).choose)⟩
    | succ m ih =>
      obtain ⟨B,h⟩ := h
      by_cases e : k < m
      · exact ih (fewer_rows e dep B h)
      let u := Fin.castLEEmb (show m+1 ≤ k+1 by omega)
      let A := Function.extend u B (fun _ => 0)
      refine ⟨A,?_⟩
      intro z ne zy
      obtain ⟨i,hi⟩ := h z ne zy
      exact ⟨u i,by simpa only [A,u.injective.extend_apply] using hi⟩
  exact ⟨alg,down _ init⟩

lemma columns {n d : ℕ} {q : MvPolynomial (Fin (n+1)) ℂ}
    (hq : q.IsHomogeneous d) (z : Fin (n+1) → ℂ) (hz : z ≠ 0) :
    (∀ j, eval (fun i => projPt z (i,j)) q = 0) ↔ eval z q = 0 := by
  let a (j) := star (z j) / (∑ i, z i * star (z i))
  have read (j) : eval (fun i => projPt z (i,j)) q = (a j)^d * eval z q := by
    rw [← PairCompact.eval_smul hq]
    apply congrArg (fun u : Fin (n+1) → ℂ => eval u q)
    funext i
    simp only [projPt,Pi.smul_apply,smul_eq_mul,a]
    ring
  constructor
  · intro h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
    have ha : a j ≠ 0 := div_ne_zero (star_ne_zero.mpr hj) (PairCompact.normSum_ne_zero' hz)
    exact (mul_eq_zero.mp ((read j).symm.trans (h j))).resolve_left (pow_ne_zero _ ha)
  · intro h j
    rw [read,h,mul_zero]

/-- Impose an arbitrary family of homogeneous equations on the
matrix columns, without choosing affine charts on their common zero set. -/
lemma zero_support {n k D : ℕ} {Z : Set (HSpace n)} (hz : ProjAlg n Z)
    (a : {p : (Fin (k+1) → Fin (D+1)) → MvPolynomial (Fin (n+1)) ℂ //
            ∀ e, (p e).IsHomogeneous ((k+1)*D)} →
          (Fin (k+1) → Fin (D+1)) → ℂ)
    (ha : ∀ p, ‖a p‖ = 1) :
    SmallSupport n k {x | x ∈ Z ∧ ∀ p, ∀ j,
      ∑ e, a p e * eval (fun i => x (i,j)) (p.val e) = 0} := by
  classical
  let I := Fin (k+1) → Fin (D+1)
  let P := {p : I → MvPolynomial (Fin (n+1)) ℂ // ∀ e, (p e).IsHomogeneous ((k+1)*D)}
  let q (p : P) := ∑ e, C (a p e) * p.val e
  have hq (p) : (q p).IsHomogeneous ((k+1)*D) := by
    apply IsHomogeneous.sum
    intro e _
    simpa only [zero_add] using (isHomogeneous_C (Fin (n+1)) (a p e)).mul (p.property e)
  have val (p) (z) : eval z (q p) = ∑ e, a p e * eval z (p.val e) := by
    simp only [q,map_sum,map_mul,eval_C]
  have cols (p) (z) (ne : z ≠ 0) :
      (∀ j, ∑ e, a p e * eval (fun i => projPt z (i,j)) (p.val e) = 0) ↔
      eval z (q p) = 0 := by
    rw [← columns (hq p) z ne]
    simp only [val]
  apply exact_rows (D:=D)
  · obtain ⟨E,he,mem⟩ := hz
    refine ⟨E ∪ range q,?_,?_⟩
    · rintro f (h|⟨p,rfl⟩)
      · exact he f h
      · exact ⟨_,hq p⟩
    intro x
    constructor
    · rintro ⟨inZ,h⟩
      obtain ⟨z,ne,rfl,t⟩ := (mem _).mp inZ
      refine ⟨z,ne,rfl,?_⟩
      rintro f (s|⟨p,rfl⟩)
      · exact t f s
      · exact (cols p z ne).mp (h p)
    · rintro ⟨z,ne,rfl,t⟩
      exact ⟨(mem _).mpr ⟨z,ne,rfl,fun f s => t f (Or.inl s)⟩,
        fun p => (cols p z ne).mpr (t (q p) (Or.inr ⟨p,rfl⟩))⟩
  · intro p hp
    let f : P := ⟨p,hp⟩
    refine ⟨a f,ha f,?_⟩
    intro z ne h
    exact (val f z).symm.trans ((cols f z ne).mp (h.2 f))

/-- The degree-t annihilator equations define a projective carrier
of dimension at most k. Only the finite Gram test is used here. -/
lemma gram_support {n k D : ℕ} {X K : Set (HSpace n)}
    (hx : ProjAlg n X) (sub : K ⊆ X)
    (van : let I := Fin (k+1) → Fin (D+1)
      ∀ x : I → HSpace n, (∀ i, x i ∈ K) → ∀ j : I → Fin (n+1),
        Matrix.det (Matrix.of fun a b : I =>
          (∑ l, star (x a (l,j a)) * x b (l,j b)) ^ ((k+1)*D)) = 0) :
    ∃ Y, Y ⊆ X ∧ SmallSupport n k Y ∧ K ⊆ Y := by
  classical
  let I := Fin (k+1) → Fin (D+1)
  let P := {p : I → MvPolynomial (Fin (n+1)) ℂ // ∀ i, (p i).IsHomogeneous ((k+1)*D)}
  let z := fun (b : ↥K × Fin (n+1)) l => b.1.val (l,b.2)
  have dep (p : P) : ∃ a : I → ℂ, ‖a‖ = 1 ∧ ∀ b, ∑ i, a i * eval (z b) (p.val i) = 0 := by
    apply gram_dependence ((k+1)*D) z _ p.val p.property
    intro b
    exact van (fun i => (b i).1.val) (fun i => (b i).1.property) (fun i => (b i).2)
  choose a ha hit using dep
  refine ⟨_,?_,zero_support (D:=D) hx a ha,?_⟩
  · exact fun _ h => h.1
  exact fun x h => ⟨sub h,fun p j => hit p (⟨x,h⟩,j)⟩

lemma rounding {E : Type} [MetricSpace E] {X : Set E} (hx : IsCompact X)
    {η : ℝ} (hη : 0 < η) :
    ∃ T : Finset E, (∀ x ∈ T, x ∈ X) ∧ ∃ h : E → E,
      ∀ x ∈ X, h x ∈ T ∧ dist (h x) x < η := by
  classical
  obtain ⟨T,sub,fin,cov⟩ := Metric.finite_approx_of_totallyBounded hx.totallyBounded η hη
  have pick (x : E) : ∃ y : E, x ∈ X → y ∈ T ∧ dist y x < η := by
    by_cases h : x ∈ X
    · obtain ⟨y,hy,near⟩ := mem_iUnion₂.mp (cov h)
      exact ⟨y,fun _ => ⟨hy,by rw [dist_comm];exact Metric.mem_ball.mp near⟩⟩
    exact ⟨x,fun a => False.elim (h a)⟩
  choose f hf using pick
  exact ⟨fin.toFinset,fun _ h => sub (fin.mem_toFinset.mp h),f,
    fun x h => ⟨fin.mem_toFinset.mpr (hf x h).1,(hf x h).2⟩⟩

lemma det_cont {n t : ℕ} {I : Type} [Fintype I] [DecidableEq I] (j : I → Fin (n+1)) :
    Continuous (fun x : I → HSpace n =>
      Matrix.det (Matrix.of fun a b : I =>
        (∑ l, star (x a (l,j a)) * x b (l,j b)) ^ t)) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro a b
  simp only [Matrix.of_apply]
  apply Continuous.pow
  apply continuous_finsetSum
  intro l _
  have col (i : I) : Continuous (fun x : I → HSpace n => x i (l,j i)) := by
    exact (continuous_apply (l,j i)).comp (continuous_apply i)
  exact (col a).star.mul (col b)

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R1_H3_R1.H2 := by
  classical
  intro estimate topology n d X hx k lo hi c hc sc zc diag
  obtain ⟨D,_,all⟩ := estimate n d X hx k lo hi
  let I := Fin (k+1) → Fin (D+1)
  let F (j : I → Fin (n+1)) (x : I → HSpace n) :=
    Matrix.det (Matrix.of fun a b : I =>
      (∑ l, star (x a (l,j a)) * x b (l,j b)) ^ ((k+1)*D))
  have compact := PairCompact.projective_compact hx.1
  let live (r : ℝ) (S : Finset (HSpace n)) :=
    ∃ h : HSpace n → HSpace n, (∀ x ∈ X, h x ∈ X ∧ dist (h x) x < r/4) ∧
    ∀ f : (Fin (2*k+1) → HSpace n) → ℚ,
      (∀ v : Fin (2*k+2) → HSpace n, (∀ i, v i ∈ X) →
        (∀ i j, dist (v i) (v j) < r) →
        ∑ i : Fin (2*k+2), (-1:ℚ)^i.val * f (v ∘ i.succAbove) = 0) →
      (∀ v : Fin (2*k+1) → HSpace n, (∀ i, v i ∈ S) →
        (∀ i j, dist (v i) (v j) < r) → f v = 0) →
      ∀ u, ChainIn X u → IsCycle u →
        (∃ b, ChainIn X b ∧ boundary (2*k) b = c-u) →
        (∀ s, u s ≠ 0 → ∀ a b, dist (s a) (s b) < r/4) →
        (∑ s ∈ u.support, u s * f (fun i => h (s (_root_.stdSimplex.vertex i)))) = 0
  have select (r : ℝ) : ∃ S : Finset (HSpace n), 0 < r →
      (∀ x ∈ S, x ∈ X) ∧ (∀ v, (∀ i, v i ∈ S) → ∀ j, ‖F j v‖ < r) ∧ live r S := by
    by_cases hr : 0 < r
    · obtain ⟨η,hη,small,test⟩ := all r hr
      obtain ⟨T,tx,h,round⟩ := rounding compact hη
      obtain ⟨S,st,gram,hit⟩ := test T tx h round
      refine ⟨S,fun _ => ⟨fun x u => tx x (st u),gram,h,?_,?_⟩⟩
      · exact fun x a => ⟨tx _ (round x a).1,(round x a).2.trans_le small⟩
      intro f closed zero
      exact hit f (fun v hv => closed v (fun i => tx _ (hv i))) zero c hc sc zc diag
    exact ⟨∅,fun a => False.elim (hr a)⟩
  choose S hs using select
  obtain ⟨K,sub,near,limit⟩ :=
    clustered (I:=I) compact S (fun r hr => (hs r hr).1)
  have vanish (x : I → HSpace n) (h : ∀ i, x i ∈ K) (j : I → Fin (n+1)) : F j x = 0 :=
    limit (F j) (det_cont j) (fun r hr v hv => (hs r hr).2.1 v hv j) x h
  obtain ⟨Y,yx,small,ky⟩ := gram_support (k:=k) (D:=D) hx.1 sub vanish
  refine ⟨Y,yx,small,?_⟩
  by_contra bad
  obtain ⟨U,op,yu,ρ,hρ,test⟩ := topology n (2*k) X Y hx.1 yx small.1 c hc zc bad
  obtain ⟨r,hr,tiny,inside⟩ := near U op (ky.trans yu) ρ hρ
  obtain ⟨h,round,blind⟩ := (hs r hr).2.2
  obtain ⟨f,closed,zero,u,hu,zu,fill,mesh,nz⟩ := test r hr tiny h round
  exact nz (blind f closed
    (fun v hv => zero v (fun i => ⟨(hs r hr).1 _ (hv i),inside _ (hv i)⟩))
    u hu zu fill mesh)

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2
