import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Convex.Measure

/-!
# Reducing the upper range of the projective submean problem to middle degree

By @William7743. The statement is due to @Hennyrick. Earlier reductions are
by @AnilAlapati, @jimmyvosika and @William7743. See also the sources cited
below for simplex coordinates, pushforwards and the period calculation.

The two remaining questions concern the middle-dimensional estimate and
the geometry of the Segre embedding in projector coordinates. For r = 2k-d
we send the cycle to the constant section in X × ℙʳ and pull detector forms
back through the partial trace. We prove the chain, tangent and period
identities directly in the original model.

For a lift u ⊗ v the contraction against v cancels the vertical inner
product in the normalized affine chart. To transport the cost exactly,
we encode the weight by a choice of phase of the first factor and extend
a positive functional on the graph. The phase selection need not be
continuous. Doubling the squared scale gives the fixed cost factor 2^(k+1).
No estimate for middle degree is asserted here.
-/

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1
open OMA.S_wp_hodge_conjecture
open scoped BigOperators

/-- The submean hypothesis restricted to middle degree. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (2*k) X → 2 ≤ k →
  ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ α, OffDiagonalTest X (2*k) k α → period α c = 0) →
  ∀ δ : ℝ, 0 < δ → ∃ a : ℝ, 0 < a ∧
  ∀ t : ℝ, 0 < t → t < a →
  ∀ F : Finset (AmbientForm (HSpace n) (2*k)), (∀ β ∈ F,
    (∀ z ∈ X, ‖β z‖ ≤ 1) ∧ (∀ r : ℕ, ContDiff ℝ r β) ∧
    (∀ (U : Set (HChartSpace (2*k))) (g : HChartSpace (2*k) → (Fin (n+1) → ℂ)),
        HolLiftInto X U g → ∀ u ∈ U,
          let Q := fun v => projPt (g v)
          let D := fderiv ℝ Q u
          ∀ v : Fin (2*k+1) → HChartSpace (2*k),
            extDeriv β (Q u) (fun i => D (v i)) = 0) ∧ period β c ≠ 0) →
  let E := Fin (n+1) → ℂ
  ∃ (S : Set E) (L : (E → ℂ) →ₗ[ℂ] ℂ) (w : E → ℝ),
    (∀ z ∈ S, (∑ i, z i * star (z i)) = 1 ∧ projPt z ∈ X) ∧
    (∀ β ∈ F, ∃ z ∈ S, β (projPt z) ≠ 0) ∧
    (∀ g : E → ℂ, Continuous g → (∀ x ∈ S, 0 ≤ (g x).re) → 0 ≤ (L g).re) ∧
    Continuous w ∧ (∀ x ∈ S, 0 ≤ w x) ∧ t * (L (fun x => (w x : ℂ))).re < δ ∧
    ∀ x ∈ S, ∀ P : E → ℂ, Differentiable ℂ P →
    ∀ g : E → ℂ, Continuous g → (∀ y ∈ S, 0 ≤ (g y).re) →
      (∀ y ∈ S, let b := ∑ i, star (x i) * y i; 1-t ≤ ‖b‖ → ‖P (b⁻¹ • y)‖ ^ 2 ≤ (g y).re) →
      t ^ k * ‖P x‖ ^ 2 ≤ w x * (L g).re

/-- Smoothness, dimension and projectivity of the Segre product with
projective space in the rank-one projector coordinates of the statement. -/
def H2 : Prop :=
  ∀ (n N d r : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ (e : Fin (n+1) × Fin (r+1) ≃ Fin (N+1)) (Y : Set (HSpace N)),
    (∀ y, y ∈ Y ↔ ∃ x ∈ X, ∃ v : Fin (r+1) → ℂ, v ≠ 0 ∧
      ∀ i j k l, y (e (i,j),e (k,l)) = x (i,k) * projPt v (j,l)) →
      SmoothProj N (d+r) Y

section
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2.PairCompact
open Set Filter
open scoped BigOperators Topology ContDiff ComplexConjugate

section Coordinates
variable {n N r : ℕ}

lemma coord_ne {α : Type} {v : α → ℂ} (hv : v ≠ 0) : ∃ i, v i ≠ 0 := by
  by_contra! h
  exact hv (funext h)

lemma proj_mul_self {v : Fin (n+1) → ℂ} (hv : v ≠ 0) (i : Fin (n+1)) :
    ∑ j, projPt v (i,j) * v j = v i := by
  have nz := normSum_ne_zero' hv
  simp only [projPt,div_mul_eq_mul_div,← Finset.sum_div]
  apply (div_eq_iff nz).mpr
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

lemma prop_of_proj {u v : Fin (n+1) → ℂ} (hu : u ≠ 0) (e : projPt u = projPt v) :
    ∃ a : ℂ, a ≠ 0 ∧ u = a • v := by
  let a := ∑ j, star (v j) / (∑ k, v k * star (v k)) * u j
  have h : u = a • v := by
    funext i
    calc
      u i = ∑ j, projPt v (i,j) * u j := by rw [← e,proj_mul_self hu]
      _ = a * v i := by
        unfold a
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun j _ => by simp only [projPt]; ring)
  exact ⟨a,fun z => hu (by rw [h,z,zero_smul]),h⟩

lemma proj_tr {u : Fin (n+1) → ℂ} (hu : u ≠ 0) :
    ∑ i, projPt u (i,i) = 1 := by
  simp only [projPt, ← Finset.sum_div, div_self (normSum_ne_zero' hu)]

variable (e : Fin (n+1) × Fin (r+1) ≃ Fin (N+1))

lemma paired_ne {u : Fin (n+1) → ℂ} {v : Fin (r+1) → ℂ}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    (fun a => u (e.symm a).1 * v (e.symm a).2) ≠ 0 := by
  obtain ⟨i,hi⟩ := coord_ne hu
  obtain ⟨j,hj⟩ := coord_ne hv
  intro he
  have z := congrFun he (e (i,j))
  simp [hi,hj] at z

lemma segre_entry (u : Fin (n+1) → ℂ) (v : Fin (r+1) → ℂ)
    (i : Fin (n+1)) (j : Fin (r+1)) (k : Fin (n+1)) (l : Fin (r+1)) :
    projPt (fun a => u (e.symm a).1 * v (e.symm a).2) (e (i,j),e (k,l)) =
      projPt u (i,k) * projPt v (j,l) := by
  let w := fun a => u (e.symm a).1 * v (e.symm a).2
  have sm : ∑ a, w a * star (w a) =
      (∑ a, u a * star (u a)) * (∑ b, v b * star (v b)) := by
    rw [← Equiv.sum_comp e (fun a => w a * star (w a)),Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [w,e.symm_apply_apply,star_mul']
    ring
  change w (e (i,j)) * star (w (e (k,l))) / (∑ a, w a * star (w a)) = _
  rw [sm]
  simp only [w,e.symm_apply_apply,projPt,star_mul',div_eq_mul_inv,mul_inv_rev]
  ring

end Coordinates
end

section
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2.PairCompact
open Set Filter
open scoped BigOperators Topology ContDiff

section Product
variable {n N r : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
    (e : Fin (n+1) × Fin (r+1) ≃ Fin (N+1))
    (hY : ∀ y, y ∈ Y ↔ ∃ x ∈ X, ∃ v : Fin (r+1) → ℂ, v ≠ 0 ∧
      ∀ i j k l, y (e (i,j),e (k,l)) = x (i,k) * projPt v (j,l))

include hY

/-- Any nonzero lift of a Segre point factors as a tensor, without
an assumption on its norm. -/
lemma factor_lift (hx : ProjAlg n X) {z : Fin (N+1) → ℂ}
    (nz : z ≠ 0) (mz : projPt z ∈ Y) :
    ∃ u : Fin (n+1) → ℂ, ∃ v : Fin (r+1) → ℂ,
      u ≠ 0 ∧ v ≠ 0 ∧ projPt u ∈ X ∧ ∀ i j, z (e (i,j)) = u i * v j := by
  obtain ⟨x,mx,v,nv,rep⟩ := (hY _).mp mz
  obtain ⟨S,_,mem⟩ := hx
  obtain ⟨u,nu,rfl,_⟩ := (mem _).mp mx
  have eq : projPt z = projPt (fun a => u (e.symm a).1 * v (e.symm a).2) := by
    funext p
    rcases p with ⟨a,b⟩
    obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective a
    obtain ⟨⟨k,l⟩,rfl⟩ := e.surjective b
    rw [rep,segre_entry]
  obtain ⟨c,hc,h⟩ := prop_of_proj nz eq
  refine ⟨u,c • v,nu,smul_ne_zero hc nv,mx,?_⟩
  intro i j
  rw [h]
  simp only [Pi.smul_apply,smul_eq_mul,e.symm_apply_apply]
  ring

end Product
end
section

open Set Metric

section Phase
variable {n : ℕ}

lemma normsum_one_ne {x : Fin (n+1) → ℂ} (hx : (∑ i, x i * star (x i)) = 1) :
    x ≠ 0 := by
  intro e
  simp [e] at hx

lemma circle_invariant {x : Fin (n+1) → ℂ}
    (hx : (∑ i, x i * star (x i)) = 1) {a : ℂ} (ha : ‖a‖ = 1) :
    (∑ i, (a • x) i * star ((a • x) i)) = 1 := by
  have h : a * star a = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,ha]
    norm_num
  calc
    _ = a * star a * ∑ i, x i * star (x i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by
        simp only [Pi.smul_apply,smul_eq_mul,star_mul']
        ring)
    _ = 1 := by rw [h,hx,mul_one]

lemma normsum_compact (n : ℕ) :
    IsCompact {x : Fin (n+1) → ℂ | (∑ i, x i * star (x i)) = 1} := by
  apply (isCompact_closedBall (0 : Fin (n+1) → ℂ) 1).of_isClosed_subset
  · exact isClosed_eq (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star) continuous_const
  intro x hx
  change (∑ i, x i * star (x i)) = 1 at hx
  have ne : ∑ i, ‖x i‖^2 = 1 := by
    have hr := congrArg Complex.re hx
    simpa only [Complex.re_sum,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq,Complex.one_re] using hr
  rw [mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro i
  have hi : ‖x i‖^2 ≤ 1 :=
    (Finset.single_le_sum (f:=fun j => ‖x j‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq ne
  nlinarith

/-- A path of unit complex scalars that avoids any prescribed finite set
at some parameter. A full parametrization of the circle is unnecessary. -/
lemma phase_path : ∃ ρ : ℝ → ℂ, Continuous ρ ∧ Function.Injective ρ ∧
    ρ 0 = 1 ∧ ∀ t, ‖ρ t‖ = 1 := by
  let c (t : ℝ) := 1 + (t:ℂ) * Complex.I
  have nc (t : ℝ) : c t ≠ 0 := by
    intro h
    have z := congrArg Complex.re h
    simp [c] at z
  let ρ (t : ℝ) := c t / (‖c t‖:ℂ)
  have nz (t : ℝ) : ‖c t‖ ≠ 0 := norm_ne_zero_iff.mpr (nc t)
  have cr : Continuous ρ := by
    have cc : Continuous c := by unfold c; fun_prop
    exact cc.div (Complex.continuous_ofReal.comp cc.norm)
      (fun t => Complex.ofReal_ne_zero.mpr (nz t))
  have inv (t) : (ρ t).im / (ρ t).re = t := by
    simp only [ρ,Complex.div_ofReal_re,Complex.div_ofReal_im]
    rw [show (c t).im = t by simp [c],show (c t).re = 1 by simp [c]]
    field_simp [nz t]
  refine ⟨ρ,cr,fun t u h => by rw [← inv t,h,inv u],by simp [ρ,c],?_⟩
  intro t
  simp only [ρ,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact div_self (nz t)

/-- Every compact set of normalized lifts admits a continuous phase code
for weights between zero and B. The code takes these values along each
individual unit circle without a choice of a global projective section. -/
lemma encode_phase {B : ℝ} (hB : 0 < B) (n : ℕ) :
    ∃ w : (Fin (n+1) → ℂ) → ℝ, Continuous w ∧
      ∀ x : Fin (n+1) → ℂ, (∑ i, x i * star (x i)) = 1 →
      ∀ r : ℝ, 0 ≤ r → r ≤ B → ∃ a : ℂ, ‖a‖ = 1 ∧ w (a • x) = r := by
  classical
  let E := Fin (n+1) → ℂ
  let K := {x : E | (∑ i, x i * star (x i)) = 1}
  let h : E → ℝ := fun x => ∏ i, ‖x i - (‖x‖:ℂ)‖
  have ch : Continuous h := by unfold h; fun_prop
  obtain ⟨ρ,cr,ir,r0,un⟩ := phase_path
  have positive (x : E) (hx : x ∈ K) : ∃ t, 0 < h (ρ t • x) := by
    have inf : (Set.range ρ).Infinite := Set.infinite_range_of_injective ir
    obtain ⟨_,⟨t,rfl⟩,av⟩ := inf.exists_notMem_finite
      (Set.finite_range (fun i => (‖x‖:ℂ) / x i))
    refine ⟨t,Finset.prod_pos fun i _ => norm_pos_iff.mpr (sub_ne_zero.mpr ?_)⟩
    rw [Pi.smul_apply,smul_eq_mul,norm_smul,un,one_mul]
    intro eq
    have nz : x i ≠ 0 := by
      intro z
      rw [z,mul_zero] at eq
      exact (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (normsum_one_ne hx))) eq.symm
    exact av ⟨i,((eq_div_iff nz).mpr eq).symm⟩
  let I := ℝ × {q : ℝ // 0 < q}
  let U : I → Set E := fun j => {x | j.2.val < h (ρ j.1 • x)}
  have op (j) : IsOpen (U j) :=
    isOpen_lt continuous_const (ch.comp (show Continuous (fun x : E => ρ j.1 • x) by fun_prop))
  have cov : K ⊆ ⋃ j, U j := by
    intro x hx
    obtain ⟨t,p⟩ := positive x hx
    exact mem_iUnion.mpr ⟨(t,⟨_,half_pos p⟩),half_lt_self p⟩
  obtain ⟨T,cover⟩ := (normsum_compact n).elim_finite_subcover U op cov
  obtain ⟨δ,pδ,uni⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ j ∈ T, δ ≤ j.2.val := by
    by_cases ht : T.Nonempty
    · obtain ⟨j,_,hj⟩ := T.exists_min_image (fun j => j.2.val) ht
      exact ⟨_,j.2.property,hj⟩
    · exact ⟨1,one_pos,fun j hj => (ht ⟨j,hj⟩).elim⟩
  let w : E → ℝ := fun x => B / δ * h x
  have cw : Continuous w := continuous_const.mul ch
  refine ⟨w,cw,?_⟩
  intro x hx r pr lr
  obtain ⟨i,_,maxi⟩ := Finset.univ.exists_max_image (fun i => ‖x i‖) Finset.univ_nonempty
  have eq : ‖x i‖ = ‖x‖ := le_antisymm (norm_le_pi_norm x i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => maxi j (Finset.mem_univ j)))
  have nx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (normsum_one_ne hx)
  have ni : x i ≠ 0 := norm_ne_zero_iff.mp (eq.trans_ne nx)
  let b := (‖x‖:ℂ) / x i
  have ub : ‖b‖ = 1 := by
    simp only [b,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    rw [eq,div_self nx]
  have z : h (b • x) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Pi.smul_apply,smul_eq_mul,norm_smul,ub,one_mul]
    simp [b,div_mul_cancel₀ _ ni]
  have mem : b • x ∈ K := circle_invariant hx ub
  obtain ⟨j,hj,vj⟩ := mem_iUnion₂.mp (cover mem)
  have up : B ≤ w (ρ j.1 • (b • x)) := by
    calc
      B = B / δ * δ := (div_mul_cancel₀ _ pδ.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ((uni j hj).trans (le_of_lt vj))
        (div_pos hB pδ).le
  have ct : Continuous (fun t => w (ρ t • (b • x))) :=
    cw.comp (cr.smul continuous_const)
  obtain ⟨t,ht⟩ := intermediate_value_univ 0 j.1 ct
    (show r ∈ Set.Icc (w (ρ 0 • (b • x))) (w (ρ j.1 • (b • x))) from
      ⟨by simpa only [r0,one_smul,w,z,mul_zero] using pr,lr.trans up⟩)
  exact ⟨ρ t * b,by rw [norm_mul,un,ub,mul_one],by rw [mul_smul]; exact ht⟩

end Phase
end

section
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2.PairCompact
open Set Filter
open scoped BigOperators Topology ContDiff

section Product
variable {n N r : ℕ}

lemma unit_scale {u : Fin (n+1) → ℂ} (hu : u ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ (∑ i, (a • u) i * star ((a • u) i)) = 1 := by
  let q := ∑ i, Complex.normSq (u i)
  have pq : 0 < q := by
    obtain ⟨j,hj⟩ := coord_ne hu
    exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨j,Finset.mem_univ _,Complex.normSq_pos.mpr hj⟩
  have hq : ∑ i, u i * star (u i) = (q:ℂ) := by
    unfold q
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [Complex.star_def,Complex.mul_conj])
  let b := (Real.sqrt q : ℂ)
  have nb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr pq).ne'
  have sq : b^2 = (q:ℂ) := by
    unfold b
    rw [← Complex.ofReal_pow,Real.sq_sqrt pq.le]
  refine ⟨b⁻¹,inv_ne_zero nb,?_⟩
  calc
    _ = b⁻¹ * star b⁻¹ * ∑ i, u i * star (u i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by
        simp only [Pi.smul_apply,smul_eq_mul,star_mul']
        ring)
    _ = 1 := by
      rw [hq,← sq,star_inv₀,show star b = b by simp [b]]
      field_simp

lemma unit_overlap {u v : Fin (r+1) → ℂ}
    (hu : (∑ i, u i * star (u i)) = 1) (hv : (∑ i, v i * star (v i)) = 1) :
    ‖∑ i, star (u i) * v i‖ ≤ 1 := by
  have real (w : Fin (r+1) → ℂ) (hw : (∑ i, w i * star (w i)) = 1) :
      ∑ i, ‖w i‖ ^ 2 = 1 := by
    have h := congrArg Complex.re hw
    simpa only [Complex.re_sum,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq,Complex.one_re] using h
  calc
    _ ≤ ∑ i, ‖star (u i) * v i‖ := norm_sum_le _ _
    _ = ∑ i, ‖u i‖ * ‖v i‖ := by simp only [norm_mul,norm_star]
    _ ≤ _ := by
      simpa only [real u hu, real v hv,Real.sqrt_one,mul_one] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)

variable (e : Fin (n+1) × Fin (r+1) ≃ Fin (N+1))

lemma paired_overlap {u a : Fin (n+1) → ℂ} {v b : Fin (r+1) → ℂ}
    {x y : Fin (N+1) → ℂ}
    (hx : ∀ i j, x (e (i,j)) = u i * v j) (hy : ∀ i j, y (e (i,j)) = a i * b j) :
    (∑ h, star (x h) * y h) =
      (∑ j, star (v j) * b j) * ∑ i, star (u i) * a i := by
  rw [← Equiv.sum_comp e (fun h => star (x h) * y h),Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hx,hy,star_mul']
  ring

lemma paired_right_unit {u : Fin (n+1) → ℂ} {v : Fin (r+1) → ℂ}
    {x : Fin (N+1) → ℂ} (hx : ∀ i j, x (e (i,j)) = u i * v j)
    (ux : (∑ h, x h * star (x h)) = 1) (uu : (∑ h, u h * star (u h)) = 1) :
    (∑ j, v j * star (v j)) = 1 := by
  have h := paired_overlap e hx hx
  simp only [mul_comm (star _) _,ux,uu,mul_one] at h
  exact h.symm

lemma product_projection {u : Fin (n+1) → ℂ} {v : Fin (r+1) → ℂ}
    {x : Fin (N+1) → ℂ} (hv : v ≠ 0) (hx : ∀ i j, x (e (i,j)) = u i * v j)
    (P : HSpace N →L[ℝ] HSpace n)
    (hp : ∀ y i k, P y (i,k) = ∑ j, y (e (i,j),e (k,j))) :
    P (projPt x) = projPt u := by
  have rep : x = fun b => u (e.symm b).1 * v (e.symm b).2 := by
    funext a
    obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective a
    simp only [hx,e.symm_apply_apply]
  rw [rep]
  funext p
  rcases p with ⟨i,k⟩
  rw [hp]
  simp only [segre_entry,← Finset.mul_sum,proj_tr hv,mul_one]

/-- Contraction by the second factor maps the centre exactly to its
chosen representative and all other lifts to scalar multiples. -/
lemma contraction {S : Set (Fin (N+1) → ℂ)}
    (σ : (Fin (N+1) → ℂ) → Fin (n+1) → ℂ)
    (rep : ∀ y ∈ S, ∃ v : Fin (r+1) → ℂ, (∑ j, v j * star (v j)) = 1 ∧
      ∀ i j, y (e (i,j)) = σ y i * v j) (x) (mx : x ∈ S) :
    ∃ C : (Fin (N+1) → ℂ) →L[ℂ] (Fin (n+1) → ℂ), C x = σ x ∧
      ∀ y ∈ S, ∃ a : ℂ, ‖a‖ ≤ 1 ∧ C y = a • σ y ∧
        (∑ i, star (x i) * y i) = a * ∑ j, star (σ x j) * σ y j := by
  obtain ⟨v,hv,xv⟩ := rep x mx
  let C : (Fin (N+1) → ℂ) →L[ℂ] (Fin (n+1) → ℂ) :=
    ContinuousLinearMap.pi fun i => ∑ j, star (v j) •
      ContinuousLinearMap.proj (R:=ℂ) (e (i,j))
  have formula (y) (b : Fin (r+1) → ℂ)
      (hy : ∀ i j, y (e (i,j)) = σ y i * b j) :
      C y = (∑ j, star (v j) * b j) • σ y := by
    funext i
    simp only [C,ContinuousLinearMap.pi_apply,sum_apply,
      smul_apply,ContinuousLinearMap.proj_apply,
      Pi.smul_apply,smul_eq_mul,hy,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  refine ⟨C,?_,?_⟩
  · rw [formula x v xv]
    have sum : (∑ j, star (v j) * v j) = 1 := by simpa only [mul_comm (star _) _] using hv
    rw [sum,one_smul]
  · intro y my
    obtain ⟨b,hb,yb⟩ := rep y my
    exact ⟨_,unit_overlap hv hb,formula y b yb,paired_overlap e xv yb⟩

end Product
end

section
open Set

/-- A continuous test functional can be transported through a choice of
representatives with no continuity or measurability requirement on the
choice. Only inequalities between continuous tests are transported. -/
lemma transport_on_graph {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {S : Set A} (L : (A → ℂ) →ₗ[ℂ] ℂ)
    (pos : ∀ f : A → ℂ, Continuous f → (∀ x ∈ S, 0 ≤ (f x).re) → 0 ≤ (L f).re)
    (σ : A → B) {K : Set B} (compact : IsCompact K) (hK : MapsTo σ S K) :
    ∃ M : (B → ℂ) →ₗ[ℂ] ℂ,
      ∀ (f : A → ℂ) (g : B → ℂ), Continuous f → Continuous g →
        (∀ x ∈ S, (f x).re ≤ (g (σ x)).re) → (L f).re ≤ (M g).re := by
  classical
  let E := C(A, ℂ) × C(B, ℂ)
  let Cn : PointedCone ℝ E := {
    carrier := {p | ∀ x ∈ S, 0 ≤ (p.1 x).re + (p.2 (σ x)).re}
    zero_mem' := by
      intro x _
      change (0 : ℝ) ≤ (0 : ℂ).re + (0 : ℂ).re
      simp
    add_mem' := by
      intro p q hp hq x hx
      change 0 ≤ (p.1 x + q.1 x).re + (p.2 (σ x) + q.2 (σ x)).re
      rw [Complex.add_re,Complex.add_re]
      linarith [hp x hx,hq x hx]
    smul_mem' := by
      intro a p hp x hx
      change 0 ≤ (a.val • p.1 x).re + (a.val • p.2 (σ x)).re
      simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero,← mul_add]
      exact mul_nonneg a.property (hp x hx) }
  let U : Submodule ℝ E := LinearMap.ker (LinearMap.snd ℝ C(A, ℂ) C(B, ℂ))
  let J : C(A, ℂ) →ₗ[ℝ] (A → ℂ) :=
    { toFun := fun f => f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : E →ₗ[ℝ] ℝ := Complex.reLm.comp
    ((L.restrictScalars ℝ).comp (J.comp (LinearMap.fst ℝ _ _)))
  let F : E →ₗ.[ℝ] ℝ := ⟨U, f.comp U.subtype⟩
  have hp (q : F.domain) (hq : (q : E) ∈ Cn) : 0 ≤ F q := by
    apply pos _ q.val.1.continuous
    intro x hx
    have z : q.val.2 = 0 := q.property
    have h : 0 ≤ (q.val.1 x).re + (q.val.2 (σ x)).re := hq x hx
    simpa only [z,ContinuousMap.zero_apply,Complex.zero_re,add_zero] using h
  have hd (q : E) : ∃ p : F.domain, (p : E) + q ∈ Cn := by
    obtain ⟨m,hm⟩ := compact.bddBelow_image (Complex.continuous_re.comp
      q.2.continuous).continuousOn
    let a := ContinuousMap.const A (-(m : ℂ)) - q.1
    refine ⟨⟨(a,0),show (0 : C(B, ℂ)) = 0 from rfl⟩,?_⟩
    intro x hx
    have low : m ≤ (q.2 (σ x)).re := hm ⟨σ x,hK hx,rfl⟩
    change 0 ≤ ((-(m : ℂ) - q.1 x) + q.1 x).re + (0 + q.2 (σ x)).re
    rw [sub_add_cancel,zero_add,Complex.neg_re,Complex.ofReal_re]
    linarith [low]
  obtain ⟨G,hG,nn⟩ := riesz_extension Cn F hp hd
  let inc : C(B, ℂ) →ₗ[ℝ] (B → ℂ) :=
    { toFun := fun g => g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective inc := by
    intro p q eq
    exact ContinuousMap.ext (congrFun eq)
  obtain ⟨P,inv⟩ := LinearMap.exists_leftInverse_of_injective inc
    (LinearMap.ker_eq_bot.mpr inj)
  let M : Module.Dual ℝ (B → ℂ) :=
    G.comp ((LinearMap.inr ℝ C(A, ℂ) C(B, ℂ)).comp P)
  refine ⟨M.extendRCLike,?_⟩
  intro u v cu cv le
  let a : C(A, ℂ) := ⟨u,cu⟩
  let b : C(B, ℂ) := ⟨v,cv⟩
  have left : G (a,0) = (L u).re :=
    hG ⟨(a,0),show (0 : C(B, ℂ)) = 0 from rfl⟩
  have invb : P v = b := by
    change (P.comp inc) b = b
    rw [inv,LinearMap.id_apply]
  have right : (M.extendRCLike v : ℂ).re = G (0,b) := by
    calc
      (M.extendRCLike v : ℂ).re = M v := by
        exact Module.Dual.re_extendRCLike_apply (𝕜:=ℂ) M v
      _ = G (0,b) := by change G (0,P v) = _; rw [invb]
  have h := nn ((0,b) - (a,0)) (by
    intro x hx
    change 0 ≤ (0 - u x).re + (v (σ x) - 0).re
    rw [zero_sub,sub_zero,Complex.neg_re]
    linarith [le x hx])
  rw [map_sub,left] at h
  rw [right]
  exact sub_nonneg.mp h

end

section
open Set

/-- Transport through a map that is only specified on a set of normalized
lifts. We may rotate each image by a phase. This allows the downstairs
weight to be continuous while agreeing exactly with every input weight. -/
lemma transport_weight {N n : ℕ} {S : Set (Fin (N+1) → ℂ)}
    (unit : ∀ x ∈ S, (∑ i, x i * star (x i)) = 1)
    (L : ((Fin (N+1) → ℂ) → ℂ) →ₗ[ℂ] ℂ)
    (pos : ∀ f : (Fin (N+1) → ℂ) → ℂ,
      Continuous f → (∀ x ∈ S, 0 ≤ (f x).re) → 0 ≤ (L f).re)
    (w : (Fin (N+1) → ℂ) → ℝ) (cw : Continuous w) (pw : ∀ x ∈ S, 0 ≤ w x)
    (u : (Fin (N+1) → ℂ) → Fin (n+1) → ℂ)
    (hu : ∀ x ∈ S, (∑ i, u x i * star (u x i)) = 1) :
    ∃ (σ : (Fin (N+1) → ℂ) → Fin (n+1) → ℂ)
      (M : ((Fin (n+1) → ℂ) → ℂ) →ₗ[ℂ] ℂ) (W : (Fin (n+1) → ℂ) → ℝ),
      (∀ x ∈ S, ∃ a : ℂ, ‖a‖ = 1 ∧ σ x = a • u x) ∧
      (∀ g : (Fin (n+1) → ℂ) → ℂ,
        Continuous g → (∀ x ∈ S, 0 ≤ (g (σ x)).re) → 0 ≤ (M g).re) ∧
      Continuous W ∧ (∀ x ∈ S, W (σ x) = w x) ∧
      (M (fun z => (W z : ℂ))).re = (L (fun z => (w z : ℂ))).re ∧
      ∀ (f : (Fin (N+1) → ℂ) → ℂ) (g : (Fin (n+1) → ℂ) → ℂ),
        Continuous f → Continuous g → (∀ x ∈ S, (f x).re ≤ (g (σ x)).re) →
        (L f).re ≤ (M g).re := by
  classical
  obtain ⟨B,bnd⟩ := (normsum_compact N).bddAbove_image cw.continuousOn
  obtain ⟨W,cW,hW⟩ := encode_phase (show 0 < max B 1 from
    lt_of_lt_of_le one_pos (le_max_right _ _)) n
  have sel (x) : ∃ a : ℂ, x ∈ S → ‖a‖ = 1 ∧ W (a • u x) = w x := by
    by_cases hx : x ∈ S
    · have le : w x ≤ B := bnd ⟨x,unit x hx,rfl⟩
      obtain ⟨a,q⟩ := hW _ (hu x hx) (w x) (pw x hx) (le.trans (le_max_left _ _))
      exact ⟨a,fun _ => q⟩
    · exact ⟨1,fun h => (hx h).elim⟩
  choose a ha using sel
  let σ := fun x => a x • u x
  have norm (x) (hx : x ∈ S) : (∑ i, σ x i * star (σ x i)) = 1 :=
    circle_invariant (hu _ hx) (ha x hx).1
  obtain ⟨M,tr⟩ := transport_on_graph L pos σ (normsum_compact n) (fun _ hx => norm _ hx)
  refine ⟨σ,M,W,fun x hx => ⟨a x,(ha x hx).1,rfl⟩,?_,cW,fun x hx => (ha x hx).2,?_,tr⟩
  · intro g cg pg
    simpa only [map_zero,Complex.zero_re] using
      tr 0 g continuous_zero cg (fun x hx => pg x hx)
  · let f := fun x => (w x : ℂ)
    let g := fun x => (W x : ℂ)
    have cf : Continuous f := Complex.continuous_ofReal.comp cw
    have cg : Continuous g := Complex.continuous_ofReal.comp cW
    have eq (x) (hx : x ∈ S) : g (σ x) = f x := congrArg Complex.ofReal (ha x hx).2
    apply le_antisymm
    · have h := tr (-f) (-g) cf.neg cg.neg (fun x hx => by
        simp only [Pi.neg_apply,eq x hx,le_refl])
      simpa only [map_neg,Complex.neg_re,neg_le_neg_iff] using h
    · exact tr f g cf cg (fun x hx => (congrArg Complex.re (eq x hx)).symm.le)

end

section
open Filter
open scoped Topology

/-- Pull a continuous majorant back to a smaller cap. The vertical
overlap cancels in the affine representative. There is no lower bound
on a chosen column of the product, and no column is singled out. -/
lemma smaller_cap {N n : ℕ} {s : ℝ} (ps : 0 < s) (ls : 2*s < 1)
    {S : Set (Fin (N+1) → ℂ)} (x : Fin (N+1) → ℂ)
    (σ : (Fin (N+1) → ℂ) → Fin (n+1) → ℂ)
    (C : (Fin (N+1) → ℂ) →L[ℂ] (Fin (n+1) → ℂ))
    (factor : ∀ y ∈ S, ∃ a : ℂ, ‖a‖ ≤ 1 ∧ C y = a • σ y ∧
      (∑ i, star (x i) * y i) = a * ∑ j, star (σ x j) * σ y j)
    (P : (Fin (n+1) → ℂ) → ℂ) (cp : Continuous P)
    (g : (Fin (n+1) → ℂ) → ℂ) (pg : ∀ y ∈ S, 0 ≤ (g (σ y)).re)
    (mg : ∀ y ∈ S, let b := ∑ i, star (σ x i) * σ y i;
      1 - 2*s ≤ ‖b‖ → ‖P (b⁻¹ • σ y)‖ ^ 2 ≤ (g (σ y)).re) :
    ∃ f : (Fin (N+1) → ℂ) → ℂ, Continuous f ∧ (∀ y ∈ S, 0 ≤ (f y).re) ∧
      (∀ y ∈ S, let b := ∑ i, star (x i) * y i;
        1 - s ≤ ‖b‖ → ‖(P ∘ C) (b⁻¹ • y)‖ ^ 2 ≤ (f y).re) ∧
      ∀ y ∈ S, (f y).re ≤ (g (σ y)).re := by
  let E := Fin (N+1) → ℂ
  let b : E → ℂ := fun y => ∑ i, star (x i) * y i
  have cb : Continuous b :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  let r : E → ℝ := fun y => max 0 (min 1 ((‖b y‖ - (1-2*s))/s))
  have cr : Continuous r := by unfold r; fun_prop
  have pr (y) : 0 ≤ r y := le_max_left _ _
  have lr (y) : r y ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have low (y) (h : ‖b y‖ < 1-2*s) : r y = 0 := by
    apply max_eq_left
    exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h.le) ps.le)
  have top (y) (h : 1-s ≤ ‖b y‖) : r y = 1 := by
    have hh : 1 ≤ (‖b y‖ - (1-2*s))/s := (le_div_iff₀ ps).mpr (by linarith)
    unfold r
    rw [min_eq_left hh,max_eq_right zero_le_one]
  let H : E → ℝ := fun y => ‖P (C ((b y)⁻¹ • y))‖ ^ 2
  let f : E → ℂ := fun y => ((r y * H y : ℝ) : ℂ)
  have hf (y) : (f y).re = r y * H y := Complex.ofReal_re _
  refine ⟨f,continuous_iff_continuousAt.mpr ?_,?_,?_,?_⟩
  · intro y
    by_cases hy : b y = 0
    · have nb : ∀ᶠ z in 𝓝 y, ‖b z‖ < 1-2*s :=
        cb.norm.continuousAt.eventually (gt_mem_nhds (by change ‖b y‖ < 1-2*s; rw [hy,norm_zero]; linarith))
      apply (show ContinuousAt (fun _ : E => (0:ℂ)) y from continuousAt_const).congr_of_eventuallyEq
      filter_upwards [nb] with z hz
      simp only [f,low z hz,zero_mul,Complex.ofReal_zero]
    · have cu : ContinuousAt (fun z : E => (b z)⁻¹ • z) y :=
        (cb.continuousAt.inv₀ hy).smul continuousAt_id
      have cH : ContinuousAt H y :=
        ((cp.continuousAt.comp (C.continuous.continuousAt.comp cu)).norm).pow 2
      exact Complex.continuous_ofReal.continuousAt.comp (cr.continuousAt.mul cH)
  · intro y _
    rw [hf]
    exact mul_nonneg (pr y) (sq_nonneg _)
  · intro y _
    dsimp only
    intro h
    rw [hf,top y h,one_mul]
    exact le_rfl
  · intro y hy
    rw [hf]
    by_cases hb : ‖b y‖ < 1-2*s
    · rw [low y hb,zero_mul]
      exact pg y hy
    obtain ⟨a,la,cy,eq⟩ := factor y hy
    let d := ∑ j, star (σ x j) * σ y j
    change b y = a * d at eq
    have hby : 1-2*s ≤ ‖b y‖ := le_of_not_gt hb
    have hd : 1-2*s ≤ ‖d‖ := by
      rw [eq,norm_mul] at hby
      exact hby.trans (mul_le_of_le_one_left (norm_nonneg _) la)
    have na : a ≠ 0 := by
      intro za
      rw [eq,za,zero_mul,norm_zero] at hby
      linarith
    have vital : C ((b y)⁻¹ • y) = d⁻¹ • σ y := by
      rw [map_smul,cy,smul_smul,eq,mul_inv_rev,mul_assoc,inv_mul_cancel₀ na,mul_one]
    have bound : H y ≤ (g (σ y)).re := by
      unfold H
      rw [vital]
      exact mg y hy hd
    exact (mul_le_of_le_one_left (show 0 ≤ H y from sq_nonneg _) (lr y)).trans bound

end

section
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2.PairCompact
open Set Filter
open scoped BigOperators Topology ContDiff

section Product
variable {n N r : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
    (e : Fin (n+1) × Fin (r+1) ≃ Fin (N+1))
    (hY : ∀ y, y ∈ Y ↔ ∃ x ∈ X, ∃ v : Fin (r+1) → ℂ, v ≠ 0 ∧
      ∀ i j k l, y (e (i,j),e (k,l)) = x (i,k) * projPt v (j,l))
    (P : HSpace N →L[ℝ] HSpace n)
    (hp : ∀ y i k, P y (i,k) = ∑ j, y (e (i,j),e (k,j)))

include hY hp

lemma factor_unit (hx : ProjAlg n X) {z : Fin (N+1) → ℂ}
    (hz : (∑ j, z j * star (z j)) = 1) (mz : projPt z ∈ Y) :
    ∃ u : Fin (n+1) → ℂ, (∑ i, u i * star (u i)) = 1 ∧
      projPt u ∈ X ∧ P (projPt z) = projPt u ∧
      ∃ v : Fin (r+1) → ℂ, ∀ i j, z (e (i,j)) = u i * v j := by
  obtain ⟨u,v,nu,nv,mx,h⟩ := factor_lift e hY hx (normsum_one_ne hz) mz
  obtain ⟨a,na,unit⟩ := unit_scale nu
  refine ⟨a • u,unit,by rwa [projPt_smul u na],?_,a⁻¹ • v,?_⟩
  · rw [projPt_smul u na]
    exact product_projection e nv h P hp
  · intro i j
    rw [h]
    simp only [Pi.smul_apply,smul_eq_mul]
    field_simp

/-- Exact transfer of weighted submean data through the first projection.
At squared scale 2s the integrated cost grows by exactly 2^(k+1). -/
lemma project_submean (hx : ProjAlg n X) {s : ℝ} {k : ℕ} (ps : 0 < s) (ls : 2*s < 1)
    (S : Set (Fin (N+1) → ℂ)) (L : ((Fin (N+1) → ℂ) → ℂ) →ₗ[ℂ] ℂ)
    (w : (Fin (N+1) → ℂ) → ℝ)
    (unit : ∀ x ∈ S, (∑ i, x i * star (x i)) = 1 ∧ projPt x ∈ Y)
    (pos : ∀ f : (Fin (N+1) → ℂ) → ℂ, Continuous f →
      (∀ x ∈ S, 0 ≤ (f x).re) → 0 ≤ (L f).re)
    (cw : Continuous w) (pw : ∀ x ∈ S, 0 ≤ w x)
    (localmean : ∀ x ∈ S, ∀ Q : (Fin (N+1) → ℂ) → ℂ, Differentiable ℂ Q →
      ∀ g : (Fin (N+1) → ℂ) → ℂ, Continuous g → (∀ y ∈ S, 0 ≤ (g y).re) →
        (∀ y ∈ S, let b := ∑ i, star (x i) * y i; 1-s ≤ ‖b‖ → ‖Q (b⁻¹ • y)‖ ^ 2 ≤ (g y).re) →
        s ^ k * ‖Q x‖ ^ 2 ≤ w x * (L g).re) :
    ∃ (T : Set (Fin (n+1) → ℂ)) (M : ((Fin (n+1) → ℂ) → ℂ) →ₗ[ℂ] ℂ)
      (W : (Fin (n+1) → ℂ) → ℝ),
      (∀ z ∈ T, (∑ i, z i * star (z i)) = 1 ∧ projPt z ∈ X) ∧
      (∀ z ∈ S, ∃ u ∈ T, projPt u = P (projPt z)) ∧
      (∀ g : (Fin (n+1) → ℂ) → ℂ, Continuous g → (∀ z ∈ T, 0 ≤ (g z).re) → 0 ≤ (M g).re) ∧
      Continuous W ∧ (∀ x ∈ T, 0 ≤ W x) ∧
      2*s * (M (fun z => (W z : ℂ))).re = 2^(k+1) * (s * (L (fun z => (w z : ℂ))).re) ∧
      ∀ x ∈ T, ∀ Q : (Fin (n+1) → ℂ) → ℂ, Differentiable ℂ Q →
      ∀ g : (Fin (n+1) → ℂ) → ℂ, Continuous g → (∀ y ∈ T, 0 ≤ (g y).re) →
        (∀ y ∈ T, let b := ∑ i, star (x i) * y i; 1-2*s ≤ ‖b‖ → ‖Q (b⁻¹ • y)‖ ^ 2 ≤ (g y).re) →
        (2*s) ^ k * ‖Q x‖ ^ 2 ≤ W x * (M g).re := by
  classical
  choose! u hu using fun x (mx : x ∈ S) =>
    factor_unit e hY P hp hx (unit x mx).1 (unit x mx).2
  obtain ⟨σ,M,V,phase,pm,cV,vw,cost,tr⟩ := transport_weight
    (fun x mx => (unit x mx).1) L pos w cw pw u (fun x mx => (hu x mx).1)
  have normalized (x) (mx : x ∈ S) : (∑ i, σ x i * star (σ x i)) = 1 := by
    obtain ⟨a,ha,ea⟩ := phase x mx
    rw [ea]
    exact circle_invariant (hu x mx).1 ha
  have same (x) (mx : x ∈ S) : projPt (σ x) = projPt (u x) := by
    obtain ⟨a,ha,ea⟩ := phase x mx
    rw [ea]
    exact projPt_smul _ (norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero))
  have rep (x) (mx : x ∈ S) :
      ∃ v : Fin (r+1) → ℂ, (∑ j, v j * star (v j)) = 1 ∧
        ∀ i j, x (e (i,j)) = σ x i * v j := by
    obtain ⟨a,ha,ea⟩ := phase x mx
    have na : a ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
    obtain ⟨v,ev⟩ := (hu x mx).2.2.2
    have eq (i j) : x (e (i,j)) = σ x i * (a⁻¹ • v) j := by
      rw [ev,ea]
      simp only [Pi.smul_apply,smul_eq_mul]
      field_simp
    exact ⟨_,paired_right_unit e eq (unit x mx).1 (normalized x mx),eq⟩
  let W := fun z => (2:ℝ)^k * V z
  refine ⟨σ '' S,M,W,?_,?_,?_,continuous_const.mul cV,?_,?_,?_⟩
  · rintro _ ⟨x,mx,rfl⟩
    exact ⟨normalized x mx,by rw [same x mx]; exact (hu x mx).2.1⟩
  · intro x mx
    exact ⟨_,mem_image_of_mem σ mx,(same x mx).trans (hu x mx).2.2.1.symm⟩
  · intro g cg pg
    exact pm g cg (fun x mx => pg _ (mem_image_of_mem σ mx))
  · rintro _ ⟨x,mx,rfl⟩
    unfold W
    rw [vw x mx]
    exact mul_nonneg (by positivity) (pw x mx)
  · have eq : (fun z => (W z : ℂ)) = Complex.ofReal ((2:ℝ)^k) • (fun z => (V z : ℂ)) := by
      funext z
      simp [W]
    rw [eq,map_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
      zero_mul,sub_zero,cost,pow_succ]
    ring
  · rintro _ ⟨x,mx,rfl⟩ Q dQ g cg pg mg
    obtain ⟨C,center,fac⟩ := contraction e σ rep x mx
    obtain ⟨f,cf,pf,mf,le⟩ := smaller_cap ps ls x σ C fac Q dQ.continuous g
      (fun y my => pg _ (mem_image_of_mem σ my)) (fun y my => mg _ (mem_image_of_mem σ my))
    have mean := localmean x mx (Q ∘ C) (dQ.comp C.differentiable) f cf pf mf
    rw [Function.comp_apply,center] at mean
    have h := mean.trans (mul_le_mul_of_nonneg_left (tr f g cf cg le) (pw x mx))
    unfold W
    rw [vw x mx,mul_pow,mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)

end Product
end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2.PairCompact
open Set Filter Function
open scoped BigOperators Topology ContDiff

section Tangents

variable {n d : ℕ} {X : Set (HSpace n)}

lemma lift_differentiable {U : Set (HChartSpace d)} {g : HChartSpace d → Fin (n+1) → ℂ}
    (h : HolLiftInto X U g) {u} (hu : u ∈ U) :
    DifferentiableAt ℝ (fun v => projPt (g v)) u := by
  have d : DifferentiableAt ℝ g u :=
    (h.2.1.differentiableAt (h.1.mem_nhds hu)).restrictScalars ℝ
  have coord := differentiableAt_pi.mp d
  have bar (i : Fin (n+1)) : DifferentiableAt ℝ (fun v => star (g v i)) u :=
    Complex.conjCLE.differentiableAt.comp u (coord i)
  apply differentiableAt_pi.mpr
  intro p
  simp only [projPt, div_eq_mul_inv]
  exact ((coord p.1).mul (bar p.2)).mul
    ((DifferentiableAt.fun_sum (𝕜:=ℝ) (u:=Finset.univ)
      (A:=fun i v => g v i * star (g v i)) (fun i _ => (coord i).mul (bar i))).inv
      (normSum_ne_zero' (h.2.2 u hu).1))

/-- The tangent condition stated only in terms of charts of dimension d
also applies to maps with a larger source. A continuous inverse on X
suffices, since the differential of the forward chart is split injective. -/
lemma closed_on_plots {j : ℕ} (hx : SmoothProj n d X) {β : AmbientForm (HSpace n) j}
    (closed : ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
      HolLiftInto X U g → ∀ u ∈ U,
        let Q := fun v => projPt (g v)
        let D := fderiv ℝ Q u
        ∀ v : Fin (j+1) → HChartSpace d, extDeriv β (Q u) (fun i => D (v i)) = 0)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → HSpace n} {t : E} (dA : DifferentiableAt ℝ A t)
    (mA : ∀ᶠ z in 𝓝 t, A z ∈ X) (v : Fin (j+1) → E) :
    extDeriv β (A t) (fun i => fderiv ℝ A t (v i)) = 0 := by
  obtain ⟨U,V,g,h,hg,ov,mv,img,ch,left,reg⟩ := hx.2.2 (A t) mA.self_of_nhds
  let q := fun b => projPt (g b)
  let B := h ∘ A
  have m : ∀ᶠ z in 𝓝 t, A z ∈ X ∩ V :=
    mA.and (dA.continuousAt.eventually (ov.mem_nhds mv))
  have local_inv (x) (mx : x ∈ X ∩ V) : h x ∈ U ∧ q (h x) = x := by
    rw [← img] at mx
    obtain ⟨a,ma,rfl⟩ := mx
    rw [left a ma]
    exact ⟨ma,rfl⟩
  have mt : B t ∈ U := (local_inv _ m.self_of_nhds).1
  have cb : ContinuousAt B t := by
    have td : Tendsto A (𝓝 t) (𝓝[X ∩ V] A t) :=
      tendsto_nhdsWithin_iff.mpr ⟨dA.continuousAt,m⟩
    exact (ch (A t) m.self_of_nhds).tendsto.comp td
  have da : HasFDerivAt q (fderiv ℝ q (B t)) (B t) :=
    (lift_differentiable hg mt).hasFDerivAt
  have germ : q ∘ B =ᶠ[𝓝 t] A := m.mono (fun _ my => (local_inv _ my).2)
  let D := fderiv ℝ q (B t)
  obtain ⟨l,hl⟩ := D.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (reg _ mt))
  let L : HSpace n →L[ℝ] HChartSpace d := l.toContinuousLinearMap
  have il : LeftInverse L D := fun x => DFunLike.congr_fun hl x
  have db := HasFDerivAt.of_comp_of_leftInverse cb da dA.hasFDerivAt germ il
  have eq : fderiv ℝ A t = D.comp (L.comp (fderiv ℝ A t)) :=
    ((da.comp t db).congr_of_eventuallyEq germ.symm).fderiv
  rw [eq,← (local_inv _ m.self_of_nhds).2]
  exact closed U g hg (B t) mt (fun i => L (fderiv ℝ A t (v i)))

end Tangents
end

section
open OMA.S_wp_hodge_conjecture
open Set Filter Function
open scoped BigOperators Topology ContDiff

section Pullback
variable {n N d m j k : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}

lemma smooth_pull (P : HSpace N →L[ℝ] HSpace n) {β : AmbientForm (HSpace n) j}
    (sm : ∀ a : ℕ, ContDiff ℝ a β) (a : ℕ) :
    ContDiff ℝ a (fun x => (β (P x)).compContinuousLinearMap P) := by
  let U : (HSpace n [⋀^Fin j]→L[ℝ] ℂ) →L[ℝ] (HSpace N [⋀^Fin j]→L[ℝ] ℂ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM P
  exact U.contDiff.comp ((sm a).comp P.contDiff)

lemma pull_exterior (P : HSpace N →L[ℝ] HSpace n) {β : AmbientForm (HSpace n) j}
    (sm : ∀ a : ℕ, ContDiff ℝ a β) (x : HSpace N) :
    extDeriv (fun z => (β (P z)).compContinuousLinearMap P) x =
      (extDeriv β (P x)).compContinuousLinearMap P := by
  have hp : ContDiffAt ℝ ∞ P x := P.contDiff.contDiffAt
  simpa only [ContinuousLinearMap.fderiv] using
    extDeriv_pullback ((sm 1).differentiable one_ne_zero (P x)) hp (by simp; decide)

lemma pulled_closed (P : HSpace N →L[ℝ] HSpace n) (pm : MapsTo P Y X)
    (hx : SmoothProj n d X) {β : AmbientForm (HSpace n) j}
    (sm : ∀ a : ℕ, ContDiff ℝ a β)
    (closed : ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
      HolLiftInto X U g → ∀ u ∈ U,
        let Q := fun v => projPt (g v)
        let D := fderiv ℝ Q u
        ∀ v : Fin (j+1) → HChartSpace d, extDeriv β (Q u) (fun i => D (v i)) = 0)
    (U : Set (HChartSpace m)) (g : HChartSpace m → (Fin (N+1) → ℂ))
    (hg : HolLiftInto Y U g) (u) (hu : u ∈ U) (v : Fin (j+1) → HChartSpace m) :
    extDeriv (fun z => (β (P z)).compContinuousLinearMap P) (projPt (g u))
      (fun i => fderiv ℝ (fun t => projPt (g t)) u (v i)) = 0 := by
  let Q := fun t => projPt (g t)
  have dq : DifferentiableAt ℝ Q u := lift_differentiable hg hu
  have mem : ∀ᶠ t in 𝓝 u, (P ∘ Q) t ∈ X :=
    Filter.mem_of_superset (hg.1.mem_nhds hu) (fun t mt => pm (hg.2.2 _ mt).2)
  have h := closed_on_plots hx closed (P.differentiableAt.comp u dq) mem v
  rw [fderiv_comp u P.differentiableAt dq,P.fderiv] at h
  rw [pull_exterior P sm]
  exact h

/-- Pull back both the closedness and the type character along the
constant section. A split projection enlarges the test domain, keeping
the original complex scalar action on all tangent arguments. -/
lemma section_type {r : ℕ} (e : Fin (n+1) × Fin (r+1) ≃ Fin (N+1))
    (J : HSpace n →L[ℝ] HSpace N) (jm : MapsTo J X Y)
    (hj : ∀ u : Fin (n+1) → ℂ,
      J (projPt u) = projPt (fun b => u (e.symm b).1))
    (p : HChartSpace m →L[ℂ] HChartSpace d) (a : HChartSpace d →L[ℂ] HChartSpace m)
    (inv : LeftInverse p a) {α : AmbientForm (HSpace N) (2*k)}
    (hw : OffDiagonalTest Y m k α) :
    OffDiagonalTest X d k (fun z => (α (J z)).compContinuousLinearMap J) := by
  obtain ⟨sm,b,c,deg,ne,tests⟩ := hw
  refine ⟨smooth_pull J sm,b,c,deg,ne,?_⟩
  intro U g hg u hu
  let G := fun t i => g (p t) (e.symm i).1
  let A := fun t => projPt (g t)
  let B := fun t => projPt (G t)
  have full : B = J ∘ A ∘ p := funext fun t => (hj (g (p t))).symm
  have hG : HolLiftInto Y (p ⁻¹' U) G := by
    refine ⟨hg.1.preimage p.continuous,?_,?_⟩
    · have diff : DifferentiableOn ℂ (g ∘ p) (p ⁻¹' U) :=
        hg.2.1.comp p.differentiable.differentiableOn (fun _ h => h)
      apply differentiableOn_pi.mpr
      intro i
      exact differentiableOn_pi.mp diff (e.symm i).1
    · intro t ht
      obtain ⟨nz,mz⟩ := hg.2.2 _ ht
      constructor
      · obtain ⟨i,hi⟩ := coord_ne nz
        intro z
        have h := congrFun z (e (i,0))
        simp only [G,e.symm_apply_apply,Pi.zero_apply] at h
        exact hi h
      · exact (hj _ ▸ jm mz)
  have ma : a u ∈ p ⁻¹' U := by change p (a u) ∈ U; rwa [inv u]
  have same : B (a u) = J (A u) := by rw [full,comp_apply,comp_apply,inv u]
  have da : DifferentiableAt ℝ A u := lift_differentiable hg hu
  have de : HasFDerivAt A (fderiv ℝ A u) (p (a u)) := by rw [inv u]; exact da.hasFDerivAt
  have formula (v : HChartSpace d) :
      fderiv ℝ B (a u) (a v) = J (fderiv ℝ A u v) := by
    have dp : HasFDerivAt p (p.restrictScalars ℝ) (a u) :=
      (p.hasFDerivAt (x:=a u)).restrictScalars ℝ
    rw [full,(J.hasFDerivAt.comp (a u) (de.comp (a u) dp)).fderiv]
    change J (fderiv ℝ A u (p (a v))) = _
    rw [inv v]
  obtain ⟨closed,rot⟩ := tests _ _ hG (a u) ma
  constructor
  · intro v
    have h : extDeriv α (B (a u)) (fun i => fderiv ℝ B (a u) (a (v i))) = 0 :=
      closed (fun i => a (v i))
    simp only [same,formula] at h
    rw [pull_exterior J sm]
    exact h
  · intro z hz v
    have h : α (B (a u)) (fun i => fderiv ℝ B (a u) (z • a (v i))) =
        (z ^ b * star z ^ c) * α (B (a u)) (fun i => fderiv ℝ B (a u) (a (v i))) :=
      rot z hz (fun i => a (v i))
    simp only [same,← map_smul a,formula] at h
    exact h

end Pullback
end

section

open OMA.S_wp_hodge_conjecture
open Set Filter Function MeasureTheory
open scoped BigOperators Topology ContDiff

/-! The simplex coordinate and null-frontier arguments adapt the cited
Apache 2.0 proofs of @William7743 and @tharunekam. The boundary argument
adapts @jangsa's subdivision file. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76e85e0e2cfe8179e7a271b1e6e649757e341417/proofs/wp-hodge-conjecture.R1.H2.R1.H2.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76e85e0e2cfe8179e7a271b1e6e649757e341417/proofs/wp-hodge-conjecture.R1.H3.R3.H1.lean
section ChainMaps
variable {n N j : ℕ}

lemma interior_ae (j : ℕ) :
    ∀ᵐ t ∂volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex j),
      t ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j) := by
  let T := OMA.S_wp_hodge_conjecture.stdSimplex j
  have cl : IsClosed T := by
    have h : T = (⋂ i : Fin j, {x : Param j | 0 ≤ x i}) ∩
        {x : Param j | ∑ i, x i ≤ 1} := by
      ext x
      simp [T,OMA.S_wp_hodge_conjecture.stdSimplex]
    rw [h]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const)
  have cv : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    constructor
    · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
      exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
        (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simpa using hab.le)
  rw [ae_restrict_iff' cl.measurableSet]
  have hf : ∀ᵐ x : Param j, x ∉ frontier T := by
    rw [ae_iff]
    simpa using cv.addHaar_frontier volume
  exact hf.mono fun _ h hx => by
    by_contra hn
    exact h ⟨subset_closure hx,hn⟩

lemma extension_value {s : Simplex j (HSpace n)} (hs : IsSmoothSimplex s)
    (u : Param j) (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) :
    ∃ t : BarySimplex j, (fun i => t.val i.succ) = u ∧ simplexExtension s u = s t := by
  let t : BarySimplex j :=
    ⟨Fin.cons (1 - ∑ i, u i) u, fun i => Fin.cases (sub_nonneg.mpr hu.2)
      (fun i => hu.1 i) i, by
        simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
        exact sub_add_cancel _ _⟩
  have eq : (fun i => t.val i.succ) = u := by
    funext i
    exact Fin.cons_succ (α:=fun _ : Fin (j+1) => ℝ) (1 - ∑ b, u b) u i
  refine ⟨t,eq,?_⟩
  rw [simplexExtension,dif_pos hs,← eq]
  exact hs.choose_spec.2 t

variable (J : HSpace n →L[ℝ] HSpace N)

lemma image_smooth {s : Simplex j (HSpace n)} (hs : IsSmoothSimplex s) :
    IsSmoothSimplex ((⟨J,J.continuous⟩ : C(HSpace n,HSpace N)).comp s) := by
  obtain ⟨g,sg,hg⟩ := hs
  exact ⟨J ∘ g,fun k => J.contDiff.comp (sg k),fun t => congrArg J (hg t)⟩

lemma natural_simplex {s : Simplex j (HSpace n)} (hs : IsSmoothSimplex s)
    (α : AmbientForm (HSpace N) j) :
    simplexPeriod α ((⟨J,J.continuous⟩ : C(HSpace n,HSpace N)).comp s) =
      simplexPeriod (fun z => (α (J z)).compContinuousLinearMap J) s := by
  let K : C(HSpace n,HSpace N) := ⟨J,J.continuous⟩
  have ds : Differentiable ℝ (simplexExtension s) := by
    rw [simplexExtension,dif_pos hs]
    exact (hs.choose_spec.1 1).differentiable one_ne_zero
  unfold simplexPeriod
  apply integral_congr_ae
  filter_upwards [interior_ae j] with u hu
  have germ : simplexExtension (K.comp s) =ᶠ[𝓝 u] J ∘ simplexExtension s := by
    filter_upwards [isOpen_interior.mem_nhds hu] with v hv
    obtain ⟨t,eq,val⟩ := extension_value hs v (interior_subset hv)
    have it : IsSmoothSimplex (K.comp s) := image_smooth J hs
    have im : simplexExtension (K.comp s) v = (K.comp s) t := by
      rw [simplexExtension,dif_pos it,← eq]
      exact it.choose_spec.2 t
    rw [im,comp_apply,val]
    rfl
  change α (simplexExtension (K.comp s) u)
    (fun i => fderiv ℝ (simplexExtension (K.comp s)) u (Pi.single i (1:ℝ))) = _
  rw [germ.eq_of_nhds,germ.fderiv_eq,fderiv_comp u J.differentiableAt (ds u),J.fderiv]
  rfl

lemma push_cycle (c : Chain j (HSpace n)) (hc : IsCycle c) :
    IsCycle (Finsupp.mapDomain
      (fun s => (⟨J,J.continuous⟩ : C(HSpace n,HSpace N)).comp s) c) := by
  let K : C(HSpace n,HSpace N) := ⟨J,J.continuous⟩
  let push (m : ℕ) := Finsupp.lmapDomain ℚ ℚ (fun s : Simplex m (HSpace n) => K.comp s)
  have single (m : ℕ) (s : Simplex m (HSpace n)) (q : ℚ) :
      push m (Finsupp.single s q) = Finsupp.single (K.comp s) q := Finsupp.mapDomain_single
  have face {a : ℕ} (m : ℕ) (s : Simplex (m+1) (HSpace a)) (q : ℚ) :
      boundary m (Finsupp.single s q) =
        q • ∑ i : Fin (m+2), Finsupp.single (simplexFace s i) ((-1:ℚ)^i.val) := by
    simp [boundary]
  have eq (m : ℕ) (b : Chain (m+1) (HSpace n)) :
      boundary m (push _ b) = push m (boundary m b) := by
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx,hy]
    | single s q =>
      rw [single,face,face,map_smul,map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [single]
      rfl
  cases j with
  | zero => trivial
  | succ m =>
    change boundary m c = 0 at hc
    change boundary m (push _ c) = 0
    rw [eq,hc,map_zero]

lemma image_cycle {X : Set (HSpace n)} {Y : Set (HSpace N)} (jm : MapsTo J X Y)
    {c : Chain j (HSpace n)} (hc : ChainIn X c) (sc : IsSmoothChain c) (zc : IsCycle c) :
    ∃ b : Chain j (HSpace N), ChainIn Y b ∧ IsSmoothChain b ∧ IsCycle b ∧
      ∀ α : AmbientForm (HSpace N) j,
        period α b = period (fun z => (α (J z)).compContinuousLinearMap J) c := by
  classical
  let K : C(HSpace n,HSpace N) := ⟨J,J.continuous⟩
  let T := fun s : Simplex j (HSpace n) => K.comp s
  let b := Finsupp.mapDomain T c
  have source (s) (hs : b s ≠ 0) : ∃ t, c t ≠ 0 ∧ T t = s := by
    have mem : s ∈ (Finsupp.mapDomain T c).support := Finsupp.mem_support_iff.mpr hs
    obtain ⟨t,mt,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support mem)
    exact ⟨t,Finsupp.mem_support_iff.mp mt,rfl⟩
  refine ⟨b,?_,?_,push_cycle J c zc,?_⟩
  · intro s hs y
    obtain ⟨t,ht,rfl⟩ := source s hs
    exact jm (hc t ht y)
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := source s hs
    exact image_smooth J (sc t ht)
  · intro α
    unfold period b
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
    apply Finsupp.sum_congr
    intro s hs
    exact congrArg (fun v => (c s : ℂ) * v)
      (natural_simplex J (sc _ (Finsupp.mem_support_iff.mp hs)) α)

end ChainMaps
end

section
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2.PairCompact
open Set Filter Function
open scoped BigOperators Topology ContDiff

section Product
variable {n d N r k : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}

lemma split_coordinates (d r : ℕ) :
    ∃ (p : HChartSpace (d+r) →L[ℂ] HChartSpace d)
      (a : HChartSpace d →L[ℂ] HChartSpace (d+r)), LeftInverse p a := by
  let A : HChartSpace (d+r) ≃L[ℂ] HChartSpace d × HChartSpace r :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [HChartSpace])).toContinuousLinearEquiv
  let p := (ContinuousLinearMap.fst ℂ (HChartSpace d) (HChartSpace r)).comp A.toContinuousLinearMap
  let a := A.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ (HChartSpace d) (HChartSpace r))
  refine ⟨p,a,fun x => ?_⟩
  change (A (A.symm (x,0))).1 = x
  rw [A.apply_symm_apply]

lemma product_index (n r : ℕ) : ∃ N : ℕ, Nonempty (Fin (n+1) × Fin (r+1) ≃ Fin (N+1)) := by
  refine ⟨n*(r+1)+r,Fintype.card_eq.mp ?_⟩
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  ring

variable (e : Fin (n+1) × Fin (r+1) ≃ Fin (N+1))
    (hY : ∀ y, y ∈ Y ↔ ∃ x ∈ X, ∃ v : Fin (r+1) → ℂ, v ≠ 0 ∧
      ∀ i j k l, y (e (i,j),e (k,l)) = x (i,k) * projPt v (j,l))

include hY in
lemma product_maps :
    ∃ (P : HSpace N →L[ℝ] HSpace n) (J : HSpace n →L[ℝ] HSpace N),
      (∀ y i k, P y (i,k) = ∑ j, y (e (i,j),e (k,j))) ∧
      (∀ u : Fin (n+1) → ℂ, J (projPt u) = projPt (fun b => u (e.symm b).1)) ∧
      LeftInverse P J ∧ MapsTo P Y X ∧ MapsTo J X Y := by
  let v : Fin (r+1) → ℂ := fun _ => 1
  have nv : v ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  let J : HSpace n →L[ℝ] HSpace N :=
    ContinuousLinearMap.pi fun p => projPt v ((e.symm p.1).2,(e.symm p.2).2) •
      ContinuousLinearMap.proj (R:=ℝ) ((e.symm p.1).1,(e.symm p.2).1)
  let P : HSpace N →L[ℝ] HSpace n :=
    ContinuousLinearMap.pi fun a => ∑ j,
      ContinuousLinearMap.proj (R:=ℝ) (e (a.1,j),e (a.2,j))
  have pj (x : HSpace n) (i j k l) :
      J x (e (i,j),e (k,l)) = x (i,k) * projPt v (j,l) := by
    simp only [J,ContinuousLinearMap.pi_apply,smul_apply,ContinuousLinearMap.proj_apply,
      e.symm_apply_apply,smul_eq_mul]
    exact mul_comm _ _
  have pp (y : HSpace N) (i k) : P y (i,k) = ∑ j, y (e (i,j),e (k,j)) := by
    simp only [P,ContinuousLinearMap.pi_apply,sum_apply,ContinuousLinearMap.proj_apply]
  refine ⟨P,J,pp,?_,?_,?_,?_⟩
  · intro u
    funext p
    rcases p with ⟨a,b⟩
    obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective a
    obtain ⟨⟨k,l⟩,rfl⟩ := e.surjective b
    rw [pj]
    simpa only [v,mul_one] using (segre_entry e u v i j k l).symm
  · intro x
    funext p
    rcases p with ⟨i,k⟩
    rw [pp]
    simp only [pj,← Finset.mul_sum,proj_tr nv,mul_one]
  · intro y my
    obtain ⟨x,mx,w,nw,rep⟩ := (hY _).mp my
    suffices P y = x from this.symm ▸ mx
    funext p
    rcases p with ⟨i,k⟩
    rw [pp]
    simp only [rep,← Finset.mul_sum,proj_tr nw,mul_one]
  · intro x mx
    exact (hY _).mpr ⟨x,mx,v,nv,pj x⟩

lemma section_cycle {m : ℕ}
    (P : HSpace N →L[ℝ] HSpace n) (J : HSpace n →L[ℝ] HSpace N)
    (hj : ∀ u : Fin (n+1) → ℂ, J (projPt u) = projPt (fun b => u (e.symm b).1))
    (inv : LeftInverse P J) (jm : MapsTo J X Y) (dim : m = d+r)
    (c : Chain (2*k) (HSpace n)) (hc : ChainIn X c) (sc : IsSmoothChain c) (zc : IsCycle c)
    (diag : ∀ α, OffDiagonalTest X d k α → period α c = 0) :
    ∃ b : Chain (2*k) (HSpace N), ChainIn Y b ∧ IsSmoothChain b ∧ IsCycle b ∧
      (∀ α, OffDiagonalTest Y m k α → period α b = 0) ∧
      ∀ β : AmbientForm (HSpace n) (2*k),
        period (fun z => (β (P z)).compContinuousLinearMap P) b = period β c := by
  subst m
  obtain ⟨p,a,left⟩ := split_coordinates d r
  obtain ⟨b,hb,sb,zb,nat⟩ := image_cycle J jm hc sc zc
  refine ⟨b,hb,sb,zb,?_,?_⟩
  · intro α hα
    rw [nat]
    exact diag _ (section_type e J jm hj p a left hα)
  · intro β
    rw [nat]
    congr 1
    funext z
    ext v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,Function.comp_def,inv _]

end Product
end

section
open OMA.S_wp_hodge_conjecture
open Set Filter Function MeasureTheory
open scoped BigOperators Topology ContDiff

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8e452635c538ca1b6c0af88a1b4cda4b0a6ccf53/proofs/wp-hodge-conjecture.R1.H3.R1.H2.R2.H1.R1.H2.lean
-- Credit: @William7743
section Scaling
variable {n p : ℕ}
lemma sp_smul (a : ℝ) (P : AmbientForm (HSpace n) p) (s : Simplex p (HSpace n)) :
    simplexPeriod (a • P) s = (a : ℂ) * simplexPeriod P s := by
  unfold simplexPeriod
  change (∫ x in OMA.S_wp_hodge_conjecture.stdSimplex p, a •
    P (simplexExtension s x) (fun i => fderiv ℝ (simplexExtension s) x (Pi.single i (1:ℝ)))) = _
  rw [integral_smul,Complex.real_smul]

lemma scale_period (a : ℝ) (P : AmbientForm (HSpace n) p) (c : Chain p (HSpace n)) :
    period (a • P) c = (a : ℂ) * period P c := by
  simp only [period, Finsupp.sum, sp_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => mul_left_comm _ _ _
end Scaling

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1.H1 := by
  classical
  intro geo product n d X hx k lo hi c hc sc zc diag δ pd
  let r := 2*k-d
  have dim : 2*k = d+r := by unfold r; omega
  obtain ⟨N,⟨e⟩⟩ := product_index n r
  let Y : Set (HSpace N) := {y | ∃ x ∈ X, ∃ v : Fin (r+1) → ℂ, v ≠ 0 ∧
    ∀ i j k l, y (e (i,j),e (k,l)) = x (i,k) * projPt v (j,l)}
  have hy : ∀ y, y ∈ Y ↔ ∃ x ∈ X, ∃ v : Fin (r+1) → ℂ, v ≠ 0 ∧
      ∀ i j k l, y (e (i,j),e (k,l)) = x (i,k) * projPt v (j,l) := fun _ => Iff.rfl
  have sy : SmoothProj N (2*k) Y := by rw [dim]; exact product n N d r X hx e Y hy
  obtain ⟨P,J,hp,hj,inv,pm,jm⟩ := product_maps e hy
  obtain ⟨b,hb,sb,zb,db,per⟩ := section_cycle e P J hj inv jm dim c hc sc zc diag
  let D := (2:ℝ)^(k+1)
  have pD : 0 < D := by unfold D; positivity
  obtain ⟨a,pa,takeData⟩ := geo N k Y sy (by omega) b hb sb zb db (δ/D) (div_pos pd pD)
  refine ⟨min (2*a) 1,lt_min (by positivity) one_pos,?_⟩
  intro t pt lt F hF
  let s := t/2
  have pos : 0 < s := half_pos pt
  have eq : 2*s = t := by unfold s; ring
  have sm : s < a := by linarith [(lt_min_iff.mp lt).1]
  have ls : 2*s < 1 := eq.trans_lt (lt_min_iff.mp lt).2
  let C := ‖P‖^(2*k) + 1
  have pC : 0 < C := by unfold C; positivity
  let γ : AmbientForm (HSpace n) (2*k) → AmbientForm (HSpace N) (2*k) :=
    fun β => C⁻¹ • (fun z => (β (P z)).compContinuousLinearMap P)
  obtain ⟨S,L,w,unit,hit,pL,cw,pw,cost,subm⟩ := takeData s pos sm (F.image γ) (by
    intro α mα
    obtain ⟨β,mβ,rfl⟩ := Finset.mem_image.mp mα
    obtain ⟨nb,db,cl,nz⟩ := hF β mβ
    refine ⟨?_,?_,?_,?_⟩
    · intro z mz
      rw [show γ β z = C⁻¹ • (β (P z)).compContinuousLinearMap P from rfl,
          norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pC),inv_mul_le_iff₀ pC,mul_one]
      apply ((β (P z)).norm_compContinuousLinearMap_le P).trans
      rw [Fintype.card_fin]
      exact (mul_le_of_le_one_left (by positivity) (nb _ (pm mz))).trans (le_add_of_nonneg_right zero_le_one)
    · exact fun q => (contDiff_const (c:=C⁻¹)).smul (smooth_pull P db q)
    · intro U g hg u mu
      dsimp only
      intro v
      unfold γ
      rw [extDeriv_smul]
      change C⁻¹ • (extDeriv (fun z => (β (P z)).compContinuousLinearMap P) (projPt (g u))
        (fun i => fderiv ℝ (fun z => projPt (g z)) u (v i))) = 0
      rw [pulled_closed P pm hx db cl U g hg u mu v,smul_zero]
    · unfold γ
      rw [scale_period,per β]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr pC).ne') nz)
  obtain ⟨T,M,W,norm,realizes,pm',cW,pW,budget,mean⟩ :=
    project_submean e hy P hp hx.1 pos ls S L w unit pL cw pw subm
  rw [← eq]
  refine ⟨T,M,W,norm,?_,pm',cW,pW,?_,mean⟩
  · intro β mβ
    obtain ⟨z,mz,hz⟩ := hit (γ β) (Finset.mem_image_of_mem γ mβ)
    obtain ⟨u,mu,same⟩ := realizes z mz
    refine ⟨u,mu,?_⟩
    intro h
    apply hz
    apply ContinuousAlternatingMap.ext
    intro v
    change C⁻¹ • β (P (projPt z)) (P ∘ v) = 0
    rw [← same,h]
    exact smul_zero _
  · rw [budget]
    exact (lt_div_iff₀' pD).mp cost

end

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1
