import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# A local submean criterion for the high-dimensional weighted rank step

Credit: @William7743. Original projective formulation by @Hennyrick,
first reduction by @AnilAlapati, upper range by @jimmyvosika and weighted
rank criterion by @William7743.

This is a conditional implication. Hypothesis H1 concerns scalar holomorphic
tests for a single cycle at one scale. The integrated local cost may grow,
subject only to a subcritical rate. H2 is finite generation of period
readings on a compact smooth projective manifold. Neither hypothesis uses
a bound on the dimension of polynomial evaluations.

Sum the positive functionals, dualize the finite Gram map algebraically,
and estimate its trace by integrating separately against each functional.
The normalization of a local lifted polynomial costs at most a factor two.
Choose one scale before the finite panel, and take the exact row space.
-/

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators ComplexConjugate
namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1

/-- A local mean inequality for each cycle, with integrated cost o(1/t).
The argument of the holomorphic test is the affine representative in the
chart centred at x. Here t is the scale of the squared distance. The
functional is required to be positive only on continuous tests. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, d ≤ 2*k → k+2 ≤ d →
  ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ α, OffDiagonalTest X d k α → period α c = 0) →
  ∀ δ : ℝ, 0 < δ → ∃ a : ℝ, 0 < a ∧
  ∀ t : ℝ, 0 < t → t < a →
  ∀ F : Finset (AmbientForm (HSpace n) (2*k)), (∀ β ∈ F,
    (∀ z ∈ X, ‖β z‖ ≤ 1) ∧ (∀ r : ℕ, ContDiff ℝ r β) ∧
    (∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
        HolLiftInto X U g → ∀ u ∈ U,
          let Q := fun v => projPt (g v)
          let D := fderiv ℝ Q u
          ∀ v : Fin (2*k+1) → HChartSpace d,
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

/-- Finite generation of period readings on a compact smooth projective
manifold. The collection of smooth cycles is arbitrary. -/
def H2 : Prop :=
  ∀ (n d j : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ A : Set (Chain j (HSpace n)),
    (∀ c ∈ A, ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c) →
    ∃ B : Finset (Chain j (HSpace n)), (∀ c ∈ B, c ∈ A) ∧
    ∀ β : AmbientForm (HSpace n) j, (∀ r : ℕ, ContDiff ℝ r β) →
      (∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
        HolLiftInto X U g → ∀ u ∈ U,
          let Q := fun v => projPt (g v)
          let D := fderiv ℝ Q u
          ∀ v : Fin (j+1) → HChartSpace d,
            extDeriv β (Q u) (fun i => D (v i)) = 0) →
      (∃ c ∈ A, period β c ≠ 0) → ∃ c ∈ B, period β c ≠ 0

section Trace
variable {E J I : Type} [TopologicalSpace E] [Fintype J] [Fintype I]

/-- The diagonal estimate is only needed on the part governed by each
functional. The coefficient in the evaluation inequality is integrated
against that same functional. -/
lemma trace_bound (S : I → Set E) (L : I → (E → ℂ) →ₗ[ℂ] ℂ)
    (pos : ∀ i, ∀ g : E → ℂ, Continuous g → (∀ x ∈ S i, 0 ≤ (g x).re) → 0 ≤ (L i g).re)
    (w : I → E → ℝ) (cw : ∀ i, Continuous (w i)) (pw : ∀ i, ∀ x ∈ S i, 0 ≤ w i x)
    (q : (J → ℂ) →ₗ[ℂ] (E → ℂ)) (cq : ∀ v, Continuous (q v))
    (ind : ∀ v, (∀ i, ∀ x ∈ S i, q v x = 0) → v = 0)
    {T : ℝ} (pt : 0 < T)
    (ev : ∀ i, ∀ x ∈ S i, ∀ v,
      T * ‖q v x‖ ^ 2 ≤ w i x * ((∑ j, L j) (star (q v) * q v)).re) :
    T * (Fintype.card J : ℝ) ≤ ∑ i, (L i (fun x => (w i x : ℂ))).re := by
  classical
  let M := ∑ i, L i
  let p : J → E → ℂ := fun i => q (Pi.single i 1)
  let G : (J → ℂ) →ₗ[ℂ] (J → ℂ) :=
    LinearMap.pi (fun i => M.comp ((LinearMap.mul ℂ (E → ℂ) (star (p i))).comp q))
  have decomp (v : J → ℂ) : q v = ∑ i, v i • p i := by
    have dv : ∑ i, v i • (Pi.single i (1 : ℂ) : J → ℂ) = v := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    simp only [p, ← map_smul, ← map_sum, dv]
  have gram (v : J → ℂ) :
      M (star (q v) * q v) = ∑ i, star (v i) * G v i := by
    have tmp := congrArg (fun b : E → ℂ => M (star b * q v)) (decomp v)
    rw [tmp]
    simp only [star_sum, star_smul, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul,
      smul_eq_mul]
    rfl
  have inj : Function.Injective G := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have zero : M (star (q v) * q v) = 0 := by rw [gram, hv]; simp
    apply ind
    intro i x hx
    have h := ev i x hx v
    change T * ‖q v x‖ ^ 2 ≤ w i x * (M (star (q v) * q v)).re at h
    rw [zero, Complex.zero_re, mul_zero] at h
    by_contra hn
    exact (not_lt_of_ge h) (mul_pos pt (pow_pos (norm_pos_iff.mpr hn) 2))
  have sur : Function.Surjective G := (LinearMap.injective_iff_surjective).mp inj
  choose u hu using fun i : J => sur (Pi.single i 1)
  let B : E → ℂ := ∑ i, star (p i) * q (u i)
  have cb : Continuous B := by
    have h : Continuous (fun x => ∑ i, star (p i x) * q (u i) x) :=
      continuous_finsetSum _ (fun i _ => (cq _).star.mul (cq _))
    convert h using 1
    funext x
    simp [B]
  have tr : M B = (Fintype.card J : ℂ) := by
    unfold B
    rw [map_sum]
    calc
      _ = ∑ i, G (u i) i := rfl
      _ = _ := by simp [hu]
  have diag (i : I) (x : E) (hx : x ∈ S i) : T * (B x).re ≤ w i x := by
    let v : J → ℂ := ∑ j, star (p j x) • u j
    have ex : q v x = B x := by
      simp only [v, B, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply,
        Pi.star_apply, smul_eq_mul]
    have ge (j : J) : G v j = star (p j x) := by
      simp [v, map_sum, map_smul, hu, Finset.sum_apply, Pi.single_apply]
    have bv : M (star (q v) * q v) = star (B x) := by
      rw [gram, ← ex]
      conv_rhs => arg 1; rw [decomp v]
      simp only [ge, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul']
    have h := ev i x hx v
    change T * ‖q v x‖ ^ 2 ≤ w i x * (M (star (q v) * q v)).re at h
    rw [bv, ex, Complex.star_def, Complex.conj_re] at h
    rcases le_or_gt (B x).re 0 with h0 | h0
    · exact (mul_nonpos_of_nonneg_of_nonpos pt.le h0).trans (pw i x hx)
    have l := Complex.abs_re_le_norm (B x)
    rw [abs_of_pos h0] at l
    apply (mul_le_mul_iff_left₀ h0).mp
    nlinarith only [h, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le l 2) pt.le]
  have each (i : I) : T * (L i B).re ≤ (L i (fun x => (w i x : ℂ))).re := by
    have h := pos i ((fun x => (w i x : ℂ)) - (T : ℂ) • B)
      ((Complex.continuous_ofReal.comp (cw i)).sub (continuous_const.smul cb)) (by
        intro x hx
        simpa [Complex.mul_re, sub_nonneg] using diag i x hx)
    simpa [map_sub, map_smul, Complex.mul_re, sub_nonneg] using h
  have card : ∑ i, (L i B).re = (Fintype.card J : ℝ) := by
    simpa [M, LinearMap.sum_apply, Complex.re_sum] using congrArg Complex.re tr
  rw [← card, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => each i

end Trace

section Means
variable {n k m : ℕ} {I J : Type} [Fintype I] [Fintype J]

lemma half_power {t : ℝ} (tp : 0 < t) (tl : t < 1)
    (mt : 4 * (m : ℝ) * t ≤ 1) {b : ℂ} (hb : 1-t ≤ ‖b‖) :
    1/2 ≤ ‖b‖ ^ (2*m) := by
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -t by linarith) (2*m)
  rw [← sub_eq_add_neg] at h
  push_cast at h
  exact (show (1:ℝ)/2 ≤ 1 + 2 * (m:ℝ) * -t by linarith).trans
    (h.trans (pow_le_pow_left₀ (sub_nonneg.mpr tl.le) hb _))

lemma lift_bound {t : ℝ} (tp : 0 < t) (tl : t < 1) (mt : 4 * (m:ℝ) * t ≤ 1)
    {b : ℂ} (hb : 1-t ≤ ‖b‖)
    {E : Type} [AddCommGroup E] [Module ℂ E] (P : E → ℂ)
    (hom : ∀ a : ℂ, ∀ y : E, P (a • y) = a^m * P y) (y : E) :
    ‖P (b⁻¹ • y)‖ ^ 2 ≤ (2:ℝ) * ‖P y‖ ^ 2 := by
  have bp : 0 < ‖b‖ := (sub_pos.mpr tl).trans_le hb
  have h := half_power tp tl mt hb
  rw [hom, norm_mul, norm_pow, norm_inv, mul_pow, ← pow_mul, mul_comm m 2, inv_pow]
  exact mul_le_mul_of_nonneg_right (by rw [inv_le_iff_one_le_mul₀ (pow_pos bp _)]; linarith)
    (sq_nonneg _)

lemma lin_pos_sum {E : Type} [TopologicalSpace E] (S : I → Set E)
    (L : I → (E → ℂ) →ₗ[ℂ] ℂ)
    (pos : ∀ i, ∀ g : E → ℂ, Continuous g → (∀ x ∈ S i, 0 ≤ (g x).re) → 0 ≤ (L i g).re)
    {P : E → ℂ} (cp : Continuous P) (i : I) :
    (L i (star P * P)).re ≤ ((∑ j, L j) (star P * P)).re := by
  rw [LinearMap.sum_apply,Complex.re_sum]
  apply Finset.single_le_sum _ (Finset.mem_univ i)
  intro j _
  apply pos j _ (cp.star.mul cp)
  intro x _
  change 0 ≤ (star (P x) * P x).re
  rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
  exact Complex.normSq_nonneg _

lemma mean_bound {t : ℝ} (tp : 0 < t) (tl : t < 1)
    (mt : 4 * (m:ℝ) * t ≤ 1)
    (S : I → Set (Fin (n+1) → ℂ)) (L : I → ((Fin (n+1) → ℂ) → ℂ) →ₗ[ℂ] ℂ)
    (w : I → (Fin (n+1) → ℂ) → ℝ)
    (pos : ∀ i, ∀ g : (Fin (n+1) → ℂ) → ℂ,
      Continuous g → (∀ x ∈ S i, 0 ≤ (g x).re) → 0 ≤ (L i g).re)
    (pw : ∀ i, ∀ x ∈ S i, 0 ≤ w i x)
    (subm : ∀ i, ∀ x ∈ S i, ∀ P : (Fin (n+1) → ℂ) → ℂ, Differentiable ℂ P →
      ∀ g : (Fin (n+1) → ℂ) → ℂ, Continuous g → (∀ y ∈ S i, 0 ≤ (g y).re) →
        (∀ y ∈ S i, let b := ∑ j, star (x j) * y j; 1-t ≤ ‖b‖ → ‖P (b⁻¹ • y)‖ ^ 2 ≤ (g y).re) →
        t ^ k * ‖P x‖ ^ 2 ≤ w i x * (L i g).re)
    (i : I) (x : Fin (n+1) → ℂ) (hx : x ∈ S i)
    (P : (Fin (n+1) → ℂ) → ℂ) (d : Differentiable ℂ P)
    (hom : ∀ a : ℂ, ∀ y, P (a • y) = a^m * P y) :
    (t ^ k/2) * ‖P x‖ ^ 2 ≤ w i x * ((∑ j, L j) (star P * P)).re := by
  let g : (Fin (n+1) → ℂ) → ℂ := (2 : ℂ) • (star P * P)
  have gval (y) : (g y).re = 2 * ‖P y‖ ^ 2 := by
    change ((2 : ℂ) * (star (P y) * P y)).re = _
    rw [mul_comm (star _) _,Complex.star_def, Complex.mul_conj]
    rw [Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
    norm_num
  have cg : Continuous g := continuous_const.smul (d.continuous.star.mul d.continuous)
  have h := subm i x hx P d g cg (fun y _ => by rw [gval]; positivity)
    (fun y _ hb => by rw [gval]; exact lift_bound tp tl mt hb P hom y)
  have v : (L i g).re = 2 * (L i (star P * P)).re := by
    simp [g, map_smul, Complex.mul_re]
  rw [v] at h
  have cmp := mul_le_mul_of_nonneg_left (lin_pos_sum S L pos d.continuous i) (pw i x hx)
  linarith only [h, cmp]

end Means

section Rows

variable {n k m N : ℕ} {I : Type} [Fintype I]

lemma row_rank {t : ℝ} (tp : 0 < t) (tl : t < 1)
    (mt : 4 * (m:ℝ) * t ≤ 1)
    (S : I → Set (Fin (n+1) → ℂ)) (L : I → ((Fin (n+1) → ℂ) → ℂ) →ₗ[ℂ] ℂ)
    (w : I → (Fin (n+1) → ℂ) → ℝ)
    (pos : ∀ i, ∀ g : (Fin (n+1) → ℂ) → ℂ,
      Continuous g → (∀ x ∈ S i, 0 ≤ (g x).re) → 0 ≤ (L i g).re)
    (pw : ∀ i, ∀ x ∈ S i, 0 ≤ w i x)
    (subm : ∀ i, ∀ x ∈ S i, ∀ P : (Fin (n+1) → ℂ) → ℂ, Differentiable ℂ P →
      ∀ g : (Fin (n+1) → ℂ) → ℂ, Continuous g → (∀ y ∈ S i, 0 ≤ (g y).re) →
        (∀ y ∈ S i, let b := ∑ j, star (x j) * y j; 1-t ≤ ‖b‖ → ‖P (b⁻¹ • y)‖ ^ 2 ≤ (g y).re) →
        t ^ k * ‖P x‖ ^ 2 ≤ w i x * (L i g).re)
    (cw : ∀ i, Continuous (w i)) (z : Fin N → Fin (n+1) → ℂ)
    (nz : ∀ b, (∑ r, z b r * star (z b r)) = 1) (member : ∀ b, ∃ i, z b ∈ S i) :
    ∃ V : Submodule ℂ (Fin N → Fin (n+1) → ℂ),
      (t ^ k/2) * (Module.finrank ℂ V : ℝ) ≤ ∑ i, (L i (fun x => (w i x : ℂ))).re ∧
      ∀ i j, (fun b q => (∑ l,
        star (projPt (z i) (l,j)) * projPt (z b) (l,q)) ^ m) ∈ V := by
  classical
  let E := Fin (n+1) → ℂ
  let P : (Fin N → ℂ) →ₗ[ℂ] (E → ℂ) :=
    { toFun := fun u y => ∑ i, u i * (∑ l, star (z i l) * y l) ^ m
      map_add' := by
        intro u v
        funext y
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a u
        funext y
        simp [Finset.mul_sum, mul_assoc] }
  let evals : (E → ℂ) →ₗ[ℂ] (Fin N → Fin (n+1) → ℂ) :=
    { toFun := fun p b j => star (z b j) ^ m * p (z b)
      map_add' := by
        intro p q
        funext b j
        simp [mul_add]
      map_smul' := by
        intro a p
        funext b j
        simp [mul_left_comm] }
  let R := evals.comp P
  let V := LinearMap.range R
  refine ⟨V, ?_, ?_⟩
  · let e := (Module.finBasis ℂ V).equivFun.symm
    obtain ⟨U,hu⟩ := LinearMap.exists_rightInverse_of_surjective R.rangeRestrict
      (by apply LinearMap.range_eq_top.mpr; rintro ⟨y,u,rfl⟩; exact ⟨u,rfl⟩)
    let q := P.comp (U.comp e.toLinearMap)
    have inject (v) (h : ∀ i, ∀ x ∈ S i, q v x = 0) : v = 0 := by
      have hz : evals (q v) = 0 := by
        funext b j
        obtain ⟨i,hb⟩ := member b
        change star (z b j) ^ m * q v (z b) = 0
        rw [h i _ hb,mul_zero]
      have eq : e v = 0 := by
        rw [← LinearMap.id_apply (R:=ℂ) (e v), ← hu]
        exact Subtype.ext hz
      exact e.injective (by rw [eq,map_zero])
    have dif (u : Fin N → ℂ) : Differentiable ℂ (P u) := by
      change Differentiable ℂ (fun y : Fin (n+1) → ℂ =>
        ∑ i, u i * (∑ l, star (z i l) * y l)^m)
      fun_prop
    have hom (u : Fin N → ℂ) (a : ℂ) (y : E) : P u (a • y) = a^m * P u y := by
      change (∑ i, u i * (∑ l, star (z i l) * (a * y l))^m) =
        a^m * (∑ i, u i * (∑ l, star (z i l) * y l)^m)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have eq : ∑ l, star (z i l) * (a * y l) = a * ∑ l, star (z i l) * y l := by
        simp only [Finset.mul_sum, mul_left_comm]
      rw [eq,mul_pow,mul_left_comm]
    have bnd := trace_bound S L pos w cw pw q
      (fun v => (dif (U (e v))).continuous) inject (show 0 < t ^ k/2 by positivity)
      (fun i x hx v => mean_bound tp tl mt S L w pos pw subm i x hx (q v)
        (dif (U (e v))) (hom (U (e v))))
    rwa [Fintype.card_fin] at bnd
  · intro i j
    refine ⟨(z i j)^m • Pi.single i 1, ?_⟩
    funext b q
    have h : (∑ l, star (projPt (z i) (l,j)) * projPt (z b) (l,q)) =
        z i j * star (z b q) * ∑ l, star (z i l) * z b l := by
      simp only [projPt, nz, div_one, star_mul', star_star, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [h,mul_pow,mul_pow]
    simp [R,evals,P,Pi.single_apply]
    ring

end Rows

lemma select_scale (k : ℕ) {b : ℝ} (bp : 0 < b) :
    ∃ D : ℕ, 0 < D ∧ ∃ t : ℝ, 0 < t ∧ t < b ∧ t < 1 ∧
      4 * (↑((k+1)*D) : ℝ) * t ≤ 1 ∧
      t * (D+1 : ℝ) = 1/(4 * (k+1 : ℝ)) := by
  obtain ⟨D,hD⟩ := exists_nat_gt (1/b)
  have pd : 0 < (D : ℝ) := (by positivity : (0:ℝ) < 1/b).trans hD
  rw [div_lt_iff₀ bp] at hD
  let r := 4 * (k+1 : ℝ) * (D+1 : ℝ)
  have pr : 0 < r := by unfold r; positivity
  have lt : (D : ℝ) + 1 ≤ r := by
    unfold r
    nlinarith [show 0 ≤ (k:ℝ)*D by positivity]
  refine ⟨D, by exact_mod_cast pd, 1/r, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ pr]
    nlinarith only [hD, mul_le_mul_of_nonneg_left lt bp.le, bp]
  · rw [div_lt_iff₀ pr]
    linarith only [pd,lt]
  · rw [← mul_div_assoc, mul_one, div_le_iff₀ pr]
    unfold r
    push_cast
    nlinarith
  · unfold r
    field_simp

lemma budget_rank {I : Type} [Fintype I] {k D r : ℕ} {t δ : ℝ} (tp : 0 < t)
    (eq : t * (D+1 : ℝ) = 1/(4 * (k+1 : ℝ)))
    (small : (Fintype.card I : ℝ) * δ < (1/(4*(k+1 : ℝ)))^(k+1)/2)
    (cost : I → ℝ) (bound : ∀ i, t * cost i < δ)
    (tr : (t ^ k/2) * (r : ℝ) ≤ ∑ i, cost i) :
    r < Fintype.card (Fin (k+1) → Fin (D+1)) := by
  have h : t * (t^k/2 * (r:ℝ)) < (1/(4*(k+1 : ℝ)))^(k+1)/2 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left tr tp.le)
    rw [Finset.mul_sum]
    apply lt_of_le_of_lt _ small
    simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (bound i).le))
  rw [← eq, mul_pow,pow_succ t] at h
  have gt : (r : ℝ) < (D+1 : ℝ)^(k+1) := by
    apply (mul_lt_mul_iff_right₀ (show 0 < t^k*t by positivity)).mp
    linarith only [h]
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  exact_mod_cast gt

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1.H1 := by
  classical
  intro geo finite n d X hx k lo hi
  let A : Set (Chain (2*k) (HSpace n)) :=
    {c | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
      ∀ α, OffDiagonalTest X d k α → period α c = 0}
  obtain ⟨B,bs,bf⟩ := finite n d (2*k) X hx A
    (fun c hc => ⟨hc.1, hc.2.1, hc.2.2.1⟩)
  let I := ↥B
  let H := (1/(4*(k+1 : ℝ)))^(k+1)/2
  have ph : 0 < H := by unfold H; positivity
  let δ := H / (Fintype.card I + 1 : ℝ)
  have pd : 0 < δ := by unfold δ; positivity
  have small : (Fintype.card I : ℝ) * δ < H := by
    unfold δ
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  choose a pa goals using fun i : I =>
    geo n d X hx k lo hi i.val (bs _ i.property).1 (bs _ i.property).2.1
      (bs _ i.property).2.2.1 (bs _ i.property).2.2.2 δ pd
  obtain ⟨b,pb,ab⟩ := OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1.common_positive a pa
  obtain ⟨D,dD,t,pt,tb,tl,mt,eq⟩ := select_scale k pb
  refine ⟨D,dD,?_⟩
  intro J F hf ε pe
  let G (i : I) := F.filter (fun β => period β i.val ≠ 0)
  have local_data (i : I) := goals i t pt (tb.trans_le (ab i)) (G i)
    (fun β hit => by
      obtain ⟨hβ,q⟩ := Finset.mem_filter.mp hit
      exact ⟨(hf β hβ).1,(hf β hβ).2.1,(hf β hβ).2.2.1,q⟩)
  choose S L w info using local_data
  have norm (i) := (info i).1
  have hit (i) := (info i).2.1
  have pos (i) := (info i).2.2.1
  have cw (i) := (info i).2.2.2.1
  have pw (i) := (info i).2.2.2.2.1
  have cost (i) := (info i).2.2.2.2.2.1
  have means (i) := (info i).2.2.2.2.2.2
  let N := Fintype.card ↥F
  let e : Fin N ≃ ↥F := (Fintype.equivFin ↥F).symm
  have witness (i : Fin N) : ∃ z, ∃ c : I, z ∈ S c ∧ (e i).val (projPt z) ≠ 0 := by
    obtain ⟨_,sm,cl,c,hc,sc,zc,dc,nc⟩ := hf _ (e i).property
    obtain ⟨y,hy,ny⟩ := bf _ sm cl ⟨c,⟨hc,sc,zc,dc⟩,nc⟩
    obtain ⟨z,hz,ne⟩ := hit ⟨y,hy⟩ _ (Finset.mem_filter.mpr ⟨(e i).property,ny⟩)
    exact ⟨z,⟨y,hy⟩,hz,ne⟩
  choose z c hz ne using witness
  obtain ⟨V,tr,mem⟩ := row_rank pt tl mt S L w pos pw means cw z
    (fun i => (norm _ _ (hz i)).1) (fun i => ⟨c i,hz i⟩)
  let a' (i : Fin N) := ‖(e i).val (projPt (z i))‖⁻¹
  refine ⟨N,fun i => projPt (z i),a',fun _ => 0,V,
    fun i => (norm _ _ (hz i)).2, fun i => inv_nonneg.mpr (norm_nonneg _), ?_, ?_,
    budget_rank pt eq small _ cost tr, ?_⟩
  · intro β hβ
    obtain ⟨i,hi⟩ := e.surjective ⟨β,hβ⟩
    have ev : (e i).val = β := congrArg Subtype.val hi
    calc
      1 = a' i * ‖β (projPt (z i))‖ := by
        rw [← ev]
        exact (inv_mul_cancel₀ (norm_pos_iff.mpr (ne i)).ne').symm
      _ ≤ _ := Finset.single_le_sum
        (f:=fun j : Fin N => a' j * ‖β (projPt (z j))‖) (fun j _ =>
        mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) (Finset.mem_univ i)
  · simpa using pe
  · intro i j
    exact ⟨_,mem i j,fun b q => by simp⟩

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1
