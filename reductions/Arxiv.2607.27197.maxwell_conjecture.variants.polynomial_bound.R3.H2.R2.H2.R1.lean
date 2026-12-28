import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3_H2_R2
import Mathlib

-- Credit: @kumagi
/-!
# Morse equilibria detected by small-field Jacobian mass

On disjoint neighborhoods of any finite sample of Morse points, the gradient
covers the same shrinking ball. The Jacobian inequality therefore counts the
sample without a uniform bound on inverse Hessians. This leads to one signed
balance estimate and a one-sided concentration problem.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3_H2_R2_H2_R1
open Arxiv.«2607.27197» MeasureTheory Filter Metric
open scoped ENNReal Topology Gradient

private theorem regular_field {n : ℕ} {q : Fin n → ℝ}
    {a : Fin n → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ nondegenerateEquilibria q a) :
    ContDiffAt ℝ 1 (∇ (potential q a)) x ∧
      Filter.map (∇ (potential q a)) (𝓝 x) = 𝓝 0 := by
  obtain ⟨⟨hoff,hzero⟩,hm⟩ := hx
  have hv : ContDiffAt ℝ 2 (potential q a) x := by
    unfold potential
    apply ContDiffAt.sum
    intro j _
    have hj : x ≠ a j := fun e => hoff ⟨j,e.symm⟩
    exact contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const hj) (dist_ne_zero.mpr hj)
  let T := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.toContinuousLinearEquiv
  have hf : ContDiffAt ℝ 1 (fderiv ℝ (potential q a)) x :=
    hv.fderiv_right (by norm_num)
  have hg : ContDiffAt ℝ 1 (∇ (potential q a)) x :=
    T.toContinuousLinearMap.contDiff.contDiffAt.comp x hf
  have de : fderiv ℝ (∇ (potential q a)) x =
      T.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ (potential q a)) x) :=
    (T.toContinuousLinearMap.hasFDerivAt.comp x
      (hf.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have inj : Function.Injective (fderiv ℝ (∇ (potential q a)) x) := by
    rw [de]
    intro v w eq
    have e : (fderiv ℝ (fderiv ℝ (potential q a)) x) v =
        (fderiv ℝ (fderiv ℝ (potential q a)) x) w := T.injective eq
    by_contra ne
    obtain ⟨z,hz⟩ := hm (v-w) (sub_ne_zero.mpr ne)
    apply hz
    rw [iteratedFDeriv_two_apply]
    change fderiv ℝ (fderiv ℝ (potential q a)) x (v-w) z = 0
    rw [map_sub, e, sub_self]
    rfl
  refine ⟨hg,?_⟩
  have surj : (fderiv ℝ (∇ (potential q a)) x).toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective inj)
  exact (hg.hasStrictFDerivAt (by norm_num)).map_nhds_eq_of_surj surj |>.trans
    (congrArg nhds hzero)

/-- A finite sample gives a lower bound valid for every sufficiently small
radius. Neither global injectivity nor a uniform local inverse size is used. -/
theorem sample_mass (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (S : Finset (EuclideanSpace ℝ (Fin 3)))
    (R : ℝ) (inc : ∀ x ∈ S, x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) R)
    (h : ∀ x ∈ S, ContDiffAt ℝ 1 F x ∧ Filter.map F (𝓝 x) = 𝓝 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (S.card : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin 3)) r) ≤
      ∫⁻ y in ball 0 R ∩ F ⁻¹' ball 0 r, ENNReal.ofReal |(fderiv ℝ F y).det| := by
  obtain ⟨U,hu,hd⟩ := S.finite_toSet.t2_separation
  let D := interior {y | DifferentiableAt ℝ F y}
  let W := fun x => U x ∩ D ∩ ball 0 R
  have op (x) : IsOpen (W x) := ((hu x).2.inter isOpen_interior).inter isOpen_ball
  have dif {x y} (hy : y ∈ W x) : DifferentiableAt ℝ F y :=
    (show y ∈ {z | DifferentiableAt ℝ F z} from interior_subset hy.1.2)
  have cov : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x ∈ S, ball 0 r ⊆ F '' W x := by
    apply (eventually_all_finset S).mpr
    intro x hx
    obtain ⟨reg,eq⟩ := h x hx
    have md : x ∈ D := mem_interior_iff_mem_nhds.mpr
      ((reg.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num))
    have mem : F '' W x ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 3)) := by
      rw [← eq]
      exact image_mem_map ((op x).mem_nhds ⟨⟨(hu x).1,md⟩,inc x hx⟩)
    obtain ⟨δ,pos,sub⟩ := Metric.mem_nhds_iff.mp mem
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds pos)] with r hr
    exact (ball_subset_ball (le_of_lt hr)).trans sub
  filter_upwards [cov] with r hr
  let V := fun x => W x ∩ F ⁻¹' ball 0 r
  have vm (x) : MeasurableSet (V x) := by
    apply IsOpen.measurableSet
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact inter_mem ((op x).mem_nhds hy.1)
      ((dif hy.1).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hy.2))
  have vd : (S : Set _).PairwiseDisjoint V :=
    hd.mono_on fun _ _ _ hy => hy.1.1.1
  let J := fun y => ENNReal.ofReal |(fderiv ℝ F y).det|
  have one (x) (hx : x ∈ S) : volume (ball (0 : EuclideanSpace ℝ (Fin 3)) r) ≤
      ∫⁻ y in V x, J y := by
    have sub : ball 0 r ⊆ F '' V x := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := hr x hx hz
      exact ⟨y,⟨hy,hz⟩,rfl⟩
    exact (measure_mono sub).trans (addHaar_image_le_lintegral_abs_det_fderiv
      volume (vm x) (fun y hy => (dif hy.1).hasFDerivAt.hasFDerivWithinAt))
  calc
    _ = ∑ _x ∈ S, volume (ball (0 : EuclideanSpace ℝ (Fin 3)) r) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ S, ∫⁻ y in V x, J y := Finset.sum_le_sum one
    _ = ∫⁻ y in ⋃ x ∈ S, V x, J y :=
      (lintegral_biUnion_finset vd (fun x _ => vm x) J).symm
    _ ≤ _ := by
      apply lintegral_mono_set
      apply Set.iUnion₂_subset
      intro x hx y hy
      exact ⟨hy.1.2,hy.2⟩

/-- A bound along a sequence of radii suffices. The outer cutoff may
depend on the finite sample, so field decay at infinity is harmless. -/
theorem count_of_mass {n : ℕ} {q : Fin n → ℝ}
    {a : Fin n → EuclideanSpace ℝ (Fin 3)} {K : ℕ}
    (mass : ∀ L : ℝ, ∃ R ≥ L, ∃ᶠ r : ℝ in 𝓝[>] 0,
      let F := ∇ (potential q a)
      (∫⁻ y in ball 0 R ∩ F ⁻¹' ball 0 r, ENNReal.ofReal |(fderiv ℝ F y).det|) ≤
        (K : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin 3)) r)) :
    (nondegenerateEquilibria q a).encard ≤ (K : ℕ∞) := by
  classical
  by_contra! big
  have too : ((K+1 : ℕ) : ℕ∞) ≤ (nondegenerateEquilibria q a).encard := by
    simpa only [Nat.cast_add, Nat.cast_one] using ENat.natCast_add_one_le_iff.mpr big
  obtain ⟨s,sub,he⟩ := Set.exists_subset_encard_eq too
  have fin := Set.finite_of_encard_eq_coe he
  let S := fin.toFinset
  have num : S.card = K+1 := by
    have hh := fin.encard_eq_coe_toFinset_card.symm.trans he
    exact_mod_cast hh
  obtain ⟨L,hL⟩ := (S.finite_toSet.isBounded).subset_ball (0 : EuclideanSpace ℝ (Fin 3))
  obtain ⟨R,hR,hm⟩ := mass L
  have inc : ∀ x ∈ S, x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) R :=
    fun _ hx => ball_subset_ball hR (hL hx)
  have lo := sample_mass (∇ (potential q a)) S R inc (fun x hx =>
    regular_field (sub (fin.mem_toFinset.mp hx)))
  obtain ⟨r,hi,low,pos⟩ := (hm.and_eventually (lo.and self_mem_nhdsWithin)).exists
  have cmp := (ENNReal.mul_le_mul_iff_left
    (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 3)) (show 0 < r from pos)).ne'
    measure_ball_ne_top).mp (low.trans hi)
  rw [num] at cmp
  exact Nat.not_succ_le_self K (by exact_mod_cast cmp)

/-- Signed balance on arbitrarily large balls. Subtracting twice the
negative part from the total absolute mass gives the integrated signed
Jacobian. The allowance is one unit per pole plus one at infinity. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℤ) (a : Fin n → Fin 3 → ℤ),
    Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
    let F := ∇ (potential (fun j => (q j : ℝ))
      (fun j => WithLp.toLp 2 (fun i => (a j i : ℝ))))
    ∀ L : ℝ, ∃ R ≥ L, ∀ᶠ r : ℝ in 𝓝[>] 0,
      let U := ball 0 R ∩ F ⁻¹' ball 0 r
      (∫⁻ y in U, ENNReal.ofReal |(fderiv ℝ F y).det|) ≤
        2 * (∫⁻ y in U, ENNReal.ofReal (-(fderiv ℝ F y).det)) +
        ((n+1 : ℕ) : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin 3)) r)

/-- Only the negative orientation needs a concentration bound, and only
along arbitrarily small radii for each fixed spatial cutoff. -/
def H2 : Prop :=
  ∃ C d : ℕ, ∀ (n : ℕ), 0 < n → ∀ (s : ℕ) (q : Fin n → ℤ) (a : Fin n → Fin 3 → ℤ),
    Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
    (∀ x ∈ equilibria (fun j => (q j : ℝ))
      (fun j => WithLp.toLp 2 (fun i => (a j i : ℝ))),
      HasNondegenerateHessianAt (potential (fun j => (q j : ℝ))
        (fun j => WithLp.toLp 2 (fun i => (a j i : ℝ)))) x) →
    (∀ j, (q j).natAbs ≤ 2 ^ (2 ^ s)) → (∀ j i, (a j i).natAbs ≤ 2 ^ (2 ^ s)) →
    let F := ∇ (potential (fun j => (q j : ℝ))
      (fun j => WithLp.toLp 2 (fun i => (a j i : ℝ))))
    ∀ R : ℝ, ∃ᶠ r : ℝ in 𝓝[>] 0,
      (∫⁻ y in ball 0 R ∩ F ⁻¹' ball 0 r, ENNReal.ofReal (-(fderiv ℝ F y).det)) ≤
        ((C * (n+s+1)^d : ℕ) : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin 3)) r)

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3_H2_R2.H2 := by
  rintro balance ⟨C,d,concentration⟩
  refine ⟨2*C+1,d+1,?_⟩
  intro n hn s q a ha hq net hm hqc hac
  have bound : 2 * (C * (n+s+1)^d) + (n+1) ≤ (2*C+1) * (n+s+1)^(d+1) := by
    have hp : (n+s+1)^d ≤ (n+s+1)^(d+1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hb : n+1 ≤ (n+s+1)^(d+1) := by
      rw [pow_succ]
      exact le_trans (by omega : n+1 ≤ n+s+1)
        (le_mul_of_one_le_left' (Nat.one_le_pow _ _ (by omega)))
    rw [add_mul,one_mul,mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)) hb
  apply count_of_mass
  intro L
  obtain ⟨R,hR,bal⟩ := balance n hn q a ha hq net L
  refine ⟨R,hR,?_⟩
  apply ((concentration n hn s q a ha hq net hm hqc hac R).and_eventually bal).mono
  rintro r ⟨neg,tot⟩
  dsimp only at tot ⊢
  refine tot.trans (le_trans (add_le_add (mul_le_mul_of_nonneg_left neg (by norm_num)) le_rfl) ?_)
  rw [← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast bound

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3_H2_R2_H2_R1
