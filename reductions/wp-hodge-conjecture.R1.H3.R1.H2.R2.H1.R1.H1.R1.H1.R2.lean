import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A discrete first-moment criterion on projective caps

By @William7743. The projective statement is due to @Hennyrick, the
first split to @AnilAlapati and the upper branch to @jimmyvosika.

The open geometric input H1 asks for finite weighted samples in the
variety, in arbitrarily fine angular bins. No lower bound at a fixed
outer scale is assumed for the tested functions. The lower mass
bound is imposed only at the innermost bin, without a test function.
The moment condition compares the mean bin number on each cap to
k/(k+1) times the cutoff, up to an additive error before normalization.

H2 propagates mass by a discrete first-moment inequality. Its exponent
is critical because there are arbitrarily many intervening scales.
H3 passes from finite test panels to a single common functional. The
proof below converts the first bin to a point evaluation by uniform
continuity, handles all rounding and moment errors, and bounds the cost
uniformly in the detector panel.
-/

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2
open OMA.S_wp_hodge_conjecture Set Metric Filter
open scoped BigOperators Topology ContDiff

/-- Angular bins have width 1/M in squared chordal distance. The maximum
in the formula ensures control of the affine charts on the bins in use.
The only conditions on the weights are a normalization, a small-ball
mass bound, and first-moment inequalities on finitely many rings. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, d ≤ 2*k → k+2 ≤ d →
  ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ α, OffDiagonalTest X d k α → period α c = 0) →
  ∃ C : ℝ, 1 ≤ C ∧
  ∀ F : Finset (AmbientForm (HSpace n) (2*k)), (∀ β ∈ F,
    (∀ z ∈ X, ‖β z‖ ≤ 1) ∧ (∀ r : ℕ, ContDiff ℝ r β) ∧
    (∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
        HolLiftInto X U g → ∀ u ∈ U,
          let Q := fun v => projPt (g v)
          let D := fderiv ℝ Q u
          ∀ v : Fin (2*k+1) → HChartSpace d,
            extDeriv β (Q u) (fun i => D (v i)) = 0) ∧ period β c ≠ 0) →
  let E := Fin (n+1) → ℂ
  ∃ η : ℝ, 0 < η ∧
  ∀ (R : ℕ) (G : Finset (E → ℂ)),
  ∃ (M N : ℕ) (z : Fin N → E) (w : Fin N → ℝ), R ≤ M ∧
    (∀ i, (∑ a, z i a * star (z i a)) = 1 ∧ projPt (z i) ∈ X) ∧
    (∀ β ∈ F, ∃ i, η ≤ ‖β (projPt (z i))‖) ∧
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ 1 ∧
    ∀ i, let b := fun j => ∑ a, star (z i a) * z j a
         let h := fun j => 1 + ⌊(M:ℝ) * max (1-‖b j‖^2) (‖(b j)⁻¹ • z j - z i‖^2/2)⌋₊
         1 ≤ C * (M:ℝ)^k * (∑ j, if h j ≤ 1 then w j else 0) ∧
         ∀ P ∈ G, Differentiable ℂ P → ∀ l : ℕ, 2 ≤ l → 2*l ≤ M →
           (∑ j, if h j ≤ l then (w j * ‖P ((b j)⁻¹ • z j)‖^2) *
             ((k:ℝ)*l - ((k:ℝ)+1)*h j) else 0) ≤ ((M:ℝ)⁻¹)^(k+1)

/-- A dimension-dependent constant for the discrete moment problem. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ B : ℝ, 1 ≤ B ∧
  ∀ (N m : ℕ) (h : Fin N → ℕ) (a : Fin N → ℝ) (e : ℝ),
    1 ≤ m → (∀ j, 1 ≤ h j) → (∀ j, 0 ≤ a j) → 0 ≤ e →
    (∀ l : ℕ, 2 ≤ l → l ≤ m →
      (∑ j, if h j ≤ l then a j * ((k:ℝ)*l - ((k:ℝ)+1)*h j) else 0) ≤ e) →
    (m:ℝ)^k * ((∑ j, if h j ≤ 1 then a j else 0)-e) ≤
      B * (∑ j, if h j ≤ m then a j else 0)

/-- Compact passage from finite test panels and vanishing errors to a
common positive functional. The observations may be arbitrary continuous
real functions on the compact set. -/
def H3 : Prop :=
  ∀ n k : ℕ, let E := Fin (n+1) → ℂ
  ∀ K : Set E, IsCompact K →
  ∀ B t η : ℝ, 0 < B → 0 < t → t < 1/2 → 0 < η →
  ∀ F : Finset (E → ℝ), F.Nonempty → (∀ β ∈ F, ContinuousOn β K) →
  (∀ (G : Finset (E → ℂ)) (δ : ℝ), 0 < δ →
    ∃ (N : ℕ) (z : Fin N → E) (w : Fin N → ℝ),
      (∀ i, z i ∈ K) ∧ (∀ β ∈ F, ∃ i, η ≤ β (z i)) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ 1 ∧
      ∀ i, ∀ P ∈ G, Differentiable ℂ P →
        let b := fun j => ∑ l, star (z i l) * z j l
        t^k * ‖P (z i)‖^2 ≤ B * (∑ j, if 1-t ≤ ‖b j‖ then
          w j * ‖P ((b j)⁻¹ • z j)‖^2 else 0) + δ) →
  ∃ (S : Set E) (L : (E → ℂ) →ₗ[ℂ] ℂ), S ⊆ K ∧
    (∀ β ∈ F, ∃ x ∈ S, η ≤ β x) ∧ (L (fun _ => 1)).re ≤ 2 ∧
    (∀ g : E → ℂ, Continuous g → (∀ x ∈ S, 0 ≤ (g x).re) → 0 ≤ (L g).re) ∧
    ∀ x ∈ S, ∀ P : E → ℂ, Differentiable ℂ P →
    ∀ g : E → ℂ, Continuous g → (∀ y ∈ S, 0 ≤ (g y).re) →
      (∀ y ∈ S, let b := ∑ i, star (x i) * y i; 1-t ≤ ‖b‖ → ‖P (b⁻¹ • y)‖^2 ≤ (g y).re) →
      t^k * ‖P x‖^2 ≤ B * (L g).re

open OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2.PairCompact

section Projective
variable {n : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/395618 (via LTS Wiki)
lemma normsum_one_ne {x : Fin (n+1) → ℂ} (hx : (∑ i, x i * star (x i)) = 1) :
    x ≠ 0 := by
  intro e
  simp [e] at hx

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/396516 (via LTS Wiki)
lemma lift_cont {u : Fin (n+1) → ℂ} (hu : u ≠ 0) :
    ContinuousAt (projPt (n:=n)) u := by
  apply continuousAt_pi.mpr
  intro p
  exact ((continuous_apply p.1).mul (continuous_apply p.2).star).continuousAt.div
    (continuous_finsetSum _ fun i _ => (continuous_apply i).mul
      (continuous_apply i).star).continuousAt (normSum_ne_zero' hu)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/395618 (via LTS Wiki)
lemma normsum_bound {x : Fin (n+1) → ℂ} (hx : (∑ i, x i * star (x i)) = 1) : ‖x‖ ≤ 1 := by
  have ne : ∑ i, ‖x i‖^2 = 1 := by
    have hr := congrArg Complex.re hx
    simpa only [Complex.re_sum,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq,Complex.one_re] using hr
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro i
  have hi : ‖x i‖^2 ≤ 1 :=
    (Finset.single_le_sum (f:=fun j => ‖x j‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq ne
  nlinarith

lemma units_over {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact {x : Fin (n+1) → ℂ | (∑ l, x l * star (x l)) = 1 ∧ projPt x ∈ X} := by
  apply (isCompact_closedBall (0 : Fin (n+1) → ℂ) 1).of_isClosed_subset
  · apply isClosed_iff_forall_filter.mpr
    intro x F hF sub tx
    have all : ∀ᶠ y in F, (∑ l, y l * star (y l)) = 1 ∧ projPt y ∈ X := le_principal_iff.mp sub
    have t : Tendsto id F (𝓝 x) := tx
    have cl : IsClosed {y : Fin (n+1) → ℂ | (∑ l, y l * star (y l)) = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).mul (continuous_apply i).star) continuous_const
    have hx : (∑ l, x l * star (x l)) = 1 := cl.mem_of_tendsto t (all.mono fun _ hy => hy.1)
    have pr := (lift_cont (normsum_one_ne hx)).tendsto.comp t
    exact ⟨hx,(projective_compact h).isClosed.mem_of_tendsto pr (all.mono fun _ hy => hy.2)⟩
  · intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact normsum_bound hx.1

end Projective

lemma ring_cost {M m k : ℕ} {C B f A D t δ : ℝ}
    (pc : 0 < C) (pb : 0 < B) (pt : 0 < t) (lt : t ≤ 1) (pd : 0 < δ) (nn : 0 ≤ D)
    (pm : 0 < (M:ℝ)) (rel : (M:ℝ)*t ≤ 2*m) (err : C*(M:ℝ)⁻¹ ≤ δ/2)
    (start : f - δ/2 ≤ C*(M:ℝ)^k * A)
    (endpt : (m:ℝ)^k * (A - ((M:ℝ)⁻¹)^(k+1)) ≤ B*D) :
    t^k * f ≤ C * 2^k * B * D + δ := by
  have small : t^k * δ ≤ δ := mul_le_of_le_one_left pd.le (pow_le_one₀ pt.le lt)
  by_cases sf : f ≤ δ
  · exact ((mul_le_mul_of_nonneg_left sf (by positivity : 0 ≤ t^k)).trans small).trans
      (le_add_of_nonneg_left (by positivity))
  let y := A - ((M:ℝ)⁻¹)^(k+1)
  have ce : C*(M:ℝ)^k * ((M:ℝ)⁻¹)^(k+1) = C*(M:ℝ)⁻¹ := by
    rw [pow_succ,inv_pow,← mul_assoc,mul_inv_cancel_right₀ (by positivity)]
  have first : f - δ ≤ C*(M:ℝ)^k*y := by
    unfold y
    rw [mul_sub,ce]
    linarith only [start,err]
  have ny : 0 ≤ y := nonneg_of_mul_nonneg_right
    ((sub_nonneg.mpr (not_le.mp sf).le).trans first) (by positivity)
  calc
    _ = t^k * (f-δ) + t^k * δ := by ring
    _ ≤ t^k * (C*(M:ℝ)^k*y) + δ := add_le_add (mul_le_mul_of_nonneg_left first (by positivity)) small
    _ = C * (((M:ℝ)*t)^k * y) + δ := by rw [mul_pow]; ring
    _ ≤ C * ((2 * (m:ℝ))^k * y) + δ :=
      add_le_add_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) rel k) ny) pc.le) _
    _ = C * 2^k * ((m:ℝ)^k * y) + δ := by rw [mul_pow]; ring
    _ ≤ C * 2^k * (B*D) + δ :=
      add_le_add_left (mul_le_mul_of_nonneg_left endpt (by positivity)) _
    _ = _ := by ring

lemma small_ball_value {N : ℕ} {D v : ℝ} (p : 0 < D) (h : Fin N → ℕ)
    (w f : Fin N → ℝ) (nw : ∀ j, 0 ≤ w j) (nf : ∀ j, 0 ≤ f j)
    (mass : 1 ≤ D * (∑ j, if h j ≤ 1 then w j else 0))
    (osc : ∀ j, h j ≤ 1 → v ≤ f j) :
    v ≤ D * (∑ j, if h j ≤ 1 then w j * f j else 0) := by
  by_cases pv : 0 ≤ v
  · calc
      v ≤ D * (∑ j, if h j ≤ 1 then w j else 0) * v := le_mul_of_one_le_left pv mass
      _ = D * (∑ j, (if h j ≤ 1 then w j else 0) * v) := by rw [← Finset.sum_mul,mul_assoc]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ p.le
        apply Finset.sum_le_sum
        intro j _
        split_ifs with hh
        · exact mul_le_mul_of_nonneg_left (osc j hh) (nw j)
        · simp
  · apply (not_le.mp pv).le.trans
    apply mul_nonneg p.le
    apply Finset.sum_nonneg
    intro j _
    split_ifs
    · exact mul_nonneg (nw j) (nf j)
    · exact le_rfl

lemma fine_enough {n : ℕ} (G : Finset ((Fin (n+1) → ℂ) → ℂ))
    {C t δ : ℝ} (pt : 0 < t) (pd : 0 < δ) :
    ∃ R : ℕ, ∀ M : ℕ, R ≤ M → 0 < (M:ℝ) ∧ 1 ≤ (M:ℝ)*t ∧ C*(M:ℝ)⁻¹ ≤ δ/2 ∧
      ∀ P ∈ G, Differentiable ℂ P →
      ∀ x y, ‖x‖ ≤ 1 → (M:ℝ)*‖y-x‖^2 ≤ 2 → ‖P x‖^2 - δ/2 ≤ ‖P y‖^2 := by
  let E := Fin (n+1) → ℂ
  have tM : Tendsto (fun M : ℕ => (M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ti : Tendsto (fun M : ℕ => (M:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tM
  have tc : Tendsto (fun M : ℕ => C*(M:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=C)).mul ti
  have fine : ∀ᶠ M : ℕ in atTop, ∀ P ∈ G, Differentiable ℂ P →
      ∀ x y, ‖x‖ ≤ 1 → (M:ℝ)*‖y-x‖^2 ≤ 2 → ‖P x‖^2 - δ/2 ≤ ‖P y‖^2 := by
    apply (Filter.eventually_all_finset G).mpr
    intro P _
    by_cases cp : Differentiable ℂ P
    · obtain ⟨ρ,pρ,osc⟩ := Metric.uniformContinuousOn_iff.mp
        ((isCompact_closedBall (0 : E) 3).uniformContinuousOn_of_continuous
          (cp.continuous.norm.pow 2).continuousOn) (δ/2) (by positivity)
      filter_upwards [tM.eventually (eventually_gt_atTop 2),
        tM.eventually (eventually_gt_atTop (2 / ρ^2))] with M hm sm
      intro _ x y nx dist
      have pm : 0 < (M:ℝ) := by linarith
      have dy : ‖y-x‖^2 < ρ^2 := by
        apply lt_of_mul_lt_mul_left _ pm.le
        exact dist.trans_lt ((div_lt_iff₀ (by positivity)).mp sm)
      have small : ‖y-x‖ < ρ := (sq_lt_sq₀ (norm_nonneg _) pρ.le).mp dy
      have lt : ‖y-x‖ < 1 := by
        by_contra! he
        exact (hm.trans_le (le_mul_of_one_le_right pm.le (one_le_pow₀ he))).not_ge dist
      have ny : ‖y‖ ≤ 3 := by linarith [norm_le_norm_sub_add y x]
      have v := osc y (by simpa using ny) x (by simpa using nx.trans (by norm_num : (1:ℝ) ≤ 3))
        (by rw [dist_eq_norm]; exact small)
      rw [Real.dist_eq] at v
      change |‖P y‖^2 - ‖P x‖^2| < δ/2 at v
      linarith only [(abs_lt.mp v).1]
    · exact Eventually.of_forall fun _ hp => False.elim (cp hp)
  apply Filter.eventually_atTop.mp
  filter_upwards [fine,tM.eventually (eventually_gt_atTop 0),
    tM.eventually (eventually_ge_atTop (1/t)),tc.eventually_lt_const (show 0 < δ/2 by positivity)]
    with M hm pm lb err
  exact ⟨pm,(div_le_iff₀ pt).mp lb,err.le,hm⟩

lemma ring_value {k M n N : ℕ} {C B t δ : ℝ}
    (pc : 0 < C) (pb : 0 < B) (pt : 0 < t) (lt : t < 1/2) (pd : 0 < δ)
    (pm : 0 < (M:ℝ)) (lb : 1 ≤ (M:ℝ)*t) (err : C*(M:ℝ)⁻¹ ≤ δ/2)
    (growth : ∀ (N m : ℕ) (h : Fin N → ℕ) (a : Fin N → ℝ) (e : ℝ),
    1 ≤ m → (∀ j, 1 ≤ h j) → (∀ j, 0 ≤ a j) → 0 ≤ e →
    (∀ l : ℕ, 2 ≤ l → l ≤ m →
      (∑ j, if h j ≤ l then a j * ((k:ℝ)*l - ((k:ℝ)+1)*h j) else 0) ≤ e) →
    (m:ℝ)^k * ((∑ j, if h j ≤ 1 then a j else 0)-e) ≤
      B * (∑ j, if h j ≤ m then a j else 0))
    (x : Fin (n+1) → ℂ) (nx : ‖x‖ ≤ 1) (z : Fin N → Fin (n+1) → ℂ)
    (b : Fin N → ℂ) (w : Fin N → ℝ) (nw : ∀ j, 0 ≤ w j)
    (P : (Fin (n+1) → ℂ) → ℂ)
    (osc : ∀ u v, ‖u‖ ≤ 1 → (M:ℝ)*‖v-u‖^2 ≤ 2 → ‖P u‖^2 - δ/2 ≤ ‖P v‖^2)
    (h : Fin N → ℕ) (ph : ∀ j, 1 ≤ h j)
    (bin : ∀ j, (M:ℝ) * max (1-‖b j‖^2) (‖(b j)⁻¹ • z j - x‖^2/2) < h j)
    (mass : 1 ≤ C * (M:ℝ)^k * (∑ j, if h j ≤ 1 then w j else 0))
    (mom : ∀ l : ℕ, 2 ≤ l → 2*l ≤ M →
      (∑ j, if h j ≤ l then (w j * ‖P ((b j)⁻¹ • z j)‖^2) *
        ((k:ℝ)*l - ((k:ℝ)+1)*h j) else 0) ≤ ((M:ℝ)⁻¹)^(k+1)) :
    t^k * ‖P x‖^2 ≤ C * 2^k * B * (∑ j, if 1-t ≤ ‖b j‖ then
      w j * ‖P ((b j)⁻¹ • z j)‖^2 else 0) + δ := by
  let m := ⌊(M:ℝ)*t⌋₊
  have hm : 1 ≤ m := Nat.floor_pos.mpr lb
  have ml : (m:ℝ) ≤ (M:ℝ)*t := Nat.floor_le (by positivity)
  have rel : (M:ℝ)*t ≤ 2*m := by
    have low : (1:ℝ) ≤ m := by exact_mod_cast hm
    have high : (M:ℝ)*t < m+1 := Nat.lt_floor_add_one _
    linarith
  have bd : 2*m ≤ M := by
    have r : 2*(m:ℝ) ≤ M := by nlinarith [mul_lt_mul_of_pos_left lt pm]
    exact_mod_cast r
  let f j := ‖P ((b j)⁻¹ • z j)‖^2
  have nf : ∀ j, 0 ≤ f j := fun _ => sq_nonneg _
  have pin (j) (hj : h j ≤ 1) : ‖P x‖^2 - δ/2 ≤ f j := by
    apply osc x _ nx
    have q := (mul_le_mul_of_nonneg_left (le_max_right _ _) pm.le).trans_lt (bin j)
    have cj : (h j:ℝ) ≤ 1 := by exact_mod_cast hj
    linarith only [q,cj]
  have cap (j) (hj : h j ≤ m) : 1-t ≤ ‖b j‖ := by
    have q := (mul_le_mul_of_nonneg_left (le_max_left _ _) pm.le).trans_lt (bin j)
    have cj : (h j:ℝ) ≤ m := by exact_mod_cast hj
    have vv : 1-‖b j‖^2 ≤ t := le_of_mul_le_mul_left (q.le.trans (cj.trans ml)) pm
    by_contra! bad
    nlinarith [mul_nonneg (norm_nonneg (b j)) (show 0 ≤ 1-‖b j‖ by linarith)]
  have start := small_ball_value (by positivity : 0 < C*(M:ℝ)^k) h w f nw nf mass pin
  have g := growth N m h (fun j => w j * f j) (((M:ℝ)⁻¹)^(k+1)) hm ph
    (fun j => mul_nonneg (nw j) (nf j)) (by positivity) (fun l hl lm => mom l hl (by omega))
  have all : 0 ≤ (∑ j, if 1-t ≤ ‖b j‖ then w j * f j else 0) := by
    apply Finset.sum_nonneg
    intro j _
    split_ifs
    · exact mul_nonneg (nw j) (nf j)
    · exact le_rfl
  apply ring_cost (m:=m) pc pb pt (by linarith) pd all pm rel err start
  apply le_trans g
  apply mul_le_mul_of_nonneg_left _ pb.le
  apply Finset.sum_le_sum
  intro j _
  by_cases small : h j ≤ m
  · rw [if_pos small,if_pos (cap j small)]
  · rw [if_neg small]
    split_ifs
    · exact mul_nonneg (nw j) (nf j)
    · exact le_rfl

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1.H1 := by
  classical
  intro polar growth limits n d X sx k lo hi c hc sc zc diag δ pd
  have hk : 2 ≤ k := by omega
  obtain ⟨C,hc',geo⟩ := polar n d X sx k lo hi c hc sc zc diag
  obtain ⟨B,hb,step⟩ := growth k hk
  have pc : 0 < C := by linarith
  have pb : 0 < B := by linarith
  let D := C * 2^k * B
  have dp : 0 < D := by unfold D; positivity
  refine ⟨min (1/2) (δ/(4*D)),lt_min (by norm_num) (by positivity),?_⟩
  intro t pt sm F hF
  obtain ⟨lt,st⟩ := lt_min_iff.mp sm
  by_cases ne : F.Nonempty
  · obtain ⟨η,ph,panels⟩ := geo F hF
    let E := Fin (n+1) → ℂ
    let K := {x : E | (∑ l, x l * star (x l)) = 1 ∧ projPt x ∈ X}
    let obs := fun β : AmbientForm (HSpace n) (2*k) => fun x : E => ‖β (projPt x)‖
    have cf : ∀ f ∈ F.image obs, ContinuousOn f K := by
      intro f hf
      obtain ⟨β,hβ,rfl⟩ := Finset.mem_image.mp hf
      intro x hx
      have cp := lift_cont (normsum_one_ne hx.1)
      exact ((((hF β hβ).2.1 0).continuous.continuousAt.comp cp).norm).continuousWithinAt
    have reduced := limits n k K (units_over sx.1) D t η dp pt lt ph (F.image obs) (ne.image _) cf
    suffices result : ∃ (S : Set E) (L : (E → ℂ) →ₗ[ℂ] ℂ), S ⊆ K ∧
        (∀ β ∈ F.image obs, ∃ x ∈ S, η ≤ β x) ∧ (L (fun _ => 1)).re ≤ 2 ∧
        (∀ g : E → ℂ, Continuous g → (∀ x ∈ S, 0 ≤ (g x).re) → 0 ≤ (L g).re) ∧
        ∀ x ∈ S, ∀ P : E → ℂ, Differentiable ℂ P →
        ∀ g : E → ℂ, Continuous g → (∀ y ∈ S, 0 ≤ (g y).re) →
          (∀ y ∈ S, let b := ∑ i, star (x i) * y i; 1-t ≤ ‖b‖ → ‖P (b⁻¹ • y)‖^2 ≤ (g y).re) →
          t^k * ‖P x‖^2 ≤ D * (L g).re by
      obtain ⟨S,L,sk,hits,bound,pos,mean⟩ := result
      refine ⟨S,L,fun _ => D,fun _ hy => sk hy,?_,pos,continuous_const,fun _ _ => dp.le,?_,mean⟩
      · intro β hβ
        obtain ⟨x,mx,hx⟩ := hits (obs β) (Finset.mem_image_of_mem _ hβ)
        exact ⟨x,mx,norm_pos_iff.mp (ph.trans_le hx)⟩
      · have const : (fun _ : E => (D:ℂ)) = (D:ℂ) • (fun _ : E => (1:ℂ)) := by
          ext; simp
        rw [const,map_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
          zero_mul,sub_zero,← mul_assoc]
        apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ t*D))
        linarith only [(lt_div_iff₀ (by positivity)).mp st,pd]
    apply reduced
    intro G ε pe
    obtain ⟨R,fine⟩ := fine_enough (C:=C) G pt pe
    obtain ⟨M,N,z,w,rm,sz,hit,nw,dw,rows⟩ := panels R G
    obtain ⟨pm,lb,err,osc⟩ := fine M rm
    refine ⟨N,z,w,sz,?_,nw,dw,?_⟩
    · intro f hf
      obtain ⟨β,hβ,rfl⟩ := Finset.mem_image.mp hf
      exact hit β hβ
    · intro i P hP cp
      let b := fun j => ∑ a, star (z i a) * z j a
      let r := fun j => (M:ℝ) * max (1-‖b j‖^2) (‖(b j)⁻¹ • z j - z i‖^2/2)
      let h := fun j => 1 + ⌊r j⌋₊
      have ph' (j) : 1 ≤ h j := by unfold h; omega
      have bin (j) : r j < (h j:ℝ) := by
        unfold h
        rw [Nat.cast_add,Nat.cast_one,add_comm]
        exact Nat.lt_floor_add_one _
      exact ring_value pc pb pt lt pe pm lb err step (z i) (normsum_bound (sz i).1) z b w nw P
        (osc P hP cp) h ph' bin (rows i).1 ((rows i).2 P hP cp)
  · refine ⟨∅,0,fun _ => 0,?_,?_,?_,continuous_const,?_,?_,?_⟩
    · simp
    · exact fun β hb => False.elim (ne ⟨β,hb⟩)
    · simp
    · simp
    · simpa using pd
    · simp

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2
