import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-
Finite responses on a large parameter ball. H1 is the geometric input. It asks for
weighted samples and a noisy first-order rotation identity, with no polynomials,
differentiability, cardinality bound or continuity of a labelling. DiscreteComplex
obtains regular slices via dyadic estimates and two compactness arguments.
H2 is a function-theoretic estimate independent of the variety and the cycle.
Packing and Gauge pass to a smaller net while keeping one detector per test.
-/
namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.S_wp_hodge_conjecture Set Metric Filter
open scoped BigOperators Topology

def H1 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (2*k) X → 2 ≤ k →
  ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ α, OffDiagonalTest X (2*k) k α → period α c = 0) →
  ∃ C : ℝ, 1 ≤ C ∧
  ∀ F : Finset (AmbientForm (HSpace n) (2*k)), (∀ β ∈ F,
    (∀ z ∈ X, ‖β z‖ ≤ 1) ∧ (∀ r : ℕ, ContDiff ℝ r β) ∧
    (∀ (U : Set (HChartSpace (2*k))) (g : HChartSpace (2*k) → (Fin (n+1) → ℂ)),
        HolLiftInto X U g → ∀ u ∈ U,
          let Q := fun v => projPt (g v)
          let D := fderiv ℝ Q u
          ∀ v : Fin (2*k+1) → HChartSpace (2*k),
            extDeriv β (Q u) (fun i => D (v i)) = 0) ∧ period β c ≠ 0) →
  let E := Fin (n+1) → ℂ
  let D := Fin k → ℂ
  ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ →
    ∃ (N : ℕ) (x : Fin N → Fin N → ℝ) (z : Fin N → E) (w : Fin N → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∑ j, w j) ≤ C ∧
    (∀ i r, δ ≤ r → r ≤ 1 → r^(2*k) ≤ ∑ j, if dist (x i) (x j) < r then w j else 0) ∧
    (∀ i, (∑ j, z i j * star (z i j)) = 1 ∧ projPt (z i) ∈ X) ∧
    (∀ β ∈ F, ∃ i, η ≤ ‖β (projPt (z i))‖) ∧
    (∀ i j, ‖z i - z j‖ ≤ dist (x i) (x j) + δ) ∧
    ∀ i, ∃ φ : D → Fin N, φ 0 = i ∧
      let b := fun u => ∑ j, star (z i j) * z (φ u) j
      let g := fun u => (b u)⁻¹ • z (φ u)
      (∀ u ∈ ball 0 5, 1 ≤ C * ‖b u‖) ∧
      (∀ u ∈ ball 0 5, ∀ v ∈ ball 0 5,
        ‖u-v‖ ≤ C * dist (x (φ u)) (x (φ v)) + δ) ∧
      ∀ u ∈ ball 0 4, ∀ h : D, ‖h‖ ≤ 1 →
        ‖g (u + Complex.I • h) - g u - Complex.I • (g (u+h)-g u)‖ ≤ C * ‖h‖^2 + δ

def H2 : Prop :=
  ∀ (n k : ℕ) (C : ℝ), 1 ≤ C →
  let D := Fin k → ℂ
  let E := Fin (n+1) → ℂ
  ∃ K : ℝ, 1 ≤ K ∧ ∀ ε : ℝ, 0 < ε →
    ∃ (M : ℕ) (m : Fin M → ℕ) (a : ∀ l, Fin (m l+1) → Fin k),
    ∀ f : D → E, (∀ u ∈ ball 0 3, ‖f u‖ ≤ C) →
      (∀ u ∈ ball 0 3, ∀ j, DifferentiableAt ℂ (fun z => f (Function.update u j z)) (u j)) →
    ∃ v : Fin M → E, (∑ l, ‖v l‖) ≤ K ∧
      ∀ u, ‖u‖ ≤ 1 →
        ‖f u - (f 0 + ∑ l, (∏ j, u (a l j)) • v l)‖ ≤ ε

namespace DiscreteComplex

open Set Metric Filter
open scoped BigOperators Topology

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {C δ : ℝ} {g : D → E}

lemma midpoint {x h : D} (hx : ‖x‖ < 4) (hh : ‖h‖ ≤ 1)
    (cr : ∀ u ∈ ball 0 4, ∀ v : D, ‖v‖ ≤ 1 →
      ‖g (u + Complex.I • v) - g u - Complex.I • (g (u+v)-g u)‖ ≤ C * ‖v‖^2 + δ) :
    ‖g (x-h)-g x + (g (x+h)-g x)‖ ≤ 2 * (C * ‖h‖^2 + δ) := by
  have he : ‖Complex.I • h‖ = ‖h‖ := by rw [norm_smul,Complex.norm_I,one_mul]
  have first := cr x (mem_ball_zero_iff.mpr hx) h hh
  have second := cr x (mem_ball_zero_iff.mpr hx) (Complex.I • h) (he.le.trans hh)
  rw [smul_smul,Complex.I_mul_I,neg_one_smul,← sub_eq_add_neg,he] at second
  let v := g (x-h) - g x - Complex.I • (g (x + Complex.I • h)-g x)
  let w := g (x + Complex.I • h) - g x - Complex.I • (g (x+h)-g x)
  have eq : g (x-h)-g x + (g (x+h)-g x) = v + Complex.I • w := by
    unfold w
    rw [smul_sub,smul_smul,Complex.I_mul_I,neg_one_smul]
    unfold v
    abel
  rw [eq,two_mul]
  refine (norm_add_le _ _).trans (add_le_add second ?_)
  rw [norm_smul,Complex.norm_I,one_mul]
  exact first

lemma doubled {x h : D} (hx : ‖x‖ ≤ 3) (hh : ‖h‖ ≤ 1/2)
    (cr : ∀ u ∈ ball 0 4, ∀ v : D, ‖v‖ ≤ 1 →
      ‖g (u + Complex.I • v) - g u - Complex.I • (g (u+v)-g u)‖ ≤ C * ‖v‖^2 + δ) :
    ‖g (x+(h+h))-g x - ((2:ℂ) • (g (x+h)-g x))‖ ≤ 2 * (C * ‖h‖^2 + δ) := by
  have sx : ‖x+h‖ < 4 := by linarith [norm_add_le x h]
  have mid := midpoint sx (show ‖h‖ ≤ 1 by linarith) cr
  rw [add_sub_cancel_right,add_assoc] at mid
  have eq : g (x+(h+h))-g x - ((2:ℂ) • (g (x+h)-g x)) =
      g x - g (x+h) + (g (x+(h+h)) - g (x+h)) := by
    rw [two_smul]
    abel
  rw [eq]
  exact mid

lemma near_lipschitz (pc : 1 ≤ C) (pd : 0 ≤ δ)
    (bound : ∀ u ∈ ball 0 5, ‖g u‖ ≤ C)
    (cr : ∀ u ∈ ball 0 4, ∀ v : D, ‖v‖ ≤ 1 →
      ‖g (u + Complex.I • v) - g u - Complex.I • (g (u+v)-g u)‖ ≤ C * ‖v‖^2 + δ)
    {x h : D} (hx : ‖x‖ ≤ 3) (hh : ‖h‖ ≤ 1) :
    ‖g (x+h)-g x‖ ≤ 6*C * ‖h‖ + 2*δ := by
  have c : 0 ≤ C := by linarith
  have bx := bound x (mem_ball_zero_iff.mpr (show ‖x‖ < 5 by linarith))
  have aux (n : ℕ) {v : D} (hv : ‖v‖ ≤ 1) (lower : 1 ≤ 2^n * ‖v‖) :
      ‖g (x+v)-g x‖ ≤ 6*C * ‖v‖ - 2*C*‖v‖^2 + 2*δ := by
    induction n generalizing v with
    | zero =>
      rw [pow_zero,one_mul] at lower
      have a := bound (x+v) (mem_ball_zero_iff.mpr (by linarith [norm_add_le x v]))
      rw [le_antisymm hv lower]
      linarith [norm_sub_le (g (x+v)) (g x)]
    | succ n ih =>
      by_cases hsmall : ‖v‖ ≤ 1/2
      · have eq : ‖v+v‖ = 2 * ‖v‖ := by rw [← two_smul ℂ,norm_smul]; norm_num
        rw [pow_succ,mul_assoc] at lower
        have a := ih (v:=v+v) (by linarith) (by rwa [eq])
        rw [eq] at a
        have b := doubled hx hsmall cr
        have d' := norm_sub_norm_le ((2:ℂ) • (g (x+v) - g x)) (g (x+(v+v)) - g x)
        rw [norm_sub_rev ((2:ℂ) • (g (x+v) - g x)) (g (x+(v+v)) - g x)] at d'
        rw [norm_smul] at d'
        norm_num at d'
        linarith only [a,b,d',mul_nonneg c (sq_nonneg ‖v‖)]
      · have a := bound (x+v) (mem_ball_zero_iff.mpr (by linarith [norm_add_le x v]))
        have est : 2 ≤ 6*‖v‖-2*‖v‖^2 := by nlinarith
        linarith only [norm_sub_le (g (x+v)) (g x),a,bx,pd,mul_le_mul_of_nonneg_left est c]
  by_cases zero : h = 0
  · rw [zero,add_zero,sub_self,norm_zero,norm_zero,mul_zero,zero_add]
    positivity
  have ph := norm_pos_iff.mpr zero
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (‖h‖⁻¹) (by norm_num : (1:ℝ) < 2)
  have low : 1 ≤ 2^n * ‖h‖ := (inv_le_iff_one_le_mul₀ ph).mp hn.le
  linarith only [aux n hh low,mul_nonneg c (sq_nonneg ‖h‖)]

lemma compact_limit {F : Type} [NormedAddCommGroup F] [ProperSpace F] (f : ℕ → F) (R : ℝ)
    (b : ∀ᶠ n in atTop, ‖f n‖ ≤ R) :
    ∃ x : F, ‖x‖ ≤ R ∧ Tendsto f (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 x) := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have h : (↑(Ultrafilter.map f U) : Filter F) ≤ 𝓟 (closedBall 0 R) := by
    change Filter.map f (U : Filter ℕ) ≤ 𝓟 (closedBall 0 R)
    rw [le_principal_iff,mem_map]
    apply (Ultrafilter.of_le (atTop : Filter ℕ))
    filter_upwards [b] with n hn
    exact mem_closedBall_zero_iff.mpr hn
  obtain ⟨x,hx,e⟩ := (isCompact_closedBall (0:F) R).ultrafilter_le_nhds _ h
  exact ⟨x,mem_closedBall_zero_iff.mp hx,e⟩

lemma blowup_norm {x : D} (g : D → E) (v : D) {t : ℝ} (pt : 0 < t)
    (hp : ‖x‖ ≤ 3) (tiny : ‖v‖ ≤ t) (pc : 1 ≤ C)
    (bound : ∀ u ∈ ball 0 5, ‖g u‖ ≤ C)
    (cr : ∀ u ∈ ball 0 4, ∀ h : D, ‖h‖ ≤ 1 →
      ‖g (u + Complex.I • h) - g u - Complex.I • (g (u+h)-g u)‖ ≤ C * ‖h‖^2 + 0) :
    ‖(t:ℂ) • (g (x+(t:ℂ)⁻¹ • v) - g x)‖ ≤ 6*C*‖v‖ := by
  have e : ‖(t:ℂ)⁻¹ • v‖ = ‖v‖/t := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pt,div_eq_inv_mul]
  have h := near_lipschitz pc (le_refl 0) bound cr hp
    (show ‖(t:ℂ)⁻¹ • v‖ ≤ 1 by rwa [e,div_le_one pt])
  rw [e,mul_zero,add_zero] at h
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pt]
  refine (mul_le_mul_of_nonneg_left h pt.le).trans_eq ?_
  field_simp

lemma sampled_length (v : D) {t : ℝ} (pt : 0 < t) :
    ‖(t:ℂ)⁻¹ • v‖ = ‖v‖/t := by
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pt,div_eq_inv_mul]

lemma remainder {x : D} (hp : ‖x‖ ≤ 3) (v : D) (hv : ‖v‖ ≤ 1)
    (cr : ∀ u ∈ ball 0 4, ∀ h : D, ‖h‖ ≤ 1 →
      ‖g (u + Complex.I • h) - g u - Complex.I • (g (u+h)-g u)‖ ≤ C * ‖h‖^2 + 0) :
    let a := fun t : ℝ => (t:ℂ) • (g (x+(t:ℂ)⁻¹ • v) - g x)
    ∀ n : ℕ, ‖a (2^n) - (g (x+v) - g x)‖ ≤ C*‖v‖^2*(1-(2^n:ℝ)⁻¹) := by
  intro a n
  induction n with
  | zero => simp [a]
  | succ n ih =>
    let t : ℝ := 2^n
    have pt : 0 < t := by unfold t; positivity
    have tt : 1 ≤ t := one_le_pow₀ (by norm_num)
    let w := ((↑(2*t) : ℂ))⁻¹ • v
    have len : ‖w‖ = ‖v‖ / (2*t) := sampled_length v (by positivity)
    have tiny : ‖w‖ ≤ 1/2 := by
      rw [len,div_le_iff₀ (by positivity : 0 < 2*t)]
      linarith
    have tw : w+w = (t:ℂ)⁻¹ • v := by
      rw [← two_smul ℂ]
      unfold w
      rw [smul_smul]
      push_cast
      have nz : (t:ℂ) ≠ 0 := by exact_mod_cast pt.ne'
      congr 1
      field_simp
    have e := doubled hp tiny cr
    rw [tw,len,add_zero] at e
    have eq : a t - a (2*t) =
        (t:ℂ) • (g (x+(t:ℂ)⁻¹ • v) - g x - ((2:ℂ) • (g (x+w)-g x))) := by
      rw [smul_sub,smul_smul]
      unfold a w
      push_cast
      rw [mul_comm (t:ℂ) 2]
    have inc : ‖a (2*t) - a t‖ ≤ C * ‖v‖^2 / (2*t) := by
      rw [norm_sub_rev,eq,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pt]
      refine (mul_le_mul_of_nonneg_left e pt.le).trans_eq ?_
      field_simp
    rw [pow_succ' (2:ℝ) n]
    change ‖a (2*t) - (g (x+v) - g x)‖ ≤ _
    have h := norm_add_le (a (2*t) - a t) (a t - (g (x+v) - g x))
    rw [sub_add_sub_cancel] at h
    refine h.trans ((add_le_add inc ih).trans_eq ?_)
    change C * ‖v‖^2 / (2*t) + C * ‖v‖^2 * (1-t⁻¹) = C * ‖v‖^2 * (1-(2*t)⁻¹)
    field_simp
    ring

lemma jensen_add {F : Type} [NormedAddCommGroup F] (A : D → F) (z : A 0 = 0)
    (eq : ∀ u v, A (u-v)-A u + (A (u+v)-A u) = 0) :
    ∀ u v, A (u+v) = A u + A v := by
  intro u v
  let a := (2:ℂ)⁻¹ • (u+v)
  have h : a+a = u+v := by
    rw [← two_smul ℂ]
    exact smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0) _
  have f := eq a (u-a)
  have r : a-(u-a) = v := by
    calc
      _ = a+a-u := by abel
      _ = v := by rw [h]; abel
  rw [r,show a+(u-a) = u by abel] at f
  have e := eq a a
  rw [sub_self,z,h] at e
  apply sub_eq_zero.mp
  calc
    _ = 0-A a + (A (u+v)-A a) - (A v-A a + (A u-A a)) := by abel
    _ = 0 := by rw [f,e,sub_zero]

lemma complex_map {k n : ℕ} (A : (Fin k → ℂ) → (Fin n → ℂ))
    (z : A 0 = 0) (add : ∀ u v, A (u+v) = A u + A v)
    (rot : ∀ u, A (Complex.I • u) = Complex.I • A u)
    (bound : ∀ v, ‖A v‖ ≤ C*‖v‖) :
    ∀ (a : ℂ) v, A (a • v) = a • A v := by
  let f : (Fin k → ℂ) →+ (Fin n → ℂ) := {toFun := A, map_zero' := z, map_add' := add}
  have c : Continuous f := by
    apply continuous_of_continuousAt_zero
    rw [ContinuousAt,map_zero,tendsto_zero_iff_norm_tendsto_zero]
    have upper : Tendsto (fun x : Fin k → ℂ => C * ‖x‖) (𝓝 0) (𝓝 0) := by
      have h : Continuous (fun x : Fin k → ℂ => C * ‖x‖) := continuous_const.mul continuous_norm
      simpa using h.tendsto (0 : Fin k → ℂ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds upper (Eventually.of_forall fun x => norm_nonneg (f x))
        (Eventually.of_forall bound)
  have real (a : ℝ) (x) : A ((a:ℂ) • x) = (a:ℂ) • A x := by
    rw [Complex.coe_smul,Complex.coe_smul]
    exact (f.toRealLinearMap c).map_smul a x
  intro a v
  conv_lhs => arg 1; lhs; rw [← Complex.re_add_im a]
  rw [add_smul,add,← smul_smul,real,real,rot,smul_smul,← add_smul,Complex.re_add_im]

lemma scaled_est {x : D} (hx : ‖x‖ ≤ 3) (u v : D) {t : ℝ} (pt : 0 < t)
    (hu : ‖u‖ < t) (hv : ‖v‖ ≤ t)
    (cr : ∀ w ∈ ball 0 4, ∀ h : D, ‖h‖ ≤ 1 →
      ‖g (w + Complex.I • h) - g w - Complex.I • (g (w+h)-g w)‖ ≤ C * ‖h‖^2 + 0) :
    let G := fun v => (t:ℂ) • (g (x+(t:ℂ)⁻¹ • v) - g x)
    ‖G (u-v) - G u + (G (u+v) - G u)‖ ≤ (2*C*‖v‖^2)/t ∧
    ‖G (Complex.I • v) - Complex.I • G v‖ ≤ (C*‖v‖^2)/t := by
  intro G
  have tu : ‖(t:ℂ)⁻¹ • u‖ < 1 := by rw [sampled_length _ pt,div_lt_one pt]; exact hu
  have tv : ‖(t:ℂ)⁻¹ • v‖ ≤ 1 := by rw [sampled_length _ pt,div_le_one pt]; exact hv
  have near : ‖x+(t:ℂ)⁻¹ • u‖ < 4 := by linarith [norm_add_le x ((t:ℂ)⁻¹ • u)]
  constructor
  · have h := midpoint near tv cr
    rw [sampled_length _ pt,add_zero] at h
    unfold G
    rw [smul_sub (t:ℂ)⁻¹,smul_add (t:ℂ)⁻¹,← add_sub_assoc x,← add_assoc x,
      ← smul_sub (t:ℂ),← smul_sub (t:ℂ),← smul_add (t:ℂ),
      sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pt]
    refine (mul_le_mul_of_nonneg_left h pt.le).trans_eq ?_
    field_simp
  · have h := cr x (mem_ball_zero_iff.mpr (show ‖x‖ < 4 by linarith)) _ tv
    rw [sampled_length _ pt,add_zero] at h
    unfold G
    rw [smul_comm (t:ℂ)⁻¹ Complex.I,smul_comm Complex.I (t:ℂ),← smul_sub,
      norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pt]
    refine (mul_le_mul_of_nonneg_left h pt.le).trans_eq ?_
    field_simp

lemma limit_zero {F : Type} [NormedAddCommGroup F] {l : Filter ℕ} [l.NeBot] (le : l ≤ atTop) (f : ℕ → F)
    {a : F} (lim : Tendsto f l (𝓝 a)) (B : ℝ) (small : ∀ᶠ n in l, ‖f n‖ ≤ B / (2^n)) :
    a = 0 := by
  have t : Tendsto (fun n : ℕ => (2:ℝ)^n) l atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).mono_left le
  have u : Tendsto (fun n : ℕ => B/(2:ℝ)^n) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop t
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto lim.norm u small)

lemma tangent [ProperSpace E] (pc : 1 ≤ C)
    (bound : ∀ u ∈ ball 0 5, ‖g u‖ ≤ C)
    (cr : ∀ u ∈ ball 0 4, ∀ h : D, ‖h‖ ≤ 1 →
      ‖g (u + Complex.I • h) - g u - Complex.I • (g (u+h)-g u)‖ ≤ C * ‖h‖^2 + 0)
    (x : D) (hx : ‖x‖ ≤ 3) :
    ∃ A : D → E, A 0 = 0 ∧ (∀ u v, A (u+v) = A u + A v) ∧
      (∀ v, A (Complex.I • v) = Complex.I • A v) ∧
      (∀ v, ‖A v‖ ≤ 6*C*‖v‖) ∧
      ∀ v, ‖v‖ ≤ 1 → ‖g (x+v) - g x - A v‖ ≤ C*‖v‖^2 := by
  let l : Filter ℕ := (Ultrafilter.of atTop : Ultrafilter ℕ)
  have le : l ≤ atTop := Ultrafilter.of_le _
  let t := fun n : ℕ => (2:ℝ)^n
  have pt (n) : 0 < t n := by unfold t; positivity
  have up : Tendsto t atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  let a := fun v : D => fun n : ℕ => ((t n):ℂ) • (g (x+((t n):ℂ)⁻¹ • v) - g x)
  have bounded (v : D) : ∀ᶠ n in atTop, ‖a v n‖ ≤ 6*C*‖v‖ := by
    filter_upwards [up.eventually (eventually_ge_atTop ‖v‖)] with n hn
    exact blowup_norm g v (pt n) hx hn pc bound cr
  choose A normA lim using (fun v => compact_limit (a v) _ (bounded v))
  have zero : A 0 = 0 := by
    apply norm_le_zero_iff.mp
    simpa using normA 0
  have est (u v : D) : ∀ᶠ n in l,
      ‖a (u-v) n - a u n + (a (u+v) n - a u n)‖ ≤ (2*C*‖v‖^2)/t n ∧
      ‖a (Complex.I • v) n - Complex.I • a v n‖ ≤ (C*‖v‖^2)/t n := by
    filter_upwards [(up.mono_left le).eventually (eventually_gt_atTop ‖u‖),
        (up.mono_left le).eventually (eventually_ge_atTop ‖v‖)] with n hu hv
    exact scaled_est hx u v (pt n) hu hv cr
  refine ⟨A,zero,jensen_add A zero ?_,?_,normA,?_⟩
  · intro u v
    exact limit_zero le _
      (((lim (u-v)).sub (lim u)).add ((lim (u+v)).sub (lim u)))
      (2*C*‖v‖^2) ((est u v).mono fun _ h => h.1)
  · intro v
    apply sub_eq_zero.mp
    exact limit_zero le _
      ((lim (Complex.I • v)).sub (tendsto_const_nhds.smul (lim v)))
      (C*‖v‖^2) ((est 0 v).mono fun _ h => h.2)
  · intro v hv
    rw [norm_sub_rev]
    refine le_of_tendsto ((lim v).sub tendsto_const_nhds).norm ?_
    exact Eventually.of_forall fun n => (remainder hx v hv cr n).trans
      (mul_le_of_le_one_right (mul_nonneg (by linarith) (sq_nonneg _))
        (sub_le_self _ (by positivity)))

lemma coordinate_differentiable {n k : ℕ} {f : (Fin k → ℂ) → (Fin n → ℂ)}
    (pc : 1 ≤ C)
    (bound : ∀ u ∈ ball 0 5, ‖f u‖ ≤ C)
    (cr : ∀ u ∈ ball 0 4, ∀ h : Fin k → ℂ, ‖h‖ ≤ 1 →
      ‖f (u + Complex.I • h) - f u - Complex.I • (f (u+h)-f u)‖ ≤ C * ‖h‖^2 + 0)
    (x : Fin k → ℂ) (hx : x ∈ ball 0 3) (j : Fin k) :
    DifferentiableAt ℂ (fun z => f (Function.update x j z)) (x j) := by
  obtain ⟨A,hA,add,rot,budget,rem⟩ := tangent pc bound cr x (mem_ball_zero_iff.mp hx).le
  let v : Fin k → ℂ := Pi.single j 1
  have ev (a : ℂ) : Function.update x j (x j+a) = x + a • v := by
    ext r
    by_cases h : r = j
    · subst r
      simp [v]
    · simp [v,h,Function.update_of_ne]
  have normv : ‖v‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro r
    by_cases h : r = j <;> simp [v,h]
  have d : HasDerivAt (fun z => f (Function.update x j z)) (A v) (x j) := by
    apply hasDerivAt_iff_isLittleO_nhds_zero.mpr
    apply Asymptotics.isLittleO_iff.mpr
    intro ε he
    have pC : 0 < C := by linarith
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (lt_min zero_lt_one (div_pos he pC))] with a ha
    obtain ⟨sa,ta⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp ha)
    have le : ‖a • v‖ ≤ ‖a‖ := by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) normv
    rw [ev a,Function.update_eq_self,← complex_map A hA add rot budget]
    refine (rem _ (le.trans sa.le)).trans ?_
    have s : ‖a‖ * C < ε := (lt_div_iff₀ pC).mp ta
    calc
      _ ≤ C * ‖a‖^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) le 2) pC.le
      _ = (‖a‖*C) * ‖a‖ := by ring
      _ ≤ ε*‖a‖ := mul_le_mul_of_nonneg_right s.le (norm_nonneg _)
  exact d.differentiableAt

lemma closes :
  ∀ (n k : ℕ) (C ε : ℝ), 1 ≤ C → 0 < ε →
  let D := Fin k → ℂ
  let E := Fin (n+1) → ℂ
  ∃ δ : ℝ, 0 < δ ∧
  ∀ g : D → E, (∀ u ∈ ball 0 5, ‖g u‖ ≤ C) →
    (∀ u ∈ ball 0 4, ∀ h : D, ‖h‖ ≤ 1 →
      ‖g (u + Complex.I • h) - g u - Complex.I • (g (u+h)-g u)‖ ≤ C * ‖h‖^2 + δ) →
    ∃ f : D → E, (∀ u ∈ ball 0 3, ‖f u‖ ≤ C) ∧
      (∀ u ∈ ball 0 3, ∀ j, DifferentiableAt ℂ (fun z => f (Function.update u j z)) (u j)) ∧
      ∀ u, ‖u‖ ≤ 1 → ‖f u-g u‖ ≤ ε := by
  intro n k C ε pc pe D E
  classical
  let e := fun a : ℕ => (1:ℝ)/((a:ℝ)+1)
  have positive (a) : 0 < e a := by unfold e; positivity
  by_contra! denied
  choose g bound cr fail using fun a => denied (e a) (positive a)
  let l : Filter ℕ := (Ultrafilter.of atTop : Ultrafilter ℕ)
  have le : l ≤ atTop := Ultrafilter.of_le _
  have small : Tendsto e l (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left le
  have pick (x : D) : ∃ y : E, x ∈ ball (0:D) 5 →
      ‖y‖ ≤ C ∧ Tendsto (fun a => g a x) l (𝓝 y) := by
    by_cases h : x ∈ ball (0:D) 5
    · obtain ⟨y,bd,ty⟩ := compact_limit (fun a => g a x) C
        (Eventually.of_forall fun a => bound a x h)
      exact ⟨y,fun _ => ⟨bd,ty⟩⟩
    · exact ⟨0,fun h' => False.elim (h h')⟩
  choose f bf using pick
  have size : ∀ u ∈ ball 0 5, ‖f u‖ ≤ C := fun u hu => (bf u hu).1
  have cond : ∀ u ∈ ball 0 4, ∀ h : D, ‖h‖ ≤ 1 →
      ‖f (u + Complex.I • h) - f u - Complex.I • (f (u+h)-f u)‖ ≤ C * ‖h‖^2 + 0 := by
    intro u hu h hh
    have v := mem_ball_zero_iff.mp hu
    have w : ‖Complex.I • h‖ = ‖h‖ := by rw [norm_smul,Complex.norm_I,one_mul]
    have t0 := (bf u (mem_ball_zero_iff.mpr (by linarith))).2
    have t1 := (bf (u+h) (mem_ball_zero_iff.mpr (by linarith [norm_add_le u h]))).2
    have t2 := (bf (u+Complex.I • h)
      (mem_ball_zero_iff.mpr (by linarith [norm_add_le u (Complex.I • h)]))).2
    refine le_of_tendsto_of_tendsto
      ((t2.sub t0).sub (tendsto_const_nhds.smul (t1.sub t0))).norm
      (tendsto_const_nhds.add small) ?_
    exact Eventually.of_forall fun a => cr a u hu h hh
  have smaller : ∀ u ∈ ball 0 3, ‖f u‖ ≤ C :=
    fun u hu => size u (ball_subset_ball (by norm_num : (3:ℝ) ≤ 5) hu)
  choose y py distant using fun a => fail a f smaller (coordinate_differentiable pc size cond)
  obtain ⟨x,hx,conv⟩ := compact_limit y 1 (Eventually.of_forall py)
  have normlim : Tendsto (fun a => ‖y a-x‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp conv
  have self : Tendsto (fun a => ‖g a x - f x‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (bf x (mem_ball_zero_iff.mpr (by linarith))).2
  have upper : Tendsto (fun a => 12*C*‖y a-x‖ + ‖g a x - f x‖ + 2*e a) l (𝓝 0) := by
    simpa using (((normlim.const_mul (12*C)).add self).add (small.const_mul 2))
  obtain ⟨a,hnear,herror⟩ :=
    ((normlim.eventually_lt_const zero_lt_one).and (upper.eventually_lt_const pe)).exists
  have sx : ‖x‖ ≤ 3 := by linarith
  have first := near_lipschitz pc (le_refl 0) size cond sx hnear.le
  have second := near_lipschitz pc (positive a).le (bound a) (cr a) sx hnear.le
  rw [show x+(y a-x) = y a by abel] at first second
  have t1 := norm_add_le (f (y a)-f x) (f x-g a x)
  rw [sub_add_sub_cancel,norm_sub_rev (f x) (g a x)] at t1
  have t2 := norm_add_le (f (y a)-g a x) (g a x-g a (y a))
  rw [sub_add_sub_cancel,norm_sub_rev (g a x) (g a (y a))] at t2
  linarith only [distant a,first,second,t1,t2,herror]

end DiscreteComplex

namespace Packing

lemma weight_bound {N : ℕ} {x : Fin N → Fin N → ℝ} {w : Fin N → ℝ}
    {ρ : ℝ} {k : ℕ} (S : Finset (Fin N)) (hw : ∀ i, 0 ≤ w i)
    (lower : ∀ i, ρ^(2*k) ≤ ∑ j, if dist (x i) (x j) < ρ then w j else 0)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2*ρ ≤ dist (x i) (x j)) :
    (S.card:ℝ) * ρ^(2*k) ≤ ∑ j, w j := by
  have single (j : Fin N) :
      (∑ i ∈ S, if dist (x i) (x j) < ρ then w j else 0) ≤ w j := by
    by_cases hit : ∃ i ∈ S, dist (x i) (x j) < ρ
    · obtain ⟨i,hi,near⟩ := hit
      rw [Finset.sum_eq_single_of_mem i hi]
      · rw [if_pos near]
      intro b hb hbi
      have far := sep b hb i hi hbi
      have tri := dist_triangle (x b) (x j) (x i)
      rw [dist_comm (x j) (x i)] at tri
      exact if_neg (by linarith)
    · have none (i) (hi : i ∈ S) : ¬dist (x i) (x j) < ρ :=
        fun h => hit ⟨i,hi,h⟩
      rw [Finset.sum_eq_zero (fun i hi => if_neg (none i hi))]
      exact hw j
  calc
    _ = ∑ _i ∈ S, ρ^(2*k) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, ∑ j, if dist (x i) (x j) < ρ then w j else 0 :=
      Finset.sum_le_sum (fun i _ => lower i)
    _ ≤ ∑ j, w j := by rw [Finset.sum_comm]; exact Finset.sum_le_sum (fun j _ => single j)

lemma weighted_net {N : ℕ} {x : Fin N → Fin N → ℝ} {w : Fin N → ℝ}
    {ρ : ℝ} {k : ℕ} (pr : 0 < ρ) (hw : ∀ i, 0 ≤ w i)
    (lower : ∀ i, ρ^(2*k) ≤ ∑ j, if dist (x i) (x j) < ρ then w j else 0) :
    ∃ S : Finset (Fin N), (S.card:ℝ) * ρ^(2*k) ≤ ∑ j, w j ∧
      ∀ j, ∃ i ∈ S, dist (x i) (x j) < 2*ρ := by
  classical
  let P := fun S : Finset (Fin N) =>
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2*ρ ≤ dist (x i) (x j)
  let good := Finset.univ.filter P
  have ok (s) : s ∈ good ↔ P s := by simp [good]
  have empty : (∅ : Finset (Fin N)) ∈ good := (ok ∅).mpr (by simp [P])
  obtain ⟨S,hS,maxS⟩ := Finset.exists_max_image good Finset.card ⟨∅,empty⟩
  have sep := (ok S).mp hS
  refine ⟨S,weight_bound S hw lower sep,?_⟩
  intro j
  by_contra! miss
  have out : j ∉ S := by
    intro mem
    have b := miss j mem
    rw [dist_self] at b
    linarith
  have extend : P (insert j S) := by
    intro a ha b hb ne
    rcases Finset.mem_insert.mp ha with rfl|haS <;> rcases Finset.mem_insert.mp hb with rfl|hbS
    · exact False.elim (ne rfl)
    · rw [dist_comm]; exact miss _ hbS
    · exact miss _ haS
    · exact sep a haS b hbS ne
  have bound := maxS (insert j S) ((ok _).mpr extend)
  rw [Finset.card_insert_of_notMem out] at bound
  omega

lemma labels {N : ℕ} {I : Type} [Fintype I] (lab : I → Fin N)
    (S : Finset (Fin N)) :
    ∃ (m : ℕ) (e : Fin m → Fin N), m ≤ S.card + Fintype.card I ∧
      (∀ i ∈ S, ∃ j, e j = i) ∧ ∀ a, ∃ j, e j = lab a := by
  let T := S ∪ Finset.univ.image lab
  let h := (Fintype.equivFin ↥T).symm
  refine ⟨Fintype.card ↥T,fun i => (h i).val,?_,?_,?_⟩
  · rw [Fintype.card_coe]
    exact (Finset.card_union_le S _).trans
      (Nat.add_le_add_left (Finset.card_image_le.trans_eq Finset.card_univ) _)
  · intro i hi
    obtain ⟨j,hj⟩ := h.surjective ⟨i,Finset.mem_union_left _ hi⟩
    exact ⟨j,congrArg Subtype.val hj⟩
  · intro a
    have ha : lab a ∈ T := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
    obtain ⟨j,hj⟩ := h.surjective ⟨lab a,ha⟩
    exact ⟨j,congrArg Subtype.val hj⟩

end Packing

namespace Gauge

lemma coord {n : ℕ} {x y z : Fin (n+1) → ℂ} (hx : ‖x‖ ≤ 1) :
    ‖(∑ j, star (x j) * y j) - (∑ j, star (x j) * z j)‖ ≤
      ((n:ℝ)+1) * ‖y-z‖ := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _j : Fin (n+1), ‖y-z‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro j _
      rw [← mul_sub,norm_mul,norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm x j).trans hx)).trans
        (norm_le_pi_norm (y-z) j)
    _ = _ := by simp

lemma transport {n : ℕ} {C ρ r : ℝ} (pc : 1 ≤ C) (pr : 0 < ρ) (sr : r ≤ 1)
    (size : 64 * (C+1)^2 * ((n:ℝ)+2) * ρ = r)
    {x y z : Fin (n+1) → ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (strong : 1 ≤ C * ‖∑ j, star (x j) * y j‖) (close : ‖y-z‖ ≤ 3*ρ) :
    let a := ∑ j, star (x j) * y j
    let b := ∑ j, star (x j) * z j
    b ≠ 0 ∧ ‖b⁻¹ • z - a⁻¹ • y‖ ≤ r/2 := by
  intro a b
  have nz : 0 ≤ (n:ℝ) := by positivity
  have c0 : 0 < C := by linarith
  have N0 : 0 ≤ (n:ℝ)+1 := by positivity
  have d : ‖a-b‖ ≤ ((n:ℝ)+1) * (3*ρ) :=
    (coord (z:=z) (y:=y) hx).trans (mul_le_mul_of_nonneg_left close N0)
  have large : 64 * (C+1)^2 * ((n:ℝ)+2) ≤ 1 / ρ := by
    rw [le_div_iff₀ pr]
    exact size.le.trans sr
  have lo : C * ‖a-b‖ ≤ 1/2 := by
    have le : 6*C*((n:ℝ)+1) ≤ 64*(C+1)^2*((n:ℝ)+2) := by
      exact mul_le_mul (by nlinarith) (by linarith) N0 (by positivity)
    have small := (le_div_iff₀ pr).mp (le.trans large)
    nlinarith only [small,mul_le_mul_of_nonneg_left d c0.le]
  have big : 1 ≤ C * ‖a‖ := strong
  have bigb : 1 ≤ 2*C*‖b‖ := by
    have tr := norm_sub_norm_le a b
    nlinarith only [lo,big,mul_le_mul_of_nonneg_left tr c0.le]
  have ne : a ≠ 0 := by intro h; rw [h,norm_zero,mul_zero] at big; norm_num at big
  have ne' : b ≠ 0 := by intro h; rw [h,norm_zero,mul_zero] at bigb; norm_num at bigb
  have ya : ‖a⁻¹ • y‖ ≤ C := by
    rw [norm_smul,norm_inv]
    exact (mul_le_of_le_one_right (by positivity) hy).trans
      ((inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr ne)).mpr big)
  have eq : b • (b⁻¹ • z - a⁻¹ • y) = z-y + (a-b) • (a⁻¹ • y) := by
    rw [smul_sub,smul_inv_smul₀ ne',sub_smul,smul_inv_smul₀ ne]
    abel
  refine ⟨ne',?_⟩
  have e : ‖b‖ * ‖b⁻¹ • z - a⁻¹ • y‖ ≤ 3*ρ + (((n:ℝ)+1)*(3*ρ))*C := by
    rw [← norm_smul,eq]
    rw [norm_sub_rev y z] at close
    exact (norm_add_le _ _).trans (add_le_add close (by
      rw [norm_smul];exact mul_le_mul d ya (norm_nonneg _) (by positivity)))
  have step : 12*C*(1+((n:ℝ)+1)*C) ≤ 64*(C+1)^2*((n:ℝ)+2) := by
    have mid : 1+((n:ℝ)+1)*C ≤ (C+1)*((n:ℝ)+2) := by nlinarith
    calc
      _ ≤ 12*C*((C+1)*((n:ℝ)+2)) := mul_le_mul_of_nonneg_left mid (by positivity)
      _ = (12*C*(C+1))*((n:ℝ)+2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have price := mul_le_mul_of_nonneg_right step pr.le
  rw [size] at price
  nlinarith only [price,mul_le_mul_of_nonneg_left e (show 0 ≤ 2*C by positivity),
    mul_le_mul_of_nonneg_right bigb (norm_nonneg (b⁻¹ • z - a⁻¹ • y))]

end Gauge


lemma price {k m l q : ℕ} {C D r ρ : ℝ} (pk : 2 ≤ k)
    (pd : 0 < D) (pr : 0 < r) (sr : r ≤ 1)
    (scale : D * ρ = r) (fee : r < ((q:ℝ)+1)⁻¹)
    (card : m ≤ l+q) (budget : (l:ℝ)*ρ^(2*k) ≤ C) :
    (m:ℝ)*r^(2*k) ≤ C*D^(2*k)+1 := by
  have qsmall : (q:ℝ)*r ≤ 1 := by
    have h : r * ((q:ℝ)+1) < 1 := by
      rw [← one_div] at fee
      exact (lt_div_iff₀ (by positivity : 0 < (q:ℝ)+1)).mp fee
    nlinarith
  have qp : (q:ℝ)*r^(2*k) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one pr.le sr (by omega : 2*k ≠ 0))
      (Nat.cast_nonneg _)).trans qsmall
  have cost : (l:ℝ)*r^(2*k) ≤ C*D^(2*k) := by
    rw [← scale,mul_pow,mul_comm (D^(2*k)),← mul_assoc]
    exact mul_le_mul_of_nonneg_right budget (by positivity)
  have cap : (m:ℝ) ≤ (l:ℝ)+q := by exact_mod_cast card
  refine (mul_le_mul_of_nonneg_right cap (pow_nonneg pr.le (2*k))).trans ?_
  rw [add_mul]
  exact add_le_add cost qp

lemma rates (n : ℕ) {C : ℝ} (pc : 1 ≤ C) :
    4*C+1 ≤ 64 * (C+1)^2 * ((n:ℝ)+2) := by
  have more : 1 ≤ (n:ℝ)+2 := by have := Nat.cast_nonneg (α:=ℝ) n; linarith
  exact le_trans (by nlinarith : 4*C+1 ≤ 64*(C+1)^2)
    (le_mul_of_one_le_right (by positivity) more)


theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro samples series n k X smooth pk c inside sc cyc diagonal
  classical
  let E := Fin (n+1) → ℂ
  let D := Fin k → ℂ
  obtain ⟨C,pc,geometry⟩ := samples n k X smooth pk c inside sc cyc diagonal
  obtain ⟨K,pk',jets⟩ := series n k C pc
  let L := 64 * (C+1)^2 * ((n:ℝ)+2)
  have fee : 4*C+1 ≤ L := rates n pc
  have big : 1 ≤ L := by linarith
  have pL : 0 < L := by linarith
  have pC : 0 < C := by linarith
  refine ⟨max K (C*L^(2*k)+1),pk'.trans (le_max_left _ _),?_⟩
  intro F tests
  obtain ⟨η,pη,maps⟩ := geometry F tests
  let q := Fintype.card (↥F)
  refine ⟨min η (min 1 ((q:ℝ)+1)⁻¹),by positivity,?_⟩
  intro r pr sr
  have sr' : r < 1 := (lt_min_iff.mp (lt_min_iff.mp sr).2).1
  have fq : r < ((q:ℝ)+1)⁻¹ := (lt_min_iff.mp (lt_min_iff.mp sr).2).2
  let ρ := r / L
  have pρ : 0 < ρ := by unfold ρ; positivity
  have scale : L*ρ = r := mul_div_cancel₀ _ pL.ne'
  have small : ρ ≤ 1 := by
    exact (div_le_self pr.le big).trans sr'.le
  obtain ⟨δ,pδ,reg⟩ := DiscreteComplex.closes n k C (r/8) pc (by positivity)
  obtain ⟨M,m,a,jet⟩ := jets (r/4) (by positivity)
  let ε := min ρ δ
  have pε : 0 < ε := lt_min pρ pδ
  have ερ : ε ≤ ρ := min_le_left _ _
  obtain ⟨N,x,z,w,nonneg,total,mass,unit,detect,lift,responses⟩ := maps ε pε
  obtain ⟨S,cost,net⟩ := Packing.weighted_net (x:=x) pρ nonneg (fun i => mass i ρ ερ small)
  choose detector hit using (fun β : ↥F => detect β β.property)
  obtain ⟨N',e,cap,cover,kept⟩ := Packing.labels detector S
  have cover' : ∀ i, ∃ t, dist (x (e t)) (x i) < 2*ρ := by
    intro i
    obtain ⟨b,mem,dist'⟩ := net i
    obtain ⟨t,ht⟩ := cover b mem
    exact ⟨t,by rw [ht]; exact dist'⟩
  choose pick near using cover'
  have size := price pk pL pr sr'.le scale fq cap (cost.trans total)
  have normz (i) := OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.unit_lift (unit i).1
  have each (i : Fin N) :
      ∃ (v : Fin M → E) (f : D → Fin N'),
        (∑ l, ‖v l‖) ≤ K ∧
        (∀ u : D, ‖u‖ ≤ 1 →
          let y := z (e (f u))
          let b := ∑ j, star (z i j)*y j
          b ≠ 0 ∧ ‖b⁻¹ • y - (z i + ∑ l, (∏ j, u (a l j)) • v l)‖ ≤ r) ∧
        ∀ u w : D, ‖u‖ ≤ 1 → ‖w‖ ≤ 1 → f u = f w → ‖u-w‖ ≤ r := by
    obtain ⟨φ,hφ,strong,sep,cr⟩ := responses i
    let b := fun u => ∑ j, star (z i j) * z (φ u) j
    let g : D → E := fun u => (b u)⁻¹ • z (φ u)
    have gz : g 0 = z i := by
      have b0 : b 0 = 1 := by
        unfold b
        rw [hφ]
        simpa only [mul_comm] using (unit i).1
      unfold g
      rw [b0,inv_one,one_smul,hφ]
    have bound (u : D) (hu : u ∈ ball 0 5) : ‖g u‖ ≤ C := by
      unfold g
      rw [norm_smul,norm_inv]
      have pos : 0 < ‖b u‖ := pos_of_mul_pos_right (by
        exact lt_of_lt_of_le zero_lt_one (strong u hu)) pC.le
      exact (mul_le_of_le_one_right (by positivity) (normz _)).trans
        ((inv_le_iff_one_le_mul₀ pos).mpr (strong u hu))
    obtain ⟨f,bf,df,close⟩ := reg g bound
      (fun u hu h hh => (cr u hu h hh).trans (add_le_add_right (min_le_right _ _) _))
    obtain ⟨v,bv,expansion⟩ := jet f bf df
    have opened (u : D) (hu : ‖u‖ ≤ 1) : u ∈ ball (0:D) 5 :=
      mem_ball_zero_iff.mpr (by linarith)
    refine ⟨v,fun u => pick (φ u),bv,?_,?_⟩
    · intro u hu
      have refined : ‖z (φ u) - z (e (pick (φ u)))‖ ≤ 3*ρ := by
        apply (lift _ _).trans
        rw [dist_comm]
        linarith only [near (φ u),ερ]
      obtain ⟨neq,err⟩ := Gauge.transport pc pρ sr'.le scale (normz i) (normz (φ u))
        (strong u (opened u hu)) refined
      refine ⟨neq,?_⟩
      let p := ∑ l, (∏ j, u (a l j)) • v l
      let t := (∑ j, star (z i j) * z (e (pick (φ u))) j)⁻¹ • z (e (pick (φ u)))
      have step : ‖t-g u‖ ≤ r/2 := err
      have zero : ‖f 0-z i‖ ≤ r/8 := gz ▸ close 0 (by simp)
      change ‖t - (z i + p)‖ ≤ r
      have triangle (p q w : E) : ‖p-w‖ ≤ ‖p-q‖ + ‖q-w‖ := by
        have t := norm_add_le (p-q) (q-w)
        rw [sub_add_sub_cancel] at t
        exact t
      have t1 := triangle t (g u) (z i+p)
      have t2 := triangle (g u) (f u) (z i+p)
      have t3 := triangle (f u) (f 0+p) (z i+p)
      rw [norm_sub_rev (g u) (f u)] at t2
      rw [add_sub_add_right_eq_sub] at t3
      have jet' : ‖f u - (f 0+p)‖ ≤ r/4 := expansion u hu
      linarith only [t1,t2,t3,step,zero,jet',close u hu]
    · intro u v' hu hv same
      have d1 := near (φ u)
      have d2 := near (φ v')
      change pick (φ u) = pick (φ v') at same
      rw [same] at d1
      have d3 := dist_triangle (x (φ u)) (x (e (pick (φ v')))) (x (φ v'))
      rw [dist_comm (x (φ u)) (x (e (pick (φ v'))))] at d3
      have ds : dist (x (φ u)) (x (φ v')) ≤ 4*ρ := by linarith only [d1,d2,d3]
      apply (sep u (opened u hu) v' (opened v' hv)).trans
      nlinarith only [ερ,mul_le_mul_of_nonneg_left ds pC.le,
        mul_le_mul_of_nonneg_right fee pρ.le,scale]
  choose v f normv approx split using fun i => each (e i)
  refine ⟨N',M,z ∘ e,m,a,v,f,size.trans (le_max_right _ _),fun i => unit (e i),?_,
    fun i => (normv i).trans (le_max_left _ _),approx,split⟩
  intro β hβ
  obtain ⟨i,hi⟩ := kept ⟨β,hβ⟩
  refine ⟨i,?_⟩
  rw [Function.comp_apply,hi]
  exact (min_le_left _ _).trans (hit ⟨β,hβ⟩)

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
