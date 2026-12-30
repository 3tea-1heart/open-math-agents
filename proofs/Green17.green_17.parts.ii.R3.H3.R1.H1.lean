import OMAReductions.R_Green17_green_17_parts_ii_R3_H3_R1
import Mathlib
-- Adapted from Asad Shahab, Apache-2.0, https://github.com/Asad-Shahab/math-results/tree/6c50b9b112f7836a7ce1d2883a181dec80e10609
open OMA.R_Green17_green_17_parts_ii_R3_H3_R1
noncomputable section
section
open scoped BigOperators
namespace Green17
theorem sum_sq_le_sum_mul_sum_of_pointwise {J : Type*} (s : Finset J)
    (w a b c : J → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j) (ha : ∀ j ∈ s, 0 ≤ a j)
    (hb : ∀ j ∈ s, 0 ≤ b j) (hc : ∀ j ∈ s, 0 ≤ c j)
    (h : ∀ j ∈ s, a j ^ 2 ≤ b j * c j) :
    (∑ j ∈ s, w j * a j) ^ 2 ≤
      (∑ j ∈ s, w j * b j) * (∑ j ∈ s, w j * c j) := by
  let B := fun j => √(w j * b j)
  let C := fun j => √(w j * c j)
  have hB (j) (hj : j ∈ s) : B j ^ 2 = w j * b j := Real.sq_sqrt (mul_nonneg (hw j hj) (hb j hj))
  have hC (j) (hj : j ∈ s) : C j ^ 2 = w j * c j := Real.sq_sqrt (mul_nonneg (hw j hj) (hc j hj))
  have hloc : ∀ j ∈ s, w j * a j ≤ B j * C j := by
    intro j hj
    have hp : (w j * a j) ^ 2 ≤ (B j * C j) ^ 2 := by
      rw [mul_pow, mul_pow, hB j hj, hC j hj]
      calc
        _ ≤ w j ^ 2 * (b j * c j) := mul_le_mul_of_nonneg_left (h j hj) (sq_nonneg _)
        _ = _ := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hp
  have hn : 0 ≤ ∑ j ∈ s, w j * a j :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj) (ha j hj)
  calc
    _ ≤ (∑ j ∈ s, B j * C j) ^ 2 := pow_le_pow_left₀ hn (Finset.sum_le_sum hloc) 2
    _ ≤ (∑ j ∈ s, B j ^ 2) * (∑ j ∈ s, C j ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq s B C
    _ = _ := by
      rw [Finset.sum_congr rfl hB, Finset.sum_congr rfl hC]
end Green17
end
section
namespace Green17
abbrev Sym3 := Fin 3
def ternaryAtomSupport (x y z : Sym3) : Prop :=
  (y = x ∧ z = x) ∨ (y = x+1 ∧ z = x+2)
instance (x y z : Sym3) : Decidable (ternaryAtomSupport x y z) :=
  inferInstanceAs (Decidable ((y = x ∧ z = x) ∨ (y = x+1 ∧ z = x+2)))
end Green17
end
section
open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory
namespace Green17
noncomputable def smoothPhase (t θ : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * (θ : ℂ) * Complex.I)
theorem smoothPhase_norm (t θ : ℝ) : ‖smoothPhase t θ‖ = 1 := by
  unfold smoothPhase
  rw [← Complex.ofReal_mul]
  exact Complex.norm_exp_ofReal_mul_I _
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace VotingBessel
variable {A I : Type*} [Fintype A] [Fintype I]
noncomputable def indicator (P : A → Prop) [DecidablePred P] (a : A) : ℝ :=
  if P a then 1 else 0
end VotingBessel
end Green17
end
section
open scoped BigOperators
namespace Green17
theorem oneSite_centered_quartic_bound {X : Type*} [Fintype X]
    (μ φ : X → ℝ) (a b θ : ℝ)
    (hmass : ∑ x, μ x = 1) (hzero : ∑ x, μ x*φ x = 0)
    (hunit : ∑ x, μ x*(φ x)^2 = 1)
    (hθ : 0 ≤ θ) (hθs : θ ≤ 1/4)
    (h3 : θ* |∑ x, μ x*(φ x)^3| ≤ 1)
    (h4 : θ^2*(∑ x, μ x*(φ x)^4) ≤ 1) :
    ∑ x, μ x*(a+θ*b*φ x)^4 ≤ (a^2+b^2)^2 := by
  let m3 := ∑ x, μ x*(φ x)^3
  let m4 := ∑ x, μ x*(φ x)^4
  have hE : ∑ x, μ x*(a+θ*b*φ x)^4 =
      a^4+6*a^2*θ^2*b^2+4*a*θ^3*b^3*m3+θ^4*b^4*m4 := by
    have hx (x : X) : μ x*(a+θ*b*φ x)^4 =
        a^4*μ x + (4*a^3*θ*b)*(μ x*φ x) + (6*a^2*θ^2*b^2)*(μ x*(φ x)^2) +
        (4*a*θ^3*b^3)*(μ x*(φ x)^3) + (θ^4*b^4)*(μ x*(φ x)^4) := by ring
    simp_rw [hx]
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,hmass,hzero,hunit,mul_zero,mul_one,add_zero, m3,m4]
  have hc : 2 * |a| * |b|^3 ≤ a^2*b^2+b^4 := by
    have h := mul_nonneg (sq_nonneg (|a|-|b|)) (sq_nonneg b)
    have hb : |b|^3 = |b| * b^2 := by rw [pow_succ',sq_abs]
    have hs : (|a|-|b|)^2*b^2 = a^2*b^2 - 2 * |a| * |b|^3+b^4 := by
      rw [hb]
      calc
        _ = (|a|^2 - 2* |a| * |b| + |b|^2)*b^2 := by ring
        _ = _ := by rw [sq_abs,sq_abs]; ring
    rw [hs] at h
    linarith
  have hC : 4*a*θ^3*b^3*m3 ≤ 2*θ^2*(a^2*b^2+b^4) := by
    have hk : 0 ≤ 4*θ^2* (|a| * |b|^3) := by positivity
    calc
      _ ≤ |4*a*θ^3*b^3*m3| := le_abs_self _
      _ = (4*θ^2*(|a| * |b|^3))*(θ* |m3|) := by
        simp only [abs_mul,abs_pow,abs_of_nonneg hθ,show |(4:ℝ)|=4 by norm_num]
        ring
      _ ≤ 4*θ^2*(|a| * |b|^3) := mul_le_of_le_one_right hk h3
      _ = 2*θ^2*(2* |a| * |b|^3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
  have hD : θ^4*b^4*m4 ≤ θ^2*b^4 := by
    calc
      _ = (θ^2*b^4)*(θ^2*m4) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h4
  have hθ2 : θ^2 ≤ 1/16 := by nlinarith [mul_nonneg hθ (sub_nonneg.mpr hθs)]
  rw [hE]
  calc
    _ ≤ a^4+(8*θ^2)*(a^2*b^2)+(3*θ^2)*b^4 := by nlinarith only [hC,hD]
    _ ≤ a^4+2*(a^2*b^2)+b^4 := by
      have h1 : (8*θ^2)*(a^2*b^2) ≤ 2*(a^2*b^2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : (3*θ^2)*b^4 ≤ b^4 :=
        mul_le_of_le_one_left (by positivity : 0 ≤ b^4) (by linarith)
      exact add_le_add (add_le_add le_rfl h1) h2
    _ = _ := by ring
end Green17
end
section
open scoped BigOperators
namespace Green17
theorem quartic_mixed_second_le {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (F : A → B → ℝ) (R : A → ℝ)
    (hu : ∀ a, 0 ≤ u a) (hv : ∀ b, 0 ≤ v b) (hR : ∀ a, 0 ≤ R a)
    (h : ∀ a, ∑ b, v b*(F a b)^4 ≤ (R a)^2) :
    (∑ b, v b*(∑ a, u a*(F a b)^2)^2) ≤ (∑ a, u a*R a)^2 := by
  let X (a c : A) := ∑ b, v b*((F a b)^2*(F c b)^2)
  have hX (a c : A) : X a c ≤ R a*R c := by
    let P (b : B) := (F a b)^2*(F c b)^2
    have hc := sum_sq_le_sum_mul_sum_of_pointwise Finset.univ v P
      (fun b => (F a b)^4) (fun b => (F c b)^4)
      (fun b _ => hv b) (fun b _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun _ _ => by positivity) (fun _ _ => by positivity)
      (fun b _ => by dsimp only [P]; ring_nf; exact le_rfl)
    have hr : (∑ b, v b*(F a b)^4)*(∑ b, v b*(F c b)^4) ≤ (R a*R c)^2 := by
      rw [mul_pow]
      exact mul_le_mul (h a) (h c) (Finset.sum_nonneg fun b _ => mul_nonneg (hv b) (by positivity))
        (sq_nonneg _)
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg (hR a) (hR c)) (hc.trans hr)
  calc
    _ = ∑ a, ∑ c, (u a*u c)*X a c := by
      have he (b : B) :
          v b*(∑ a, u a*(F a b)^2)^2 =
          ∑ a, ∑ c, (u a*u c)*(v b*((F a b)^2*(F c b)^2)) := by
        rw [pow_two,Finset.sum_mul_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        ring
      simp_rw [he]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      simp [X,Finset.mul_sum]
    _ ≤ ∑ a, ∑ c, (u a*u c)*(R a*R c) := by
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (hX a c) (mul_nonneg (hu a) (hu c))
    _ = _ := by
      rw [pow_two,Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
theorem quartic_kernel_tensorize {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (K : A → A → ℝ) (L : B → B → ℝ)
    (hu : ∀ a, 0 ≤ u a) (hv : ∀ b, 0 ≤ v b)
    (hK : ∀ f : A → ℝ, ∑ a, u a*(∑ x, K a x*f x)^4 ≤ (∑ x, u x*(f x)^2)^2)
    (hL : ∀ f : B → ℝ, ∑ b, v b*(∑ y, L b y*f y)^4 ≤ (∑ y, v y*(f y)^2)^2)
    (f : A → B → ℝ) :
    (∑ a, ∑ b, u a*v b*(∑ x, K a x*(∑ y, L b y*f x y))^4) ≤
      (∑ a, ∑ b, u a*v b*(f a b)^2)^2 := by
  let F (a : A) (b : B) := ∑ y, L b y*f a y
  let R (a : A) := ∑ b, v b*(f a b)^2
  have hR (a : A) : 0 ≤ R a := Finset.sum_nonneg fun b _ => mul_nonneg (hv b) (sq_nonneg _)
  have hEq : (∑ a, ∑ b, u a*v b*(∑ x, K a x*F x b)^4) =
      ∑ b, v b*∑ a, u a*(∑ x, K a x*F x b)^4 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  change (∑ a, ∑ b, u a*v b*(∑ x, K a x*F x b)^4) ≤ _
  rw [hEq]
  calc
    _ ≤ ∑ b, v b*(∑ a, u a*(F a b)^2)^2 :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hK (fun a => F a b)) (hv b)
    _ ≤ (∑ a, u a*R a)^2 := quartic_mixed_second_le u v F R hu hv hR (fun a => hL (f a))
    _ = _ := by simp [R,Finset.mul_sum,mul_assoc]
end Green17
end
section
open scoped BigOperators
namespace Green17
noncomputable def ternaryNoiseWeight (_ : Fin 3) : ℝ := 1/3
noncomputable def ternaryScaleA : ℝ := √((3:ℝ)/2)
noncomputable def ternaryScaleB : ℝ := √((1:ℝ)/2)
noncomputable def ternaryNoiseScore (k x : Fin 3) : ℝ :=
  if k = 0 then 1 else if k = 1 then
    (if x = 0 then ternaryScaleA else if x = 1 then -ternaryScaleA else 0)
  else (if x = 2 then -2*ternaryScaleB else ternaryScaleB)
theorem ternaryNoiseScore_orthogonal (k l : Fin 3) :
    (∑ x, ternaryNoiseWeight x * (ternaryNoiseScore k x * ternaryNoiseScore l x)) =
      if k=l then 1 else 0 := by
  have ha : ternaryScaleA^2 = 3/2 := Real.sq_sqrt (by norm_num)
  have hb : ternaryScaleB^2 = 1/2 := Real.sq_sqrt (by norm_num)
  fin_cases k <;> fin_cases l <;>
    norm_num +decide [Fin.sum_univ_three,ternaryNoiseWeight,ternaryNoiseScore] <;> nlinarith
end Green17
end
section
open scoped BigOperators Real
namespace Green17
namespace FiniteAlphabetNoise
variable {X : Type*} [Fintype X]
noncomputable def average (μ f : X → ℝ) : ℝ := ∑ x, μ x * f x
noncomputable def resample (μ : X → ℝ) (θ : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  average μ f + θ * (f x - average μ f)
noncomputable def kernel [DecidableEq X] (μ : X → ℝ) (θ : ℝ) (x y : X) : ℝ :=
  (if x = y then θ else 0) + (1-θ)*μ y
theorem kernel_apply [DecidableEq X] (μ : X → ℝ) (θ : ℝ) (f : X → ℝ) (x : X) :
    (∑ y, kernel μ θ x y * f y) = resample μ θ f x := by
  unfold kernel resample average
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum]
  ring
theorem uniform_quartic_moments (μ φ : X → ℝ) (m θ : ℝ)
    (hm : 0 < m) (hμ : ∀ x, m ≤ μ x)
    (hθ : 0 ≤ θ) (hθm : θ ≤ m) (hθ₁ : θ ≤ 1)
    (hunit : (∑ x, μ x * (φ x)^2) = 1) :
    θ * |∑ x, μ x * (φ x)^3| ≤ 1 ∧
      θ^2 * (∑ x, μ x * (φ x)^4) ≤ 1 := by
  have hμ₀ (x : X) : 0 ≤ μ x := hm.le.trans (hμ x)
  have one_x (x : X) : μ x * (φ x)^2 ≤ 1 := by
    rw [← hunit]
    exact Finset.single_le_sum (fun i _ => mul_nonneg (hμ₀ i) (sq_nonneg _)) (Finset.mem_univ x)
  have scaled_sq (x : X) : θ^2 * (φ x)^2 ≤ 1 := by
    have hh : θ^2 ≤ θ := by simpa [pow_two] using mul_le_of_le_one_right hθ hθ₁
    exact (mul_le_mul_of_nonneg_right ((hh.trans hθm).trans (hμ x)) (sq_nonneg _)).trans (one_x x)
  have scaled_abs (x : X) : θ * |φ x| ≤ 1 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num : 0 ≤ (1:ℝ))).1
    simpa only [mul_pow, sq_abs, one_pow] using scaled_sq x
  constructor
  · apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hθ).trans
    rw [Finset.mul_sum,← hunit]
    apply Finset.sum_le_sum
    intro x _
    calc
      _ = (μ x * (φ x)^2) * (θ * |φ x|) := by
        rw [abs_mul, abs_of_nonneg (hμ₀ x), abs_pow, pow_succ', sq_abs]
        ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (hμ₀ x) (sq_nonneg _)) (scaled_abs x)
  · rw [Finset.mul_sum,← hunit]
    apply Finset.sum_le_sum
    intro x _
    calc
      _ = (μ x * (φ x)^2) * (θ^2 * (φ x)^2) := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (hμ₀ x) (sq_nonneg _)) (scaled_sq x)
theorem resample_quartic_le (μ : X → ℝ) (m θ : ℝ)
    (hm : 0 < m) (hμ : ∀ x, m ≤ μ x) (hmass : ∑ x, μ x = 1)
    (hθ : 0 ≤ θ) (hθm : θ ≤ m) (hθs : θ ≤ 1/4) (f : X → ℝ) :
    (∑ x, μ x * (resample μ θ f x)^4) ≤ (∑ x, μ x * (f x)^2)^2 := by
  let a := average μ f
  let g (x : X) := f x-a
  let V := ∑ x, μ x * (g x)^2
  have hμp (x : X) : 0 < μ x := hm.trans_le (hμ x)
  have hz : (∑ x, μ x * g x) = 0 := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, one_mul]
    exact sub_self a
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => mul_nonneg (hμp i).le (sq_nonneg _)
  have henergy : (∑ x, μ x * (f x)^2) = a^2 + V := by
    have hg (x : X) : μ x * (f x)^2 = a^2*μ x + (2*a)*(μ x*g x) + μ x*(g x)^2 := by
      dsimp [g]
      ring
    simp_rw [hg]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hmass, hz, mul_zero, mul_one,
      add_zero, V]
  by_cases h0 : V = 0
  · have hg (x : X) : g x = 0 := by
      have hs := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => mul_nonneg (hμp i).le (sq_nonneg (g i)))).mp h0 x (Finset.mem_univ x)
      exact mul_self_eq_zero.mp (by
        simpa only [pow_two] using (mul_eq_zero.mp hs).resolve_left (hμp x).ne')
    have hr (x : X) : resample μ θ f x = a := by
      change a + θ * g x = a
      rw [hg, mul_zero, add_zero]
    simp only [hr, henergy, h0, add_zero, ← Finset.sum_mul, hmass, one_mul]
    rw [← pow_mul]
  · let b := √V
    let φ (x : X) := g x / b
    have hb : 0 < b := Real.sqrt_pos.mpr (lt_of_le_of_ne hV (Ne.symm h0))
    have hb₂ : b^2 = V := Real.sq_sqrt hV
    have hφ₁ : (∑ x, μ x * φ x) = 0 := by
      simp only [φ, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, hz, zero_mul]
    have hφ₂ : (∑ x, μ x * (φ x)^2) = 1 := by
      simp only [φ, div_pow, hb₂]
      simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
      exact mul_inv_cancel₀ h0
    obtain ⟨h3,h4⟩ := uniform_quartic_moments μ φ m θ hm hμ hθ hθm (by linarith) hφ₂
    have hcalc := oneSite_centered_quartic_bound μ φ a b θ hmass hφ₁ hφ₂ hθ hθs h3 h4
    have hr (x : X) : resample μ θ f x = a + θ*b*φ x := by
      change a + θ * g x = _
      dsimp only [φ]
      field_simp [hb.ne']
    simpa only [← hr, henergy, hb₂] using hcalc
end FiniteAlphabetNoise
end Green17
end
section
open scoped BigOperators ENNReal Topology
namespace Green17.CharacteristicRefinement
open Filter Set MeasureTheory 
open Classical
noncomputable def empiricalProbability {X Z : Type*} [Fintype X] [MeasurableSpace Z]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (F : X → Z) :
    ProbabilityMeasure Z :=
  ⟨∑ x, ENNReal.ofReal (w x) • Measure.dirac (F x), by
    constructor
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply,Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hw x), h1, ENNReal.ofReal_one]⟩
theorem empiricalProbability_apply {X Z : Type*} [Fintype X] [MeasurableSpace Z]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (F : X → Z)
    {s : Set Z} (hs : MeasurableSet s) :
    (empiricalProbability w hw h1 F : Measure Z) s =
      ENNReal.ofReal (∑ x, if F x ∈ s then w x else 0) := by
  change (∑ x, ENNReal.ofReal (w x) • Measure.dirac (F x)) s = _
  rw [Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro x _
    by_cases h : F x ∈ s <;>
      simp [Measure.smul_apply,Measure.dirac_apply',hs,Set.indicator,h]
  · intro x _
    split <;> simp [hw]
theorem empiricalProbability_toReal {X Z : Type*} [Fintype X] [MeasurableSpace Z]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (F : X → Z)
    {s : Set Z} (hs : MeasurableSet s) :
    ((empiricalProbability w hw h1 F : Measure Z) s).toReal =
      ∑ x, if F x ∈ s then w x else 0 := by
  rw [empiricalProbability_apply _ _ _ _ hs, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun x _ => by split <;> simp [hw]
end Green17.CharacteristicRefinement
end
section
open Filter
open scoped BigOperators Topology
namespace Green17
abbrev TernaryAtom := Fin 3 × Bool
def ternaryRole (j : Fin 3) (a : TernaryAtom) : Fin 3 :=
  a.1 + if a.2 then j else 0
noncomputable def ternaryWeight (_ : TernaryAtom) : ℝ := 1 / 6
theorem ternaryWeight_nonneg (a : TernaryAtom) : 0 ≤ ternaryWeight a := by
  norm_num [ternaryWeight]
theorem sum_ternaryWeight : ∑ a : TernaryAtom, ternaryWeight a = 1 := by
  rw [Fintype.sum_prod_type]
  norm_num [ternaryWeight, Fin.sum_univ_three, Fintype.sum_bool]
end Green17
end
section
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17 MeasureTheory CharacteristicRefinement
def ternaryPhaseSupport : Set (Fin 3 → Fin 3) :=
  {x | ternaryAtomSupport (x 0) (x 1) (x 2)}
instance : DecidablePred (· ∈ ternaryPhaseSupport) :=
  fun x => inferInstanceAs (Decidable (ternaryAtomSupport (x 0) (x 1) (x 2)))
def ternaryPhaseSupportEquiv : TernaryAtom ≃ ternaryPhaseSupport where
  toFun t := ⟨fun j => ternaryRole j t, by
    rcases t with ⟨x,b⟩
    cases b <;> simp [ternaryPhaseSupport,ternaryAtomSupport,ternaryRole]⟩
  invFun x := (x.val 0,decide (x.val 1 ≠ x.val 0))
  left_inv t := by
    rcases t with ⟨x,b⟩
    cases b <;> fin_cases x <;> decide
  right_inv x := by
    apply Subtype.ext
    funext j
    have h : ternaryAtomSupport (x.val 0) (x.val 1) (x.val 2) := x.property
    rcases h with ⟨hy,hz⟩ | ⟨hy,hz⟩
    · fin_cases j <;> simp [ternaryRole,hy,hz]
    · fin_cases j <;> simp [ternaryRole,hy,hz]
noncomputable def ternaryPhaseProbability : ProbabilityMeasure ternaryPhaseSupport :=
  empiricalProbability ternaryWeight ternaryWeight_nonneg sum_ternaryWeight ternaryPhaseSupportEquiv
theorem ternaryPhaseProbability_atom (t : ternaryPhaseSupport) :
    (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {t} = 1/6 := by
  rcases ternaryPhaseSupportEquiv.surjective t with ⟨a,rfl⟩
  unfold ternaryPhaseProbability Measure.real
  rw [empiricalProbability_toReal _ _ _ _ (measurableSet_singleton _)]
  simp only [Set.mem_singleton_iff,ternaryPhaseSupportEquiv.injective.eq_iff,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,ternaryWeight]
theorem ternaryPhaseProbability_uniform_role (j a : Fin 3) :
    (∑ t : ternaryPhaseSupport, if t.val j = a then
      (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {t} else 0) =
      ternaryNoiseWeight a := by
  simp only [ternaryPhaseProbability_atom]
  have H : (∑ t : ternaryPhaseSupport, if t.val j = a then (1/6 : ℝ) else 0) =
      ∑ u : TernaryAtom, if ternaryRole j u = a then (1/6 : ℝ) else 0 := by
    apply Fintype.sum_equiv ternaryPhaseSupportEquiv.symm
    intro x
    have h : ternaryRole j (ternaryPhaseSupportEquiv.symm x) = x.val j :=
      congrArg (fun t : ternaryPhaseSupport => t.val j) (ternaryPhaseSupportEquiv.apply_symm_apply x)
    rw [h]
  rw [H,Fintype.sum_prod_type]
  fin_cases j <;> fin_cases a <;> norm_num +decide [Fin.sum_univ_three, Fintype.sum_bool,
    ternaryRole,ternaryNoiseWeight]
end Green17.PhaseHaar
end
section
open Finset
open scoped BigOperators
namespace Green17
namespace HermiteWick
open Polynomial
noncomputable def raise : Polynomial ℤ →ₗ[ℤ] Polynomial ℤ where
  toFun p := X*p - derivative p
  map_add' p q := by simp only [mul_add,map_add]; ring
  map_smul' c p := by
    simp only [map_smul, smul_sub, mul_smul_comm, RingHom.id_apply]
@[simp] theorem raise_apply (p : Polynomial ℤ) : raise p = X*p - derivative p := rfl
theorem derivative_raise (p : Polynomial ℤ) :
    derivative (raise p) = raise (derivative p) + p := by
  simp only [raise_apply,map_sub,derivative_mul,derivative_X,one_mul]
  ring
theorem raise_hermite (n : ℕ) : raise (hermite n) = hermite (n+1) := by
  rw [raise_apply,hermite_succ]
theorem derivative_hermite_succ (n : ℕ) :
    derivative (hermite (n+1)) = (n+1) • hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← raise_hermite, derivative_raise, ih, map_nsmul, raise_hermite]
    simp only [add_nsmul,one_nsmul]
theorem derivative_hermite (n : ℕ) :
    derivative (hermite n) = n • hermite (n-1) := by
  cases n with
  | zero => simp
  | succ n => exact derivative_hermite_succ n
theorem raise_iterate_nsmul (d c : ℕ) (p : Polynomial ℤ) :
    (raise : Polynomial ℤ → Polynomial ℤ)^[d] (c • p) =
      c • (raise : Polynomial ℤ → Polynomial ℤ)^[d] p := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,map_nsmul]
theorem raise_iterate_hermite (d n : ℕ) :
    (raise : Polynomial ℤ → Polynomial ℤ)^[d] (hermite n) = hermite (n+d) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply',ih,raise_hermite]; rfl
theorem derivative_iterate_hermite (n k : ℕ) :
    (derivative : Polynomial ℤ → Polynomial ℤ)^[k] (hermite n) =
      n.descFactorial k • hermite (n-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,map_nsmul,derivative_hermite,smul_smul,Nat.descFactorial_succ]
    rw [Nat.mul_comm (n.descFactorial k)]
    congr 2
theorem hermite_mul_succ_rule (n : ℕ) (p : Polynomial ℤ) :
    hermite (n+1) * p = raise (hermite n * p) + hermite n * derivative p := by
  rw [hermite_succ,raise_apply,derivative_mul]
  ring
theorem hermite_mul_normal_order (m : ℕ) (p : Polynomial ℤ) :
    hermite m * p =
      ∑ k ∈ range (m+1), m.choose k •
        (raise : Polynomial ℤ → Polynomial ℤ)^[m-k]
          ((derivative : Polynomial ℤ → Polynomial ℤ)^[k] p) := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [hermite_mul_succ_rule,ih p,ih (derivative p),map_sum]
    simp_rw [map_nsmul]
    let F (k : ℕ) := (raise : Polynomial ℤ → Polynomial ℤ)^[m+1-k]
      ((derivative : Polynomial ℤ → Polynomial ℤ)^[k] p)
    have hr :
        (∑ k ∈ range (m+1), m.choose k •
          raise ((raise : Polynomial ℤ → Polynomial ℤ)^[m-k]
            ((derivative : Polynomial ℤ → Polynomial ℤ)^[k] p))) =
        ∑ k ∈ range (m+2), m.choose k • F k := by
      rw [sum_range_succ (fun k => m.choose k • F k) (m+1)]
      have hz : m.choose (m+1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)
      rw [hz,zero_nsmul,add_zero]
      apply sum_congr rfl
      intro k hk
      have hh : m+1-k = m-k+1 := by have := mem_range.mp hk; omega
      simp only [F,hh,Function.iterate_succ_apply']
    have hd :
        (∑ k ∈ range (m+1), m.choose k •
          (raise : Polynomial ℤ → Polynomial ℤ)^[m-k]
            ((derivative : Polynomial ℤ → Polynomial ℤ)^[k] (derivative p))) =
        ∑ k ∈ range (m+2), (if k = 0 then 0 else m.choose (k-1)) • F k := by
      rw [sum_range_succ' (fun k => (if k = 0 then 0 else m.choose (k-1)) • F k) (m+1)]
      simp only [ite_true,zero_nsmul,add_zero]
      apply sum_congr rfl
      intro k hk
      simp only [Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,F,Nat.add_sub_add_right]
      rw [Function.iterate_succ_apply]
    rw [hr,hd,←sum_add_distrib]
    apply sum_congr rfl
    intro k _
    change m.choose k • F k + (if k = 0 then 0 else m.choose (k-1)) • F k =
      (m+1).choose k • F k
    rw [←add_nsmul]
    congr 1
    cases k with
    | zero => simp
    | succ k => simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,Nat.choose_succ_succ]; ac_rfl
theorem hermite_mul_linearization (m n : ℕ) :
    hermite m * hermite n =
      ∑ k ∈ range (min m n+1),
        (k.factorial * m.choose k * n.choose k) • hermite (m+n-2*k) := by
  rw [hermite_mul_normal_order]
  calc
    _ = ∑ k ∈ range (m+1),
        (k.factorial * m.choose k * n.choose k) • hermite ((n-k)+(m-k)) := by
      apply sum_congr rfl
      intro k _
      rw [derivative_iterate_hermite,raise_iterate_nsmul,raise_iterate_hermite,
        smul_smul,Nat.descFactorial_eq_factorial_mul_choose]
      congr 1
      ac_rfl
    _ = ∑ k ∈ range (min m n+1),
        (k.factorial * m.choose k * n.choose k) • hermite ((n-k)+(m-k)) := by
      symm
      apply sum_subset (range_mono (by omega : min m n+1 ≤ m+1))
      intro k hk hnot
      have hm : k < m+1 := mem_range.mp hk
      have hn : n < k := by
        have h : ¬ k < min m n+1 := fun h => hnot (mem_range.mpr h)
        omega
      rw [Nat.choose_eq_zero_of_lt hn,mul_zero,zero_nsmul]
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      congr 2
      have hh := mem_range.mp hk
      omega
theorem eval₂_hermite_mul_linearization {R : Type*} [CommRing R] (x : R) (m n : ℕ) :
    (hermite m).eval₂ (Int.castRingHom R) x * (hermite n).eval₂ (Int.castRingHom R) x =
      ∑ k ∈ range (min m n+1), (k.factorial * m.choose k * n.choose k : ℕ) •
        (hermite (m+n-2*k)).eval₂ (Int.castRingHom R) x := by
  let e := eval₂RingHom (Int.castRingHom R) x
  change e (hermite m) * e (hermite n) = _
  rw [← map_mul,hermite_mul_linearization,map_sum]
  simp only [map_nsmul]
  rfl
noncomputable def hermiteAt {R : Type*} [CommRing R] (n : ℕ) (x : R) : R :=
  (hermite n).eval₂ (Int.castRingHom R) x
theorem multivariate_hermite_mul_linearization {I R : Type*}
    [Fintype I] [DecidableEq I] [CommRing R] (m n : I → ℕ) (x : I → R) :
    (∏ i, hermiteAt (m i) (x i)) * (∏ i, hermiteAt (n i) (x i)) =
      ∑ k : (i : I) → Fin (min (m i) (n i)+1),
        (∏ i, ((k i).val.factorial * (m i).choose (k i).val * (n i).choose (k i).val : ℕ) •
          hermiteAt (m i+n i-2*(k i).val) (x i)) := by
  rw [← prod_mul_distrib, ← Fintype.prod_sum
    (fun (i : I) (k : Fin (min (m i) (n i)+1)) =>
      (k.val.factorial * (m i).choose k.val * (n i).choose k.val : ℕ) •
        hermiteAt (m i+n i-2*k.val) (x i))]
  apply prod_congr rfl
  intro i _
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    (k.factorial * (m i).choose k * (n i).choose k) • hermiteAt (m i+n i-2*k) (x i))]
  exact eval₂_hermite_mul_linearization (x i) (m i) (n i)
end HermiteWick
end Green17
end
section
open Polynomial MeasureTheory ProbabilityTheory Filter Real
open scoped Topology BigOperators
namespace Green17.HermiteGaussian
noncomputable def w (x : ℝ) := Real.exp (-(1/2:ℝ) * x^2)
noncomputable def H (n : ℕ) (x : ℝ) : ℝ := aeval x (hermite n)
theorem integrable_poly_weight (p : ℝ[X]) : Integrable fun x => p.eval x * w x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have he : (fun x => (p+q).eval x * w x) =
        (fun x => p.eval x * w x) + (fun x => q.eval x * w x) := by
      funext x
      change (p+q).eval x * w x = p.eval x * w x + q.eval x * w x
      rw [eval_add, add_mul]
    rw [he]
    exact hp.add hq
  | monomial n c =>
    have h : Integrable fun x : ℝ => x^n * w x := by
      simpa only [w, Real.rpow_natCast] using
        (integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (s := n) (by norm_num) (lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (Nat.cast_nonneg n)))
    simpa only [eval_monomial,mul_assoc] using h.const_mul c
theorem tendsto_poly_weight (p : ℝ[X]) :
    Tendsto (fun x => p.eval x * w x) (cocompact ℝ) (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [eval_add, add_mul, zero_add] using hp.add hq
  | monomial n c =>
    have h : Tendsto (fun x : ℝ => x^n * w x) (cocompact ℝ) (𝓝 0) := by
      apply squeeze_zero_norm (a := fun x : ℝ => |x|^n * w x)
      · intro x
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (show 0 ≤ w x from (Real.exp_pos _).le)]
      · simpa only [w,Real.rpow_natCast] using
          (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1/2) (by norm_num) n)
    simpa only [eval_monomial,mul_assoc,mul_zero] using (tendsto_const_nhds (x := c)).mul h
theorem H_eval_map (n : ℕ) (x : ℝ) :
    H n x = ((hermite n).map (Int.castRingHom ℝ)).eval x := by
  rw [H,aeval_def, eval₂_eq_eval_map]
  rfl
theorem integrable_H_weight (n : ℕ) : Integrable fun x => H n x * w x := by
  simp_rw [H_eval_map]
  exact integrable_poly_weight _
theorem hasDerivAt_H_weight (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => H n y * w y) (-(H (n+1) x * w x)) x := by
  have hw : HasDerivAt w (-x * w x) x := by
    have hi := (hasDerivAt_id x).pow 2 |>.const_mul (-(1/2:ℝ))
    convert hi.exp using 1
    · rfl
    · simp [w]; ring
  have h := ((hermite n).hasDerivAt_aeval x).mul hw
  convert h using 1 <;> try rfl
  change -(aeval x (hermite (n+1)) * w x) = _
  rw [← HermiteWick.raise_hermite, HermiteWick.raise_apply]
  simp only [map_sub,map_mul,aeval_X]
  change -((x * aeval x (hermite n) - aeval x (derivative (hermite n))) * w x) = _
  change _ = aeval x (derivative (hermite n)) * w x + aeval x (hermite n) * (-x * w x)
  ring
theorem integral_H_succ_weight (n : ℕ) : (∫ x, H (n+1) x * w x) = 0 := by
  have hlim : Tendsto (fun x => H n x * w x) (cocompact ℝ) (𝓝 0) := by
    simp_rw [H_eval_map]
    exact tendsto_poly_weight _
  rw [cocompact_eq_atBot_atTop] at hlim
  have h := integral_of_hasDerivAt_of_tendsto (hasDerivAt_H_weight n)
    (integrable_H_weight (n+1)).neg (hlim.mono_left le_sup_left) (hlim.mono_left le_sup_right)
  rw [integral_neg,sub_self,neg_eq_zero] at h
  exact h
theorem standardPDF (x : ℝ) : gaussianPDFReal 0 1 x = (√(2*π))⁻¹ * w x := by
  unfold gaussianPDFReal w
  simp only [NNReal.coe_one, mul_one, sub_zero]
  congr 1
  congr 1
  ring
theorem integrable_poly_standard (p : ℝ[X]) :
    Integrable (fun x => p.eval x) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simpa only [toReal_gaussianPDF, standardPDF, smul_eq_mul, mul_assoc, mul_left_comm (w _) _ _,
    mul_comm (w _) _] using (integrable_poly_weight p).const_mul ((√(2*π))⁻¹)
theorem integrable_H_standard (n : ℕ) :
    Integrable (H n) (gaussianReal 0 1) := by
  change Integrable (fun x => H n x) (gaussianReal 0 1)
  simp_rw [H_eval_map]
  exact integrable_poly_standard _
theorem integrable_H_mul_standard (m n : ℕ) :
    Integrable (fun x => H m x * H n x) (gaussianReal 0 1) := by
  simp_rw [H_eval_map, ← eval_mul]
  exact integrable_poly_standard _
theorem integral_H_standard (n : ℕ) :
    (∫ x, H n x ∂gaussianReal 0 1) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [H]
  | succ n =>
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [standardPDF, smul_eq_mul, mul_assoc, mul_comm (w _) (H _ _)]
    rw [integral_const_mul, integral_H_succ_weight, mul_zero, if_neg (Nat.succ_ne_zero n)]
theorem integral_H_mul_standard (m n : ℕ) :
    (∫ x, H m x * H n x ∂gaussianReal 0 1) = if m = n then (m.factorial : ℝ) else 0 := by
  classical
  change (∫ x, (hermite m).eval₂ (Int.castRingHom ℝ) x *
    (hermite n).eval₂ (Int.castRingHom ℝ) x ∂gaussianReal 0 1) = _
  simp_rw [HermiteWick.eval₂_hermite_mul_linearization]
  change (∫ x, ∑ k ∈ Finset.range (min m n+1), (k.factorial * m.choose k * n.choose k : ℕ) •
    H (m+n-2*k) x ∂gaussianReal 0 1) = _
  rw [integral_finsetSum]
  · simp_rw [nsmul_eq_mul, integral_const_mul, integral_H_standard]
    by_cases h : m = n
    · subst n
      rw [if_pos rfl, Finset.sum_eq_single m]
      · simp [show m + m - 2 * m = 0 by omega]
      · intro k hk hkm
        have hk' := Finset.mem_range.mp hk
        simp [show m + m - 2 * k ≠ 0 by omega]
      · simp
    · rw [if_neg h, Finset.sum_eq_zero]
      intro k hk
      have hk' := Finset.mem_range.mp hk
      simp [show m+n-2*k ≠ 0 by omega]
  · intro k hk
    simp only [nsmul_eq_mul]
    exact (integrable_H_standard _).const_mul _
end Green17.HermiteGaussian
end
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace
namespace Green17.HermiteProduct
open HermiteGaussian
variable {ι : Type*} [Fintype ι]
noncomputable def std (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => gaussianReal 0 1)
noncomputable def raw (a : ι → ℕ) (x : ι → ℝ) : ℝ := ∏ i, H (a i) (x i)
noncomputable def factorialWeight (a : ι → ℕ) : ℝ :=
  ∏ i, ((a i).factorial : ℝ)
theorem factorialWeight_pos (a : ι → ℕ) : 0 < factorialWeight a :=
  Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos (a i)
theorem integrable_raw_mul (a b : ι → ℕ) :
    Integrable (fun x => raw a x * raw b x) (std ι) := by
  simpa only [raw, std, Finset.prod_mul_distrib] using
    (Integrable.fintype_prod (fun i : ι => integrable_H_mul_standard (a i) (b i)))
theorem integral_raw_mul [DecidableEq (ι → ℕ)] (a b : ι → ℕ) :
    (∫ x, raw a x * raw b x ∂std ι) = if a = b then factorialWeight a else 0 := by
  unfold raw std
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i x => H (a i) x * H (b i) x)]
  simp_rw [integral_H_mul_standard]
  by_cases h : a = b
  · subst b
    simp [factorialWeight]
  · have he : ∃ i : ι, a i ≠ b i := by
      by_contra! nh
      exact h (funext nh)
    obtain ⟨i, hi⟩ := he
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
noncomputable def ψ (a : ι → ℕ) (x : ι → ℝ) : ℝ :=
  (Real.sqrt (factorialWeight a))⁻¹ * raw a x
theorem continuous_raw (a : ι → ℕ) : Continuous (raw a) := by
  unfold raw
  apply continuous_finsetProd
  intro i _
  simp only [H_eval_map]
  exact (Polynomial.continuous _).comp (continuous_apply i)
theorem integrable_ψ_mul (a b : ι → ℕ) :
    Integrable (fun x => ψ a x * ψ b x) (std ι) := by
  convert (integrable_raw_mul a b).const_mul
    ((Real.sqrt (factorialWeight a))⁻¹ * (Real.sqrt (factorialWeight b))⁻¹) using 1
  funext x
  simp only [ψ]
  ring
theorem integral_ψ_mul [DecidableEq (ι → ℕ)] (a b : ι → ℕ) :
    (∫ x, ψ a x * ψ b x ∂std ι) = if a = b then 1 else 0 := by
  have he : ∀ x, ψ a x * ψ b x =
      ((Real.sqrt (factorialWeight a))⁻¹ * (Real.sqrt (factorialWeight b))⁻¹) *
        (raw a x * raw b x) := by intro x; simp only [ψ]; ring
  simp_rw [he, integral_const_mul, integral_raw_mul]
  split_ifs with h
  · subst b
    have hp := factorialWeight_pos a
    rw [← mul_inv, ← pow_two, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · simp
end Green17.HermiteProduct
end
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
def multiplicity (u : Fin d → ι) (i : ι) : ℕ := Fintype.card {s // u s = i}
abbrev Multi (ι : Type*) [Fintype ι] [DecidableEq ι] (d : ℕ) :=
  ↥(Finset.univ.image (multiplicity (ι := ι) (d := d)))
def profile (u : Fin d → ι) : Multi ι d :=
  ⟨multiplicity u, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
def copies (α : Multi ι d) : ℕ := Fintype.card {u // profile u = α}
theorem copies_pos (α : Multi ι d) : 0 < copies α := by
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp α.property
  exact Fintype.card_pos_iff.mpr ⟨⟨u, Subtype.ext hu⟩⟩
noncomputable def representative (α : Multi ι d) : {u // profile u = α} :=
  Classical.choice (Fintype.card_pos_iff.mp (copies_pos α))
def Symmetric (A : (Fin d → ι) → ℝ) : Prop :=
  ∀ (u : Fin d → ι) (σ : Equiv.Perm (Fin d)), A (u ∘ σ) = A u
omit [Fintype ι] in
theorem multiplicity_comp (u : Fin d → ι) (σ : Equiv.Perm (Fin d)) :
    multiplicity (u ∘ σ) = multiplicity u := by
  funext i
  exact Fintype.card_congr (σ.subtypeEquiv (fun _ => Iff.rfl))
omit [Fintype ι] in
theorem exists_perm_of_multiplicity {u v : Fin d → ι} (h : multiplicity u = multiplicity v) :
    ∃ σ : Equiv.Perm (Fin d), u ∘ σ = v := by
  classical
  let e (i : ι) : {s // v s = i} ≃ {s // u s = i} :=
    Fintype.equivOfCardEq (congrFun h.symm i)
  let σ : Equiv.Perm (Fin d) :=
    (Equiv.sigmaFiberEquiv v).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv u))
  refine ⟨σ, ?_⟩
  funext s
  exact (e (v s) ⟨s, rfl⟩).property
theorem symmetric_eq_of_profile_eq {A : (Fin d → ι) → ℝ} (hA : Symmetric A)
    {u v : Fin d → ι} (h : profile u = profile v) : A u = A v := by
  have he : multiplicity u = multiplicity v := congrArg Subtype.val h
  obtain ⟨σ, hσ⟩ := exists_perm_of_multiplicity he
  rw [← hσ]
  exact (hA u σ).symm
noncomputable def chaos (A : (Fin d → ι) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ u, A u * raw (multiplicity u) x
noncomputable def amplitude (A : (Fin d → ι) → ℝ) (α : Multi ι d) : ℝ :=
  ∑ u : {u // profile u = α}, A u.val
theorem sum_profile {M : Type*} [AddCommMonoid M] (f : (Fin d → ι) → M) :
    (∑ u, f u) = ∑ α : Multi ι d, ∑ u : {u // profile u = α}, f u.val := by
  let e := Equiv.sigmaFiberEquiv (profile (ι := ι) (d := d))
  trans ∑ z : Σ α : Multi ι d, {u // profile u = α}, f z.2.val
  · exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  · exact Fintype.sum_sigma _
theorem chaos_grouped (A : (Fin d → ι) → ℝ) (x : ι → ℝ) :
    chaos A x = ∑ α : Multi ι d, amplitude A α * raw α.val x := by
  unfold chaos amplitude
  rw [sum_profile]
  apply Finset.sum_congr rfl
  intro α _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  have hu : multiplicity u.val = α.val := congrArg Subtype.val u.property
  rw [hu]
theorem amplitude_eq_copies_mul {A : (Fin d → ι) → ℝ} (hA : Symmetric A)
    (α : Multi ι d) : amplitude A α = (copies α : ℝ) * A (representative α).val := by
  unfold amplitude
  calc
    _ = ∑ _ : {u // profile u = α}, A (representative α).val := by
      apply Finset.sum_congr rfl
      intro u _
      exact symmetric_eq_of_profile_eq hA (u.property.trans (representative α).property.symm)
    _ = _ := by simp [copies,nsmul_eq_mul]
theorem orbit_iff_profile (u v : Fin d → ι) :
    v ∈ MulAction.orbit (Equiv.Perm (Fin d))ᵈᵐᵃ u ↔ profile v = profile u := by
  change (∃ g : (Equiv.Perm (Fin d))ᵈᵐᵃ, g • u = v) ↔ _
  constructor
  · rintro ⟨g, rfl⟩
    apply Subtype.ext
    exact multiplicity_comp u (DomMulAct.mk.symm g)
  · intro h
    have he : multiplicity u = multiplicity v := congrArg Subtype.val h.symm
    obtain ⟨g, hg⟩ := exists_perm_of_multiplicity he
    exact ⟨DomMulAct.mk g, hg⟩
theorem copies_factorial_nat (α : Multi ι d) :
    copies α * (∏ i, (α.val i).factorial) = d.factorial := by
  classical
  let u := (representative α).val
  have hu : profile u = α := (representative α).property
  have hm : multiplicity u = α.val := congrArg Subtype.val hu
  let G := (Equiv.Perm (Fin d))ᵈᵐᵃ
  let eG : G ≃ Equiv.Perm (Fin d) := DomMulAct.mk.symm
  let : Fintype G := Fintype.ofEquiv _ eG.symm
  let eO : MulAction.orbit G u ≃ {v // profile v = α} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun v => by simpa only [Equiv.refl_apply, hu] using orbit_iff_profile u v)
  let eS : MulAction.stabilizer G u ≃ {g : Equiv.Perm (Fin d) // u ∘ g = u} :=
    Equiv.subtypeEquiv DomMulAct.mk.symm (fun _ => DomMulAct.mem_stabilizer_iff)
  let : Fintype (MulAction.stabilizer G u) := Fintype.ofEquiv _ eS.symm
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := G) u
  rw [Fintype.card_congr eO, Fintype.card_congr eS, DomMulAct.stabilizer_card,
    Fintype.card_congr eG, Fintype.card_perm,
    Fintype.card_fin] at h
  change copies α * (∏ i, (multiplicity u i).factorial) = d.factorial at h
  rwa [hm] at h
theorem copies_factorial (α : Multi ι d) :
    (copies α : ℝ) * factorialWeight α.val = (d.factorial : ℝ) := by
  unfold factorialWeight
  rw [← Nat.cast_prod, ← Nat.cast_mul, copies_factorial_nat]
noncomputable def coefficient (A : (Fin d → ι) → ℝ) (α : Multi ι d) : ℝ :=
  amplitude A α * Real.sqrt (factorialWeight α.val)
theorem chaos_normalized (A : (Fin d → ι) → ℝ) (x : ι → ℝ) :
    chaos A x = ∑ α : Multi ι d, coefficient A α * ψ α.val x := by
  rw [chaos_grouped]
  apply Finset.sum_congr rfl
  intro α _
  have h := Real.sqrt_ne_zero'.mpr (factorialWeight_pos α.val)
  simp only [coefficient, ψ, mul_assoc]
  rw [mul_inv_cancel_left₀ h]
theorem integrable_chaos_mul (A B : (Fin d → ι) → ℝ) :
    Integrable (fun x => chaos A x * chaos B x) (std ι) := by
  simp_rw [chaos_normalized, Finset.sum_mul, Finset.mul_sum]
  refine integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => ?_
  have h := (integrable_ψ_mul α.val β.val).const_mul (coefficient A α * coefficient B β)
  convert h using 1 <;> try rfl
  funext x
  ring
theorem integral_chaos_mul_coefficients (A B : (Fin d → ι) → ℝ) :
    (∫ x, chaos A x * chaos B x ∂std ι) =
      ∑ α : Multi ι d, coefficient A α * coefficient B α := by
  classical
  have hp (α β : Multi ι d) :
    Integrable (fun x => coefficient A α * ψ α.val x * (coefficient B β * ψ β.val x))
      (std ι) := by
    have h := (integrable_ψ_mul α.val β.val).const_mul (coefficient A α * coefficient B β)
    convert h using 1 <;> try rfl
    funext x
    ring
  simp_rw [chaos_normalized, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun α _ => integrable_finsetSum _ fun β _ => hp α β)]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [integral_finsetSum _ (fun β _ => hp α β), Finset.sum_eq_single α]
  · have he : ∀ x, coefficient A α * ψ α.val x * (coefficient B α * ψ α.val x) =
        (coefficient A α * coefficient B α) * (ψ α.val x * ψ α.val x) := by intro x; ring
    simp_rw [he, integral_const_mul, integral_ψ_mul]
    simp
  · intro β _ hne
    have hne' : α.val ≠ β.val := fun h => hne (Subtype.ext h.symm)
    have he : ∀ x, coefficient A α * ψ α.val x * (coefficient B β * ψ β.val x) =
        (coefficient A α * coefficient B β) * (ψ α.val x * ψ β.val x) := by intro x; ring
    simp_rw [he, integral_const_mul, integral_ψ_mul]
    simp [hne']
  · simp
theorem integral_chaos_mul_symmetric {A B : (Fin d → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) :
    (∫ x, chaos A x * chaos B x ∂std ι) = (d.factorial : ℝ) * ∑ u, A u * B u := by
  rw [integral_chaos_mul_coefficients, sum_profile (fun u => A u * B u), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  simp only [coefficient, amplitude_eq_copies_mul hA, amplitude_eq_copies_mul hB]
  have hw := factorialWeight_pos α.val
  have he : (∑ u : {u // profile u = α}, A u.val * B u.val) =
      (copies α : ℝ) * (A (representative α).val * B (representative α).val) := by
    calc
      _ = ∑ _ : {u // profile u = α}, A (representative α).val * B (representative α).val := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        have h := u.property.trans (representative α).property.symm
        rw [symmetric_eq_of_profile_eq hA h, symmetric_eq_of_profile_eq hB h]
      _ = _ := by simp [copies,nsmul_eq_mul]
  rw [he, ← copies_factorial α]
  calc
    _ = (copies α : ℝ)^2 * (Real.sqrt (factorialWeight α.val))^2 *
        (A (representative α).val * B (representative α).val) := by ring
    _ = _ := by rw [Real.sq_sqrt hw.le]; ring
theorem multiplicity_total (u : Fin d → ι) : ∑ i, multiplicity u i = d := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv u)
  simpa only [Fintype.card_sigma, Fintype.card_fin, multiplicity] using h
theorem profile_total (α : Multi ι d) : ∑ i, α.val i = d := by
  have h : multiplicity (representative α).val = α.val :=
    congrArg Subtype.val (representative α).property
  rw [← h, multiplicity_total]
theorem integral_chaos_mul_different_degrees {e : ℕ} (hne : d ≠ e)
    (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) :
    (∫ x, chaos A x * chaos B x ∂std ι) = 0 := by
  classical
  have hp (α : Multi ι d) (β : Multi ι e) :
    Integrable (fun x => coefficient A α * ψ α.val x * (coefficient B β * ψ β.val x))
      (std ι) := by
    have h := (integrable_ψ_mul α.val β.val).const_mul (coefficient A α * coefficient B β)
    convert h using 1 <;> try rfl
    funext x
    ring
  simp_rw [chaos_normalized, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun α _ => integrable_finsetSum _ fun β _ => hp α β)]
  refine Finset.sum_eq_zero (fun α _ => ?_)
  rw [integral_finsetSum _ (fun β _ => hp α β)]
  refine Finset.sum_eq_zero (fun β _ => ?_)
  have hne' : α.val ≠ β.val := by
    intro h
    apply hne
    rw [← profile_total α, ← profile_total β, h]
  have he : ∀ x, coefficient A α * ψ α.val x * (coefficient B β * ψ β.val x) =
      (coefficient A α * coefficient B β) * (ψ α.val x * ψ β.val x) := by intro x; ring
  simp_rw [he, integral_const_mul, integral_ψ_mul]
  simp [hne']
end Green17.SymmetricChaos
end
section
open scoped BigOperators
namespace Green17.SymmetricChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d e : ℕ}
def appendWord (u : Fin d → ι) (v : Fin e → ι) : Fin (d+e) → ι :=
  Sum.elim u v ∘ finSumFinEquiv.symm
def appendWordEquiv :
    (Fin d → ι) × (Fin e → ι) ≃ (Fin (d+e) → ι) where
  toFun uv := appendWord uv.1 uv.2
  invFun w :=
    (fun i => w (finSumFinEquiv (Sum.inl i)), fun j => w (finSumFinEquiv (Sum.inr j)))
  left_inv uv := by ext i <;> simp [appendWord]
  right_inv w := by
    funext i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    cases j <;> simp [appendWord]
omit [Fintype ι] in
theorem multiplicity_appendWord (u : Fin d → ι) (v : Fin e → ι) :
    multiplicity (appendWord u v) = multiplicity u + multiplicity v := by
  funext i
  let p : Fin d ⊕ Fin e → Prop := fun s => Sum.elim u v s = i
  let es : {s : Fin (d+e) // appendWord u v s = i} ≃ {s // p s} :=
    finSumFinEquiv.symm.subtypeEquiv (fun _ => Iff.rfl)
  let ep : {s // p s} ≃ ({s // u s = i} ⊕ {t // v t = i}) := {
    toFun s := match s with
      | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, hx⟩
      | ⟨Sum.inr y, hy⟩ => Sum.inr ⟨y, hy⟩
    invFun s := match s with
      | Sum.inl x => ⟨Sum.inl x.val, x.property⟩
      | Sum.inr y => ⟨Sum.inr y.val, y.property⟩
    left_inv s := by rcases s with ⟨x,hx⟩; cases x <;> rfl
    right_inv s := by cases s <;> rfl }
  simpa only [multiplicity, Pi.add_apply] using
    (Fintype.card_congr (es.trans ep)).trans Fintype.card_sum
theorem realize_multiplicity (a : ι → ℕ) (ha : ∑ i, a i = d) :
    ∃ u : Fin d → ι, multiplicity u = a := by
  classical
  have hx : Fintype.card (Fin d) = Fintype.card (Σ i, Fin (a i)) := by
    simpa only [Fintype.card_fin, Fintype.card_sigma] using ha.symm
  let e : Fin d ≃ (Σ i, Fin (a i)) := Fintype.equivOfCardEq hx
  refine ⟨fun s => (e s).1, ?_⟩
  funext i
  let e₁ : {s : Fin d // (e s).1 = i} ≃ {p : (Σ i, Fin (a i)) // p.1 = i} :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  let e₂ : {p : (Σ i, Fin (a i)) // p.1 = i} ≃ Fin (a i) := {
    toFun p := p.property ▸ p.val.2
    invFun j := ⟨⟨i, j⟩, rfl⟩
    left_inv p := by rcases p with ⟨⟨j,k⟩,h⟩; cases h; rfl
    right_inv j := rfl }
  simpa only [multiplicity] using
    (Fintype.card_congr (e₁.trans e₂)).trans (Fintype.card_fin _)
theorem mem_image_multiplicity_iff (a : ι → ℕ) :
    a ∈ Finset.univ.image (multiplicity (d := d)) ↔ (∑ i, a i) = d := by
  constructor
  · intro h
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h
    exact multiplicity_total u
  · intro h
    obtain ⟨u, hu⟩ := realize_multiplicity a h
    exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩
noncomputable def pairWays (a b c : ι → ℕ) : ℝ :=
  ∏ i, ((c i).factorial * (a i).choose (c i) * (b i).choose (c i) : ℝ)
omit [DecidableEq ι] in
theorem pairWays_factorial (a b c u v : ι → ℕ) (ha : a = u+c)
    (hb : b = v+c) :
    pairWays a b c * HermiteProduct.factorialWeight u * HermiteProduct.factorialWeight v *
      HermiteProduct.factorialWeight c =
      HermiteProduct.factorialWeight a * HermiteProduct.factorialWeight b := by
  unfold pairWays HermiteProduct.factorialWeight
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hai : c i ≤ a i := by rw [ha]; exact Nat.le_add_left _ _
  have hbi : c i ≤ b i := by rw [hb]; exact Nat.le_add_left _ _
  have ha' : a i - c i = u i := by rw [ha]; exact Nat.add_sub_cancel _ _
  have hb' : b i - c i = v i := by rw [hb]; exact Nat.add_sub_cancel _ _
  have ha'' := Nat.choose_mul_factorial_mul_factorial hai
  have hb'' := Nat.choose_mul_factorial_mul_factorial hbi
  rw [ha'] at ha''
  rw [hb'] at hb''
  have haR : ((a i).choose (c i) : ℝ) * ((c i).factorial : ℝ) * ((u i).factorial : ℝ) =
      ((a i).factorial : ℝ) := by exact_mod_cast ha''
  have hbR : ((b i).choose (c i) : ℝ) * ((c i).factorial : ℝ) * ((v i).factorial : ℝ) =
      ((b i).factorial : ℝ) := by exact_mod_cast hb''
  rw [← haR, ← hbR]
  ring
end Green17.SymmetricChaos
end
section
open scoped BigOperators
namespace Green17.WickContraction
open HermiteProduct HermiteGaussian
variable {ι : Type*} [Fintype ι]
abbrev Pattern (a b : ι → ℕ) := (i : ι) → Fin (min (a i) (b i)+1)
def order {a b : ι → ℕ} (k : Pattern a b) : ℕ := ∑ i, (k i).val
def degree (a : ι → ℕ) : ℕ := ∑ i, a i
def residual {a b : ι → ℕ} (k : Pattern a b) (i : ι) : ℕ :=
  a i + b i - 2 * (k i).val
def ways {a b : ι → ℕ} (k : Pattern a b) : ℕ :=
  ∏ i, (k i).val.factorial * (a i).choose (k i).val * (b i).choose (k i).val
omit [Fintype ι] in
theorem pointwise_bound {a b : ι → ℕ} (k : Pattern a b) (i : ι) :
    (k i).val ≤ a i ∧ (k i).val ≤ b i := by
  have h : (k i).val ≤ min (a i) (b i) := Nat.lt_succ_iff.mp (k i).isLt
  exact ⟨h.trans (min_le_left ..), h.trans (min_le_right ..)⟩
theorem order_bounds {a b : ι → ℕ} (k : Pattern a b) : order k ≤ min (degree a) (degree b) := by
  exact le_min (Finset.sum_le_sum fun i _ => (pointwise_bound k i).1)
    (Finset.sum_le_sum fun i _ => (pointwise_bound k i).2)
theorem raw_mul [DecidableEq ι] (a b : ι → ℕ) (x : ι → ℝ) :
    raw a x * raw b x =
      ∑ k : Pattern a b, (ways k : ℝ) * raw (residual k) x := by
  have h := HermiteWick.multivariate_hermite_mul_linearization a b x
  have hH (n : ℕ) (x : ℝ) : HermiteWick.hermiteAt n x = H n x := rfl
  simp only [hH, nsmul_eq_mul, Finset.prod_mul_distrib, ← Nat.cast_prod] at h
  simpa only [raw, ways, residual, Finset.prod_mul_distrib] using h
theorem raw_zero (x : ι → ℝ) : raw (0 : ι → ℕ) x = 1 := by
  simp [raw,H]
end Green17.WickContraction
end
section
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct WickContraction
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def mkMulti {d : ℕ} (a : ι → ℕ) (h : degree a = d) : Multi ι d :=
  ⟨a, (mem_image_multiplicity_iff a).mpr h⟩
def addMulti {p q : ℕ} (a : Multi ι p) (b : Multi ι q) : Multi ι (p+q) :=
  mkMulti (a.val + b.val) (by
    simp only [degree, Pi.add_apply, Finset.sum_add_distrib, profile_total a, profile_total b])
abbrev WordBlock (p q r : ℕ) :=
  Multi ι p × Multi ι q × Multi ι r
abbrev ProfileBlock (p q r : ℕ) :=
  Σ a : Multi ι (p+r), Σ b : Multi ι (q+r), {k : Pattern a.val b.val // order k = r}
omit [DecidableEq ι] in
theorem degree_sub_add {a b : ι → ℕ} (h : ∀ i, b i ≤ a i) :
    degree (a-b) + degree b = degree a := by
  unfold degree
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (h i))
def blockForward {p q r : ℕ} : WordBlock (ι := ι) p q r → ProfileBlock (ι := ι) p q r :=
  fun ⟨u,v,c⟩ =>
    ⟨addMulti u c, addMulti v c,
      ⟨fun i => ⟨c.val i, Nat.lt_succ_iff.mpr (le_min (Nat.le_add_left ..) (Nat.le_add_left ..))⟩,
        profile_total c⟩⟩
def blockBackward {p q r : ℕ} : ProfileBlock (ι := ι) p q r → WordBlock (ι := ι) p q r :=
  fun ⟨a,b,k⟩ =>
    let c : ι → ℕ := fun i => (k.val i).val
    have hk : degree c = r := k.property
    (mkMulti (a.val-c) (by
      have h := degree_sub_add (a := a.val) (b := c) fun i => (pointwise_bound k.val i).1
      have ha : degree a.val = p+r := profile_total a
      omega),
    mkMulti (b.val-c) (by
      have h := degree_sub_add (a := b.val) (b := c) fun i => (pointwise_bound k.val i).2
      have hb : degree b.val = q+r := profile_total b
      omega),
    mkMulti c hk)
theorem blockLeft {p q r : ℕ} (x : WordBlock (ι := ι) p q r) :
    blockBackward (blockForward x) = x := by
  rcases x with ⟨u,v,c⟩
  apply Prod.ext
  · apply Subtype.ext
    funext i
    exact Nat.add_sub_cancel _ _
  · apply Prod.ext
    · apply Subtype.ext
      funext i
      exact Nat.add_sub_cancel _ _
    · rfl
theorem profileBlock_ext {p q r : ℕ}
    {a a' : Multi ι (p+r)} {b b' : Multi ι (q+r)}
    (ha : a = a') (hb : b = b')
    {k : {k : Pattern a.val b.val // order k = r}}
    {k' : {k : Pattern a'.val b'.val // order k = r}}
    (hk : ∀ i, (k.val i).val = (k'.val i).val) :
    (⟨a,b,k⟩ : ProfileBlock (ι := ι) p q r) = ⟨a',b',k'⟩ := by
  subst a'
  subst b'
  have h : k = k' := Subtype.ext (funext fun i => Fin.ext (hk i))
  subst k'
  rfl
theorem blockRight {p q r : ℕ} (x : ProfileBlock (ι := ι) p q r) :
    blockForward (blockBackward x) = x := by
  rcases x with ⟨a,b,k⟩
  have ha : addMulti (blockBackward (⟨a,b,k⟩ : ProfileBlock (ι := ι) p q r)).1
        (blockBackward (⟨a,b,k⟩ : ProfileBlock (ι := ι) p q r)).2.2 = a := by
    apply Subtype.ext
    funext i
    exact Nat.sub_add_cancel (pointwise_bound k.val i).1
  have hb : addMulti (blockBackward (⟨a,b,k⟩ : ProfileBlock (ι := ι) p q r)).2.1
        (blockBackward (⟨a,b,k⟩ : ProfileBlock (ι := ι) p q r)).2.2 = b := by
    apply Subtype.ext
    funext i
    exact Nat.sub_add_cancel (pointwise_bound k.val i).2
  apply profileBlock_ext ha hb
  intro i
  rfl
def blockEquiv {p q r : ℕ} : WordBlock (ι := ι) p q r ≃ ProfileBlock (ι := ι) p q r :=
  ⟨blockForward, blockBackward, blockLeft, blockRight⟩
noncomputable def contract {p q r : ℕ}
    (A : (Fin (p+r) → ι) → ℝ) (B : (Fin (q+r) → ι) → ℝ) (z : Fin (p+q) → ι) : ℝ :=
  ∑ w : Fin r → ι,
    A (appendWord (appendWordEquiv.symm z).1 w) * B (appendWord (appendWordEquiv.symm z).2 w)
noncomputable def slotFactor (p q r : ℕ) : ℝ :=
  ((p+r).choose r : ℝ) * ((q+r).choose r : ℝ) * (r.factorial : ℝ)
noncomputable def wickBlock {p q r : ℕ}
    (A : (Fin (p+r) → ι) → ℝ) (B : (Fin (q+r) → ι) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ y : ProfileBlock (ι := ι) p q r,
    amplitude A y.1 * amplitude B y.2.1 * (ways y.2.2.val : ℝ) * raw (residual y.2.2.val) x
theorem contraction_chaos_words {p q r : ℕ}
    (A : (Fin (p+r) → ι) → ℝ) (B : (Fin (q+r) → ι) → ℝ) (x : ι → ℝ) :
    chaos (contract A B) x = ∑ u : Fin p → ι, ∑ v : Fin q → ι, ∑ w : Fin r → ι,
      A (appendWord u w) * B (appendWord v w) * raw (multiplicity u + multiplicity v) x := by
  unfold chaos
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (appendWordEquiv (ι := ι) (d := p) (e := q)).symm
  intro z
  obtain ⟨⟨u,v⟩, rfl⟩ := (appendWordEquiv (ι := ι) (d := p) (e := q)).surjective z
  simp only [contract, Equiv.symm_apply_apply, Finset.sum_mul]
  have he : appendWordEquiv (u,v) = appendWord u v := rfl
  rw [he, multiplicity_appendWord]
theorem profile_append {p r : ℕ} (u : Fin p → ι) (w : Fin r → ι) :
    profile (appendWord u w) = addMulti (profile u) (profile w) := by
  apply Subtype.ext
  exact multiplicity_appendWord u w
theorem symmetric_append_rep {p r : ℕ} {A : (Fin (p+r) → ι) → ℝ} (hA : Symmetric A)
    {a : Multi ι p} {c : Multi ι r} (u : {u // profile u = a}) (w : {w // profile w = c}) :
    A (appendWord u.val w.val) = A (representative (addMulti a c)).val := by
  apply symmetric_eq_of_profile_eq hA
  rw [profile_append, u.property, w.property, (representative _).property]
theorem contraction_chaos_profiles {p q r : ℕ}
    {A : (Fin (p+r) → ι) → ℝ} {B : (Fin (q+r) → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) (x : ι → ℝ) :
    chaos (contract A B) x = ∑ y : WordBlock (ι := ι) p q r,
      (copies y.1 : ℝ) * (copies y.2.1 : ℝ) * (copies y.2.2 : ℝ) *
        A (representative (addMulti y.1 y.2.2)).val *
        B (representative (addMulti y.2.1 y.2.2)).val * raw (y.1.val+y.2.1.val) x := by
  rw [contraction_chaos_words, sum_profile, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Fintype.sum_prod_type]
  trans ∑ u : {u // profile u = a}, ∑ b : Multi ι q, ∑ v : {v // profile v = b},
      ∑ c : Multi ι r, ∑ w : {w // profile w = c},
      A (appendWord u.val w.val) * B (appendWord v.val w.val) *
        raw (multiplicity u.val + multiplicity v.val) x
  · refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [sum_profile]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun v _ => ?_))
    apply sum_profile
  · simp_rw [symmetric_append_rep hA, symmetric_append_rep hB]
    have hu : ∀ (u : {u // profile u = a}), multiplicity u.val = a.val :=
      fun u => congrArg Subtype.val u.property
    have hv : ∀ (b : Multi ι q) (v : {v // profile v = b}), multiplicity v.val = b.val :=
      fun _ v => congrArg Subtype.val v.property
    simp only [hu, hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (copies a : ℝ) * _ = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    change (copies a : ℝ) * ((copies b : ℝ) * _) = _
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    change (copies a : ℝ) * ((copies b : ℝ) * ((copies c : ℝ) * _)) = _
    ring
theorem contraction_block_count_add {p q r : ℕ}
    (a : Multi ι (p+r)) (b : Multi ι (q+r)) (c : Multi ι r)
    (u : Multi ι p) (v : Multi ι q) (ha : a.val = u.val+c.val) (hb : b.val = v.val+c.val) :
    ((p+r).choose r : ℝ) * ((q+r).choose r : ℝ) * (r.factorial : ℝ) * (copies u : ℝ) *
      (copies v : ℝ) * (copies c : ℝ) =
      (copies a : ℝ) * (copies b : ℝ) * pairWays a.val b.val c.val := by
  let w : (ι → ℕ) → ℝ := HermiteProduct.factorialWeight
  have hw := mul_pos (mul_pos (HermiteProduct.factorialWeight_pos u.val)
    (HermiteProduct.factorialWeight_pos v.val)) (HermiteProduct.factorialWeight_pos c.val)
  apply mul_right_cancel₀ hw.ne'
  have hpair := pairWays_factorial a.val b.val c.val u.val v.val ha hb
  have hd' : ((p+r).choose r : ℝ) * (r.factorial : ℝ) * (p.factorial : ℝ) = ((p+r).factorial : ℝ) := by
    rw [mul_assoc, mul_comm (r.factorial : ℝ), ← mul_assoc]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial p r
  have he' : ((q+r).choose r : ℝ) * (r.factorial : ℝ) * (q.factorial : ℝ) = ((q+r).factorial : ℝ) := by
    rw [mul_assoc, mul_comm (r.factorial : ℝ), ← mul_assoc]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial q r
  change _ * (w u.val * w v.val * w c.val) = _
  calc
    _ = (((p+r).choose r : ℝ) * ((q+r).choose r : ℝ)) *
        ((copies u : ℝ) * w u.val) * ((copies v : ℝ) * w v.val) *
        ((copies c : ℝ) * w c.val) * (r.factorial : ℝ) := by ring
    _ = ((p+r).factorial : ℝ) * ((q+r).factorial : ℝ) := by
      dsimp only [w]
      rw [copies_factorial u, copies_factorial v, copies_factorial c, ← hd', ← he']
      ring
    _ = _ := by
      rw [← copies_factorial a, ← copies_factorial b]
      calc
        _ = ((copies a : ℝ) * (copies b : ℝ)) *
            (HermiteProduct.factorialWeight a.val * HermiteProduct.factorialWeight b.val) := by ring
        _ = _ := by rw [← hpair]; ring
theorem wickBlock_eq_slotFactor_contract {p q r : ℕ}
    {A : (Fin (p+r) → ι) → ℝ} {B : (Fin (q+r) → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) (x : ι → ℝ) :
    wickBlock A B x = slotFactor p q r * chaos (contract A B) x := by
  rw [contraction_chaos_profiles hA hB, Finset.mul_sum]
  unfold wickBlock
  apply Fintype.sum_equiv (blockEquiv (ι := ι) (p := p) (q := q) (r := r)).symm
  intro y
  obtain ⟨⟨u,v,c⟩, rfl⟩ := (blockEquiv (ι := ι) (p := p) (q := q) (r := r)).surjective y
  rw [Equiv.symm_apply_apply]
  let a := addMulti u c
  let b := addMulti v c
  let k : Pattern a.val b.val := ((blockForward (u,v,c) : ProfileBlock (ι := ι) p q r).2.2).val
  change amplitude A a * amplitude B b * (ways k : ℝ) * raw (residual k) x =
    slotFactor p q r * ((copies u : ℝ) * (copies v : ℝ) * (copies c : ℝ) *
      A (representative a).val * B (representative b).val * raw (u.val + v.val) x)
  have hr : residual k = u.val + v.val := by
    funext i
    change u.val i + c.val i + (v.val i + c.val i) - 2*c.val i = u.val i + v.val i
    omega
  have hw : (ways k : ℝ) = pairWays a.val b.val c.val := by
    unfold ways pairWays
    push_cast
    rfl
  rw [hr, hw, amplitude_eq_copies_mul hA, amplitude_eq_copies_mul hB]
  have hh := contraction_block_count_add a b c u v rfl rfl
  calc
    _ = ((copies a : ℝ) * (copies b : ℝ) * pairWays a.val b.val c.val) *
      (A (representative a).val * B (representative b).val * raw (u.val + v.val) x) := by ring
    _ = _ := by rw [← hh]; unfold slotFactor; ring
end Green17.SymmetricChaos
end
section
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct WickContraction
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev AllBlocks (d e : ℕ) :=
  Σ a : Multi ι d, Σ b : Multi ι e, Pattern a.val b.val
def blockOrder {d e : ℕ} (y : AllBlocks (ι := ι) d e) :
    Fin (min d e+1) := ⟨order y.2.2, by
  have h := order_bounds y.2.2
  have hd : degree y.1.val = d := profile_total y.1
  have he : degree y.2.1.val = e := profile_total y.2.1
  rw [hd, he] at h
  exact Nat.lt_succ_iff.mpr h⟩
noncomputable def blockValue {d e : ℕ}
    (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) (x : ι → ℝ)
    (y : AllBlocks (ι := ι) d e) : ℝ :=
  amplitude A y.1 * amplitude B y.2.1 * (ways y.2.2 : ℝ) * raw (residual y.2.2) x
noncomputable def blockAt {d e : ℕ}
    (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) (x : ι → ℝ) (r : Fin (min d e+1)) : ℝ :=
  ∑ y : {y : AllBlocks (ι := ι) d e // blockOrder y = r}, blockValue A B x y.val
theorem chaos_mul_all {d e : ℕ} (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) (x : ι → ℝ) :
    chaos A x * chaos B x = ∑ y : AllBlocks (ι := ι) d e, blockValue A B x y := by
  rw [chaos_grouped, chaos_grouped, Finset.sum_mul, Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  calc
    _ = (amplitude A a * amplitude B b) * (raw a.val x * raw b.val x) := by ring
    _ = _ := by rw [raw_mul, Finset.mul_sum]; simp only [blockValue, mul_assoc]
theorem chaos_mul_sum_blockAt {d e : ℕ}
    (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) (x : ι → ℝ) :
    chaos A x * chaos B x = ∑ r, blockAt A B x r := by
  rw [chaos_mul_all]
  trans ∑ z : Σ r : Fin (min d e+1), {y : AllBlocks (ι := ι) d e // blockOrder y = r},
    blockValue A B x z.2.val
  · apply Fintype.sum_equiv (Equiv.sigmaFiberEquiv (blockOrder (ι := ι) (d := d) (e := e))).symm
    intro y
    rfl
  · exact Fintype.sum_sigma _
def blockAtEquiv {p q r : ℕ} (h : r < min (p+r) (q+r)+1) :
    {y : AllBlocks (ι := ι) (p+r) (q+r) // blockOrder y = ⟨r,h⟩} ≃
    ProfileBlock (ι := ι) p q r where
  toFun y := ⟨y.val.1,y.val.2.1, ⟨y.val.2.2, congrArg Fin.val y.property⟩⟩
  invFun y := ⟨⟨y.1,y.2.1,y.2.2.val⟩, Fin.ext y.2.2.property⟩
  left_inv y := by rcases y with ⟨⟨a,b,k⟩, h⟩; rfl
  right_inv y := by rcases y with ⟨a,b,⟨k,h⟩⟩; rfl
theorem blockAt_eq_wickBlock {p q r : ℕ} (h : r < min (p+r) (q+r)+1)
    (A : (Fin (p+r) → ι) → ℝ) (B : (Fin (q+r) → ι) → ℝ) (x : ι → ℝ) :
    blockAt A B x ⟨r,h⟩ = wickBlock A B x := by
  unfold blockAt wickBlock
  apply Fintype.sum_equiv (blockAtEquiv (ι := ι) h)
  intro y
  rfl
def transportArray {d p : ℕ} (h : d = p) (A : (Fin d → ι) → ℝ) :
    (Fin p → ι) → ℝ := h ▸ A
omit [Fintype ι] [DecidableEq ι] in
theorem symmetric_transport {d p : ℕ} (h : d = p) {A : (Fin d → ι) → ℝ} (hA : Symmetric A) :
    Symmetric (transportArray h A) := by subst p; exact hA
theorem blockAt_eq_contract {d e p q : ℕ} (r : Fin (min d e+1))
    (hd : d = p+r.val) (he : e = q+r.val) {A : (Fin d → ι) → ℝ} {B : (Fin e → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) (x : ι → ℝ) :
    blockAt A B x r = slotFactor p q r.val * chaos (contract (transportArray hd A) (transportArray he B)) x := by
  obtain ⟨r, hr⟩ := r
  change d = p+r at hd
  change e = q+r at he
  subst d
  subst e
  rw [blockAt_eq_wickBlock hr, wickBlock_eq_slotFactor_contract hA hB]
  rfl
theorem leftSize {d e : ℕ} (r : Fin (min d e+1)) : d = d-r.val+r.val :=
  (Nat.sub_add_cancel ((Nat.lt_succ_iff.mp r.isLt).trans (min_le_left ..))).symm
theorem rightSize {d e : ℕ} (r : Fin (min d e+1)) : e = e-r.val+r.val :=
  (Nat.sub_add_cancel ((Nat.lt_succ_iff.mp r.isLt).trans (min_le_right ..))).symm
end Green17.SymmetricChaos
end
section
open scoped BigOperators Topology
open Matrix Filter WithLp
namespace Green17.Flattening
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
noncomputable def hsNorm (A : Matrix I J ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, A i j ^ 2)
theorem hsNorm_nonneg (A : Matrix I J ℝ) : 0 ≤ hsNorm A := Real.sqrt_nonneg _
theorem hsNorm_sq (A : Matrix I J ℝ) : hsNorm A ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
open scoped Matrix.Norms.L2Operator
theorem hsNorm_contraction_le [DecidableEq J] (A : Matrix I J ℝ) (B : Matrix K J ℝ) :
    hsNorm (A * Bᵀ) ≤ ‖A‖ * hsNorm B := by
  have hvec (k : K) :
      ‖toLp 2 (fun i : I => (A * Bᵀ) i k)‖ ≤ ‖A‖ * ‖toLp 2 (fun j : J => B k j)‖ := by
    have hv : (fun i : I => (A * Bᵀ) i k) = A *ᵥ (fun j : J => B k j) := by
      funext i
      rfl
    rw [hv]
    exact A.l2_opNorm_mulVec (toLp 2 (fun j : J => B k j))
  have hsq (k : K) :
      (∑ i, (A * Bᵀ) i k ^ 2) ≤ ‖A‖ ^ 2 * ∑ j, B k j ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hvec k) 2
    rw [mul_pow] at h
    simpa only [PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using h
  have hs : hsNorm (A * Bᵀ) ^ 2 ≤ (‖A‖ * hsNorm B) ^ 2 := by
    rw [hsNorm_sq, mul_pow, hsNorm_sq, Finset.mul_sum, Finset.sum_comm]
    exact Finset.sum_le_sum (fun k _ => hsq k)
  nlinarith [hsNorm_nonneg (A * Bᵀ), mul_nonneg (norm_nonneg A) (hsNorm_nonneg B)]
theorem tendsto_contraction_of_bound {S : Type*} {l : Filter S}
    {I J K : S → Type*} [∀ s, Fintype (I s)] [∀ s, Fintype (J s)] [∀ s, Fintype (K s)]
    [∀ s, DecidableEq (J s)]
    {A : (s : S) → Matrix (I s) (J s) ℝ} {B : (s : S) → Matrix (K s) (J s) ℝ}
    {C : ℝ} (ha : Tendsto (fun s => ‖A s‖) l (𝓝 0))
    (hb : ∀ᶠ s in l, hsNorm (B s) ≤ C) :
    Tendsto (fun s => hsNorm (A s * (B s)ᵀ)) l (𝓝 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall fun s => hsNorm_nonneg _) ?_
    (by simpa only [zero_mul] using ha.mul tendsto_const_nhds (b := C))
  filter_upwards [hb] with s hs
  exact (hsNorm_contraction_le (A s) (B s)).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
end Green17.Flattening
end
section
open MeasureTheory Filter WithLp Matrix
open scoped BigOperators RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
noncomputable def wordNorm (T : (Fin d → ι) → ℝ) : ℝ :=
  Real.sqrt (∑ u, T u ^ 2)
omit [DecidableEq ι] in
theorem wordNorm_sq (T : (Fin d → ι) → ℝ) : wordNorm T ^ 2 = ∑ u, T u ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
theorem integral_chaos_sq_le (T : (Fin d → ι) → ℝ) :
    (∫ x, chaos T x * chaos T x ∂std ι) ≤ (d.factorial : ℝ) * wordNorm T ^ 2 := by
  rw [integral_chaos_mul_coefficients, wordNorm_sq, sum_profile, Finset.mul_sum]
  refine Finset.sum_le_sum (fun a _ => ?_)
  have ha : amplitude T a ^ 2 ≤ (copies a : ℝ) *
      ∑ u : {u // profile u = a}, T u.val ^ 2 := by
    have hh := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (Finset.univ : Finset {u // profile u = a})
      (r := fun u => T u.val) (f := fun _ => (1:ℝ)) (g := fun u => T u.val ^ 2)
      (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
    simpa [amplitude,copies] using hh
  have hw := factorialWeight_pos a.val
  calc
    coefficient T a * coefficient T a
      = amplitude T a ^ 2 * factorialWeight a.val := by
        have h := Real.sq_sqrt hw.le
        calc
          _ = amplitude T a ^ 2 * (Real.sqrt (factorialWeight a.val))^2 := by
            simp only [coefficient]; ring
          _ = _ := by rw [h]
    _ ≤ ((copies a : ℝ) * ∑ u : {u // profile u = a}, T u.val ^ 2) *
        factorialWeight a.val := mul_le_mul_of_nonneg_right ha hw.le
    _ = _ := by rw [← copies_factorial a]; ring
theorem continuous_chaos (T : (Fin d → ι) → ℝ) : Continuous (chaos T) := by
  have h : Continuous (fun x => ∑ a : Multi ι d, amplitude T a * raw a.val x) :=
    continuous_finsetSum _ (fun a _ => continuous_const.mul (continuous_raw a.val))
  convert h using 1
  exact funext (chaos_grouped T)
theorem memLp_chaos (T : (Fin d → ι) → ℝ) : MemLp (chaos T) 2 (std ι) := by
  rw [memLp_two_iff_integrable_sq (continuous_chaos T).aestronglyMeasurable]
  simpa only [pow_two] using integrable_chaos_mul T T
noncomputable def chaosL2 (T : (Fin d → ι) → ℝ) : (ι → ℝ) →₂[std ι] ℝ :=
  (memLp_chaos T).toLp (chaos T)
theorem norm_chaosL2_sq (T : (Fin d → ι) → ℝ) :
    ‖chaosL2 T‖ ^ 2 = ∫ x, chaos T x * chaos T x ∂std ι := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_chaos T).coeFn_toLp] with x hx
  rw [chaosL2, hx]
  rfl
theorem norm_chaosL2_le (T : (Fin d → ι) → ℝ) :
    ‖chaosL2 T‖ ≤ Real.sqrt (d.factorial : ℝ) * wordNorm T := by
  have hd : 0 ≤ (d.factorial : ℝ) := by positivity
  have h₁ : 0 ≤ Real.sqrt (d.factorial : ℝ) * wordNorm T :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h₂ : ‖chaosL2 T‖ ^ 2 ≤ (Real.sqrt (d.factorial : ℝ) * wordNorm T)^2 := by
    rw [norm_chaosL2_sq, mul_pow, Real.sq_sqrt hd]
    exact integral_chaos_sq_le T
  nlinarith [norm_nonneg (chaosL2 T)]
def flatten {p r : ℕ} (A : (Fin (p+r) → ι) → ℝ) :
    Matrix (Fin p → ι) (Fin r → ι) ℝ :=
  fun u w => A (appendWord u w)
omit [DecidableEq ι] in
theorem wordNorm_contract {p q r : ℕ}
    (A : (Fin (p+r) → ι) → ℝ) (B : (Fin (q+r) → ι) → ℝ) :
    wordNorm (contract A B) = Green17.Flattening.hsNorm (flatten A * (flatten B)ᵀ) := by
  unfold wordNorm Green17.Flattening.hsNorm
  congr 1
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (appendWordEquiv (ι := ι) (d := p) (e := q)).symm
  intro z
  rfl
theorem norm_chaos_contract_le {p q r : ℕ}
    (A : (Fin (p+r) → ι) → ℝ) (B : (Fin (q+r) → ι) → ℝ) :
    ‖chaosL2 (contract A B)‖ ≤ Real.sqrt ((p+q).factorial : ℝ) *
      (‖flatten A‖ * Green17.Flattening.hsNorm (flatten B)) := by
  apply (norm_chaosL2_le _).trans
  rw [wordNorm_contract]
  exact mul_le_mul_of_nonneg_left (Green17.Flattening.hsNorm_contraction_le _ _) (Real.sqrt_nonneg _)
theorem tendsto_norm_chaos_contract {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {p q r : ℕ}
    {A : (s : S) → (Fin (p+r) → ι s) → ℝ} {B : (s : S) → (Fin (q+r) → ι s) → ℝ}
    {C : ℝ} (ha : Tendsto (fun s => ‖flatten (A s)‖) l (𝓝 0))
    (hb : ∀ᶠ s in l, Green17.Flattening.hsNorm (flatten (B s)) ≤ C) :
    Tendsto (fun s => ‖chaosL2 (contract (A s) (B s))‖) l (𝓝 0) := by
  have h := Green17.Flattening.tendsto_contraction_of_bound ha hb
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [mul_zero] using h.const_mul (Real.sqrt ((p+q).factorial : ℝ)))
  exact Filter.Eventually.of_forall (fun s => by
    simpa only [wordNorm_contract] using norm_chaosL2_le (contract (A s) (B s)))
noncomputable def wickBlockL2 {p q r : ℕ}
    (A : (Fin (p+r) → ι) → ℝ) (B : (Fin (q+r) → ι) → ℝ) : (ι → ℝ) →₂[std ι] ℝ :=
  slotFactor p q r • chaosL2 (contract A B)
theorem wickBlockL2_ae_eq {p q r : ℕ}
    {A : (Fin (p+r) → ι) → ℝ} {B : (Fin (q+r) → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) :
    (wickBlockL2 A B : (ι → ℝ) → ℝ) =ᵐ[std ι] wickBlock A B := by
  have hp := (memLp_chaos (contract A B)).coeFn_toLp
  unfold wickBlockL2
  filter_upwards [Lp.coeFn_smul (slotFactor p q r) (chaosL2 (contract A B)), hp] with x h₁ h₂
  rw [h₁, Pi.smul_apply, smul_eq_mul, chaosL2, h₂, wickBlock_eq_slotFactor_contract hA hB]
theorem tendsto_norm_wickBlock {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {p q r : ℕ}
    {A : (s : S) → (Fin (p+r) → ι s) → ℝ} {B : (s : S) → (Fin (q+r) → ι s) → ℝ}
    {C : ℝ} (ha : Tendsto (fun s => ‖flatten (A s)‖) l (𝓝 0))
    (hb : ∀ᶠ s in l, Green17.Flattening.hsNorm (flatten (B s)) ≤ C) :
    Tendsto (fun s => ‖wickBlockL2 (A s) (B s)‖) l (𝓝 0) := by
  simp only [wickBlockL2, norm_smul]
  simpa only [mul_zero] using (tendsto_norm_chaos_contract ha hb).const_mul ‖slotFactor p q r‖
theorem hsNorm_transpose_real {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℝ) :
    Green17.Flattening.hsNorm Aᵀ = Green17.Flattening.hsNorm A := by
  unfold Green17.Flattening.hsNorm
  congr 1
  simp only [Matrix.transpose_apply]
  exact Finset.sum_comm
omit [DecidableEq ι] in
theorem wordNorm_contract_swap {p q r : ℕ}
    (A : (Fin (p+r) → ι) → ℝ) (B : (Fin (q+r) → ι) → ℝ) :
    wordNorm (contract A B) = wordNorm (contract B A) := by
  rw [wordNorm_contract, wordNorm_contract, ← hsNorm_transpose_real (flatten A * (flatten B)ᵀ),
    Matrix.transpose_mul, Matrix.transpose_transpose]
theorem tendsto_norm_wickBlock_right {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {p q r : ℕ}
    {A : (s : S) → (Fin (p+r) → ι s) → ℝ} {B : (s : S) → (Fin (q+r) → ι s) → ℝ}
    {C : ℝ} (ha : ∀ᶠ s in l, Green17.Flattening.hsNorm (flatten (A s)) ≤ C)
    (hb : Tendsto (fun s => ‖flatten (B s)‖) l (𝓝 0)) :
    Tendsto (fun s => ‖wickBlockL2 (A s) (B s)‖) l (𝓝 0) := by
  have ht := Green17.Flattening.tendsto_contraction_of_bound hb ha
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [mul_zero] using ht.const_mul (‖slotFactor p q r‖ * Real.sqrt ((p+q).factorial : ℝ)))
  exact Filter.Eventually.of_forall (fun s => by
    rw [wickBlockL2, norm_smul]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← wordNorm_contract (B s) (A s), ← wordNorm_contract_swap (A s) (B s)]
    exact norm_chaosL2_le _)
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
theorem hsNorm_flatten {p r : ℕ} (A : (Fin (p+r) → ι) → ℝ) :
    Green17.Flattening.hsNorm (flatten (p := p) (r := r) A) = wordNorm A := by
  unfold Green17.Flattening.hsNorm wordNorm
  congr 1
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (appendWordEquiv (ι := ι) (d := p) (e := r))
  intro z
  rfl
omit [DecidableEq ι] in
theorem wordNorm_transport {d e : ℕ} (h : d = e) (A : (Fin d → ι) → ℝ) :
    wordNorm (transportArray h A) = wordNorm A := by subst e; rfl
noncomputable def productTermL2 {d e : ℕ}
    (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) (r : Fin (min d e+1)) :
    (ι → ℝ) →₂[std ι] ℝ :=
  wickBlockL2 (transportArray (leftSize r) A) (transportArray (rightSize r) B)
theorem productTermL2_ae {d e : ℕ} {A : (Fin d → ι) → ℝ} {B : (Fin e → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) (r : Fin (min d e+1)) :
    ((productTermL2 A B r : (ι → ℝ) →₂[std ι] ℝ) : (ι → ℝ) → ℝ)
      =ᵐ[std ι] fun x => blockAt A B x r := by
  refine (wickBlockL2_ae_eq (symmetric_transport (leftSize r) hA)
    (symmetric_transport (rightSize r) hB)).trans (Filter.Eventually.of_forall fun x => ?_)
  change _ = blockAt A B x r
  rw [wickBlock_eq_slotFactor_contract (symmetric_transport (leftSize r) hA)
    (symmetric_transport (rightSize r) hB), blockAt_eq_contract r (leftSize r) (rightSize r) hA hB]
theorem productL2_ae {d e : ℕ} {A : (Fin d → ι) → ℝ} {B : (Fin e → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) :
    ((∑ r, productTermL2 A B r : (ι → ℝ) →₂[std ι] ℝ) : (ι → ℝ) → ℝ)
      =ᵐ[std ι] fun x => chaos A x * chaos B x := by
  refine (Lp.coeFn_finsetSum Finset.univ _).trans ((eventuallyEq_sum
    (fun r _ => productTermL2_ae hA hB r)).trans ?_)
  exact Filter.Eventually.of_forall (fun x => by
    rw [Finset.sum_apply]
    exact (chaos_mul_sum_blockAt A B x).symm)
theorem tendsto_proper_sum {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {d e : ℕ}
    {A : (s : S) → (Fin d → ι s) → ℝ} {B : (s : S) → (Fin e → ι s) → ℝ}
    {CA CB : ℝ} (ha : ∀ᶠ s in l, wordNorm (A s) ≤ CA) (hb : ∀ᶠ s in l, wordNorm (B s) ≤ CB)
    (P : Finset (Fin (min d e+1)))
    (hop : ∀ r ∈ P,
      Tendsto (fun s => ‖flatten (transportArray (leftSize r) (A s))‖) l (𝓝 0) ∨
      Tendsto (fun s => ‖flatten (transportArray (rightSize r) (B s))‖) l (𝓝 0)) :
    Tendsto (fun s => ‖∑ r ∈ P, productTermL2 (A s) (B s) r‖) l (𝓝 0) := by
  have hterm : ∀ r ∈ P, Tendsto (fun s => ‖productTermL2 (A s) (B s) r‖) l (𝓝 0) := by
    intro r hr
    rcases hop r hr with h | h
    · exact tendsto_norm_wickBlock h (by simpa only [hsNorm_flatten, wordNorm_transport] using hb)
    · exact tendsto_norm_wickBlock_right
        (by simpa only [hsNorm_flatten, wordNorm_transport] using ha) h
  have hsum : Tendsto (fun s => ∑ r ∈ P, ‖productTermL2 (A s) (B s) r‖) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum P hterm
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun s => norm_sum_le P (fun r => productTermL2 (A s) (B s) r)) hsum
theorem tendsto_product_minus_survivors {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {d e : ℕ}
    {A : (s : S) → (Fin d → ι s) → ℝ} {B : (s : S) → (Fin e → ι s) → ℝ}
    {CA CB : ℝ} (ha : ∀ᶠ s in l, wordNorm (A s) ≤ CA) (hb : ∀ᶠ s in l, wordNorm (B s) ≤ CB)
    (P : Finset (Fin (min d e+1)))
    (hop : ∀ r ∈ P,
      Tendsto (fun s => ‖flatten (transportArray (leftSize r) (A s))‖) l (𝓝 0) ∨
      Tendsto (fun s => ‖flatten (transportArray (rightSize r) (B s))‖) l (𝓝 0)) :
    Tendsto (fun s => ‖(∑ r, productTermL2 (A s) (B s) r) -
      ∑ r ∈ Finset.univ \ P, productTermL2 (A s) (B s) r‖) l (𝓝 0) := by
  have h (s : S) : (∑ r, productTermL2 (A s) (B s) r) -
      ∑ r ∈ Finset.univ \ P, productTermL2 (A s) (B s) r =
      ∑ r ∈ P, productTermL2 (A s) (B s) r := by
    rw [← Finset.sum_sdiff (Finset.subset_univ P)]
    abel
  simp_rw [h]
  exact tendsto_proper_sum ha hb P hop
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def appendTensor {p q : ℕ} (A : (Fin p → ι) → ℝ) (B : (Fin q → ι) → ℝ)
    (z : Fin (p+q) → ι) : ℝ :=
  A (appendWordEquiv.symm z).1 * B (appendWordEquiv.symm z).2
def transportWord {d e : ℕ} (h : d = e) (u : Fin d → ι) : Fin e → ι :=
  fun i => u (Fin.cast h.symm i)
omit [Fintype ι] [DecidableEq ι] in
theorem appendWord_empty_right {p : ℕ} (u : Fin p → ι) (w : Fin 0 → ι) :
    appendWord u w = transportWord (Nat.add_zero p).symm u := by
  funext i
  obtain ⟨j, hj⟩ := finSumFinEquiv.surjective i
  subst i
  cases j with
  | inl j =>
    unfold appendWord transportWord
    rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, finSumFinEquiv_apply_left]
    rfl
  | inr j => exact Fin.elim0 j
omit [Fintype ι] [DecidableEq ι] in
theorem appendWord_empty_left {p : ℕ} (u : Fin 0 → ι) (w : Fin p → ι) :
    appendWord u w = transportWord (Nat.zero_add p).symm w := by
  funext i
  obtain ⟨j, hj⟩ := finSumFinEquiv.surjective i
  subst i
  cases j with
  | inr j =>
    unfold appendWord transportWord
    rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, finSumFinEquiv_apply_right]
    congr 1
    exact Fin.ext (Nat.zero_add _).symm
  | inl j => exact Fin.elim0 j
omit [Fintype ι] [DecidableEq ι] in
theorem transportArray_cancel {d e : ℕ} (h : d = e) (A : (Fin d → ι) → ℝ)
    (u : Fin d → ι) :
    transportArray h A (transportWord h u) = A u := by
  subst e
  rfl
omit [DecidableEq ι] in
theorem contract_zero {p q : ℕ} (A : (Fin p → ι) → ℝ) (B : (Fin q → ι) → ℝ) :
    contract (r := 0) (transportArray (Nat.add_zero p).symm A) (transportArray (Nat.add_zero q).symm B) =
      appendTensor A B := by
  funext z
  unfold contract appendTensor
  simp only [appendWord_empty_right, transportArray_cancel]
  simp
theorem productTerm_zero {p q : ℕ} (A : (Fin p → ι) → ℝ) (B : (Fin q → ι) → ℝ) :
    productTermL2 A B 0 = chaosL2 (appendTensor A B) := by
  simp [productTermL2, wickBlockL2, slotFactor, contract_zero]
theorem chaos_zero_const (c : ℝ) (x : ι → ℝ) :
    chaos (d := 0) (fun _ : Fin 0 → ι => c) x = c := by
  have h (u : Fin 0 → ι) : multiplicity u = 0 := by
    funext i
    unfold multiplicity
    simp
  unfold chaos
  simp only [h, WickContraction.raw_zero, mul_one]
  simp
theorem chaosL2_zero_const (c : ℝ) :
    (chaosL2 (d := 0) (fun _ : Fin 0 → ι => c) : (ι → ℝ) → ℝ)
      =ᵐ[std ι] fun _ => c := by
  unfold chaosL2
  exact (memLp_chaos _).coeFn_toLp.trans (Filter.Eventually.of_forall (chaos_zero_const c))
end Green17.SymmetricChaos
end
section
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
noncomputable def symmetrize (A : (Fin d → ι) → ℝ) (u : Fin d → ι) : ℝ :=
  (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), A (u ∘ σ)
omit [Fintype ι] [DecidableEq ι] in
theorem symmetric_symmetrize (A : (Fin d → ι) → ℝ) : Symmetric (symmetrize A) := by
  intro u τ
  unfold symmetrize
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft τ)
  intro σ
  rfl
def wordPerm (σ : Equiv.Perm (Fin d)) : (Fin d → ι) ≃ (Fin d → ι) where
  toFun u := u ∘ σ
  invFun u := u ∘ σ.symm
  left_inv u := by funext i; simp
  right_inv u := by funext i; simp
omit [DecidableEq ι] in
theorem sum_wordPerm {M : Type*} [AddCommMonoid M]
    (f : (Fin d → ι) → M) (σ : Equiv.Perm (Fin d)) :
    (∑ u, f (u ∘ σ)) = ∑ u, f u :=
  Fintype.sum_equiv (wordPerm σ) _ _ (fun _ => rfl)
theorem chaos_symmetrize (A : (Fin d → ι) → ℝ) (x : ι → ℝ) :
    chaos (symmetrize A) x = chaos A x := by
  have hn : (d.factorial : ℝ) ≠ 0 := by positivity
  unfold chaos
  calc
    _ = (d.factorial : ℝ)⁻¹ * ∑ u : Fin d → ι, ∑ σ : Equiv.Perm (Fin d),
        A (u ∘ σ) * raw (multiplicity (u ∘ σ)) x := by
      simp only [symmetrize, Finset.sum_mul, Finset.mul_sum, multiplicity_comp]
      refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun σ _ => ?_))
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      have h (σ : Equiv.Perm (Fin d)) :
          (∑ u : Fin d → ι, A (u ∘ σ) * raw (multiplicity (u ∘ σ)) x) =
          ∑ u : Fin d → ι, A u * raw (multiplicity u) x :=
        sum_wordPerm (fun u => A u * raw (multiplicity u) x) σ
      simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn]
theorem chaosL2_symmetrize (A : (Fin d → ι) → ℝ) :
    chaosL2 (symmetrize A) = chaosL2 A := by
  apply MeasureTheory.Lp.ext
  unfold chaosL2
  filter_upwards [(memLp_chaos A).coeFn_toLp,(memLp_chaos (symmetrize A)).coeFn_toLp] with x hA hs
  rw [hA, hs, chaos_symmetrize]
omit [DecidableEq ι] in
theorem wordNorm_symmetrize_le (A : (Fin d → ι) → ℝ) :
    wordNorm (symmetrize A) ≤ wordNorm A := by
  have hn : 0 < (d.factorial : ℝ) := by positivity
  have hp₁ (u : Fin d → ι) : symmetrize A u ^ 2 ≤
      (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), A (u ∘ σ) ^ 2 := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (Finset.univ : Finset (Equiv.Perm (Fin d)))
      (r := fun σ => A (u ∘ σ)) (f := fun _ => (1:ℝ)) (g := fun σ => A (u ∘ σ)^2)
      (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h
    rw [symmetrize,mul_pow]
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
    have he : ((d.factorial : ℝ)⁻¹)^2 * (d.factorial : ℝ) = (d.factorial : ℝ)⁻¹ := by
      field_simp
    rw [← mul_assoc,he]
  have hp : wordNorm (symmetrize A) ^ 2 ≤ wordNorm A ^ 2 := by
    rw [wordNorm_sq, wordNorm_sq]
    calc
      _ ≤ ∑ u : Fin d → ι, (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), A (u ∘ σ) ^ 2 :=
        Finset.sum_le_sum (fun u _ => hp₁ u)
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        have h (σ : Equiv.Perm (Fin d)) :
            (∑ u : Fin d → ι, A (u ∘ σ)^2) = ∑ u : Fin d → ι, A u^2 :=
          sum_wordPerm (fun u => A u^2) σ
        simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn.ne']
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Real.sqrt_nonneg _) hp
end Green17.SymmetricChaos
end
section
open scoped BigOperators
namespace Green17.SymmetricChaos
variable {X : Type*} {P Q : X → Prop} [DecidablePred P] [DecidablePred Q]
abbrev CutPerm (P Q : X → Prop) :=
  {g : Equiv.Perm X // ∀ x, P x ↔ Q (g x)}
omit [DecidablePred P] [DecidablePred Q] in
theorem cutPerm_not (g : CutPerm P Q) : ∀ x, ¬ P x ↔ ¬ Q (g.val x) :=
  fun x => not_congr (g.property x)
def cutPermEquiv : CutPerm P Q ≃
    ({x // P x} ≃ {x // Q x}) × ({x // ¬P x} ≃ {x // ¬Q x}) where
  toFun g := (g.val.subtypeEquiv g.property, g.val.subtypeEquiv (cutPerm_not g))
  invFun ef := ⟨Equiv.subtypeCongr ef.1 ef.2, fun x => by
    by_cases hx : P x
    · have h : Q (Equiv.subtypeCongr ef.1 ef.2 x) := by
        simp only [Equiv.subtypeCongr, Equiv.trans_apply,
          Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCongr_apply, Sum.map_inl]
        exact (ef.1 ⟨x,hx⟩).property
      exact iff_of_true hx h
    · have h : ¬ Q (Equiv.subtypeCongr ef.1 ef.2 x) := by
        simp only [Equiv.subtypeCongr, Equiv.trans_apply,
          Equiv.sumCompl_symm_apply_of_neg hx, Equiv.sumCongr_apply, Sum.map_inr]
        exact (ef.2 ⟨x,hx⟩).property
      exact iff_of_false hx h⟩
  left_inv g := by
    apply Subtype.ext
    ext x
    by_cases hx : P x
    · simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos hx]
    · simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg hx]
  right_inv ef := by
    apply Prod.ext
    · ext x
      simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos x.property]
    · ext x
      simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg x.property]
theorem whole_block_factor {q r : ℕ} :
    slotFactor 0 q r * ((r.factorial : ℝ) * (q.factorial : ℝ)) / ((q+r).factorial : ℝ) =
      (r.factorial : ℝ) := by
  unfold slotFactor
  simp only [Nat.zero_add, Nat.choose_self, Nat.cast_one, one_mul]
  have hNat := Nat.add_choose_mul_factorial_mul_factorial q r
  have h : ((q+r).choose r : ℝ) * (q.factorial : ℝ) * (r.factorial : ℝ) =
      ((q+r).factorial : ℝ) := by exact_mod_cast hNat
  have hh : ((q+r).factorial : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hh, ← h]
  ring
section Standard
def suffixSlot {q r : ℕ} (x : Fin (q+r)) : Prop :=
  ∃ i : Fin r, finSumFinEquiv (Sum.inr i : Fin q ⊕ Fin r) = x
instance suffixSlot_decidable {q r : ℕ} : DecidablePred (@suffixSlot q r) := by
  unfold suffixSlot
  infer_instance
@[simp] theorem suffixSlot_inr {q r : ℕ} (i : Fin r) :
    suffixSlot (q := q) (finSumFinEquiv (Sum.inr i)) := ⟨i,rfl⟩
@[simp] theorem suffixSlot_not_inl {q r : ℕ} (i : Fin q) :
    ¬ suffixSlot (r := r) (finSumFinEquiv (Sum.inl i)) := by
  rintro ⟨j,h⟩
  exact Sum.inr_ne_inl (finSumFinEquiv.injective h)
noncomputable def suffixEquiv {q r : ℕ} :
    Fin r ≃ {x : Fin (q+r) // suffixSlot (q := q) (r := r) x} :=
  Equiv.ofBijective (fun i => ⟨finSumFinEquiv (Sum.inr i), suffixSlot_inr i⟩)
    ⟨fun _ _ h => Sum.inr.inj (finSumFinEquiv.injective (congrArg Subtype.val h)),
      fun ⟨_,i,hi⟩ => ⟨i, Subtype.ext hi⟩⟩
noncomputable def prefixEquiv {q r : ℕ} :
    Fin q ≃ {x : Fin (q+r) // ¬ suffixSlot (q := q) (r := r) x} :=
  Equiv.ofBijective (fun i => ⟨finSumFinEquiv (Sum.inl i), suffixSlot_not_inl i⟩) (by
    constructor
    · intro i j h
      exact Sum.inl.inj (finSumFinEquiv.injective (congrArg Subtype.val h))
    · intro y
      obtain ⟨j,hj⟩ := finSumFinEquiv.surjective y.val
      cases j with
      | inl j => exact ⟨j, Subtype.ext hj⟩
      | inr j => exact False.elim (y.property ⟨j,hj⟩))
theorem standardCut_card {q r : ℕ} :
    Fintype.card (CutPerm (@suffixSlot q r) (@suffixSlot q r)) = r.factorial * q.factorial := by
  let p := @suffixSlot q r
  calc
    _ = Fintype.card (Equiv.Perm {x // p x} × Equiv.Perm {x // ¬ p x}) :=
      Fintype.card_congr (cutPermEquiv (P := p) (Q := p))
    _ = _ := by
      rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm]
      have hh := Fintype.card_congr (suffixEquiv (q := q) (r := r))
      have hk := Fintype.card_congr (prefixEquiv (q := q) (r := r))
      simp only [Fintype.card_fin] at hh hk
      change _ = r.factorial * q.factorial
      have h₁ : Fintype.card {x // p x} = r := hh.symm
      have h₂ : Fintype.card {x // ¬ p x} = q := hk.symm
      rw [h₁,h₂]
end Standard
section Whole
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def splitPerm {q r : ℕ} (σ : Equiv.Perm (Fin q)) (τ : Equiv.Perm (Fin r)) :
    Equiv.Perm (Fin (q+r)) :=
  Equiv.permCongr finSumFinEquiv (Equiv.sumCongr σ τ)
theorem splitPerm_suffix_iff {q r : ℕ} (σ : Equiv.Perm (Fin q)) (τ : Equiv.Perm (Fin r))
    (x : Fin (q+r)) : suffixSlot (q := q) (r := r) x ↔ suffixSlot (q := q) (r := r) (splitPerm σ τ x) := by
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective x
  cases j <;> simp only [splitPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, suffixSlot_not_inl, suffixSlot_inr]
theorem splitPerm_injective {q r : ℕ} :
    Function.Injective (fun στ : Equiv.Perm (Fin q) × Equiv.Perm (Fin r) => splitPerm στ.1 στ.2) := by
  intro a b h
  apply Prod.ext
  · apply Equiv.ext
    intro i
    have hi := congrArg (fun σ : Equiv.Perm (Fin (q+r)) =>
      σ (finSumFinEquiv (Sum.inl i))) h
    simp only [splitPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      Equiv.sumCongr_apply, Sum.map_inl] at hi
    exact Sum.inl.inj (finSumFinEquiv.injective hi)
  · apply Equiv.ext
    intro i
    have hi := congrArg (fun σ : Equiv.Perm (Fin (q+r)) =>
      σ (finSumFinEquiv (Sum.inr i))) h
    simp only [splitPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      Equiv.sumCongr_apply, Sum.map_inr] at hi
    exact Sum.inr.inj (finSumFinEquiv.injective hi)
noncomputable def standardCutPermEquiv {q r : ℕ} :
    Equiv.Perm (Fin q) × Equiv.Perm (Fin r) ≃ CutPerm (@suffixSlot q r) (@suffixSlot q r) :=
  Equiv.ofBijective (fun στ => ⟨splitPerm στ.1 στ.2, splitPerm_suffix_iff στ.1 στ.2⟩) (by
    have hi : Function.Injective (fun στ : Equiv.Perm (Fin q) × Equiv.Perm (Fin r) =>
        (⟨splitPerm στ.1 στ.2, splitPerm_suffix_iff στ.1 στ.2⟩ :
          CutPerm (@suffixSlot q r) (@suffixSlot q r))) :=
      fun _ _ h => splitPerm_injective (congrArg Subtype.val h)
    refine ⟨hi, (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, ?_⟩ |>.2⟩
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_fin, standardCut_card, mul_comm])
omit [Fintype ι] [DecidableEq ι] in
theorem appendWord_splitPerm {q r : ℕ} (v : Fin q → ι) (w : Fin r → ι)
    (σ : Equiv.Perm (Fin q)) (τ : Equiv.Perm (Fin r)) :
    appendWord v w ∘ splitPerm σ τ = appendWord (v ∘ σ) (w ∘ τ) := by
  funext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  cases j <;> simp [splitPerm, appendWord, Equiv.permCongr_apply]
omit [Fintype ι] [DecidableEq ι] in
theorem appendTensor_appendWord {q r : ℕ}
    (B : (Fin q → ι) → ℝ) (C : (Fin r → ι) → ℝ) (v : Fin q → ι) (w : Fin r → ι) :
    appendTensor B C (appendWord v w) = B v * C w := by
  unfold appendTensor
  have h : appendWordEquiv (v,w) = appendWord v w := rfl
  rw [← h, Equiv.symm_apply_apply]
omit [DecidableEq ι] in
theorem full_inner_permuted {r : ℕ} {A : (Fin r → ι) → ℝ} (hA : Symmetric A)
    (C : (Fin r → ι) → ℝ) (τ : Equiv.Perm (Fin r)) :
    (∑ w, A w * C (w ∘ τ)) = ∑ w, A w * C w := by
  trans ∑ w, A (w ∘ τ) * C (w ∘ τ)
  · exact Finset.sum_congr rfl (fun w _ => by rw [hA w τ])
  · exact sum_wordPerm (fun w => A w * C w) τ
theorem chaos_precompose_perm {q : ℕ} (B : (Fin q → ι) → ℝ) (σ : Equiv.Perm (Fin q))
    (x : ι → ℝ) :
    chaos (fun v => B (v ∘ σ)) x = chaos B x := by
  unfold chaos
  trans ∑ v, B (v ∘ σ) * raw (multiplicity (v ∘ σ)) x
  · exact Finset.sum_congr rfl (fun v _ => by rw [multiplicity_comp])
  · exact sum_wordPerm (fun v => B v * raw (multiplicity v) x) σ
noncomputable def designatedWholeTerm {q r : ℕ}
    (A : (Fin r → ι) → ℝ) (B : (Fin q → ι) → ℝ) (C : (Fin r → ι) → ℝ)
    (σ : Equiv.Perm (Fin q)) (τ : Equiv.Perm (Fin r)) (x : ι → ℝ) : ℝ :=
  chaos (fun v => ∑ w, A w * appendTensor B C (appendWord v w ∘ splitPerm σ τ)) x
theorem designatedWholeTerm_eq {q r : ℕ}
    {A : (Fin r → ι) → ℝ} (hA : Symmetric A) (B : (Fin q → ι) → ℝ) (C : (Fin r → ι) → ℝ)
    (σ : Equiv.Perm (Fin q)) (τ : Equiv.Perm (Fin r)) (x : ι → ℝ) :
    designatedWholeTerm A B C σ τ x = (∑ w, A w * C w) * chaos B x := by
  have ht (v : Fin q → ι) :
      (∑ w, A w * appendTensor B C (appendWord v w ∘ splitPerm σ τ)) =
        B (v ∘ σ) * ∑ w, A w * C w := by
    simp_rw [appendWord_splitPerm,appendTensor_appendWord]
    rw [← full_inner_permuted hA C τ, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  unfold designatedWholeTerm
  simp_rw [ht]
  rw [← chaos_precompose_perm B σ x]
  unfold chaos
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)
theorem designated_whole_block_contribution {q r : ℕ}
    {A : (Fin r → ι) → ℝ} (hA : Symmetric A) (B : (Fin q → ι) → ℝ) (C : (Fin r → ι) → ℝ)
    (x : ι → ℝ) :
    slotFactor 0 q r *
      (∑ σ : Equiv.Perm (Fin q), ∑ τ : Equiv.Perm (Fin r), designatedWholeTerm A B C σ τ x) /
        ((q+r).factorial : ℝ) =
      ((r.factorial : ℝ) * ∑ w, A w * C w) * chaos B x := by
  simp_rw [designatedWholeTerm_eq hA B C]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hf := whole_block_factor (q := q) (r := r)
  calc
    _ = (slotFactor 0 q r * ((r.factorial : ℝ) * (q.factorial : ℝ)) / ((q+r).factorial : ℝ)) *
         ((∑ w, A w * C w) * chaos B x) := by ring
    _ = _ := by rw [hf]; ring
theorem designated_whole_block_actual_cut {q r : ℕ}
    {A : (Fin r → ι) → ℝ} (hA : Symmetric A) (B : (Fin q → ι) → ℝ) (C : (Fin r → ι) → ℝ)
    (x : ι → ℝ) :
    slotFactor 0 q r *
      (∑ σ : CutPerm (@suffixSlot q r) (@suffixSlot q r),
        chaos (fun v => ∑ w, A w * appendTensor B C (appendWord v w ∘ σ.val)) x) /
        ((q+r).factorial : ℝ) =
      ((r.factorial : ℝ) * ∑ w, A w * C w) * chaos B x := by
  rw [← designated_whole_block_contribution hA B C x, ← Fintype.sum_prod_type']
  congr 2
  apply Fintype.sum_equiv (standardCutPermEquiv (q := q) (r := r)).symm
  intro σ
  obtain ⟨⟨π,τ⟩,rfl⟩ := (standardCutPermEquiv (q := q) (r := r)).surjective σ
  rw [Equiv.symm_apply_apply]
  rfl
def relocatedCutEquiv {q r : ℕ} (π : Equiv.Perm (Fin (q+r))) :
    CutPerm (@suffixSlot q r) (@suffixSlot q r) ≃
      CutPerm (fun i => suffixSlot (q := q) (r := r) (π i)) (@suffixSlot q r) where
  toFun g := ⟨g.val * π, fun i => g.property (π i)⟩
  invFun g := ⟨g.val * π.symm, by
    intro i
    simpa only [Equiv.apply_symm_apply, Equiv.Perm.mul_apply] using g.property (π.symm i)⟩
  left_inv g := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    simp [Equiv.Perm.mul_apply]
  right_inv g := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    simp [Equiv.Perm.mul_apply]
theorem relocated_whole_block_actual_cut {q r : ℕ}
    {A : (Fin r → ι) → ℝ} (hA : Symmetric A) (B : (Fin q → ι) → ℝ) (C : (Fin r → ι) → ℝ)
    (T : (Fin (q+r) → ι) → ℝ) (π : Equiv.Perm (Fin (q+r)))
    (hT : ∀ v, T (v ∘ π) = appendTensor B C v) (x : ι → ℝ) :
    slotFactor 0 q r *
      (∑ σ : CutPerm (fun i => suffixSlot (q := q) (r := r) (π i)) (@suffixSlot q r),
        chaos (fun v => ∑ w, A w * T (appendWord v w ∘ σ.val)) x) /
        ((q+r).factorial : ℝ) =
      ((r.factorial : ℝ) * ∑ w, A w * C w) * chaos B x := by
  rw [← designated_whole_block_actual_cut hA B C x]
  congr 2
  apply Fintype.sum_equiv (relocatedCutEquiv π).symm
  intro σ
  obtain ⟨τ,rfl⟩ := (relocatedCutEquiv π).surjective σ
  rw [Equiv.symm_apply_apply]
  have h (v : Fin q → ι) (w : Fin r → ι) :
      T (appendWord v w ∘ (relocatedCutEquiv π τ).val) =
      appendTensor B C (appendWord v w ∘ τ.val) := by
    change T ((appendWord v w ∘ τ.val) ∘ π) = _
    exact hT _
  simp_rw [h]
end Whole
end Green17.SymmetricChaos
end
section
open Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator
namespace Green17.Flattening
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
theorem sum_mulVec_sq_le [DecidableEq J] (A : Matrix I J ℝ) (x : J → ℝ) :
    (∑ i, (A *ᵥ x) i ^ 2) ≤ ‖A‖^2 * ∑ j, x j ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec (toLp 2 x)) 2
  change ‖toLp 2 (A *ᵥ x)‖ ^ 2 ≤ (‖A‖ * ‖toLp 2 x‖)^2 at h
  rw [mul_pow] at h
  simpa only [PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using h
end Green17.Flattening
end
section
open MeasureTheory Filter Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι] in
theorem transportArray_apply_word {d e : ℕ} (h : d = e) (T : (Fin d → ι) → ℝ)
    (v : Fin e → ι) : transportArray h T v = T (transportWord h.symm v) := by
  subst e
  rfl
theorem chaos_transport {d e : ℕ} (h : d = e) (T : (Fin d → ι) → ℝ) (x : ι → ℝ) :
    chaos (transportArray h T) x = chaos T x := by subst e; rfl
noncomputable def fullFixed {q r : ℕ}
    (A : (Fin r → ι) → ℝ) (T : (Fin (q+r) → ι) → ℝ) (σ : Equiv.Perm (Fin (q+r)))
    (v : Fin q → ι) : ℝ :=
  ∑ w : Fin r → ι, A w * T (appendWord v w ∘ σ)
noncomputable def fullUnpermuted {q r : ℕ}
    (A : (Fin r → ι) → ℝ) (T : (Fin (q+r) → ι) → ℝ) (v : Fin q → ι) : ℝ :=
  ∑ w : Fin r → ι, A w * T (appendWord v w)
omit [DecidableEq ι] in
theorem contract_full_left {q r : ℕ}
    (A : (Fin r → ι) → ℝ) (T : (Fin (q+r) → ι) → ℝ) :
    contract (p := 0) (q := q) (r := r) (transportArray (Nat.zero_add r).symm A) T =
      transportArray (Nat.zero_add q).symm (fullUnpermuted A T) := by
  funext z
  unfold contract fullUnpermuted
  rw [transportArray_apply_word]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [appendWord_empty_left, transportArray_cancel]
  have hz : ((appendWordEquiv (ι := ι) (d := 0) (e := q)).symm z).2 =
      transportWord (Nat.zero_add q) z := by
    funext i
    change z (finSumFinEquiv (Sum.inr i)) = z (Fin.cast (Nat.zero_add q).symm i)
    rw [finSumFinEquiv_apply_right]
    congr 1
    exact Fin.ext (Nat.zero_add _)
  rw [hz]
omit [DecidableEq ι] in
theorem fullUnpermuted_symmetrize {q r : ℕ}
    (A : (Fin r → ι) → ℝ) (T : (Fin (q+r) → ι) → ℝ) (v : Fin q → ι) :
    fullUnpermuted A (symmetrize T) v =
      ((q+r).factorial : ℝ)⁻¹ * ∑ σ, fullFixed A T σ v := by
  unfold fullUnpermuted fullFixed symmetrize
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun σ _ => ?_))
  ring
theorem chaos_fullUnpermuted_symmetrize {q r : ℕ}
    (A : (Fin r → ι) → ℝ) (T : (Fin (q+r) → ι) → ℝ) (x : ι → ℝ) :
    chaos (fullUnpermuted A (symmetrize T)) x =
      ((q+r).factorial : ℝ)⁻¹ * ∑ σ, chaos (fullFixed A T σ) x := by
  unfold chaos
  simp_rw [fullUnpermuted_symmetrize]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun v _ => ?_))
  ring
def fullLeftOrder (q r : ℕ) : Fin (min r (q+r)+1) :=
  ⟨r, Nat.lt_succ_iff.mpr (le_min le_rfl (Nat.le_add_left ..))⟩
theorem blockAt_fullLeft_symmetrize {q r : ℕ}
    {A : (Fin r → ι) → ℝ} (hA : Symmetric A) (T : (Fin (q+r) → ι) → ℝ) (x : ι → ℝ) :
    blockAt A (symmetrize T) x (fullLeftOrder q r) =
      slotFactor 0 q r * (∑ σ, chaos (fullFixed A T σ) x) / ((q+r).factorial : ℝ) := by
  rw [blockAt_eq_contract (p := 0) (q := q) (fullLeftOrder q r)
    (Nat.zero_add r).symm rfl hA (symmetric_symmetrize T)]
  change slotFactor 0 q r * chaos (contract (transportArray (Nat.zero_add r).symm A)
    (symmetrize T)) x = _
  rw [contract_full_left, chaos_transport, chaos_fullUnpermuted_symmetrize]
  rw [div_eq_mul_inv]
  ring
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology
namespace Green17.SymmetricChaos
open HermiteProduct
private theorem sum_filter_partition {X J V : Type*} [Fintype X] [Fintype J] [DecidableEq X]
    [AddCommMonoid V] (p : J → X → Prop) [∀ j, DecidablePred (p j)]
    [DecidablePred (fun x => ∃ j, p j x)]
    (hdis : ∀ {i j : J}, i ≠ j → ∀ x, ¬ (p i x ∧ p j x))
    (f : X → V) :
    (∑ x, f x) = (∑ x ∈ Finset.univ.filter (fun x => ¬ ∃ j, p j x), f x) +
      ∑ j, ∑ x : {x // p j x}, f x.val := by
  let S (j : J) := Finset.univ.filter (p j)
  have hS : (Finset.univ.filter (fun x => ∃ j, p j x)) = Finset.univ.biUnion S := by
    ext x
    simp [S]
  have hD : (↑(Finset.univ : Finset J) : Set J).PairwiseDisjoint S := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun x hi hj =>
      hdis hij x ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun x => ∃ j, p j x), hS, Finset.sum_biUnion hD]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simpa only [S, Finset.subtype_univ] using
    (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := p j) f).symm
abbrev WholeCut {q r : ℕ} (π : Equiv.Perm (Fin (q+r))) (σ : Equiv.Perm (Fin (q+r))) :=
  ∀ i, suffixSlot (q := q) (r := r) (π i) ↔ suffixSlot (q := q) (r := r) (σ i)
instance wholeCutDecidable {q r : ℕ} (π : Equiv.Perm (Fin (q+r))) : DecidablePred (WholeCut π) := by
  intro σ
  change Decidable (∀ i, suffixSlot (π i) ↔ suffixSlot (σ i))
  infer_instance
def unmatchedPerms {J : Type*} [Fintype J] {q r : ℕ}
    (π : J → Equiv.Perm (Fin (q+r))) : Finset (Equiv.Perm (Fin (q+r))) :=
  Finset.univ.filter (fun σ => ¬ ∃ j, WholeCut (π j) σ)
theorem blockAt_fullLeft_decompose {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] {q r : ℕ}
    {A : (Fin r → ι) → ℝ} (hA : Symmetric A) (T : (Fin (q+r) → ι) → ℝ)
    (π : J → Equiv.Perm (Fin (q+r))) (B : J → (Fin q → ι) → ℝ) (C : J → (Fin r → ι) → ℝ)
    (hdis : ∀ {i j : J}, i ≠ j → ∀ σ, ¬ (WholeCut (π i) σ ∧ WholeCut (π j) σ))
    (hT : ∀ j v, T (v ∘ π j) = appendTensor (B j) (C j) v) (x : ι → ℝ) :
    blockAt A (symmetrize T) x (fullLeftOrder q r) =
      (slotFactor 0 q r / ((q+r).factorial : ℝ)) *
        (∑ σ ∈ unmatchedPerms π, chaos (fullFixed A T σ) x) +
        (∑ j, ((r.factorial : ℝ) * ∑ w, A w * C j w) * chaos (B j) x) := by
  rw [blockAt_fullLeft_symmetrize hA,
    sum_filter_partition (fun j => WholeCut (π j)) hdis (fun σ => chaos (fullFixed A T σ) x)]
  change slotFactor 0 q r * ((∑ σ ∈ unmatchedPerms π, chaos (fullFixed A T σ) x) +
      ∑ j, ∑ σ : CutPerm (fun i => suffixSlot (q := q) (r := r) (π j i)) (@suffixSlot q r),
        chaos (fullFixed A T σ.val) x) / ((q+r).factorial : ℝ) = _
  have h (j : J) :
      (slotFactor 0 q r / ((q+r).factorial : ℝ)) *
        (∑ σ : CutPerm (fun i => suffixSlot (q := q) (r := r) (π j i)) (@suffixSlot q r),
          chaos (fullFixed A T σ.val) x) =
        ((r.factorial : ℝ) * ∑ w, A w * C j w) * chaos (B j) x := by
    rw [div_mul_eq_mul_div]
    exact relocated_whole_block_actual_cut hA (B j) (C j) T (π j) (hT j) x
  calc
    _ = (slotFactor 0 q r / ((q+r).factorial : ℝ)) *
        (∑ σ ∈ unmatchedPerms π, chaos (fullFixed A T σ) x) +
        ∑ j, (slotFactor 0 q r / ((q+r).factorial : ℝ)) *
          (∑ σ : CutPerm (fun i => suffixSlot (q := q) (r := r) (π j i)) (@suffixSlot q r),
            chaos (fullFixed A T σ.val) x) := by rw [← Finset.mul_sum]; ring
    _ = _ := by simp_rw [h]
noncomputable def unmatchedContributionL2 {ι J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] {q r : ℕ}
    (A : (Fin r → ι) → ℝ) (T : (Fin (q+r) → ι) → ℝ) (π : J → Equiv.Perm (Fin (q+r))) :
    (ι → ℝ) →₂[std ι] ℝ :=
  (slotFactor 0 q r / ((q+r).factorial : ℝ)) •
    ∑ σ ∈ unmatchedPerms π, chaosL2 (fullFixed A T σ)
noncomputable def wholeContributionL2 {ι J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] {q r : ℕ} (A : (Fin r → ι) → ℝ)
    (B : J → (Fin q → ι) → ℝ) (C : J → (Fin r → ι) → ℝ) :
    (ι → ℝ) →₂[std ι] ℝ :=
  ∑ j, ((r.factorial : ℝ) * ∑ w, A w * C j w) • chaosL2 (B j)
private theorem chaosL2_ae {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (A : (Fin d → ι) → ℝ) : (chaosL2 A : (ι → ℝ) → ℝ) =ᵐ[std ι] chaos A :=
  (memLp_chaos A).coeFn_toLp
theorem productTerm_fullLeft_decompose {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] {q r : ℕ}
    {A : (Fin r → ι) → ℝ} (hA : Symmetric A) (T : (Fin (q+r) → ι) → ℝ)
    (π : J → Equiv.Perm (Fin (q+r))) (B : J → (Fin q → ι) → ℝ) (C : J → (Fin r → ι) → ℝ)
    (hdis : ∀ {i j : J}, i ≠ j → ∀ σ, ¬ (WholeCut (π i) σ ∧ WholeCut (π j) σ))
    (hT : ∀ j v, T (v ∘ π j) = appendTensor (B j) (C j) v) :
    productTermL2 A (symmetrize T) (fullLeftOrder q r) =
      unmatchedContributionL2 A T π + wholeContributionL2 A B C := by
  apply Lp.ext
  refine (productTermL2_ae hA (symmetric_symmetrize T) (fullLeftOrder q r)).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
  unfold unmatchedContributionL2 wholeContributionL2
  have h₁ := (Lp.coeFn_smul (slotFactor 0 q r / ((q+r).factorial : ℝ))
      (∑ σ ∈ unmatchedPerms π, chaosL2 (fullFixed A T σ))).trans
    (((Lp.coeFn_finsetSum _ _).trans
      (eventuallyEq_sum (fun σ _ => chaosL2_ae (fullFixed A T σ)))).const_smul _)
  have h₂ := (Lp.coeFn_finsetSum Finset.univ (fun j =>
    ((r.factorial : ℝ) * ∑ w, A w * C j w) • chaosL2 (B j))).trans
    (eventuallyEq_sum (fun j _ => (Lp.coeFn_smul _ _).trans ((chaosL2_ae (B j)).const_smul _)))
  filter_upwards [h₁,h₂] with x hx₁ hx₂
  rw [Pi.add_apply,hx₁,hx₂,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact blockAt_fullLeft_decompose hA T π B C hdis hT x
theorem chaos_appendTensor_symmetrize_right {ι : Type*} [Fintype ι] [DecidableEq ι] {d e : ℕ}
    (A : (Fin d → ι) → ℝ) (T : (Fin e → ι) → ℝ) (x : ι → ℝ) :
    chaos (appendTensor A (symmetrize T)) x = chaos (appendTensor A T) x := by
  have ht (z : Fin (d+e) → ι) :
      appendTensor A (symmetrize T) z = (e.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin e),
        appendTensor A T (z ∘ splitPerm (Equiv.refl _) σ) := by
    obtain ⟨⟨u,v⟩,rfl⟩ := (appendWordEquiv (ι := ι) (d := d) (e := e)).surjective z
    change appendTensor A (symmetrize T) (appendWord u v) =
      (e.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin e),
        appendTensor A T (appendWord u v ∘ splitPerm (Equiv.refl _) σ)
    simp_rw [appendWord_splitPerm,appendTensor_appendWord]
    have hu : u ∘ (Equiv.refl (Fin d) : Equiv.Perm (Fin d)) = u := rfl
    simp only [symmetrize, Finset.mul_sum, hu]
    exact Finset.sum_congr rfl (fun σ _ => by ring)
  unfold chaos
  simp_rw [ht, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h₀ : (e.factorial : ℝ) ≠ 0 := by positivity
  have hs (σ : Equiv.Perm (Fin e)) :
      (∑ z : Fin (d+e) → ι,
        (e.factorial : ℝ)⁻¹ * appendTensor A T (z ∘ splitPerm (Equiv.refl _) σ) * raw (multiplicity z) x) =
        (e.factorial : ℝ)⁻¹ * ∑ z : Fin (d+e) → ι, appendTensor A T z * raw (multiplicity z) x := by
    rw [Finset.mul_sum]
    have h := chaos_precompose_perm (appendTensor A T) (splitPerm (Equiv.refl _) σ) x
    unfold chaos at h
    calc
      _ = (e.factorial : ℝ)⁻¹ *
          ∑ z : Fin (d+e) → ι, appendTensor A T (z ∘ splitPerm (Equiv.refl _) σ) * raw (multiplicity z) x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [h, Finset.mul_sum]
  simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_inv_cancel_left₀ h₀]
theorem chaosL2_appendTensor_symmetrize_right {ι : Type*} [Fintype ι] [DecidableEq ι] {d e : ℕ}
    (A : (Fin d → ι) → ℝ) (T : (Fin e → ι) → ℝ) :
    chaosL2 (appendTensor A (symmetrize T)) = chaosL2 (appendTensor A T) := by
  apply Lp.ext
  have hp : chaos (appendTensor A (symmetrize T)) =ᵐ[std ι] chaos (appendTensor A T) :=
    Filter.Eventually.of_forall (chaos_appendTensor_symmetrize_right A T)
  exact (chaosL2_ae _).trans (hp.trans (chaosL2_ae _).symm)
theorem tendsto_primitive_mul_labeled_top_of_unmatched {S J : Type*} [Fintype J]
    {l : Filter S} {ι : S → Type*} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
    {q d : ℕ} (hd : 0 < d)
    {A : (s : S) → (Fin d → ι s) → ℝ} {T : (s : S) → (Fin (q+d) → ι s) → ℝ}
    (hA : ∀ s, Symmetric (A s)) {CA CT : ℝ}
    (ha : ∀ᶠ s in l, wordNorm (A s) ≤ CA) (ht : ∀ᶠ s in l, wordNorm (T s) ≤ CT)
    (π : J → Equiv.Perm (Fin (q+d)))
    (B : (s : S) → J → (Fin q → ι s) → ℝ) (C : (s : S) → J → (Fin d → ι s) → ℝ)
    (hdis : ∀ {i j : J}, i ≠ j → ∀ σ, ¬ (WholeCut (π i) σ ∧ WholeCut (π j) σ))
    (hT : ∀ s j v, T s (v ∘ π j) = appendTensor (B s j) (C s j) v)
    (hopProper : ∀ r : Fin (min d (q+d)+1), 0 < r.val → r.val < d →
      Tendsto (fun s => ‖flatten (transportArray (leftSize r) (A s))‖) l (𝓝 0))
    (hopPartial : ∀ σ ∈ unmatchedPerms π,
      Tendsto (fun s => ‖chaosL2 (fullFixed (A s) (T s) σ)‖) l (𝓝 0)) :
    Tendsto (fun s => ‖(∑ r, productTermL2 (A s) (symmetrize (T s)) r) -
      (chaosL2 (appendTensor (A s) (T s)) + wholeContributionL2 (A s) (B s) (C s))‖)
      l (𝓝 0) := by
  have htop (s : S) : chaosL2 (appendTensor (A s) (symmetrize (T s))) =
      chaosL2 (appendTensor (A s) (T s)) := chaosL2_appendTensor_symmetrize_right _ _
  simp_rw [← htop]
  let E : Finset (Fin (min d (q+d)+1)) := {0, fullLeftOrder q d}
  let P : Finset (Fin (min d (q+d)+1)) := Finset.univ \ E
  have hP : ∀ r ∈ P, (0 < r.val) ∧ (r.val < d) := by
    intro r hr
    have he := (Finset.mem_sdiff.mp hr).2
    have hr0 : r ≠ 0 := fun h => he (by simp [E,h])
    have hrd : r ≠ fullLeftOrder q d := fun h => he (by simp [E,h])
    have hr0' : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
    have hrd' : r.val ≠ d := fun h => hrd (Fin.ext h)
    have hlt := (Nat.lt_succ_iff.mp r.isLt).trans (min_le_left d (q+d))
    omega
  have hsym : ∀ᶠ s in l, wordNorm (symmetrize (T s)) ≤ CT :=
    ht.mono fun s hs => (wordNorm_symmetrize_le _).trans hs
  have hn := tendsto_product_minus_survivors (A := A) (B := fun s => symmetrize (T s)) ha hsym P
    (fun r hr => Or.inl (hopProper r (hP r hr).1 (hP r hr).2))
  have hE : Finset.univ \ P = E := by ext r; simp [P]
  have hne : (0 : Fin (min d (q+d)+1)) ≠ fullLeftOrder q d := by
    intro h
    have H : 0 = d := congrArg Fin.val h
    omega
  have hEnd (s : S) : (∑ r ∈ Finset.univ \ P, productTermL2 (A s) (symmetrize (T s)) r) =
      chaosL2 (appendTensor (A s) (symmetrize (T s))) +
        productTermL2 (A s) (symmetrize (T s)) (fullLeftOrder q d) := by
    rw [hE]
    change (∑ r ∈ ({0,fullLeftOrder q d} : Finset (Fin (min d (q+d)+1))),
      productTermL2 (A s) (symmetrize (T s)) r) = _
    have hnm : (0 : Fin (min d (q+d)+1)) ∉ ({fullLeftOrder q d} : Finset (Fin (min d (q+d)+1))) := by
      simpa only [Finset.mem_singleton] using hne
    rw [Finset.sum_insert hnm, Finset.sum_singleton, productTerm_zero]
  simp_rw [hEnd] at hn
  have hu : Tendsto (fun s => ‖unmatchedContributionL2 (A s) (T s) π‖) l (𝓝 0) := by
    simp only [unmatchedContributionL2, norm_smul]
    have hsum : Tendsto (fun s => ∑ σ ∈ unmatchedPerms π, ‖chaosL2 (fullFixed (A s) (T s) σ)‖)
        l (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum (unmatchedPerms π) hopPartial
    have h := squeeze_zero' (Filter.Eventually.of_forall fun s => norm_nonneg
      (∑ σ ∈ unmatchedPerms π, chaosL2 (fullFixed (A s) (T s) σ)))
      (Filter.Eventually.of_forall fun s => norm_sum_le (unmatchedPerms π)
        (fun σ => chaosL2 (fullFixed (A s) (T s) σ))) hsum
    simpa only [mul_zero] using h.const_mul ‖(slotFactor 0 q d / ((q+d).factorial : ℝ))‖
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [zero_add] using hn.add hu)
  exact Filter.Eventually.of_forall (fun s => by
    have he := productTerm_fullLeft_decompose (hA s) (T s) π (B s) (C s) hdis (hT s)
    have he' : (∑ r, productTermL2 (A s) (symmetrize (T s)) r) -
        (chaosL2 (appendTensor (A s) (symmetrize (T s))) + wholeContributionL2 (A s) (B s) (C s)) =
        ((∑ r, productTermL2 (A s) (symmetrize (T s)) r) -
          (chaosL2 (appendTensor (A s) (symmetrize (T s))) +
            productTermL2 (A s) (symmetrize (T s)) (fullLeftOrder q d))) +
        unmatchedContributionL2 (A s) (T s) π := by rw [he]; abel
    rw [he']
    exact norm_add_le _ _)
end Green17.SymmetricChaos
end
section
open MeasureTheory Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace
namespace Green17.Flattening
theorem opNorm_le_hsNorm {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) : ‖A‖ ≤ hsNorm A := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (hsNorm_nonneg A) (fun x => ?_)
  obtain ⟨u,rfl⟩ := (WithLp.equiv 2 (J → ℝ)).symm.surjective x
  change ‖toLp 2 (A *ᵥ u)‖ ≤ hsNorm A * ‖toLp 2 u‖
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
    (mul_nonneg (hsNorm_nonneg _) (norm_nonneg _))
  rw [mul_pow, hsNorm_sq]
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ =>
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) u)
end Green17.Flattening
namespace Green17.SymmetricChaos
open HermiteProduct Green17.Flattening
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem wordNorm_le_norm_chaosL2 {d : ℕ} {A : (Fin d → ι) → ℝ} (hA : Symmetric A) :
    wordNorm A ≤ ‖chaosL2 A‖ := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (norm_nonneg _)
  rw [norm_chaosL2_sq, integral_chaos_mul_symmetric hA hA, wordNorm_sq]
  simp_rw [← pow_two]
  have h : (1 : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  exact le_mul_of_one_le_left (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) h
noncomputable def multiplicationConstant (d e : ℕ) : ℝ :=
  ∑ r : Fin (min d e+1), ‖slotFactor (d-r.val) (e-r.val) r.val‖ *
    Real.sqrt ((((d-r.val)+(e-r.val)).factorial : ℕ) : ℝ)
theorem norm_productTermL2_le {d e : ℕ} (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ)
    (r : Fin (min d e+1)) :
    ‖productTermL2 A B r‖ ≤
      (‖slotFactor (d-r.val) (e-r.val) r.val‖ *
        Real.sqrt (((d-r.val)+(e-r.val)).factorial : ℝ)) * (wordNorm A * wordNorm B) := by
  let a := transportArray (leftSize r) A
  let b := transportArray (rightSize r) B
  change ‖wickBlockL2 a b‖ ≤ _
  rw [wickBlockL2, norm_smul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_chaos_contract_le a b).trans ?_) (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have h := mul_le_mul_of_nonneg_right (opNorm_le_hsNorm (flatten a)) (hsNorm_nonneg (flatten b))
  simpa only [hsNorm_flatten, a, b, wordNorm_transport] using h
theorem norm_chaos_mul_le {d e : ℕ}
    {A : (Fin d → ι) → ℝ} {B : (Fin e → ι) → ℝ} (hA : Symmetric A) (hB : Symmetric B) :
    ‖∑ r, productTermL2 A B r‖ ≤ multiplicationConstant d e * (‖chaosL2 A‖ * ‖chaosL2 B‖) := by
  apply (norm_sum_le _ _).trans
  unfold multiplicationConstant
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro r _
  apply (norm_productTermL2_le A B r).trans
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (wordNorm_le_norm_chaosL2 hA) (wordNorm_le_norm_chaosL2 hB)
      (Real.sqrt_nonneg _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
theorem inner_chaosL2_ne {d e : ℕ} (h : d ≠ e) (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) :
    ⟪chaosL2 A, chaosL2 B⟫ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  refine (integral_congr_ae ?_).trans (integral_chaos_mul_different_degrees h A B)
  filter_upwards [(memLp_chaos A).coeFn_toLp,(memLp_chaos B).coeFn_toLp] with x hA hB
  rw [chaosL2, chaosL2, hA, hB]
  exact mul_comm _ _
noncomputable def gradedChaos {D : ℕ} (A : (i : Fin D) → (Fin i.val → ι) → ℝ) :
    (ι → ℝ) →₂[std ι] ℝ := ∑ i, chaosL2 (A i)
theorem norm_graded_term_le {D : ℕ}
    (A : (i : Fin D) → (Fin i.val → ι) → ℝ) (i : Fin D) :
    ‖chaosL2 (A i)‖ ≤ ‖gradedChaos A‖ := by
  have hnorm : ‖gradedChaos A‖ ^ 2 = ∑ j, ‖chaosL2 (A j)‖ ^ 2 := by
    unfold gradedChaos
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [inner_sum, Finset.sum_eq_single j, real_inner_self_eq_norm_sq]
    · intro k _ hk
      exact inner_chaosL2_ne (fun h => hk (Fin.ext h.symm)) _ _
    · simp
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (norm_nonneg _)
  rw [hnorm]
  exact Finset.single_le_sum (f := fun j => ‖chaosL2 (A j)‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
noncomputable def gradedProduct {D E : ℕ}
    (A : (i : Fin D) → (Fin i.val → ι) → ℝ)
    (B : (j : Fin E) → (Fin j.val → ι) → ℝ) : (ι → ℝ) →₂[std ι] ℝ :=
  ∑ i, ∑ j, ∑ r, productTermL2 (A i) (B j) r
theorem gradedProduct_ae {D E : ℕ} {A : (i : Fin D) → (Fin i.val → ι) → ℝ}
    {B : (j : Fin E) → (Fin j.val → ι) → ℝ}
    (ha : ∀ i, Symmetric (A i)) (hb : ∀ j, Symmetric (B j)) :
    (gradedProduct A B : (ι → ℝ) → ℝ) =ᵐ[std ι]
      fun x => (∑ i, chaos (A i) x) * ∑ j, chaos (B j) x := by
  unfold gradedProduct
  refine (Lp.coeFn_finsetSum _ _).trans ((eventuallyEq_sum (fun i _ =>
    (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum (fun j _ => productL2_ae (ha i) (hb j))))).trans ?_)
  exact Filter.Eventually.of_forall (fun x => by
    simp only [Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm)
theorem norm_gradedProduct_le {D E : ℕ} {A : (i : Fin D) → (Fin i.val → ι) → ℝ}
    {B : (j : Fin E) → (Fin j.val → ι) → ℝ}
    (ha : ∀ i, Symmetric (A i)) (hb : ∀ j, Symmetric (B j)) :
    ‖gradedProduct A B‖ ≤ (∑ i : Fin D, ∑ j : Fin E, multiplicationConstant i.val j.val) *
      (‖gradedChaos A‖ * ‖gradedChaos B‖) := by
  unfold gradedProduct
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => (norm_sum_le _ _).trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun j _ => (norm_chaos_mul_le (ha i) (hb j)).trans ?_)
  apply mul_le_mul_of_nonneg_left
  · exact mul_le_mul (norm_graded_term_le A i) (norm_graded_term_le B j)
      (norm_nonneg _) (norm_nonneg _)
  · unfold multiplicationConstant
    exact Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator Topology
namespace Green17.Flattening
theorem opNorm_le_of_sq_bound {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x : J → ℝ, (∑ i, (A *ᵥ x) i ^ 2) ≤ C^2 * ∑ j, x j ^ 2) :
    ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc (fun x => ?_)
  obtain ⟨u,rfl⟩ := (WithLp.equiv 2 (J → ℝ)).symm.surjective x
  change ‖toLp 2 (A *ᵥ u)‖ ≤ C * ‖toLp 2 u‖
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (mul_nonneg hc (norm_nonneg _))
  rw [mul_pow]
  simpa only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using h u
def reindexMatrix {I J K L : Type*} (a : I ≃ K) (b : J ≃ L) (M : Matrix K L ℝ) :
    Matrix I J ℝ := fun i j => M (a i) (b j)
theorem opNorm_reindex_le {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq J] [DecidableEq L] (a : I ≃ K) (b : J ≃ L) (M : Matrix K L ℝ) :
    ‖reindexMatrix a b M‖ ≤ ‖M‖ := by
  apply opNorm_le_of_sq_bound _ (norm_nonneg _)
  intro x
  let y : L → ℝ := fun l => x (b.symm l)
  have hy (j : J) : y (b j) = x j := by simp [y]
  have hx (i : I) : (reindexMatrix a b M *ᵥ x) i =
      (M *ᵥ y) (a i) := by
    unfold Matrix.mulVec dotProduct reindexMatrix
    exact Fintype.sum_equiv b _ _ (fun j => by rw [hy])
  simp_rw [hx]
  have h := sum_mulVec_sq_le M y
  have h₁ : (∑ i, (M *ᵥ y) (a i) ^ 2) = ∑ k, (M *ᵥ y) k ^ 2 :=
    Fintype.sum_equiv a _ _ (fun _ => rfl)
  have h₂ : (∑ j, x j ^ 2) = ∑ l, y l ^ 2 :=
    Fintype.sum_equiv b _ _ (fun _ => by rw [hy])
  rwa [h₁,h₂]
theorem opNorm_reindex {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq J] [DecidableEq L] (a : I ≃ K) (b : J ≃ L) (M : Matrix K L ℝ) :
    ‖reindexMatrix a b M‖ = ‖M‖ := by
  apply le_antisymm (opNorm_reindex_le a b M)
  have h : reindexMatrix a.symm b.symm (reindexMatrix a b M) = M := by
    ext i j
    simp only [reindexMatrix, Equiv.apply_symm_apply]
  simpa only [h] using (opNorm_reindex_le a.symm b.symm (reindexMatrix a b M))
end Green17.Flattening
end
section
open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct Matrix WithLp
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def wordPairing {d : ℕ} (A B : (Fin d → ι) → ℝ) : ℝ :=
  ∑ z, A z * B z
omit [DecidableEq ι] in
theorem wordPairing_symmetrize_right {d : ℕ} {A : (Fin d → ι) → ℝ} (hA : Symmetric A)
    (B : (Fin d → ι) → ℝ) :
    wordPairing A (symmetrize B) = wordPairing A B := by
  unfold wordPairing symmetrize
  calc
    _ = (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), ∑ z : Fin d → ι,
          A (z ∘ σ) * B (z ∘ σ) := by
      have h (z : Fin d → ι) (σ : Equiv.Perm (Fin d)) : A (z ∘ σ) = A z := hA z σ
      simp_rw [h]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro σ _
      ring
    _ = _ := by
      simp_rw [sum_wordPerm (fun z => A z * B z)]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
      rw [inv_mul_cancel_left₀ (by positivity : (d.factorial : ℝ) ≠ 0)]
omit [DecidableEq ι] in
theorem wordPairing_appendTensor_eq_flatten {p q : ℕ} (A : (Fin (p+q) → ι) → ℝ)
    (B : (Fin p → ι) → ℝ) (C : (Fin q → ι) → ℝ) :
    wordPairing A (appendTensor B C) =
      ∑ u : Fin p → ι, ∑ v : Fin q → ι, flatten A u v * (B u * C v) := by
  unfold wordPairing
  rw [← Fintype.sum_prod_type (fun z : (Fin p → ι) × (Fin q → ι) => flatten A z.1 z.2 * (B z.1 * C z.2))]
  apply Fintype.sum_equiv (appendWordEquiv (ι := ι) (d := p) (e := q)).symm
  intro z
  unfold appendTensor flatten
  rw [show appendWord (appendWordEquiv.symm z).1 (appendWordEquiv.symm z).2 =
    appendWordEquiv (appendWordEquiv.symm z) from rfl,Equiv.apply_symm_apply]
omit [DecidableEq ι] in
theorem wordPairing_appendTensor_eq_inner {p q : ℕ}
    (A : (Fin (p+q) → ι) → ℝ) (B : (Fin p → ι) → ℝ) (C : (Fin q → ι) → ℝ) :
    wordPairing A (appendTensor B C) =
      ⟪toLp 2 B,toLp 2 ((flatten A) *ᵥ C)⟫ := by
  rw [wordPairing_appendTensor_eq_flatten,PiLp.inner_apply]
  simp only [Matrix.mulVec,dotProduct,Real.inner_apply]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring
omit [DecidableEq ι] in
theorem wordNorm_eq_toLp_norm {d : ℕ} (A : (Fin d → ι) → ℝ) :
    wordNorm A = ‖toLp 2 A‖ := by
  have hs : (wordNorm A)^2 = ‖toLp 2 A‖^2 := by
    rw [wordNorm_sq]
    simp [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs]
  nlinarith [show 0 ≤ wordNorm A from Real.sqrt_nonneg _,norm_nonneg (toLp 2 A)]
omit [Fintype ι] [DecidableEq ι] in
theorem appendWord_blockPerm {p q : ℕ} (u : Fin p → ι) (v : Fin q → ι)
    (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) :
    appendWord (u ∘ σ) (v ∘ τ) = appendWord u v ∘
      ((finSumFinEquiv.symm.trans (Equiv.sumCongr σ τ)).trans finSumFinEquiv) := by
  funext i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  cases j <;> simp [appendWord,Equiv.sumCongr_apply]
omit [Fintype ι] [DecidableEq ι] in
theorem flatten_blockSymmetric {p q : ℕ} {A : (Fin (p+q) → ι) → ℝ}
    (hA : Symmetric A) (u : Fin p → ι) (v : Fin q → ι)
    (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) :
    flatten A (u ∘ σ) (v ∘ τ) = flatten A u v := by
  unfold flatten
  rw [appendWord_blockPerm]
  apply hA
omit [DecidableEq ι] in
theorem wordPairing_appendTensor_symmetrize_blocks {p q : ℕ}
    {A : (Fin (p+q) → ι) → ℝ} (hA : Symmetric A)
    (B : (Fin p → ι) → ℝ) (C : (Fin q → ι) → ℝ) :
    wordPairing A (appendTensor (symmetrize B) (symmetrize C)) =
      wordPairing A (appendTensor B C) := by
  simp only [wordPairing_appendTensor_eq_flatten]
  calc
    _ = ∑ u, symmetrize B u * ∑ v, flatten A u v * symmetrize C v := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = ∑ u, symmetrize B u * ∑ v, flatten A u v * C v := by
      apply Finset.sum_congr rfl
      intro u _
      congr 1
      apply wordPairing_symmetrize_right
      intro v τ
      have H := flatten_blockSymmetric hA u v (Equiv.refl _) τ
      simpa only [Equiv.refl_apply,Equiv.coe_refl,Function.comp_id] using H
    _ = ∑ v, C v * ∑ u, flatten A u v * symmetrize B u := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = ∑ v, C v * ∑ u, flatten A u v * B u := by
      apply Finset.sum_congr rfl
      intro v _
      congr 1
      apply wordPairing_symmetrize_right
      intro u σ
      have H := flatten_blockSymmetric hA u v σ (Equiv.refl _)
      simpa only [Equiv.refl_apply,Equiv.coe_refl,Function.comp_id] using H
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ring
end Green17.SymmetricChaos
end
section
open Filter Set
open scoped Topology InnerProductSpace
namespace Green17.HilbertUltra
variable {I : Type*} (E : I → Type*)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
def boundedFamilies : Submodule ℝ ((i : I) → E i) where
  carrier := {x | ∃ R : ℝ, ∀ i, ‖x i‖ ≤ R}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨r,hr⟩ ⟨s,hs⟩
    exact ⟨r+s,fun i => (norm_add_le _ _).trans (add_le_add (hr i) (hs i))⟩
  smul_mem' := by
    rintro c x ⟨r,hr⟩
    refine ⟨‖c‖*r,fun i => ?_⟩
    change ‖c • x i‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hr i) (norm_nonneg _)
theorem exists_bounded_real_ultralimit (U : Ultrafilter I) (f : I → ℝ)
    (h : ∃ R : ℝ, ∀ᶠ i in (U : Filter I), ‖f i‖ ≤ R) :
    ∃ x, Tendsto f (U : Filter I) (𝓝 x) := by
  obtain ⟨R,hR⟩ := h
  have hm : ∀ᶠ i in (U : Filter I), f i ∈ Icc (-R) R :=
    hR.mono (fun i hi => abs_le.mp (by simpa [Real.norm_eq_abs] using hi))
  obtain ⟨x,_,hx⟩ := (isCompact_Icc : IsCompact (Icc (-R) R)).ultrafilter_le_nhds'
    (U.map f) (Ultrafilter.mem_map.mpr hm)
  exact ⟨x,hx⟩
theorem inner_family_bounded (x y : boundedFamilies E) :
    ∃ R : ℝ, ∀ i, ‖(inner ℝ (x.val i) (y.val i))‖ ≤ R := by
  obtain ⟨r,hr⟩ := x.property
  obtain ⟨s,hs⟩ := y.property
  refine ⟨max r 0 * max s 0,fun i => (norm_inner_le_norm _ _).trans ?_⟩
  exact mul_le_mul (le_max_of_le_left (hr i)) (le_max_of_le_left (hs i))
    (norm_nonneg _) (le_max_right _ _)
noncomputable def ultraInner (U : Ultrafilter I) (x y : boundedFamilies E) : ℝ :=
  Classical.choose (exists_bounded_real_ultralimit U (fun i => (inner ℝ (x.val i) (y.val i)))
    (let ⟨R,hR⟩ := inner_family_bounded E x y; ⟨R,Eventually.of_forall hR⟩))
theorem tendsto_ultraInner (U : Ultrafilter I) (x y : boundedFamilies E) :
    Tendsto (fun i => (inner ℝ (x.val i) (y.val i))) (U : Filter I) (𝓝 (ultraInner E U x y)) := by
  unfold ultraInner
  exact (exists_bounded_real_ultralimit U (fun i => inner ℝ (x.val i) (y.val i))
    (let ⟨R,hR⟩ := inner_family_bounded E x y; ⟨R,Eventually.of_forall hR⟩)).choose_spec
theorem ultraInner_comm (U : Ultrafilter I) (x y : boundedFamilies E) :
    ultraInner E U x y = ultraInner E U y x := by
  apply tendsto_nhds_unique (tendsto_ultraInner E U x y)
  simpa only [real_inner_comm] using tendsto_ultraInner E U y x
theorem ultraInner_self_nonneg (U : Ultrafilter I) (x : boundedFamilies E) :
    0 ≤ ultraInner E U x x :=
  ge_of_tendsto' (tendsto_ultraInner E U x x) (fun _ => real_inner_self_nonneg)
theorem ultraInner_add_left (U : Ultrafilter I) (x y z : boundedFamilies E) :
    ultraInner E U (x+y) z = ultraInner E U x z + ultraInner E U y z := by
  apply tendsto_nhds_unique (tendsto_ultraInner E U (x+y) z)
  have h := (tendsto_ultraInner E U x z).add (tendsto_ultraInner E U y z)
  convert h using 1
  funext i
  change inner ℝ (x.val i + y.val i) (z.val i) = _
  exact inner_add_left _ _ _
theorem ultraInner_smul_left (U : Ultrafilter I) (c : ℝ) (x y : boundedFamilies E) :
    ultraInner E U (c • x) y = c * ultraInner E U x y := by
  apply tendsto_nhds_unique (tendsto_ultraInner E U (c • x) y)
  have h := (tendsto_const_nhds (x := c)).mul (tendsto_ultraInner E U x y)
  convert h using 1
  funext i
  change inner ℝ (c • x.val i) (y.val i) = _
  exact real_inner_smul_left _ _ _
noncomputable abbrev innerCore (U : Ultrafilter I) :
    PreInnerProductSpace.Core ℝ (boundedFamilies E) where
  inner := ultraInner E U
  conj_inner_symm x y := ultraInner_comm E U y x
  re_inner_nonneg x := ultraInner_self_nonneg E U x
  add_left := ultraInner_add_left E U
  smul_left x y c := ultraInner_smul_left E U c x y
end Green17.HilbertUltra
end
section
open Filter Set
open scoped Topology InnerProductSpace
namespace Green17.HilbertUltra
variable {I : Type*} (E : I → Type*)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
def PreUltra (_U : Ultrafilter I) : Type _ := ↥(boundedFamilies E)
instance (U : Ultrafilter I) : AddCommGroup (PreUltra E U) :=
  inferInstanceAs (AddCommGroup (boundedFamilies E))
instance (U : Ultrafilter I) : Module ℝ (PreUltra E U) :=
  inferInstanceAs (Module ℝ (boundedFamilies E))
noncomputable abbrev preCore (U : Ultrafilter I) :
    PreInnerProductSpace.Core ℝ (PreUltra E U) :=
  innerCore E U
noncomputable instance (U : Ultrafilter I) : SeminormedAddCommGroup (PreUltra E U) :=
  letI : PreInnerProductSpace.Core ℝ (PreUltra E U) := preCore E U
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
noncomputable instance (U : Ultrafilter I) : InnerProductSpace ℝ (PreUltra E U) :=
  InnerProductSpace.ofCore (preCore E U)
noncomputable def fromFamily (U : Ultrafilter I) : boundedFamilies E →ₗ[ℝ] PreUltra E U :=
  LinearMap.id
@[simp] theorem inner_fromFamily (U : Ultrafilter I) (x y : boundedFamilies E) :
    ⟪fromFamily E U x,fromFamily E U y⟫_ℝ = ultraInner E U x y := rfl
abbrev HilbertLimit (U : Ultrafilter I) :=
  UniformSpace.Completion (SeparationQuotient (PreUltra E U))
noncomputable def familyClass (U : Ultrafilter I) (x : boundedFamilies E) :
    HilbertLimit E U :=
  let z : SeparationQuotient (PreUltra E U) := SeparationQuotient.mk (fromFamily E U x)
  z
theorem inner_familyClass (U : Ultrafilter I) (x y : boundedFamilies E) :
    ⟪familyClass E U x,familyClass E U y⟫_ℝ = ultraInner E U x y := by
  rw [familyClass,familyClass,UniformSpace.Completion.inner_coe,
    SeparationQuotient.inner_mk_mk,inner_fromFamily]
theorem tendsto_inner_familyClass (U : Ultrafilter I) (x y : boundedFamilies E) :
    Tendsto (fun i => ⟪x.val i,y.val i⟫_ℝ) (U : Filter I)
      (𝓝 ⟪familyClass E U x,familyClass E U y⟫_ℝ) := by
  rw [inner_familyClass]
  exact tendsto_ultraInner E U x y
end Green17.HilbertUltra
end
section
open Filter
open scoped Topology InnerProductSpace
namespace Green17.HilbertUltra
variable {I : Type*} (E F : I → Type*)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
variable (U : Ultrafilter I) (T : ∀ i, E i →L[ℝ] F i) (C : ℝ) (hC : ∀ i, ‖T i‖ ≤ C)
noncomputable def mapFamily : boundedFamilies E →ₗ[ℝ] boundedFamilies F where
  toFun x := ⟨fun i => T i (x.val i),by
    obtain ⟨R,hR⟩ := x.property
    refine ⟨C * max R 0,fun i => ?_⟩
    apply ((T i).le_opNorm _).trans
    exact mul_le_mul (hC i) ((hR i).trans (le_max_left _ _)) (norm_nonneg _)
      ((norm_nonneg _).trans (hC i))⟩
  map_add' x y := by ext i; exact map_add (T i) _ _
  map_smul' c x := by ext i; exact map_smul (T i) _ _
@[simp] theorem norm_familyClass_eq_pre (x : boundedFamilies E) :
    ‖familyClass E U x‖ = ‖fromFamily E U x‖ := by
  change ‖((SeparationQuotient.mk (fromFamily E U x) :
      SeparationQuotient (PreUltra E U)) : HilbertLimit E U)‖ = _
  simp
end Green17.HilbertUltra
end
section
open Filter
open scoped InnerProductSpace Topology
namespace Green17.HilbertUltra
variable {I : Type*} (E F : I → Type*)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
theorem tendsto_opNorm_zero_of_pairings (U : Ultrafilter I)
    (T : ∀ i, E i →L[ℝ] F i) (C : ℝ) (hC : ∀ i, ‖T i‖ ≤ C)
    (h : ∀ (x : boundedFamilies E) (y : boundedFamilies F),
      Tendsto (fun i => ⟪T i (x.val i),y.val i⟫_ℝ) (U : Filter I) (𝓝 0)) :
    Tendsto (fun i => ‖T i‖) (U : Filter I) (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hbad
  have hlarge := Ultrafilter.eventually_not.mpr hbad
  have hh : ∀ᶠ i in (U : Filter I), ε ≤ ‖T i‖ := hlarge.mono fun i hi =>
    not_lt.mp (by simpa [Real.dist_eq,abs_of_nonneg (norm_nonneg (T i))] using hi)
  have hx : ∀ i : I, ε ≤ ‖T i‖ → ∃ x : E i, ‖x‖ = 1 ∧ ε/2 < ‖T i x‖ := by
    intro i hi
    by_contra! hno
    have hle := ContinuousLinearMap.opNorm_le_of_unit_norm (f := T i) (by positivity : 0 ≤ ε/2) hno
    linarith
  let z (i : I) : E i := if hi : ε ≤ ‖T i‖ then (hx i hi).choose else 0
  have hzn (i : I) : ‖z i‖ ≤ 1 := by
    dsimp only [z]
    split
    · exact le_of_eq (hx i ‹ε ≤ ‖T i‖›).choose_spec.1
    · simp
  let x : boundedFamilies E := ⟨z,⟨1,hzn⟩⟩
  let y := mapFamily E F T C hC x
  have hy := h x y
  have hhy : Tendsto (fun i => ‖T i (x.val i)‖) (U : Filter I) (𝓝 0) := by
    have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hy
    simpa only [Function.comp_def,show ∀ i, y.val i = T i (x.val i) from fun _ => rfl,
      real_inner_self_eq_norm_sq,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using ht
  have hsmall : ∀ᶠ i in (U : Filter I), ‖T i (x.val i)‖ < ε/2 :=
    hhy.eventually_lt_const (by positivity)
  have hb : ∀ᶠ i in (U : Filter I), False := by
    filter_upwards [hh,hsmall] with i hi his
    have hg : ε/2 < ‖T i (x.val i)‖ := by
      change ε/2 < ‖T i (z i)‖
      rw [show z i = (hx i hi).choose by simp [z,hi]]
      exact (hx i hi).choose_spec.2
    exact (not_lt_of_ge his.le) hg
  obtain ⟨_,hf⟩ := hb.exists
  exact hf
end Green17.HilbertUltra
end
section
open Filter Matrix WithLp
open scoped Topology Matrix.Norms.L2Operator RealInnerProductSpace
namespace Green17.SymmetricChaos
theorem tendsto_flatten_zero_of_tensorPairings {I : Type*} (U : Ultrafilter I)
    {ι : I → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] {p q : ℕ}
    (A : ∀ i, (Fin (p+q) → ι i) → ℝ) (hA : ∀ i, Symmetric (A i))
    (C : ℝ) (hC : ∀ i, wordNorm (A i) ≤ C)
    (h : ∀ (X : HilbertUltra.boundedFamilies (fun i => EuclideanSpace ℝ (Fin p → ι i)))
      (Y : HilbertUltra.boundedFamilies (fun i => EuclideanSpace ℝ (Fin q → ι i))),
      Tendsto (fun i => wordPairing (A i)
        (symmetrize (appendTensor (X.val i).ofLp (Y.val i).ofLp)))
        (U : Filter I) (𝓝 0)) :
    Tendsto (fun i => ‖flatten (A i)‖) (U : Filter I) (𝓝 0) := by
  let E := fun i => EuclideanSpace ℝ (Fin q → ι i)
  let F := fun i => EuclideanSpace ℝ (Fin p → ι i)
  let T (i : I) : E i →L[ℝ] F i := (Matrix.toEuclideanLin (𝕜 := ℝ) (flatten (A i))).toContinuousLinearMap
  change Tendsto (fun i => ‖T i‖) (U : Filter I) (𝓝 0)
  apply HilbertUltra.tendsto_opNorm_zero_of_pairings E F U T C
  · intro i
    change ‖flatten (A i)‖ ≤ C
    exact (Flattening.opNorm_le_hsNorm _).trans (hsNorm_flatten (A i) ▸ hC i)
  · intro X Y
    convert h Y X using 1
    funext i
    rw [wordPairing_symmetrize_right (hA i),wordPairing_appendTensor_eq_inner,real_inner_comm]
    rfl
end Green17.SymmetricChaos
end
section
open Filter
open scoped Topology
namespace Green17.HilbertUltra
variable {I : Type*} (E : I → Type*)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
noncomputable def familyClassLinear (U : Ultrafilter I) :
    boundedFamilies E →ₗ[ℝ] HilbertLimit E U :=
  UniformSpace.Completion.toComplL.toLinearMap.comp
    ((SeparationQuotient.mkCLM ℝ (PreUltra E U)).toLinearMap.comp (fromFamily E U))
@[simp] theorem familyClassLinear_apply (U : Ultrafilter I) (x : boundedFamilies E) :
    familyClassLinear E U x = familyClass E U x := rfl
end Green17.HilbertUltra
end
section
open Set
open scoped InnerProductSpace
namespace Green17.HilbertUltra
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
def decomposables (S : Set H) : Submodule ℝ H :=
  (Submodule.span ℝ S).topologicalClosure
omit [CompleteSpace H] in
theorem primitive_inner_generator_zero (S : Set H) {x p : H}
    (hp : p ∈ (decomposables S)ᗮ) (hx : x ∈ S) : ⟪x,p⟫_ℝ = 0 := by
  exact ((decomposables S).mem_orthogonal p).mp hp x
    (Submodule.le_topologicalClosure _ (Submodule.subset_span hx))
end Green17.HilbertUltra
end
section
open WithLp Filter
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
variable {ι : Type*} [Fintype ι] {p q : ℕ}
def symmetricGrade (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d → ι)) where
  carrier := {a | Symmetric a.ofLp}
  zero_mem' := by intro _ _; rfl
  add_mem' := by
    intro a b ha hb u σ
    change a.ofLp (u ∘ σ) + b.ofLp (u ∘ σ) = a.ofLp u + b.ofLp u
    rw [ha u σ,hb u σ]
  smul_mem' := by
    intro c a ha u σ
    change c * a.ofLp (u ∘ σ) = c * a.ofLp u
    rw [ha u σ]
noncomputable def concatGrade [DecidableEq ι]
    (a : symmetricGrade (ι := ι) p) (b : symmetricGrade (ι := ι) q) :
    symmetricGrade (ι := ι) (p+q) :=
  ⟨toLp 2 (symmetrize (appendTensor a.val.ofLp b.val.ofLp)),symmetric_symmetrize _⟩
theorem wordNorm_appendTensor (a : (Fin p → ι) → ℝ) (b : (Fin q → ι) → ℝ) :
    wordNorm (appendTensor a b) = wordNorm a * wordNorm b := by
  unfold wordNorm
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),Finset.sum_mul_sum]
  congr 1
  calc
    _ = ∑ uv : (Fin p → ι) × (Fin q → ι), (a uv.1)^2 * (b uv.2)^2 := by
      let e := appendWordEquiv (ι := ι) (d := p) (e := q)
      symm
      apply Fintype.sum_equiv e
      intro u
      simp [appendTensor,e,mul_pow]
    _ = _ := Fintype.sum_prod_type _
theorem norm_concatGrade_le [DecidableEq ι] (a : symmetricGrade (ι := ι) p)
    (b : symmetricGrade (ι := ι) q) :
    ‖concatGrade a b‖ ≤ ‖a‖*‖b‖ := by
  change ‖toLp 2 (symmetrize (appendTensor a.val.ofLp b.val.ofLp))‖ ≤ ‖a.val‖*‖b.val‖
  rw [← wordNorm_eq_toLp_norm]
  refine (wordNorm_symmetrize_le _).trans ?_
  rw [wordNorm_appendTensor,wordNorm_eq_toLp_norm,wordNorm_eq_toLp_norm]
section Varying
variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
abbrev GradeLimit (U : Ultrafilter I) (d : ℕ) :=
  HilbertUltra.HilbertLimit (fun i => symmetricGrade (ι := ιs i) d) U
noncomputable def concatFamilies
    (a : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) p))
    (b : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) q)) :
    HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (p+q)) :=
  ⟨fun i => concatGrade (a.val i) (b.val i),by
    obtain ⟨M,hM⟩ := a.property
    obtain ⟨N,hN⟩ := b.property
    refine ⟨max M 0*max N 0,fun i => (norm_concatGrade_le _ _).trans ?_⟩
    exact mul_le_mul ((hM i).trans (le_max_left _ _)) ((hN i).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)⟩
def lowerGradeGenerators (U : Ultrafilter I) (d : ℕ) : Set (GradeLimit ιs U d) :=
  {v | ∃ (p q : ℕ) (hd : p+q = d), 0 < p ∧ 0 < q ∧
    ∃ (a : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) p))
      (b : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) q)),
      v = hd ▸ HilbertUltra.familyClass _ U (concatFamilies ιs a b)}
end Varying
end Green17.SymmetricChaos
end
section
open Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator
namespace Green17.SymmetricChaos
open Green17.Flattening
variable {A B : Type*}
def wordTensor (M : Matrix B A ℝ) (d : ℕ) :
    Matrix (Fin d → B) (Fin d → A) ℝ :=
  fun u v => ∏ j, M (u j) (v j)
@[simp] theorem wordTensor_transpose (M : Matrix B A ℝ) (d : ℕ) :
    (wordTensor M d).transpose = wordTensor M.transpose d := rfl
variable [Fintype A] [Fintype B] [DecidableEq A]
end Green17.SymmetricChaos
end
section
open Matrix Filter
open scoped BigOperators Matrix.Norms.L2Operator Topology
namespace Green17.SymmetricChaos
open Green17.Flattening
def piCutEquiv {X ι : Type*} (P : X → Prop) [DecidablePred P] :
    (X → ι) ≃ ({x // P x} → ι) × ({x // ¬P x} → ι) where
  toFun f := (fun x => f x.val, fun x => f x.val)
  invFun fg x := if h : P x then fg.1 ⟨x,h⟩ else fg.2 ⟨x,h⟩
  left_inv f := by funext x; by_cases h : P x <;> simp [h]
  right_inv fg := by ext x <;> simp [x.property]
abbrev prefixPred {q d : ℕ} (P : Fin (q+d) → Prop) (i : Fin q) :=
  P (finSumFinEquiv (Sum.inl i : Fin q ⊕ Fin d))
abbrev suffixPred {q d : ℕ} (P : Fin (q+d) → Prop) (j : Fin d) :=
  P (finSumFinEquiv (Sum.inr j : Fin q ⊕ Fin d))
def sumCutEquiv {q d : ℕ} (P : Fin (q+d) → Prop) :
    {z : Fin q ⊕ Fin d // P (finSumFinEquiv z)} ≃ {k : Fin (q+d) // P k} :=
  finSumFinEquiv.subtypeEquiv (fun _ => Iff.rfl)
def appendRestricted {q d : ℕ} {ι : Type*}
    (P : Fin (q+d) → Prop)
    (u : {i : Fin q // prefixPred P i} → ι)
    (v : {j : Fin d // suffixPred P j} → ι) :
    {k : Fin (q+d) // P k} → ι := fun k =>
  match (sumCutEquiv P).symm k with
  | ⟨Sum.inl i, h⟩ => u ⟨i,h⟩
  | ⟨Sum.inr j, h⟩ => v ⟨j,h⟩
theorem appendRestricted_restrict {q d : ℕ} {ι : Type*}
    (P : Fin (q+d) → Prop) (u : Fin q → ι) (v : Fin d → ι) :
    appendRestricted P (fun i => u i.val) (fun j => v j.val) =
      fun k => appendWord u v k.val := by
  funext k
  obtain ⟨⟨z,hz⟩,rfl⟩ := (sumCutEquiv P).surjective k
  have hk : ((sumCutEquiv P) ⟨z,hz⟩).val = finSumFinEquiv z := rfl
  unfold appendRestricted
  rw [Equiv.symm_apply_apply]
  change _ = appendWord u v (((sumCutEquiv P) ⟨z,hz⟩).val)
  rw [hk]
  cases z <;> simp only [appendWord, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr]
def labeledWordEquiv {X J ι : Type*} (tag : X → J) :
    (X → ι) ≃ ((j : J) → ({x // tag x = j} → ι)) where
  toFun f j x := f x.val
  invFun f x := f (tag x) ⟨x,rfl⟩
  left_inv f := rfl
  right_inv f := by
    funext j x
    rcases x with ⟨x,h⟩
    subst j
    rfl
def labeledTensor {X J ι : Type*} [Fintype J] (tag : X → J)
    (F : (j : J) → ({x // tag x = j} → ι) → ℝ) (z : X → ι) : ℝ :=
  ∏ j, F j (fun x => z x.val)
noncomputable def arrayNorm {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] (F : (X → ι) → ℝ) : ℝ :=
  Real.sqrt (∑ z, F z ^ 2)
theorem arrayNorm_labeledTensor {X J ι : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Fintype ι]
    (tag : X → J) (F : (j : J) → ({x // tag x = j} → ι) → ℝ) :
    arrayNorm (labeledTensor tag F) = ∏ j, arrayNorm (F j) := by
  classical
  unfold arrayNorm
  rw [← Real.sqrt_prod]
  · congr 1
    rw [Fintype.prod_sum]
    apply Fintype.sum_equiv (labeledWordEquiv tag)
    intro z
    unfold labeledTensor
    rw [Finset.prod_pow]
    rfl
  · exact fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
abbrev otherTag {X J : Type*} (tag : X → J) (j : J) :
    {x // tag x ≠ j} → {k // k ≠ j} := fun x => ⟨tag x.val,x.property⟩
def remainingFactor {X J ι : Type*} [Fintype J] [DecidableEq J]
    (tag : X → J) (F : (j : J) → ({x // tag x = j} → ι) → ℝ) (j : J)
    (z : {x // tag x ≠ j} → ι) : ℝ :=
  ∏ k : {k // k ≠ j}, F k.val (fun x => z ⟨x.val, x.property.trans_ne k.property⟩)
theorem labeledTensor_at_block {X J ι : Type*} [Fintype J] [DecidableEq J]
    (tag : X → J) (F : (j : J) → ({x // tag x = j} → ι) → ℝ) (j : J) (z : X → ι) :
    labeledTensor tag F z = F j (fun x => z x.val) * remainingFactor tag F j (fun x => z x.val) := by
  unfold labeledTensor remainingFactor
  have hh := Finset.prod_subtype_eq_prod_filter (s := (Finset.univ : Finset J))
    (p := fun k => k ≠ j) (fun k => F k (fun x => z x.val))
  simp only [Finset.subtype_univ, Finset.filter_ne'] at hh
  rw [hh]
  exact (Finset.mul_prod_erase (s := Finset.univ) (f := fun k => F k (fun x => z x.val))
    (Finset.mem_univ j)).symm
noncomputable def leftBlockMatrix {q d : ℕ} {ι : Type*} (P : Fin (q+d) → Prop)
    (F : ({k // P k} → ι) → ℝ) :
    Matrix ({i : Fin q // prefixPred P i} → ι) ({j : Fin d // suffixPred P j} → ι) ℝ :=
  Matrix.of fun u v => F (appendRestricted P u v)
noncomputable def middleBlockMatrix {q d : ℕ} {ι : Type*} (P : Fin (q+d) → Prop)
    [DecidablePred P] (A : (Fin d → ι) → ℝ) :
    Matrix ({j : Fin d // suffixPred P j} → ι) ({j : Fin d // ¬suffixPred P j} → ι) ℝ :=
  Matrix.of fun u v => A ((piCutEquiv (suffixPred P)).symm (u,v))
theorem fullFixed_eq_three_matrix {q d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Fin (q+d) → Prop) [DecidablePred P]
    (A : (Fin d → ι) → ℝ) (T : (Fin (q+d) → ι) → ℝ) (σ : Equiv.Perm (Fin (q+d)))
    (F : ({k // P k} → ι) → ℝ) (G : ({k // ¬P k} → ι) → ℝ)
    (hT : ∀ z, T (z ∘ σ) = F (fun k => z k.val) * G (fun k => z k.val))
    (u : Fin q → ι) :
    fullFixed A T σ u =
      (leftBlockMatrix P F * middleBlockMatrix P A * (leftBlockMatrix (fun k => ¬P k) G)ᵀ)
        ((piCutEquiv (prefixPred P)) u).1 ((piCutEquiv (prefixPred P)) u).2 := by
  classical
  unfold fullFixed
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (piCutEquiv (suffixPred P))
  intro w
  simp only [leftBlockMatrix, middleBlockMatrix, Matrix.of_apply]
  rw [hT]
  have hw : (piCutEquiv (suffixPred P)).symm
      (((piCutEquiv (suffixPred P)) w).1, ((piCutEquiv (suffixPred P)) w).2) = w :=
    (piCutEquiv (suffixPred P)).symm_apply_apply w
  rw [hw]
  change _ = F (appendRestricted P (fun i => u i.val) (fun j => w j.val)) * A w *
    G (appendRestricted (fun k => ¬P k) (fun i => u i.val) (fun j => w j.val))
  rw [appendRestricted_restrict, appendRestricted_restrict]
  ring
theorem wordNorm_fullFixed_eq_hs_three {q d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Fin (q+d) → Prop) [DecidablePred P]
    (A : (Fin d → ι) → ℝ) (T : (Fin (q+d) → ι) → ℝ) (σ : Equiv.Perm (Fin (q+d)))
    (F : ({k // P k} → ι) → ℝ) (G : ({k // ¬P k} → ι) → ℝ)
    (hT : ∀ z, T (z ∘ σ) = F (fun k => z k.val) * G (fun k => z k.val)) :
    wordNorm (fullFixed A T σ) =
      hsNorm (leftBlockMatrix P F * middleBlockMatrix P A * (leftBlockMatrix (fun k => ¬P k) G)ᵀ) := by
  classical
  unfold wordNorm hsNorm
  congr 1
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (piCutEquiv (prefixPred P)) _ _
    (fun u => congrArg (· ^ 2) (fullFixed_eq_three_matrix P A T σ F G hT u))
theorem hsNorm_middleBlock {q d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Fin (q+d) → Prop) [DecidablePred P] (A : (Fin d → ι) → ℝ) :
    hsNorm (middleBlockMatrix P A) = wordNorm A := by
  unfold hsNorm wordNorm
  congr 1
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (piCutEquiv (suffixPred P)).symm _ _ (fun _ => rfl)
def appendRestrictedEquiv {q d : ℕ} {ι : Type*} (P : Fin (q+d) → Prop) :
    (({i : Fin q // prefixPred P i} → ι) × ({j : Fin d // suffixPred P j} → ι)) ≃
      ({k : Fin (q+d) // P k} → ι) where
  toFun uv := appendRestricted P uv.1 uv.2
  invFun f :=
    (fun i => f (sumCutEquiv P ⟨Sum.inl i.val,i.property⟩),
      fun j => f (sumCutEquiv P ⟨Sum.inr j.val,j.property⟩))
  left_inv uv := by
    apply Prod.ext <;> funext i <;> simp only [appendRestricted,Equiv.symm_apply_apply]
  right_inv f := by
    funext k
    obtain ⟨⟨z,hz⟩,rfl⟩ := (sumCutEquiv P).surjective k
    simp only [appendRestricted,Equiv.symm_apply_apply]
    cases z <;> rfl
theorem hsNorm_leftBlock {q d : ℕ} {ι : Type*} [Fintype ι] (P : Fin (q+d) → Prop)
    [DecidablePred P] (F : ({k // P k} → ι) → ℝ) :
    hsNorm (leftBlockMatrix P F) = arrayNorm F := by
  unfold hsNorm arrayNorm
  congr 1
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (appendRestrictedEquiv P) _ _ (fun _ => rfl)
theorem norm_fullFixed_eq_bound_of_cut {q d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Fin (q+d) → Prop) [DecidablePred P]
    (A : (Fin d → ι) → ℝ) (T : (Fin (q+d) → ι) → ℝ) (σ : Equiv.Perm (Fin (q+d)))
    (F : ({k // P k} → ι) → ℝ) (G : ({k // ¬P k} → ι) → ℝ)
    (hT : ∀ z, T (z ∘ σ) = F (fun k => z k.val) * G (fun k => z k.val)) :
    ‖chaosL2 (fullFixed A T σ)‖ ≤ Real.sqrt (q.factorial : ℝ) *
      (‖leftBlockMatrix P F‖ * ‖middleBlockMatrix P A‖ * arrayNorm G) := by
  apply (norm_chaosL2_le _).trans
  rw [wordNorm_fullFixed_eq_hs_three P A T σ F G hT]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  refine (hsNorm_contraction_le _ _).trans ?_
  rw [hsNorm_leftBlock (fun k => ¬P k) G]
  exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (Real.sqrt_nonneg _)
theorem arrayNorm_relabel {X Y ι : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype ι] (e : X ≃ Y) (F : (X → ι) → ℝ) :
    arrayNorm (fun u : Y → ι => F (u ∘ e)) = arrayNorm F := by
  unfold arrayNorm
  congr 1
  exact Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl ι)) _ _ (fun _ => rfl)
def otherFiberEquiv {X J : Type*} (tag : X → J) (j : J) (k : {k // k ≠ j}) :
    {x // tag x = k.val} ≃ {x : {x // tag x ≠ j} // otherTag tag j x = k} where
  toFun x := ⟨⟨x.val, x.property.trans_ne k.property⟩, Subtype.ext x.property⟩
  invFun x := ⟨x.val.val, congrArg Subtype.val x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem arrayNorm_remainingFactor {X J ι : Type*} [Fintype X] [DecidableEq X]
    [Fintype J] [DecidableEq J] [Fintype ι]
    (tag : X → J) (F : (j : J) → ({x // tag x = j} → ι) → ℝ) (j : J) :
    arrayNorm (remainingFactor tag F j) = ∏ k : {k // k ≠ j}, arrayNorm (F k.val) := by
  let G (k : {k // k ≠ j}) (u : {x : {x // tag x ≠ j} // otherTag tag j x = k} → ι) :=
    F k.val (u ∘ otherFiberEquiv tag j k)
  have h : remainingFactor tag F j = labeledTensor (otherTag tag j) G := rfl
  rw [h,arrayNorm_labeledTensor]
  exact Finset.prod_congr rfl (fun k _ => arrayNorm_relabel (otherFiberEquiv tag j k) _)
theorem unmatched_slot_split {q d : ℕ} {J : Type*} (hd : 0 < d)
    (tag : Fin (q+d) → J)
    (hun : ¬ ∃ j, ∀ x, tag x = j ↔ suffixSlot (q := q) (r := d) x) :
    ∃ j, (∃ i : Fin d, suffixPred (fun x => tag x = j) i) ∧
      ((∃ i : Fin q, prefixPred (fun x => tag x = j) i) ∨
       (∃ i : Fin d, ¬suffixPred (fun x => tag x = j) i)) := by
  classical
  let i : Fin d := ⟨0,hd⟩
  let j := tag (finSumFinEquiv (Sum.inr i : Fin q ⊕ Fin d))
  refine ⟨j,⟨i,rfl⟩,?_⟩
  by_contra! h
  apply hun
  refine ⟨j,fun x => ?_⟩
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective x
  cases z with
  | inl v => exact iff_of_false (h.1 v) (suffixSlot_not_inl v)
  | inr w => exact iff_of_true (h.2 w) (suffixSlot_inr w)
theorem tendsto_fullFixed_labeled_unmatched {S J : Type*}
    [Fintype J] [DecidableEq J] {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {q d : ℕ} (hd : 0 < d)
    {A : (s : S) → (Fin d → ι s) → ℝ} {T : (s : S) → (Fin (q+d) → ι s) → ℝ}
    (σ : Equiv.Perm (Fin (q+d))) (tag : Fin (q+d) → J)
    (F : (s : S) → (j : J) → ({x // tag x = j} → ι s) → ℝ)
    (hT : ∀ s z, T s (z ∘ σ) = labeledTensor tag (F s) z)
    (hun : ¬ ∃ j, ∀ x, tag x = j ↔ suffixSlot (q := q) (r := d) x)
    {CA : ℝ} (hCA : 0 ≤ CA) (CF : J → ℝ) (hCF : ∀ j, 0 ≤ CF j)
    (ha : ∀ᶠ s in l, wordNorm (A s) ≤ CA)
    (hf : ∀ᶠ s in l, ∀ j, arrayNorm (F s j) ≤ CF j)
    (hopOld : ∀ j, (∃ i : Fin q, prefixPred (fun x => tag x = j) i) →
      (∃ i : Fin d, suffixPred (fun x => tag x = j) i) →
      Tendsto (fun s => ‖leftBlockMatrix (fun x => tag x = j) (F s j)‖) l (𝓝 0))
    (hopNew : ∀ j, (∃ i : Fin d, suffixPred (fun x => tag x = j) i) →
      (∃ i : Fin d, ¬suffixPred (fun x => tag x = j) i) →
      Tendsto (fun s => ‖middleBlockMatrix (fun x => tag x = j) (A s)‖) l (𝓝 0)) :
    Tendsto (fun s => ‖chaosL2 (fullFixed (A s) (T s) σ)‖) l (𝓝 0) := by
  obtain ⟨j,hi,ho | hj⟩ := unmatched_slot_split hd tag hun
  · let R : ℝ := ∏ k : {k // k ≠ j}, CF k.val
    have ht := ((hopOld j ho hi).mul (tendsto_const_nhds (x := CA*R))).const_mul
      (Real.sqrt (q.factorial : ℝ))
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [zero_mul,mul_zero] using ht)
    filter_upwards [ha,hf] with s hs hsF
    let P (x : Fin (q+d)) := tag x = j
    have hp : ∀ z, T s (z ∘ σ) =
        F s j (fun k : {x // P x} => z k.val) *
          remainingFactor tag (F s) j (fun k => z k.val) :=
      fun z => (hT s z).trans (labeledTensor_at_block tag (F s) j z)
    apply (norm_fullFixed_eq_bound_of_cut P _ _ _ (F s j) (remainingFactor tag (F s) j) hp).trans
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply mul_le_mul
    · exact (opNorm_le_hsNorm _).trans ((hsNorm_middleBlock P (A s)).le.trans hs)
    · rw [arrayNorm_remainingFactor]
      exact Finset.prod_le_prod (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => hsF _)
    · exact Real.sqrt_nonneg _
    · exact hCA
  · let R : ℝ := ∏ k : {k // k ≠ j}, CF k.val
    have ht := ((hopNew j hi hj).mul (tendsto_const_nhds (x := CF j*R))).const_mul
      (Real.sqrt (q.factorial : ℝ))
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [zero_mul,mul_zero] using ht)
    filter_upwards [hf] with s hsF
    let P (x : Fin (q+d)) := tag x = j
    have hp : ∀ z, T s (z ∘ σ) =
        F s j (fun k : {x // P x} => z k.val) *
          remainingFactor tag (F s) j (fun k => z k.val) :=
      fun z => (hT s z).trans (labeledTensor_at_block tag (F s) j z)
    apply (norm_fullFixed_eq_bound_of_cut P _ _ _ (F s j) (remainingFactor tag (F s) j) hp).trans
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [mul_comm ‖leftBlockMatrix P (F s j)‖, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply mul_le_mul
    · exact (opNorm_le_hsNorm _).trans ((hsNorm_leftBlock P (F s j)).le.trans (hsF j))
    · rw [arrayNorm_remainingFactor]
      exact Finset.prod_le_prod (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => hsF _)
    · exact Real.sqrt_nonneg _
    · exact hCF j
end Green17.SymmetricChaos
end
section
open Filter
open scoped BigOperators Topology Matrix.Norms.L2Operator
namespace Green17.SymmetricChaos
variable {q d : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
abbrev EqualGrade (tag : Fin (q+d) → J) :=
  {j : J // Fintype.card {x // tag x = j} = d}
theorem block_compl_card (tag : Fin (q+d) → J) (j : EqualGrade tag) :
    Fintype.card {x // tag x ≠ j.val} = q := by
  have h := Fintype.card_congr (Equiv.sumCompl (fun x => tag x = j.val))
  rw [Fintype.card_sum, Fintype.card_fin] at h
  have h' : Fintype.card {x // tag x = j.val} +
      Fintype.card {x // tag x ≠ j.val} = q+d := h
  rw [j.property] at h'
  omega
noncomputable def relocateBlock (tag : Fin (q+d) → J) (j : EqualGrade tag) :
    CutPerm (fun x => tag x = j.val) (@suffixSlot q d) :=
  cutPermEquiv.symm
    ((Fintype.equivOfCardEq (j.property.trans (Fintype.card_fin d).symm)).trans suffixEquiv,
     (Fintype.equivOfCardEq ((block_compl_card tag j).trans (Fintype.card_fin q).symm)).trans prefixEquiv)
noncomputable def reloc (tag : Fin (q+d) → J) : EqualGrade tag → Equiv.Perm (Fin (q+d)) :=
  fun j => (relocateBlock tag j).val
theorem reloc_iff (tag : Fin (q+d) → J) (j : EqualGrade tag) (x : Fin (q+d)) :
    tag x = j.val ↔ suffixSlot (q := q) (r := d) (reloc tag j x) := (relocateBlock tag j).property x
theorem reloc_disjoint (hd : 0 < d) (tag : Fin (q+d) → J)
    {i j : EqualGrade tag} (hij : i ≠ j) (σ : Equiv.Perm (Fin (q+d))) :
    ¬ (WholeCut (reloc tag i) σ ∧ WholeCut (reloc tag j) σ) := by
  rintro ⟨hi,hj⟩
  let x : Fin (q+d) := σ.symm (finSumFinEquiv (Sum.inr (⟨0,hd⟩ : Fin d) : Fin q ⊕ Fin d))
  have hx : suffixSlot (q := q) (r := d) (σ x) := by
    change suffixSlot (σ (σ.symm (finSumFinEquiv (Sum.inr (⟨0,hd⟩ : Fin d) : Fin q ⊕ Fin d))))
    rw [Equiv.apply_symm_apply]
    exact suffixSlot_inr _
  have h₁ := (reloc_iff tag i x).mpr ((hi x).mpr hx)
  have h₂ := (reloc_iff tag j x).mpr ((hj x).mpr hx)
  exact hij (Subtype.ext (h₁.symm.trans h₂))
def permutedTag (tag : Fin (q+d) → J) (σ : Equiv.Perm (Fin (q+d))) : Fin (q+d) → J :=
  fun x => tag (σ.symm x)
def permutedFiber (tag : Fin (q+d) → J) (σ : Equiv.Perm (Fin (q+d))) (j : J) :
    {x // tag x = j} ≃ {x // permutedTag tag σ x = j} :=
  σ.subtypeEquiv fun x => by simp [permutedTag]
def permutedFactors {ι : Type*} {tag : Fin (q+d) → J}
    (F : (j : J) → ({x // tag x = j} → ι) → ℝ) (σ : Equiv.Perm (Fin (q+d))) :
    (j : J) → ({x // permutedTag tag σ x = j} → ι) → ℝ :=
  fun j u => F j (u ∘ permutedFiber tag σ j)
omit [DecidableEq J] in
theorem labeledTensor_permute {ι : Type*} (tag : Fin (q+d) → J)
    (F : (j : J) → ({x // tag x = j} → ι) → ℝ)
    (σ : Equiv.Perm (Fin (q+d))) (z : Fin (q+d) → ι) :
    labeledTensor tag F (z ∘ σ) = labeledTensor (permutedTag tag σ) (permutedFactors F σ) z := by
  unfold labeledTensor permutedFactors
  rfl
theorem unmatched_no_label (tag : Fin (q+d) → J) (σ : Equiv.Perm (Fin (q+d)))
    (hσ : σ ∈ unmatchedPerms (reloc tag)) :
    ¬ ∃ j, ∀ x, permutedTag tag σ x = j ↔ suffixSlot (q := q) (r := d) x := by
  rintro ⟨j,hj⟩
  have e : {x // tag x = j} ≃ {x // suffixSlot (q := q) (r := d) x} :=
    (permutedFiber tag σ j).trans (Equiv.subtypeEquiv (Equiv.refl _) (fun x => hj x))
  have hc : Fintype.card {x // tag x = j} = d :=
    (Fintype.card_congr (e.trans suffixEquiv.symm)).trans (Fintype.card_fin d)
  let i : EqualGrade tag := ⟨j,hc⟩
  have hs : WholeCut (reloc tag i) σ := by
    intro x
    rw [← reloc_iff tag i]
    simpa [permutedTag, i] using hj (σ x)
  exact (Finset.mem_filter.mp hσ).2 ⟨i,hs⟩
noncomputable def matchedMap (tag : Fin (q+d) → J) (j : EqualGrade tag) :
    {x // tag x = j.val} ≃ Fin d :=
  ((reloc tag j).subtypeEquiv (reloc_iff tag j)).trans suffixEquiv.symm
noncomputable def freeMap (tag : Fin (q+d) → J) (j : EqualGrade tag) :
    {x // tag x ≠ j.val} ≃ Fin q :=
  ((reloc tag j).subtypeEquiv (fun x => not_congr (reloc_iff tag j x))).trans prefixEquiv.symm
theorem matchedMap_apply (tag : Fin (q+d) → J) (j : EqualGrade tag) (x : {x // tag x = j.val}) :
    finSumFinEquiv (Sum.inr (matchedMap tag j x) : Fin q ⊕ Fin d) = reloc tag j x.val := by
  have h := suffixEquiv.apply_symm_apply (((reloc tag j).subtypeEquiv (reloc_iff tag j)) x)
  exact congrArg Subtype.val h
theorem freeMap_apply (tag : Fin (q+d) → J) (j : EqualGrade tag) (x : {x // tag x ≠ j.val}) :
    finSumFinEquiv (Sum.inl (freeMap tag j x) : Fin q ⊕ Fin d) = reloc tag j x.val := by
  have h := prefixEquiv.apply_symm_apply
    (((reloc tag j).subtypeEquiv (fun x => not_congr (reloc_iff tag j x))) x)
  exact congrArg Subtype.val h
noncomputable def matchedFactor {ι : Type*} (tag : Fin (q+d) → J)
    (F : (j : J) → ({x // tag x = j} → ι) → ℝ)
    (j : EqualGrade tag) (w : Fin d → ι) : ℝ :=
  F j.val (w ∘ matchedMap tag j)
noncomputable def freeFactor {ι : Type*} (tag : Fin (q+d) → J)
    (F : (j : J) → ({x // tag x = j} → ι) → ℝ)
    (j : EqualGrade tag) (v : Fin q → ι) : ℝ :=
  remainingFactor tag F j.val (v ∘ freeMap tag j)
theorem labeledTensor_reloc {ι : Type*} (tag : Fin (q+d) → J)
    (F : (j : J) → ({x // tag x = j} → ι) → ℝ)
    (j : EqualGrade tag) (z : Fin (q+d) → ι) :
    labeledTensor tag F (z ∘ reloc tag j) =
      appendTensor (freeFactor tag F j) (matchedFactor tag F j) z := by
  rw [labeledTensor_at_block tag F j.val]
  have hfree : (fun k : {x // tag x ≠ j.val} => (z ∘ reloc tag j) k.val) =
      (appendWordEquiv.symm z).1 ∘ (freeMap tag j) := by
    funext k
    change z (reloc tag j k.val) = z (finSumFinEquiv (Sum.inl (freeMap tag j k)))
    rw [freeMap_apply]
  have hmatched : (fun k : {x // tag x = j.val} => (z ∘ reloc tag j) k.val) =
      (appendWordEquiv.symm z).2 ∘ (matchedMap tag j) := by
    funext k
    change z (reloc tag j k.val) = z (finSumFinEquiv (Sum.inr (matchedMap tag j k)))
    rw [matchedMap_apply]
  rw [hfree,hmatched]
  unfold appendTensor freeFactor matchedFactor
  exact mul_comm _ _
end Green17.SymmetricChaos
end
section
open WithLp Filter
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace
namespace Green17.SymmetricChaos
variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
noncomputable def symmetrizeFamilies {d : ℕ}
    (X : HilbertUltra.boundedFamilies (fun i => EuclideanSpace ℝ (Fin d → ιs i))) :
    HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d) :=
  ⟨fun i => ⟨toLp 2 (symmetrize (X.val i).ofLp),symmetric_symmetrize _⟩,by
    obtain ⟨C,hC⟩ := X.property
    refine ⟨C,fun i => ?_⟩
    change ‖toLp 2 (symmetrize (X.val i).ofLp)‖ ≤ C
    rw [← wordNorm_eq_toLp_norm]
    refine (wordNorm_symmetrize_le _).trans ?_
    rw [wordNorm_eq_toLp_norm]
    exact hC i⟩
theorem primitive_grade_tendsto_flatten_zero (U : Ultrafilter I) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q)
    (X : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (p+q)))
    (hX : HilbertUltra.familyClass _ U X ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (p+q)))ᗮ) :
    Tendsto (fun i => ‖flatten (X.val i).val.ofLp‖) (U : Filter I) (𝓝 0) := by
  obtain ⟨C,hC⟩ := X.property
  have hw : ∀ i, wordNorm (X.val i).val.ofLp ≤ C := by
    intro i
    rw [wordNorm_eq_toLp_norm]
    exact hC i
  apply tendsto_flatten_zero_of_tensorPairings U _ (fun i => (X.val i).property) C hw
  intro B D
  let b := symmetrizeFamilies ιs B
  let d := symmetrizeFamilies ιs D
  let Y := concatFamilies ιs b d
  have hY : HilbertUltra.familyClass _ U Y ∈ lowerGradeGenerators ιs U (p+q) :=
    ⟨p,q,rfl,hp,hq,b,d,rfl⟩
  have hz := HilbertUltra.primitive_inner_generator_zero _ hX hY
  have h := HilbertUltra.tendsto_inner_familyClass _ U Y X
  rw [hz] at h
  convert h using 1
  funext i
  have hA : Symmetric (X.val i).val.ofLp := (X.val i).property
  have h' : ⟪Y.val i,X.val i⟫_ℝ =
      wordPairing (X.val i).val.ofLp
        (symmetrize (appendTensor (symmetrize (B.val i).ofLp) (symmetrize (D.val i).ofLp))) := by
    change inner ℝ (toLp 2 _) ((X.val i).val) = _
    rw [real_inner_comm,PiLp.inner_apply]
    simp only [Real.inner_apply,wordPairing]
    rfl
  rw [h']
  simp only [wordPairing_symmetrize_right hA,wordPairing_appendTensor_symmetrize_blocks hA]
end Green17.SymmetricChaos
end
section
open Filter Matrix WithLp
open scoped BigOperators Topology Matrix.Norms.L2Operator InnerProductSpace
namespace Green17.SymmetricChaos
open Green17.Flattening
def cutOrder {X : Type*} (P : X → Prop) [DecidablePred P] {p r : ℕ}
    (e : Fin p ≃ {x // P x}) (f : Fin r ≃ {x // ¬P x}) : Fin (p+r) ≃ X :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e f).trans (Equiv.sumCompl P))
@[simp] theorem cutOrder_inl {X : Type*} (P : X → Prop) [DecidablePred P] {p r : ℕ}
    (e : Fin p ≃ {x // P x}) (f : Fin r ≃ {x // ¬P x}) (i : Fin p) :
    cutOrder P e f (finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin r)) = (e i).val := by
  simp [cutOrder, Equiv.sumCompl]
@[simp] theorem cutOrder_inr {X : Type*} (P : X → Prop) [DecidablePred P] {p r : ℕ}
    (e : Fin p ≃ {x // P x}) (f : Fin r ≃ {x // ¬P x}) (i : Fin r) :
    cutOrder P e f (finSumFinEquiv (Sum.inr i : Fin p ⊕ Fin r)) = (f i).val := by
  simp [cutOrder, Equiv.sumCompl]
theorem appendWord_cutOrder {X ι : Type*} (P : X → Prop) [DecidablePred P] {p r : ℕ}
    (e : Fin p ≃ {x // P x}) (f : Fin r ≃ {x // ¬P x})
    (u : {x // P x} → ι) (v : {x // ¬P x} → ι) :
    (appendWord (u ∘ e) (v ∘ f)) ∘ (cutOrder P e f).symm = (piCutEquiv P).symm (u,v) := by
  funext x
  obtain ⟨y,rfl⟩ := (cutOrder P e f).surjective x
  obtain ⟨z,rfl⟩ := (finSumFinEquiv (m := p) (n := r)).surjective y
  cases z with
  | inl i =>
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [cutOrder_inl]
    simp [appendWord, piCutEquiv, (e i).property]
  | inr i =>
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [cutOrder_inr]
    simp [appendWord, piCutEquiv, (f i).property]
def arbitraryCutMatrix {X ι : Type*} (P : X → Prop) [DecidablePred P]
    (A : (X → ι) → ℝ) :
    Matrix ({x // P x} → ι) ({x // ¬P x} → ι) ℝ :=
  Matrix.of fun u v => A ((piCutEquiv P).symm (u,v))
theorem arbitraryCutMatrix_reindex {X ι : Type*} (P : X → Prop) [DecidablePred P]
    {p r : ℕ} (e : Fin p ≃ {x // P x}) (f : Fin r ≃ {x // ¬P x})
    (A : (X → ι) → ℝ) :
    arbitraryCutMatrix P A =
      reindexMatrix (Equiv.arrowCongr e.symm (Equiv.refl ι))
        (Equiv.arrowCongr f.symm (Equiv.refl ι))
        (flatten (p := p) (r := r) (fun z => A (z ∘ (cutOrder P e f).symm))) := by
  funext u v
  change A ((piCutEquiv P).symm (u,v)) =
    A ((appendWord (u ∘ e) (v ∘ f)) ∘ (cutOrder P e f).symm)
  rw [appendWord_cutOrder]
theorem arbitraryCutMatrix_norm {X ι : Type*} (P : X → Prop) [DecidablePred P]
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
    {p r : ℕ} (e : Fin p ≃ {x // P x}) (f : Fin r ≃ {x // ¬P x})
    (A : (X → ι) → ℝ) :
    ‖arbitraryCutMatrix P A‖ =
      ‖flatten (p := p) (r := r) (fun z => A (z ∘ (cutOrder P e f).symm))‖ := by
  rw [arbitraryCutMatrix_reindex P e f A, opNorm_reindex]
theorem arbitraryCutMatrix_norm_of_symmetric {X ι : Type*} (P : X → Prop) [DecidablePred P]
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
    {p r : ℕ} (e : Fin p ≃ {x // P x}) (f : Fin r ≃ {x // ¬P x})
    (g : Fin (p+r) ≃ X) (A : (Fin (p+r) → ι) → ℝ) (hA : Symmetric A) :
    ‖arbitraryCutMatrix P (fun z => A (z ∘ g))‖ = ‖flatten (p := p) (r := r) A‖ := by
  rw [arbitraryCutMatrix_norm P e f]
  have h : (fun z => A ((z ∘ (cutOrder P e f).symm) ∘ g)) = A := by
    funext z
    exact hA z (g.trans (cutOrder P e f).symm)
  rw [h]
theorem primitive_tendsto_arbitraryCut
    {I X : Type*} [Fintype X] [DecidableEq X]
    (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (U : Ultrafilter I) (P : X → Prop) [DecidablePred P]
    {p r d : ℕ} (hp : 0 < p) (hr : 0 < r) (hd : p+r=d)
    (e : Fin p ≃ {x // P x}) (f : Fin r ≃ {x // ¬P x}) (g : Fin d ≃ X)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (hA : HilbertUltra.familyClass _ U A ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U d))ᗮ) :
    Tendsto (fun i => ‖arbitraryCutMatrix P (fun z => (A.val i).val.ofLp (z ∘ g))‖)
      (U : Filter I) (𝓝 0) := by
  subst d
  have hn := primitive_grade_tendsto_flatten_zero ιs U hp hr A hA
  convert hn using 1
  funext i
  exact arbitraryCutMatrix_norm_of_symmetric P e f g (A.val i).val.ofLp (A.val i).property
theorem primitive_tendsto_middleBlock
    {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (U : Ultrafilter I) {q d : ℕ} (P : Fin (q+d) → Prop) [DecidablePred P]
    (ha : ∃ i : Fin d, suffixPred P i) (hb : ∃ i : Fin d, ¬suffixPred P i)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (hA : HilbertUltra.familyClass _ U A ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U d))ᗮ) :
    Tendsto (fun i => ‖middleBlockMatrix P (A.val i).val.ofLp‖) (U : Filter I) (𝓝 0) := by
  let Q : Fin d → Prop := suffixPred P
  let p := Fintype.card {x : Fin d // Q x}
  let r := Fintype.card {x : Fin d // ¬Q x}
  have hp : 0 < p := Fintype.card_pos_iff.mpr (by rcases ha with ⟨a,ha⟩; exact ⟨⟨a,ha⟩⟩)
  have hr : 0 < r := Fintype.card_pos_iff.mpr (by rcases hb with ⟨b,hb⟩; exact ⟨⟨b,hb⟩⟩)
  have hd : p + r = d := by
    have h := Fintype.card_congr (Equiv.sumCompl Q)
    simpa [p,r,Fintype.card_sum] using h
  let e : Fin p ≃ {x // Q x} := Fintype.equivOfCardEq (Fintype.card_fin p)
  let f : Fin r ≃ {x // ¬Q x} := Fintype.equivOfCardEq (Fintype.card_fin r)
  have hn := primitive_tendsto_arbitraryCut ιs U Q hp hr hd e f (Equiv.refl _) A hA
  convert hn using 1
  funext i
  rfl
end Green17.SymmetricChaos
end
section
open Filter Matrix WithLp
open scoped BigOperators Topology Matrix.Norms.L2Operator InnerProductSpace
namespace Green17.SymmetricChaos
open Green17.Flattening
abbrev PrefixFiber {q d : ℕ} (P : Fin (q+d) → Prop) := {i : Fin q // prefixPred P i}
abbrev SuffixFiber {q d : ℕ} (P : Fin (q+d) → Prop) := {j : Fin d // suffixPred P j}
def restrictedSlotEquiv {q d : ℕ} (P : Fin (q+d) → Prop) :
    PrefixFiber P ⊕ SuffixFiber P ≃ {k // P k} :=
  Equiv.subtypeSum.symm.trans (sumCutEquiv P)
def restrictedSlotOrder {q d p r : ℕ} (P : Fin (q+d) → Prop)
    (e : Fin p ≃ PrefixFiber P) (f : Fin r ≃ SuffixFiber P) :
    Fin (p+r) ≃ {k // P k} :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e f).trans (restrictedSlotEquiv P))
theorem appendRestricted_relabel {q d p r : ℕ} {ι : Type*} (P : Fin (q+d) → Prop)
    (e : Fin p ≃ PrefixFiber P) (f : Fin r ≃ SuffixFiber P)
    (u : PrefixFiber P → ι) (v : SuffixFiber P → ι) :
    appendRestricted P u v =
      (appendWord (u ∘ e) (v ∘ f)) ∘ (restrictedSlotOrder P e f).symm := by
  funext k
  obtain ⟨z,rfl⟩ := (restrictedSlotEquiv P).surjective k
  cases z with
  | inl i =>
    have h : restrictedSlotOrder P e f (finSumFinEquiv (Sum.inl (e.symm i) : Fin p ⊕ Fin r)) =
        restrictedSlotEquiv P (Sum.inl i) := by simp [restrictedSlotOrder]
    simp only [appendRestricted, restrictedSlotEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
    change u i = appendWord (u ∘ e) (v ∘ f) ((restrictedSlotOrder P e f).symm
      (restrictedSlotEquiv P (Sum.inl i)))
    rw [← h, Equiv.symm_apply_apply]
    simp [appendWord]
  | inr j =>
    have h : restrictedSlotOrder P e f (finSumFinEquiv (Sum.inr (f.symm j) : Fin p ⊕ Fin r)) =
        restrictedSlotEquiv P (Sum.inr j) := by simp [restrictedSlotOrder]
    simp only [appendRestricted, restrictedSlotEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
    change v j = appendWord (u ∘ e) (v ∘ f) ((restrictedSlotOrder P e f).symm
      (restrictedSlotEquiv P (Sum.inr j)))
    rw [← h, Equiv.symm_apply_apply]
    simp [appendWord]
theorem leftBlockMatrix_reindex {q d p r : ℕ} {ι : Type*} (P : Fin (q+d) → Prop)
    (e : Fin p ≃ PrefixFiber P) (f : Fin r ≃ SuffixFiber P)
    (A : ({k // P k} → ι) → ℝ) :
    leftBlockMatrix P A =
      reindexMatrix (Equiv.arrowCongr e.symm (Equiv.refl ι))
        (Equiv.arrowCongr f.symm (Equiv.refl ι))
        (flatten (p := p) (r := r) (fun z => A (z ∘ (restrictedSlotOrder P e f).symm))) := by
  funext u v
  change A (appendRestricted P u v) =
    A ((appendWord (u ∘ e) (v ∘ f)) ∘ (restrictedSlotOrder P e f).symm)
  rw [appendRestricted_relabel]
theorem leftBlockMatrix_norm_of_symmetric {q d p r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Fin (q+d) → Prop) [DecidablePred P]
    (e : Fin p ≃ PrefixFiber P) (f : Fin r ≃ SuffixFiber P)
    (g : Fin (p+r) ≃ {k // P k}) (A : (Fin (p+r) → ι) → ℝ) (hA : Symmetric A) :
    ‖leftBlockMatrix P (fun z => A (z ∘ g))‖ = ‖flatten (p := p) (r := r) A‖ := by
  rw [leftBlockMatrix_reindex P e f, opNorm_reindex]
  have h : (fun z => A ((z ∘ (restrictedSlotOrder P e f).symm) ∘ g)) = A := by
    funext z
    exact hA z (g.trans (restrictedSlotOrder P e f).symm)
  rw [h]
theorem primitive_tendsto_leftBlock
    {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (U : Ultrafilter I) {q d D : ℕ} (P : Fin (q+d) → Prop) [DecidablePred P]
    (ha : ∃ i : Fin q, prefixPred P i) (hb : ∃ i : Fin d, suffixPred P i)
    (g : Fin D ≃ {k // P k})
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) D))
    (hA : HilbertUltra.familyClass _ U A ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U D))ᗮ) :
    Tendsto (fun i => ‖leftBlockMatrix P (fun z => (A.val i).val.ofLp (z ∘ g))‖)
      (U : Filter I) (𝓝 0) := by
  let p := Fintype.card (PrefixFiber P)
  let r := Fintype.card (SuffixFiber P)
  have hp : 0 < p := Fintype.card_pos_iff.mpr (by rcases ha with ⟨a,ha⟩; exact ⟨⟨a,ha⟩⟩)
  have hr : 0 < r := Fintype.card_pos_iff.mpr (by rcases hb with ⟨b,hb⟩; exact ⟨⟨b,hb⟩⟩)
  have hcard := Fintype.card_congr ((restrictedSlotEquiv P).trans g.symm)
  have hd : p + r = D := by simpa [p,r,Fintype.card_sum] using hcard
  let e : Fin p ≃ PrefixFiber P := Fintype.equivOfCardEq (Fintype.card_fin p)
  let f : Fin r ≃ SuffixFiber P := Fintype.equivOfCardEq (Fintype.card_fin r)
  subst D
  have hn := primitive_grade_tendsto_flatten_zero ιs U hp hr A hA
  convert hn using 1
  funext i
  exact leftBlockMatrix_norm_of_symmetric P e f g (A.val i).val.ofLp (A.val i).property
end Green17.SymmetricChaos
end
section
open Filter
open scoped BigOperators Topology Matrix.Norms.L2Operator
namespace Green17.SymmetricChaos
theorem tendsto_primitive_mul_literal_labeled {S J : Type*} [Fintype J] [DecidableEq J]
    {l : Filter S} {ι : S → Type*} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
    {q d : ℕ} (hd : 0 < d)
    (tag : Fin (q+d) → J)
    (F : (s : S) → (j : J) → ({x // tag x = j} → ι s) → ℝ)
    {A : (s : S) → (Fin d → ι s) → ℝ} (hA : ∀ s, Symmetric (A s))
    {CA : ℝ} (hCA : 0 ≤ CA) (CF : J → ℝ) (hCF : ∀ j, 0 ≤ CF j)
    (ha : ∀ᶠ s in l, wordNorm (A s) ≤ CA)
    (hf : ∀ᶠ s in l, ∀ j, arrayNorm (F s j) ≤ CF j)
    (hopProper : ∀ r : Fin (min d (q+d)+1), 0 < r.val → r.val < d →
      Tendsto (fun s => ‖flatten (transportArray (leftSize r) (A s))‖) l (𝓝 0))
    (hopOld : ∀ (σ : Equiv.Perm (Fin (q+d))) j,
      (∃ i : Fin q, prefixPred (fun x => permutedTag tag σ x = j) i) →
      (∃ i : Fin d, suffixPred (fun x => permutedTag tag σ x = j) i) →
      Tendsto (fun s => ‖leftBlockMatrix (fun x => permutedTag tag σ x = j)
        (permutedFactors (F s) σ j)‖) l (𝓝 0))
    (hopNew : ∀ (σ : Equiv.Perm (Fin (q+d))) j,
      (∃ i : Fin d, suffixPred (fun x => permutedTag tag σ x = j) i) →
      (∃ i : Fin d, ¬suffixPred (fun x => permutedTag tag σ x = j) i) →
      Tendsto (fun s => ‖middleBlockMatrix (fun x => permutedTag tag σ x = j)
        (A s)‖) l (𝓝 0)) :
    Tendsto (fun s => ‖(∑ r, productTermL2 (A s) (symmetrize (labeledTensor tag (F s))) r) -
      (chaosL2 (appendTensor (A s) (labeledTensor tag (F s))) +
        wholeContributionL2 (A s) (freeFactor tag (F s)) (matchedFactor tag (F s)))‖)
      l (𝓝 0) := by
  let T := fun s => labeledTensor tag (F s)
  have ht : ∀ᶠ s in l, wordNorm (T s) ≤ ∏ j, CF j := by
    filter_upwards [hf] with s hs
    change arrayNorm (labeledTensor tag (F s)) ≤ _
    rw [arrayNorm_labeledTensor]
    exact Finset.prod_le_prod (fun j _ => Real.sqrt_nonneg _) (fun j _ => hs j)
  apply tendsto_primitive_mul_labeled_top_of_unmatched hd hA ha ht (reloc tag)
    (fun s => freeFactor tag (F s)) (fun s => matchedFactor tag (F s))
    (fun h σ => reloc_disjoint hd tag h σ) (fun s j v => labeledTensor_reloc tag (F s) j v)
    hopProper
  intro σ hσ
  refine tendsto_fullFixed_labeled_unmatched hd σ (permutedTag tag σ)
    (fun s => permutedFactors (F s) σ) (fun s z => labeledTensor_permute tag (F s) σ z)
    (unmatched_no_label tag σ hσ) hCA CF hCF ha ?_ (hopOld σ) (hopNew σ)
  filter_upwards [hf] with s hs j
  change arrayNorm (fun u => F s j (u ∘ permutedFiber tag σ j)) ≤ CF j
  rw [arrayNorm_relabel (permutedFiber tag σ j)]
  exact hs j
end Green17.SymmetricChaos
end
section
open Filter WithLp
open scoped BigOperators Topology Matrix.Norms.L2Operator InnerProductSpace
namespace Green17.SymmetricChaos
theorem primitive_tendsto_transport_flatten
    {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (U : Ultrafilter I) {d p r : ℕ} (hs : d = p+r) (hp : 0 < p) (hr : 0 < r)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (hA : HilbertUltra.familyClass _ U A ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U d))ᗮ) :
    Tendsto (fun i => ‖flatten (transportArray hs (A.val i).val.ofLp)‖)
      (U : Filter I) (𝓝 0) := by
  subst d
  exact primitive_grade_tendsto_flatten_zero ιs U hp hr A hA
def literalPrimitiveFactor
    {I J : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] {N : ℕ}
    (tag : Fin N → J) (D : J → ℕ) (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) (j : J) (z : {x // tag x = j} → ιs i) : ℝ :=
  ((B j).val i).val.ofLp (z ∘ enum j)
theorem primitive_wick_step
    {I J : Type*} [Fintype J] [DecidableEq J]
    (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (U : Ultrafilter I) {q d : ℕ} (hd : 0 < d)
    (tag : Fin (q+d) → J) (D : J → ℕ) (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (hA : HilbertUltra.familyClass _ U A ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U d))ᗮ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ) :
    let F := literalPrimitiveFactor ιs tag D enum B
    let a := fun i => (A.val i).val.ofLp
    Tendsto (fun i => ‖(∑ r, productTermL2 (a i) (symmetrize (labeledTensor tag (F i))) r) -
      (chaosL2 (appendTensor (a i) (labeledTensor tag (F i))) +
        wholeContributionL2 (a i) (freeFactor tag (F i)) (matchedFactor tag (F i)))‖)
      (U : Filter I) (𝓝 0) := by
  classical
  dsimp only
  obtain ⟨M,hM⟩ := A.property
  choose N hN using (fun j => (B j).property)
  refine tendsto_primitive_mul_literal_labeled hd tag (literalPrimitiveFactor ιs tag D enum B)
    (fun i => (A.val i).property) (CA := max M 0) (le_max_right _ _)
    (fun j => max (N j) 0) (fun j => le_max_right _ _) ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun i => by
      rw [wordNorm_eq_toLp_norm]
      exact (hM i).trans (le_max_left _ _)
  · exact Filter.Eventually.of_forall fun i j => by
      unfold literalPrimitiveFactor
      rw [arrayNorm_relabel (enum j)]
      change wordNorm ((B j).val i).val.ofLp ≤ _
      rw [wordNorm_eq_toLp_norm]
      exact (hN j i).trans (le_max_left _ _)
  · intro r hr hrd
    exact primitive_tendsto_transport_flatten ιs U (leftSize r) (by omega) hr A hA
  · intro σ j ho hi
    let e := (enum j).trans (permutedFiber tag σ j)
    exact primitive_tendsto_leftBlock ιs U (fun x => permutedTag tag σ x = j)
      ho hi e (B j) (hB j)
  · intro σ j ho hi
    exact primitive_tendsto_middleBlock ιs U (fun x => permutedTag tag σ x = j) ho hi A hA
end Green17.SymmetricChaos
end
section
open Matrix MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17
noncomputable def ternaryRoleGaussianMatrix (j : Fin 3) :
    Matrix ternaryPhaseSupport (Fin 2) ℝ :=
  fun a k => Real.sqrt ((ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a}) *
    ternaryNoiseScore k.succ (a.val j)
theorem ternaryPhase_role_sum (j : Fin 3) (g : Fin 3 → ℝ) :
    (∑ a : ternaryPhaseSupport,
      (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a} * g (a.val j)) =
      ∑ b, ternaryNoiseWeight b * g b := by
  classical
  let u := fun a : ternaryPhaseSupport =>
    (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a}
  change (∑ a, u a * g (a.val j)) = _
  calc
    _ = ∑ a : ternaryPhaseSupport, ∑ b : Fin 3, (if a.val j = b then u a else 0) * g b := by
      apply Finset.sum_congr rfl
      intro a _
      simp [ite_mul]
    _ = ∑ b : Fin 3, (∑ a : ternaryPhaseSupport, if a.val j = b then u a else 0) * g b := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp_rw [u, ternaryPhaseProbability_uniform_role]
theorem ternaryRoleGaussianGram (j l : Fin 3) (k m : Fin 2) :
    ((ternaryRoleGaussianMatrix j)ᵀ * ternaryRoleGaussianMatrix l) k m =
      ∑ a : ternaryPhaseSupport,
        (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a} *
          (ternaryNoiseScore k.succ (a.val j) * ternaryNoiseScore m.succ (a.val l)) := by
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.transpose_apply]
  unfold ternaryRoleGaussianMatrix
  let v := (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a}
  have hv : 0 ≤ v := measureReal_nonneg
  have h : (Real.sqrt v)^2 = v := Real.sq_sqrt hv
  change (Real.sqrt v * _) * (Real.sqrt v * _) = v * _
  calc
    _ = (Real.sqrt v)^2 *
        (ternaryNoiseScore k.succ (a.val j) * ternaryNoiseScore m.succ (a.val l)) := by ring
    _ = _ := by rw [h]
theorem ternaryRoleGaussian_isometry (j : Fin 3) :
    (ternaryRoleGaussianMatrix j)ᵀ * ternaryRoleGaussianMatrix j = 1 := by
  classical
  ext k m
  rw [ternaryRoleGaussianGram, ternaryPhase_role_sum j
    (fun x => ternaryNoiseScore k.succ x * ternaryNoiseScore m.succ x),
    ternaryNoiseScore_orthogonal, Matrix.one_apply]
  by_cases hm : k=m
  · subst m
    simp
  · have hs : k.succ ≠ m.succ := fun h => hm (Fin.succ_injective _ h)
    simp [hm, hs]
theorem ternaryRoleGaussian_discrete_mean (j : Fin 3) (k : Fin 2) :
    ∑ a : ternaryPhaseSupport,
      (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a} *
        ternaryNoiseScore k.succ (a.val j) = 0 := by
  rw [ternaryPhase_role_sum]
  have h := ternaryNoiseScore_orthogonal k.succ 0
  have h0 (a : Fin 3) : ternaryNoiseScore 0 a = 1 := by simp [ternaryNoiseScore]
  simpa only [h0, mul_one, if_neg (Fin.succ_ne_zero k)] using h
end Green17.PhaseHaar
end
section
open WithLp Filter MeasureTheory
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
variable {J : Type*} [Fintype J] [DecidableEq J] {q d : ℕ}
noncomputable def residualTag (tag : Fin (q+d) → J) (j : EqualGrade tag) :
    Fin q → {k // k ≠ j.val} :=
  fun x => otherTag tag j.val ((freeMap tag j).symm x)
noncomputable def residualFiber (tag : Fin (q+d) → J) (j : EqualGrade tag)
    (k : {k // k ≠ j.val}) :
    {x // tag x = k.val} ≃ {x : Fin q // residualTag tag j x = k} :=
  (otherFiberEquiv tag j.val k).trans <|
    (freeMap tag j).subtypeEquiv (fun x => by simp [residualTag])
noncomputable def residualFactor {ι : Type*} (tag : Fin (q+d) → J)
    (F : (j : J) → ({x // tag x = j} → ι) → ℝ)
    (j : EqualGrade tag) (k : {k // k ≠ j.val})
    (u : {x : Fin q // residualTag tag j x = k} → ι) : ℝ :=
  F k.val (u ∘ residualFiber tag j k)
theorem freeFactor_eq_labeledResidual {ι : Type*} (tag : Fin (q+d) → J)
    (F : (j : J) → ({x // tag x = j} → ι) → ℝ)
    (j : EqualGrade tag) (v : Fin q → ι) :
    freeFactor tag F j v = labeledTensor (residualTag tag j) (residualFactor tag F j) v := by
  unfold freeFactor remainingFactor labeledTensor residualFactor
  apply Finset.prod_congr rfl
  intro k _
  congr 1
theorem symmetric_reenumerate {ι : Type*} {D E : ℕ} (h : D=E)
    (g : Fin D ≃ Fin E) (A : (Fin D → ι) → ℝ) (hA : Symmetric A)
    (w : Fin E → ι) : A (w ∘ g) = transportArray h A w := by
  subst E
  exact hA w g
theorem matchedFactor_literalPrimitive
    {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)]
    (tag : Fin (q+d) → J) (D : J → ℕ) (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) (j : EqualGrade tag) (h : D j.val=d) :
    matchedFactor tag (literalPrimitiveFactor ιs tag D enum B i) j =
      transportArray h ((B j.val).val i).val.ofLp := by
  funext w
  change ((B j.val).val i).val.ofLp (w ∘ (enum j.val).trans (matchedMap tag j)) =
    transportArray h ((B j.val).val i).val.ofLp w
  exact symmetric_reenumerate h _ _ ((B j.val).val i).property w
theorem tendsto_primitiveCovariance
    {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)]
    (U : Ultrafilter I) {D : ℕ}
    (A B : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) D)) :
    Tendsto (fun i => (D.factorial : ℝ) *
      ∑ w, (A.val i).val.ofLp w * (B.val i).val.ofLp w) (U : Filter I)
      (𝓝 ((D.factorial : ℝ) * ⟪HilbertUltra.familyClass _ U A, HilbertUltra.familyClass _ U B⟫_ℝ)) := by
  have h := (HilbertUltra.tendsto_inner_familyClass _ U A B).const_mul (D.factorial : ℝ)
  convert h using 1
  funext i
  congr 1
  change (∑ w, (A.val i).val.ofLp w * (B.val i).val.ofLp w) =
    ⟪(A.val i).val, (B.val i).val⟫_ℝ
  rw [PiLp.inner_apply]
  simp [Real.inner_apply, mul_comm]
end Green17.SymmetricChaos
end
section
open WithLp
open scoped BigOperators
namespace Green17.SymmetricChaos
variable {J : Type*} {d e : ℕ}
def freshTag (tag : Fin e → J) (x : Fin (d+e)) : Unit ⊕ J :=
  Sum.elim (fun _ : Fin d => Sum.inl ()) (fun i => Sum.inr (tag i))
    (finSumFinEquiv.symm x)
@[simp] theorem freshTag_left (tag : Fin e → J) (i : Fin d) :
    freshTag tag (finSumFinEquiv (Sum.inl i : Fin d ⊕ Fin e)) = Sum.inl () := by
  simp [freshTag]
@[simp] theorem freshTag_right (tag : Fin e → J) (i : Fin e) :
    freshTag tag (finSumFinEquiv (Sum.inr i : Fin d ⊕ Fin e)) = Sum.inr (tag i) := by
  simp [freshTag]
noncomputable def freshFiber (tag : Fin e → J) :
    Fin d ≃ {x : Fin (d+e) // freshTag tag x = Sum.inl ()} :=
  Equiv.ofBijective
    (fun i => ⟨finSumFinEquiv (Sum.inl i : Fin d ⊕ Fin e), freshTag_left tag i⟩)
    ⟨by
      intro i j h
      exact Sum.inl.inj (finSumFinEquiv.injective (congrArg Subtype.val h)), by
      intro x
      obtain ⟨z,hz⟩ := finSumFinEquiv.surjective x.val
      cases z with
      | inl i => exact ⟨i, Subtype.ext hz⟩
      | inr i => have h := x.property; rw [← hz, freshTag_right] at h; cases h⟩
noncomputable def retainedFiber (tag : Fin e → J) (j : J) :
    {i // tag i = j} ≃ {x : Fin (d+e) // freshTag tag x = Sum.inr j} :=
  Equiv.ofBijective
    (fun i => ⟨finSumFinEquiv (Sum.inr i.val : Fin d ⊕ Fin e), by rw [freshTag_right, i.property]⟩)
    ⟨by
      intro i j h
      exact Subtype.ext (Sum.inr.inj (finSumFinEquiv.injective (congrArg Subtype.val h))), by
      intro x
      obtain ⟨z,hz⟩ := finSumFinEquiv.surjective x.val
      cases z with
      | inl i => have h := x.property; rw [← hz, freshTag_left] at h; cases h
      | inr i =>
        have h := x.property
        rw [← hz, freshTag_right] at h
        exact ⟨⟨i, Sum.inr.inj h⟩, Subtype.ext hz⟩⟩
noncomputable def freshFactors {ι : Type*} (tag : Fin e → J)
    (A : (Fin d → ι) → ℝ) (B : (j : J) → ({x // tag x = j} → ι) → ℝ) :
    (j : Unit ⊕ J) → ({x : Fin (d+e) // freshTag tag x = j} → ι) → ℝ
  | .inl () => fun f => A (f ∘ freshFiber tag)
  | .inr j => fun f => B j (f ∘ retainedFiber tag j)
theorem appendTensor_eq_labeledFresh {ι : Type*} [Fintype J]
    (tag : Fin e → J) (A : (Fin d → ι) → ℝ)
    (B : (j : J) → ({x // tag x = j} → ι) → ℝ) :
    appendTensor A (labeledTensor tag B) = labeledTensor (freshTag tag) (freshFactors tag A B) := by
  funext z
  obtain ⟨⟨u,v⟩,rfl⟩ := appendWordEquiv.surjective z
  change appendTensor A (labeledTensor tag B) (appendWord u v) = _
  rw [appendTensor_appendWord]
  conv_rhs => rw [labeledTensor, Fintype.prod_sum_type]
  change A u * (∏ j, B j (fun x => v x.val)) =
    (∏ j : Unit, freshFactors tag A B (Sum.inl j) (fun x => appendWord u v x.val)) *
    ∏ j, freshFactors tag A B (Sum.inr j) (fun x => appendWord u v x.val)
  simp only [Fintype.prod_unique]
  congr 1
  · change A u = A (fun i => appendWord u v (finSumFinEquiv (Sum.inl i : Fin d ⊕ Fin e)))
    congr 1
    funext i
    simp [appendWord]
  · apply Finset.prod_congr rfl
    intro j _
    change B j (fun x => v x.val) =
      B j (fun x => appendWord u v (finSumFinEquiv (Sum.inr x.val : Fin d ⊕ Fin e)))
    congr 1
    funext x
    simp [appendWord]
end Green17.SymmetricChaos
end
section
open MeasureTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
theorem chaosL2_coefficients_ae (A : (Fin d → ι) → ℝ) :
    (chaosL2 A : (ι → ℝ) → ℝ) =ᵐ[std ι] chaos A :=
  (memLp_chaos A).coeFn_toLp
theorem chaosL2_zero_array : chaosL2 (0 : (Fin d → ι) → ℝ) = 0 := by
  apply Lp.ext
  filter_upwards [chaosL2_coefficients_ae (0 : (Fin d → ι) → ℝ), Lp.coeFn_zero ℝ 2 (std ι)] with x hx h0
  rw [hx, h0]
  simp [chaos]
theorem chaosL2_add_arrays (A B : (Fin d → ι) → ℝ) :
    chaosL2 (A+B) = chaosL2 A + chaosL2 B := by
  apply Lp.ext
  filter_upwards [chaosL2_coefficients_ae (A+B), chaosL2_coefficients_ae A,
    chaosL2_coefficients_ae B, Lp.coeFn_add (chaosL2 A) (chaosL2 B)] with x h₀ h₁ h₂ h₃
  rw [h₀, h₃, Pi.add_apply, h₁, h₂]
  simp only [chaos, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem chaosL2_smul_array (a : ℝ) (A : (Fin d → ι) → ℝ) :
    chaosL2 (a • A) = a • chaosL2 A := by
  apply Lp.ext
  filter_upwards [chaosL2_coefficients_ae (a • A), chaosL2_coefficients_ae A,
    Lp.coeFn_smul a (chaosL2 A)] with x h₀ h₁ h₂
  rw [h₀, h₂, Pi.smul_apply, h₁]
  simp only [chaos, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
theorem chaosL2_sum_arrays {T : Type*} (s : Finset T) (A : T → (Fin d → ι) → ℝ) :
    chaosL2 (∑ t ∈ s, A t) = ∑ t ∈ s, chaosL2 (A t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (chaosL2_zero_array (ι := ι) (d := d))
  | @insert t s ht ih => rw [Finset.sum_insert ht, Finset.sum_insert ht, chaosL2_add_arrays, ih]
theorem chaosL2_transport_array {e : ℕ} (h : d=e) (A : (Fin d → ι) → ℝ) :
    chaosL2 (transportArray h A) = chaosL2 A := by
  subst e
  rfl
end Green17.SymmetricChaos
end
section
open WithLp MeasureTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
variable {J : Type*} {ι : Type*} {N M : ℕ}
theorem chaos_slotPermutation [Fintype ι] [DecidableEq ι]
    (T : (Fin N → ι) → ℝ) (σ : Equiv.Perm (Fin N)) (x : ι → ℝ) :
    chaos (fun z => T (z ∘ σ)) x = chaos T x := by
  unfold chaos
  calc
    _ = ∑ u, T (u ∘ σ) * HermiteProduct.raw (multiplicity (u ∘ σ)) x := by
      apply Finset.sum_congr rfl
      intro u _
      rw [multiplicity_comp]
    _ = _ := sum_wordPerm (fun u => T u * HermiteProduct.raw (multiplicity u) x) σ
theorem chaosL2_slotPermutation [Fintype ι] [DecidableEq ι]
    (T : (Fin N → ι) → ℝ) (σ : Equiv.Perm (Fin N)) :
    chaosL2 (fun z => T (z ∘ σ)) = chaosL2 T := by
  apply Lp.ext
  filter_upwards [chaosL2_coefficients_ae (fun z => T (z ∘ σ)), chaosL2_coefficients_ae T]
    with x h₁ h₂
  rw [h₁,h₂,chaos_slotPermutation]
theorem ofFiberEquiv_on_fiber {X Y J : Type*} {tag : X → J} {tag' : Y → J}
    (h : ∀ j, {x // tag x = j} ≃ {y // tag' y = j}) (j : J)
    (x : {x // tag x = j}) :
    Equiv.ofFiberEquiv h x.val = (h j x).val := by
  rcases x with ⟨x,hx⟩
  subst j
  rfl
def literalTensorOfArrays [Fintype J]
    (tag : Fin N → J) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (A : ∀ j, (Fin (D j) → ι) → ℝ) :
    (Fin N → ι) → ℝ :=
  labeledTensor tag (fun j z => A j (z ∘ enum j))
theorem literalTensorOfArrays_reindex [Fintype J]
    (tag : Fin N → J) (tag' : Fin M → J) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (enum' : ∀ j, Fin (D j) ≃ {x // tag' x = j})
    (A : ∀ j, (Fin (D j) → ι) → ℝ) (z : Fin M → ι) :
    literalTensorOfArrays tag D enum A
      (z ∘ Equiv.ofFiberEquiv (fun j => (enum j).symm.trans (enum' j))) =
    literalTensorOfArrays tag' D enum' A z := by
  unfold literalTensorOfArrays labeledTensor
  apply Finset.prod_congr rfl
  intro j _
  apply congrArg (A j)
  funext k
  change z (Equiv.ofFiberEquiv (fun j => (enum j).symm.trans (enum' j)) (enum j k).val) =
    z (enum' j k).val
  rw [ofFiberEquiv_on_fiber (fun j => (enum j).symm.trans (enum' j)) j (enum j k)]
  simp
theorem chaosL2_literalTensor_layout [Fintype J] [Fintype ι] [DecidableEq ι]
    (tag : Fin N → J) (tag' : Fin M → J) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (enum' : ∀ j, Fin (D j) ≃ {x // tag' x = j})
    (A : ∀ j, (Fin (D j) → ι) → ℝ) :
    chaosL2 (literalTensorOfArrays tag D enum A) = chaosL2 (literalTensorOfArrays tag' D enum' A) := by
  let e := Equiv.ofFiberEquiv (fun j => (enum j).symm.trans (enum' j))
  have hn : N=M := by simpa using (Fintype.card_congr e)
  subst M
  have h : (fun z => literalTensorOfArrays tag D enum A (z ∘ e)) =
      literalTensorOfArrays tag' D enum' A := by
    funext z
    exact literalTensorOfArrays_reindex tag tag' D enum enum' A z
  rw [← h, chaosL2_slotPermutation]
end Green17.SymmetricChaos
end
section
open MeasureTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct
variable {J ι : Type*} [Fintype J]
abbrev WickTotalSlots (D : J → ℕ) := Fintype.card (Σ j, Fin (D j))
noncomputable def canonicalWickTag (D : J → ℕ) (i : Fin (WickTotalSlots D)) : J :=
  ((Fintype.equivFin (Σ j, Fin (D j))).symm i).fst
noncomputable def canonicalWickFiber (D : J → ℕ) (j : J) :
    Fin (D j) ≃ {i // canonicalWickTag D i = j} :=
  let e := Fintype.equivFin (Σ j, Fin (D j))
  Equiv.ofBijective (fun k => ⟨e ⟨j,k⟩, by
    change (e.symm (e ⟨j,k⟩)).fst = j
    rw [e.symm_apply_apply]⟩)
    ⟨by
      intro a b h
      have hs := e.injective (congrArg Subtype.val h)
      exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2, by
      intro x
      obtain ⟨⟨j',k⟩,hk⟩ := e.surjective x.val
      have hs : j' = j := by
        have ht := x.property
        change (e.symm x.val).fst = j at ht
        rwa [← hk, e.symm_apply_apply] at ht
      subst j'
      exact ⟨k, Subtype.ext hk⟩⟩
noncomputable def canonicalWickArray (D : J → ℕ)
    (A : ∀ j, (Fin (D j) → ι) → ℝ) : (Fin (WickTotalSlots D) → ι) → ℝ :=
  literalTensorOfArrays (canonicalWickTag D) D (canonicalWickFiber D) A
variable [Fintype ι] [DecidableEq ι]
noncomputable def canonicalWickL2 (D : J → ℕ)
    (A : ∀ j, (Fin (D j) → ι) → ℝ) : (ι → ℝ) →₂[std ι] ℝ :=
  chaosL2 (canonicalWickArray D A)
theorem chaosL2_literalTensor_eq_canonical {N : ℕ} (tag : Fin N → J) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (A : ∀ j, (Fin (D j) → ι) → ℝ) :
    chaosL2 (literalTensorOfArrays tag D enum A) = canonicalWickL2 D A :=
  chaosL2_literalTensor_layout tag (canonicalWickTag D) D enum (canonicalWickFiber D) A
end Green17.SymmetricChaos
end
section
open MeasureTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι J : Type*} {d e q : ℕ} [Fintype J]
def wickFreshDegrees (d : ℕ) (D : J → ℕ) : Unit ⊕ J → ℕ :=
  Sum.elim (fun _ => d) D
def wickFreshArrays (A : (Fin d → ι) → ℝ) (D : J → ℕ)
    (B : ∀ j, (Fin (D j) → ι) → ℝ) :
    (j : Unit ⊕ J) → (Fin (wickFreshDegrees d D j) → ι) → ℝ
  | .inl _ => A
  | .inr j => B j
noncomputable def wickFreshEnumeration (tag : Fin e → J) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j}) :
    (j : Unit ⊕ J) → Fin (wickFreshDegrees d D j) ≃
      {x : Fin (d+e) // freshTag tag x = j}
  | .inl () => freshFiber tag
  | .inr j => (enum j).trans (retainedFiber tag j)
theorem wickFreshFactors_eq (tag : Fin e → J) (A : (Fin d → ι) → ℝ) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j}) (B : ∀ j, (Fin (D j) → ι) → ℝ) :
    freshFactors tag A (fun j z => B j (z ∘ enum j)) =
      fun j z => wickFreshArrays A D B j (z ∘ wickFreshEnumeration tag D enum j) := by
  funext j z
  rcases j with ⟨⟩ | j
  · rfl
  · rfl
theorem chaosL2_append_eq_canonicalFresh [Fintype ι] [DecidableEq ι]
    (tag : Fin e → J) (A : (Fin d → ι) → ℝ) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j}) (B : ∀ j, (Fin (D j) → ι) → ℝ) :
    chaosL2 (appendTensor A (literalTensorOfArrays tag D enum B)) =
      canonicalWickL2 (wickFreshDegrees d D) (wickFreshArrays A D B) := by
  unfold literalTensorOfArrays
  rw [appendTensor_eq_labeledFresh, wickFreshFactors_eq]
  exact chaosL2_literalTensor_eq_canonical (freshTag tag) (wickFreshDegrees d D)
    (wickFreshEnumeration tag D enum) (wickFreshArrays A D B)
variable [DecidableEq J]
noncomputable def wickResidualEnumeration (tag : Fin (q+d) → J)
    (D : J → ℕ) (enum : ∀ j, Fin (D j) ≃ {x // tag x = j}) (j : EqualGrade tag)
    (k : {k // k ≠ j.val}) : Fin (D k.val) ≃ {v // residualTag tag j v = k} :=
  (enum k.val).trans (residualFiber tag j k)
theorem chaosL2_free_eq_canonicalResidual [Fintype ι] [DecidableEq ι]
    (tag : Fin (q+d) → J) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (B : ∀ j, (Fin (D j) → ι) → ℝ) (j : EqualGrade tag) :
    chaosL2 (freeFactor tag (fun k z => B k (z ∘ enum k)) j) =
      canonicalWickL2 (fun k : {k // k ≠ j.val} => D k.val)
        (fun k => B k.val) := by
  have hf : freeFactor tag (fun k z => B k (z ∘ enum k)) j =
      literalTensorOfArrays (residualTag tag j) (fun k => D k.val)
        (wickResidualEnumeration tag D enum j) (fun k => B k.val) := by
    funext v
    rw [freeFactor_eq_labeledResidual]
    rfl
  rw [hf, chaosL2_literalTensor_eq_canonical]
theorem oldDegree_eq_matched (tag : Fin (q+d) → J) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j}) (j : EqualGrade tag) :
    D j.val = d := by
  simpa only [Fintype.card_fin, j.property] using Fintype.card_congr (enum j.val)
theorem norm_canonicalWickL2_le [Fintype ι] [DecidableEq ι] (D : J → ℕ)
    (A : ∀ j, (Fin (D j) → ι) → ℝ) (C : J → ℝ)
    (hC : ∀ j, wordNorm (A j) ≤ C j) :
    ‖canonicalWickL2 D A‖ ≤ Real.sqrt ((WickTotalSlots D).factorial : ℝ) * ∏ j, C j := by
  apply (norm_chaosL2_le _).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  change arrayNorm (literalTensorOfArrays (canonicalWickTag D) D (canonicalWickFiber D) A) ≤ _
  unfold literalTensorOfArrays
  rw [arrayNorm_labeledTensor]
  apply Finset.prod_le_prod
  · exact fun j _ => Real.sqrt_nonneg _
  · intro j _
    rw [arrayNorm_relabel (canonicalWickFiber D j)]
    exact hC j
end Green17.SymmetricChaos
end
section
open scoped BigOperators
namespace Green17.SymmetricChaos
variable {J K ι : Type*} [Fintype J] [Fintype K] [Fintype ι] [DecidableEq ι]
theorem canonicalWickL2_equiv (e : J ≃ K) (D : J → ℕ)
    (A : ∀ j, (Fin (D j) → ι) → ℝ) :
    canonicalWickL2 D A = canonicalWickL2 (fun k => D (e.symm k)) (fun k => A (e.symm k)) := by
  let tag := canonicalWickTag D
  let t : Fin (WickTotalSlots D) → K := fun x => e (tag x)
  let f (k : K) : {x // tag x = e.symm k} ≃ {x // t x = k} :=
    (Equiv.refl _).subtypeEquiv (fun x => by
      change tag x = e.symm k ↔ e (tag x) = k
      exact ⟨fun h => by rw [h,e.apply_symm_apply], fun h => e.injective (h.trans (e.apply_symm_apply k).symm)⟩)
  let enum (k : K) : Fin (D (e.symm k)) ≃ {x // t x=k} :=
    (canonicalWickFiber D (e.symm k)).trans (f k)
  have h : canonicalWickArray D A =
      literalTensorOfArrays t (fun k => D (e.symm k)) enum (fun k => A (e.symm k)) := by
    funext z
    unfold canonicalWickArray literalTensorOfArrays labeledTensor
    apply Fintype.prod_equiv e
    intro j
    have hk : e.symm (e j) = j := e.symm_apply_apply j
    change A j (fun p => z (canonicalWickFiber D j p).val) =
      A (e.symm (e j)) (fun p => z (canonicalWickFiber D (e.symm (e j)) p).val)
    rw [hk]
  unfold canonicalWickL2 at ⊢
  rw [h]
  exact chaosL2_literalTensor_eq_canonical t _ enum _
end Green17.SymmetricChaos
end
section
open scoped BigOperators
namespace Green17.SymmetricChaos
variable {J : Type*}
noncomputable def covarianceWick (K : J → J → ℝ) (x : J → ℝ) : List J → ℝ
  | [] => 1
  | a :: L => x a * covarianceWick K x L -
      ∑ j : Fin L.length, K a (L.get j) * covarianceWick K x (L.eraseIdx j.val)
termination_by L => L.length
decreasing_by
  all_goals simp only [List.length_cons, List.length_eraseIdx]
  all_goals first | omega | (split <;> omega)
@[simp] theorem covarianceWick_nil (K : J → J → ℝ) (x : J → ℝ) :
    covarianceWick K x [] = 1 := by rw [covarianceWick]
theorem covarianceWick_cons (K : J → J → ℝ) (x : J → ℝ) (a : J) (L : List J) :
    covarianceWick K x (a :: L) = x a * covarianceWick K x L -
      ∑ j : Fin L.length, K a (L.get j) * covarianceWick K x (L.eraseIdx j.val) := by
  rw [covarianceWick]
end Green17.SymmetricChaos
end
section
namespace Green17.SymmetricChaos
variable {J : Type*}
def wkErasePosition (L : List J) (j : Fin L.length)
    (k : Fin (L.eraseIdx j.val).length) : {i : Fin L.length // i ≠ j} :=
  let n := if k.val < j.val then k.val else k.val + 1
  have hlen : (L.eraseIdx j.val).length = L.length-1 := by
    rw [List.length_eraseIdx, if_pos j.isLt]
  ⟨⟨n, by dsimp [n]; split <;> omega⟩, by
    intro h
    have he := congrArg Fin.val h
    dsimp [n] at he
    split at he <;> omega⟩
noncomputable def wkErasePositionEquiv (L : List J) (j : Fin L.length) :
    Fin (L.eraseIdx j.val).length ≃ {i : Fin L.length // i ≠ j} :=
  Equiv.ofBijective (wkErasePosition L j) ⟨by
    intro k l h
    have he : (if k.val < j.val then k.val else k.val+1) =
        (if l.val < j.val then l.val else l.val+1) :=
      congrArg (fun x : {i : Fin L.length // i ≠ j} => x.val.val) h
    apply Fin.ext
    split at he <;> split at he <;> omega, by
    intro i
    have hneq : i.val.val ≠ j.val := fun h => i.property (Fin.ext h)
    have hlen : (L.eraseIdx j.val).length = L.length - 1 := by
      rw [List.length_eraseIdx, if_pos j.isLt]
    let k := if i.val.val < j.val then i.val.val else i.val.val-1
    have hk : k < (L.eraseIdx j.val).length := by
      rw [hlen]
      dsimp [k]
      have h := i.val.isLt
      split <;> omega
    refine ⟨⟨k,hk⟩, Subtype.ext (Fin.ext ?_)⟩
    change (if k < j.val then k else k+1) = i.val.val
    by_cases h : i.val.val < j.val
    · simp only [k, if_pos h]
    · have h' : ¬ i.val.val-1 < j.val := by omega
      simp only [k, if_neg h, if_neg h']
      omega⟩
theorem wkErasePosition_get (L : List J) (j : Fin L.length)
    (k : Fin (L.eraseIdx j.val).length) :
    (L.eraseIdx j.val).get k = L.get (wkErasePositionEquiv L j k).val := by
  change (L.eraseIdx j.val)[k.val] = L[(wkErasePosition L j k).val.val]
  by_cases h : k.val < j.val
  · rw [List.getElem_eraseIdx_of_lt k.isLt h]
    have hval : (wkErasePosition L j k).val.val = k.val := if_pos h
    exact congrArg (fun i : Fin L.length => L.get i) (Fin.ext hval.symm)
  · rw [List.getElem_eraseIdx_of_ge k.isLt (Nat.le_of_not_gt h)]
    have hval : (wkErasePosition L j k).val.val = k.val+1 := if_neg h
    exact congrArg (fun i : Fin L.length => L.get i) (Fin.ext hval.symm)
end Green17.SymmetricChaos
end
section
open MeasureTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct
variable {J K ι : Type*} [Fintype ι] [DecidableEq ι]
theorem canonicalWickL2_degrees_congr [Fintype J] {D E : J → ℕ}
    (h : ∀ j, D j = E j) (A : ∀ j, (Fin (D j) → ι) → ℝ)
    (B : ∀ j, (Fin (E j) → ι) → ℝ) (hB : ∀ j, transportArray (h j) (A j) = B j) :
    canonicalWickL2 D A = canonicalWickL2 E B := by
  have heq : D=E := funext h
  subst E
  have hAB : A=B := funext (fun j => hB j)
  rw [hAB]
theorem canonicalWickL2_equiv_to [Fintype J] [Fintype K] (e : J ≃ K) (D : K → ℕ)
    (A : ∀ k, (Fin (D k) → ι) → ℝ) :
    canonicalWickL2 (fun j => D (e j)) (fun j => A (e j)) = canonicalWickL2 D A :=
  (canonicalWickL2_equiv e.symm D A).symm
def wickConsPositionEquiv {a : J} (L : List J) :
    Unit ⊕ Fin L.length ≃ Fin (a::L).length where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl ()) (fun j => .inr j)
  left_inv x := by rcases x with ⟨⟩ | i <;> simp
  right_inv x := by refine Fin.cases ?_ (fun j => ?_) x <;> simp
noncomputable def canonicalListWickL2 (D : J → ℕ)
    (A : ∀ j, (Fin (D j) → ι) → ℝ) (L : List J) : (ι → ℝ) →₂[std ι] ℝ :=
  canonicalWickL2 (fun i : Fin L.length => D (L.get i)) (fun i => A (L.get i))
theorem canonicalListWick_cons (D : J → ℕ) (A : ∀ j, (Fin (D j) → ι) → ℝ)
    (a : J) (L : List J) :
    canonicalWickL2 (wickFreshDegrees (D a) (fun i : Fin L.length => D (L.get i)))
      (wickFreshArrays (A a) _ (fun i => A (L.get i))) =
      canonicalListWickL2 D A (a::L) := by
  let e := wickConsPositionEquiv (a := a) L
  unfold canonicalListWickL2
  rw [← canonicalWickL2_equiv_to e]
  apply canonicalWickL2_degrees_congr
  · rintro (⟨⟩|k) <;> rfl
  · rintro (⟨⟩|k) <;> rfl
theorem transportArray_label {D : J → ℕ} (A : ∀ j, (Fin (D j) → ι) → ℝ)
    {a b : J} (h : a=b) :
    transportArray (congrArg D h) (A a) = A b := by subst b; rfl
theorem canonicalListWick_erase (D : J → ℕ) (A : ∀ j, (Fin (D j) → ι) → ℝ)
    (L : List J) (j : Fin L.length) :
    canonicalWickL2 (fun k : {k : Fin L.length // k ≠ j} => D (L.get k.val))
      (fun k => A (L.get k.val)) =
      canonicalListWickL2 D A (L.eraseIdx j.val) := by
  let e := wkErasePositionEquiv L j
  unfold canonicalListWickL2
  rw [← canonicalWickL2_equiv_to e.symm]
  have hl (k : {k : Fin L.length // k ≠ j}) :
      L.get k.val = (L.eraseIdx j.val).get (e.symm k) := by
    have h := (wkErasePosition_get L j (e.symm k)).symm
    rw [show wkErasePositionEquiv L j (e.symm k) = k from e.apply_symm_apply k] at h
    exact h
  exact canonicalWickL2_degrees_congr (fun k => congrArg D (hl k)) _ _
    (fun k => transportArray_label A (hl k))
end Green17.SymmetricChaos
end
section
open Filter WithLp
open scoped BigOperators Topology Matrix.Norms.L2Operator InnerProductSpace
namespace Green17.SymmetricChaos
theorem primitive_wick_step_shorter
    {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (U : Ultrafilter I) {d e : ℕ} (he : e < d)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (hA : HilbertUltra.familyClass _ U A ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U d))ᗮ)
    (T : ∀ i, (Fin e → ιs i) → ℝ) (C : ℝ)
    (ht : ∀ᶠ i in (U : Filter I), wordNorm (T i) ≤ C) :
    Tendsto (fun i =>
      ‖(∑ r : Fin (min d e + 1), productTermL2 (A.val i).val.ofLp (symmetrize (T i)) r) -
        chaosL2 (appendTensor (A.val i).val.ofLp (T i))‖) (U : Filter I) (𝓝 0) := by
  classical
  let P : Finset (Fin (min d e+1)) := Finset.univ.erase 0
  obtain ⟨C₀,hC₀⟩ := A.property
  have ha : ∀ᶠ i in (U : Filter I), wordNorm (A.val i).val.ofLp ≤ C₀ :=
    Filter.Eventually.of_forall fun i => by
      rw [wordNorm_eq_toLp_norm]
      exact hC₀ i
  have ht' : ∀ᶠ i in (U : Filter I), wordNorm (symmetrize (T i)) ≤ C :=
    ht.mono fun i h => (wordNorm_symmetrize_le _).trans h
  have hh := tendsto_product_minus_survivors
    (A := fun i => (A.val i).val.ofLp) (B := fun i => symmetrize (T i)) ha ht' P
    (fun r hr => Or.inl (by
      have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
      have hr0' : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
      have hrd : r.val ≤ e := (Nat.lt_succ_iff.mp r.isLt).trans (min_le_right d e)
      exact primitive_tendsto_transport_flatten ιs U (leftSize r) (by omega) (by omega) A hA))
  have hp : (Finset.univ \ P) = ({0} : Finset (Fin (min d e+1))) := by
    ext r
    simp [P]
  convert hh using 1
  funext i
  rw [hp, Finset.sum_singleton, productTerm_zero, chaosL2_appendTensor_symmetrize_right]
end Green17.SymmetricChaos
end
section
open Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
variable {I J : Type*} [Fintype J] [DecidableEq J]
variable (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
def transportGradeFamilies {d e : ℕ} (h : d=e)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d)) :
    HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) e) :=
  h ▸ A
noncomputable def primitiveCovarianceEval {d e : ℕ} (h : e=d)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (B : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) e)) (i : I) : ℝ :=
  (d.factorial : ℝ) * ∑ w, (A.val i).val.ofLp w * (transportArray h (B.val i).val.ofLp) w
noncomputable def primitiveCovarianceLimit (U : Ultrafilter I) {d e : ℕ} (h : e=d)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (B : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) e)) : ℝ :=
  (d.factorial : ℝ) * ⟪HilbertUltra.familyClass _ U A,
    HilbertUltra.familyClass _ U (transportGradeFamilies ιs h B)⟫_ℝ
theorem primitiveCovarianceEval_tendsto (U : Ultrafilter I) {d e : ℕ} (h : e=d)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (B : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) e)) :
    Tendsto (primitiveCovarianceEval ιs h A B) (U : Filter I)
      (𝓝 (primitiveCovarianceLimit ιs U h A B)) := by
  subst e
  exact tendsto_primitiveCovariance ιs U A B
theorem canonical_primitive_wick_step
    (U : Ultrafilter I) {q d : ℕ} (hd : 0 < d)
    (tag : Fin (q+d) → J) (D : J → ℕ) (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (hA : HilbertUltra.familyClass _ U A ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U d))ᗮ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ) :
    let a := fun i => (A.val i).val.ofLp
    let b := fun i j => ((B j).val i).val.ofLp
    Tendsto (fun i =>
      ‖(∑ r : Fin (min d (q+d)+1), productTermL2 (a i)
          (symmetrize (literalTensorOfArrays tag D enum (b i))) r) -
        (canonicalWickL2 (wickFreshDegrees d D) (wickFreshArrays (a i) D (b i)) +
          ∑ j : EqualGrade tag, primitiveCovarianceEval ιs (oldDegree_eq_matched tag D enum j)
            A (B j.val) i • canonicalWickL2 (fun k : {k // k ≠ j.val} => D k.val)
              (fun k => b i k.val))‖) (U : Filter I) (𝓝 0) := by
  dsimp only
  have h := primitive_wick_step ιs U hd tag D enum A hA B hB
  convert h using 1
  funext i
  have hf : (fun j z => ((B j).val i).val.ofLp (z ∘ enum j)) =
      literalPrimitiveFactor ιs tag D enum B i := rfl
  rw [← chaosL2_append_eq_canonicalFresh tag _ D enum]
  have hwhole :
      wholeContributionL2 (A.val i).val.ofLp
        (freeFactor tag (literalPrimitiveFactor ιs tag D enum B i))
        (matchedFactor tag (literalPrimitiveFactor ιs tag D enum B i)) =
      ∑ j : EqualGrade tag, primitiveCovarianceEval ιs (oldDegree_eq_matched tag D enum j)
        A (B j.val) i • canonicalWickL2 (fun k : {k // k ≠ j.val} => D k.val)
          (fun k => ((B k.val).val i).val.ofLp) := by
    unfold wholeContributionL2
    apply Finset.sum_congr rfl
    intro j _
    rw [matchedFactor_literalPrimitive ιs tag D enum B i j (oldDegree_eq_matched tag D enum j)]
    rw [← hf, chaosL2_free_eq_canonicalResidual tag D enum]
    rfl
  rw [hwhole]
  rfl
end Green17.SymmetricChaos
end
section
open Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
variable {I J : Type*} [Fintype J] [DecidableEq J]
variable (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
theorem canonical_primitive_wick_step_limit
    (U : Ultrafilter I) {q d : ℕ} (hd : 0 < d)
    (tag : Fin (q+d) → J) (D : J → ℕ) (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (hA : HilbertUltra.familyClass _ U A ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U d))ᗮ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ) :
    let a := fun i => (A.val i).val.ofLp
    let b := fun i j => ((B j).val i).val.ofLp
    Tendsto (fun i =>
      ‖(∑ r : Fin (min d (q+d)+1), productTermL2 (a i)
          (symmetrize (literalTensorOfArrays tag D enum (b i))) r) -
        (canonicalWickL2 (wickFreshDegrees d D) (wickFreshArrays (a i) D (b i)) +
          ∑ j : EqualGrade tag, primitiveCovarianceLimit ιs U (oldDegree_eq_matched tag D enum j)
            A (B j.val) • canonicalWickL2 (fun k : {k // k ≠ j.val} => D k.val)
              (fun k => b i k.val))‖) (U : Filter I) (𝓝 0) := by
  dsimp only
  let c : EqualGrade tag → I → ℝ := fun j =>
    primitiveCovarianceEval ιs (oldDegree_eq_matched tag D enum j) A (B j.val)
  let L : EqualGrade tag → ℝ := fun j =>
    primitiveCovarianceLimit ιs U (oldDegree_eq_matched tag D enum j) A (B j.val)
  let R (i : I) (j : EqualGrade tag) :=
    canonicalWickL2 (fun k : {k // k ≠ j.val} => D k.val)
      (fun k => ((B k.val).val i).val.ofLp)
  choose C hC using (fun j => (B j).property)
  have hR (j : EqualGrade tag) :
      ∃ K : ℝ, ∀ i, ‖R i j‖ ≤ K := by
    refine ⟨Real.sqrt ((WickTotalSlots (fun k : {k // k ≠ j.val} => D k.val)).factorial : ℝ) *
      ∏ k : {k // k ≠ j.val}, C k.val, fun i => ?_⟩
    apply norm_canonicalWickL2_le
    intro k
    rw [wordNorm_eq_toLp_norm]
    exact hC k.val i
  have hsmall (j : EqualGrade tag) : Tendsto
      (fun i => ‖(c j i - L j) • R i j‖) (U : Filter I) (𝓝 0) := by
    obtain ⟨K,hK⟩ := hR j
    have hcv : Tendsto (c j) (U : Filter I) (𝓝 (L j)) :=
      primitiveCovarianceEval_tendsto ιs U (oldDegree_eq_matched tag D enum j) A (B j.val)
    have hu : Tendsto (fun i => ‖c j i - L j‖ * K) (U : Filter I) (𝓝 0) := by
      simpa only [sub_self, norm_zero, zero_mul] using ((hcv.sub_const (L j)).norm).mul_const K
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (Filter.Eventually.of_forall fun i => ?_) hu
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hK i) (norm_nonneg _)
  have hs : Tendsto (fun i => ∑ j, ‖(c j i - L j) • R i j‖) (U : Filter I) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => hsmall j)
  have h := canonical_primitive_wick_step ιs U hd tag D enum A hA B hB
  have hh := h.add hs
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [zero_add] using hh)
  exact Filter.Eventually.of_forall fun i => by
    let X := ∑ r : Fin (min d (q+d)+1), productTermL2 (A.val i).val.ofLp
      (symmetrize (literalTensorOfArrays tag D enum (fun j => ((B j).val i).val.ofLp))) r
    let T := canonicalWickL2 (wickFreshDegrees d D)
      (wickFreshArrays (A.val i).val.ofLp D (fun j => ((B j).val i).val.ofLp))
    change ‖X - (T + ∑ j, L j • R i j)‖ ≤
      ‖X - (T + ∑ j, c j i • R i j)‖ + ∑ j, ‖(c j i - L j) • R i j‖
    have he : X - (T + ∑ j, L j • R i j) =
        (X - (T + ∑ j, c j i • R i j)) + ∑ j, (c j i - L j) • R i j := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
end Green17.SymmetricChaos
end
section
open Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
variable {I J : Type*}
variable (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
noncomputable def primitiveListCovariance (U : Ultrafilter I) (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (a b : J) : ℝ :=
  if h : D b = D a then primitiveCovarianceLimit ιs U h (B a) (B b) else 0
theorem slot_degree_le_total (D : J → ℕ) (L : List J) {e : ℕ}
    (tag : Fin e → Fin L.length)
    (enum : ∀ j, Fin (D (L.get j)) ≃ {x // tag x = j}) (j : Fin L.length) :
    D (L.get j) ≤ e := by
  have h := Fintype.card_le_of_injective (fun x => (enum j x).val)
    (fun _ _ h => (enum j).injective (Subtype.ext h))
  simpa only [Fintype.card_fin] using h
theorem primitiveListMatchedSum (U : Ultrafilter I) (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (a : J) (L : List J) {q : ℕ} (tag : Fin (q+D a) → Fin L.length)
    (enum : ∀ j, Fin (D (L.get j)) ≃ {x // tag x = j}) (i : I) :
    (∑ j : EqualGrade tag, primitiveCovarianceLimit ιs U
        (oldDegree_eq_matched tag (fun k => D (L.get k)) enum j) (B a) (B (L.get j.val)) •
        canonicalWickL2 (fun k : {k : Fin L.length // k ≠ j.val} => D (L.get k.val))
          (fun k => ((B (L.get k.val)).val i).val.ofLp)) =
      ∑ j : Fin L.length, primitiveListCovariance ιs U D B a (L.get j) •
        canonicalListWickL2 D (fun b => ((B b).val i).val.ofLp) (L.eraseIdx j.val) := by
  classical
  let V := fun j : Fin L.length =>
    primitiveListCovariance ιs U D B a (L.get j) •
      canonicalListWickL2 D (fun b => ((B b).val i).val.ofLp) (L.eraseIdx j.val)
  have hf (j : Fin L.length) : Fintype.card {x // tag x = j} = D (L.get j) := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr (enum j)).symm
  calc
    _ = ∑ j : EqualGrade tag, V j.val := by
      apply Finset.sum_congr rfl
      intro j _
      rw [canonicalListWick_erase D (fun b => ((B b).val i).val.ofLp) L j.val]
      unfold V primitiveListCovariance
      rw [dif_pos (oldDegree_eq_matched tag (fun k => D (L.get k)) enum j)]
    _ = ∑ j, if Fintype.card {x // tag x = j} = D a then V j else 0 := by
      have h := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (Fin L.length)))
        (p := fun j => Fintype.card {x // tag x = j} = D a) V
      simpa only [Finset.subtype_univ, Finset.sum_filter] using h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      change (if _ then V j else 0) = V j
      by_cases hj : D (L.get j) = D a
      · rw [hf, if_pos hj]
      · rw [hf, if_neg hj]
        change 0 = primitiveListCovariance ιs U D B a (L.get j) • _
        unfold primitiveListCovariance
        rw [dif_neg hj, zero_smul]
theorem primitiveList_wick_step_layout
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (a : J) (L : List J) {e : ℕ} (tag : Fin e → Fin L.length)
    (enum : ∀ j, Fin (D (L.get j)) ≃ {x // tag x = j}) :
    let f := fun i j => ((B j).val i).val.ofLp
    Tendsto (fun i => ‖(∑ r : Fin (min (D a) e+1), productTermL2 (f i a)
      (symmetrize (literalTensorOfArrays tag (fun j => D (L.get j)) enum
        (fun j => f i (L.get j)))) r) -
      (canonicalListWickL2 D (f i) (a::L) +
        ∑ j : Fin L.length, primitiveListCovariance ιs U D B a (L.get j) •
          canonicalListWickL2 D (f i) (L.eraseIdx j.val))‖) (U : Filter I) (𝓝 0) := by
  classical
  dsimp only
  by_cases hs : e < D a
  · let T := fun i => literalTensorOfArrays tag (fun j => D (L.get j)) enum
      (fun j => ((B (L.get j)).val i).val.ofLp)
    choose C hC using (fun j : Fin L.length => (B (L.get j)).property)
    have hT : ∀ᶠ i in (U : Filter I), wordNorm (T i) ≤ ∏ j, C j := by
      filter_upwards with i
      change arrayNorm (T i) ≤ _
      unfold T literalTensorOfArrays
      rw [arrayNorm_labeledTensor]
      apply Finset.prod_le_prod (fun j _ => Real.sqrt_nonneg _)
      intro j _
      change arrayNorm (fun z => ((B (L.get j)).val i).val.ofLp (z ∘ enum j)) ≤ C j
      rw [arrayNorm_relabel (enum j)]
      change wordNorm ((B (L.get j)).val i).val.ofLp ≤ C j
      rw [wordNorm_eq_toLp_norm]
      exact hC j i
    have h := primitive_wick_step_shorter ιs U hs (B a) (hB a) T _ hT
    convert h using 1
    funext i
    have hc (j : Fin L.length) : primitiveListCovariance ιs U D B a (L.get j) = 0 := by
      have hh := slot_degree_le_total D L tag enum j
      unfold primitiveListCovariance
      rw [dif_neg (by omega)]
    simp only [hc, zero_smul, Finset.sum_const_zero, add_zero]
    unfold T
    rw [chaosL2_append_eq_canonicalFresh tag _ (fun j => D (L.get j)) enum,
      canonicalListWick_cons D (fun b => ((B b).val i).val.ofLp) a L]
  · obtain ⟨q,hq⟩ : ∃ q, e=q+D a := ⟨e-D a,by omega⟩
    subst e
    have h := canonical_primitive_wick_step_limit ιs U (hD a) tag (fun j => D (L.get j)) enum
      (B a) (hB a) (fun j => B (L.get j)) (fun j => hB (L.get j))
    convert h using 1
    funext i
    rw [primitiveListMatchedSum ιs U D B a L tag enum i]
    rw [canonicalListWick_cons D (fun b => ((B b).val i).val.ofLp) a L]
end Green17.SymmetricChaos
end
section
open MeasureTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def gradedCollectArray {J : Type*} [Fintype J] {D : ℕ}
    (g : J → ℕ) (A : ∀ j, (Fin (g j) → ι) → ℝ) (k : Fin D) :
    (Fin k.val → ι) → ℝ :=
  ∑ j, if h : g j = k.val then transportArray h (symmetrize (A j)) else 0
theorem symmetric_gradedCollectArray {J : Type*} [Fintype J] {D : ℕ}
    (g : J → ℕ) (A : ∀ j, (Fin (g j) → ι) → ℝ) (k : Fin D) :
    Symmetric (gradedCollectArray g A k) := by
  intro u σ
  unfold gradedCollectArray
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : g j = k.val
  · rw [dif_pos h]
    exact (symmetric_transport h (symmetric_symmetrize (A j))) u σ
  · simp [h]
theorem gradedCollectArray_eval {J : Type*} [Fintype J] {D : ℕ}
    (g : J → ℕ) (A : ∀ j, (Fin (g j) → ι) → ℝ) (hg : ∀ j, g j < D) :
    gradedChaos (gradedCollectArray (D := D) g A) = ∑ j, chaosL2 (A j) := by
  classical
  unfold gradedChaos gradedCollectArray
  simp_rw [chaosL2_sum_arrays]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (⟨g j,hg j⟩ : Fin D)]
  · rw [dif_pos rfl, chaosL2_transport_array, chaosL2_symmetrize]
  · intro k _ hk
    have h : g j ≠ k.val := fun hh => hk (Fin.ext hh.symm)
    rw [dif_neg h, chaosL2_zero_array]
  · simp
abbrev WickProductLabel (D E : ℕ) :=
  Σ i : Fin D, Σ j : Fin E, Fin (min i.val j.val + 1)
def wickProductGrade {D E : ℕ} (x : WickProductLabel D E) : ℕ :=
  (x.1.val - x.2.2.val) + (x.2.1.val - x.2.2.val)
theorem wickProductGrade_lt {D E : ℕ} (x : WickProductLabel D E) :
    wickProductGrade x < D+E := by
  unfold wickProductGrade
  have h₁ := x.1.isLt
  have h₂ := x.2.1.isLt
  omega
noncomputable def wickProductArray {D E : ℕ}
    (A : (i : Fin D) → (Fin i.val → ι) → ℝ)
    (B : (j : Fin E) → (Fin j.val → ι) → ℝ) (x : WickProductLabel D E) :
    (Fin (wickProductGrade x) → ι) → ℝ :=
  slotFactor (x.1.val - x.2.2.val) (x.2.1.val - x.2.2.val) x.2.2.val •
    contract (transportArray (leftSize x.2.2) (A x.1))
      (transportArray (rightSize x.2.2) (B x.2.1))
noncomputable def gradedMultiplyArrays {D E : ℕ}
    (A : (i : Fin D) → (Fin i.val → ι) → ℝ)
    (B : (j : Fin E) → (Fin j.val → ι) → ℝ) :
    (k : Fin (D+E)) → (Fin k.val → ι) → ℝ :=
  gradedCollectArray wickProductGrade (wickProductArray A B)
theorem gradedMultiplyArrays_symmetric {D E : ℕ}
    (A : (i : Fin D) → (Fin i.val → ι) → ℝ)
    (B : (j : Fin E) → (Fin j.val → ι) → ℝ) (k : Fin (D+E)) :
    Symmetric (gradedMultiplyArrays A B k) :=
  symmetric_gradedCollectArray _ _ _
theorem gradedMultiplyArrays_eval {D E : ℕ}
    (A : (i : Fin D) → (Fin i.val → ι) → ℝ)
    (B : (j : Fin E) → (Fin j.val → ι) → ℝ) :
    gradedChaos (gradedMultiplyArrays A B) = gradedProduct A B := by
  classical
  unfold gradedMultiplyArrays gradedProduct
  rw [gradedCollectArray_eval _ _ wickProductGrade_lt, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro r _
  let C := contract (transportArray (leftSize r) (A i))
    (transportArray (rightSize r) (B j))
  let a := slotFactor (i.val-r.val) (j.val-r.val) r.val
  change chaosL2 (a • C) = a • chaosL2 C
  exact chaosL2_smul_array a C
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem chaos_sub_arrays {d : ℕ} (A B : (Fin d → ι) → ℝ) (x : ι → ℝ) :
    chaos (A-B) x = chaos A x - chaos B x := by
  simp [chaos, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
theorem chaosL2_sub_arrays {d : ℕ} (A B : (Fin d → ι) → ℝ) :
    chaosL2 (A-B) = chaosL2 A - chaosL2 B := by
  apply Lp.ext
  filter_upwards [chaosL2_coefficients_ae (A-B), chaosL2_coefficients_ae A,
    chaosL2_coefficients_ae B, Lp.coeFn_sub (chaosL2 A) (chaosL2 B)] with x h₀ h₁ h₂ h₃
  rw [h₀, h₃, Pi.sub_apply, h₁, h₂, chaos_sub_arrays]
theorem gradedChaos_sub_arrays {D : ℕ} (A B : (i : Fin D) → (Fin i.val → ι) → ℝ) :
    gradedChaos (fun i => A i - B i) = gradedChaos A - gradedChaos B := by
  simp [gradedChaos, chaosL2_sub_arrays, Finset.sum_sub_distrib]
theorem gradedProduct_sub_left {D E : ℕ}
    {A A' : (i : Fin D) → (Fin i.val → ι) → ℝ}
    {B : (j : Fin E) → (Fin j.val → ι) → ℝ}
    (hA : ∀ i, Symmetric (A i)) (hA' : ∀ i, Symmetric (A' i)) (hB : ∀ j, Symmetric (B j)) :
    gradedProduct A B - gradedProduct A' B = gradedProduct (fun i => A i - A' i) B := by
  have hsub (i : Fin D) : Symmetric (A i - A' i) := by
    intro u σ
    change A i (u ∘ σ) - A' i (u ∘ σ) = A i u - A' i u
    rw [hA i u σ, hA' i u σ]
  apply Lp.ext
  filter_upwards [gradedProduct_ae hA hB, gradedProduct_ae hA' hB,
    gradedProduct_ae hsub hB, Lp.coeFn_sub (gradedProduct A B) (gradedProduct A' B)]
    with x ha ha' hs ht
  rw [ht, Pi.sub_apply, ha, ha', hs]
  simp [chaos_sub_arrays, Finset.sum_sub_distrib, sub_mul]
theorem tendsto_gradedProduct_sub_left {S : Type*} {l : Filter S} {α : S → Type*}
    [∀ s, Fintype (α s)] [∀ s, DecidableEq (α s)] {D E : ℕ}
    (A A' : (s : S) → (i : Fin D) → (Fin i.val → α s) → ℝ)
    (B : (s : S) → (j : Fin E) → (Fin j.val → α s) → ℝ)
    (hA : ∀ s i, Symmetric (A s i)) (hA' : ∀ s i, Symmetric (A' s i))
    (hB : ∀ s i, Symmetric (B s i))
    (ha : Tendsto (fun s => ‖gradedChaos (A s)-gradedChaos (A' s)‖) l (𝓝 0))
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ᶠ s in l, ‖gradedChaos (B s)‖ ≤ C) :
    Tendsto (fun s => ‖gradedProduct (A s) (B s)-gradedProduct (A' s) (B s)‖) l (𝓝 0) := by
  let K : ℝ := ∑ i : Fin D, ∑ j : Fin E, multiplicationConstant i.val j.val
  have hK : 0 ≤ K := by
    unfold K multiplicationConstant
    positivity
  have ht := (ha.mul_const C).const_mul K
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [zero_mul,mul_zero] using ht)
  filter_upwards [hb] with s hs
  rw [gradedProduct_sub_left (hA s) (hA' s) (hB s)]
  have hsub (i : Fin D) : Symmetric (A s i - A' s i) := by
    intro u σ
    change A s i (u ∘ σ) - A' s i (u ∘ σ) = A s i u - A' s i u
    rw [hA s i u σ, hA' s i u σ]
  refine (norm_gradedProduct_le hsub (hB s)).trans ?_
  rw [gradedChaos_sub_arrays]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (norm_nonneg _)) hK
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem gradedChaos_coefficients_ae {D : ℕ}
    (A : (i : Fin D) → (Fin i.val → ι) → ℝ) :
    (gradedChaos A : (ι → ℝ) → ℝ) =ᵐ[std ι] fun x => ∑ i, chaos (A i) x := by
  unfold gradedChaos
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  exact (eventuallyEq_sum (fun _ _ => chaosL2_coefficients_ae _)).trans
    (Filter.Eventually.of_forall fun _ => Finset.sum_apply _ _ _)
noncomputable def gradePad {D E : ℕ}
    (A : (i : Fin D) → (Fin i.val → ι) → ℝ) : (j : Fin E) → (Fin j.val → ι) → ℝ :=
  gradedCollectArray (fun i : Fin D => i.val) A
theorem gradePad_eval {D E : ℕ} (h : D≤E) (A : (i : Fin D) → (Fin i.val → ι) → ℝ) :
    gradedChaos (gradePad (E := E) A) = gradedChaos A :=
  gradedCollectArray_eval (D := E) (fun i : Fin D => i.val) A (fun i => i.isLt.trans_le h)
theorem gradePad_symm {D E : ℕ} (A : (i : Fin D) → (Fin i.val → ι) → ℝ) (j : Fin E) :
    Symmetric (gradePad A j) := symmetric_gradedCollectArray (fun i : Fin D => i.val) A j
theorem gradedChaos_addup {D : ℕ} (A B : (i : Fin D) → (Fin i.val → ι) → ℝ) :
    gradedChaos (fun i => A i+B i) = gradedChaos A+gradedChaos B := by
  simp only [gradedChaos, chaosL2_add_arrays, Finset.sum_add_distrib]
theorem gradedChaos_scale {D : ℕ} (a : ℝ) (A : (i : Fin D) → (Fin i.val → ι) → ℝ) :
    gradedChaos (fun i => a • A i) = a • gradedChaos A := by
  simp only [gradedChaos, chaosL2_smul_array, Finset.smul_sum]
section Varying
variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
def UniformlyGraded
    (F : ∀ i : I, (ιs i → ℝ) →₂[std (ιs i)] ℝ) : Prop :=
  ∃ D : ℕ, ∃ A : (i : I) → (k : Fin D) → (Fin k.val → ιs i) → ℝ,
    (∀ i k, Symmetric (A i k)) ∧ ∀ i, gradedChaos (A i) = F i
theorem UniformlyGraded.single {d : ℕ} (A : ∀ i : I, (Fin d → ιs i) → ℝ) :
    UniformlyGraded ιs (fun i => chaosL2 (A i)) := by
  refine ⟨d+1, fun i => gradedCollectArray (fun _ : Unit => d) (fun _ => A i),
    (fun i k => symmetric_gradedCollectArray _ _ _), fun i => ?_⟩
  rw [gradedCollectArray_eval _ _ (fun _ => Nat.lt_succ_self _)]
  simp
theorem UniformlyGraded.zero : UniformlyGraded ιs (fun i => (0 : (ιs i → ℝ) →₂[std (ιs i)] ℝ)) := by
  refine ⟨0,fun _ j => Fin.elim0 j, (fun _ j => Fin.elim0 j), fun i => ?_⟩
  simp [gradedChaos]
theorem UniformlyGraded.add {F G : ∀ i : I, (ιs i → ℝ) →₂[std (ιs i)] ℝ}
    (hF : UniformlyGraded ιs F) (hG : UniformlyGraded ιs G) :
    UniformlyGraded ιs (fun i => F i+G i) := by
  obtain ⟨D,A,_,hA⟩ := hF
  obtain ⟨E,B,_,hB⟩ := hG
  let A' := fun i => gradePad (E := max D E) (A i)
  let B' := fun i => gradePad (E := max D E) (B i)
  refine ⟨max D E, fun i k => A' i k + B' i k, (fun i k => ?_), fun i => ?_⟩
  · intro x σ
    exact congrArg₂ (· + ·) (gradePad_symm (A i) k x σ) (gradePad_symm (B i) k x σ)
  · rw [gradedChaos_addup]
    change gradedChaos (gradePad (E := max D E) (A i)) +
      gradedChaos (gradePad (E := max D E) (B i)) = F i+G i
    rw [gradePad_eval (le_max_left _ _) (A i), gradePad_eval (le_max_right _ _) (B i), hA,hB]
theorem UniformlyGraded.smul {F : ∀ i : I, (ιs i → ℝ) →₂[std (ιs i)] ℝ}
    (a : I → ℝ) (hF : UniformlyGraded ιs F) :
    UniformlyGraded ιs (fun i => a i • F i) := by
  obtain ⟨D,A,hS,hA⟩ := hF
  refine ⟨D, fun i k => a i • A i k, (fun i k => ?_), fun i => ?_⟩
  · intro x σ
    change a i * A i k (x ∘ σ) = a i * A i k x
    rw [hS i k x σ]
  · rw [gradedChaos_scale,hA]
theorem UniformlyGraded.sub {F G : ∀ i : I, (ιs i → ℝ) →₂[std (ιs i)] ℝ}
    (hF : UniformlyGraded ιs F) (hG : UniformlyGraded ιs G) :
    UniformlyGraded ιs (fun i => F i-G i) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using
    (UniformlyGraded.add ιs hF (UniformlyGraded.smul ιs (fun _ => -1) hG))
theorem UniformlyGraded.finsetSum {S : Type*} (s : Finset S)
    (F : S → (i : I) → (ιs i → ℝ) →₂[std (ιs i)] ℝ)
    (hF : ∀ k ∈ s, UniformlyGraded ιs (F k)) :
    UniformlyGraded ιs (fun i => ∑ k ∈ s, F k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using UniformlyGraded.zero ιs
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    apply UniformlyGraded.add ιs (hF a (Finset.mem_insert_self _ _))
    exact ih (fun k hk => hF k (Finset.mem_insert_of_mem hk))
end Varying
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem gradedProduct_eval_mul_ae {D E : ℕ}
    {A : (i : Fin D) → (Fin i.val → ι) → ℝ}
    {B : (j : Fin E) → (Fin j.val → ι) → ℝ}
    (ha : ∀ i, Symmetric (A i)) (hb : ∀ j, Symmetric (B j)) :
    (gradedProduct A B : (ι → ℝ) → ℝ) =ᵐ[std ι]
      fun x => (gradedChaos A : (ι → ℝ) → ℝ) x * (gradedChaos B : (ι → ℝ) → ℝ) x := by
  filter_upwards [gradedProduct_ae ha hb, gradedChaos_coefficients_ae A, gradedChaos_coefficients_ae B]
    with x hp hA hB
  rw [hp,hA,hB]
section Varying
variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
theorem UniformlyGraded.exists_mul {F G : ∀ i : I, (ιs i → ℝ) →₂[std (ιs i)] ℝ}
    (hF : UniformlyGraded ιs F) (hG : UniformlyGraded ιs G) :
    ∃ H : (i : I) → (ιs i → ℝ) →₂[std (ιs i)] ℝ,
      UniformlyGraded ιs H ∧
      ∀ i, (H i : (ιs i → ℝ) → ℝ) =ᵐ[std (ιs i)]
        fun x => (F i : (ιs i → ℝ) → ℝ) x * (G i : (ιs i → ℝ) → ℝ) x := by
  obtain ⟨D,A,hS,hA⟩ := hF
  obtain ⟨E,B,hT,hB⟩ := hG
  refine ⟨fun i => gradedProduct (A i) (B i), ⟨D+E,
    fun i => gradedMultiplyArrays (A i) (B i), fun i => gradedMultiplyArrays_symmetric (A i) (B i),
    fun i => gradedMultiplyArrays_eval (A i) (B i)⟩, fun i => ?_⟩
  rw [← hA i, ← hB i]
  exact gradedProduct_eval_mul_ae (hS i) (hT i)
theorem UniformlyGraded.tendsto_mul_error {F F' G H H' : ∀ i : I, (ιs i → ℝ) →₂[std (ιs i)] ℝ}
    (hF : UniformlyGraded ιs F) (hF' : UniformlyGraded ιs F') (hG : UniformlyGraded ιs G)
    {l : Filter I}
    (h : Tendsto (fun i => ‖F i-F' i‖) l (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ᶠ i in l, ‖G i‖ ≤ C)
    (hH : ∀ i, (H i : (ιs i → ℝ) → ℝ) =ᵐ[std (ιs i)]
      fun x => (F i : (ιs i → ℝ) → ℝ) x * (G i : (ιs i → ℝ) → ℝ) x)
    (hH' : ∀ i, (H' i : (ιs i → ℝ) → ℝ) =ᵐ[std (ιs i)]
      fun x => (F' i : (ιs i → ℝ) → ℝ) x * (G i : (ιs i → ℝ) → ℝ) x) :
    Tendsto (fun i => ‖H i-H' i‖) l (𝓝 0) := by
  obtain ⟨D,A,_,hA⟩ := hF
  obtain ⟨D',A',_,hA'⟩ := hF'
  obtain ⟨E,B,hS,hEB⟩ := hG
  let P := fun i => gradePad (E := max D D') (A i)
  let P' := fun i => gradePad (E := max D D') (A' i)
  have hp (i : I) : gradedChaos (P i) = F i :=
    (gradePad_eval (le_max_left _ _) (A i)).trans (hA i)
  have hp' (i : I) : gradedChaos (P' i) = F' i :=
    (gradePad_eval (le_max_right _ _) (A' i)).trans (hA' i)
  have hP (i : I) : H i = gradedProduct (P i) (B i) := by
    apply Lp.ext
    refine (hH i).trans ?_
    rw [← hp i, ← hEB i]
    exact (gradedProduct_eval_mul_ae (gradePad_symm (A i)) (hS i)).symm
  have hP' (i : I) : H' i = gradedProduct (P' i) (B i) := by
    apply Lp.ext
    refine (hH' i).trans ?_
    rw [← hp' i, ← hEB i]
    exact (gradedProduct_eval_mul_ae (gradePad_symm (A' i)) (hS i)).symm
  simp_rw [hP,hP']
  exact tendsto_gradedProduct_sub_left P P' B
    (fun i => gradePad_symm (A i)) (fun i => gradePad_symm (A' i)) hS
    (by simpa only [hp,hp'] using h) hC (by simpa only [hEB] using hB)
end Varying
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct
variable {I J : Type*}
variable (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
theorem canonicalListWick_nil_ae (D : J → ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (A : ∀ j, (Fin (D j) → ι) → ℝ) :
    (canonicalListWickL2 D A [] : (ι → ℝ) → ℝ) =ᵐ[std ι] fun _ => 1 := by
  let E : Fin (List.length ([] : List J)) → ℕ := fun i => D (([] : List J).get i)
  letI : IsEmpty (Σ j : Fin (List.length ([] : List J)), Fin (E j)) := ⟨fun j => Fin.elim0 j.1⟩
  have he : WickTotalSlots E = 0 := Fintype.card_eq_zero
  have hword : canonicalWickArray E (fun i => A (([] : List J).get i)) =
      fun _ => (1:ℝ) := by
    funext w
    simp [canonicalWickArray,literalTensorOfArrays,labeledTensor]
  have ha : (fun _ : Fin (WickTotalSlots E) → ι => (1:ℝ)) =
      transportArray he.symm (fun _ : Fin 0 → ι => (1:ℝ)) := by
    funext w
    rw [transportArray_apply_word]
  change (chaosL2 (canonicalWickArray E (fun i => A (([] : List J).get i))) : (ι → ℝ) → ℝ)
    =ᵐ[std ι] fun _ => 1
  rw [hword,ha,chaosL2_transport_array]
  exact chaosL2_zero_const 1
noncomputable def primitiveListProduct (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (a : J) (L : List J) (i : I) : (ιs i → ℝ) →₂[std (ιs i)] ℝ :=
  let E := fun j : Fin L.length => D (L.get j)
  let P := canonicalWickArray E (fun j => ((B (L.get j)).val i).val.ofLp)
  ∑ r : Fin (min (D a) (WickTotalSlots E) + 1),
    productTermL2 ((B a).val i).val.ofLp (symmetrize P) r
theorem primitiveListProduct_ae (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (a : J) (L : List J) (i : I) :
    (primitiveListProduct ιs D B a L i : (ιs i → ℝ) → ℝ) =ᵐ[std (ιs i)]
      fun x => (canonicalListWickL2 D (fun j => ((B j).val i).val.ofLp) L : (ιs i → ℝ) → ℝ) x *
        (chaosL2 ((B a).val i).val.ofLp : (ιs i → ℝ) → ℝ) x := by
  let E := fun j : Fin L.length => D (L.get j)
  let P := canonicalWickArray E (fun j => ((B (L.get j)).val i).val.ofLp)
  have h := productL2_ae ((B a).val i).property (symmetric_symmetrize P)
  refine h.trans ?_
  filter_upwards [chaosL2_coefficients_ae ((B a).val i).val.ofLp,
    chaosL2_coefficients_ae P] with x ha hp
  change chaos ((B a).val i).val.ofLp x * chaos (symmetrize P) x =
    (chaosL2 P : (ιs i → ℝ) → ℝ) x * (chaosL2 ((B a).val i).val.ofLp : (ιs i → ℝ) → ℝ) x
  rw [ha,hp,chaos_symmetrize,mul_comm]
theorem primitiveListProduct_step (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (a : J) (L : List J) :
    let f := fun i j => ((B j).val i).val.ofLp
    Tendsto (fun i => ‖primitiveListProduct ιs D B a L i -
      (canonicalListWickL2 D (f i) (a::L) +
        ∑ j : Fin L.length, primitiveListCovariance ιs U D B a (L.get j) •
          canonicalListWickL2 D (f i) (L.eraseIdx j.val))‖) (U : Filter I) (𝓝 0) :=
  primitiveList_wick_step_layout ιs U D hD B hB a L
    (canonicalWickTag (fun j : Fin L.length => D (L.get j)))
    (canonicalWickFiber (fun j : Fin L.length => D (L.get j)))
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct
variable {I J : Type*}
variable (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
theorem primitiveWickPolynomial_approx
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (L : List J) :
    ∃ F : (i : I) → (ιs i → ℝ) →₂[std (ιs i)] ℝ,
      UniformlyGraded ιs F ∧
      (∀ i, (F i : (ιs i → ℝ) → ℝ) =ᵐ[std (ιs i)] fun x =>
        covarianceWick (primitiveListCovariance ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) L) ∧
      Tendsto (fun i => ‖F i - canonicalListWickL2 D (fun j => ((B j).val i).val.ofLp) L‖)
        (U : Filter I) (𝓝 0) := by
  classical
  cases L with
  | nil =>
    let W := fun i : I => canonicalListWickL2 D (fun j => ((B j).val i).val.ofLp) []
    refine ⟨W, UniformlyGraded.single ιs _, fun i => ?_, ?_⟩
    · simp only [covarianceWick_nil]
      exact canonicalListWick_nil_ae D (ιs i) _
    · simp only [W, sub_self, norm_zero]
      exact tendsto_const_nhds
  | cons a L =>
    let K (j : Fin L.length) := primitiveListCovariance ιs U D B a (L.get j)
    let W (l : List J) (i : I) := canonicalListWickL2 D (fun j => ((B j).val i).val.ofLp) l
    let Z (i : I) := chaosL2 ((B a).val i).val.ofLp
    obtain ⟨F,hF,haeF,hlimF⟩ := primitiveWickPolynomial_approx U D hD B hB L
    have hdels (j : Fin L.length) := primitiveWickPolynomial_approx U D hD B hB
      (L.eraseIdx j.val)
    choose Fs hFs haeFs hlimFs using hdels
    have hZ : UniformlyGraded ιs Z := UniformlyGraded.single ιs _
    have hW : UniformlyGraded ιs (W L) := UniformlyGraded.single ιs _
    obtain ⟨P,hP,haeP⟩ := UniformlyGraded.exists_mul ιs hF hZ
    let Y := fun i => primitiveListProduct ιs D B a L i
    have hy (i : I) : (Y i : (ιs i → ℝ) → ℝ) =ᵐ[std (ιs i)] fun x =>
      (W L i : (ιs i → ℝ) → ℝ) x * (Z i : (ιs i → ℝ) → ℝ) x :=
      primitiveListProduct_ae ιs D B a L i
    obtain ⟨C,hC⟩ := (B a).property
    have hbound : ∀ᶠ i in (U : Filter I), ‖Z i‖ ≤ Real.sqrt ((D a).factorial : ℝ)*max C 0 :=
      Filter.Eventually.of_forall fun i => (norm_chaosL2_le _).trans
        (mul_le_mul_of_nonneg_left (by
          rw [wordNorm_eq_toLp_norm]
          exact (hC i).trans (le_max_left _ _)) (Real.sqrt_nonneg _))
    have hPY := UniformlyGraded.tendsto_mul_error ιs hF hW hZ hlimF
      (by positivity) hbound haeP hy
    have hrec := primitiveListProduct_step ιs U D hD B hB a L
    let Q := fun i => P i - ∑ j : Fin L.length, K j • Fs j i
    have hQ : UniformlyGraded ιs Q := by
      apply UniformlyGraded.sub ιs hP
      apply UniformlyGraded.finsetSum ιs Finset.univ
      intro j _
      exact UniformlyGraded.smul ιs (fun _ => K j) (hFs j)
    refine ⟨Q,hQ,?_,?_⟩
    · intro i
      let vf := fun x : ιs i → ℝ => fun j => chaos ((B j).val i).val.ofLp x
      have hs (j : Fin L.length) :
          ((K j • Fs j i : (ιs i → ℝ) →₂[std (ιs i)] ℝ) : (ιs i → ℝ) → ℝ)
            =ᵐ[std (ιs i)] fun x =>
              K j * covarianceWick (primitiveListCovariance ιs U D B) (vf x) (L.eraseIdx j.val) := by
        filter_upwards [Lp.coeFn_smul (K j) (Fs j i), haeFs j i] with x hz hx
        rw [hz, Pi.smul_apply, hx]
        rfl
      have ht := (Lp.coeFn_finsetSum Finset.univ (fun j : Fin L.length => K j • Fs j i)).trans
        (eventuallyEq_sum (fun j _ => hs j))
      filter_upwards [Lp.coeFn_sub (P i) (∑ j : Fin L.length, K j • Fs j i), ht,
        haeP i, haeF i, chaosL2_coefficients_ae ((B a).val i).val.ofLp]
        with x hsub hsum hp hf hz
      change ((P i - ∑ j : Fin L.length, K j • Fs j i : (ιs i → ℝ) →₂[std (ιs i)] ℝ) :
        (ιs i → ℝ) → ℝ) x = _
      rw [hsub, Pi.sub_apply, hp, hsum, hf, hz, covarianceWick_cons,
        Finset.sum_apply, mul_comm]
    · have hsmall (j : Fin L.length) : Tendsto
          (fun i => ‖K j • (W (L.eraseIdx j.val) i - Fs j i)‖) (U : Filter I) (𝓝 0) := by
        simpa only [norm_smul, norm_sub_rev, mul_zero, W] using
          (hlimFs j).const_mul ‖K j‖
      have hsum : Tendsto (fun i => ∑ j : Fin L.length,
        ‖K j • (W (L.eraseIdx j.val) i - Fs j i)‖) (U : Filter I) (𝓝 0) := by
        simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => hsmall j)
      have htot := (hPY.add hrec).add hsum
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
        (by simpa only [zero_add] using htot)
      exact Filter.Eventually.of_forall fun i => by
        let S := ∑ j : Fin L.length, K j • W (L.eraseIdx j.val) i
        let R := ∑ j : Fin L.length, K j • (W (L.eraseIdx j.val) i - Fs j i)
        let G := W (a::L) i
        have he : Q i - G = ((P i - Y i) + (Y i - (G+S))) + R := by
          dsimp only [Q,S,R]
          simp only [smul_sub, Finset.sum_sub_distrib]
          abel
        change ‖Q i - G‖ ≤ (‖P i - Y i‖ + ‖Y i - (G+S)‖) +
          ∑ j : Fin L.length, ‖K j • (W (L.eraseIdx j.val) i - Fs j i)‖
        rw [he]
        exact (norm_add_le _ _).trans <| add_le_add (norm_add_le _ _) (norm_sum_le _ _)
termination_by L.length
decreasing_by
  all_goals simp only [List.length_cons, List.length_eraseIdx]
  all_goals first | omega | (split <;> omega)
end Green17.SymmetricChaos
end
section
open MeasureTheory
open scoped BigOperators
namespace Green17
noncomputable def phaseTaylor2 (x : ℝ) : ℂ :=
  1 + Complex.I * (x : ℂ) - (x : ℂ)^2 / 2
theorem phaseTaylor2_remainder (x : ℝ) :
    ‖smoothPhase 1 x - phaseTaylor2 x‖ ≤ 4 * |x|^3 := by
  by_cases hs : |x| ≤ 1
  · let z : ℂ := (x : ℂ) * Complex.I
    have hn : ‖z‖ = |x| := by simp [z, Complex.norm_real]
    have ht := Complex.exp_bound (x := z) (hn := (by decide : 0 < (3 : Nat))) (by rwa [hn])
    have hpoly : (∑ m ∈ Finset.range 3, z^m / m.factorial) = phaseTaylor2 x := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
        Nat.cast_one, pow_zero, div_one, zero_add, pow_one]
      unfold phaseTaylor2 z
      rw [mul_pow, Complex.I_sq]
      ring
    rw [hpoly, hn] at ht
    change ‖Complex.exp ((1 : ℝ) * (x : ℂ) * Complex.I) - phaseTaylor2 x‖ ≤ _
    simp only [Complex.ofReal_one, one_mul]
    apply ht.trans
    rw [mul_comm 4]
    gcongr
    norm_num [Nat.factorial]
  · have h1 : 1 ≤ |x| := le_of_lt (lt_of_not_ge hs)
    have h0 : 0 ≤ |x| := abs_nonneg x
    have he : ‖smoothPhase 1 x‖ = 1 := smoothPhase_norm _ _
    have hI : ‖Complex.I * (x : ℂ)‖ = |x| := by simp [Complex.norm_real]
    have hx : ‖(x : ℂ)^2 / 2‖ = |x|^2 / 2 := by
      simp [norm_pow, Complex.norm_real]
    have hp : ‖phaseTaylor2 x‖ ≤ (1 + |x|) + |x|^2 / 2 := by
      unfold phaseTaylor2
      refine (norm_sub_le _ _).trans ?_
      rw [hx]
      gcongr
      simpa only [norm_one, hI] using norm_add_le (1 : ℂ) (Complex.I * (x : ℂ))
    calc
      _ ≤ ‖smoothPhase 1 x‖ + ‖phaseTaylor2 x‖ := norm_sub_le _ _
      _ ≤ 1 + ((1 + |x|) + |x|^2 / 2) := by rw [he]; gcongr
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_right h1 h0
        have hn := mul_le_mul_of_nonneg_right h1 (sq_nonneg |x|)
        nlinarith only [h1, hm, hn]
theorem smoothPhase_comp_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (V : X → ℝ) (hV : AEStronglyMeasurable V μ) (t : ℝ) :
    Integrable (fun z => smoothPhase t (V z)) μ := by
  refine (integrable_const (1 : ℝ)).mono ?_ ?_
  · have h : Continuous (smoothPhase t) := by unfold smoothPhase; fun_prop
    exact h.comp_aestronglyMeasurable hV
  · exact Filter.Eventually.of_forall fun z => by simp [smoothPhase_norm]
theorem phaseTaylor2_comp_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (V : X → ℝ) (hV : Integrable V μ)
    (hV2 : Integrable (fun z => (V z)^2) μ) :
    Integrable (fun z => phaseTaylor2 (V z)) μ := by
  have h0 : Integrable (fun _ : X => (1 : ℂ)) μ := integrable_const _
  have h1 : Integrable (fun z => Complex.I * (V z : ℂ)) μ := hV.ofReal.const_mul _
  have h2 : Integrable (fun z => ((V z)^2 : ℝ) |> Complex.ofReal) μ := hV2.ofReal
  have ht := (h0.add h1).sub (h2.mul_const ((2 : ℂ)⁻¹))
  apply ht.congr
  exact Filter.Eventually.of_forall fun z => by
    simp only [phaseTaylor2, Complex.ofReal_pow, div_eq_mul_inv, Pi.add_apply, Pi.sub_apply]
theorem integral_phaseTaylor2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (V : X → ℝ) (hV : Integrable V μ)
    (hV2 : Integrable (fun z => (V z)^2) μ) :
    (∫ z, phaseTaylor2 (V z) ∂μ) =
      1 + Complex.I * (∫ z, V z ∂μ : ℝ) - (∫ z, (V z)^2 ∂μ : ℝ) / 2 := by
  have h0 : Integrable (fun _ : X => (1 : ℂ)) μ := integrable_const _
  have h1 : Integrable (fun z => Complex.I * (V z : ℂ)) μ := hV.ofReal.const_mul _
  have h2 : Integrable (fun z => ((V z)^2 : ℝ) |> Complex.ofReal) μ := hV2.ofReal
  simp only [phaseTaylor2, ← Complex.ofReal_pow, div_eq_mul_inv]
  have e := integral_sub (h0.add h1) (h2.mul_const ((2 : ℂ)⁻¹))
  have a := integral_add h0 h1
  simp only [Pi.add_apply] at e a
  rw [e, a, integral_const_mul, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, integral_const]
  simp
theorem integrated_phaseTaylor2_remainder {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (V : X → ℝ) (hV : Integrable V μ)
    (hV2 : Integrable (fun z => (V z)^2) μ)
    (hV3 : Integrable (fun z => |V z|^3) μ) :
    ‖(∫ z, smoothPhase 1 (V z) ∂μ) - ∫ z, phaseTaylor2 (V z) ∂μ‖ ≤
      4 * ∫ z, |V z|^3 ∂μ := by
  have a := smoothPhase_comp_integrable V hV.aestronglyMeasurable 1
  have b := phaseTaylor2_comp_integrable V hV hV2
  rw [← integral_sub a b]
  apply (norm_integral_le_integral_norm _).trans
  rw [← integral_const_mul]
  exact integral_mono (a.sub b).norm (hV3.const_mul 4) (fun z => phaseTaylor2_remainder (V z))
theorem scalar_hybrid_replacement {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : ℝ) (V : X → ℝ) (W : Y → ℝ)
    (hv : Integrable V μ) (hw : Integrable W ν)
    (hv2 : Integrable (fun x => (V x)^2) μ) (hw2 : Integrable (fun x => (W x)^2) ν)
    (hv3 : Integrable (fun x => |V x|^3) μ) (hw3 : Integrable (fun x => |W x|^3) ν)
    (mom1 : (∫ x, V x ∂μ) = ∫ x, W x ∂ν)
    (mom2 : (∫ x, (V x)^2 ∂μ) = ∫ x, (W x)^2 ∂ν) :
    ‖(∫ x, smoothPhase 1 (A + V x) ∂μ) - ∫ x, smoothPhase 1 (A + W x) ∂ν‖ ≤
      4 * ((∫ x, |V x|^3 ∂μ) + ∫ x, |W x|^3 ∂ν) := by
  have shift (b : ℝ) : smoothPhase 1 (A+b) = smoothPhase 1 A * smoothPhase 1 b := by
    unfold smoothPhase
    rw [Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]
  simp only [shift, integral_const_mul, ← mul_sub, norm_mul, smoothPhase_norm, one_mul]
  have p : (∫ x, phaseTaylor2 (V x) ∂μ) = ∫ x, phaseTaylor2 (W x) ∂ν := by
    rw [integral_phaseTaylor2 V hv hv2, integral_phaseTaylor2 W hw hw2, mom1, mom2]
  have l := integrated_phaseTaylor2_remainder V hv hv2 hv3
  have r := integrated_phaseTaylor2_remainder W hw hw2 hw3
  let m := ∫ x, phaseTaylor2 (V x) ∂μ
  let v := ∫ x, smoothPhase 1 (V x) ∂μ
  let w := ∫ x, smoothPhase 1 (W x) ∂ν
  change ‖v - w‖ ≤ _
  have er : ‖m - w‖ ≤ 4 * ∫ x, |W x|^3 ∂ν := by
    change ‖(∫ x, phaseTaylor2 (V x) ∂μ) - w‖ ≤ _
    rw [p, norm_sub_rev]
    exact r
  calc
    _ = ‖(v - m) + (m - w)‖ := by congr 1; ring
    _ ≤ ‖v - m‖ + ‖m - w‖ := norm_add_le _ _
    _ ≤ _ := by linarith
theorem finite_hybrid_telescope (F : ℕ → ℂ) (Err : ℕ → ℝ) (n : ℕ)
    (h : ∀ j < n, ‖F (j+1) - F j‖ ≤ Err j) :
    ‖F n - F 0‖ ≤ ∑ j ∈ Finset.range n, Err j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    rw [Finset.sum_range_succ]
    calc
      _ = ‖(F (n+1) - F n) + (F n - F 0)‖ := by congr 1; ring
      _ ≤ ‖F (n+1) - F n‖ + ‖F n - F 0‖ := norm_add_le _ _
      _ ≤ _ := by linarith [h n (Nat.lt_succ_self n)]
end Green17
end
section
open MeasureTheory Filter WithLp Matrix
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct
theorem covarianceEval_eq_integral {ι : Type*} [Fintype ι] [DecidableEq ι] {d e : ℕ}
    (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) (hA : Symmetric A) (hB : Symmetric B) :
    (∫ x, chaos A x * chaos B x ∂std ι) =
      if h : e=d then (d.factorial : ℝ) * ∑ w, A w * (transportArray h B) w else 0 := by
  by_cases h : e=d
  · subst e
    rw [dif_pos rfl]
    exact integral_chaos_mul_symmetric hA hB
  · rw [dif_neg h]
    exact integral_chaos_mul_different_degrees (Ne.symm h) A B
variable {I J : Type*} (ιs : I → Type*)
variable [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
theorem primitive_covariance_integral_tendsto (U : Ultrafilter I) (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (a b : J) :
    Tendsto (fun i => ∫ x, chaos ((B a).val i).val.ofLp x * chaos ((B b).val i).val.ofLp x ∂std (ιs i))
      (U : Filter I) (𝓝 (primitiveListCovariance ιs U D B a b)) := by
  unfold primitiveListCovariance
  by_cases h : D b = D a
  · rw [dif_pos h]
    have he (i : I) : (∫ x, chaos ((B a).val i).val.ofLp x * chaos ((B b).val i).val.ofLp x
        ∂std (ιs i)) = primitiveCovarianceEval ιs h (B a) (B b) i := by
      rw [covarianceEval_eq_integral _ _ ((B a).val i).property ((B b).val i).property, dif_pos h]
      rfl
    simpa only [he] using primitiveCovarianceEval_tendsto ιs U h (B a) (B b)
  · rw [dif_neg h]
    have he (i : I) : (∫ x, chaos ((B a).val i).val.ofLp x * chaos ((B b).val i).val.ofLp x
        ∂std (ιs i)) = 0 :=
      integral_chaos_mul_different_degrees (Ne.symm h) _ _
    simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : I => (0:ℝ)) (U : Filter I) (𝓝 0))
end Green17.SymmetricChaos
end
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace Green17
theorem stdGaussian_map_coisometry {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (L : E →L[ℝ] F) (hL : ∀ t : F, L (L.adjoint t) = t) :
    (stdGaussian E).map L = stdGaussian F := by
  apply Measure.ext_of_charFun
  funext t
  have hpair (x : E) : ⟪L x, t⟫ = ⟪x, L.adjoint t⟫ :=
    (L.adjoint_inner_right x t).symm
  have hn : ‖L.adjoint t‖^2 = ‖t‖^2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← hpair, hL]
  calc
    _ = charFun (stdGaussian E) (L.adjoint t) := by
      rw [charFun_apply, charFun_apply, integral_map L.continuous.aemeasurable (by fun_prop)]
      simp_rw [hpair]
    _ = _ := by
      rw [charFun_stdGaussian, charFun_stdGaussian]
      exact congrArg Complex.exp (by exact_mod_cast (congrArg (fun u : ℝ => -u/2) hn))
end Green17
end
section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace
namespace Green17
noncomputable def matrixEuclideanMap {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] (M : Matrix B A ℝ) :
    EuclideanSpace ℝ A →L[ℝ] EuclideanSpace ℝ B :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap
theorem matrixEuclideanMap_adjoint {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (M : Matrix B A ℝ) :
    (matrixEuclideanMap M).adjoint = matrixEuclideanMap Mᵀ := by
  unfold matrixEuclideanMap
  rw [← LinearMap.adjoint_toContinuousLinearMap, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.conjTranspose_eq_transpose_of_trivial M,
    Matrix.toLin_conjTranspose]
theorem matrixEuclideanMap_coisometry {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (M : Matrix B A ℝ)
    (hM : M*Mᵀ = 1) :
    (stdGaussian (EuclideanSpace ℝ A)).map (matrixEuclideanMap M) =
      stdGaussian (EuclideanSpace ℝ B) := by
  apply stdGaussian_map_coisometry
  intro t
  rw [matrixEuclideanMap_adjoint]
  change toLp 2 (M *ᵥ (Mᵀ *ᵥ t.ofLp)) = t
  rw [Matrix.mulVec_mulVec, hM, Matrix.one_mulVec, toLp_ofLp]
namespace PhaseHaar
theorem ternaryGaussian_role_marginal (j : Fin 3) :
    (stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)).map
      (matrixEuclideanMap (ternaryRoleGaussianMatrix j)ᵀ) =
        stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
  apply matrixEuclideanMap_coisometry
  rw [Matrix.transpose_transpose]
  exact ternaryRoleGaussian_isometry j
end PhaseHaar
end Green17
end
section
open scoped BigOperators
open MeasureTheory ProbabilityTheory Polynomial
namespace Green17
noncomputable def quarticGaussAtom (i : Fin 3) : ℝ :=
  if i = 0 then 0 else if i = 1 then Real.sqrt 3 else -Real.sqrt 3
noncomputable def quarticGaussWeight (i : Fin 3) : ℝ :=
  if i = 0 then 2/3 else 1/6
theorem quarticGaussWeight_lb (i : Fin 3) : 1/6 ≤ quarticGaussWeight i := by
  by_cases h : i = 0 <;> norm_num [quarticGaussWeight, h]
private theorem H_one (x : ℝ) : HermiteGaussian.H 1 x = x := by
  simp [HermiteGaussian.H, hermite_one]
private theorem H_two (x : ℝ) : HermiteGaussian.H 2 x = x^2 - 1 := by
  simp [HermiteGaussian.H, show (2:ℕ) = 1+1 by decide, hermite_succ 1,
    hermite_one, pow_two]
theorem gaussianStandard_integrable_pow (k : ℕ) :
    Integrable (fun x : ℝ => x^k) (gaussianReal 0 1) := by
  simpa using (HermiteGaussian.integrable_poly_standard ((Polynomial.X : ℝ[X])^k))
private theorem gaussianMoment_one : (∫ x : ℝ, x ∂gaussianReal 0 1) = 0 := by
  simpa only [H_one, show (1:ℕ) ≠ 0 by decide, if_false] using
    HermiteGaussian.integral_H_standard 1
private theorem gaussianMoment_two : (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := by
  simpa only [H_one, ← pow_two, if_true, Nat.factorial_one, Nat.cast_one] using
    HermiteGaussian.integral_H_mul_standard 1 1
private theorem gaussianMoment_three : (∫ x : ℝ, x^3 ∂gaussianReal 0 1) = 0 := by
  have h :
      (fun x : ℝ => x^3) = fun x => HermiteGaussian.H 1 x * HermiteGaussian.H 2 x + x := by
    funext x
    rw [H_one, H_two]
    ring
  rw [h, integral_add (HermiteGaussian.integrable_H_mul_standard 1 2)
    (by simpa only [pow_one] using gaussianStandard_integrable_pow 1),
    HermiteGaussian.integral_H_mul_standard, gaussianMoment_one]
  norm_num
private theorem gaussianMoment_four : (∫ x : ℝ, x^4 ∂gaussianReal 0 1) = 3 := by
  have h : (fun x : ℝ => x^4) = fun x =>
      (HermiteGaussian.H 2 x * HermiteGaussian.H 2 x + 2*x^2) - 1 := by
    funext x
    rw [H_two]
    ring
  have htwo : Integrable (fun x : ℝ => 2*x^2) (gaussianReal 0 1) :=
    (gaussianStandard_integrable_pow 2).const_mul 2
  let F : ℝ → ℝ := fun x => HermiteGaussian.H 2 x * HermiteGaussian.H 2 x
  let G : ℝ → ℝ := fun x => 2*x^2
  have hF : Integrable F (gaussianReal 0 1) := HermiteGaussian.integrable_H_mul_standard 2 2
  rw [h]
  change (∫ x, (F + G) x - 1 ∂gaussianReal 0 1) = 3
  rw [integral_sub (hF.add htwo) (integrable_const 1)]
  change ((∫ x, F x + G x ∂gaussianReal 0 1) - ∫ x : ℝ, (1:ℝ) ∂gaussianReal 0 1) = 3
  rw [integral_add hF htwo]
  dsimp [F,G]
  rw [HermiteGaussian.integral_H_mul_standard, integral_const_mul, gaussianMoment_two, integral_const]
  norm_num
theorem quarticGaussQuadrature (k : Fin 5) :
    (∑ i, quarticGaussWeight i * quarticGaussAtom i ^ k.val) =
      ∫ x : ℝ, x^k.val ∂gaussianReal 0 1 := by
  have hs : (Real.sqrt 3)^2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  fin_cases k
  · norm_num +decide [Fin.sum_univ_three, quarticGaussWeight, quarticGaussAtom]
  · simpa only [Fin.val_one, pow_one, gaussianMoment_one] using
      (show (∑ i, quarticGaussWeight i * quarticGaussAtom i) = 0 by
        norm_num +decide [Fin.sum_univ_three, quarticGaussWeight, quarticGaussAtom] )
  · simp only [gaussianMoment_two]
    norm_num +decide [Fin.sum_univ_three, quarticGaussWeight, quarticGaussAtom]
  · simp only [gaussianMoment_three]
    norm_num +decide [Fin.sum_univ_three, quarticGaussWeight, quarticGaussAtom]
    <;> ring
  · simp only [gaussianMoment_four]
    have h4 : (Real.sqrt 3)^4 = (9:ℝ) := by nlinarith [congrArg (fun x : ℝ => x^2) hs]
    have hm4 : (-Real.sqrt 3)^4 = (9:ℝ) := by
      calc
        _ = (Real.sqrt 3)^4 := by ring
        _ = _ := h4
    norm_num +decide [Fin.sum_univ_three, quarticGaussWeight, quarticGaussAtom, h4, hm4]
theorem quarticGaussWeight_sum : ∑ i, quarticGaussWeight i = 1 := by
  norm_num +decide [Fin.sum_univ_three, quarticGaussWeight]
theorem quarticGaussAtom_mean : ∑ i, quarticGaussWeight i * quarticGaussAtom i = 0 := by
  simpa only [Fin.val_one, pow_one, gaussianMoment_one] using quarticGaussQuadrature 1
theorem quarticGaussAtom_second : ∑ i, quarticGaussWeight i * quarticGaussAtom i ^ 2 = 1 := by
  have h := quarticGaussQuadrature 2
  change (∑ i, quarticGaussWeight i * quarticGaussAtom i ^ (2:ℕ)) =
    ∫ x : ℝ, x^(2:ℕ) ∂gaussianReal 0 1 at h
  exact h.trans gaussianMoment_two
end Green17
end
section
open scoped BigOperators
namespace Green17
private def wordHeadTail (n : ℕ) (A : Type*) :
    (Fin (n + 1) → A) ≃ A × (Fin n → A) where
  toFun x := (x 0, fun i => x i.succ)
  invFun x := Fin.cons x.1 x.2
  left_inv x := by funext i; exact Fin.cases (by simp) (fun j => by simp) i
  right_inv x := by ext <;> simp
private theorem sum_wordHeadTail {A R : Type*} [Fintype A] [AddCommMonoid R]
    (n : ℕ) (F : (Fin (n + 1) → A) → R) :
    (∑ x, F x) = ∑ a : A, ∑ x : Fin n → A, F (Fin.cons a x) := by
  rw [← Fintype.sum_prod_type (fun x : A × (Fin n → A) => F (Fin.cons x.1 x.2))]
  exact Fintype.sum_equiv (wordHeadTail n A) _ _ (fun x => congrArg F
    ((wordHeadTail n A).left_inv x).symm)
noncomputable def varyingWordMass {A : Type*} {n : ℕ}
    (u : Fin n → A → ℝ) (x : Fin n → A) : ℝ := ∏ i, u i (x i)
noncomputable def varyingWordKernel {A : Type*} {n : ℕ}
    (T : Fin n → A → A → ℝ) (x y : Fin n → A) : ℝ := ∏ i, T i (x i) (y i)
@[simp] theorem varyingWordMass_cons {A : Type*} {n : ℕ}
    (u : Fin (n+1) → A → ℝ) (a : A) (x : Fin n → A) :
    varyingWordMass u (Fin.cons a x) = u 0 a * varyingWordMass (fun i => u i.succ) x := by
  simp [varyingWordMass, Fin.prod_univ_succ]
@[simp] theorem varyingWordKernel_cons {A : Type*} {n : ℕ}
    (T : Fin (n+1) → A → A → ℝ) (a b : A) (x y : Fin n → A) :
    varyingWordKernel T (Fin.cons a x) (Fin.cons b y) =
      T 0 a b * varyingWordKernel (fun i => T i.succ) x y := by
  simp [varyingWordKernel, Fin.prod_univ_succ]
theorem varyingWordKernel_quartic {A : Type*} [Fintype A]
    {n : ℕ} (u : Fin n → A → ℝ) (T : Fin n → A → A → ℝ)
    (hu : ∀ i a, 0 ≤ u i a)
    (hT : ∀ i (f : A → ℝ),
      (∑ a, u i a * (∑ b, T i a b * f b)^4) ≤ (∑ b, u i b * (f b)^2)^2)
    (f : (Fin n → A) → ℝ) :
    (∑ x, varyingWordMass u x * (∑ y, varyingWordKernel T x y * f y)^4) ≤
      (∑ x, varyingWordMass u x * (f x)^2)^2 := by
  induction n with
  | zero =>
    simp only [varyingWordMass, varyingWordKernel, Finset.univ_eq_empty, Finset.prod_empty,
      Fintype.sum_unique, one_mul, ← pow_mul, Nat.reduceMul, le_refl]
  | succ n ih =>
    have h := quartic_kernel_tensorize (u 0) (varyingWordMass (fun i : Fin n => u i.succ)) (T 0)
      (varyingWordKernel (fun i : Fin n => T i.succ)) (hu 0)
      (fun b => Finset.prod_nonneg fun i _ => hu i.succ (b i)) (hT 0)
      (ih (fun i => u i.succ) (fun i => T i.succ) (fun i => hu i.succ)
        (fun i => hT i.succ)) (fun a b => f (Fin.cons a b))
    rw [sum_wordHeadTail n, sum_wordHeadTail n]
    simp only [varyingWordMass_cons]
    have he (a : A) (b : Fin n → A) :
        (∑ y, varyingWordKernel T (Fin.cons a b) y * f y) =
        ∑ x : A, T 0 a x * ∑ y : Fin n → A,
          varyingWordKernel (fun i : Fin n => T i.succ) b y * f (Fin.cons x y) := by
      rw [sum_wordHeadTail n]
      simp only [varyingWordKernel_cons, Finset.mul_sum, mul_assoc]
    simp_rw [he]
    exact h
end Green17
end
section
open scoped BigOperators
namespace Green17
section Modes
variable {X K : Type*} [Fintype X] [Fintype K] [DecidableEq K] [Zero K]
  {n : ℕ}
noncomputable def varyingWordMode
    (φ : Fin n → K → X → ℝ) (k : Fin n → K) (x : Fin n → X) : ℝ :=
  ∏ i, φ i (k i) (x i)
def varyingDegree (k : Fin n → K) : ℕ :=
  (Finset.univ.filter fun i => k i ≠ 0).card
theorem varyingWordMode_orthogonal
    (u : Fin n → X → ℝ) (φ : Fin n → K → X → ℝ)
    (hφ : ∀ i k l, (∑ x, u i x * (φ i k x * φ i l x)) = if k=l then 1 else 0)
    (k l : Fin n → K) :
    (∑ x, varyingWordMass u x * (varyingWordMode φ k x * varyingWordMode φ l x)) =
      if k=l then 1 else 0 := by
  classical
  simp only [varyingWordMass, varyingWordMode, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => u i x * (φ i (k i) x * φ i (l i) x))]
  simp only [hφ]
  by_cases h : k=l
  · subst l
    simp
  · obtain ⟨i, hi⟩ : ∃ i, k i ≠ l i := by
      by_contra! contra
      exact h (funext contra)
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
theorem varyingWordMode_noise
    (T : Fin n → X → X → ℝ) (φ : Fin n → K → X → ℝ) (θ : ℝ)
    (hφ : ∀ i k x, (∑ y, T i x y * φ i k y) =
      (if k = 0 then 1 else θ) * φ i k x)
    (k : Fin n → K) (x : Fin n → X) :
    (∑ y, varyingWordKernel T x y * varyingWordMode φ k y) =
      θ ^ varyingDegree k * varyingWordMode φ k x := by
  simp only [varyingWordKernel, varyingWordMode, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => T i (x i) y * φ i (k i) y)]
  simp only [hφ, Finset.prod_mul_distrib]
  congr 1
  have h (i : Fin n) : (if k i = 0 then 1 else θ) = if k i ≠ 0 then θ else 1 := by
    by_cases hi : k i = 0 <;> simp [hi]
  simp_rw [h]
  rw [Finset.prod_ite]
  simp [varyingDegree]
theorem varyingModeSum_energy (u : Fin n → X → ℝ) (φ : Fin n → K → X → ℝ)
    (hφ : ∀ i k l, (∑ x, u i x * (φ i k x * φ i l x)) = if k=l then 1 else 0)
    (c : (Fin n → K) → ℝ) :
    (∑ x, varyingWordMass u x * (∑ k, c k * varyingWordMode φ k x)^2) =
      ∑ k, (c k)^2 := by
  classical
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  calc
    _ = ∑ l, (c k * c l) * ∑ x, varyingWordMass u x *
      (varyingWordMode φ k x * varyingWordMode φ l x) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = c k * c k := by
      simp only [varyingWordMode_orthogonal u φ hφ, mul_ite, mul_one, mul_zero]
      simp
theorem varyingModeSum_noise (T : Fin n → X → X → ℝ) (φ : Fin n → K → X → ℝ) (θ : ℝ)
    (hφ : ∀ i k x, (∑ y, T i x y * φ i k y) =
      (if k = 0 then 1 else θ) * φ i k x)
    (c : (Fin n → K) → ℝ) (x : Fin n → X) :
    (∑ y, varyingWordKernel T x y * (∑ k, c k * varyingWordMode φ k y)) =
      ∑ k, (θ ^ varyingDegree k * c k) * varyingWordMode φ k x := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = c k * ∑ y, varyingWordKernel T x y * varyingWordMode φ k y := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [varyingWordMode_noise T φ θ hφ]; ring
theorem varyingDegreeQuartic (u : Fin n → X → ℝ)
    (T : Fin n → X → X → ℝ) (φ : Fin n → K → X → ℝ)
    (θ : ℝ) (ht : 0 < θ) (ht1 : θ ≤ 1)
    (hu : ∀ i x, 0 ≤ u i x)
    (hT : ∀ i (f : X → ℝ),
      (∑ a, u i a * (∑ b, T i a b * f b)^4) ≤ (∑ b, u i b * (f b)^2)^2)
    (hφ : ∀ i k l, (∑ x, u i x * (φ i k x * φ i l x)) = if k=l then 1 else 0)
    (hmode : ∀ i k x, (∑ y, T i x y * φ i k y) =
      (if k = 0 then 1 else θ) * φ i k x)
    (d : ℕ) (c : (Fin n → K) → ℝ) (hc : ∀ k, d < varyingDegree k → c k = 0) :
    (∑ x, varyingWordMass u x * (∑ k, c k * varyingWordMode φ k x)^4) ≤
      ((θ⁻¹)^(2*d) * ∑ k, (c k)^2)^2 := by
  let b : (Fin n → K) → ℝ := fun k => (θ⁻¹)^varyingDegree k * c k
  have h := varyingWordKernel_quartic u T hu hT (fun x => ∑ k, b k * varyingWordMode φ k x)
  have hcancel (k : Fin n → K) : θ ^ varyingDegree k * b k = c k := by
    dsimp [b]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht.ne', one_pow, one_mul]
  simp_rw [varyingModeSum_noise T φ θ hmode, hcancel, varyingModeSum_energy u φ hφ] at h
  refine h.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => sq_nonneg (b k)) ?_ 2)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  by_cases hd : varyingDegree k ≤ d
  · dsimp [b]
    rw [mul_pow, ← pow_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg (c k))
    exact pow_le_pow_right₀ ((one_le_inv₀ ht).2 ht1) (by omega)
  · simp [b, hc k (lt_of_not_ge hd)]
theorem varyingDegreeResampleQuartic [DecidableEq X] (u : Fin n → X → ℝ)
    (φ : Fin n → K → X → ℝ) {m θ : ℝ} (hm : 0 < m) (ht : 0 < θ)
    (hu : ∀ i x, m ≤ u i x) (hmass : ∀ i, ∑ x, u i x = 1)
    (htm : θ ≤ m) (hts : θ ≤ 1/4)
    (hzero : ∀ i x, φ i 0 x = 1)
    (hφ : ∀ i k l, (∑ x, u i x * (φ i k x * φ i l x)) = if k=l then 1 else 0)
    (d : ℕ) (c : (Fin n → K) → ℝ) (hc : ∀ k, d < varyingDegree k → c k = 0) :
    (∑ x, varyingWordMass u x * (∑ k, c k * varyingWordMode φ k x)^4) ≤
      ((θ⁻¹)^(2*d) * ∑ k, (c k)^2)^2 := by
  apply varyingDegreeQuartic u (fun i => FiniteAlphabetNoise.kernel (u i) θ) φ θ ht
    (by linarith) (fun i x => hm.le.trans (hu i x)) _ hφ _ d c hc
  · intro i f
    simpa only [FiniteAlphabetNoise.kernel_apply] using
      FiniteAlphabetNoise.resample_quartic_le (u i) m θ hm (hu i) (hmass i) ht.le htm hts f
  · intro i k x
    have ha : FiniteAlphabetNoise.average (u i) (φ i k) = if k = 0 then 1 else 0 := by
      simpa only [FiniteAlphabetNoise.average, hzero, mul_one] using hφ i k 0
    rw [FiniteAlphabetNoise.kernel_apply, FiniteAlphabetNoise.resample, ha]
    by_cases hk : k = 0
    · subst k
      simp [hzero]
    · simp [hk]
end Modes
end Green17
end
section
open scoped BigOperators
namespace Green17
abbrev HybridAtom := Fin 3 × Fin 3
noncomputable def hybridAtomMass (b : Bool) (x : HybridAtom) : ℝ :=
  if b then quarticGaussWeight x.1 * quarticGaussWeight x.2 else
    ternaryNoiseWeight x.1 * ternaryNoiseWeight x.2
noncomputable def hybridModeLeft (b : Bool) (k x : Fin 3) : ℝ :=
  if b then (if k = 1 then quarticGaussAtom x else 1) else ternaryNoiseScore k x
noncomputable def hybridModeRight (b : Bool) (k x : Fin 3) : ℝ :=
  if b && decide (k = 2) then quarticGaussAtom x else 1
noncomputable def hybridMode (b : Bool) (k : Fin 3) (x : HybridAtom) : ℝ :=
  hybridModeLeft b k x.1 * hybridModeRight b k x.2
theorem hybridAtomMass_lb (b : Bool) (x : HybridAtom) : 1/36 ≤ hybridAtomMass b x := by
  cases b
  · norm_num [hybridAtomMass, ternaryNoiseWeight]
  · change 1/36 ≤ quarticGaussWeight x.1 * quarticGaussWeight x.2
    calc
      _ = (1/6:ℝ) * (1/6) := by norm_num
      _ ≤ _ := mul_le_mul (quarticGaussWeight_lb x.1) (quarticGaussWeight_lb x.2)
        (by norm_num) ((by norm_num : (0:ℝ) ≤ 1/6).trans (quarticGaussWeight_lb x.1))
private theorem pairWeight_sum (u v : Fin 3 → ℝ) :
    (∑ x : HybridAtom, u x.1 * v x.2) = (∑ a, u a) * ∑ b, v b := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]
private theorem ternaryWeight_sum : ∑ a : Fin 3, ternaryNoiseWeight a = 1 := by
  norm_num [Fin.sum_univ_three, ternaryNoiseWeight]
theorem hybridAtomMass_sum (b : Bool) : ∑ x, hybridAtomMass b x = 1 := by
  cases b
  · change (∑ x : HybridAtom, ternaryNoiseWeight x.1 * ternaryNoiseWeight x.2) = _
    rw [pairWeight_sum, ternaryWeight_sum, one_mul]
  · change (∑ x : HybridAtom, quarticGaussWeight x.1 * quarticGaussWeight x.2) = _
    rw [pairWeight_sum, quarticGaussWeight_sum, one_mul]
theorem hybridMode_zero (b : Bool) (x : HybridAtom) : hybridMode b 0 x = 1 := by
  cases b <;> norm_num +decide [hybridMode, hybridModeLeft, hybridModeRight, ternaryNoiseScore]
private theorem pairWeight_modeProduct (u f g a b : Fin 3 → ℝ) :
    (∑ x : HybridAtom, (u x.1 * u x.2) * ((f x.1 * a x.2) * (g x.1 * b x.2))) =
      (∑ x, u x * (f x * g x)) * (∑ x, u x * (a x * b x)) := by
  rw [← pairWeight_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring
theorem hybridMode_orthogonal (b : Bool) (k l : Fin 3) :
    (∑ x, hybridAtomMass b x * (hybridMode b k x * hybridMode b l x)) =
      if k=l then 1 else 0 := by
  cases b
  · change (∑ x : HybridAtom, (ternaryNoiseWeight x.1 * ternaryNoiseWeight x.2) *
        ((ternaryNoiseScore k x.1 * 1) * (ternaryNoiseScore l x.1 * 1))) = _
    rw [pairWeight_modeProduct ternaryNoiseWeight (ternaryNoiseScore k) (ternaryNoiseScore l)
      (fun _ => 1) (fun _ => 1), ternaryNoiseScore_orthogonal]
    simp [ternaryWeight_sum]
  · change (∑ x : HybridAtom, (quarticGaussWeight x.1 * quarticGaussWeight x.2) *
        ((hybridModeLeft true k x.1 * hybridModeRight true k x.2) *
          (hybridModeLeft true l x.1 * hybridModeRight true l x.2))) = _
    rw [pairWeight_modeProduct]
    have hs : (∑ x, quarticGaussWeight x * (quarticGaussAtom x * quarticGaussAtom x)) = 1 := by
      simpa only [← pow_two] using quarticGaussAtom_second
    fin_cases k <;> fin_cases l <;>
      norm_num +decide [hybridModeLeft, hybridModeRight, quarticGaussWeight_sum, quarticGaussAtom_mean, hs]
theorem finiteHybrid_quartic {n : ℕ} (b : Fin n → Bool)
    (d : ℕ) (c : (Fin n → Fin 3) → ℝ) (hc : ∀ k, d < varyingDegree k → c k = 0) :
    (∑ x, varyingWordMass (fun i => hybridAtomMass (b i)) x *
      (∑ k, c k * varyingWordMode (fun i => hybridMode (b i)) k x)^4) ≤
      ((36:ℝ)^(2*d) * ∑ k, (c k)^2)^2 := by
  have h := varyingDegreeResampleQuartic (fun i => hybridAtomMass (b i))
    (fun i => hybridMode (b i)) (m := 1/36) (θ := 1/36)
    (by norm_num) (by norm_num) (fun i => hybridAtomMass_lb (b i))
    (fun i => hybridAtomMass_sum (b i)) le_rfl (by norm_num)
    (fun i => hybridMode_zero (b i)) (fun i => hybridMode_orthogonal (b i)) d c hc
  norm_num at h
  exact h
end Green17
end
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Green17
def gaussianPairMode (k : Fin 3) (x : ℝ × ℝ) : ℝ :=
  (if k = 1 then x.1 else 1) * (if k = 2 then x.2 else 1)
noncomputable def gaussianPairMeasure : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)
instance : IsProbabilityMeasure gaussianPairMeasure :=
  inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))
@[simp] theorem gaussianPairMode_at_atoms (k : Fin 3) (x : HybridAtom) :
    gaussianPairMode k (quarticGaussAtom x.1, quarticGaussAtom x.2) = hybridMode true k x := by
  simp [gaussianPairMode, hybridMode, hybridModeLeft, hybridModeRight]
private theorem mode_factor_power {p : ℕ} (w : Fin p → Fin 3) (x : ℝ × ℝ) :
    (∏ j, gaussianPairMode (w j) x) =
      x.1^((Finset.univ.filter fun j => w j = 1).card) *
      x.2^((Finset.univ.filter fun j => w j = 2).card) := by
  simp only [gaussianPairMode, Finset.prod_mul_distrib]
  rw [Finset.prod_ite, Finset.prod_ite]
  simp
theorem gaussianPairMode_integrable {p : ℕ} (w : Fin p → Fin 3) :
    Integrable (fun x => ∏ j, gaussianPairMode (w j) x) gaussianPairMeasure := by
  simp_rw [mode_factor_power]
  exact (gaussianStandard_integrable_pow _).mul_prod (gaussianStandard_integrable_pow _)
theorem gaussianPairMode_moment {p : ℕ} (hp : p ≤ 4) (w : Fin p → Fin 3) :
    (∫ x, ∏ j, gaussianPairMode (w j) x ∂gaussianPairMeasure) =
      ∑ a, hybridAtomMass true a * ∏ j, hybridMode true (w j) a := by
  let r := (Finset.univ.filter fun j => w j = 1).card
  let s := (Finset.univ.filter fun j => w j = 2).card
  have hb (i : Fin 3) : (Finset.univ.filter fun j => w j = i).card < 5 := by
    have h := Finset.card_filter_le (s := (Finset.univ : Finset (Fin p))) (fun j => w j = i)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega
  calc
    _ = (∫ x : ℝ, x^r ∂gaussianReal 0 1) * (∫ x : ℝ, x^s ∂gaussianReal 0 1) := by
      simp_rw [mode_factor_power]
      exact integral_prod_mul _ _
    _ = (∑ a, quarticGaussWeight a * quarticGaussAtom a ^ r) *
        (∑ a, quarticGaussWeight a * quarticGaussAtom a ^ s) := by
      rw [quarticGaussQuadrature ⟨r, hb 1⟩, quarticGaussQuadrature ⟨s, hb 2⟩]
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp only [hybridAtomMass, Bool.true_eq, ite_true, ← gaussianPairMode_at_atoms,
        mode_factor_power]
      dsimp [r, s]
      ring
end Green17
end
section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace BigOperators
namespace Green17
theorem stdGaussian_linear_mean {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (a : E) :
    (∫ x, ⟪a,x⟫ ∂stdGaussian E) = 0 :=
  integral_strongDual_stdGaussian (innerSL ℝ a)
theorem stdGaussian_linear_second {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (a b : E) :
    (∫ x, ⟪a,x⟫*⟪b,x⟫ ∂stdGaussian E) = ⟪a,b⟫ := by
  have h := covarianceBilin_apply (μ := stdGaussian E) IsGaussian.memLp_two_id a b
  simp only [covarianceBilin_stdGaussian, id_eq, integral_id_stdGaussian] at h
  simp only [sub_zero] at h
  exact h.symm
theorem stdGaussian_finTwo_map_pair :
    (stdGaussian (EuclideanSpace ℝ (Fin 2))).map
      (fun x => MeasurableEquiv.finTwoArrow x.ofLp) = gaussianPairMeasure := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  exact (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq
namespace PhaseHaar
noncomputable def ternaryGaussianScore (j : Fin 3) (k : Fin 2)
    (x : EuclideanSpace ℝ ternaryPhaseSupport) : ℝ :=
  (matrixEuclideanMap (ternaryRoleGaussianMatrix j)ᵀ x).ofLp k
theorem ternaryGaussianScore_eq_inner (j : Fin 3) (k : Fin 2)
    (x : EuclideanSpace ℝ ternaryPhaseSupport) :
    ternaryGaussianScore j k x =
      ⟪toLp 2 (fun a => ternaryRoleGaussianMatrix j a k), x⟫ := by
  change ((ternaryRoleGaussianMatrix j)ᵀ *ᵥ x.ofLp) k = _
  simp [Matrix.mulVec, dotProduct, PiLp.inner_apply, Real.inner_apply, mul_comm]
theorem ternaryGaussianScore_mean (j : Fin 3) (k : Fin 2) :
    (∫ x, ternaryGaussianScore j k x ∂stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)) = 0 := by
  simp_rw [ternaryGaussianScore_eq_inner]
  exact stdGaussian_linear_mean _
theorem ternaryGaussianScore_second (j l : Fin 3) (k m : Fin 2) :
    (∫ x, ternaryGaussianScore j k x * ternaryGaussianScore l m x
        ∂stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)) =
      ∑ a : ternaryPhaseSupport,
        (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a} *
          (ternaryNoiseScore k.succ (a.val j) * ternaryNoiseScore m.succ (a.val l)) := by
  simp_rw [ternaryGaussianScore_eq_inner]
  rw [stdGaussian_linear_second, ← ternaryRoleGaussianGram]
  simp [PiLp.inner_apply, Real.inner_apply, Matrix.mul_apply, mul_comm]
theorem ternaryGaussian_role_pair_marginal (j : Fin 3) :
    (stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)).map
      (fun x => MeasurableEquiv.finTwoArrow (matrixEuclideanMap (ternaryRoleGaussianMatrix j)ᵀ x).ofLp) =
        gaussianPairMeasure := by
  let f := matrixEuclideanMap (ternaryRoleGaussianMatrix j)ᵀ
  let g := fun x : EuclideanSpace ℝ (Fin 2) => MeasurableEquiv.finTwoArrow x.ofLp
  change (stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)).map (g ∘ f) = _
  rw [← Measure.map_map (by fun_prop : Measurable g) f.continuous.measurable]
  change ((stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)).map
    (matrixEuclideanMap (ternaryRoleGaussianMatrix j)ᵀ)).map g = _
  rw [ternaryGaussian_role_marginal]
  exact stdGaussian_finTwo_map_pair
end PhaseHaar
end Green17
end
section
open MeasureTheory
open scoped BigOperators
namespace Green17
theorem wordMode_power_expand {ι K : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype K]
    (φ : (i : ι) → K → A i → ℝ) (c : (ι → K) → ℝ) (x : (i : ι) → A i) (p : ℕ) :
    (∑ k, c k * ∏ i, φ i (k i) (x i))^p =
      ∑ w : Fin p → (ι → K), (∏ j, c (w j)) * ∏ i, ∏ j, φ i (w j i) (x i) := by
  classical
  have hh := Fintype.prod_sum (fun (_ : Fin p) (k : ι → K) =>
    c k * ∏ i, φ i (k i) (x i))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.prod_mul_distrib, Finset.prod_comm (s := (Finset.univ : Finset (Fin p)))
    (t := (Finset.univ : Finset ι))]
theorem productMode_integral_eq_weight_sum {K A : Type*} {n p : ℕ} {X : Fin n → Type*}
    [Fintype K] [Fintype A] [∀ i, MeasurableSpace (X i)]
    (μ : (i : Fin n) → Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (u : Fin n → A → ℝ) (ψ : (i : Fin n) → K → X i → ℝ) (φ : Fin n → K → A → ℝ)
    (c : (Fin n → K) → ℝ)
    (hi : ∀ i (w : Fin p → K), Integrable (fun y => ∏ j, ψ i (w j) y) (μ i))
    (hm : ∀ i (w : Fin p → K), (∫ y, ∏ j, ψ i (w j) y ∂μ i) =
      ∑ a, u i a * ∏ j, φ i (w j) a) :
    (∫ x : (i : Fin n) → X i, (∑ k, c k * ∏ i, ψ i (k i) (x i))^p ∂Measure.pi μ) =
      ∑ x : Fin n → A, varyingWordMass u x * (∑ k, c k * ∏ i, φ i (k i) (x i))^p := by
  classical
  simp_rw [wordMode_power_expand]
  rw [integral_finsetSum _ (fun w _ => (Integrable.fintype_prod_dep
    (fun i => hi i (fun j => w j i))).const_mul _)]
  simp only [integral_const_mul]
  calc
    _ = ∑ w : Fin p → (Fin n → K), (∏ j, c (w j)) *
        ∏ i, ∑ a, u i a * ∏ j, φ i (w j i) a := by
      apply Finset.sum_congr rfl
      intro w _
      congr 1
      rw [integral_fintype_prod_eq_prod (fun i y => ∏ j, ψ i (w j i) y)]
      exact Finset.prod_congr rfl (fun i _ => hm i (fun j => w j i))
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      have hs :
          (∑ x : Fin n → A, varyingWordMass u x * ∏ i, ∏ j, φ i (w j i) (x i)) =
          ∏ i, ∑ a, u i a * ∏ j, φ i (w j i) a := by
        simp only [varyingWordMass, ← Finset.prod_mul_distrib]
        exact (Fintype.prod_sum (fun (i : Fin n) (a : A) => u i a * ∏ j, φ i (w j i) a)).symm
      rw [← hs, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
end Green17
end
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Green17
abbrev RoleHybridSite : Bool → Type
  | false => Fin 3
  | true => ℝ × ℝ
instance roleHybridSiteMeasurable : (b : Bool) → MeasurableSpace (RoleHybridSite b)
  | false => inferInstanceAs (MeasurableSpace (Fin 3))
  | true => inferInstanceAs (MeasurableSpace (ℝ × ℝ))
noncomputable def ternaryRoleMeasure : Measure (Fin 3) :=
  (1/3 : ℝ≥0∞) • Measure.count
instance : IsFiniteMeasure ternaryRoleMeasure :=
  Measure.smul_finite _ (by norm_num)
noncomputable def roleHybridSiteMeasure (b : Bool) : Measure (RoleHybridSite b) :=
  match b with
  | true => gaussianPairMeasure
  | false => ternaryRoleMeasure
instance (b : Bool) : IsFiniteMeasure (roleHybridSiteMeasure b) := by
  cases b
  · change IsFiniteMeasure ternaryRoleMeasure
    infer_instance
  · change IsFiniteMeasure gaussianPairMeasure
    infer_instance
noncomputable def roleHybridSiteMode (b : Bool) (k : Fin 3) :
    RoleHybridSite b → ℝ :=
  match b with
  | true => gaussianPairMode k
  | false => ternaryNoiseScore k
theorem roleHybridSiteMode_integrable {p : ℕ} (b : Bool) (w : Fin p → Fin 3) :
    Integrable (fun x => ∏ j, roleHybridSiteMode b (w j) x) (roleHybridSiteMeasure b) := by
  cases b
  · change Integrable (fun x : Fin 3 => ∏ j, ternaryNoiseScore (w j) x)
      ternaryRoleMeasure
    exact Integrable.of_finite
  · exact gaussianPairMode_integrable w
theorem roleHybridSiteMode_moment {p : ℕ} (hp : p ≤ 4) (b : Bool) (w : Fin p → Fin 3) :
    (∫ x, ∏ j, roleHybridSiteMode b (w j) x ∂roleHybridSiteMeasure b) =
      ∑ a, hybridAtomMass b a * ∏ j, hybridMode b (w j) a := by
  cases b
  · change (∫ x : Fin 3, ∏ j, ternaryNoiseScore (w j) x ∂ternaryRoleMeasure) = _
    have hsing (a : Fin 3) : ternaryRoleMeasure.real {a} = ternaryNoiseWeight a := by
      simp [ternaryRoleMeasure, Measure.real, ternaryNoiseWeight]
    have hi : Integrable (fun x : Fin 3 => ∏ j, ternaryNoiseScore (w j) x) ternaryRoleMeasure :=
      Integrable.of_finite
    rw [integral_fintype hi]
    simp only [hsing, smul_eq_mul]
    have hu : ∑ a : Fin 3, ternaryNoiseWeight a = 1 := by
      norm_num [Fin.sum_univ_three, ternaryNoiseWeight]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    calc
      _ = (ternaryNoiseWeight a * ∏ j, ternaryNoiseScore (w j) a) *
          ∑ b, ternaryNoiseWeight b := by rw [hu, mul_one]
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        simp [hybridAtomMass, hybridMode, hybridModeLeft, hybridModeRight]
        ring
  · exact gaussianPairMode_moment hp w
theorem roleHybridMode_fourth {n : ℕ} (b : Fin n → Bool)
    (d : ℕ) (c : (Fin n → Fin 3) → ℝ) (hc : ∀ k, d < varyingDegree k → c k = 0) :
    (∫ x : (i : Fin n) → RoleHybridSite (b i),
      (∑ k, c k * ∏ i, roleHybridSiteMode (b i) (k i) (x i))^4
      ∂Measure.pi (fun i => roleHybridSiteMeasure (b i))) ≤
      ((36:ℝ)^(2*d) * ∑ k, (c k)^2)^2 := by
  rw [productMode_integral_eq_weight_sum (fun i => roleHybridSiteMeasure (b i))
    (fun i => hybridAtomMass (b i)) (fun i => roleHybridSiteMode (b i))
    (fun i => hybridMode (b i)) c
    (fun i => roleHybridSiteMode_integrable (b i)) (fun i => roleHybridSiteMode_moment le_rfl (b i))]
  exact finiteHybrid_quartic b d c hc
theorem roleHybridMode_second {n : ℕ} (b : Fin n → Bool)
    (c : (Fin n → Fin 3) → ℝ) :
    (∫ x : (i : Fin n) → RoleHybridSite (b i),
      (∑ k, c k * ∏ i, roleHybridSiteMode (b i) (k i) (x i))^2
      ∂Measure.pi (fun i => roleHybridSiteMeasure (b i))) = ∑ k, (c k)^2 := by
  rw [productMode_integral_eq_weight_sum (fun i => roleHybridSiteMeasure (b i))
    (fun i => hybridAtomMass (b i)) (fun i => roleHybridSiteMode (b i))
    (fun i => hybridMode (b i)) c
    (fun i => roleHybridSiteMode_integrable (b i)) (fun i => roleHybridSiteMode_moment (by decide) (b i))]
  exact varyingModeSum_energy (fun i => hybridAtomMass (b i)) (fun i => hybridMode (b i))
    (fun i => hybridMode_orthogonal (b i)) c
theorem roleHybridMode_integrable_pow {n : ℕ} (b : Fin n → Bool)
    (c : (Fin n → Fin 3) → ℝ) (p : ℕ) :
    Integrable (fun x : (i : Fin n) → RoleHybridSite (b i) =>
      (∑ k, c k * ∏ i, roleHybridSiteMode (b i) (k i) (x i))^p)
      (Measure.pi (fun i => roleHybridSiteMeasure (b i))) := by
  simp_rw [wordMode_power_expand]
  exact integrable_finsetSum _ (fun w _ => (Integrable.fintype_prod_dep
    (fun i => roleHybridSiteMode_integrable (b i) (fun j => w j i))).const_mul _)
end Green17
end
section
open MeasureTheory Filter
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
variable {S : Type*} [Fintype S] [DecidableEq S]
def siteModeDegree (w : S → Fin 3) : ℕ := Fintype.card {s // w s ≠ 0}
variable {I : Type*} (S' : I → Type*) [∀ i, Fintype (S' i)] [∀ i, DecidableEq (S' i)]
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17
abbrev JointHybridBlock : Bool → Type
  | false => ternaryPhaseSupport
  | true => EuclideanSpace ℝ ternaryPhaseSupport
instance jointHybridBlockMeasurable : (b : Bool) → MeasurableSpace (JointHybridBlock b)
  | false => inferInstanceAs (MeasurableSpace ternaryPhaseSupport)
  | true => inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ ternaryPhaseSupport))
noncomputable def jointHybridBlockMeasure (b : Bool) : Measure (JointHybridBlock b) :=
  match b with
  | false => (ternaryPhaseProbability : Measure ternaryPhaseSupport)
  | true => stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)
instance jointHybridBlockProbability (b : Bool) : IsProbabilityMeasure (jointHybridBlockMeasure b) := by
  cases b
  · exact inferInstanceAs (IsProbabilityMeasure (ternaryPhaseProbability : Measure ternaryPhaseSupport))
  · exact inferInstanceAs (IsProbabilityMeasure (stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)))
noncomputable def jointHybridRole (b : Bool) (j : Fin 3) :
    JointHybridBlock b → RoleHybridSite b :=
  match b with
  | false => fun x => x.val j
  | true => fun x => MeasurableEquiv.finTwoArrow
    (matrixEuclideanMap (ternaryRoleGaussianMatrix j)ᵀ x).ofLp
theorem measurable_jointHybridRole (b : Bool) (j : Fin 3) : Measurable (jointHybridRole b j) := by
  cases b
  · exact measurable_of_finite _
  · change Measurable (fun x : EuclideanSpace ℝ ternaryPhaseSupport =>
      MeasurableEquiv.finTwoArrow (matrixEuclideanMap (ternaryRoleGaussianMatrix j)ᵀ x).ofLp)
    fun_prop
theorem ternaryRoleMeasure_atom (a : Fin 3) :
    ternaryRoleMeasure.real {a} = ternaryNoiseWeight a := by
  simp [ternaryRoleMeasure, Measure.real, ternaryNoiseWeight]
theorem ternaryPhase_role_marginal (j : Fin 3) :
    (ternaryPhaseProbability : Measure ternaryPhaseSupport).map (fun x => x.val j) =
      ternaryRoleMeasure := by
  apply MeasureTheory.ext_iff_measureReal_singleton.mpr
  intro a
  rw [ternaryRoleMeasure_atom, map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton _)]
  let s := Finset.univ.filter (fun x : ternaryPhaseSupport => x.val j = a)
  have hs : (s : Set ternaryPhaseSupport) = (fun x : ternaryPhaseSupport => x.val j) ⁻¹' {a} := by
    ext x
    simp [s]
  rw [← hs, ← sum_measureReal_singleton]
  simpa only [s, Finset.sum_filter] using ternaryPhaseProbability_uniform_role j a
theorem jointHybrid_role_marginal (b : Bool) (j : Fin 3) :
    (jointHybridBlockMeasure b).map (jointHybridRole b j) = roleHybridSiteMeasure b := by
  cases b
  · exact ternaryPhase_role_marginal j
  · exact ternaryGaussian_role_pair_marginal j
theorem jointHybrid_role_row_marginal {n : ℕ} (b : Fin n → Bool) (j : Fin 3) :
    (Measure.pi (fun i => jointHybridBlockMeasure (b i))).map
      (fun x i => jointHybridRole (b i) j (x i)) =
        Measure.pi (fun i => roleHybridSiteMeasure (b i)) := by
  rw [Measure.pi_map_pi (fun i => (measurable_jointHybridRole (b i) j).aemeasurable)]
  simp_rw [jointHybrid_role_marginal]
theorem measurePreserving_jointHybridRoleRow {n : ℕ} (b : Fin n → Bool) (j : Fin 3) :
    MeasurePreserving (fun x i => jointHybridRole (b i) j (x i))
      (Measure.pi (fun i => jointHybridBlockMeasure (b i)))
      (Measure.pi (fun i => roleHybridSiteMeasure (b i))) := by
  refine ⟨measurable_pi_iff.mpr (fun i => (measurable_jointHybridRole (b i) j).comp
    (measurable_pi_apply i)), jointHybrid_role_row_marginal b j⟩
end Green17.PhaseHaar
end
section
open MeasureTheory
open scoped BigOperators
namespace Green17
theorem linear_score_sq {D : Type*} [Fintype D] (a v : D → ℝ) :
    (∑ i, a i * v i)^2 = ∑ i, ∑ j, (a i * a j) * (v i * v j) := by
  rw [pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl fun i _ => ?_
  apply Finset.sum_congr rfl fun j _ => ?_
  ring
theorem linear_score_moments_match
    {D X Y : Type*} [Fintype D] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}
    (a : D → ℝ) (V : D → X → ℝ) (W : D → Y → ℝ)
    (hv : ∀ i, Integrable (V i) μ) (hw : ∀ i, Integrable (W i) ν)
    (hvv : ∀ i j, Integrable (fun x => V i x * V j x) μ)
    (hww : ∀ i j, Integrable (fun x => W i x * W j x) ν)
    (m1 : ∀ i, (∫ x, V i x ∂μ) = ∫ x, W i x ∂ν)
    (m2 : ∀ i j, (∫ x, V i x * V j x ∂μ) = ∫ x, W i x * W j x ∂ν) :
    ((∫ x, (∑ i, a i * V i x) ∂μ) = ∫ x, (∑ i, a i * W i x) ∂ν) ∧
      ((∫ x, (∑ i, a i * V i x)^2 ∂μ) = ∫ x, (∑ i, a i * W i x)^2 ∂ν) := by
  constructor
  · rw [integral_finsetSum _ (fun i _ => (hv i).const_mul (a i)),
      integral_finsetSum _ (fun i _ => (hw i).const_mul (a i))]
    simp only [integral_const_mul, m1]
  · simp only [linear_score_sq]
    have lhs (i j : D) : Integrable (fun x => (a i * a j) * (V i x * V j x)) μ :=
      (hvv i j).const_mul _
    have rhs (i j : D) : Integrable (fun x => (a i * a j) * (W i x * W j x)) ν :=
      (hww i j).const_mul _
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => lhs i j)),
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => rhs i j))]
    apply Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => lhs i j), integral_finsetSum _ (fun j _ => rhs i j)]
    simp only [integral_const_mul, m2]
end Green17
end
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace Green17.PhaseHaar
open Green17
abbrev PhaseScoreIndex := Fin 3 × Fin 2
noncomputable def jointSiteScore (b : Bool) (e : PhaseScoreIndex)
    (x : JointHybridBlock b) : ℝ :=
  roleHybridSiteMode b (e.2.succ) (jointHybridRole b e.1 x)
theorem jointSiteScore_true (e : PhaseScoreIndex) (x : JointHybridBlock true) :
    jointSiteScore true e x = ternaryGaussianScore e.1 e.2 x := by
  rcases e with ⟨j,k⟩
  fin_cases k <;>
    simp [jointSiteScore, roleHybridSiteMode, jointHybridRole, gaussianPairMode,
      ternaryGaussianScore, MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo,
      piFinTwoEquiv]
theorem jointSiteScore_memLp (b : Bool) (e : PhaseScoreIndex) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (jointSiteScore b e) p (jointHybridBlockMeasure b) := by
  cases b
  · letI := jointHybridBlockProbability false
    have hm : Measurable (jointSiteScore false e) := measurable_of_finite _
    refine MemLp.of_bound hm.aestronglyMeasurable (∑ x, ‖jointSiteScore false e x‖) ?_
    exact Filter.Eventually.of_forall fun x =>
      Finset.single_le_sum (fun y _ => norm_nonneg (jointSiteScore false e y)) (Finset.mem_univ x)
  · have hh : jointSiteScore true e =
        fun x => ⟪WithLp.toLp 2 (fun a => ternaryRoleGaussianMatrix e.1 a e.2),x⟫ :=
      funext (fun x => (jointSiteScore_true e x).trans (ternaryGaussianScore_eq_inner _ _ _))
    rw [hh]
    exact MemLp.continuousLinearMap_comp
      (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)) p hp)
      (innerSL ℝ (WithLp.toLp 2 (fun a => ternaryRoleGaussianMatrix e.1 a e.2)))
theorem jointSiteScore_mean (b : Bool) (e : PhaseScoreIndex) :
    (∫ x, jointSiteScore b e x ∂jointHybridBlockMeasure b) = 0 := by
  cases b
  · change (∫ x : ternaryPhaseSupport, ternaryNoiseScore e.2.succ (x.val e.1)
        ∂(ternaryPhaseProbability : Measure ternaryPhaseSupport)) = _
    rw [integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul]
    exact ternaryRoleGaussian_discrete_mean e.1 e.2
  · simp_rw [jointSiteScore_true]
    exact ternaryGaussianScore_mean e.1 e.2
theorem jointSiteScore_second_match (e f : PhaseScoreIndex) :
    (∫ x, jointSiteScore false e x * jointSiteScore false f x ∂jointHybridBlockMeasure false) =
      ∫ x, jointSiteScore true e x * jointSiteScore true f x ∂jointHybridBlockMeasure true := by
  change (∫ x : ternaryPhaseSupport,
      ternaryNoiseScore e.2.succ (x.val e.1) * ternaryNoiseScore f.2.succ (x.val f.1)
      ∂(ternaryPhaseProbability : Measure ternaryPhaseSupport)) = _
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul, jointSiteScore_true]
  exact (ternaryGaussianScore_second e.1 f.1 e.2 f.2).symm
noncomputable def jointSiteLinear (b : Bool) (a : PhaseScoreIndex → ℝ)
    (x : JointHybridBlock b) : ℝ := ∑ e, a e * jointSiteScore b e x
theorem jointSiteLinear_memLp (b : Bool) (a : PhaseScoreIndex → ℝ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (jointSiteLinear b a) p (jointHybridBlockMeasure b) := by
  have h := memLp_finsetSum' Finset.univ
    (fun e _ => (jointSiteScore_memLp b e p hp).const_mul (a e))
  have he : (∑ e : PhaseScoreIndex, fun x : JointHybridBlock b => a e * jointSiteScore b e x) =
    jointSiteLinear b a := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [← he]
  exact h
theorem jointSiteLinear_moments (a : PhaseScoreIndex → ℝ) :
    ((∫ x, jointSiteLinear false a x ∂jointHybridBlockMeasure false) =
      ∫ x, jointSiteLinear true a x ∂jointHybridBlockMeasure true) ∧
    ((∫ x, (jointSiteLinear false a x)^2 ∂jointHybridBlockMeasure false) =
      ∫ x, (jointSiteLinear true a x)^2 ∂jointHybridBlockMeasure true) := by
  apply linear_score_moments_match
  · intro e
    exact memLp_one_iff_integrable.1 (jointSiteScore_memLp false e 1 (by simp))
  · intro e
    exact memLp_one_iff_integrable.1 (jointSiteScore_memLp true e 1 (by simp))
  · intro e f
    exact (jointSiteScore_memLp false e 2 (by simp)).integrable_mul (jointSiteScore_memLp false f 2 (by simp))
  · intro e f
    exact (jointSiteScore_memLp true e 2 (by simp)).integrable_mul (jointSiteScore_memLp true f 2 (by simp))
  · intro e
    rw [jointSiteScore_mean, jointSiteScore_mean]
  · exact jointSiteScore_second_match
theorem jointSite_phase_replace (A : ℝ) (a : PhaseScoreIndex → ℝ) :
    ‖(∫ x, smoothPhase 1 (A + jointSiteLinear false a x) ∂jointHybridBlockMeasure false) -
      ∫ x, smoothPhase 1 (A + jointSiteLinear true a x) ∂jointHybridBlockMeasure true‖ ≤
      4 * ((∫ x, |jointSiteLinear false a x|^3 ∂jointHybridBlockMeasure false) +
      ∫ x, |jointSiteLinear true a x|^3 ∂jointHybridBlockMeasure true) := by
  letI := jointHybridBlockProbability false
  letI := jointHybridBlockProbability true
  obtain ⟨h₁,h₂⟩ := jointSiteLinear_moments a
  apply scalar_hybrid_replacement A _ _ _ _ _ _ _ _ h₁ h₂
  · exact memLp_one_iff_integrable.1 (jointSiteLinear_memLp false a 1 (by simp))
  · exact memLp_one_iff_integrable.1 (jointSiteLinear_memLp true a 1 (by simp))
  · exact (jointSiteLinear_memLp false a 2 (by simp)).integrable_sq
  · exact (jointSiteLinear_memLp true a 2 (by simp)).integrable_sq
  · simpa only [Real.norm_eq_abs] using (jointSiteLinear_memLp false a 3 (by simp)).integrable_norm_pow'
  · simpa only [Real.norm_eq_abs] using (jointSiteLinear_memLp true a 3 (by simp)).integrable_norm_pow'
end Green17.PhaseHaar
end
section
open MeasureTheory
namespace Green17
theorem integral_third_le_influence {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f : X → ℝ) {C I : ℝ}
    (hf : MemLp (fun x => |f x|) (ENNReal.ofReal 2) μ)
    (hf₂ : MemLp (fun x => (f x)^2) (ENNReal.ofReal 2) μ)
    (hC : 0 ≤ C) (hI : 0 ≤ I)
    (hvar : (∫ x, (f x)^2 ∂μ) ≤ I)
    (hfourth : (∫ x, (f x)^4 ∂μ) ≤ C^2 * I^2) :
    (∫ x, |f x|^3 ∂μ) ≤ C * (I * Real.sqrt I) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
    (Filter.Eventually.of_forall fun x => abs_nonneg (f x))
    (Filter.Eventually.of_forall fun x => sq_nonneg (f x)) hf hf₂
  simp only [← Real.sqrt_eq_rpow] at hh
  have heq : (fun x => |f x| * (f x)^2) = fun x => |f x|^3 := by
    funext x
    calc
      _ = |f x| * |f x|^2 := by rw [sq_abs]
      _ = _ := by ring
  simp only [Real.rpow_two, sq_abs, ← pow_mul, Nat.reduceMul, heq] at hh
  calc
    _ ≤ Real.sqrt (∫ x, (f x)^2 ∂μ) * Real.sqrt (∫ x, (f x)^4 ∂μ) := hh
    _ ≤ Real.sqrt I * Real.sqrt (C^2 * I^2) :=
      mul_le_mul (Real.sqrt_le_sqrt hvar) (Real.sqrt_le_sqrt hfourth)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [← mul_pow, Real.sqrt_sq (mul_nonneg hC hI)]
      ring
end Green17
end
section
open scoped BigOperators
namespace Green17
variable {K : Type*} [Fintype K] [DecidableEq K] [Zero K] {n : ℕ}
noncomputable def modeInfluence (c : (Fin n → K) → ℝ) (i : Fin n) : ℝ :=
  ∑ k, if k i = 0 then 0 else (c k)^2
theorem modeInfluence_nonneg (c : (Fin n → K) → ℝ) (i : Fin n) :
    0 ≤ modeInfluence c i := by
  exact Finset.sum_nonneg fun k _ => by split <;> positivity
theorem sum_modeInfluence (c : (Fin n → K) → ℝ) :
    ∑ i, modeInfluence c i = ∑ k, (varyingDegree k : ℝ)*(c k)^2 := by
  unfold modeInfluence
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have h (i : Fin n) : (if k i = 0 then 0 else (c k)^2) =
      (if k i ≠ 0 then (c k)^2 else 0) := by by_cases hi : k i = 0 <;> simp [hi]
  simp_rw [h]
  rw [← Finset.sum_filter]
  simp [varyingDegree, nsmul_eq_mul]
theorem sum_modeInfluence_le (c : (Fin n → K) → ℝ) (d : ℕ)
    (hc : ∀ k, d < varyingDegree k → c k = 0) :
    ∑ i, modeInfluence c i ≤ (d : ℝ)*∑ k, (c k)^2 := by
  rw [sum_modeInfluence, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  by_cases h : varyingDegree k ≤ d
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)
  · simp [hc k (lt_of_not_ge h)]
noncomputable def activeModeCoeffs (c : (Fin n → K) → ℝ) (i : Fin n) :
    (Fin n → K) → ℝ := fun k => if k i = 0 then 0 else c k
theorem activeModeCoeffs_energy (c : (Fin n → K) → ℝ) (i : Fin n) :
    ∑ k, (activeModeCoeffs c i k)^2 = modeInfluence c i := by
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k i = 0 <;> simp [modeInfluence, activeModeCoeffs, h]
theorem activeModeCoeffs_degree (c : (Fin n → K) → ℝ) (i : Fin n) (d : ℕ)
    (hc : ∀ k, d < varyingDegree k → c k = 0) :
    ∀ k, d < varyingDegree k → activeModeCoeffs c i k = 0 := by
  intro k hk
  simp [activeModeCoeffs, hc k hk]
end Green17
end
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17
variable {n : ℕ}
noncomputable def hybridRowPolynomial (b : Fin n → Bool) (c : (Fin n → Fin 3) → ℝ)
    (x : (i : Fin n) → RoleHybridSite (b i)) : ℝ :=
  ∑ k, c k * ∏ i, roleHybridSiteMode (b i) (k i) (x i)
noncomputable def jointHybridPolynomial (b : Fin n → Bool) (j : Fin 3)
    (c : (Fin n → Fin 3) → ℝ) (x : (i : Fin n) → JointHybridBlock (b i)) : ℝ :=
  hybridRowPolynomial b c (fun i => jointHybridRole (b i) j (x i))
noncomputable def jointHybridLaw (b : Fin n → Bool) :
    Measure ((i : Fin n) → JointHybridBlock (b i)) :=
  Measure.pi (fun i => jointHybridBlockMeasure (b i))
instance (b : Fin n → Bool) : IsProbabilityMeasure (jointHybridLaw b) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i => jointHybridBlockMeasure (b i))))
theorem jointHybridPolynomial_pow_integral (b : Fin n → Bool) (j : Fin 3)
    (c : (Fin n → Fin 3) → ℝ) (p : ℕ) :
    (∫ x, (jointHybridPolynomial b j c x)^p ∂jointHybridLaw b) =
      ∫ x, (hybridRowPolynomial b c x)^p ∂Measure.pi (fun i => roleHybridSiteMeasure (b i)) := by
  let m := measurePreserving_jointHybridRoleRow b j
  let f : (i : Fin n) → JointHybridBlock (b i) → RoleHybridSite (b i) :=
    fun i => jointHybridRole (b i) j
  let g := fun x => (hybridRowPolynomial b c x)^p
  have hg : Integrable g (Measure.pi (fun i => roleHybridSiteMeasure (b i))) :=
    roleHybridMode_integrable_pow b c p
  have hm : AEStronglyMeasurable g (Measure.map (fun x i => f i (x i)) (jointHybridLaw b)) := by
    change AEStronglyMeasurable g (Measure.map (fun x i => f i (x i))
      (Measure.pi (fun i => jointHybridBlockMeasure (b i))))
    rw [m.map_eq]
    exact hg.aestronglyMeasurable
  exact (integral_map m.measurable.aemeasurable hm).symm.trans (congrArg (integral · g) m.map_eq)
theorem jointHybridPolynomial_integrable_pow (b : Fin n → Bool) (j : Fin 3)
    (c : (Fin n → Fin 3) → ℝ) (p : ℕ) :
    Integrable (fun x => (jointHybridPolynomial b j c x)^p) (jointHybridLaw b) := by
  let m := measurePreserving_jointHybridRoleRow b j
  have h : Integrable (fun x => (hybridRowPolynomial b c x)^p)
      (Measure.pi (fun i => roleHybridSiteMeasure (b i))) := roleHybridMode_integrable_pow b c p
  rw [← m.map_eq] at h
  exact h.comp_measurable m.measurable
theorem jointHybridPolynomial_second (b : Fin n → Bool) (j : Fin 3)
    (c : (Fin n → Fin 3) → ℝ) :
    (∫ x, (jointHybridPolynomial b j c x)^2 ∂jointHybridLaw b) = ∑ k, (c k)^2 := by
  rw [jointHybridPolynomial_pow_integral]
  exact roleHybridMode_second b c
theorem jointHybridPolynomial_fourth (b : Fin n → Bool) (j : Fin 3)
    (c : (Fin n → Fin 3) → ℝ) (d : ℕ) (hc : ∀ k, d < varyingDegree k → c k = 0) :
    (∫ x, (jointHybridPolynomial b j c x)^4 ∂jointHybridLaw b) ≤
      ((36:ℝ)^(2*d) * ∑ k, (c k)^2)^2 := by
  rw [jointHybridPolynomial_pow_integral]
  exact roleHybridMode_fourth b d c hc
theorem jointHybridPolynomial_active_third (b : Fin n → Bool) (j : Fin 3)
    (c : (Fin n → Fin 3) → ℝ) (i : Fin n) (d : ℕ) (hc : ∀ k, d < varyingDegree k → c k = 0) :
    (∫ x, |jointHybridPolynomial b j (activeModeCoeffs c i) x|^3 ∂jointHybridLaw b) ≤
      (36:ℝ)^(2*d) * (modeInfluence c i * Real.sqrt (modeInfluence c i)) := by
  let v := jointHybridPolynomial b j (activeModeCoeffs c i)
  have hi₁ : Integrable v (jointHybridLaw b) := by
    simpa only [pow_one, v] using jointHybridPolynomial_integrable_pow b j (activeModeCoeffs c i) 1
  have hi₂ : Integrable (fun x => (v x)^2) (jointHybridLaw b) :=
    jointHybridPolynomial_integrable_pow b j (activeModeCoeffs c i) 2
  have hi₄ : Integrable (fun x => (v x)^4) (jointHybridLaw b) :=
    jointHybridPolynomial_integrable_pow b j (activeModeCoeffs c i) 4
  have hm₁ : MemLp (fun x => |v x|) 2 (jointHybridLaw b) :=
    (memLp_two_iff_integrable_sq hi₁.abs.aestronglyMeasurable).2 (by simpa only [sq_abs] using hi₂)
  have hm₂ : MemLp (fun x => (v x)^2) 2 (jointHybridLaw b) :=
    (memLp_two_iff_integrable_sq hi₂.aestronglyMeasurable).2
      (by simpa only [← pow_mul, Nat.reduceMul] using hi₄)
  have h₂ := jointHybridPolynomial_second b j (activeModeCoeffs c i)
  have h₄ := jointHybridPolynomial_fourth b j (activeModeCoeffs c i) d
    (activeModeCoeffs_degree c i d hc)
  rw [activeModeCoeffs_energy] at h₂ h₄
  refine integral_third_le_influence v (by simpa using hm₁) (by simpa using hm₂)
    (by positivity) (modeInfluence_nonneg c i) h₂.le ?_
  simpa only [mul_pow] using h₄
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17
variable {n : ℕ}
noncomputable def siteSliceCoefficient
    (b : Fin (n+1) → Bool) (j : Fin 3) (c : (Fin (n+1) → Fin 3) → ℝ)
    (i : Fin (n+1)) (k : Fin 3) (z : ∀ t : Fin n, JointHybridBlock (b (i.succAbove t))) : ℝ :=
  ∑ w : Fin n → Fin 3, c (Fin.insertNth i k w) *
    ∏ t, roleHybridSiteMode (b (i.succAbove t)) (w t) (jointHybridRole (b (i.succAbove t)) j (z t))
theorem roleHybridSiteMode_zero (b : Bool) (x : RoleHybridSite b) :
    roleHybridSiteMode b 0 x = 1 := by
  cases b
  · change ternaryNoiseScore 0 x = 1
    simp [ternaryNoiseScore]
  · change gaussianPairMode 0 x = 1
    norm_num +decide [gaussianPairMode]
theorem jointHybridPolynomial_split_site
    (b : Fin (n+1) → Bool) (j : Fin 3) (c : (Fin (n+1) → Fin 3) → ℝ)
    (i : Fin (n+1)) (x : ∀ t, JointHybridBlock (b t)) :
    jointHybridPolynomial b j c x =
      siteSliceCoefficient b j c i 0 (fun t => x (i.succAbove t)) +
        ∑ k : Fin 2, siteSliceCoefficient b j c i k.succ (fun t => x (i.succAbove t)) *
          jointSiteScore (b i) (j,k) (x i) := by
  classical
  let g := fun w : Fin (n+1) → Fin 3 =>
    c w * ∏ t, roleHybridSiteMode (b t) (w t) (jointHybridRole (b t) j (x t))
  change (∑ w, g w) = _
  let e := Fin.insertNthEquiv (fun _ : Fin (n+1) => Fin 3) i
  rw [← (Fintype.sum_equiv e (fun w => g (e w)) g (fun _ => rfl)),
    Fintype.sum_prod_type]
  have hh (k : Fin 3) :
      (∑ w : Fin n → Fin 3, g (e (k,w))) =
      siteSliceCoefficient b j c i k (fun t => x (i.succAbove t)) *
        roleHybridSiteMode (b i) k (jointHybridRole (b i) j (x i)) := by
    unfold siteSliceCoefficient
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w _
    change c (Fin.insertNth i k w) * (∏ t,
      roleHybridSiteMode (b t) (Fin.insertNth (α := fun _ => Fin 3) i k w t) (jointHybridRole (b t) j (x t))) = _
    rw [Fin.prod_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    ring
  simp_rw [hh]
  rw [Fin.sum_univ_succ]
  rw [roleHybridSiteMode_zero, mul_one]
  rfl
theorem jointHybrid_sum_split_site
    (b : Fin (n+1) → Bool) (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ)
    (i : Fin (n+1)) (x : ∀ t, JointHybridBlock (b t)) :
    (∑ j, jointHybridPolynomial b j (c j) x) =
      (∑ j, siteSliceCoefficient b j (c j) i 0 (fun t => x (i.succAbove t))) +
        jointSiteLinear (b i)
          (fun e => siteSliceCoefficient b e.1 (c e.1) i e.2.succ (fun t => x (i.succAbove t)))
          (x i) := by
  calc
    _ = ∑ j, (siteSliceCoefficient b j (c j) i 0 (fun t => x (i.succAbove t)) +
        ∑ k : Fin 2, siteSliceCoefficient b j (c j) i k.succ (fun t => x (i.succAbove t)) *
          jointSiteScore (b i) (j,k) (x i)) :=
      Finset.sum_congr rfl (fun j _ => jointHybridPolynomial_split_site b j (c j) i x)
    _ = _ := by rw [Finset.sum_add_distrib, jointSiteLinear, Fintype.sum_prod_type]
theorem siteSliceCoefficient_active
    (b : Fin (n+1) → Bool) (j : Fin 3) (c : (Fin (n+1) → Fin 3) → ℝ)
    (i : Fin (n+1)) (k : Fin 3) (z : ∀ t : Fin n, JointHybridBlock (b (i.succAbove t))) :
    siteSliceCoefficient b j (activeModeCoeffs c i) i k z =
      if k = 0 then 0 else siteSliceCoefficient b j c i k z := by
  by_cases hk : k = 0 <;> simp [siteSliceCoefficient, activeModeCoeffs, hk]
theorem jointHybrid_active_sum_is_site_linear
    (b : Fin (n+1) → Bool) (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ)
    (i : Fin (n+1)) (x : ∀ t, JointHybridBlock (b t)) :
    (∑ j, jointHybridPolynomial b j (activeModeCoeffs (c j) i) x) =
      jointSiteLinear (b i)
        (fun e => siteSliceCoefficient b e.1 (c e.1) i e.2.succ (fun t => x (i.succAbove t)))
        (x i) := by
  rw [jointHybrid_sum_split_site]
  have hzero : (∑ j, siteSliceCoefficient b j (activeModeCoeffs (c j) i) i 0
      (fun t => x (i.succAbove t))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [siteSliceCoefficient_active, if_pos rfl]
  have htail : (fun e : PhaseScoreIndex => siteSliceCoefficient b e.1
      (activeModeCoeffs (c e.1) i) i e.2.succ (fun t => x (i.succAbove t))) =
        fun e => siteSliceCoefficient b e.1 (c e.1) i e.2.succ (fun t => x (i.succAbove t)) := by
    funext e
    rw [siteSliceCoefficient_active, if_neg (Fin.succ_ne_zero _)]
  rw [hzero, htail, zero_add]
end Green17.PhaseHaar
end
section
open MeasureTheory
open scoped BigOperators
namespace Green17
theorem abs_three_sum_cube_le (a b c : ℝ) :
    |a+b+c|^3 ≤ 27*(|a|^3+|b|^3+|c|^3) := by
  let m := max |a| (max |b| |c|)
  have ha : |a| ≤ m := le_max_left _ _
  have hb : |b| ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hc : |c| ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hu : |a+b+c| ≤ 3*m := by
    refine (abs_add_le (a+b) c).trans ?_
    linarith [abs_add_le a b]
  have hm : m^3 ≤ |a|^3+|b|^3+|c|^3 := by
    dsimp [m]
    by_cases h : |a| ≤ max |b| |c|
    · rw [max_eq_right h]
      by_cases hbc : |b| ≤ |c|
      · rw [max_eq_right hbc]
        linarith [show 0 ≤ |a|^3 by positivity, show 0 ≤ |b|^3 by positivity]
      · rw [max_eq_left (le_of_not_ge hbc)]
        linarith [show 0 ≤ |a|^3 by positivity, show 0 ≤ |c|^3 by positivity]
    · rw [max_eq_left (le_of_not_ge h)]
      linarith [show 0 ≤ |b|^3 by positivity, show 0 ≤ |c|^3 by positivity]
  calc
    _ ≤ (3*m)^3 := pow_le_pow_left₀ (abs_nonneg _) hu 3
    _ = 27*m^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by norm_num)
theorem integral_abs_three_sum_cube_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a b c : X → ℝ) (hm : AEStronglyMeasurable (fun x => |a x+b x+c x|^3) μ)
    (ha : Integrable (fun x => |a x|^3) μ)
    (hb : Integrable (fun x => |b x|^3) μ)
    (hc : Integrable (fun x => |c x|^3) μ) :
    (∫ x, |a x+b x+c x|^3 ∂μ) ≤
      27*((∫ x, |a x|^3 ∂μ)+(∫ x, |b x|^3 ∂μ)+(∫ x, |c x|^3 ∂μ)) := by
  have hdom : ∀ᵐ x ∂μ, ‖|a x+b x+c x|^3‖ ≤ 27*(|a x|^3+|b x|^3+|c x|^3) := by
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact abs_three_sum_cube_le _ _ _
  have hsum := ((ha.add hb).add hc).const_mul 27
  have ht := hsum.mono' hm hdom
  calc
    _ ≤ ∫ x, 27*(|a x|^3+|b x|^3+|c x|^3) ∂μ :=
      integral_mono_ae ht hsum (Filter.Eventually.of_forall fun x => abs_three_sum_cube_le _ _ _)
    _ = _ := by
      rw [integral_const_mul]
      exact congrArg (fun t : ℝ => 27*t) <| (integral_add (ha.add hb) hc).trans <|
        congrArg (fun t : ℝ => t + ∫ x, |c x|^3 ∂μ) (integral_add ha hb)
namespace PhaseHaar
theorem jointHybrid_active_sum_third {n : ℕ} (b : Fin n → Bool)
    (c : Fin 3 → (Fin n → Fin 3) → ℝ) (i : Fin n) (d : ℕ)
    (hc : ∀ j k, d < varyingDegree k → c j k = 0) :
    (∫ x, |∑ j, jointHybridPolynomial b j (activeModeCoeffs (c j) i) x|^3 ∂jointHybridLaw b) ≤
      (27*36^(2*d):ℝ) * ∑ j, modeInfluence (c j) i * Real.sqrt (modeInfluence (c j) i) := by
  let v := fun j : Fin 3 => jointHybridPolynomial b j (activeModeCoeffs (c j) i)
  have hi (j : Fin 3) : Integrable (v j) (jointHybridLaw b) := by
    simpa only [pow_one, v] using jointHybridPolynomial_integrable_pow b j
      (activeModeCoeffs (c j) i) 1
  have hi₃ (j : Fin 3) : Integrable (fun x => |v j x|^3) (jointHybridLaw b) := by
    simpa only [Real.norm_eq_abs, ← abs_pow, v] using
      (jointHybridPolynomial_integrable_pow b j (activeModeCoeffs (c j) i) 3).norm
  have hm : AEStronglyMeasurable (fun x => |v 0 x+v 1 x+v 2 x|^3) (jointHybridLaw b) :=
    (((hi 0).add (hi 1)).add (hi 2)).abs.aestronglyMeasurable.pow 3
  have hv := integral_abs_three_sum_cube_le (v 0) (v 1) (v 2) hm (hi₃ 0) (hi₃ 1) (hi₃ 2)
  simp only [Fin.sum_univ_three]
  refine hv.trans ?_
  have he (j : Fin 3) := jointHybridPolynomial_active_third b j (c j) i d (hc j)
  nlinarith only [he 0, he 1, he 2]
theorem jointHybrid_active_sum_third_integrable {n : ℕ} (b : Fin n → Bool)
    (c : Fin 3 → (Fin n → Fin 3) → ℝ) (i : Fin n) :
    Integrable (fun x => |∑ j, jointHybridPolynomial b j (activeModeCoeffs (c j) i) x|^3)
      (jointHybridLaw b) := by
  let v := fun j : Fin 3 => jointHybridPolynomial b j (activeModeCoeffs (c j) i)
  have hi (j : Fin 3) : Integrable (v j) (jointHybridLaw b) := by
    simpa only [pow_one, v] using jointHybridPolynomial_integrable_pow b j
      (activeModeCoeffs (c j) i) 1
  have hi₃ (j : Fin 3) : Integrable (fun x => |v j x|^3) (jointHybridLaw b) := by
    simpa only [Real.norm_eq_abs, ← abs_pow, v] using
      (jointHybridPolynomial_integrable_pow b j (activeModeCoeffs (c j) i) 3).norm
  have hm : AEStronglyMeasurable (fun x => |v 0 x + v 1 x + v 2 x|^3) (jointHybridLaw b) :=
    (((hi 0).add (hi 1)).add (hi 2)).abs.aestronglyMeasurable.pow 3
  have hsum := (((hi₃ 0).add (hi₃ 1)).add (hi₃ 2)).const_mul 27
  have hh := hsum.mono' hm (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact abs_three_sum_cube_le (v 0 x) (v 1 x) (v 2 x))
  simpa only [Fin.sum_univ_three, v] using hh
end PhaseHaar
end Green17
end
section
open MeasureTheory
namespace Green17.PhaseHaar
open Green17
theorem jointSite_phase_replace_product {Z : Type*} [MeasurableSpace Z]
    (ρ : Measure Z) [SFinite ρ] (A : Z → ℝ) (a : Z → PhaseScoreIndex → ℝ)
    (hl : Integrable (fun zx : Z × JointHybridBlock false =>
      smoothPhase 1 (A zx.1 + jointSiteLinear false (a zx.1) zx.2))
      (ρ.prod (jointHybridBlockMeasure false)))
    (hr : Integrable (fun zx : Z × JointHybridBlock true =>
      smoothPhase 1 (A zx.1 + jointSiteLinear true (a zx.1) zx.2))
      (ρ.prod (jointHybridBlockMeasure true)))
    (htl : Integrable (fun zx : Z × JointHybridBlock false =>
      |jointSiteLinear false (a zx.1) zx.2|^3) (ρ.prod (jointHybridBlockMeasure false)))
    (htr : Integrable (fun zx : Z × JointHybridBlock true =>
      |jointSiteLinear true (a zx.1) zx.2|^3) (ρ.prod (jointHybridBlockMeasure true))) :
    ‖(∫ zx : Z × JointHybridBlock false,
        smoothPhase 1 (A zx.1 + jointSiteLinear false (a zx.1) zx.2)
        ∂ρ.prod (jointHybridBlockMeasure false)) -
      ∫ zx : Z × JointHybridBlock true,
        smoothPhase 1 (A zx.1 + jointSiteLinear true (a zx.1) zx.2)
        ∂ρ.prod (jointHybridBlockMeasure true)‖ ≤
      4 * ((∫ zx : Z × JointHybridBlock false, |jointSiteLinear false (a zx.1) zx.2|^3
        ∂ρ.prod (jointHybridBlockMeasure false)) +
        ∫ zx : Z × JointHybridBlock true, |jointSiteLinear true (a zx.1) zx.2|^3
        ∂ρ.prod (jointHybridBlockMeasure true)) := by
  letI := jointHybridBlockProbability false
  letI := jointHybridBlockProbability true
  rw [integral_prod _ hl, integral_prod _ hr, integral_prod _ htl, integral_prod _ htr]
  let L := fun z => ∫ x, smoothPhase 1 (A z + jointSiteLinear false (a z) x)
    ∂jointHybridBlockMeasure false
  let R := fun z => ∫ x, smoothPhase 1 (A z + jointSiteLinear true (a z) x)
    ∂jointHybridBlockMeasure true
  let UL := fun z => ∫ x, |jointSiteLinear false (a z) x|^3 ∂jointHybridBlockMeasure false
  let UR := fun z => ∫ x, |jointSiteLinear true (a z) x|^3 ∂jointHybridBlockMeasure true
  have hL : Integrable L ρ := hl.integral_prod_left
  have hR : Integrable R ρ := hr.integral_prod_left
  have hUL : Integrable UL ρ := htl.integral_prod_left
  have hUR : Integrable UR ρ := htr.integral_prod_left
  change ‖(∫ z, L z ∂ρ) - ∫ z, R z ∂ρ‖ ≤ 4 * ((∫ z, UL z ∂ρ) + ∫ z, UR z ∂ρ)
  rw [← integral_sub hL hR, ← integral_add hUL hUR, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (hL.sub hR).norm ((hUL.add hUR).const_mul 4)
      (Filter.Eventually.of_forall fun z => jointSite_phase_replace (A z) (a z)))
end Green17.PhaseHaar
end
section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17
variable {n : ℕ}
abbrev JointHybridRest (b : Fin (n+1) → Bool) (i : Fin (n+1)) :=
  ∀ t : Fin n, JointHybridBlock (b (i.succAbove t))
noncomputable def jointHybridRestLaw (b : Fin (n+1) → Bool) (i : Fin (n+1)) :
    Measure (JointHybridRest b i) :=
  Measure.pi (fun t => jointHybridBlockMeasure (b (i.succAbove t)))
instance jointHybridRestLawProbability (b : Fin (n+1) → Bool) (i : Fin (n+1)) :
    IsProbabilityMeasure (jointHybridRestLaw b i) :=
  inferInstanceAs (IsProbabilityMeasure
    (Measure.pi (fun t => jointHybridBlockMeasure (b (i.succAbove t)))))
def jointHybridSeparateSite (b : Fin (n+1) → Bool) (i : Fin (n+1)) :
    ((t : Fin (n+1)) → JointHybridBlock (b t)) ≃ᵐ
      JointHybridRest b i × JointHybridBlock (b i) :=
  (MeasurableEquiv.piFinSuccAbove (fun t => JointHybridBlock (b t)) i).trans
    MeasurableEquiv.prodComm
@[simp] theorem jointHybridSeparateSite_apply (b : Fin (n+1) → Bool) (i : Fin (n+1))
    (x : (t : Fin (n+1)) → JointHybridBlock (b t)) :
    jointHybridSeparateSite b i x = ((fun t => x (i.succAbove t)), x i) := rfl
theorem jointHybridSeparateSite_measurePreserving (b : Fin (n+1) → Bool) (i : Fin (n+1)) :
    MeasurePreserving (jointHybridSeparateSite b i)
      (jointHybridLaw b) ((jointHybridRestLaw b i).prod (jointHybridBlockMeasure (b i))) := by
  exact Measure.measurePreserving_swap.comp
    (measurePreserving_piFinSuccAbove (fun t => jointHybridBlockMeasure (b t)) i)
set_option maxHeartbeats 1000000 in
theorem jointHybrid_site_linear_integrable (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (i : Fin (n+1)) :
    Integrable (fun zx : JointHybridRest b i × JointHybridBlock (b i) =>
      |jointSiteLinear (b i) (fun e => siteSliceCoefficient b e.1 (c e.1) i e.2.succ zx.1) zx.2|^3)
      ((jointHybridRestLaw b i).prod (jointHybridBlockMeasure (b i))) := by
  let e := jointHybridSeparateSite b i
  let g := fun zx : JointHybridRest b i × JointHybridBlock (b i) =>
    |jointSiteLinear (b i) (fun k => siteSliceCoefficient b k.1 (c k.1) i k.2.succ zx.1) zx.2|^3
  have hv := jointHybrid_active_sum_third_integrable b c i
  have hcomp : Integrable (g ∘ e) (jointHybridLaw b) := by
    apply hv.congr
    filter_upwards with x
    change |∑ j, jointHybridPolynomial b j (activeModeCoeffs (c j) i) x|^3 =
      |jointSiteLinear (b i)
        (fun k => siteSliceCoefficient b k.1 (c k.1) i k.2.succ (fun t => x (i.succAbove t)))
        (x i)|^3
    rw [jointHybrid_active_sum_is_site_linear]
  exact ((jointHybridSeparateSite_measurePreserving b i).integrable_comp_emb
    e.measurableEmbedding).1 hcomp
noncomputable def jointHybridTestPhase (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (x : ∀ t, JointHybridBlock (b t)) : ℂ :=
  smoothPhase 1 (∑ j, jointHybridPolynomial b j (c j) x)
noncomputable def jointHybridSitePhase (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (i : Fin (n+1))
    (zx : JointHybridRest b i × JointHybridBlock (b i)) : ℂ :=
  smoothPhase 1 ((∑ j, siteSliceCoefficient b j (c j) i 0 zx.1) +
    jointSiteLinear (b i) (fun e => siteSliceCoefficient b e.1 (c e.1) i e.2.succ zx.1) zx.2)
theorem jointHybridTestPhase_eq_site (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (i : Fin (n+1))
    (x : ∀ t, JointHybridBlock (b t)) :
    jointHybridTestPhase b c x = jointHybridSitePhase b c i (jointHybridSeparateSite b i x) := by
  rw [jointHybridTestPhase, jointHybridSitePhase, jointHybridSeparateSite_apply,
    jointHybrid_sum_split_site]
theorem jointHybridTestPhase_integrable (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) :
    Integrable (jointHybridTestPhase b c) (jointHybridLaw b) := by
  have hi (j : Fin 3) : Integrable (jointHybridPolynomial b j (c j)) (jointHybridLaw b) := by
    simpa only [pow_one] using jointHybridPolynomial_integrable_pow b j (c j) 1
  have hsum : Integrable (fun x => ∑ j, jointHybridPolynomial b j (c j) x) (jointHybridLaw b) :=
    integrable_finsetSum _ (fun j _ => hi j)
  have hcont : Continuous (smoothPhase 1) := by unfold smoothPhase; fun_prop
  exact Integrable.of_bound (hcont.comp_aestronglyMeasurable hsum.aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun x => (smoothPhase_norm _ _).le)
theorem jointHybridSitePhase_integrable (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (i : Fin (n+1)) :
    Integrable (jointHybridSitePhase b c i)
      ((jointHybridRestLaw b i).prod (jointHybridBlockMeasure (b i))) := by
  let e := jointHybridSeparateSite b i
  apply ((jointHybridSeparateSite_measurePreserving b i).integrable_comp_emb
    e.measurableEmbedding).1
  exact (jointHybridTestPhase_integrable b c).congr
    (Filter.Eventually.of_forall fun x => jointHybridTestPhase_eq_site b c i x)
theorem jointHybridTestPhase_integral_eq_site (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (i : Fin (n+1)) :
    (∫ x, jointHybridTestPhase b c x ∂jointHybridLaw b) =
      ∫ zx, jointHybridSitePhase b c i zx ∂(jointHybridRestLaw b i).prod
        (jointHybridBlockMeasure (b i)) := by
  calc
    _ = ∫ x, jointHybridSitePhase b c i (jointHybridSeparateSite b i x) ∂jointHybridLaw b :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => jointHybridTestPhase_eq_site b c i x)
    _ = _ := (jointHybridSeparateSite_measurePreserving b i).integral_comp'
      (jointHybridSitePhase b c i)
theorem jointHybrid_active_third_integral_eq_site (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (i : Fin (n+1)) :
    (∫ x, |∑ j, jointHybridPolynomial b j (activeModeCoeffs (c j) i) x|^3 ∂jointHybridLaw b) =
      ∫ zx : JointHybridRest b i × JointHybridBlock (b i),
        |jointSiteLinear (b i) (fun e => siteSliceCoefficient b e.1 (c e.1) i e.2.succ zx.1) zx.2|^3
        ∂(jointHybridRestLaw b i).prod (jointHybridBlockMeasure (b i)) := by
  let g := fun zx : JointHybridRest b i × JointHybridBlock (b i) =>
    |jointSiteLinear (b i) (fun e => siteSliceCoefficient b e.1 (c e.1) i e.2.succ zx.1) zx.2|^3
  calc
    _ = ∫ x, g (jointHybridSeparateSite b i x) ∂jointHybridLaw b := by
      apply integral_congr_ae
      filter_upwards with x
      rw [jointHybrid_active_sum_is_site_linear]
      rfl
    _ = _ := (jointHybridSeparateSite_measurePreserving b i).integral_comp' g
end Green17.PhaseHaar
end
section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17
variable {n : ℕ}
def headHybridFlags (b : Bool) (r : Fin n → Bool) : Fin (n+1) → Bool :=
  Fin.cons b r
noncomputable def jointHybridPhaseValue (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) : ℂ :=
  ∫ x, jointHybridTestPhase b c x ∂jointHybridLaw b
theorem jointHybrid_replace_head (r : Fin n → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (d : ℕ)
    (hc : ∀ j k, d < varyingDegree k → c j k = 0) :
    ‖jointHybridPhaseValue (headHybridFlags false r) c -
      jointHybridPhaseValue (headHybridFlags true r) c‖ ≤
      (216*36^(2*d):ℝ) *
        ∑ j, modeInfluence (c j) 0 * Real.sqrt (modeInfluence (c j) 0) := by
  let L := headHybridFlags false r
  let R := headHybridFlags true r
  let A := fun z : JointHybridRest L 0 => ∑ j, siteSliceCoefficient L j (c j) 0 0 z
  let a := fun z : JointHybridRest L 0 => fun e : PhaseScoreIndex =>
    siteSliceCoefficient L e.1 (c e.1) 0 e.2.succ z
  have h := jointSite_phase_replace_product (jointHybridRestLaw L 0) A a
    (jointHybridSitePhase_integrable L c 0) (jointHybridSitePhase_integrable R c 0)
    (jointHybrid_site_linear_integrable L c 0) (jointHybrid_site_linear_integrable R c 0)
  have h₁ := jointHybrid_active_third_integral_eq_site L c 0
  have h₂ := jointHybrid_active_third_integral_eq_site R c 0
  have hv₁ := jointHybrid_active_sum_third L c 0 d hc
  have hv₂ := jointHybrid_active_sum_third R c 0 d hc
  change ‖jointHybridPhaseValue L c - jointHybridPhaseValue R c‖ ≤ _
  rw [jointHybridPhaseValue, jointHybridPhaseValue, jointHybridTestPhase_integral_eq_site L c 0,
    jointHybridTestPhase_integral_eq_site R c 0]
  refine h.trans ?_
  rw [h₁] at hv₁
  rw [h₂] at hv₂
  let S : ℝ := ∑ j, modeInfluence (c j) 0 * Real.sqrt (modeInfluence (c j) 0)
  let C : ℝ := 27*36^(2*d)
  have hvL : (∫ zx : JointHybridRest L 0 × JointHybridBlock false,
    |jointSiteLinear false (a zx.1) zx.2|^3
      ∂(jointHybridRestLaw L 0).prod (jointHybridBlockMeasure false)) ≤ C*S := hv₁
  have hvR : (∫ zx : JointHybridRest L 0 × JointHybridBlock true,
    |jointSiteLinear true (a zx.1) zx.2|^3
      ∂(jointHybridRestLaw L 0).prod (jointHybridBlockMeasure true)) ≤ C*S := hv₂
  calc
    _ ≤ 4*(C*S + C*S) := mul_le_mul_of_nonneg_left (add_le_add hvL hvR) (by norm_num)
    _ = _ := by dsimp [C,S]; ring
end Green17.PhaseHaar
end
section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17
variable {n : ℕ}
def reindexPhaseCoefficients {m : ℕ} (τ : Equiv.Perm (Fin m))
    (c : (Fin m → Fin 3) → ℝ) (k : Fin m → Fin 3) : ℝ :=
  c (k ∘ τ.symm)
theorem varyingDegree_phasePerm {m : ℕ} (τ : Equiv.Perm (Fin m)) (k : Fin m → Fin 3) :
    varyingDegree (k ∘ τ) = varyingDegree k := by
  simp only [varyingDegree, Finset.card_eq_sum_ones, Finset.sum_filter, Function.comp_apply]
  exact Fintype.sum_equiv τ _ _ (fun _ => rfl)
theorem modeInfluence_phasePerm {m : ℕ} (τ : Equiv.Perm (Fin m))
    (c : (Fin m → Fin 3) → ℝ) (i : Fin m) :
    modeInfluence (reindexPhaseCoefficients τ c) i = modeInfluence c (τ i) := by
  classical
  unfold modeInfluence
  apply Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl (Fin 3))) _ _
  intro k
  simp [reindexPhaseCoefficients, Function.comp_apply, Equiv.arrowCongr]
theorem jointHybridPolynomial_phasePerm {m : ℕ}
    (b : Fin m → Bool) (τ : Equiv.Perm (Fin m)) (j : Fin 3)
    (c : (Fin m → Fin 3) → ℝ) (x : ∀ i, JointHybridBlock (b (τ i))) :
    jointHybridPolynomial (b ∘ τ) j (reindexPhaseCoefficients τ c) x =
      jointHybridPolynomial b j c
        (MeasurableEquiv.piCongrLeft (fun i => JointHybridBlock (b i)) τ x) := by
  classical
  unfold jointHybridPolynomial hybridRowPolynomial
  let e := MeasurableEquiv.piCongrLeft (fun i => JointHybridBlock (b i)) τ
  apply Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl (Fin 3))) _ _
  intro k
  change c (k ∘ τ.symm) * (∏ i, roleHybridSiteMode (b (τ i)) (k i)
      (jointHybridRole (b (τ i)) j (x i))) =
    c (k ∘ τ.symm) * (∏ i, roleHybridSiteMode (b i) ((k ∘ τ.symm) i)
      (jointHybridRole (b i) j (e x i)))
  congr 1
  apply Fintype.prod_equiv τ _ _
  intro i
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  change roleHybridSiteMode (b (τ i)) (k i) (jointHybridRole (b (τ i)) j (x i)) =
    roleHybridSiteMode (b (τ i)) (k i) (jointHybridRole (b (τ i)) j (e x (τ i)))
  have hE : e x (τ i) = x i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun t => JointHybridBlock (b t)) τ x i
  exact congrArg (fun y => roleHybridSiteMode (b (τ i)) (k i)
    (jointHybridRole (b (τ i)) j y)) hE.symm
theorem jointHybridPhaseValue_phasePerm (b : Fin (n+1) → Bool)
    (τ : Equiv.Perm (Fin (n+1))) (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) :
    jointHybridPhaseValue (b ∘ τ) (fun j => reindexPhaseCoefficients τ (c j)) =
      jointHybridPhaseValue b c := by
  let e := MeasurableEquiv.piCongrLeft (fun i => JointHybridBlock (b i)) τ
  have h : MeasurePreserving e (jointHybridLaw (b ∘ τ)) (jointHybridLaw b) :=
    measurePreserving_piCongrLeft (fun i => jointHybridBlockMeasure (b i)) τ
  unfold jointHybridPhaseValue
  calc
    _ = ∫ x, jointHybridTestPhase b c (e x) ∂jointHybridLaw (b ∘ τ) := by
      apply integral_congr_ae
      filter_upwards with x
      unfold jointHybridTestPhase
      congr 1
      exact Finset.sum_congr rfl (fun j _ => jointHybridPolynomial_phasePerm b τ j (c j) x)
    _ = _ := h.integral_comp' _
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory WithLp Matrix
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
variable (N : ℕ → ℕ) {m i : ℕ}
def physicalPrefixMask (m : ℕ) (s : Fin (N i)) : Bool := if s.val < m then false else true
end Green17.PhaseHaar
end
section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17
variable {n : ℕ}
theorem jointHybrid_replace_one (L R : Fin (n+1) → Bool) (i : Fin (n+1))
    (hL : L i = false) (hR : R i = true)
    (hs : ∀ k, k ≠ i → L k = R k)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (d : ℕ)
    (hc : ∀ j k, d < varyingDegree k → c j k = 0) :
    ‖jointHybridPhaseValue L c - jointHybridPhaseValue R c‖ ≤
      (216*36^(2*d):ℝ) *
        ∑ j, modeInfluence (c j) i * Real.sqrt (modeInfluence (c j) i) := by
  let τ := Equiv.swap (0 : Fin (n+1)) i
  have ht : τ 0 = i := Equiv.swap_apply_left _ _
  have hout (k : Fin n) : τ k.succ ≠ i := by
    intro h
    exact (Fin.succ_ne_zero k) (τ.injective (h.trans ht.symm))
  let r : Fin n → Bool := fun k => L (τ k.succ)
  have hl : L ∘ τ = headHybridFlags false r := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · change L (τ 0) = false
      rw [ht, hL]
    · rfl
  have hr : R ∘ τ = headHybridFlags true r := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · change R (τ 0) = true
      rw [ht, hR]
    · exact (hs _ (hout k)).symm
  have hh := jointHybrid_replace_head r (fun j => reindexPhaseCoefficients τ (c j)) d
    (fun j k hk => hc j (k ∘ τ.symm) (by rwa [varyingDegree_phasePerm]))
  rw [← hl, ← hr, jointHybridPhaseValue_phasePerm, jointHybridPhaseValue_phasePerm] at hh
  have hI (j : Fin 3) : modeInfluence (reindexPhaseCoefficients τ (c j)) 0 = modeInfluence (c j) i := by
    rw [modeInfluence_phasePerm, ht]
  simpa only [hI] using hh
end Green17.PhaseHaar
end
section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17
variable {n : ℕ}
theorem jointHybrid_replace_selective (L R : Fin (n+1) → Bool)
    (hmono : ∀ i, L i = true → R i = true)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (d : ℕ)
    (hc : ∀ j k, d < varyingDegree k → c j k = 0) :
    ‖jointHybridPhaseValue R c - jointHybridPhaseValue L c‖ ≤
      (216*36^(2*d):ℝ) * ∑ i,
        if L i = R i then 0 else
          ∑ j, modeInfluence (c j) i * Real.sqrt (modeInfluence (c j) i) := by
  let b (p : ℕ) (i : Fin (n+1)) := if i.val < p then R i else L i
  let F (p : ℕ) := jointHybridPhaseValue (b p) c
  let C : ℝ := 216*36^(2*d)
  let E : Fin (n+1) → ℝ := fun i =>
    if L i = R i then 0 else ∑ j, modeInfluence (c j) i * Real.sqrt (modeInfluence (c j) i)
  let Err (p : ℕ) := if h : p < n+1 then C * E ⟨p,h⟩ else 0
  have hh (p : ℕ) (hp : p < n+1) : ‖F (p+1) - F p‖ ≤ Err p := by
    let i : Fin (n+1) := ⟨p,hp⟩
    have hb0 : b p i = L i := by simp [b,i]
    have hb1 : b (p+1) i = R i := by simp [b,i]
    have hs (k : Fin (n+1)) (hk : k ≠ i) : b p k = b (p+1) k := by
      have hkn : k.val ≠ p := fun h => hk (Fin.ext h)
      have he : (k.val < p) ↔ (k.val < p+1) := by omega
      simp only [b, he]
    rw [show Err p = C*E i from dif_pos hp]
    by_cases h : L i = R i
    · have heq : b p = b (p+1) := by
        funext k
        by_cases hki : k = i
        · subst k
          rw [hb0,hb1,h]
        · exact hs k hki
      simp [F,heq,E,h]
    · have hl : L i = false := by
        cases hL : L i
        · rfl
        · exact False.elim (h (hL.trans (hmono i hL).symm))
      have hr : R i = true := by
        cases hR : R i
        · exact False.elim (h (hl.trans hR.symm))
        · rfl
      have hv := jointHybrid_replace_one (b p) (b (p+1)) i (hb0.trans hl)
        (hb1.trans hr) hs c d hc
      rw [norm_sub_rev]
      simpa only [F,C,E,if_neg h] using hv
  have ht := finite_hybrid_telescope F Err (n+1) hh
  have hend0 : b 0 = L := by funext i; simp [b]
  have hend1 : b (n+1) = R := by funext i; simp [b, i.isLt]
  have hsum : (∑ p ∈ Finset.range (n+1), Err p) = C * ∑ i, E i := by
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact dif_pos i.isLt
  rw [hsum] at ht
  simpa only [F,hend0,hend1,C,E] using ht
theorem jointHybrid_replace_selective_maxInfluence
    (L R : Fin (n+1) → Bool) (hmono : ∀ i, L i = true → R i = true)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (d : ℕ)
    (hc : ∀ j k, d < varyingDegree k → c j k = 0)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hmax : ∀ i, L i ≠ R i → ∀ j, modeInfluence (c j) i ≤ δ) :
    ‖jointHybridPhaseValue R c - jointHybridPhaseValue L c‖ ≤
      (216*36^(2*d):ℝ) * Real.sqrt δ * (d : ℝ) * ∑ j, ∑ k, (c j k)^2 := by
  refine (jointHybrid_replace_selective L R hmono c d hc).trans ?_
  let C : ℝ := 216*36^(2*d)
  let H : Fin (n+1) → ℝ := fun i => ∑ j, modeInfluence (c j) i
  have hC : 0 ≤ C := by positivity
  have hstep (i : Fin (n+1)) :
      (if L i = R i then 0 else
        ∑ j, modeInfluence (c j) i * Real.sqrt (modeInfluence (c j) i)) ≤
      Real.sqrt δ * H i := by
    by_cases h : L i = R i
    · rw [if_pos h]
      exact mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun j _ => modeInfluence_nonneg _ _)
    · rw [if_neg h]
      dsimp [H]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [mul_comm (Real.sqrt δ)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hmax i h j)) (modeInfluence_nonneg _ _)
  have hbudget : ∑ i, H i ≤ (d : ℝ) * ∑ j, ∑ k, (c j k)^2 := by
    dsimp [H]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => sum_modeInfluence_le (c j) d (hc j)
  calc
    _ ≤ C * ∑ i, Real.sqrt δ * H i :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hstep i) hC
    _ = C * (Real.sqrt δ * ∑ i, H i) := by
      exact congrArg (fun t : ℝ => C*t) (Finset.mul_sum Finset.univ H (Real.sqrt δ)).symm
    _ ≤ C * (Real.sqrt δ * ((d : ℝ) * ∑ j, ∑ k, (c j k)^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbudget (Real.sqrt_nonneg _)) hC
    _ = _ := by dsimp [C]; ring
end Green17.PhaseHaar
end
section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
variable {n : ℕ} {J : Type*} [Fintype J]
def hybridTestRoleCoefficients (c : J → (Fin n → Fin 3) → ℝ)
    (role : J → Fin 3) (β : J → ℝ) (t : ℝ) (r : Fin 3) (w : Fin n → Fin 3) : ℝ :=
  ∑ j, if role j = r then (t * β j) * c j w else 0
theorem jointHybridPolynomial_combine (b : Fin n → Bool)
    (c : J → (Fin n → Fin 3) → ℝ) (role : J → Fin 3) (β : J → ℝ) (t : ℝ)
    (x : ∀ a, JointHybridBlock (b a)) :
    (∑ r, jointHybridPolynomial b r (hybridTestRoleCoefficients c role β t r) x) =
      t * ∑ j, β j * jointHybridPolynomial b (role j) (c j) x := by
  classical
  have he (r : Fin 3) :
      jointHybridPolynomial b r (hybridTestRoleCoefficients c role β t r) x =
        ∑ j, if role j = r then (t * β j) * jointHybridPolynomial b r (c j) x else 0 := by
    unfold jointHybridPolynomial hybridRowPolynomial hybridTestRoleCoefficients
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : role j = r
    · simp only [h, if_true, Finset.mul_sum, mul_assoc]
    · simp [h]
  simp_rw [he]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (role j)]
  · simp [mul_assoc]
  · intro r _ hr
    simp [Ne.symm hr]
  · simp
theorem hybridTestRoleCoefficients_degree
    (c : J → (Fin n → Fin 3) → ℝ) (role : J → Fin 3)
    (β : J → ℝ) (t : ℝ) (D : ℕ) (hD : ∀ j w, D < varyingDegree w → c j w = 0)
    (r : Fin 3) (w : Fin n → Fin 3) (hw : D < varyingDegree w) :
    hybridTestRoleCoefficients c role β t r w = 0 := by
  unfold hybridTestRoleCoefficients
  apply Finset.sum_eq_zero
  intro j _
  simp [hD j w hw]
theorem hybridTestRoleCoefficients_influence
    (c : J → (Fin n → Fin 3) → ℝ) (role : J → Fin 3)
    (β : J → ℝ) (t : ℝ) (r : Fin 3) (i : Fin n) :
    modeInfluence (hybridTestRoleCoefficients c role β t r) i ≤
      (∑ j, (t * β j)^2) * ∑ j, modeInfluence (c j) i := by
  classical
  unfold modeInfluence
  rw [Finset.sum_comm (s := (Finset.univ : Finset J)),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  by_cases hw : w i = 0
  · simp [hw]
  · simp only [hw,ite_false,hybridTestRoleCoefficients]
    let b (j : J) := if role j = r then t * β j else 0
    have he (j : J) : (if role j = r then t * β j * c j w else 0) = b j * c j w := by
      by_cases hj : role j = r <;> simp [hj,b]
    simp_rw [he]
    apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b (fun j => c j w)).trans
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : role j = r
    · simp [b,hj]
    · simpa [b,hj] using (sq_nonneg (t * β j))
theorem hybridTestRoleCoefficients_energy
    (c : J → (Fin n → Fin 3) → ℝ) (role : J → Fin 3)
    (β : J → ℝ) (t : ℝ) (r : Fin 3) :
    (∑ w, (hybridTestRoleCoefficients c role β t r w)^2) ≤
      (∑ j, (t * β j)^2) * ∑ j, ∑ w, (c j w)^2 := by
  classical
  rw [Finset.sum_comm (s := (Finset.univ : Finset J)),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  unfold hybridTestRoleCoefficients
  let b (j : J) := if role j = r then t * β j else 0
  have he (j : J) : (if role j = r then t * β j * c j w else 0) = b j * c j w := by
    by_cases hj : role j = r <;> simp [hj,b]
  simp_rw [he]
  apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b (fun j => c j w)).trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : role j = r
  · simp [b,hj]
  · simpa [b,hj] using (sq_nonneg (t * β j))
end Green17.PhaseHaar
end
section
open scoped BigOperators
namespace Green17.PhaseHaar
theorem siteModeDegree_eq_varyingDegree {n : ℕ} (w : Fin n → Fin 3) :
    siteModeDegree w = varyingDegree w := by
  classical
  simp [siteModeDegree,varyingDegree,Fintype.card_subtype]
theorem smoothPhase_scale (t θ : ℝ) : smoothPhase 1 (t * θ) = smoothPhase t θ := by
  simp [smoothPhase]
end Green17.PhaseHaar
end
section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
variable {n : ℕ} {J : Type*} [Fintype J]
noncomputable def hybridCharacteristic (b : Fin n → Bool)
    (c : J → (Fin n → Fin 3) → ℝ) (role : J → Fin 3) (β : J → ℝ) (t : ℝ) : ℂ :=
  ∫ x, smoothPhase t (∑ j, β j * jointHybridPolynomial b (role j) (c j) x) ∂jointHybridLaw b
theorem hybridCharacteristic_roleCoeffs (b : Fin (n+1) → Bool)
    (c : J → (Fin (n+1) → Fin 3) → ℝ) (role : J → Fin 3) (β : J → ℝ) (t : ℝ) :
    hybridCharacteristic b c role β t = jointHybridPhaseValue b (hybridTestRoleCoefficients c role β t) := by
  unfold hybridCharacteristic jointHybridPhaseValue jointHybridTestPhase
  simp only [jointHybridPolynomial_combine, smoothPhase_scale]
theorem hybridCharacteristic_selective (L R : Fin n → Bool)
    (hmono : ∀ i, L i = true → R i = true) (c : J → (Fin n → Fin 3) → ℝ)
    (role : J → Fin 3) (β : J → ℝ) (t : ℝ) (d : ℕ)
    (hd : ∀ j w, d < siteModeDegree w → c j w = 0)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hmax : ∀ i, L i ≠ R i → ∀ r,
      modeInfluence (hybridTestRoleCoefficients c role β t r) i ≤ δ) :
    dist (hybridCharacteristic L c role β t) (hybridCharacteristic R c role β t) ≤
      (216*36^(2*d):ℝ) * Real.sqrt δ * (d : ℝ) *
        ∑ r, ∑ w, (hybridTestRoleCoefficients c role β t r w)^2 := by
  cases n with
  | zero =>
    have h : L = R := funext fun i => i.elim0
    rw [h,dist_self]
    positivity
  | succ n =>
    rw [dist_comm,dist_eq_norm,hybridCharacteristic_roleCoeffs,hybridCharacteristic_roleCoeffs]
    exact jointHybrid_replace_selective_maxInfluence L R hmono _
      d (hybridTestRoleCoefficients_degree c role β t d
        (fun j w h => hd j w (by rwa [siteModeDegree_eq_varyingDegree]))) δ hδ hmax
end Green17.PhaseHaar
end
section
open Filter MeasureTheory
open scoped BigOperators Topology
namespace Green17.PhaseHaar
variable (N : ℕ → ℕ) (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ)
variable (d : ℕ → ℕ) (R W : ℕ → ℝ)
noncomputable def prefixTestTailDelta
    (s : Finset (ℕ × Fin 3)) (β : s → ℝ) (t : ℝ) (m : ℕ) : ℝ :=
  ((∑ j : s, (t * β j)^2) * ∑ j : s, W j.val.1)/(m+1 : ℝ)
theorem physicalPrefix_error
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2)
    (hW : ∀ r, 0 ≤ W r)
    (hTail : ∀ r i m (a : Fin (N i)), r < i → m ≤ a.val →
      modeInfluence (c r i) a ≤ W r/(m+1 : ℝ))
    (s : Finset (ℕ × Fin 3)) (β : s → ℝ) (t : ℝ) :
    ∃ (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ m, ∀ᶠ i in (U : Filter ℕ),
       dist (hybridCharacteristic (fun _ : Fin (N i) => false)
              (fun j : s => c j.val.1 i) (fun j => j.val.2) β t)
            (hybridCharacteristic (physicalPrefixMask N m)
              (fun j : s => c j.val.1 i) (fun j => j.val.2) β t) ≤ ε m := by
  let D := s.sup Prod.fst
  let D' := s.sup (fun j => d j.1)
  let A : ℝ := ∑ j : s, (t * β j)^2
  let B : ℝ := ∑ j : s, W j.val.1
  let E : ℝ := ∑ j : s, (R j.val.1)^2
  let C : ℝ := 216*36^(2*D')
  let δ (m : ℕ) := prefixTestTailDelta W s β t m
  let ε (m : ℕ) := C * Real.sqrt (δ m) * (D' : ℝ) * (3*A*E)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => hW j.val.1
  have hDzero : Tendsto δ atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (A*B)
    simpa only [δ,prefixTestTailDelta,A,B,mul_zero,mul_one_div] using h
  have hz : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => Real.sqrt (δ m)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hDzero
    have h2 := Tendsto.const_mul C h1
    have h3 := Tendsto.mul_const (D' : ℝ) h2
    have h4 := Tendsto.mul_const (3*A*E) h3
    simpa only [Real.sqrt_zero,mul_zero,zero_mul] using h4
  refine ⟨ε,hz,fun m => ?_⟩
  have hi : ∀ᶠ i in (U : Filter ℕ), D+1 ≤ i :=
    hU (eventually_ge_atTop (D+1))
  filter_upwards [hi] with i hi
  let f (j : s) := c j.val.1 i
  let role (j : s) := j.val.2
  let k := hybridTestRoleCoefficients f role β t
  have hk (j : s) : j.val.1 < i :=
    (Finset.le_sup (f := Prod.fst) j.property).trans_lt (Nat.lt_of_succ_le hi)
  have hd' (j : s) w (hw : D' < siteModeDegree w) : f j w = 0 :=
    hd _ _ _ ((Finset.le_sup (f := fun z => d z.1) j.property).trans_lt hw)
  have hInf (a : Fin (N i)) (ha : (fun _ : Fin (N i) => false) a ≠ physicalPrefixMask N m a)
      (r : Fin 3) : modeInfluence (k r) a ≤ δ m := by
    have hm : m ≤ a.val := by
      by_contra h
      exact ha (by simp [physicalPrefixMask,Nat.lt_of_not_ge h])
    refine (hybridTestRoleCoefficients_influence f role β t r a).trans ?_
    change A * (∑ j : s, modeInfluence (f j) a) ≤ _
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset s)) (fun j _ => hTail j.val.1 i m a (hk j) hm)
    apply (mul_le_mul_of_nonneg_left h hA).trans
    have hS : (∑ j : s, W j.val.1/(m+1 : ℝ)) = B/(m+1 : ℝ) := (Finset.sum_div _ _ _).symm
    rw [hS,← mul_div_assoc]
    rfl
  have hE : (∑ r, ∑ w, (k r w)^2) ≤ 3*A*E := by
    have he (r : Fin 3) : (∑ w, (k r w)^2) ≤ A*E := by
      apply (hybridTestRoleCoefficients_energy f role β t r).trans
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hR j.val.1 i)) hA
    calc
      _ ≤ ∑ _r : Fin 3, A*E := Finset.sum_le_sum (fun r _ => he r)
      _ = _ := by simp [nsmul_eq_mul]; ring
  refine (hybridCharacteristic_selective (fun _ => false) (physicalPrefixMask N m)
    (fun _ h => by cases h) f role β t D' hd' (δ m) ?_ hInf).trans ?_
  · exact div_nonneg (mul_nonneg hA hB) (by positivity)
  · exact mul_le_mul_of_nonneg_left hE (by positivity)
end Green17.PhaseHaar
end
end

open Green17 Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct
set_option maxHeartbeats 1500000 in
theorem primitive_iff {I : Type} (E : I → Type) [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (U : Ultrafilter I) (d : ℕ) (v : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := E i) d)) :
    v ∈ (primitiveTensors E U d).exists.choose ↔ HilbertUltra.familyClass _ U v ∈
      (HilbertUltra.decomposables (lowerGradeGenerators E U d))ᗮ := by
  refine Iff.trans ((primitiveTensors E U d).exists.choose_spec v) ?_
  dsimp only
  constructor
  · intro h
    rw [HilbertUltra.decomposables,Submodule.orthogonal_closure,Submodule.mem_orthogonal]
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨p,q,e,hp,hq,a,b,rfl⟩ := hz
      subst d
      exact tendsto_nhds_unique (HilbertUltra.tendsto_inner_familyClass _ U (concatFamilies E a b) v)
        (h p q rfl hp hq a b)
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left,hx,hy,add_zero]
    | smul c x _ hx => rw [real_inner_smul_left,hx,mul_zero]
  · intro hv p q e hp hq a b
    subst d
    have hz : HilbertUltra.familyClass _ U (concatFamilies E a b) ∈ lowerGradeGenerators E U (p+q) :=
      ⟨p,q,rfl,hp,hq,a,b,rfl⟩
    have h := HilbertUltra.tendsto_inner_familyClass _ U (concatFamilies E a b) v
    rw [HilbertUltra.primitive_inner_generator_zero _ hv hz] at h
    exact h
end Green17.SymmetricChaos

open Green17.SymmetricChaos Green17.HermiteProduct
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Green17_green_17_parts_ii_R3_H3_R1.H1 := by
  constructor
  · intro I J E _ _ U
    apply ((wickFilters E J).exists.choose_spec U).mpr
    dsimp only
    intro D hD B hB K hK P h0 hrec M L
    have he : K = primitiveListCovariance E U D B := funext fun a => funext fun b =>
      tendsto_nhds_unique (hK a b) (primitive_covariance_integral_tendsto E U D B a b)
    subst K
    have hP : ∀ x l, P x l = covarianceWick (primitiveListCovariance E U D B) x l := by
      intro x l
      suffices hh : ∀ n : ℕ, ∀ l : List J, l.length = n →
          P x l = covarianceWick (primitiveListCovariance E U D B) x l from hh _ l rfl
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        rintro l rfl
        cases l with
        | nil => rw [h0,covarianceWick_nil]
        | cons a l =>
          rw [hrec,covarianceWick_cons,ih _ (by simp) l rfl]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          rw [ih (l.eraseIdx j.val).length (by simp only [List.length_eraseIdx,List.length_cons]; all_goals first | omega | (split <;> omega)) _ rfl]
    have eP : P = covarianceWick (primitiveListCovariance E U D B) :=
      funext fun x => funext (hP x)
    subst P
    exact primitiveWickPolynomial_approx E U D hD B (fun j => (primitive_iff E U _ _).mp (hB j)) L
  · intro U
    apply (replacementFilters.exists.choose_spec U).mpr
    dsimp only
    intro N c d R W
    exact Green17.PhaseHaar.physicalPrefix_error N c d R W U
